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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n4
= 11 0
v n3
= 13 0
v n2
= 15 0
imp 14 16
imp 14 7
= 15 1
imp 18 19
imp 20 7
imp 17 21
imp 22 7
imp 12 23
= 11 1
= 15 13
imp 25 26
v n1
* 1 28
s 29
= 4 30
imp 31 7
all 32
imp 33 7
* 3 30
+ 35 1
= 15 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 34 41
imp 42 7
s 15
+ 44 3
v n8
= 45 46
imp 47 7
all 48
imp 49 7
s 28
+ 51 3
* 44 13
s 53
= 52 54
imp 55 7
all 56
imp 57 7
* 3 54
+ 59 28
= 11 60
imp 61 7
all 62
imp 63 7
imp 64 7
imp 58 65
imp 66 7
v n10
* 28 68
s 69
+ 70 3
s 44
* 72 13
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 11 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 67 87
imp 50 88
all 89
all 90
s 13
+ 92 3
v n6
s 94
* 95 28
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 13
= 15 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 91 111
imp 112 7
imp 113 7
imp 43 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
s 5
+ 123 3
= 124 28
imp 125 7
all 126
imp 127 7
imp 122 128
all 129
+ 1 3
= 131 13
imp 132 7
all 133
imp 134 7
= 51 11
= 45 94
imp 137 7
all 138
imp 139 7
v n11
* 28 141
s 142
+ 143 3
= 144 74
imp 145 7
all 146
imp 147 7
+ 79 142
= 11 149
imp 150 7
all 151
imp 152 7
imp 153 7
imp 148 154
imp 155 7
imp 67 156
imp 140 157
all 158
all 159
s 11
* 161 28
s 162
= 93 163
imp 164 7
all 165
imp 166 7
* 3 163
+ 168 13
= 15 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 167 174
imp 175 7
imp 176 7
imp 160 177
imp 178 7
imp 179 7
imp 43 180
imp 181 7
imp 182 7
all 183
imp 184 7
imp 185 7
all 186
imp 187 7
+ 28 3
= 189 94
imp 190 7
all 191
imp 192 7
imp 188 193
imp 136 194
all 195
all 196
imp 197 7
imp 135 198
imp 199 7
imp 18 200
imp 201 7
imp 130 202
imp 203 7
imp 204 7
imp 17 205
imp 206 7
imp 10 207
imp 208 7
imp 27 209
imp 210 7
imp 211 7
imp 24 212
imp 213 7
v n9
* 28 215
s 216
+ 217 3
= 218 74
imp 219 7
all 220
imp 221 7
+ 79 216
= 11 223
imp 224 7
all 225
imp 226 7
imp 227 7
imp 222 228
imp 229 7
imp 67 230
imp 140 231
all 232
all 233
imp 234 177
imp 235 7
imp 236 7
imp 43 237
imp 238 7
imp 239 7
all 240
imp 241 7
imp 242 7
all 243
imp 244 7
= 45 13
imp 246 7
all 247
imp 248 7
= 189 11
imp 250 7
all 251
imp 252 7
imp 249 253
imp 253 249
imp 255 7
imp 254 256
imp 257 7
imp 245 258
imp 214 259
imp 10 260
all 261
all 262
all 263
all 264
all 265"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
* 51 5
s 229
= 228 230
imp 231 89
all 232
imp 233 89
* 1 230
+ 235 51
= 17 236
imp 237 89
all 238
imp 239 89
imp 240 89
imp 234 241
imp 242 89
= 169 0
imp 244 89
all 245
imp 246 89
* 168 112
s 248
= 7 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 5
= 127 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
v n5
* 5 263
s 264
+ 265 1
s 168
* 267 112
s 268
= 266 269
imp 270 89
all 271
imp 272 89
* 1 269
+ 274 264
= 127 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 273 280
imp 281 89
imp 262 282
imp 247 283
all 284
all 285
imp 243 89
imp 286 287
imp 288 89
imp 289 89
imp 243 290
imp 291 89
imp 292 89
all 293
imp 294 89
imp 295 89
all 296
imp 297 89
all 298
+ 51 1
= 300 6
imp 301 89
all 302
imp 303 89
all 304
= 300 17
imp 306 89
all 307
imp 308 89
= 300 5
imp 310 89
all 311
imp 312 89
= 300 69
imp 314 89
all 315
imp 316 89
imp 313 317
imp 309 318
all 319
all 320
* 112 1
= 322 17
imp 323 89
all 324
imp 325 89
= 322 69
imp 327 89
all 328
imp 329 89
imp 326 330
all 331
all 332
all 333
imp 173 108
all 335
all 336
= 25 69
imp 338 89
all 339
imp 340 89
imp 313 341
all 342
all 343
= 8 112
imp 345 89
all 346
imp 347 89
= 59 17
imp 349 89
all 350
imp 351 89
imp 348 352
imp 313 353
all 354
imp 121 89
imp 355 356
imp 357 89
imp 358 89
imp 313 359
imp 360 89
imp 361 89
all 362
imp 363 89
all 364
all 365
s 112
= 7 367
imp 368 89
all 369
imp 370 89
* 367 1
+ 372 5
= 373 17
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
* 249 1
+ 386 5
= 387 127
imp 388 89
all 389
imp 390 89
imp 391 89
imp 253 392
imp 393 89
imp 394 262
all 395
all 396
all 397
all 398
imp 262 89
all 400
imp 401 89
all 402
all 403
all 404
imp 313 197
all 406
* 5 5
* 5 408
s 409
= 58 410
imp 411 89
all 412
imp 413 89
imp 313 414
all 415
* 112 17
* 417 59
* 148 70
= 418 419
all 420
all 421
all 422
all 423
= 300 127
imp 425 89
all 426
imp 427 89
= 8 127
imp 429 89
all 430
imp 431 89
= 59 263
imp 433 89
all 434
imp 435 89
imp 432 436
imp 313 437
all 438
= 25 112
imp 440 89
all 441
imp 442 89
* 168 263
s 444
* 445 5
* 367 263
s 447
* 448 1
s 449
= 446 450
imp 451 89
all 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 219 457
imp 443 458
imp 439 459
imp 428 460
all 461
all 462
all 463
all 464
s 70
* 5 466
+ 467 1
* 17 468
s 469
s 69
* 471 466
= 470 472
all 473
all 474
all 475
= 59 112
imp 477 89
all 478
imp 479 89
imp 204 480
imp 313 481
all 482
= 7 112
imp 484 89
all 485
imp 486 89
* 6 127
s 488
* 489 1
* 367 127
s 491
* 492 17
s 493
= 490 494
imp 495 89
all 496
imp 497 89
imp 487 498
all 499
imp 500 89
all 501
imp 502 89
imp 483 503
imp 309 504
all 505
all 506
s 372
+ 417 5
* 508 509
+ 17 510
* 1 509
+ 512 17
* 513 367
+ 514 5
= 511 515
all 516
all 517
all 518
all 519
= 169 492
imp 521 89
all 522
imp 523 89
* 1 492
+ 525 17
= 263 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 524 531
imp 532 89
* 492 1
= 534 5
imp 535 89
all 536
imp 537 89
+ 263 5
= 539 526
imp 540 89
all 541
imp 542 89
imp 543 89
imp 524 544
imp 545 89
imp 538 546
imp 533 547
all 548
all 549
all 550
all 551
all 552
= 300 112
imp 554 89
all 555
imp 556 89
= 59 127
imp 558 89
all 559
imp 560 89
imp 348 561
imp 313 562
all 563
= 5 526
imp 565 89
all 566
imp 567 89
imp 568 89
imp 524 569
imp 570 89
= 169 263
imp 572 89
all 573
imp 574 89
v n6
* 168 576
s 577
= 7 578
imp 579 89
all 580
imp 581 89
v n7
* 1 578
+ 584 5
= 583 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 582 590
imp 591 89
= 112 585
imp 593 89
all 594
imp 595 89
imp 596 89
imp 582 597
imp 598 89
imp 592 599
imp 575 600
all 601
all 602
imp 603 89
imp 571 604
imp 605 89
imp 606 89
all 607
imp 608 89
imp 348 609
imp 564 610
imp 557 611
all 612
all 613
all 614
all 615
imp 262 432
all 617
all 618
all 619
all 620
s 127
+ 622 1
s 263
= 623 624
imp 625 89
all 626
imp 627 89
* 622 5
+ 629 112
= 630 263
* 622 1
+ 632 17
= 633 263
imp 634 204
imp 631 635
imp 628 636
all 637
all 638
all 639
all 640
all 641
all 642
= 169 367
imp 644 89
all 645
imp 646 89
+ 372 17
= 648 127
imp 649 89
all 650
imp 651 89
imp 652 89
imp 647 653
imp 654 89
= 373 127
imp 656 89
all 657
imp 658 89
imp 659 89
imp 371 660
imp 661 89
imp 662 104
imp 655 663
all 664
all 665
all 666
all 667
imp 262 394
all 669
all 670
all 671
all 672
= 7 492
imp 674 89
all 675
imp 676 89
+ 525 5
= 263 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 104
imp 533 686
all 687
all 688
all 689
all 690
all 691
= 128 5
imp 693 89
all 694
imp 695 89
* 168 127
s 697
= 7 698
imp 699 89
all 700
imp 701 89
* 1 698
+ 703 5
= 112 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
imp 592 711
imp 575 712
all 713
all 714
imp 715 89
all 716
imp 717 89
imp 696 718
imp 355 719
imp 313 720
all 721
all 722
all 723
all 724
+ 367 1
s 629
= 726 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 112
= 17 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
= 169 576
imp 741 89
all 742
imp 743 89
* 168 583
s 745
= 7 746
imp 747 89
all 748
imp 749 89
v n8
* 1 746
+ 752 5
= 751 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 750 758
imp 759 89
imp 760 262
imp 744 761
all 762
all 763
imp 764 89
imp 740 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
all 773
all 774
all 775
all 776
* 168 751
s 778
= 7 779
imp 780 89
all 781
imp 782 89
v n9
* 1 779
+ 785 5
= 784 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 783 791
imp 792 89
imp 793 592
imp 575 794
all 795
all 796
= 169 112
imp 798 89
all 799
imp 800 89
= 263 704
imp 802 89
all 803
imp 804 89
imp 805 89
imp 702 806
imp 807 89
imp 808 592
imp 801 809
imp 797 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
* 5 583
s 819
+ 820 1
= 821 269
imp 822 89
all 823
imp 824 89
+ 274 819
= 127 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 825 831
imp 832 89
imp 262 833
imp 744 834
all 835
all 836
imp 740 89
imp 837 838
imp 839 89
imp 840 89
imp 243 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
s 576
= 169 850
imp 851 89
all 852
imp 853 89
imp 854 834
all 855
all 856
* 112 263
s 858
+ 859 1
s 622
* 861 5
s 862
= 860 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 858
= 17 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
imp 876 89
imp 857 877
imp 878 89
imp 879 89
imp 243 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 849 888
all 889
all 890
all 891
imp 849 89
all 893
imp 894 89
all 895
all 896
= 70 5
imp 898 89
all 899
imp 900 89
imp 192 108
imp 901 902
all 903
all 904
* 5 576
s 906
+ 907 1
= 908 269
imp 909 89
all 910
imp 911 89
+ 274 906
= 127 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 912 918
imp 919 89
imp 262 920
imp 247 921
all 922
all 923
= 726 230
imp 925 89
all 926
imp 927 89
+ 235 112
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 936 89
imp 924 937
imp 938 89
imp 939 89
imp 243 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
= 1 51
imp 948 949
all 950
all 951
= 726 863
imp 953 89
all 954
imp 955 89
+ 868 112
= 17 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 956 962
imp 963 89
imp 964 89
imp 857 965
imp 966 89
imp 967 89
imp 243 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
= 169 583
imp 977 89
all 978
imp 979 89
* 5 751
s 981
+ 982 1
= 983 269
imp 984 89
all 985
imp 986 89
+ 274 981
= 127 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 262 995
imp 980 996
all 997
all 998
* 624 5
s 1000
= 726 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 112
= 17 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
imp 1014 89
imp 999 1015
imp 1016 89
imp 1017 89
imp 243 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
* 1 112
= 5 1027
imp 1028 89
imp 1026 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 976 1034
all 1035
all 1036
all 1037
= 623 1001
imp 1039 89
all 1040
imp 1041 89
+ 1006 127
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 999 1051
imp 1052 89
imp 1053 89
imp 243 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1026 104
imp 1062 1063
all 1064
all 1065
all 1066
all 1067
* 5 784
s 1069
+ 1070 1
= 1071 269
imp 1072 89
all 1073
imp 1074 89
+ 274 1069
= 127 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1075 1081
imp 1082 89
imp 262 1083
imp 744 1084
all 1085
all 1086
imp 1087 838
imp 1088 89
imp 1089 89
imp 243 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
+ 751 576
= 169 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 1084
all 1104
all 1105
* 263 112
s 1107
+ 1108 1
+ 576 127
s 1110
* 1111 5
s 1112
= 1109 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 1107
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 89
imp 1106 1127
imp 1128 89
imp 1129 89
imp 243 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1098 1138
all 1139
all 1140
imp 849 1141
all 1142
all 1143
all 1144
= 169 751
imp 1146 89
all 1147
imp 1148 89
imp 1149 1084
all 1150
all 1151
* 850 5
s 1153
= 623 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 127
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
imp 1167 89
imp 1152 1168
imp 1169 89
imp 1170 89
imp 243 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 980 1084
all 1180
all 1181
imp 1182 1015
imp 1183 89
imp 1184 89
imp 243 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 901
imp 1179 1194
imp 132 1195
all 1196
all 1197
all 1198
all 1199
all 1200
imp 849 313
all 1202
all 1203
imp 313 1204
all 1205
= 300 263
imp 1207 89
all 1208
imp 1209 89
imp 1193 108
imp 1179 1211
imp 132 1212
imp 1210 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 228 263
imp 1220 89
all 1221
imp 1222 89
= 127 0
= 112 0
= 17 0
imp 1225 1226
imp 1225 89
= 17 51
imp 1228 1229
imp 1230 89
imp 1227 1231
imp 1232 89
imp 1224 1233
= 127 51
= 17 112
imp 1235 1236
v n10
* 5 1238
s 1239
+ 1240 1
= 1241 269
imp 1242 89
all 1243
imp 1244 89
+ 274 1239
= 127 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
imp 262 1253
imp 1149 1254
all 1255
all 1256
= 726 1154
imp 1258 89
all 1259
imp 1260 89
+ 1159 112
= 17 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1261 1267
imp 1268 89
imp 1269 89
imp 1257 1270
imp 1271 89
imp 1272 89
imp 243 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
+ 624 1
= 1282 5
imp 1283 89
all 1284
imp 1285 89
imp 1281 1286
all 1287
= 6 127
v n11
* 5 1290
s 1291
+ 1292 1
= 1293 269
imp 1294 89
all 1295
imp 1296 89
+ 274 1291
= 127 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1297 1303
imp 1304 89
imp 262 1305
imp 744 1306
all 1307
all 1308
imp 1309 838
imp 1310 89
imp 1311 89
imp 243 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 8 576
imp 1321 89
all 1322
imp 1323 89
imp 1320 1324
imp 1289 1325
all 1326
all 1327
imp 1328 89
imp 557 1329
imp 1330 89
imp 1228 1331
imp 1332 89
imp 1288 1333
imp 1334 89
imp 1335 89
imp 1227 1336
imp 1337 89
imp 1223 1338
imp 1339 89
imp 1237 1340
imp 1341 89
imp 1342 89
imp 1234 1343
imp 1344 89
= 623 5
imp 1346 89
all 1347
imp 1348 89
imp 117 1349
imp 1349 117
imp 1351 89
imp 1350 1352
imp 1353 89
imp 1098 1354
imp 1345 1355
imp 1223 1356
all 1357
all 1358
all 1359
all 1360
all 1361
imp 432 801
imp 801 432
hyp
imp 1349 89
imp 1286 89
= 8 263
imp 1368 89
all 1369
imp 1370 89
imp 1367 1371
spec 225 112 1365
spec 1372 1 1373
= 169 17
imp 1375 89
all 1376
imp 1377 89
spec 181 5 1365
= 726 127
imp 1380 89
all 1381
imp 1382 89
= 726 5
imp 1384 89
all 1385
imp 1386 89
imp 696 1387
imp 1383 1388
= 623 17
imp 1390 89
all 1391
imp 1392 89
imp 108 1349
imp 1393 1394
all 1395
spec 125 6 1365
spec 1396 17 1397
spec 1389 5 1398
mp 801 1399 1365
= 228 576
imp 1401 89
all 1402
imp 1403 89
= 263 0
imp 1224 1225
imp 1224 89
= 112 51
imp 1407 1408
imp 1409 89
imp 1406 1410
imp 1411 89
imp 1405 1412
= 263 51
= 112 127
imp 1414 1415
= 169 784
imp 1417 89
all 1418
imp 1419 89
imp 1420 1306
all 1421
all 1422
s 583
* 1424 5
s 1425
= 726 1426
imp 1427 89
all 1428
imp 1429 89
* 1 1426
+ 1431 112
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1430 1437
imp 1438 89
imp 1439 89
imp 1423 1440
imp 1441 89
imp 1442 89
imp 243 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
+ 850 1
= 1452 5
imp 1453 89
all 1454
imp 1455 89
imp 1451 1456
all 1457
= 6 263
v n12
* 5 1460
s 1461
+ 1462 1
= 1463 269
imp 1464 89
all 1465
imp 1466 89
+ 274 1461
= 127 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1467 1473
imp 1474 89
imp 262 1475
imp 744 1476
all 1477
all 1478
imp 1479 838
imp 1480 89
imp 1481 89
imp 243 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
= 8 583
imp 1491 89
all 1492
imp 1493 89
imp 1490 1494
imp 1459 1495
all 1496
all 1497
imp 1498 89
imp 428 1499
imp 1500 89
imp 1407 1501
imp 1502 89
imp 1458 1503
imp 1504 89
imp 1505 89
imp 1406 1506
imp 1507 89
imp 1404 1508
imp 1509 89
imp 1416 1510
imp 1511 89
imp 1512 89
imp 1413 1513
imp 1514 89
imp 980 1254
all 1516
all 1517
imp 1518 1015
imp 1519 89
imp 1520 89
imp 243 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 132 1286
imp 1286 132
imp 1531 89
imp 1530 1532
imp 1533 89
imp 1529 1534
imp 1515 1535
imp 1404 1536
= 228 583
imp 1538 89
all 1539
imp 1540 89
= 576 0
imp 1405 1224
imp 1405 89
imp 1544 1235
imp 1545 89
imp 1543 1546
imp 1547 89
imp 1542 1548
= 576 51
= 127 263
imp 1550 1551
= 169 1238
imp 1553 89
all 1554
imp 1555 89
imp 1556 1476
all 1557
all 1558
s 751
* 1560 5
s 1561
= 726 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 112
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1559 1576
imp 1577 89
imp 1578 89
imp 243 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
+ 1424 1
= 1588 5
imp 1589 89
all 1590
imp 1591 89
imp 1587 1592
all 1593
= 6 576
v n13
* 5 1596
s 1597
+ 1598 1
= 1599 269
imp 1600 89
all 1601
imp 1602 89
+ 274 1597
= 127 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 262 1611
imp 744 1612
all 1613
all 1614
imp 1615 838
imp 1616 89
imp 1617 89
imp 243 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 8 751
imp 1627 89
all 1628
imp 1629 89
imp 1626 1630
imp 1595 1631
all 1632
all 1633
imp 1634 89
imp 1210 1635
imp 1636 89
imp 1544 1637
imp 1638 89
imp 1594 1639
imp 1640 89
imp 1641 89
imp 1543 1642
imp 1643 89
imp 1541 1644
imp 1645 89
imp 1552 1646
imp 1647 89
imp 1648 89
imp 1549 1649
imp 1650 89
+ 263 1
= 1652 17
imp 1653 89
all 1654
imp 1655 89
imp 1656 1456
imp 1456 1656
imp 1658 89
imp 1657 1659
imp 1660 89
imp 1320 1661
imp 1651 1662
imp 1541 1663
all 1664
= 228 751
imp 1666 89
all 1667
imp 1668 89
= 583 0
imp 1542 1226
imp 1542 89
imp 1672 1229
imp 1673 89
imp 1671 1674
imp 1675 89
imp 1670 1676
= 583 51
= 17 576
imp 1678 1679
imp 1149 1612
all 1681
all 1682
imp 1683 1270
imp 1684 89
imp 1685 89
imp 243 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
+ 1560 1
= 1695 5
imp 1696 89
all 1697
imp 1698 89
imp 1694 1699
all 1700
v n14
* 5 1702
s 1703
+ 1704 1
= 1705 269
imp 1706 89
all 1707
imp 1708 89
+ 274 1703
= 127 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 262 1717
imp 744 1718
all 1719
all 1720
imp 1721 838
imp 1722 89
imp 1723 89
imp 243 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
= 8 784
imp 1733 89
all 1734
imp 1735 89
imp 1732 1736
imp 1289 1737
all 1738
all 1739
imp 1740 89
imp 557 1741
imp 1742 89
imp 1672 1743
imp 1744 89
imp 1701 1745
imp 1746 89
imp 1747 89
imp 1671 1748
imp 1749 89
imp 1669 1750
imp 1751 89
imp 1680 1752
imp 1753 89
imp 1754 89
imp 1677 1755
imp 1756 89
imp 117 1592
imp 1592 117
imp 1759 89
imp 1758 1760
imp 1761 89
imp 1490 1762
imp 1757 1763
imp 1669 1764
all 1765
all 1766
= 228 784
imp 1768 89
all 1769
imp 1770 89
= 751 0
imp 1772 1233
= 751 51
imp 1774 1236
imp 1149 1718
all 1776
all 1777
imp 1778 1270
imp 1779 89
imp 1780 89
imp 243 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 1286
all 1790
v n15
* 5 1792
s 1793
+ 1794 1
= 1795 269
imp 1796 89
all 1797
imp 1798 89
+ 274 1793
= 127 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1799 1805
imp 1806 89
imp 262 1807
imp 744 1808
all 1809
all 1810
imp 1811 838
imp 1812 89
imp 1813 89
imp 243 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 1324
imp 1289 1823
all 1824
all 1825
imp 1826 89
imp 557 1827
imp 1828 89
imp 1228 1829
imp 1830 89
imp 1791 1831
imp 1832 89
imp 1833 89
imp 1227 1834
imp 1835 89
imp 1771 1836
imp 1837 89
imp 1775 1838
imp 1839 89
imp 1840 89
imp 1773 1841
imp 1842 89
imp 1626 1354
imp 1843 1844
imp 1771 1845
all 1846
all 1847
all 1848
spec 1361 127 1365
spec 1849 112 1850
spec 1767 17 1851
spec 1665 5 1852
spec 1537 1 1853
mp 1223 1854 1365
mp 1345 1855 1365
mp 1098 1856 1365
mp 1351 1365 1365
intro 1858
intro 1859
mp 1353 1857 1860
intro 1861
dne 1862
mp 1349 1863 1365
mp 117 1400 1864
mp 1378 1379 1865
intro 1866
mp 1366 1374 1867
intro 1868
mp 1364 1365 1869
imp 117 89
imp 696 89
= 7 127
imp 1873 89
all 1874
imp 1875 89
imp 1872 1876
spec 221 17 1365
spec 1877 5 1878
= 623 127
imp 1880 89
all 1881
imp 1882 89
spec 181 112 1365
= 1282 17
imp 1885 89
all 1886
imp 1887 89
imp 108 1286
imp 1888 1889
= 1452 17
imp 1891 89
all 1892
imp 1893 89
imp 108 1456
imp 1894 1895
all 1896
spec 125 367 1365
spec 1897 1 1898
spec 1890 112 1899
mp 1350 1365 1365
intro 1901
intro 1902
mp 1353 1857 1903
intro 1904
dne 1905
mp 117 1906 1365
mp 1349 1900 1907
mp 432 1908 1365
mp 1883 1884 1909
intro 1910
mp 1871 1879 1911
intro 1912
mp 1363 1870 1913
intro 1914
intro 1915
intro 1916
intro 1917
gen 1918
gen 1919
gen 1920
gen 1921
gen 1922
intro 1923
imp 1281 89
all 1925
imp 1320 89
all 1927
imp 1928 89
spec 896 127 1365
spec 1929 17 1930
= 1588 17
imp 1932 89
all 1933
imp 1934 89
imp 108 1592
imp 1935 1936
all 1937
spec 125 622 1365
spec 1938 1 1939
spec 1896 5 1940
mp 1512 1365 1365
intro 1942
intro 1943
mp 1514 1365 1944
intro 1945
dne 1946
mp 1509 1365 1365
intro 1948
intro 1949
mp 1511 1947 1950
intro 1951
dne 1952
mp 1404 1953 1365
mp 1505 1365 1365
intro 1955
intro 1956
mp 1507 1954 1957
intro 1958
dne 1959
mp 1458 1365 1365
intro 1961
intro 1962
mp 1504 1960 1963
intro 1964
dne 1965
spec 1457 1 1966
mp 1281 1967 1365
mp 1286 1941 1968
imp 1518 1051
imp 1970 89
imp 1971 89
imp 243 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
= 300 576
imp 1981 89
all 1982
imp 1983 89
= 300 583
imp 1985 89
all 1986
imp 1987 89
= 1652 127
imp 1989 89
all 1990
imp 1991 89
= 623 1426
imp 1993 89
all 1994
imp 1995 89
+ 1431 127
= 17 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1996 2002
imp 2003 89
imp 2004 89
imp 1423 2005
imp 2006 89
imp 2007 89
imp 243 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 1149 1306
all 2017
all 2018
imp 2019 1270
imp 2020 89
imp 2021 89
imp 243 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 108
imp 2016 2031
imp 1992 2032
imp 1988 2033
= 300 751
imp 2035 89
all 2036
imp 2037 89
+ 576 1
= 2039 263
imp 2040 89
all 2041
imp 2042 89
= 623 1562
imp 2044 89
all 2045
imp 2046 89
+ 1567 127
= 17 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
imp 2055 89
imp 1559 2056
imp 2057 89
imp 2058 89
imp 243 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 1420 1476
all 2068
all 2069
imp 2070 1440
imp 2071 89
imp 2072 89
imp 243 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 108
imp 2067 2082
imp 2043 2083
imp 2038 2084
all 2085
= 300 784
imp 2087 89
all 2088
imp 2089 89
+ 583 1
= 2091 112
imp 2092 89
all 2093
imp 2094 89
= 169 1290
imp 2096 89
all 2097
imp 2098 89
imp 2099 1612
all 2100
all 2101
s 784
* 2103 5
s 2104
= 623 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 127
= 17 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
imp 2118 89
imp 2102 2119
imp 2120 89
imp 2121 89
imp 243 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 980 1612
all 2131
all 2132
imp 2133 1015
imp 2134 89
imp 2135 89
imp 243 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 108
imp 2130 2145
imp 2095 2146
imp 2090 2147
all 2148
all 2149
= 300 1238
imp 2151 89
all 2152
imp 2153 89
imp 1778 1168
imp 2155 89
imp 2156 89
imp 243 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 980 1718
all 2166
all 2167
imp 2168 1015
imp 2169 89
imp 2170 89
imp 243 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 108
imp 2165 2180
imp 132 2181
imp 2154 2182
all 2183
all 2184
all 2185
spec 1218 263 1365
spec 2186 112 2187
spec 2150 17 2188
spec 2086 1 2189
spec 2034 5 2190
= 300 51
imp 2192 89
all 2193
imp 2194 89
imp 313 313
imp 2195 2196
imp 108 313
imp 309 2198
all 2199
spec 125 51 1365
spec 2200 51 2201
spec 2197 263 2202
spec 304 0 1365
mp 2195 2203 2204
= 300 227
imp 2206 89
all 2207
imp 2208 89
= 228 5
imp 2210 89
all 2211
imp 2212 89
imp 2213 313
imp 2209 2214
spec 2200 227 2201
spec 2215 263 2216
spec 102 51 1365
mp 2209 2217 2218
mp 1404 2219 1365
mp 1984 2205 2220
mp 1984 2191 2221
mp 132 2222 1365
mp 1281 2223 1365
mp 1980 2224 1365
mp 204 1969 2225
mp 1888 1365 2226
intro 2227
gen 2228
mp 1926 1931 2229
intro 2230
dne 2231
intro 2232
mp 1350 1365 2233
imp 801 89
imp 1387 89
imp 2236 348
spec 225 5 1365
spec 2237 17 2238
= 112 193
imp 2240 89
all 2241
spec 406 17 1365
mp 1342 1365 1365
intro 2244
intro 2245
mp 1344 1365 2246
intro 2247
dne 2248
mp 1339 1365 1365
intro 2250
intro 2251
mp 1341 2249 2252
intro 2253
dne 2254
mp 1223 2255 1365
mp 1335 1365 1365
intro 2257
intro 2258
mp 1337 2256 2259
intro 2260
dne 2261
mp 1332 1365 1365
intro 2263
intro 2264
mp 1334 2262 2265
intro 2266
dne 2267
mp 1228 2268 1365
mp 557 1365 1365
intro 2270
intro 2271
mp 1330 2269 2272
intro 2273
dne 2274
mp 557 2243 2275
imp 1490 89
all 2277
imp 2278 89
spec 896 263 1365
spec 2279 1 2280
= 1452 576
imp 2282 89
all 2283
imp 2284 89
spec 181 263 1365
= 113 576
imp 2287 89
all 2288
imp 2289 89
= 1452 112
imp 2291 89
all 2292
imp 2293 89
= 1588 127
imp 2295 89
all 2296
imp 2297 89
imp 696 1592
imp 2298 2299
= 1695 17
imp 2301 89
all 2302
imp 2303 89
imp 108 1699
imp 2304 2305
all 2306
spec 125 624 1365
spec 2307 17 2308
spec 2300 263 2309
mp 2294 2310 1365
= 128 17
imp 2312 89
all 2313
imp 2314 89
imp 108 696
imp 2315 2316
= 1652 5
imp 2318 89
all 2319
imp 2320 89
imp 108 2321
imp 1656 2322
all 2323
spec 125 17 1365
spec 2324 1 2325
spec 2317 263 2326
= 1282 1154
imp 2328 89
all 2329
imp 2330 89
+ 1159 263
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2331 2337
imp 2338 89
imp 2339 89
imp 2019 2340
imp 2341 89
imp 2342 89
imp 243 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
= 1652 112
imp 2352 89
all 2353
imp 2354 89
= 1452 1426
imp 2356 89
all 2357
imp 2358 89
+ 1431 576
= 17 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2359 2365
imp 2366 89
imp 2367 89
imp 2070 2368
imp 2369 89
imp 2370 89
imp 243 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 980 1476
all 2380
all 2381
imp 2382 1015
imp 2383 89
imp 2384 89
imp 243 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 696
imp 2379 2394
imp 2355 2395
imp 2038 2396
= 2039 127
imp 2398 89
all 2399
imp 2400 89
imp 1556 1612
all 2402
all 2403
imp 2404 2056
imp 2405 89
imp 2406 89
imp 243 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 1694 108
imp 2415 2416
imp 2401 2417
imp 2090 2418
all 2419
imp 2099 1718
all 2421
all 2422
imp 2423 2119
imp 2424 89
imp 2425 89
imp 243 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 2180
imp 2095 2435
imp 2154 2436
all 2437
all 2438
= 300 1290
imp 2440 89
all 2441
imp 2442 89
imp 1149 1808
all 2444
all 2445
imp 2446 1168
imp 2447 89
imp 2448 89
imp 243 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 980 1808
all 2458
all 2459
imp 2460 1015
imp 2461 89
imp 2462 89
imp 243 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 108
imp 2457 2472
imp 132 2473
imp 2443 2474
all 2475
all 2476
all 2477
spec 1218 576 1365
spec 2478 112 2479
spec 2439 5 2480
spec 2420 17 2481
spec 2397 1 2482
spec 2197 576 2202
mp 2195 2484 2204
spec 2215 576 2216
mp 2209 2486 2218
mp 1541 2487 1365
mp 1988 2485 2488
mp 1988 2483 2489
= 623 168
imp 2491 89
all 2492
imp 2493 89
= 1282 6
imp 2495 89
all 2496
imp 2497 89
imp 2498 2321
spec 336 112 1365
spec 2499 5 2500
subst 1286 127 6 1365 1365
mp 2494 2501 2502
mp 2315 2490 2503
mp 2351 2504 1365
mp 1320 2505 1365
mp 121 2327 2506
= 168 263
imp 2393 1494
imp 2508 2509
mp 1648 1365 1365
intro 2511
intro 2512
mp 1650 1365 2513
intro 2514
dne 2515
mp 1645 1365 1365
intro 2517
intro 2518
mp 1647 2516 2519
intro 2520
dne 2521
mp 1541 2522 1365
mp 1641 1365 1365
intro 2524
intro 2525
mp 1643 2523 2526
intro 2527
dne 2528
mp 1638 1365 1365
intro 2530
intro 2531
mp 1640 2529 2532
intro 2533
dne 2534
mp 1544 2535 1365
mp 1634 1365 1365
intro 2537
intro 2538
mp 1636 2536 2539
intro 2540
dne 2541
spec 1633 5 2542
spec 2510 1 2543
= 1 263
refl 127
law 2546
subst 2545 127 6 1365 2547
mp 1289 2544 2548
mp 1320 2549 1365
mp 1324 2507 2550
mp 2290 2311 2551
mp 2285 2286 2552
mp 89 1365 2553
intro 2554
gen 2555
mp 1928 2281 2556
intro 2557
dne 2558
mp 89 1365 2559
intro 2560
gen 2561
mp 2242 2276 2562
intro 2563
dne 2564
intro 2565
mp 2235 2239 2566
mp 117 1365 2567
intro 2568
= 1 112
mp 1227 1365 1365
intro 2571
intro 2572
mp 1337 2256 2573
intro 2574
dne 2575
mp 1225 2576 1365
refl 17
law 2578
subst 2570 17 0 2577 2579
spec 97 5 1365
subst 348 0 17 2580 2581
mp 117 1365 2582
intro 2583
mp 1228 2569 2584
intro 2585
dne 2586
intro 2587
mp 1351 2234 2588
intro 2589
intro 2590
intro 2591
intro 2592
gen 2593
gen 2594
gen 2595
gen 2596
gen 2597
mp 1362 1924 2598
intro 2599
= 322 5
imp 2601 89
all 2602
imp 2603 89
imp 192 121
imp 2604 2605
spec 904 5 1365
spec 2606 1 2607
imp 1420 1254
all 2609
all 2610
= 1282 1426
imp 2612 89
all 2613
imp 2614 89
+ 1431 263
= 17 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 89
imp 2611 2624
imp 2625 89
imp 2626 89
imp 243 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 1281 2604
imp 2635 2636
imp 1992 2637
imp 1556 1306
all 2639
all 2640
imp 2641 2056
imp 2642 89
imp 2643 89
imp 243 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 1451 901
imp 2652 2653
imp 2043 2654
all 2655
imp 2099 1476
all 2657
all 2658
imp 2659 2119
imp 2660 89
imp 2661 89
imp 243 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2393 901
imp 2670 2671
imp 2095 2672
all 2673
all 2674
imp 1683 1168
imp 2676 89
imp 2677 89
imp 243 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2144 901
imp 2686 2687
imp 132 2688
all 2689
all 2690
all 2691
spec 1200 127 1365
spec 2692 112 2693
spec 2675 17 2694
spec 2656 5 2695
spec 2638 1 2696
mp 132 2697 1365
mp 1179 2698 1365
mp 1193 2699 1365
mp 901 2608 2700
= 0 1
imp 2702 89
imp 313 2703
spec 189 0 1365
spec 2704 1 2705
imp 1281 313
imp 1320 313
all 2708
spec 1205 127 1365
mp 1210 2710 1365
spec 2709 17 2711
spec 2707 1 2712
mp 1193 2713 1365
mp 313 2706 2714
= 1 5
refl 1
law 2717
subst 2716 1 0 1365 2718
mp 2702 2715 2719
intro 2720
mp 192 2701 2721
intro 2722
intro 2723
intro 2724
intro 2725
gen 2726
gen 2727
gen 2728
gen 2729
gen 2730
mp 1219 2600 2731
intro 2732
imp 976 313
all 2734
imp 1203 2735
all 2736
imp 948 313
all 2738
ind 1203
imp 247 834
all 2741
all 2742
imp 2743 937
imp 2744 89
imp 2745 89
imp 243 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 949
spec 951 5 1365
spec 2755 1 2756
mp 948 2757 1365
subst 2716 1 51 2758 2718
spec 92 51 1365
subst 313 51 1 2759 2760
intro 2761
gen 2762
mp 2739 2740 2763
= 169 1424
imp 2765 89
all 2766
imp 2767 89
imp 2768 996
all 2769
all 2770
s 624
* 2772 5
s 2773
= 726 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 112
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
imp 2787 89
imp 2771 2788
imp 2789 89
imp 2790 89
imp 243 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 1152 1270
imp 2800 89
imp 2801 89
imp 243 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
* 1 127
= 5 2811
imp 2812 89
imp 2810 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2799 2818
imp 854 1084
all 2820
all 2821
imp 2822 965
imp 2823 89
imp 2824 89
imp 243 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
* 1 263
= 5 2834
imp 2835 89
imp 1529 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2833 2841
all 2842
spec 1037 17 1365
spec 2843 5 2844
spec 2819 1 2845
mp 976 2846 1365
= 1 17
mp 1028 1365 1365
intro 2849
intro 2850
mp 1030 1365 2851
intro 2852
dne 2853
refl 5
law 2855
subst 2848 5 1027 2854 2856
spec 320 1 1365
spec 319 112 2858
imp 2810 313
spec 2860 1 1365
mp 1026 1365 1365
intro 2862
intro 2863
mp 1030 1365 2864
intro 2865
dne 2866
mp 1026 2861 2867
mp 313 2859 2868
mp 428 2869 1365
subst 313 1027 5 2857 2870
mp 309 1365 2871
intro 2872
gen 2873
mp 1033 2847 2874
intro 2875
dne 2876
intro 2877
gen 2878
intro 2879
gen 2880
mp 2737 2764 2881
intro 2882
gen 2883
mp 1206 2733 2884
intro 2885
* 127 1
= 2887 112
imp 2888 89
all 2889
imp 2890 89
* 263 1
= 2892 5
imp 2893 89
all 2894
imp 2895 89
imp 1423 2624
imp 2897 89
imp 2898 89
imp 243 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
* 576 112
s 2908
+ 2909 1
= 2910 1426
imp 2911 89
all 2912
imp 2913 89
+ 1431 2908
= 17 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2914 2920
imp 2921 89
imp 2922 89
imp 1423 2923
imp 2924 89
imp 2925 89
imp 243 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
* 583 127
s 2935
+ 2936 1
= 2937 1562
imp 2938 89
all 2939
imp 2940 89
+ 1567 2935
= 17 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2941 2947
imp 2948 89
imp 2949 89
imp 1559 2950
imp 2951 89
imp 2952 89
imp 243 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
* 127 5
= 2962 1
imp 1587 2963
imp 2961 2964
= 726 2105
imp 2966 89
all 2967
imp 2968 89
+ 2110 112
= 17 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
imp 2977 89
imp 2102 2978
imp 2979 89
imp 2980 89
imp 243 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 104
imp 2130 2990
all 2991
imp 2168 1051
imp 2993 89
imp 2994 89
imp 243 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 2179 104
imp 3003 3004
all 3005
all 3006
spec 1067 576 1365
spec 3007 127 3008
spec 2992 322 3009
spec 2965 17 3010
imp 575 1476
all 3012
all 3013
* 367 5
s 3015
= 2937 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 2935
= 17 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
imp 3029 89
imp 3014 3030
imp 3031 89
imp 3032 89
imp 243 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
+ 1290 583
= 169 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 1476
all 3047
all 3048
* 583 112
s 3050
+ 3051 1
+ 784 263
s 3053
* 3054 5
s 3055
= 3052 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 3050
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3069 89
imp 3049 3070
imp 3071 89
imp 3072 89
imp 243 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 2393 3081
+ 1460 576
= 169 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 1612
all 3088
all 3089
* 751 112
s 3091
+ 3092 1
+ 1238 127
s 3094
* 3095 5
s 3096
= 3093 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 3091
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
imp 3110 89
imp 3090 3111
imp 3112 89
imp 3113 89
imp 243 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 1626 3122
all 3123
= 1452 1562
imp 3125 89
all 3126
imp 3127 89
+ 1567 576
= 17 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3128 3134
imp 3135 89
imp 3136 89
imp 2641 3137
imp 3138 89
imp 3139 89
imp 243 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 2659 2978
imp 3149 89
imp 3150 89
imp 243 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
+ 1596 576
= 169 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 1718
all 3165
all 3166
+ 1290 127
s 3168
* 3169 5
s 3170
= 1109 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 1107
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 89
imp 3167 3185
imp 3186 89
imp 3187 89
imp 243 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 1732 3196
all 3197
all 3198
imp 3159 3199
imp 1103 1808
all 3201
all 3202
imp 3203 1127
imp 3204 89
imp 3205 89
imp 243 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 1822 3214
all 3215
all 3216
imp 1626 3217
all 3218
spec 1144 576 1365
spec 3219 263 3220
spec 3200 112 3221
mp 3148 3222 1365
spec 3124 5 3223
spec 3082 1 3224
mp 1320 3225 1365
subst 3041 539 127 1365 3226
mp 2934 3011 3227
mp 2907 3228 1365
= 322 322
= 2887 2962
imp 3231 89
spec 3232 1 1365
refl 322
law 3234
mp 3230 3233 3235
intro 3236
subst 2896 322 17 3229 3237
mp 2891 1365 3238
intro 3239
gen 3240
mp 1928 2281 3241
intro 3242
dne 3243
mp 326 1365 3244
intro 3245
gen 3246
mp 131 1365 3247
intro 3248
dne 3249
intro 3250
intro 3251
intro 3252
gen 3253
gen 3254
gen 3255
gen 3256
gen 3257
mp 1201 2886 3258
intro 3259
+ 751 850
= 169 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 1084
all 3266
all 3267
+ 576 622
s 3269
* 3270 5
s 3271
= 1109 3272
imp 3273 89
all 3274
imp 3275 89
* 1 3272
+ 3277 1107
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3276 3283
imp 3284 89
imp 3285 89
imp 3268 3286
imp 3287 89
imp 3288 89
imp 243 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 2833 3297
all 3298
imp 1140 3299
all 3300
imp 247 996
all 3302
all 3303
imp 3304 937
imp 3305 89
imp 3306 89
imp 243 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
+ 583 0
= 169 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 996
all 3321
all 3322
* 127 112
s 3324
+ 3325 1
+ 263 0
s 3327
* 3328 5
s 3329
= 3326 3330
imp 3331 89
all 3332
imp 3333 89
* 1 3330
+ 3335 3324
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3334 3341
imp 3342 89
imp 3343 89
imp 3323 3344
imp 3345 89
imp 3346 89
imp 243 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3315 3355
all 3356
ind 1140
+ 751 0
= 169 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 1084
all 3364
all 3365
+ 576 0
s 3367
* 3368 5
s 3369
= 726 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 112
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3383 89
imp 3366 3384
imp 3385 89
imp 3386 89
imp 243 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
= 1 69
= 70 17
imp 247 1084
all 3398
all 3399
imp 3400 937
imp 3401 89
imp 3402 89
imp 243 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 949
spec 951 112 1365
spec 3412 1 3413
mp 3315 3414 1365
subst 2716 1 51 3415 2718
spec 53 5 1365
subst 3397 51 1 3416 3417
refl 59
law 3419
subst 3396 59 5 3418 3420
imp 575 1084
all 3422
all 3423
= 1282 3016
imp 3425 89
all 3426
imp 3427 89
+ 3021 263
= 17 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3436 89
imp 3424 3437
imp 3438 89
imp 3439 89
imp 243 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
+ 17 0
+ 112 0
= 1 3450
add0 17
law 3452
refl 3449
law 3454
subst 3451 3449 17 3453 3455
subst 3448 17 3449 3456 1365
subst 3395 5 59 3421 3457
intro 3458
gen 3459
mp 3357 3358 3460
imp 2768 1254
all 3462
all 3463
imp 3464 2788
imp 3465 89
imp 3466 89
imp 243 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
* 1 576
= 5 3476
imp 3477 89
imp 2030 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3475 3483
imp 854 1306
all 3485
all 3486
imp 3487 965
imp 3488 89
imp 3489 89
imp 243 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
* 1 583
= 5 3499
imp 3500 89
imp 2393 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3498 3506
all 3507
spec 1037 127 1365
spec 3508 5 3509
spec 3484 1 3510
mp 2833 3511 1365
+ 784 1424
= 169 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 1254
all 3518
all 3519
* 576 127
s 3521
+ 3522 1
+ 583 624
s 3524
* 3525 5
s 3526
= 3523 3527
imp 3528 89
all 3529
imp 3530 89
* 1 3527
+ 3532 3521
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3531 3538
imp 3539 89
imp 3540 89
imp 3520 3541
imp 3542 89
imp 3543 89
imp 243 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
+ 1238 1560
= 169 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 1306
all 3558
all 3559
s 3261
* 3561 5
s 3562
= 726 3563
imp 3564 89
all 3565
imp 3566 89
* 1 3563
+ 3568 112
= 17 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
imp 3576 89
imp 3560 3577
imp 3578 89
imp 3579 89
imp 243 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
* 322 263
* 2962 576
= 3590 1
* 112 2834
* 127 906
= 3593 2887
subst 2848 5 2834 1365 2856
refl 3592
law 3596
subst 3594 2834 5 3595 3597
* 1 858
= 1 3593
= 3593 1
* 1027 263
* 5 127
* 3603 1
* 5 2887
= 3604 3605
spec 86 1 1365
spec 85 112 3607
spec 3606 263 3608
= 3590 3476
= 2887 2811
spec 66 112 1365
spec 3611 1 3612
refl 3589
law 3614
subst 3610 322 1027 3613 3615
= 1 3590
* 2962 1
* 127 59
= 3618 3619
* 263 5
* 3621 1
* 263 59
= 3622 3623
all 3624
spec 86 112 1365
spec 3625 1 3626
spec 3620 263 3627
subst 3617 3589 3592 3628 3615
subst 3601 3589 3602 3616 3629
subst 3601 3602 3599 3609 3630
subst 3600 3592 3599 3631 3597
subst 3591 3602 3599 3609 3616
subst 3591 3599 3592 3632 3633
subst 3591 3592 148 3598 3634
imp 575 1306
all 3636
all 3637
* 2935 784
s 3639
+ 3640 1
= 3641 3016
imp 3642 89
all 3643
imp 3644 89
+ 3021 3639
= 17 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3645 3651
imp 3652 89
imp 3653 89
imp 3638 3654
imp 3655 89
imp 3656 89
imp 243 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
s 133
+ 127 168
+ 263 112
s 3668
= 3669 1
+ 17 127
+ 51 3671
+ 263 367
= 1 3673
= 3673 1
+ 51 17
+ 127 3676
+ 51 112
+ 263 3678
= 3679 1
+ 51 133
+ 51 3668
= 3682 300
+ 1 263
= 1652 3684
spec 15 127 1365
spec 3685 17 3686
refl 3681
law 3688
subst 3683 133 3671 3687 3689
+ 263 300
+ 51 1652
= 3691 3692
+ 576 8
+ 5 2039
= 3694 3695
all 3696
spec 34 127 1365
spec 3697 51 3698
spec 3693 17 3699
subst 3680 3681 3672 3690 3700
= 3673 1652
= 367 1
+ 17 51
+ 1 112
= 113 3705
spec 15 17 1365
spec 3706 51 3707
+ 112 51
= 1 3709
= 3709 1
s 3449
s 3450
= 3713 193
refl 3712
law 3715
subst 3714 3449 17 3453 3716
addS 17 0
law 3718
subst 3711 3712 168 3717 3719
refl 3704
law 3721
subst 3710 3704 168 3720 3722
subst 3703 3704 3676 3708 3723
refl 3667
law 3725
subst 3702 168 3676 3724 3726
subst 3675 3677 3672 3701 3727
subst 3674 3667 3672 3728 3726
+ 3671 51
+ 112 263
+ 3731 51
= 3732 1
+ 51 127
+ 17 3734
+ 112 300
+ 51 113
= 3736 3737
+ 127 8
+ 5 128
= 3739 3740
all 3741
spec 34 17 1365
spec 3742 51 3743
spec 3738 127 3744
+ 127 51
+ 17 3746
+ 263 51
+ 112 3748
= 3749 113
spec 3685 51 3686
refl 3747
law 3752
subst 3750 3746 3734 3751 3753
+ 3731 1
+ 112 1652
= 3755 3756
+ 127 5
+ 3758 1
= 3759 3739
all 3760
spec 23 17 1365
spec 3761 127 3762
spec 3757 51 3763
subst 3733 3747 3735 3754 3764
subst 3733 3735 3672 3745 3765
s 3671
= 1 3732
+ 3671 0
s 3769
+ 3731 0
s 3771
= 3772 193
add0 3671
law 3774
refl 3770
law 3776
subst 3773 3769 3671 3775 3777
addS 3671 0
law 3779
subst 3733 3770 3767 3778 3780
refl 3730
law 3782
subst 3768 3730 3767 3781 3783
= 3669 193
refl 3666
law 3786
subst 3785 133 3671 3687 3787
subst 3670 3767 3730 3784 3788
subst 3670 3730 3672 3766 3789
subst 3670 3672 3667 3729 3790
+ 784 583
= 169 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 1254
all 3797
all 3798
+ 583 263
s 3800
* 3801 5
s 3802
= 2910 3803
imp 3804 89
all 3805
imp 3806 89
* 1 3803
+ 3808 2908
= 17 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3807 3814
imp 3815 89
imp 3816 89
imp 3799 3817
imp 3818 89
imp 3819 89
imp 243 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
+ 1238 751
= 169 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 1306
all 3834
all 3835
s 1099
* 3837 5
s 3838
= 726 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 112
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 89
imp 3836 3853
imp 3854 89
imp 3855 89
imp 243 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
s 3829
= 169 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 1306
all 3870
all 3871
* 112 784
s 3873
+ 3874 1
s 3837
* 3876 5
s 3877
= 3875 3878
imp 3879 89
all 3880
imp 3881 89
* 1 3878
+ 3883 3873
= 17 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3882 3889
imp 3890 89
imp 3891 89
imp 3872 3892
imp 3893 89
imp 3894 89
imp 243 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3864 3903
imp 854 1476
all 3905
all 3906
* 112 1238
s 3908
+ 3909 1
= 3910 863
imp 3911 89
all 3912
imp 3913 89
+ 868 3908
= 17 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3914 3920
imp 3921 89
imp 3922 89
imp 3907 3923
imp 3924 89
imp 3925 89
imp 243 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 1490 3934
all 3935
spec 891 263 1365
spec 3936 133 3937
spec 3904 322 3938
= 3052 3839
imp 3940 89
all 3941
imp 3942 89
+ 3844 3050
= 17 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3943 3949
imp 3950 89
imp 3951 89
imp 3836 3952
imp 3953 89
imp 3954 89
imp 243 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 2030 3963
spec 3964 1 1365
mp 1529 3965 1365
mp 3828 3939 3966
subst 3665 3666 3667 3791 3967
subst 3588 3589 148 3635 3968
intro 3969
mp 2835 1365 1365
intro 3971
intro 3972
mp 2837 1365 3973
intro 3974
dne 3975
mp 2835 3970 3976
intro 3977
mp 1529 1365 1365
intro 3979
intro 3980
mp 2837 1365 3981
intro 3982
dne 3983
mp 1529 3978 3984
intro 3985
mp 2838 3986 1365
mp 3552 1365 3987
intro 3988
gen 3989
mp 2840 3512 3990
intro 3991
dne 3992
intro 3993
gen 3994
intro 3995
gen 3996
mp 3301 3461 3997
intro 3998
gen 3999
gen 4000
gen 4001
mp 1145 3260 4002
intro 4003
= 623 2774
imp 4005 89
all 4006
imp 4007 89
+ 2779 127
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4008 4014
imp 4015 89
imp 4016 89
imp 2771 4017
imp 4018 89
imp 4019 89
imp 243 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 2799 104
imp 4028 4029
all 4030
all 4031
imp 1066 4032
all 4033
= 623 230
imp 4035 89
all 4036
imp 4037 89
+ 235 127
= 17 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4038 4044
imp 4045 89
imp 4046 89
imp 2743 4047
imp 4048 89
imp 4049 89
imp 243 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 2754 104
imp 4058 4059
all 4060
all 4061
ind 1066
= 17 1
imp 3315 949
spec 951 17 1365
spec 4065 1 4066
mp 2754 4067 1365
subst 2716 1 51 4068 2718
spec 4065 5 4066
mp 4058 4070 1365
subst 4064 51 1 4069 4071
intro 4072
intro 4073
gen 4074
gen 4075
mp 4062 4063 4076
= 17 2811
imp 4078 89
imp 2810 4079
imp 4080 89
imp 4081 89
all 4082
= 169 1560
imp 4084 89
all 4085
imp 4086 89
imp 4087 1084
all 4088
all 4089
s 850
* 4091 5
s 4092
= 726 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 112
= 17 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
imp 4106 89
imp 4090 4107
imp 4108 89
imp 4109 89
imp 243 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 2611 1440
imp 4119 89
imp 4120 89
imp 243 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 2836
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4118 4134
imp 854 1254
all 4136
all 4137
imp 4138 965
imp 4139 89
imp 4140 89
imp 243 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 980 1306
all 4150
all 4151
imp 4152 1015
imp 4153 89
imp 4154 89
imp 243 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 3478
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4149 4168
all 4169
spec 1037 112 1365
spec 4170 17 4171
spec 4135 5 4172
mp 4028 4173 1365
= 17 2834
imp 4175 89
imp 4129 4176
imp 4177 89
imp 4178 89
all 4179
= 623 4093
imp 4181 89
all 4182
imp 4183 89
+ 4098 127
= 17 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4184 4190
imp 4191 89
imp 4192 89
imp 4090 4193
imp 4194 89
imp 4195 89
imp 243 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
= 169 2103
imp 4205 89
all 4206
imp 4207 89
imp 4208 1254
all 4209
all 4210
s 1424
* 4212 5
s 4213
= 726 4214
imp 4215 89
all 4216
imp 4217 89
* 1 4214
+ 4219 112
= 17 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4218 4225
imp 4226 89
imp 4227 89
imp 4211 4228
imp 4229 89
imp 4230 89
imp 243 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 2641 1576
imp 4240 89
imp 4241 89
imp 243 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 3478
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4239 4255
spec 3508 112 3509
spec 4256 5 4257
mp 4204 4258 1365
= 112 17
= 127 1
* 17 576
= 4262 1
mp 4175 1365 1365
intro 4264
intro 4265
mp 4177 1365 4266
intro 4267
dne 4268
subst 2570 17 2834 4269 2579
= 4262 3476
imp 2611 2005
imp 4272 89
imp 4273 89
imp 243 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
= 1282 1562
imp 4283 89
all 4284
imp 4285 89
+ 1567 263
= 17 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4286 4292
imp 4293 89
imp 4294 89
imp 2641 4295
imp 4296 89
imp 4297 89
imp 243 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4250 4064
imp 4306 4307
imp 3159 104
imp 2670 4309
all 4310
spec 4311 5 1365
spec 4308 1 4312
= 112 264
imp 4314 89
imp 4282 4315
mp 4282 1365 1365
intro 4317
intro 4318
mp 4316 1365 4319
intro 4320
dne 4321
mp 4282 4313 4322
mp 4129 1365 1365
intro 4324
intro 4325
mp 4177 1365 4326
intro 4327
dne 4328
mp 4129 4323 4329
refl 264
law 4331
subst 4271 5 1 4330 4332
subst 4263 2834 17 4270 4333
mp 4314 1365 1365
intro 4335
intro 4336
mp 4316 1365 4337
intro 4338
dne 4339
subst 4261 264 17 4334 4340
mp 4260 1365 4341
intro 4342
gen 4343
mp 4180 4259 4344
intro 4345
dne 4346
mp 37 1365 4347
intro 4348
gen 4349
mp 4083 4174 4350
intro 4351
dne 4352
intro 4353
intro 4354
gen 4355
gen 4356
intro 4357
gen 4358
mp 4034 4077 4359
gen 4360
mp 1068 4004 4361
intro 4362
imp 4083 89
= 112 2834
imp 4365 89
imp 4129 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
* 624 17
s 4372
= 7 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 5
= 112 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
imp 4386 89
all 4387
= 263 255
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 253 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
all 4398
spec 404 5 1365
spec 4399 1 4400
spec 402 112 4401
= 127 3476
imp 4403 89
imp 4250 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
spec 4407 1 1365
= 127 236
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 234 4415
imp 4416 89
= 576 255
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 253 4422
imp 4423 89
= 576 1076
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 1075 4429
imp 4430 89
imp 4424 4431
imp 1149 4432
all 4433
all 4434
= 169 1154
imp 4436 89
all 4437
imp 4438 89
+ 1159 17
= 127 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
imp 4447 89
imp 4435 4448
imp 4449 89
imp 4450 89
imp 4417 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
spec 4127 17 1365
* 51 17
s 4458
= 228 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 51
= 112 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
* 267 127
s 4473
= 983 4474
imp 4475 89
all 4476
imp 4477 89
* 1 4474
+ 4479 981
= 263 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4478 4485
imp 4486 89
imp 808 4487
imp 980 4488
all 4489
all 4490
imp 4491 4387
imp 4492 89
imp 4493 89
imp 4472 4494
imp 4495 89
spec 4454 5 1365
mp 4472 1365 1365
= 726 1560
imp 4499 89
all 4500
imp 4501 89
= 7 448
imp 4503 89
all 4504
imp 4505 89
* 1 448
+ 4507 5
= 576 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
s 367
* 4516 263
s 4517
= 1071 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 1069
= 576 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
imp 4515 4531
imp 4502 4532
* 267 576
s 4534
= 1241 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 1239
= 583 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
imp 592 4548
imp 4208 4549
all 4550
spec 4551 5 1365
spec 4533 1 4552
= 2091 1424
imp 4554 89
all 4555
imp 4556 89
= 726 751
imp 4558 89
all 4559
imp 4560 89
+ 751 1
= 4562 5
imp 4563 89
all 4564
imp 4565 89
imp 4566 1387
imp 4561 4567
spec 1396 576 1397
spec 4568 850 4569
mp 980 4570 1365
spec 102 576 1365
mp 4557 4571 4572
mp 2768 4553 4573
mp 808 4574 1365
intro 4575
intro 4576
gen 4577
gen 4578
mp 4491 1365 4579
mp 4386 4580 1365
intro 4581
mp 4493 4498 4582
intro 4583
mp 4496 4497 4584
intro 4585
mp 4456 4457 4586
intro 4587
mp 4129 1365 4588
* 2772 17
s 4590
= 908 4591
imp 4592 89
all 4593
imp 4594 89
* 1 4591
+ 4596 906
= 112 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4595 4602
imp 4603 89
= 623 4591
imp 4605 89
all 4606
imp 4607 89
+ 4596 127
= 112 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4608 4614
imp 4615 89
* 4091 112
s 4617
= 1282 4618
imp 4619 89
all 4620
imp 4621 89
* 1 4618
+ 4623 263
= 127 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4622 4629
imp 4630 89
= 7 4618
imp 4632 89
all 4633
imp 4634 89
+ 4623 5
= 127 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4635 4641
imp 4642 89
imp 4643 4261
imp 4631 4644
* 4212 127
s 4646
= 169 4647
imp 4648 89
all 4649
imp 4650 89
* 1 4647
+ 4652 17
= 263 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4651 4658
imp 4659 89
= 7 4647
imp 4661 89
all 4662
imp 4663 89
+ 4652 5
= 263 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4664 4670
imp 4671 89
imp 4672 104
imp 4660 4673
all 4674
= 169 448
imp 4676 89
all 4677
imp 4678 89
+ 4507 17
= 576 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4679 4685
imp 4686 89
imp 4515 104
imp 4687 4688
all 4689
all 4690
= 583 526
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 524 4696
imp 4697 89
= 583 678
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 677 4703
imp 4704 89
imp 4705 104
imp 4698 4706
all 4707
all 4708
all 4709
spec 691 17 1365
spec 4710 5 4711
spec 4691 622 4712
spec 4675 112 4713
spec 4645 2834 4714
mp 4616 4715 1365
= 1282 624
imp 4717 89
all 4718
imp 4719 89
= 1452 850
imp 4721 89
all 4722
imp 4723 89
* 850 112
s 4725
= 7 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 5
= 127 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
= 821 4618
imp 4740 89
all 4741
imp 4742 89
+ 4623 819
= 127 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 4739 4751
imp 4724 4752
imp 2768 4488
all 4754
spec 4755 127 1365
spec 4753 1 4756
spec 92 622 1365
mp 4720 4757 4758
mp 4386 4759 1365
mp 4604 4716 4760
mp 4365 4589 4761
intro 4762
mp 4368 4410 4763
intro 4764
mp 4409 1365 4765
intro 4766
gen 4767
mp 4388 4402 4768
intro 4769
dne 4770
intro 4771
mp 964 1365 1365
intro 4773
intro 4774
mp 966 1365 4775
intro 4776
dne 4777
mp 964 4772 4778
intro 4779
mp 857 1365 1365
intro 4781
intro 4782
mp 966 1365 4783
intro 4784
dne 4785
mp 857 4780 4786
intro 4787
mp 967 1365 1365
intro 4789
intro 4790
mp 969 1365 4791
intro 4792
dne 4793
mp 967 4788 4794
intro 4795
mp 243 1365 1365
intro 4797
intro 4798
mp 969 1365 4799
intro 4800
dne 4801
mp 243 4796 4802
intro 4803
mp 970 4804 1365
mp 4371 1365 4805
intro 4806
gen 4807
mp 972 1365 4808
intro 4809
dne 4810
mp 4364 1365 4811
intro 4812
gen 4813
mp 975 1365 4814
intro 4815
dne 4816
intro 4817
gen 4818
gen 4819
gen 4820
mp 1038 4363 4821
intro 4822
= 5 51
= 623 4459
imp 4825 89
all 4826
imp 4827 89
+ 4464 127
= 112 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
= 7 4459
imp 4837 89
all 4838
imp 4839 89
+ 4464 5
= 112 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4840 4846
imp 4847 89
= 112 1
imp 4848 4849
imp 4836 4850
* 51 112
s 4852
= 169 4853
imp 4854 89
all 4855
imp 4856 89
* 1 4853
+ 4858 17
= 127 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4857 4864
imp 4865 89
= 7 4853
imp 4867 89
all 4868
imp 4869 89
+ 4858 5
= 127 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4870 4876
imp 4877 89
imp 4878 104
imp 4866 4879
all 4880
= 576 526
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 524 4886
imp 4887 89
= 576 678
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 677 4893
imp 4894 89
imp 4895 104
imp 4888 4896
all 4897
all 4898
all 4899
spec 691 5 1365
spec 4900 1 4901
spec 689 0 4902
spec 4881 17 4903
spec 4851 51 4904
mp 936 4905 1365
mp 243 4906 1365
intro 4907
mp 936 1365 1365
intro 4909
intro 4910
mp 938 1365 4911
intro 4912
dne 4913
mp 936 4908 4914
intro 4915
mp 924 1365 1365
intro 4917
intro 4918
mp 938 1365 4919
intro 4920
dne 4921
mp 924 4916 4922
intro 4923
mp 939 1365 1365
intro 4925
intro 4926
mp 941 1365 4927
intro 4928
dne 4929
mp 939 4924 4930
intro 4931
mp 941 1365 4799
intro 4933
dne 4934
mp 243 4932 4935
intro 4936
mp 942 4937 1365
mp 1229 1365 4938
intro 4939
gen 4940
mp 944 1365 4941
intro 4942
dne 4943
mp 4824 1365 4944
intro 4945
gen 4946
mp 947 1365 4947
intro 4948
dne 4949
intro 4950
gen 4951
gen 4952
mp 952 4823 4953
intro 4954
+ 148 1
= 4956 17
imp 4957 89
all 4958
imp 4959 89
= 113 148
imp 4961 89
all 4962
imp 4963 89
= 128 146
imp 4965 89
all 4966
imp 4967 89
= 147 5
imp 4969 89
all 4970
imp 4971 89
imp 4972 696
imp 4968 4973
spec 2324 70 2325
spec 4974 5 4975
= 128 2962
imp 4977 89
all 4978
imp 4979 89
imp 313 4980
spec 343 17 1365
spec 4981 1 4982
imp 2703 313
imp 97 4984
spec 210 0 1365
spec 4985 1 4986
spec 97 1 1365
mp 97 4987 4988
refl 0
law 4990
subst 191 0 1 1365 4991
mp 191 1365 4992
intro 4993
mp 2703 4989 4994
mp 313 4983 4995
mp 4964 4976 4996
= 148 1
imp 4998 4972
spec 110 70 1365
spec 4999 5 5000
mp 898 5001 1365
mp 4960 4997 5002
intro 5003
= 5 0
* 17 0
mul0 17
law 5007
= 148 322
refl 70
law 5010
subst 5009 1 0 1365 5011
subst 4998 5006 0 5008 5012
= 1 148
subst 5014 70 5 1365 5011
subst 4064 70 0 5013 5015
mp 5005 1365 5016
intro 5017
mp 192 5004 5018
mp 117 1365 5019
intro 5020
gen 5021
mp 900 1365 5022
intro 5023
dne 5024
intro 5025
intro 5026
gen 5027
gen 5028
mp 905 4955 5029
intro 5030
imp 976 89
all 5032
imp 5033 89
imp 895 5034
all 5035
imp 948 89
all 5037
imp 5038 89
ind 895
spec 5037 51 1365
spec 298 1 1365
mp 298 5041 5042
intro 5043
mp 5039 5040 5044
imp 2799 89
all 5046
imp 5047 89
* 1 17
spec 5046 5049 1365
* 112 576
s 5051
+ 5052 1
= 5053 2774
imp 5054 89
all 5055
imp 5056 89
+ 2779 5051
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5064 89
imp 5065 89
imp 2771 5066
imp 5067 89
imp 5068 89
imp 243 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 1026 5077
* 112 583
s 5079
+ 5080 1
= 5081 863
imp 5082 89
all 5083
imp 5084 89
+ 868 5079
= 17 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 89
imp 2822 5094
imp 5095 89
imp 5096 89
imp 243 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 1098 5105
all 5106
spec 891 17 1365
spec 5107 5 5108
spec 5078 1 5109
mp 849 5110 1365
mp 888 5050 5111
intro 5112
mp 5048 1365 5113
intro 5114
gen 5115
mp 894 1365 5116
intro 5117
dne 5118
intro 5119
gen 5120
mp 5036 5045 5121
gen 5122
mp 897 5031 5123
intro 5124
* 127 576
s 5126
+ 5127 1
= 5128 2774
imp 5129 89
all 5130
imp 5131 89
+ 2779 5126
= 17 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
imp 5140 89
imp 2771 5141
imp 5142 89
imp 5143 89
imp 243 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
* 263 583
s 5153
+ 5154 1
= 5155 4093
imp 5156 89
all 5157
imp 5158 89
+ 4098 5153
= 17 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
imp 5167 89
imp 4090 5168
imp 5169 89
imp 5170 89
imp 243 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
= 7 445
imp 5180 89
all 5181
imp 5182 89
* 1 445
+ 5184 5
= 576 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5183 5190
imp 5191 89
imp 5192 262
imp 4087 5193
all 5194
all 5195
imp 5196 89
imp 5167 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 592 262
imp 4208 5205
all 5206
all 5207
imp 5208 89
imp 4227 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
* 17 127
= 784 753
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 750 5223
imp 5224 89
imp 5225 262
imp 744 5226
all 5227
all 5228
imp 5229 89
imp 740 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
all 5238
all 5239
spec 776 5 1365
spec 5240 1 5241
spec 774 367 5242
spec 5217 5218 5243
* 576 751
s 5245
+ 5246 1
= 5247 4214
imp 5248 89
all 5249
imp 5250 89
+ 4219 5245
= 17 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
imp 5259 89
imp 4211 5260
imp 5261 89
imp 5262 89
imp 243 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
s 1238
= 169 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 1306
all 5277
all 5278
* 583 784
s 5280
+ 5281 1
s 1560
* 5283 5
s 5284
= 5282 5285
imp 5286 89
all 5287
imp 5288 89
* 1 5285
+ 5290 5280
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5289 5296
imp 5297 89
imp 5298 89
imp 5279 5299
imp 5300 89
imp 5301 89
imp 243 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
= 112 236
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 234 5315
imp 5316 89
= 263 1246
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 1245 5322
imp 5323 89
imp 4395 5324
imp 4208 5325
all 5326
all 5327
= 112 5252
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5251 5333
imp 5334 89
imp 5335 89
imp 5328 5336
imp 5337 89
imp 5338 89
imp 5317 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
spec 5308 5 1365
spec 5342 1 1365
= 228 4853
imp 5347 89
all 5348
imp 5349 89
+ 4858 51
= 127 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
= 300 850
imp 5359 89
all 5360
imp 5361 89
= 300 1424
imp 5363 89
all 5364
imp 5365 89
* 51 127
s 5367
= 7 5368
imp 5369 89
all 5370
imp 5371 89
* 1 5368
+ 5373 5
= 263 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5372 5379
imp 5380 89
imp 5381 4848
imp 5366 5382
spec 5195 0 1365
spec 5383 51 5384
spec 304 263 1365
mp 5362 5385 5386
mp 5358 5387 1365
mp 243 1365 5388
= 5 583
imp 5390 89
* 267 263
s 5392
= 1071 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 1069
= 576 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
+ 267 1
= 5407 1560
imp 5408 89
all 5409
imp 5410 89
+ 4516 1
= 5412 2103
imp 5413 89
all 5414
imp 5415 89
* 4516 576
s 5417
= 7 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 5
= 583 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
* 4516 127
s 5432
= 7 5433
imp 5434 89
all 5435
imp 5436 89
* 1 5433
+ 5438 5
= 263 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5437 5444
imp 5445 89
imp 5431 5446
imp 5416 5447
* 1 751
imp 760 5192
imp 5276 5450
all 5451
spec 5452 6 1365
spec 5448 5449 5453
= 5412 6
imp 5455 89
all 5456
imp 5457 89
imp 1387 5458
spec 175 6 1365
spec 5459 583 5460
mp 1149 5461 1365
mp 5411 5454 5462
= 726 784
imp 5464 89
all 5465
imp 5466 89
* 367 576
s 5468
= 7 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 5
= 583 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
= 1241 5418
imp 5483 89
all 5484
imp 5485 89
+ 5423 1239
= 583 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5482 5494
imp 5467 5495
* 267 583
s 5497
= 1293 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 1291
= 751 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
imp 760 5511
imp 1556 5512
all 5513
spec 5514 5 1365
spec 5496 1 5515
mp 1149 5516 1365
all 5452
s 1290
= 169 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 794
all 5524
all 5525
= 726 2103
imp 5527 89
all 5528
imp 5529 89
imp 685 5482
imp 5530 5531
imp 5526 5532
s 1460
= 169 5534
imp 5535 89
all 5536
imp 5537 89
* 168 784
s 5539
= 7 5540
imp 5541 89
all 5542
imp 5543 89
* 1 5540
+ 5545 5
= 1238 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5544 5551
imp 5552 89
imp 5553 760
imp 5538 5554
all 5555
all 5556
imp 5192 760
imp 5276 5558
imp 5557 5559
all 5560
* 168 1238
s 5562
= 7 5563
imp 5564 89
all 5565
imp 5566 89
* 1 5563
+ 5568 5
= 1290 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5567 5574
imp 5575 89
imp 5576 793
imp 575 5577
all 5578
all 5579
imp 592 793
imp 801 5581
imp 5580 5582
all 5583
all 5584
* 168 1290
s 5586
= 7 5587
imp 5588 89
all 5589
imp 5590 89
* 1 5587
+ 5592 5
= 1460 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
= 1238 585
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 582 5605
imp 5606 89
imp 5600 5607
imp 575 5608
all 5609
all 5610
= 751 704
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 702 5616
imp 5617 89
imp 5618 5553
imp 801 5619
imp 5611 5620
all 5621
all 5622
all 5623
* 168 1460
s 5625
= 7 5626
imp 5627 89
all 5628
imp 5629 89
* 1 5626
+ 5631 5
= 1596 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5630 5637
imp 5638 89
imp 5639 592
imp 575 5640
all 5641
all 5642
imp 808 5576
imp 801 5644
imp 5643 5645
all 5646
all 5647
all 5648
all 5649
= 1702 786
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 783 5655
imp 5656 89
imp 5657 592
imp 575 5658
all 5659
all 5660
= 1460 585
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 582 5666
imp 5667 89
imp 808 5668
imp 801 5669
imp 5661 5670
all 5671
all 5672
all 5673
all 5674
all 5675
spec 817 263 1365
spec 5676 127 5677
spec 5650 112 5678
spec 5624 17 5679
spec 5585 1424 5680
spec 5561 5 5681
spec 5533 1 5682
mp 5518 5683 1365
mp 4087 5684 1365
mp 262 5685 1365
mp 5192 5517 5686
mp 5406 5463 5687
intro 5688
= 25 751
imp 5690 89
all 5691
imp 5692 89
imp 4064 89
imp 5694 1387
imp 121 5695
spec 210 5 1365
spec 5696 583 5697
= 726 6
imp 5699 89
all 5700
imp 5701 89
imp 5702 121
spec 336 5 1365
spec 5703 583 5704
mp 4087 5705 1365
mp 5693 5698 5706
mp 5391 5707 1365
mp 1149 5689 5708
mp 1083 1365 5709
intro 5710
* 17 1238
s 5712
+ 5713 1
s 6
* 5715 127
s 5716
= 5714 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 5712
= 263 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
subst 2848 5 583 1365 2856
s 2103
* 5732 127
s 5733
= 1241 5734
imp 5735 89
all 5736
imp 5737 89
* 1 5734
+ 5739 1239
= 263 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5738 5745
imp 5746 89
* 1560 112
s 5748
= 7 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 5
= 127 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
= 1588 5749
imp 5763 89
all 5764
imp 5765 89
+ 5754 583
= 127 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5766 5772
imp 5773 89
* 2103 127
s 5775
= 1695 5776
imp 5777 89
all 5778
imp 5779 89
* 1 5776
+ 5781 751
= 263 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5780 5787
imp 5788 89
= 7 5776
imp 5790 89
all 5791
imp 5792 89
+ 5781 5
= 263 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5793 5799
imp 5800 89
= 583 1
imp 5801 5802
imp 5789 5803
* 5272 263
s 5805
= 169 5806
imp 5807 89
all 5808
imp 5809 89
* 1 5806
+ 5811 17
= 576 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 5810 5817
imp 5818 89
= 7 5806
imp 5820 89
all 5821
imp 5822 89
+ 5811 5
= 576 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5823 5829
imp 5830 89
imp 5831 104
imp 5819 5832
all 5833
= 169 5469
imp 5835 89
all 5836
imp 5837 89
+ 5474 17
= 583 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
imp 5482 104
imp 5846 5847
all 5848
all 5849
= 751 526
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 524 5855
imp 5856 89
= 751 678
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 677 5862
imp 5863 89
imp 5864 104
imp 5857 5865
all 5866
all 5867
all 5868
spec 691 112 1365
spec 5869 17 5870
spec 5850 583 5871
spec 5834 576 5872
spec 5804 1 5873
* 1560 263
s 5875
= 1588 5876
imp 5877 89
all 5878
imp 5879 89
* 1 5876
+ 5881 583
= 576 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5880 5887
imp 5888 89
= 1695 1560
imp 5890 89
all 5891
imp 5892 89
+ 2103 1
= 5894 2103
imp 5895 89
all 5896
imp 5897 89
* 2103 576
s 5899
= 7 5900
imp 5901 89
all 5902
imp 5903 89
* 1 5900
+ 5905 5
= 583 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5904 5911
imp 5912 89
imp 5913 5801
imp 5898 5914
spec 5452 583 1365
spec 5915 576 5916
spec 92 1424 1365
mp 5893 5917 5918
mp 5889 5919 1365
mp 5774 5874 5920
= 169 489
imp 5922 89
all 5923
imp 5924 89
* 1 489
+ 5926 17
= 263 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
subst 5934 5 583 1365 1365
mp 5762 5921 5935
subst 5747 576 1 5936 1365
subst 5730 583 5 5731 5937
mp 1083 1365 5938
intro 5939
mp 5391 5711 5940
intro 5941
dne 5942
intro 5943
intro 5944
gen 5945
gen 5946
mp 4090 1365 5947
mp 5167 5948 1365
intro 5949
mp 5170 5389 5950
intro 5951
mp 5173 5346 5952
intro 5953
mp 5344 5345 5954
intro 5955
intro 5956
mp 5196 1365 1365
intro 5958
intro 5959
mp 5198 1365 5960
intro 5961
dne 5962
mp 5196 5957 5963
intro 5964
mp 5167 1365 1365
intro 5966
intro 5967
mp 5198 1365 5968
intro 5969
dne 5970
mp 5167 5965 5971
intro 5972
mp 5199 5973 1365
mp 5310 1365 5974
intro 5975
gen 5976
mp 5201 1365 5977
intro 5978
dne 5979
mp 5271 1365 5980
intro 5981
gen 5982
mp 5204 5244 5983
intro 5984
dne 5985
intro 5986
mp 740 1365 1365
intro 5988
intro 5989
mp 839 1365 5990
intro 5991
dne 5992
mp 740 5987 5993
intro 5994
mp 837 1365 1365
intro 5996
intro 5997
mp 839 1365 5998
intro 5999
dne 6000
mp 837 5995 6001
intro 6002
mp 840 1365 1365
intro 6004
intro 6005
mp 842 1365 6006
intro 6007
dne 6008
mp 840 6003 6009
intro 6010
mp 842 1365 4799
intro 6012
dne 6013
mp 243 6011 6014
intro 6015
mp 843 6016 1365
mp 5179 1365 6017
intro 6018
gen 6019
mp 845 1365 6020
intro 6021
dne 6022
mp 5152 1365 6023
intro 6024
gen 6025
mp 848 1365 6026
intro 6027
dne 6028
intro 6029
gen 6030
gen 6031
gen 6032
mp 892 5125 6033
intro 6034
* 367 583
s 6036
= 7 6037
imp 6038 89
all 6039
imp 6040 89
* 1 6037
+ 6042 5
= 751 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
imp 6050 89
all 6051
imp 793 89
all 6053
imp 6054 89
= 1238 255
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 253 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
all 6065
spec 404 576 1365
spec 6066 263 6067
spec 6055 5 6068
= 169 6037
imp 6070 89
all 6071
imp 6072 89
+ 6042 17
= 751 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6073 6079
imp 6080 89
* 622 751
s 6082
= 7 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 5
= 784 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
* 622 576
s 6097
= 169 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 17
= 583 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
= 7 6098
imp 6112 89
all 6113
imp 6114 89
+ 6103 5
= 583 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 6123 104
imp 6111 6124
* 624 583
s 6126
= 169 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 17
= 751 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
= 7 6127
imp 6141 89
all 6142
imp 6143 89
+ 6132 5
= 751 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 6144 6150
imp 6151 89
imp 6152 104
imp 6140 6153
all 6154
* 367 751
s 6156
= 169 6157
imp 6158 89
all 6159
imp 6160 89
* 1 6157
+ 6162 17
= 784 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6161 6168
imp 6169 89
= 7 6157
imp 6171 89
all 6172
imp 6173 89
+ 6162 5
= 784 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
imp 6182 104
imp 6170 6183
all 6184
all 6185
= 1238 526
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 524 6191
imp 6192 89
= 1238 678
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 677 6198
imp 6199 89
imp 6200 104
imp 6193 6201
all 6202
all 6203
all 6204
spec 691 263 1365
spec 6205 127 6206
spec 6186 17 6207
spec 6155 1 6208
spec 6125 5 6209
= 623 263
imp 6211 89
all 6212
imp 6213 89
imp 6096 6123
imp 6214 6215
imp 744 5554
all 6217
spec 6218 17 1365
spec 6216 1 6219
mp 1383 6220 1365
mp 6050 6221 1365
mp 4515 6210 6222
mp 4687 6223 1365
subst 6096 1 5 6224 1365
mp 6081 1365 6225
intro 6226
gen 6227
mp 6052 6069 6228
intro 6229
dne 6230
intro 6231
intro 6232
intro 6233
gen 6234
gen 6235
gen 6236
gen 6237
gen 6238
gen 6239
gen 6240
mp 818 6035 6241
intro 6242
imp 432 352
imp 313 6244
all 6245
+ 263 17
+ 6247 1
= 6248 5
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
imp 6255 89
imp 313 6256
imp 6257 89
imp 6258 89
all 6259
+ 576 112
+ 6261 1
= 6262 5
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 355 6267
imp 6268 89
imp 6269 89
imp 313 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
spec 365 113 1365
spec 6275 5 6276
imp 793 262
imp 980 6278
all 6279
all 6280
imp 6281 89
imp 1050 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 760 711
imp 744 6291
all 6292
all 6293
imp 6294 89
all 6295
imp 1371 352
imp 313 6297
all 6298
= 2039 5
imp 6300 89
all 6301
imp 6302 89
imp 793 711
imp 980 6304
all 6305
all 6306
imp 6307 89
all 6308
imp 6309 89
imp 6303 6310
imp 6299 6311
imp 313 6312
= 2091 5
imp 6314 89
all 6315
imp 6316 89
imp 5553 711
imp 575 6318
all 6319
all 6320
imp 6321 89
all 6322
imp 6323 89
imp 6317 6324
imp 355 6325
imp 313 6326
all 6327
= 1290 585
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 582 6333
imp 6334 89
imp 6335 711
imp 575 6336
all 6337
all 6338
imp 6339 89
all 6340
imp 6341 89
imp 4566 6342
imp 355 6343
imp 313 6344
all 6345
all 6346
spec 724 127 1365
spec 6347 112 6348
spec 6328 17 6349
spec 6313 1 6350
mp 313 6351 1365
mp 6246 6352 1365
= 1652 6247
imp 6354 89
all 6355
imp 6356 89
= 2039 6261
imp 6358 89
all 6359
imp 6360 89
imp 6266 6303
imp 6361 6362
= 2091 17
imp 6364 89
all 6365
imp 6366 89
imp 108 6317
imp 6367 6368
all 6369
spec 125 127 1365
spec 6370 3758 6371
spec 6363 1 6372
= 3758 3758
spec 6355 5 1365
refl 3758
law 6376
mp 6374 6375 6377
intro 6378
mp 6357 6373 6379
mp 6252 6380 1365
mp 2321 6353 6381
imp 5553 262
imp 1149 6383
all 6384
all 6385
imp 6386 89
imp 2339 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
* 624 112
s 6396
= 623 6397
imp 6398 89
all 6399
imp 6400 89
* 1 6397
+ 6402 127
= 5 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6401 6408
imp 6409 89
= 127 5185
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 5183 6415
imp 6416 89
= 112 5185
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 5183 6422
imp 6423 89
imp 6417 6424
imp 980 6425
all 6426
all 6427
imp 6428 89
imp 6410 6429
imp 6430 89
imp 6431 89
all 6432
imp 1371 480
imp 313 6434
all 6435
imp 1324 561
imp 313 6437
all 6438
* 850 127
s 6440
= 169 6441
imp 6442 89
all 6443
imp 6444 89
* 1 6441
+ 6446 17
= 5 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6445 6452
imp 6453 89
= 263 585
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 582 6459
imp 6460 89
imp 6461 599
imp 1149 6462
all 6463
all 6464
imp 6465 89
imp 6454 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 348 6471
imp 6439 6472
imp 557 6473
imp 348 436
imp 313 6475
all 6476
= 5 4680
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 4679 6482
imp 6483 89
= 576 753
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 750 6489
imp 6490 89
= 112 753
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 750 6496
imp 6497 89
imp 6491 6498
imp 575 6499
all 6500
all 6501
imp 6502 89
imp 6484 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 432 6508
imp 6477 6509
imp 428 6510
all 6511
spec 615 1 1365
spec 614 5 6513
spec 6512 112 6514
spec 6474 17 6515
mp 309 6516 1365
mp 6436 6517 1365
= 6262 17
imp 6519 89
all 6520
imp 6521 89
= 113 6261
imp 6523 89
all 6524
imp 6525 89
+ 583 127
= 128 6527
imp 6528 89
all 6529
imp 6530 89
+ 6527 1
= 6532 5
imp 6533 89
all 6534
imp 6535 89
imp 6536 696
imp 6531 6537
spec 2324 6247 2325
spec 6538 5 6539
+ 17 263
= 6541 6247
spec 6524 263 1365
spec 3706 263 3707
mp 6542 6543 6544
intro 6545
mp 6526 6540 6546
mp 6522 6547 1365
mp 117 6518 6548
imp 5576 262
imp 1420 6550
all 6551
all 6552
imp 6553 89
imp 2367 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
spec 6560 1 1365
imp 793 6424
imp 980 6564
all 6565
all 6566
imp 6567 89
imp 6410 6568
imp 6569 89
spec 6390 17 1365
mp 6410 1365 1365
= 263 5475
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 5473 6577
imp 6578 89
= 127 5475
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 5473 6584
imp 6585 89
imp 6579 6586
imp 4561 6587
= 263 753
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 750 6593
imp 6594 89
imp 6491 6595
imp 1420 6596
all 6597
spec 6598 5 1365
spec 6588 1 6599
mp 980 6600 1365
* 367 784
s 6602
= 7 6603
imp 6604 89
all 6605
imp 6606 89
* 1 6603
+ 6608 5
= 1238 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6607 6614
imp 6615 89
imp 6616 6579
imp 4561 6617
imp 5576 6491
imp 1420 6619
all 6620
spec 6621 5 1365
spec 6618 1 6622
mp 980 6623 1365
mp 793 6624 1365
mp 6417 6601 6625
intro 6626
intro 6627
gen 6628
gen 6629
mp 6567 6572 6630
intro 6631
mp 6570 6571 6632
intro 6633
mp 6392 6563 6634
intro 6635
intro 6636
mp 6428 1365 1365
intro 6638
intro 6639
mp 6430 1365 6640
intro 6641
dne 6642
mp 6428 6637 6643
intro 6644
intro 6572
intro 6646
mp 6430 1365 6647
intro 6648
dne 6649
mp 6410 6645 6650
intro 6651
mp 6431 6652 1365
mp 6562 1365 6653
intro 6654
gen 6655
mp 6433 6549 6656
intro 6657
dne 6658
mp 6395 1365 6659
intro 6660
gen 6661
mp 6296 6382 6662
intro 6663
dne 6664
intro 6665
mp 6252 1365 1365
intro 6667
intro 6668
mp 6254 1365 6669
intro 6670
dne 6671
mp 6252 6666 6672
intro 6673
mp 6246 1365 1365
intro 6675
intro 6676
mp 6254 1365 6677
intro 6678
dne 6679
mp 6246 6674 6680
intro 6681
mp 6255 1365 1365
intro 6683
intro 6684
mp 6257 1365 6685
intro 6686
dne 6687
mp 6255 6682 6688
intro 6689
mp 313 1365 1365
intro 6691
intro 6692
mp 6257 1365 6693
intro 6694
dne 6695
mp 313 6690 6696
intro 6697
mp 6258 6698 1365
mp 6290 1365 6699
intro 6700
gen 6701
mp 6260 6277 6702
intro 6703
dne 6704
gen 6705
gen 6706
gen 6707
gen 6708
mp 777 6243 6709
intro 6710
= 169 127
imp 6712 89
all 6713
imp 6714 89
imp 760 6424
imp 6715 6716
all 6717
all 6718
imp 6719 89
all 6720
imp 6721 89
imp 348 6722
all 6723
= 25 17
imp 6725 89
all 6726
imp 6727 89
spec 6723 5 1365
spec 92 5 1365
mp 6728 6729 6730
intro 6731
= 169 622
imp 6733 89
all 6734
imp 6735 89
imp 6736 6716
all 6737
all 6738
imp 6739 89
all 6740
imp 6741 89
imp 487 6742
imp 6723 6743
all 6744
= 2 17
imp 6746 89
all 6747
imp 6748 89
imp 247 712
all 6750
all 6751
imp 6752 89
all 6753
imp 6754 89
imp 6749 6755
ind 6723
= 0 255
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 253 6762
imp 6763 89
imp 5192 6764
imp 247 6765
all 6766
all 6767
spec 6753 0 1365
= 726 0
imp 6770 89
all 6771
imp 6772 89
imp 97 1387
imp 6773 6774
spec 1396 0 1397
spec 6775 5 6776
mp 247 6777 1365
mp 6749 6778 2581
mp 1378 1379 6779
intro 6780
dne 6781
intro 6782
intro 6783
gen 6784
gen 6785
mp 6768 6769 6786
intro 6787
intro 6788
mp 6756 6757 6789
mp 348 1365 1365
= 169 624
imp 6792 89
all 6793
imp 6794 89
imp 793 599
imp 6795 6796
all 6797
all 6798
imp 6799 89
all 6800
imp 6801 89
imp 5482 89
all 6803
imp 760 89
all 6805
imp 6806 89
= 784 255
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 253 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
all 6817
spec 404 263 1365
spec 6818 127 6819
spec 6807 5 6820
imp 5553 6498
imp 854 6822
all 6823
all 6824
imp 6825 89
all 6826
imp 6827 89
* 622 263
s 6829
= 169 6830
imp 6831 89
all 6832
imp 6833 89
* 1 6830
+ 6835 17
= 5 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6834 6841
imp 6842 89
imp 6595 6498
imp 744 6844
all 6845
all 6846
imp 6847 89
imp 6843 6848
imp 6849 89
imp 6850 89
all 6851
= 59 576
imp 6853 89
all 6854
imp 6855 89
imp 1371 6856
imp 313 6857
all 6858
* 624 576
s 6860
= 169 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 17
= 5 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
= 576 786
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 783 6879
imp 6880 89
= 112 786
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 783 6886
imp 6887 89
imp 6881 6888
imp 980 6889
all 6890
all 6891
imp 6892 89
imp 6874 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 1371 6898
imp 6859 6899
imp 1210 6900
= 59 583
imp 6902 89
all 6903
imp 6904 89
imp 348 6905
imp 313 6906
all 6907
= 5 6074
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6073 6913
imp 6914 89
= 583 5546
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 5544 6920
imp 6921 89
= 112 5546
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 5544 6927
imp 6928 89
imp 6922 6929
imp 575 6930
all 6931
all 6932
imp 6933 89
imp 6915 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 1324 6939
imp 6908 6940
imp 1984 6941
all 6942
= 751 585
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 582 6948
imp 6949 89
imp 6950 599
imp 575 6951
all 6952
all 6953
imp 6954 89
imp 571 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 348 6960
imp 564 6961
imp 557 6962
all 6963
all 6964
spec 615 5 1365
spec 6965 112 6966
spec 6943 17 6967
spec 6901 1 6968
mp 428 6969 1365
imp 1494 6856
imp 313 6971
spec 6972 1 1365
mp 313 6973 1365
= 128 576
imp 6975 89
all 6976
imp 6977 89
= 25 263
imp 6979 89
all 6980
imp 6981 89
imp 2321 108
imp 6982 6983
spec 125 1 1365
spec 124 112 6985
spec 6984 263 6986
mp 432 6987 1365
mp 6978 6988 1365
mp 1324 6974 6989
intro 6990
intro 6991
gen 6992
mp 439 6970 6993
= 2091 127
imp 6995 89
all 6996
imp 6997 89
imp 4566 108
imp 5693 6999
spec 124 576 6985
spec 7000 112 7001
* 622 583
s 7003
= 7 7004
imp 7005 89
all 7006
imp 7007 89
* 1 7004
+ 7009 5
= 751 7010
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 7008 7015
imp 7016 89
imp 7017 1630
imp 793 1736
all 7019
= 8 1238
imp 7021 89
all 7022
imp 7023 89
imp 6062 7024
all 7025
all 7026
spec 620 576 1365
spec 7027 263 7028
spec 7020 17 7029
spec 7018 1 7030
mp 5482 7031 1365
mp 1494 7002 7032
mp 6998 7033 1365
mp 432 6994 7034
imp 5576 6888
imp 2768 7036
all 7037
all 7038
imp 7039 89
all 7040
imp 7041 89
spec 7040 1 1365
= 5 263
imp 7044 89
= 726 583
imp 7046 89
all 7047
imp 7048 89
= 576 6175
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 6174 7054
imp 7055 89
= 127 6175
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 6174 7061
imp 7062 89
imp 7056 7063
imp 7049 7064
= 263 5546
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 5544 7070
imp 7071 89
imp 6922 7072
imp 1149 7073
all 7074
spec 7075 5 1365
spec 7065 1 7076
mp 744 7077 1365
* 367 1238
s 7079
= 7 7080
imp 7081 89
all 7082
imp 7083 89
* 1 7080
+ 7085 5
= 1290 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7084 7091
imp 7092 89
imp 7093 7056
imp 7049 7094
imp 5600 6922
imp 1149 7096
all 7097
spec 7098 5 1365
spec 7095 1 7099
mp 744 7100 1365
mp 5553 7101 1365
mp 6595 7078 7102
intro 7103
= 25 576
imp 7105 89
all 7106
imp 7107 89
spec 5696 263 5697
spec 5703 263 5704
mp 854 7110 1365
mp 7108 7109 7111
mp 7045 7112 1365
mp 744 7104 7113
mp 6498 1365 7114
intro 7115
* 6 751
s 7117
= 169 7118
imp 7119 89
all 7120
imp 7121 89
* 1 7118
+ 7123 17
= 127 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7122 7129
imp 7130 89
subst 2848 5 263 1365 2856
* 850 784
s 7133
= 7 7134
imp 7135 89
all 7136
imp 7137 89
* 1 7134
+ 7139 5
= 1238 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7138 7145
imp 7146 89
* 1424 751
s 7148
= 7 7149
imp 7150 89
all 7151
imp 7152 89
* 1 7149
+ 7154 5
= 127 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7153 7160
imp 7161 89
= 623 7134
imp 7163 89
all 7164
imp 7165 89
+ 7139 127
= 1238 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7166 7172
imp 7173 89
* 1424 1238
s 7175
= 1282 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 263
= 1290 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
= 7 7176
imp 7190 89
all 7191
imp 7192 89
+ 7181 5
= 1290 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7193 7199
imp 7200 89
imp 7201 4261
imp 7189 7202
* 1560 1290
s 7204
= 169 7205
imp 7206 89
all 7207
imp 7208 89
* 1 7205
+ 7210 17
= 1460 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7209 7216
imp 7217 89
= 7 7205
imp 7219 89
all 7220
imp 7221 89
+ 7210 5
= 1460 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7222 7228
imp 7229 89
imp 7230 104
imp 7218 7231
all 7232
* 367 1460
s 7234
= 169 7235
imp 7236 89
all 7237
imp 7238 89
* 1 7235
+ 7240 17
= 1596 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7239 7246
imp 7247 89
= 7 7235
imp 7249 89
all 7250
imp 7251 89
+ 7240 5
= 1596 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7252 7258
imp 7259 89
imp 7260 104
imp 7248 7261
all 7262
all 7263
= 1702 526
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 524 7269
imp 7270 89
= 1702 678
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 677 7276
imp 7277 89
imp 7278 104
imp 7271 7279
all 7280
all 7281
all 7282
spec 691 784 1365
spec 7283 751 7284
spec 7264 263 7285
spec 7233 112 7286
spec 7203 1 7287
mp 7174 7288 1365
mp 7147 7289 1365
subst 7162 112 1 7290 1365
intro 7291
* 6 1238
s 7293
= 169 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 17
= 1290 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
= 1 576
refl 263
law 7309
subst 7308 263 5 7132 7310
subst 7307 5 263 7311 1365
mp 7147 7292 7312
subst 7131 263 5 7132 7313
mp 6498 1365 7314
intro 7315
mp 7045 7116 7316
intro 7317
dne 7318
intro 7319
intro 7320
gen 7321
gen 7322
mp 6825 7043 7323
intro 7324
intro 7325
mp 6847 1365 1365
intro 7327
intro 7328
mp 6849 1365 7329
intro 7330
dne 7331
mp 6847 7326 7332
intro 7333
mp 6843 1365 1365
intro 7335
intro 7336
mp 6849 1365 7337
intro 7338
dne 7339
mp 6843 7334 7340
intro 7341
mp 6850 7342 1365
mp 7042 1365 7343
intro 7344
gen 7345
mp 6852 7035 7346
intro 7347
dne 7348
mp 6828 1365 7349
intro 7350
gen 7351
mp 6804 6821 7352
intro 7353
dne 7354
mp 6802 1365 7355
intro 7356
gen 7357
mp 6721 6791 7358
intro 7359
dne 7360
intro 7361
= 25 168
imp 7363 89
all 7364
imp 7365 89
imp 186 108
imp 7366 7367
spec 124 193 6985
spec 7368 17 7369
spec 102 1 1365
mp 102 7370 7371
mp 487 7372 1365
mp 348 7362 7373
intro 7374
intro 7375
gen 7376
mp 6745 6790 7377
mp 6724 6732 7378
intro 7379
intro 7380
intro 7381
gen 7382
gen 7383
gen 7384
gen 7385
mp 725 6711 7386
intro 7387
+ 534 5
= 7389 263
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 677 7394
imp 7395 89
+ 534 17
= 7397 263
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 524 7402
imp 7403 89
= 726 6830
imp 7405 89
all 7406
imp 7407 89
* 6830 1
+ 7409 112
= 7410 576
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7408 7415
imp 7416 89
= 7 6830
imp 7418 89
all 7419
imp 7420 89
+ 7409 5
= 7422 576
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7421 7427
imp 7428 89
imp 7429 4064
imp 7417 7430
* 6861 1
+ 7432 17
= 7433 583
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 6865 7438
imp 7439 89
= 7 6861
imp 7441 89
all 7442
imp 7443 89
+ 7432 5
= 7445 583
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7444 7450
imp 7451 89
imp 7452 104
imp 7440 7453
all 7454
= 648 751
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 647 7460
imp 7461 89
= 373 751
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 371 7467
imp 7468 89
imp 7469 104
imp 7462 7470
all 7471
all 7472
spec 667 127 1365
spec 7473 248 7474
spec 7455 5 7475
spec 7431 1 7476
+ 6835 5
= 576 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 7421 7483
imp 7484 89
imp 7485 7429
* 578 1
+ 7487 5
= 7488 583
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 582 7493
imp 7494 89
imp 592 7495
all 7496
= 751 255
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 253 7502
imp 7503 89
= 387 751
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 253 7509
imp 7510 89
imp 7504 7511
all 7512
all 7513
spec 672 127 1365
spec 7514 112 7515
spec 7497 17 7516
spec 7486 5 7517
mp 533 7518 1365
mp 7404 7477 7519
spec 7486 1 7517
mp 685 7521 1365
mp 7396 7520 7522
intro 7523
intro 7524
gen 7525
gen 7526
gen 7527
gen 7528
gen 7529
mp 692 7388 7530
intro 7531
mp 253 1365 1365
intro 7533
intro 7534
mp 261 1365 7535
intro 7536
dne 7537
mp 253 1365 7538
mp 259 1365 1365
intro 7540
intro 7541
mp 261 1365 7542
intro 7543
dne 7544
spec 7399 1 1365
* 492 5
+ 7547 17
= 7548 1
subst 2545 127 255 1365 2547
= 7548 42
= 534 525
spec 66 249 1365
spec 7552 1 7553
refl 387
law 7555
subst 7551 386 254 7554 7556
subst 7549 255 127 7550 7557
mp 388 7546 7558
intro 7559
mp 7401 1365 7560
intro 7561
gen 7562
mp 258 7545 7563
intro 7564
dne 7565
mp 391 7539 7566
intro 7567
intro 7568
gen 7569
gen 7570
gen 7571
gen 7572
mp 673 7532 7573
intro 7574
imp 634 89
all 7576
+ 629 17
= 630 7578
+ 1 127
= 7580 3705
= 127 112
imp 7581 7582
= 3684 13
= 263 5
imp 7584 7585
all 7586
spec 46 112 1365
spec 7587 17 7588
spec 7583 629 7589
+ 4372 127
= 7591 1
= 576 1
* 624 1
+ 7594 112
+ 4372 112
= 7595 7596
imp 348 4064
imp 121 7598
spec 214 5 1365
spec 7599 1 7600
= 726 624
imp 7602 89
all 7603
imp 7604 89
= 623 850
imp 7606 89
all 7607
imp 7608 89
+ 1000 112
= 7610 576
+ 7594 127
= 7612 576
imp 7613 204
imp 7611 7614
imp 7609 7615
= 1282 1424
imp 7617 89
all 7618
imp 7619 89
+ 1153 127
= 7621 583
* 850 1
+ 7623 263
= 7624 583
imp 7625 204
imp 7622 7626
imp 7620 7627
all 7628
= 1452 1560
imp 7630 89
all 7631
imp 7632 89
+ 1425 263
= 7634 751
* 1424 1
+ 7636 17
= 7637 751
imp 7638 204
imp 7635 7639
imp 7633 7640
all 7641
all 7642
= 623 2103
imp 7644 89
all 7645
imp 7646 89
+ 1561 112
= 7648 784
* 1560 1
+ 7650 17
= 7651 784
imp 7652 204
imp 7649 7653
imp 7647 7654
all 7655
all 7656
all 7657
= 630 1238
= 633 1238
imp 7660 204
imp 7659 7661
imp 628 7662
all 7663
all 7664
all 7665
all 7666
spec 642 263 1365
spec 7667 127 7668
spec 7658 17 7669
spec 7643 112 7670
spec 7629 1 7671
spec 7616 5 7672
mp 7605 7673 1365
mp 634 7674 1365
mp 631 7675 1365
mp 108 7601 7676
= 1282 850
imp 7678 89
all 7679
imp 7680 89
= 7591 576
= 7595 576
imp 7683 348
imp 7682 7684
imp 7681 7685
= 1452 1424
imp 7687 89
all 7688
imp 7689 89
+ 1153 263
= 7691 583
+ 7623 127
= 7693 583
imp 7694 204
imp 7692 7695
imp 7690 7696
all 7697
= 1588 1560
imp 7699 89
all 7700
imp 7701 89
+ 1425 576
= 7703 751
imp 7704 7639
imp 7702 7705
all 7706
all 7707
spec 7658 112 7669
spec 7708 17 7709
spec 7698 5 7710
spec 7686 1 7711
mp 628 7712 1365
mp 631 7713 1365
mp 634 7714 1365
mp 204 7677 7715
subst 2848 5 1 7716 2856
subst 2716 1 5 7717 2718
refl 7578
law 7719
subst 7597 5 1 7718 7720
= 1 7610
refl 633
law 7723
subst 7722 633 263 1365 7724
subst 7593 633 7578 7721 7725
subst 7592 263 7578 7726 1365
mp 7579 7590 7727
mp 4260 1365 7728
intro 7729
gen 7730
mp 7577 1365 7731
intro 7732
dne 7733
mp 37 1365 7734
intro 7735
gen 7736
mp 651 1365 7737
intro 7738
dne 7739
intro 7740
mp 659 1365 1365
intro 7742
intro 7743
mp 661 1365 7744
intro 7745
dne 7746
mp 659 7741 7747
intro 7748
mp 371 1365 1365
intro 7750
intro 7751
mp 661 1365 7752
intro 7753
dne 7754
mp 371 7749 7755
intro 7756
mp 662 7757 1365
intro 7758
mp 652 1365 1365
intro 7760
intro 7761
mp 654 1365 7762
intro 7763
dne 7764
mp 652 7759 7765
intro 7766
mp 647 1365 1365
intro 7768
intro 7769
mp 654 1365 7770
intro 7771
dne 7772
mp 647 7767 7773
intro 7774
mp 655 7775 1365
intro 7776
intro 7777
gen 7778
gen 7779
gen 7780
gen 7781
mp 668 7575 7782
intro 7783
s 7591
+ 7785 1
= 7786 7591
imp 7787 89
all 7788
imp 7789 89
spec 181 630 1365
+ 7610 1
= 7792 7591
imp 7793 89
all 7794
imp 7795 89
= 7786 7610
imp 7797 89
all 7798
imp 7799 89
+ 4725 263
s 7801
+ 7802 1
* 850 17
+ 7804 127
= 7803 7805
imp 7806 89
all 7807
imp 7808 89
+ 7805 1
= 7810 5
imp 7811 89
all 7812
imp 7813 89
= 7803 5
imp 7815 89
all 7816
imp 7817 89
imp 7814 7818
imp 7809 7819
* 1424 127
+ 7821 576
s 7822
+ 7823 1
= 7824 17
imp 7825 89
all 7826
imp 7827 89
= 7824 5
imp 7829 89
all 7830
imp 7831 89
imp 108 7832
imp 7828 7833
all 7834
s 630
spec 125 7836 1365
spec 7835 633 7837
spec 7820 630 7838
+ 4372 624
+ 7840 1
= 7841 7610
imp 7842 89
all 7843
imp 7844 89
= 7786 7840
imp 7846 89
all 7847
imp 7848 89
+ 4725 850
= 7803 7850
imp 7851 89
all 7852
imp 7853 89
+ 7850 1
= 7855 5
imp 7856 89
all 7857
imp 7858 89
imp 7859 7818
imp 7854 7860
+ 629 622
spec 7835 7862 7837
spec 7861 633 7863
+ 4372 622
+ 7865 1
= 7866 7840
imp 7867 89
all 7868
imp 7869 89
= 7786 7865
imp 7871 89
all 7872
imp 7873 89
+ 4725 624
= 7803 7875
imp 7876 89
all 7877
imp 7878 89
+ 7875 1
= 7880 5
imp 7881 89
all 7882
imp 7883 89
imp 7884 7818
imp 7879 7885
+ 629 367
spec 7835 7887 7837
spec 7886 7862 7888
= 7836 7887
= 7785 1
imp 7891 7818
spec 110 7836 1365
spec 7892 7887 7893
= 1 7865
addS 629 112
law 7896
refl 7887
law 7898
subst 7895 7887 7836 7897 7899
mp 7890 7894 7900
mp 7874 7889 7901
+ 4372 1
= 7903 4372
imp 7904 89
all 7905
imp 7906 89
+ 4725 1
= 7908 4725
imp 7909 89
all 7910
imp 7911 89
+ 4725 5
= 7880 7913
imp 7914 89
all 7915
imp 7916 89
imp 1286 7917
imp 7912 7918
+ 7821 1
= 7920 7821
imp 7921 89
all 7922
imp 7923 89
+ 7821 17
+ 7925 1
+ 7821 5
= 7926 7927
imp 7928 89
all 7929
imp 7930 89
imp 108 7931
imp 7924 7932
all 7933
+ 5875 1
= 7935 112
imp 7936 89
all 7937
imp 7938 89
+ 5875 17
+ 7940 1
= 7941 135
imp 7942 89
all 7943
imp 7944 89
imp 108 7945
imp 7939 7946
all 7947
all 7948
spec 144 629 1365
spec 7949 629 7950
spec 7934 367 7951
spec 7919 622 7952
spec 92 629 1365
mp 7907 7953 7954
mp 628 7955 1365
mp 7870 7902 7956
mp 7849 7864 7957
+ 1000 1
= 7959 7610
imp 7960 89
all 7961
imp 7962 89
= 7841 1000
imp 7964 89
all 7965
imp 7966 89
= 7855 7804
imp 7968 89
all 7969
imp 7970 89
+ 7804 1
= 7972 5
imp 7973 89
all 7974
imp 7975 89
imp 7976 7859
imp 7971 7977
+ 7821 1424
+ 7979 1
= 7980 17
imp 7981 89
all 7982
imp 7983 89
= 7980 5
imp 7985 89
all 7986
imp 7987 89
imp 108 7988
imp 7984 7989
all 7990
spec 125 7862 1365
spec 7991 632 7992
spec 7978 633 7993
* 624 168
+ 7995 1
= 7996 1000
imp 7997 89
all 7998
imp 7999 89
= 7841 7995
imp 8001 89
all 8002
imp 8003 89
* 850 367
= 7855 8005
imp 8006 89
all 8007
imp 8008 89
+ 8005 1
= 8010 5
imp 8011 89
all 8012
imp 8013 89
imp 8014 7859
imp 8009 8015
* 622 6
spec 7991 8017 7992
spec 8016 632 8018
= 7862 8017
= 7840 1
imp 8021 7859
spec 110 7862 1365
spec 8022 8017 8023
= 1 7995
mulS 622 5
law 8026
refl 8017
law 8028
subst 8025 8017 7862 8027 8029
mp 8020 8024 8030
mp 8004 8019 8031
= 8010 1153
imp 8033 89
all 8034
imp 8035 89
imp 1387 8036
imp 4724 8037
= 1588 1424
imp 8039 89
all 8040
imp 8041 89
* 1424 17
+ 8043 1
= 8044 1425
imp 8045 89
all 8046
imp 8047 89
imp 108 8048
imp 8042 8049
all 8050
= 1695 112
imp 8052 89
all 8053
imp 8054 89
* 1560 17
+ 8056 1
= 8057 148
imp 8058 89
all 8059
imp 8060 89
imp 108 8061
imp 8055 8062
all 8063
all 8064
spec 157 622 1365
spec 8065 622 8066
spec 8051 6 8067
spec 8038 1 8068
mp 4720 8069 4758
mp 186 8070 1365
mp 8000 8032 8071
mp 7967 7994 8072
= 633 633
spec 7961 17 1365
mp 8074 8075 7724
intro 8076
mp 7963 8073 8077
mp 7845 7958 8078
mp 7800 7839 8079
= 633 630
= 7610 1
imp 8082 7814
spec 110 633 1365
spec 8083 630 8084
= 1 7591
refl 630
law 8087
subst 8086 630 263 1365 8088
subst 8082 263 630 8089 1365
mp 8081 8085 8090
mp 7796 8080 8091
mp 7790 7791 8092
intro 8093
imp 204 89
spec 221 1 1365
spec 220 5 8096
mp 8095 8097 1365
mp 186 8094 8098
intro 8099
dne 8100
intro 8101
intro 8102
intro 8103
gen 8104
gen 8105
gen 8106
gen 8107
gen 8108
gen 8109
mp 643 7784 8110
intro 8111
+ 5 254
= 8113 127
spec 6980 254 1365
* 5 492
+ 17 8116
= 8117 1
= 25 42
spec 15 5 1365
spec 8119 254 8120
subst 8118 255 127 7550 8121
mp 8114 8115 8122
intro 8123
mp 6982 1365 8124
intro 8125
gen 8126
mp 258 7545 8127
intro 8128
dne 8129
intro 8130
gen 8131
gen 8132
gen 8133
gen 8134
mp 621 8112 8135
intro 8136
* 6 263
s 8138
* 8139 1
* 6830 17
s 8141
= 8140 8142
imp 8143 89
all 8144
imp 8145 89
imp 1876 8146
all 8147
imp 8148 89
all 8149
imp 204 436
imp 313 8151
all 8152
* 6 576
s 8154
* 8155 1
* 5469 17
s 8157
= 8156 8158
imp 8159 89
all 8160
imp 8161 89
imp 487 8162
all 8163
imp 8164 89
all 8165
imp 8166 89
imp 8153 8167
imp 428 8168
spec 506 17 1365
spec 8169 5 8170
mp 557 8171 1365
mp 564 8172 1365
+ 6835 112
= 5 8174
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 7408 8179
imp 8180 89
imp 760 6498
imp 744 8182
all 8183
all 8184
imp 8185 89
imp 8181 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
s 7547
* 491 263
+ 8193 17
* 8192 8194
+ 263 8195
= 8196 526
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 524 8201
imp 8202 89
* 6861 112
s 8204
* 6860 583
+ 8206 127
* 8205 8207
+ 583 8208
= 8209 585
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 582 8214
imp 8215 89
imp 592 8216
imp 575 8217
all 8218
all 8219
imp 8220 89
imp 8203 8221
imp 8222 89
s 386
* 248 127
+ 8225 5
* 8224 8226
+ 127 8227
spec 8189 8228 1365
= 25 491
imp 8230 89
all 8231
imp 8232 89
imp 121 5702
spec 175 5 1365
spec 8234 248 8235
= 128 491
imp 8237 89
all 8238
imp 8239 89
= 25 127
imp 8241 89
all 8242
imp 8243 89
= 113 263
imp 8245 89
all 8246
imp 8247 89
imp 2321 121
imp 8248 8249
all 2317
spec 125 5 1365
spec 8251 112 8252
spec 8250 248 8253
mp 8244 8254 1365
+ 5367 1
= 8256 491
imp 8257 89
all 8258
imp 8259 89
= 128 5367
imp 8261 89
all 8262
imp 8263 89
* 51 263
= 1652 8265
imp 8266 89
all 8267
imp 8268 89
+ 8265 1
= 8270 5
imp 8271 89
all 8272
imp 8273 89
imp 8274 2321
imp 8269 8275
= 2039 17
imp 8277 89
all 8278
imp 8279 89
imp 108 6303
imp 8280 8281
all 8282
spec 125 112 1365
spec 8283 4852 8284
spec 8276 248 8285
= 112 4852
imp 4261 2321
spec 110 112 1365
spec 8288 4852 8289
= 1 5367
spec 56 112 1365
refl 4852
law 8293
subst 8291 4852 112 8292 8294
mp 8287 8290 8295
mp 8264 8286 8296
= 128 127
imp 8298 89
all 8299
imp 8300 89
= 300 367
imp 8302 89
all 8303
imp 8304 89
= 300 622
imp 8306 89
all 8307
imp 8308 89
= 8270 629
imp 8310 89
all 8311
imp 8312 89
imp 2321 8313
imp 8309 8314
= 300 624
imp 8316 89
all 8317
imp 8318 89
+ 4458 1
= 8320 1000
imp 8321 89
all 8322
imp 8323 89
imp 108 8324
imp 8319 8325
all 8326
= 8320 148
imp 8328 89
all 8329
imp 8330 89
imp 108 8331
imp 557 8332
all 8333
all 8334
spec 157 51 1365
spec 8335 168 8336
spec 8327 112 8337
spec 8315 112 8338
spec 304 17 1365
mp 8305 8339 8340
spec 92 112 1365
mp 8301 8341 8342
mp 8260 8297 8343
mp 8240 8255 8344
mp 8233 8236 8345
mp 524 1365 8346
* 1 8226
+ 8348 127
* 8349 249
+ 8350 5
= 8228 8351
spec 8198 8349 1365
s 534
* 8354 8194
+ 263 8355
* 1 8194
+ 8357 263
* 8358 492
+ 8359 17
= 8356 8360
s 7409
* 6829 576
+ 8363 5
* 8362 8364
+ 576 8365
* 1 8364
+ 8367 576
* 8368 6830
+ 8369 5
= 8366 8370
all 8371
s 7432
* 6860 17
+ 8374 5
* 8373 8375
+ 17 8376
* 1 8375
+ 8378 17
* 8379 6861
+ 8380 5
= 8377 8381
all 8382
all 8383
spec 519 248 1365
spec 8384 127 8385
spec 8372 5 8386
spec 8361 1 8387
mp 8352 8353 8388
intro 8389
mp 8200 8347 8390
intro 8391
mp 8203 1365 8392
= 7487 8208
imp 8394 89
all 8395
imp 8396 89
* 6037 1
= 8398 5
imp 8399 89
all 8400
imp 8401 89
+ 751 5
= 8403 6074
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 6073 8408
imp 8409 89
imp 8402 8410
imp 6081 8411
+ 8363 112
* 8142 8413
= 169 6083
imp 8415 89
all 8416
imp 8417 89
+ 6088 17
= 784 8419
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8418 8424
imp 8425 89
* 6083 1
= 8427 5
imp 8428 89
all 8429
imp 8430 89
+ 784 5
= 8432 8419
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8418 8437
imp 8438 89
imp 8431 8439
imp 8426 8440
all 8441
= 169 6603
imp 8443 89
all 8444
imp 8445 89
+ 6608 17
= 1238 8447
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 8446 8452
imp 8453 89
* 6603 1
= 8455 5
imp 8456 89
all 8457
imp 8458 89
+ 1238 5
= 8460 8447
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8446 8465
imp 8466 89
imp 8459 8467
imp 8454 8468
all 8469
all 8470
= 1290 526
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 524 8476
imp 8477 89
+ 1290 5
= 8479 526
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 524 8484
imp 8485 89
imp 538 8486
imp 8478 8487
all 8488
all 8489
all 8490
spec 552 576 1365
spec 8491 263 8492
spec 8471 5 8493
spec 8442 1 8494
spec 8412 8414 8495
mp 592 8496 1365
= 7487 8205
imp 8498 89
all 8499
imp 8500 89
* 850 583
s 8502
* 8503 127
s 8504
= 8398 8505
imp 8506 89
all 8507
imp 8508 89
* 8505 5
= 8398 8510
imp 8511 89
all 8512
imp 8513 89
imp 8509 8514
= 8427 17
imp 8516 89
all 8517
imp 8518 89
= 8427 69
imp 8520 89
all 8521
imp 8522 89
imp 8519 8523
all 8524
spec 333 8139 1365
spec 8525 8142 8526
spec 8515 8413 8527
= 7 576
imp 8529 89
all 8530
imp 8531 89
* 6 583
s 8533
* 8534 1
= 8535 8505
imp 8536 89
all 8537
imp 8538 89
imp 8532 8539
spec 8540 5 1365
mp 575 8541 1365
mp 8501 8528 8542
mp 8397 8497 8543
intro 8544
intro 8545
gen 8546
gen 8547
mp 8220 8393 8548
intro 8549
mp 8223 8229 8550
intro 8551
mp 8191 1365 8552
intro 8553
gen 8554
mp 8150 8173 8555
intro 8556
dne 8557
intro 8558
intro 8559
intro 8560
gen 8561
gen 8562
gen 8563
gen 8564
mp 616 8137 8565
intro 8566
mp 524 1365 1365
intro 8568
intro 8569
mp 532 1365 8570
intro 8571
dne 8572
mp 524 1365 8573
mp 530 1365 1365
intro 8575
intro 8576
mp 532 1365 8577
intro 8578
dne 8579
+ 576 17
= 8581 8174
imp 8582 89
all 8583
imp 8584 89
= 7409 17
imp 8586 89
all 8587
+ 583 112
+ 6866 127
= 8589 8590
imp 8591 89
all 8592
imp 8593 89
* 8 6830
+ 8595 112
= 8581 8596
spec 8592 8 1365
* 18 6861
+ 8599 127
= 3705 8600
* 5 6830
+ 8602 112
= 1 583
refl 576
law 8605
subst 8604 576 8603 1365 8606
* 17 6861
+ 8608 127
+ 8609 1
= 8610 8600
* 6861 5
= 1 8612
refl 7409
law 8614
subst 8613 7409 17 1365 8615
subst 2570 17 7409 8616 2579
+ 8609 8612
= 8618 1
* 127 263
* 1 8620
* 5 8620
+ 264 112
+ 8622 8623
+ 5 8624
+ 2834 8625
+ 8621 8626
+ 1 8627
= 1 8600
= 8600 1
+ 8622 264
+ 5 8631
+ 2834 8632
+ 8621 8633
+ 1 8634
+ 8635 112
* 263 576
* 5 8637
* 17 8637
+ 8639 4262
+ 17 8640
+ 906 8641
+ 8638 8642
+ 5 8643
+ 8644 127
= 8645 1
+ 8634 112
+ 1 8647
+ 8643 127
+ 5 8649
= 8650 8
= 8649 1
+ 8633 112
+ 8621 8653
+ 8642 127
+ 8638 8655
+ 8638 1
= 8656 8657
= 8655 1
+ 8632 112
+ 2834 8660
+ 8641 127
+ 906 8662
+ 906 1
= 8663 8664
= 8662 1
+ 8631 112
+ 5 8667
+ 8640 127
+ 17 8669
= 8670 25
+ 8640 1
+ 4262 1
+ 8639 8673
= 8672 8674
* 576 583
* 112 8676
+ 8677 5
+ 8678 1
+ 8677 8
= 8679 8680
all 8681
spec 23 8622 1365
spec 8682 264 8683
spec 8675 112 8684
refl 8668
law 8686
subst 8671 8667 8624 8685 8687
+ 8641 1
+ 17 8672
= 8689 8690
+ 112 8
= 159 8692
all 8693
spec 23 5 1365
spec 8694 8631 8695
spec 8691 112 8696
subst 8666 8668 8625 8688 8697
refl 8661
law 8699
subst 8665 8660 8625 8698 8700
+ 8642 1
+ 906 8689
= 8702 8703
* 17 583
+ 8705 5
+ 8706 1
+ 8705 8
= 8707 8708
all 8709
spec 23 2834 1365
spec 8710 8632 8711
spec 8704 112 8712
subst 8659 8661 8626 8701 8713
refl 8654
law 8715
subst 8658 8653 8626 8714 8716
+ 8643 1
+ 8638 8702
= 8718 8719
* 17 8676
+ 8721 5
+ 8722 1
+ 8721 8
= 8723 8724
all 8725
spec 23 8621 1365
spec 8726 8633 8727
spec 8720 112 8728
subst 8652 8654 8627 8717 8729
refl 8648
law 8731
subst 8651 8647 8627 8730 8732
+ 8644 1
+ 5 8718
= 8734 8735
spec 23 1 1365
spec 22 8634 8737
spec 8736 112 8738
subst 8646 8648 8628 8733 8739
= 8600 7580
= 8599 1
+ 8620 263
+ 51 8743
* 13 8744
+ 5 17
+ 8637 576
+ 51 8747
* 8746 8748
= 8749 1
+ 8621 2834
+ 1 8751
+ 8752 8632
+ 8638 906
+ 5 8754
+ 8755 8641
= 8756 1
+ 8751 8632
+ 1 8758
+ 8754 8641
+ 5 8760
= 8761 8
+ 8754 1
+ 8638 8664
= 8763 8764
spec 8726 2834 8727
spec 8765 8632 8766
refl 8759
law 8768
subst 8762 8758 8634 8767 8769
+ 8755 1
+ 5 8763
= 8771 8772
spec 22 8751 8737
spec 8773 8632 8774
subst 8757 8759 8635 8770 8775
* 1 8744
* 5 8744
+ 8777 8778
* 5 8748
* 17 8748
+ 8780 8781
= 8782 1
+ 8752 8778
+ 8755 8781
= 8785 8771
= 8781 1
* 5 51
* 5 8743
+ 8788 8789
* 17 51
* 17 8747
+ 8791 8792
= 8793 1
+ 5 8789
+ 17 8792
= 8796 25
+ 8637 1
* 17 8798
+ 8639 70
= 8799 8800
* 112 8
+ 148 322
= 8802 8803
all 8804
spec 74 5 1365
spec 8805 8620 8806
spec 8801 263 8807
refl 8795
law 8809
subst 8797 8789 8631 8808 8810
+ 1 8792
= 8793 8812
refl 8790
law 8814
subst 8813 8788 5 3417 8815
subst 8794 8795 8632 8811 8816
* 17 300
+ 8791 70
= 8818 8819
spec 8805 51 8806
spec 8820 8743 8821
subst 8787 8790 8632 8817 8822
refl 8784
law 8824
subst 8786 8778 8632 8823 8825
+ 1 8781
= 8782 8827
= 8780 1
* 1 8743
+ 52 8830
* 5 8747
+ 8788 8832
= 8833 1
+ 1 8830
+ 5 8832
= 8836 8
* 5 8798
+ 8638 59
= 8838 8839
spec 74 1 1365
spec 73 8620 8841
spec 8840 263 8842
refl 8835
law 8844
subst 8837 8830 8751 8843 8845
+ 1 8832
= 8833 8847
spec 53 1 1365
refl 8831
law 8850
subst 8848 52 1 8849 8851
subst 8834 8835 8752 8846 8852
* 5 300
+ 8788 59
= 8854 8855
spec 73 51 8841
spec 8856 8743 8857
subst 8829 8831 8752 8853 8858
refl 8779
law 8860
subst 8828 8777 8752 8859 8861
subst 8783 8784 8753 8826 8862
* 8746 1
+ 59 70
= 8864 8865
spec 80 1 1365
spec 79 5 8867
spec 8866 8744 8868
subst 8750 8779 8753 8863 8869
subst 8750 8753 8635 8776 8870
* 13 6830
* 8746 6861
= 8873 8864
= 6861 1
+ 8743 51
+ 8747 51
= 8877 1
+ 51 263
+ 8620 8879
+ 8637 300
+ 51 8798
= 8881 8882
+ 8676 8
+ 8676 1
+ 5 8885
= 8884 8886
all 8887
spec 34 8620 1365
spec 8888 51 8889
spec 8883 263 8890
+ 8620 3748
+ 576 51
+ 8637 8893
= 8894 8798
+ 1 576
= 2039 8896
spec 15 263 1365
spec 8897 51 8898
refl 8892
law 8900
subst 8895 3748 8879 8899 8901
+ 8747 1
+ 8637 2039
= 8903 8904
+ 8676 5
+ 8906 1
= 8907 8884
all 8908
spec 23 8620 1365
spec 8909 263 8910
spec 8905 51 8911
subst 8878 8892 8880 8902 8912
subst 8878 8880 8744 8891 8913
s 8743
= 1 8877
+ 8743 0
s 8917
+ 8747 0
s 8919
= 8920 193
add0 8743
law 8922
refl 8918
law 8924
subst 8921 8917 8743 8923 8925
addS 8743 0
law 8927
subst 8878 8918 8915 8926 8928
refl 8876
law 8930
subst 8916 8876 8915 8929 8931
= 6861 193
= 6860 1
* 3734 263
* 8879 576
= 8936 1
+ 263 8620
spec 8897 8620 8898
+ 8265 8620
* 51 576
+ 8941 8637
+ 1 8637
= 8942 8943
spec 56 263 1365
refl 8940
law 8946
subst 8944 8265 263 8945 8947
* 8879 1
+ 55 2892
= 8949 8950
+ 51 5
* 8952 1
+ 55 59
= 8953 8954
all 8955
spec 80 51 1365
spec 8956 127 8957
spec 8951 263 8958
subst 8937 8940 8938 8948 8959
subst 8937 8938 8743 8939 8960
= 6860 3476
= 624 1
= 1 3748
= 3748 1
+ 127 0
s 8966
= 3328 193
add0 127
law 8969
refl 8967
law 8971
subst 8968 8966 127 8970 8972
addS 127 0
law 8974
subst 8965 8967 622 8973 8975
refl 3746
law 8977
subst 8964 3746 622 8976 8978
subst 8963 3746 3734 3751 8979
refl 6829
law 8981
subst 8962 622 3734 8980 8982
subst 8934 8935 8743 8961 8983
refl 6830
law 8985
subst 8933 6829 8743 8984 8986
subst 8875 8915 8876 8932 8987
subst 8875 8876 8744 8914 8988
refl 8872
law 8990
subst 8874 6830 8744 8989 8991
= 8599 6866
spec 8119 1 8120
refl 8595
law 8995
subst 8993 8 13 8994 8996
subst 8742 8872 8745 8992 8997
subst 8742 8745 8635 8871 8998
refl 8596
law 9000
subst 8741 8595 8635 8999 9001
subst 8630 8636 8628 8740 9002
subst 8629 8596 8628 9003 9001
+ 8625 8752
+ 4262 127
+ 8639 9006
+ 17 9007
+ 9008 8755
= 9009 1
+ 2834 8624
+ 8621 9011
+ 1 9012
+ 5 9013
+ 906 9007
+ 8638 9015
+ 5 9016
+ 17 9017
= 9018 1
+ 5 9012
+ 1 9020
+ 17 9016
+ 5 9022
= 9023 8
= 9022 1
+ 5 9011
+ 8621 9026
+ 17 9015
+ 8638 9028
= 9029 8657
+ 17 8664
+ 906 25
= 9031 9032
+ 5 113
= 8692 9034
all 9035
spec 34 5 1365
spec 9036 2834 9037
spec 9033 8624 9038
refl 9027
law 9040
subst 9030 9026 8626 9039 9041
+ 17 8657
+ 8638 25
= 9043 9044
spec 9036 8621 9037
spec 9045 9011 9046
subst 9025 9027 8627 9042 9047
refl 9021
law 9049
subst 9024 9020 8627 9048 9050
spec 9036 1 9037
spec 32 9012 9052
subst 9019 9021 8628 9051 9053
+ 8624 8752
+ 5 9055
+ 9007 8755
+ 17 9057
= 9058 25
= 9057 1
+ 2834 8623
+ 8621 9061
+ 1 9062
+ 8622 9063
+ 906 9006
+ 8638 9065
+ 5 9066
+ 8639 9067
= 9068 1
+ 8622 9062
+ 1 9070
+ 8639 9066
+ 5 9072
= 9073 8
= 9072 1
+ 8622 9061
+ 8621 9076
+ 8639 9065
+ 8638 9078
= 9079 8657
+ 8639 8664
+ 8639 1
+ 906 9082
= 9081 9083
+ 8677 1
+ 5 9085
= 8680 9086
all 9087
spec 34 8622 1365
spec 9088 2834 9089
spec 9084 8623 9090
refl 9077
law 9092
subst 9080 9076 9011 9091 9093
+ 8639 8657
+ 8638 9082
= 9095 9096
spec 9088 8621 9089
spec 9097 9061 9098
subst 9075 9077 9012 9094 9099
refl 9071
law 9101
subst 9074 9070 9012 9100 9102
+ 8639 8
+ 5 9082
= 9104 9105
spec 9088 1 9089
spec 9106 9062 9107
subst 9069 9071 9013 9103 9108
+ 8623 8752
+ 8622 9110
+ 9006 8755
+ 8639 9112
= 9113 9082
= 9112 1
+ 2834 112
+ 8621 9116
+ 1 9117
+ 264 9118
+ 906 127
+ 8638 9120
+ 5 9121
+ 4262 9122
= 9123 1
+ 264 9117
+ 1 9125
+ 4262 9121
+ 5 9127
= 9128 8
= 9127 1
+ 264 9116
+ 8621 9131
+ 4262 9120
+ 8638 9133
= 9134 8657
+ 4262 8664
+ 906 8673
= 9136 9137
+ 5079 8
+ 5079 1
+ 5 9140
= 9139 9141
all 9142
spec 34 264 1365
spec 9143 2834 9144
spec 9138 112 9145
refl 9132
law 9147
subst 9135 9131 9061 9146 9148
+ 4262 8657
+ 8638 8673
= 9150 9151
spec 9143 8621 9144
spec 9152 9116 9153
subst 9130 9132 9062 9149 9154
refl 9126
law 9156
subst 9129 9125 9062 9155 9157
+ 4262 8
+ 5 8673
= 9159 9160
spec 9143 1 9144
spec 9161 9117 9162
subst 9124 9126 9063 9158 9163
+ 112 8752
+ 264 9165
+ 127 8755
+ 4262 9167
= 9168 8673
= 9167 1
+ 112 8751
+ 1 9171
+ 127 8754
+ 5 9173
= 9174 8
= 9173 1
+ 112 2834
+ 8621 9177
+ 127 906
+ 8638 9179
= 9180 8657
= 128 7580
spec 15 112 1365
spec 9182 2834 9183
refl 9178
law 9185
subst 9181 9177 9116 9184 9186
+ 127 8657
+ 8638 128
= 9188 9189
+ 263 8
+ 5 1652
= 9191 9192
all 9193
spec 34 112 1365
spec 9194 8621 9195
spec 9190 2834 9196
subst 9176 9178 9117 9187 9197
refl 9172
law 9199
subst 9175 9171 9117 9198 9200
spec 9194 1 9195
spec 3741 8751 9202
subst 9170 9172 9118 9201 9203
refl 9166
law 9205
subst 9169 9165 9118 9204 9206
+ 9006 1
+ 4262 128
= 9208 9209
+ 5079 5
+ 9211 1
= 9212 9139
all 9213
spec 23 264 1365
spec 9214 112 9215
spec 9210 8752 9216
subst 9115 9166 9119 9207 9217
subst 9115 9119 9063 9164 9218
refl 9111
law 9220
subst 9114 9110 9063 9219 9221
+ 9007 1
+ 8639 9208
= 9223 9224
spec 8682 8623 8683
spec 9225 8752 9226
subst 9060 9111 9064 9222 9227
subst 9060 9064 9013 9109 9228
refl 9056
law 9230
subst 9059 9055 9013 9229 9231
+ 9008 1
+ 17 9223
= 9233 9234
spec 8694 8624 8695
spec 9235 8752 9236
subst 9010 9056 9014 9232 9237
subst 9010 9014 8628 9054 9238
+ 8625 7409
+ 9008 8612
= 9241 9233
= 8612 1
* 8744 1
* 8748 5
= 9245 1
* 8743 1
+ 55 9247
* 8747 5
+ 229 9249
= 9250 1
+ 1 9247
+ 5 9249
= 9253 8
= 9249 1
* 8620 1
+ 9256 2892
* 8637 5
* 576 5
+ 9258 9259
= 9260 1
+ 8621 2892
+ 8638 9259
= 9263 8657
* 576 1
= 9265 3476
spec 66 263 1365
spec 9266 1 9267
refl 9262
law 9269
subst 9264 2892 2834 9268 9270
+ 1 9259
= 9260 9272
= 9258 1
* 127 2834
* 263 906
= 9276 1
* 2811 263
* 264 1
* 5 2892
= 9279 9280
spec 85 127 3607
spec 9281 263 9282
* 2887 263
* 3621 576
= 9285 3476
= 2892 2834
spec 66 127 1365
spec 9287 1 9288
refl 9284
law 9290
subst 9286 2887 2811 9289 9291
= 1 9285
* 9259 1
* 576 59
= 9294 9295
all 9296
spec 86 127 1365
spec 9297 1 9298
spec 3624 263 9299
subst 9293 9284 9275 9300 9291
subst 9277 9284 9278 9292 9301
subst 9277 9278 8621 9283 9302
* 127 2892
* 263 9259
= 9305 2892
refl 9304
law 9307
subst 9306 2892 2834 9268 9308
* 8637 1
* 263 9265
= 9310 9311
spec 9297 263 9298
spec 9312 1 9313
subst 9274 9304 9275 9309 9314
subst 9274 9275 8621 9303 9315
refl 9257
law 9317
subst 9273 9256 8621 9316 9318
subst 9261 9262 8751 9271 9319
* 8747 1
+ 9310 9265
= 9321 9322
* 8906 1
* 8676 1
+ 9325 59
= 9324 9326
all 9327
spec 80 8620 1365
spec 9328 263 9329
spec 9323 1 9330
subst 9255 9257 8751 9320 9331
refl 9252
law 9333
subst 9254 9247 8751 9332 9334
+ 1 9249
= 9250 9336
spec 56 1 1365
refl 9248
law 9339
subst 9337 55 1 9338 9340
subst 9251 9252 8752 9335 9341
* 8748 1
+ 55 9321
= 9343 9344
spec 8956 8743 8957
spec 9345 1 9346
subst 9246 9248 8752 9342 9347
= 8612 64
subst 9349 6830 8744 8989 8615
subst 9243 9244 8752 9348 9350
refl 9240
law 9352
subst 9242 7409 8752 9351 9353
+ 1 8612
= 8618 9355
= 8609 1
= 8609 7580
= 8608 1
= 8608 70
refl 8602
law 9361
subst 9360 6830 8744 8989 9362
subst 9359 8778 8632 8823 9363
refl 8603
law 9365
subst 9358 8602 8632 9364 9366
subst 9357 8660 8625 8698 9367
+ 8603 7409
refl 9369
law 9370
subst 9356 8603 8625 9368 9371
subst 8619 9240 9005 9354 9372
subst 8619 9005 8628 9239 9373
subst 8619 8628 8596 9004 9374
subst 8611 7409 17 8617 9375
subst 8601 8603 576 8607 9376
mp 8597 8598 9377
intro 9378
mp 8594 1365 9379
intro 9380
gen 9381
mp 8588 1365 9382
intro 9383
dne 9384
mp 8585 1365 9385
intro 9386
gen 9387
mp 529 8580 9388
intro 9389
dne 9390
mp 543 8574 9391
intro 9392
intro 9393
intro 9394
gen 9395
gen 9396
gen 9397
gen 9398
gen 9399
mp 553 8567 9400
intro 9401
+ 3324 17
* 727 9403
+ 112 9404
= 9405 1
* 5 112
* 1 9407
* 17 112
* 1 9409
* 112 112
* 17 9411
* 1 9412
+ 17 9409
+ 5 9414
+ 9413 9415
+ 9410 9416
+ 9408 9417
+ 64 9418
* 5 9403
+ 9420 112
* 9421 622
+ 9422 17
= 1 9423
= 9423 1
+ 9413 9414
+ 9410 9426
+ 9408 9427
+ 64 9428
+ 9429 5
* 5 17
* 5 5218
* 112 127
* 5 9433
* 127 127
* 112 9435
* 5 9436
+ 112 9433
+ 9437 9438
+ 9434 9439
+ 9432 9440
+ 9431 9441
+ 9442 17
= 9443 1
+ 9428 5
+ 64 9445
+ 9441 17
+ 9431 9447
+ 9431 1
= 9448 9449
= 9447 1
+ 9427 5
+ 9408 9452
+ 9440 17
+ 9432 9454
+ 9432 1
= 9455 9456
= 9454 1
+ 9426 5
+ 9410 9459
+ 9439 17
+ 9434 9461
+ 9434 1
= 9462 9463
= 9461 1
+ 9414 5
+ 9413 9466
+ 9438 17
+ 9437 9468
+ 9437 1
= 9469 9470
= 9468 1
+ 5 9409
+ 17 9473
+ 112 25
+ 17 113
= 9475 9476
spec 3742 5 3743
spec 9477 9409 9478
+ 9409 5
+ 17 9480
+ 9433 17
+ 112 9482
= 9483 113
+ 9433 1
+ 1 9433
= 9485 9486
spec 15 9409 1365
spec 9487 5 9488
refl 9481
law 9490
subst 9484 9480 9473 9489 9491
+ 9438 1
+ 112 9485
= 9493 9494
spec 3761 9409 3762
spec 9495 5 9496
subst 9472 9481 9474 9492 9497
subst 9472 9474 9415 9479 9498
refl 9467
law 9500
subst 9471 9466 9415 9499 9501
+ 9439 1
+ 9437 9493
= 9503 9504
* 263 263
* 127 9506
* 17 9507
+ 9508 5
+ 9509 1
+ 9508 8
= 9510 9511
all 9512
spec 23 9413 1365
spec 9513 9414 9514
spec 9505 5 9515
subst 9465 9467 9416 9502 9516
refl 9460
law 9518
subst 9464 9459 9416 9517 9519
+ 9440 1
+ 9434 9503
= 9521 9522
* 17 8620
+ 9524 5
+ 9525 1
+ 9524 8
= 9526 9527
all 9528
spec 23 9410 1365
spec 9529 9426 9530
spec 9523 5 9531
subst 9458 9460 9417 9520 9532
refl 9453
law 9534
subst 9457 9452 9417 9533 9535
+ 9441 1
+ 9432 9521
= 9537 9538
* 17 858
+ 9540 5
+ 9541 1
+ 9540 8
= 9542 9543
all 9544
spec 23 9408 1365
spec 9545 9427 9546
spec 9539 5 9547
subst 9451 9453 9418 9536 9548
refl 9446
law 9550
subst 9450 9445 9418 9549 9551
+ 9442 1
+ 9431 9537
= 9553 9554
+ 9480 1
+ 9409 8
= 9556 9557
all 9558
spec 23 64 1365
spec 9559 9428 9560
spec 9555 5 9561
subst 9444 9446 9419 9552 9562
= 9423 42
= 9422 1
+ 9410 17
+ 64 9566
* 9567 3678
+ 9434 112
+ 9431 9569
* 9570 3734
= 9571 1
+ 64 9408
+ 9573 9427
+ 9431 9432
+ 9575 1
+ 9431 9456
= 9576 9577
spec 9559 9408 9560
spec 9578 9427 9579
* 64 3678
* 9566 3678
+ 9581 9582
* 9431 3734
* 9569 3734
+ 9584 9585
= 9586 1
+ 9573 9582
+ 9575 9585
= 9589 9576
= 9585 1
+ 9410 9413
+ 9592 9414
+ 9434 9437
+ 9594 1
+ 9434 9470
= 9595 9596
spec 9529 9413 9530
spec 9597 9414 9598
* 9410 3678
* 17 3678
+ 9600 9601
* 9434 3734
* 112 3734
+ 9603 9604
= 9605 1
+ 9592 9601
+ 9594 9604
= 9608 9595
= 9604 1
+ 8791 9409
* 112 51
+ 9612 9433
= 9613 9486
spec 53 17 1365
refl 9611
law 9616
subst 9614 8791 17 9615 9617
* 112 300
+ 9612 322
= 9619 9620
* 127 8
+ 2962 2887
= 9622 9623
all 9624
spec 74 17 1365
spec 9625 51 9626
spec 9621 112 9627
subst 9610 9611 9414 9618 9628
refl 9607
law 9630
subst 9609 9601 9414 9629 9631
+ 1 9604
= 9605 9633
= 9603 1
* 9410 51
* 9410 112
+ 9636 9637
* 9434 51
* 9434 127
+ 9639 9640
= 9641 1
+ 9410 9637
+ 9434 9640
= 9644 9463
= 9640 1
* 9409 112
* 1 9647
* 9433 127
* 5 9649
= 9650 59
* 9433 1
* 112 2887
= 9652 9653
all 3620
spec 86 17 1365
spec 9655 112 9656
spec 9654 112 9657
refl 9648
law 9659
subst 9651 9647 9412 9658 9660
* 9434 1
* 5 9652
= 9662 9663
spec 85 9409 3607
spec 9664 112 9665
subst 9646 9648 9413 9661 9666
refl 9643
law 9668
subst 9645 9637 9413 9667 9669
+ 1 9640
= 9641 9671
spec 53 9410 1365
refl 9638
law 9674
subst 9672 9636 9410 9673 9675
subst 9642 9643 9592 9670 9676
* 9434 300
+ 9639 9662
= 9678 9679
* 9524 8
* 9524 5
* 9524 1
+ 9682 9683
= 9681 9684
all 9685
spec 74 9410 1365
spec 9686 51 9687
spec 9680 112 9688
subst 9635 9638 9592 9677 9689
refl 9602
law 9691
subst 9634 9600 9592 9690 9692
subst 9606 9607 9593 9632 9693
* 9569 1
+ 9662 322
= 9695 9696
* 9525 1
+ 9683 59
= 9698 9699
all 9700
spec 80 9410 1365
spec 9701 17 9702
spec 9697 3678 9703
subst 9591 9602 9593 9694 9704
subst 9591 9593 9427 9599 9705
refl 9588
law 9707
subst 9590 9582 9427 9706 9708
+ 1 9585
= 9586 9710
= 9584 1
* 64 51
* 64 112
+ 9713 9714
* 9431 51
* 9431 127
+ 9716 9717
= 9718 1
+ 64 9714
+ 9431 9717
= 9721 9449
* 9431 1
* 5 70
= 9723 9724
spec 85 5 3607
spec 9725 112 9726
refl 9720
law 9728
subst 9722 9714 9408 9727 9729
+ 1 9717
= 9718 9731
spec 53 64 1365
refl 9715
law 9734
subst 9732 9713 64 9733 9735
subst 9719 9720 9573 9730 9736
* 9431 300
+ 9716 9723
= 9738 9739
* 9409 8
* 9409 5
* 9409 1
+ 9742 9743
= 9741 9744
all 9745
spec 74 64 1365
spec 9746 51 9747
spec 9740 112 9748
subst 9712 9715 9573 9737 9749
refl 9583
law 9751
subst 9711 9581 9573 9750 9752
subst 9587 9588 9574 9709 9753
* 9570 1
+ 9723 9695
= 9755 9756
* 9480 1
+ 9743 59
= 9758 9759
all 9760
spec 80 64 1365
spec 9761 9566 9762
spec 9757 3678 9763
subst 9572 9583 9574 9754 9764
subst 9572 9574 9429 9580 9765
* 9567 367
* 9570 622
= 9768 9755
= 622 1
spec 9182 51 9183
= 1 3746
= 3746 1
= 8967 193
add0 112
law 9775
refl 3713
law 9777
subst 9774 3450 112 9776 9778
addS 112 0
law 9780
subst 9773 3713 367 9779 9781
refl 3709
law 9783
subst 9772 3709 367 9782 9784
subst 9770 3709 3678 9771 9785
refl 9767
law 9787
subst 9769 367 3678 9786 9788
* 1 622
= 9422 9790
= 9421 1
+ 64 9410
+ 9793 17
+ 9431 9434
+ 9795 1
+ 9431 9463
= 9796 9797
spec 9559 9410 9560
spec 9798 17 9799
= 9421 3705
= 9420 1
* 1 9473
* 5 25
+ 9431 59
= 9804 9805
spec 73 5 8841
spec 9806 9409 9807
= 9420 59
= 9403 1
= 9403 42
spec 3611 17 3612
refl 509
law 9813
subst 9811 417 9409 9812 9814
subst 9810 9480 9473 9489 9815
refl 512
law 9817
subst 9809 509 9473 9816 9818
subst 9802 9803 9793 9808 9819
refl 513
law 9821
subst 9801 512 9793 9820 9822
subst 9792 9794 9567 9800 9823
refl 514
law 9825
subst 9791 513 9567 9824 9826
subst 9565 9767 9568 9789 9827
subst 9565 9568 9429 9766 9828
refl 515
law 9830
subst 9564 514 9429 9829 9831
subst 9425 9430 9419 9563 9832
subst 9424 515 9419 9833 9831
+ 9413 9473
+ 9410 9835
+ 9408 9836
+ 64 9837
+ 17 9838
+ 17 9433
+ 9437 9840
+ 9434 9841
+ 9432 9842
+ 9431 9843
+ 112 9844
= 9845 1
+ 17 9837
+ 64 9847
+ 112 9843
+ 9431 9849
= 9850 9449
= 9849 1
+ 17 9836
+ 9408 9853
+ 112 9842
+ 9432 9855
= 9856 9456
= 9855 1
+ 17 9835
+ 9410 9859
+ 112 9841
+ 9434 9861
= 9862 9463
= 9861 1
+ 9413 9474
+ 112 9840
+ 9437 9866
= 9867 9470
refl 9865
law 9869
subst 9868 9474 9415 9479 9870
+ 112 9470
+ 9437 113
= 9872 9873
spec 3742 9413 3743
spec 9874 9473 9875
subst 9864 9865 9416 9871 9876
refl 9860
law 9878
subst 9863 9859 9416 9877 9879
+ 112 9463
+ 9434 113
= 9881 9882
spec 3742 9410 3743
spec 9883 9835 9884
subst 9858 9860 9417 9880 9885
refl 9854
law 9887
subst 9857 9853 9417 9886 9888
+ 112 9456
+ 9432 113
= 9890 9891
spec 3742 9408 3743
spec 9892 9836 9893
subst 9852 9854 9418 9889 9894
refl 9848
law 9896
subst 9851 9847 9418 9895 9897
+ 112 9449
+ 9431 113
= 9899 9900
spec 3742 64 3743
spec 9901 9837 9902
subst 9846 9848 9419 9898 9903
= 9405 113
= 9404 1
+ 1 1027
+ 51 9907
* 9908 9473
+ 5 3603
+ 51 9910
* 9911 9840
= 9912 1
+ 9408 9592
+ 64 9914
+ 9473 9915
+ 9432 9594
+ 9431 9917
+ 9840 9918
= 9919 1
+ 9413 9409
+ 9410 9921
+ 9408 9922
+ 64 9923
+ 5 9924
+ 9437 9433
+ 9434 9926
+ 9432 9927
+ 9431 9928
+ 17 9929
= 9930 1
+ 5 9923
+ 64 9932
+ 17 9928
+ 9431 9934
= 9935 9449
= 9934 1
+ 5 9922
+ 9408 9938
+ 17 9927
+ 9432 9940
= 9941 9456
= 9940 1
+ 5 9921
+ 9410 9944
+ 17 9926
+ 9434 9946
= 9947 9463
+ 17 9470
+ 9437 25
= 9949 9950
spec 9036 9413 9037
spec 9951 9409 9952
refl 9945
law 9954
subst 9948 9944 9835 9953 9955
+ 17 9463
+ 9434 25
= 9957 9958
spec 9036 9410 9037
spec 9959 9921 9960
subst 9943 9945 9836 9956 9961
refl 9939
law 9963
subst 9942 9938 9836 9962 9964
+ 17 9456
+ 9432 25
= 9966 9967
spec 9036 9408 9037
spec 9968 9922 9969
subst 9937 9939 9837 9965 9970
refl 9933
law 9972
subst 9936 9932 9837 9971 9973
+ 17 9449
+ 9431 25
= 9975 9976
spec 9036 64 9037
spec 9977 9923 9978
subst 9931 9933 9838 9974 9979
+ 9409 9915
+ 5 9981
+ 9433 9918
+ 17 9983
= 9984 25
= 9983 1
+ 9409 9914
+ 64 9987
+ 9433 9917
+ 9431 9989
= 9990 9449
= 9989 1
+ 9409 9592
+ 9408 9993
+ 9433 9594
+ 9432 9995
= 9996 9456
= 9995 1
+ 9409 9413
+ 9410 9999
+ 9433 9437
+ 9434 10001
= 10002 9463
spec 9487 9413 9488
refl 10000
law 10005
subst 10003 9999 9921 10004 10006
+ 9433 9463
+ 9434 9485
= 10008 10009
+ 8620 8
+ 8620 1
+ 5 10012
= 10011 10013
all 10014
spec 34 9409 1365
spec 10015 9410 10016
spec 10010 9413 10017
subst 9998 10000 9922 10007 10018
refl 9994
law 10020
subst 9997 9993 9922 10019 10021
+ 9433 9456
+ 9432 9485
= 10023 10024
spec 10015 9408 10016
spec 10025 9592 10026
subst 9992 9994 9923 10022 10027
refl 9988
law 10029
subst 9991 9987 9923 10028 10030
+ 9433 9449
+ 9431 9485
= 10032 10033
spec 10015 64 10016
spec 10034 9914 10035
subst 9986 9988 9924 10031 10036
refl 9982
law 10038
subst 9985 9981 9924 10037 10039
+ 9840 1
+ 17 9485
= 10041 10042
spec 8694 9409 8695
spec 10043 9915 10044
subst 9920 9982 9925 10040 10045
subst 9920 9925 9838 9980 10046
* 51 9473
* 9907 9473
+ 10048 10049
* 51 9840
* 9910 9840
+ 10051 10052
= 10053 1
+ 9473 10049
+ 9840 10052
= 10056 10041
= 10052 1
+ 9408 9413
+ 9793 10059
+ 9432 9437
+ 9795 10061
= 10062 1
+ 9410 10059
+ 64 10064
+ 9434 10061
+ 9431 10066
= 10067 9449
+ 9434 9456
+ 9432 9463
= 10069 10070
+ 9524 1
+ 5 10072
= 9527 10073
all 10074
spec 34 9410 1365
spec 10075 9408 10076
spec 10071 9413 10077
refl 10065
law 10079
subst 10068 10064 9914 10078 10080
spec 9798 10059 9799
subst 10063 10065 9915 10081 10082
* 1027 9473
+ 9803 10084
* 5 9840
* 3603 9840
+ 10086 10087
= 10088 1
+ 9793 10084
+ 9795 10087
= 10091 9796
= 10087 1
* 1027 5
* 1027 9409
+ 10094 10095
* 3603 17
* 3603 9433
+ 10097 10098
= 10099 1
+ 9408 10095
+ 9432 10098
= 10102 9456
= 10098 1
* 112 9409
* 1 10105
* 127 9433
* 5 10107
= 10108 59
= 10107 1
* 417 112
* 3324 127
= 10112 2811
refl 10111
law 10114
subst 10113 417 9409 9812 10115
= 1 10112
* 3324 1
* 127 322
= 10118 10119
spec 3625 17 3626
spec 10120 112 10121
subst 10117 10111 10105 10122 10115
subst 10110 10111 9647 10116 10123
subst 10110 9647 9412 9658 10124
refl 10106
law 10126
subst 10109 10105 9412 10125 10127
spec 3606 9409 3608
subst 10104 10106 9413 10128 10129
refl 10101
law 10131
subst 10103 10095 9413 10130 10132
+ 1 10098
= 10099 10134
= 10097 1
* 1 148
* 5 146
= 10138 59
spec 3611 5 3612
refl 10137
law 10141
subst 10139 148 9407 10140 10142
spec 3606 5 3608
subst 10136 10137 9408 10143 10144
refl 10096
law 10146
subst 10135 10094 9408 10145 10147
subst 10100 10101 10059 10133 10148
* 3603 25
+ 10097 3604
= 10150 10151
* 17 263
* 10153 8
* 10153 5
* 10153 1
+ 10155 10156
= 10154 10157
all 10158
spec 74 1027 1365
spec 10159 5 10160
spec 10152 9409 10161
subst 10093 10096 10059 10149 10162
refl 10090
law 10164
subst 10092 10084 10059 10163 10165
+ 1 10087
= 10088 10167
refl 10085
law 10169
subst 10168 9803 9793 9808 10170
subst 10089 10090 10060 10166 10171
* 9910 1
+ 59 3604
= 10173 10174
spec 79 1027 8867
spec 10175 9473 10176
subst 10058 10085 10060 10172 10177
subst 10058 10060 9915 10083 10178
refl 10055
law 10180
subst 10057 10049 9915 10179 10181
+ 1 10052
= 10053 10183
= 10051 1
* 51 9409
+ 229 10186
* 51 9433
+ 4458 10188
= 10189 1
+ 5 10186
+ 17 10188
= 10192 25
spec 56 9409 1365
refl 10191
law 10195
subst 10193 10186 9409 10194 10196
+ 1 10188
= 10189 10198
spec 56 5 1365
refl 10187
law 10201
subst 10199 229 5 10200 10202
subst 10190 10191 9473 10197 10203
* 51 25
+ 4458 55
= 10205 10206
* 51 8
+ 229 55
= 10208 10209
all 10210
spec 74 51 1365
spec 10211 5 10212
spec 10207 9409 10213
subst 10185 10187 9473 10204 10214
refl 10050
law 10216
subst 10184 10048 9473 10215 10217
subst 10054 10055 9916 10182 10218
* 9911 1
+ 55 10173
= 10220 10221
spec 8956 9907 8957
spec 10222 9473 10223
subst 9913 10050 9916 10219 10224
subst 9913 9916 9838 10047 10225
* 9908 509
* 9911 9403
= 10228 10220
refl 10227
law 10230
subst 10229 509 9473 9816 10231
* 1 9403
= 9404 10233
= 727 1
+ 9907 51
+ 9910 51
= 10237 1
+ 51 1027
+ 1 10239
+ 5 300
+ 51 8
= 10241 10242
spec 34 1 1365
spec 33 51 10244
spec 10243 1027 10245
+ 1027 51
+ 1 10247
+ 3603 51
+ 5 10249
= 10250 8
+ 3603 1
+ 1 3603
= 10252 10253
spec 15 1027 1365
spec 10254 51 10255
refl 10248
law 10257
subst 10251 10247 10239 10256 10258
+ 9910 1
+ 5 10252
= 10260 10261
spec 22 1027 8737
spec 10262 51 10263
subst 10238 10248 10240 10259 10264
subst 10238 10240 9908 10246 10265
s 9907
= 1 10237
+ 9907 0
s 10269
+ 9910 0
s 10271
= 10272 193
add0 9907
law 10274
refl 10270
law 10276
subst 10273 10269 9907 10275 10277
addS 9907 0
law 10279
subst 10238 10270 10267 10278 10280
refl 10236
law 10282
subst 10268 10236 10267 10281 10283
= 727 193
= 629 1
* 3678 1
* 3734 5
= 10288 1
+ 55 322
+ 229 2962
= 10291 1
+ 1 322
+ 5 2962
= 10294 8
refl 10293
law 10296
subst 10295 322 1027 3613 10297
+ 1 2962
= 10291 10299
refl 10290
law 10301
subst 10300 55 1 9338 10302
subst 10292 10293 9907 10298 10303
* 3734 1
+ 55 2887
= 10305 10306
spec 8956 112 8957
spec 10307 1 10308
subst 10289 10290 9907 10304 10309
= 629 64
refl 372
law 10312
subst 10311 367 3678 9786 10313
subst 10286 10287 9907 10310 10314
refl 508
law 10316
subst 10285 372 9907 10315 10317
subst 10235 10267 10236 10284 10318
subst 10235 10236 9908 10266 10319
refl 510
law 10321
subst 10234 508 9908 10320 10322
subst 9906 10227 9909 10232 10323
subst 9906 9909 9838 10226 10324
refl 511
law 10326
subst 9905 510 9838 10325 10327
subst 9406 9839 9419 9904 10328
subst 9406 9419 515 9834 10329
gen 10330
gen 10331
gen 10332
gen 10333
mp 520 9402 10334
intro 10335
imp 487 8146
all 10337
imp 10338 89
all 10339
imp 10340 89
imp 204 10341
all 10342
spec 10342 1 1365
spec 92 1 1365
mp 92 10344 10345
intro 10346
imp 371 8146
all 10348
imp 10349 89
all 10350
imp 10351 89
imp 219 10352
imp 10342 10353
all 10354
= 7 0
imp 10356 89
all 10357
imp 10358 89
imp 10359 498
all 10360
imp 10361 89
all 10362
imp 10363 89
imp 97 10364
ind 10342
* 6 112
s 10367
* 10368 1
* 249 0
s 10370
= 10369 10371
imp 10372 89
all 10373
imp 10374 89
imp 10359 10375
all 10376
spec 10362 0 1365
spec 181 1 1365
imp 97 186
imp 247 10380
= 726 17
imp 10382 89
all 10383
imp 10384 89
imp 108 1387
imp 10385 10386
all 10387
spec 125 193 1365
spec 10388 0 10389
spec 10381 1 10390
mp 10359 10391 1365
mp 97 10392 4988
mp 180 10379 10393
intro 10394
dne 10395
intro 10396
gen 10397
mp 10377 10378 10398
intro 10399
intro 10400
mp 10365 10366 10401
spec 7368 5 7369
mp 102 10403 7371
mp 219 10404 1365
mp 204 1365 10405
= 7 622
imp 10407 89
all 10408
imp 10409 89
* 6861 17
s 10411
= 8156 10412
imp 10413 89
all 10414
imp 10415 89
imp 10410 10416
all 10417
imp 10418 89
all 10419
imp 10420 89
* 448 5
= 10422 8362
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
= 113 112
imp 10429 89
all 10430
imp 10431 89
* 578 5
= 10433 8373
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 1876 10440
imp 8301 10441
imp 6859 10442
imp 1210 10443
imp 1324 6905
imp 313 10445
all 10446
* 746 5
s 8398
= 10448 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 219 10456
imp 6982 10457
imp 10447 10458
imp 1984 10459
all 10460
= 59 751
imp 10462 89
all 10463
imp 10464 89
imp 432 10465
imp 313 10466
all 10467
* 779 5
* 6157 1
s 10470
= 10469 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 219 10478
imp 443 10479
imp 10468 10480
imp 1988 10481
all 10482
all 10483
spec 464 112 1365
spec 10484 17 10485
spec 10461 17 10486
spec 10444 5 10487
mp 428 10488 1365
mp 439 10489 1365
spec 92 17 1365
mp 10432 10490 10491
mp 801 10492 1365
= 7 624
imp 10494 89
all 10495
imp 10496 89
* 8503 17
s 10498
= 8535 10499
imp 10500 89
all 10501
imp 10502 89
imp 10497 10503
all 10504
imp 10505 89
all 10506
imp 10507 89
= 7 850
imp 10509 89
all 10510
imp 10511 89
* 7118 1
* 7149 17
s 10514
= 10513 10515
imp 10516 89
all 10517
imp 10518 89
imp 10512 10519
all 10520
imp 10521 89
all 10522
imp 10523 89
* 127 10499
+ 10525 17
* 8503 10526
s 10527
= 8535 10528
imp 10529 89
all 10530
imp 10531 89
imp 10497 10532
all 10533
* 17 8362
+ 10535 1
spec 10522 10536 1365
* 779 1
= 10538 5
imp 10539 89
all 10540
imp 10541 89
s 8612
* 8205 10543
* 112 10543
+ 10545 5
* 6861 10546
s 10547
= 1 10528
* 8503 1
s 10550
* 127 10551
+ 10552 1
* 8503 10553
s 10554
* 8505 10551
= 10555 10556
* 7149 1
s 10558
* 5 10559
+ 10560 1
* 7149 10561
s 10562
* 7149 5
s 10564
* 10565 10559
= 10563 10566
all 10567
spec 475 6861 1365
spec 10568 112 10569
spec 10557 5 10570
refl 10548
law 10572
subst 10549 10548 10544 10571 10573
= 1 127
imp 10575 89
* 8505 10499
= 8535 10577
imp 10578 89
all 10579
imp 10580 89
* 7149 263
s 10582
= 10538 10583
imp 10584 89
all 10585
imp 10586 89
* 10583 5
= 10538 10588
imp 10589 89
all 10590
imp 10591 89
imp 10587 10592
= 8455 17
imp 10594 89
all 10595
imp 10596 89
= 8455 69
imp 10598 89
all 10599
imp 10600 89
imp 10597 10601
all 10602
* 193 576
s 10604
spec 333 10605 1365
spec 10603 8205 10606
spec 10593 10543 10607
= 7 263
imp 10609 89
all 10610
imp 10611 89
= 10513 10583
imp 10613 89
all 10614
imp 10615 89
imp 8532 10616
spec 10617 1 1365
spec 210 1 1365
spec 209 127 10619
spec 336 1 1365
spec 335 127 10621
mp 10497 10622 1365
mp 1371 10620 10623
mp 10576 10624 1365
mp 10612 10618 10625
mp 8539 10608 10626
mp 10581 1365 10627
intro 10628
* 7149 112
s 10630
* 10583 10631
= 10513 10632
imp 10633 89
all 10634
imp 10635 89
subst 2716 1 127 1365 2718
* 850 751
s 10638
* 10639 1
= 10640 5
imp 10641 89
all 10642
imp 10643 89
* 10543 8205
= 1 10577
* 8505 1
* 1 8505
= 10647 10648
spec 66 8205 1365
spec 10649 10543 10650
refl 10544
law 10652
subst 10646 10544 10645 10651 10653
* 6127 1
= 10655 10499
imp 10656 89
all 10657
imp 10658 89
= 10640 10631
imp 10660 89
all 10661
imp 10662 89
* 10631 5
= 10640 10664
imp 10665 89
all 10666
imp 10667 89
imp 10663 10668
* 1424 784
s 10670
* 10671 1
= 10672 17
imp 10673 89
all 10674
imp 10675 89
= 10672 69
imp 10677 89
all 10678
imp 10679 89
imp 10676 10680
all 10681
spec 333 6098 1365
spec 10682 10543 10683
spec 10669 8205 10684
* 6098 17
= 10686 10543
spec 10657 17 1365
mp 10687 10688 1365
intro 10689
mp 10659 10685 10690
subst 10644 10645 10544 10654 10691
subst 10636 127 1 10637 10692
mp 10581 1365 10693
intro 10694
mp 10576 10629 10695
intro 10696
dne 10697
subst 10542 10544 10548 10574 10698
intro 10699
gen 10700
mp 10534 10537 10701
intro 10702
mp 10524 1365 10703
intro 10704
gen 10705
mp 10425 1365 10706
intro 10707
dne 10708
mp 10508 1365 10709
intro 10710
gen 10711
mp 10428 10493 10712
intro 10713
dne 10714
mp 10421 1365 10715
intro 10716
gen 10717
mp 10340 10406 10718
intro 10719
dne 10720
intro 10721
intro 10722
gen 10723
mp 10355 10402 10724
mp 10343 10347 10725
intro 10726
intro 10727
gen 10728
gen 10729
mp 507 10336 10730
intro 10731
s 148
* 17 10733
+ 10734 5
* 112 10735
s 10736
= 10737 1
* 17 17
* 5 10739
* 1 10740
+ 5049 9431
+ 10741 10742
+ 51 10743
s 417
* 10745 10733
= 1 10746
= 10746 1
+ 51 9431
+ 51 5049
* 10749 10750
+ 51 9409
+ 51 9407
* 10752 10753
= 10754 1
+ 10741 9431
+ 10750 10756
* 5 9412
+ 10758 9409
+ 10753 10759
= 10760 1
+ 5049 10756
+ 51 10762
+ 9407 10759
+ 51 10764
= 10765 300
+ 10758 1
+ 9407 10767
+ 9407 1
+ 10758 10769
= 10768 10770
+ 5218 8
+ 5218 1
+ 5 10773
= 10772 10774
all 10775
spec 34 5049 1365
spec 10776 10741 10777
spec 10771 9431 10778
refl 10763
law 10780
subst 10766 10762 10743 10779 10781
+ 10753 1
+ 51 10769
= 10783 10784
+ 8952 1
= 10786 10242
all 10787
spec 23 51 1365
spec 10788 5049 10789
spec 10785 10756 10790
subst 10761 10763 10744 10782 10791
* 51 10750
* 9431 10750
+ 10793 10794
* 51 10753
* 9409 10753
+ 10796 10797
= 10798 1
+ 10750 10794
+ 10753 10797
= 10801 10783
= 10797 1
+ 9431 10741
+ 9409 1
+ 1 9409
= 10805 10806
spec 15 9431 1365
spec 10807 10741 10808
* 9431 5049
+ 9716 10810
* 9409 51
* 9409 9407
+ 10812 10813
= 10814 1
+ 9431 10810
+ 9409 10813
= 10817 10805
= 10813 1
* 1 10739
* 5 10820
* 5 9411
* 17 10822
= 10823 1
* 64 10739
spec 9725 10739 9726
* 59 10739
* 69 9411
* 1 9411
= 10828 10829
= 70 5049
spec 66 5 1365
spec 10831 1 10832
refl 10827
law 10834
subst 10830 59 64 10833 10835
= 1 10828
* 148 1
* 112 59
= 10838 10839
all 10840
spec 86 5 1365
spec 10841 1 10842
spec 84 10739 10843
subst 10837 10827 10821 10844 10835
subst 10824 10827 10825 10836 10845
subst 10824 10825 10741 10826 10846
* 17 5049
* 5 10848
* 112 9407
* 17 10850
= 10851 70
= 10850 1
* 5049 17
* 9407 1
* 5 322
= 10855 10856
spec 85 17 3607
spec 10857 17 10858
* 70 17
* 148 112
= 10861 1027
= 322 1027
spec 66 17 1365
spec 10863 1 10864
refl 10860
law 10866
subst 10862 70 5049 10865 10867
= 1 10861
spec 9655 1 9656
spec 10840 17 10870
subst 10869 10860 10848 10871 10867
subst 10853 10860 10854 10868 10872
subst 10853 10854 10820 10859 10873
refl 10849
law 10875
subst 10852 10848 10820 10874 10876
* 17 322
= 9743 10878
spec 10841 17 10842
spec 10879 5049 10880
subst 10819 10849 10821 10877 10881
subst 10819 10821 10741 10847 10882
refl 10816
law 10884
subst 10818 10810 10741 10883 10885
+ 1 10813
= 10814 10887
spec 53 9431 1365
refl 10811
law 10890
subst 10888 9716 9431 10889 10891
subst 10815 10816 10804 10886 10892
* 9409 300
+ 10812 9743
= 10894 10895
* 9433 8
* 9433 5
+ 10898 9652
= 10897 10899
all 10900
spec 74 9431 1365
spec 10901 51 10902
spec 10896 5049 10903
subst 10803 10811 10804 10893 10904
subst 10803 10804 10756 10809 10905
refl 10800
law 10907
subst 10802 10794 10756 10906 10908
+ 1 10797
= 10798 10910
= 10796 1
* 51 51
* 51 5049
+ 10913 10914
* 51 9407
+ 10913 10916
= 10917 1
+ 51 10914
+ 51 10916
= 10920 300
spec 56 5049 1365
refl 10919
law 10923
subst 10921 10914 5049 10922 10924
+ 1 10916
= 10917 10926
spec 56 51 1365
refl 10915
law 10929
subst 10927 10913 51 10928 10930
subst 10918 10919 10750 10925 10931
* 51 300
+ 10913 55
= 10933 10934
spec 10211 51 10212
spec 10935 5049 10936
subst 10912 10915 10750 10932 10937
refl 10795
law 10939
subst 10911 10793 10750 10938 10940
subst 10799 10800 10757 10909 10941
* 10752 1
+ 55 9743
= 10943 10944
spec 8956 9431 8957
spec 10945 10750 10946
subst 10755 10795 10757 10942 10947
subst 10755 10757 10744 10792 10948
* 10749 466
* 10752 10733
= 10951 10943
= 10733 1
+ 5049 51
+ 1 9407
= 10769 10955
spec 15 5049 1365
spec 10956 51 10957
s 5049
+ 9407 51
= 1 10960
= 10960 1
+ 5049 0
s 10963
+ 9407 0
s 10965
= 10966 193
add0 5049
law 10968
refl 10964
law 10970
subst 10967 10963 5049 10969 10971
addS 5049 0
law 10973
subst 10962 10964 10959 10972 10974
refl 10954
law 10976
subst 10961 10954 10959 10975 10977
= 10733 193
refl 466
law 10980
subst 10979 70 5049 10865 10981
subst 10953 10959 10954 10978 10982
subst 10953 10954 10750 10958 10983
refl 10950
law 10985
subst 10952 466 10750 10984 10986
* 1 10733
= 10746 10988
= 10745 1
+ 9431 51
spec 10807 51 10808
s 9431
+ 9409 51
= 1 10994
= 10994 1
+ 9431 0
s 10997
+ 9409 0
s 10999
= 11000 193
add0 9431
law 11002
refl 10998
law 11004
subst 11001 10997 9431 11003 11005
addS 9431 0
law 11007
subst 10996 10998 10993 11006 11008
refl 10991
law 11010
subst 10995 10991 10993 11009 11011
= 10745 193
spec 10863 5 10864
refl 471
law 11015
subst 11013 69 9431 11014 11016
subst 10990 10993 10991 11012 11017
subst 10990 10991 10749 10992 11018
refl 472
law 11020
subst 10989 471 10749 11019 11021
subst 10748 10950 10751 10987 11022
subst 10748 10751 10744 10949 11023
subst 10747 472 10744 11024 11021
+ 10743 51
+ 9407 9409
+ 10758 11027
+ 11028 51
= 11029 1
+ 51 10742
+ 10741 11031
+ 10758 300
+ 51 10767
= 11033 11034
* 17 9436
+ 11036 8
+ 11036 1
+ 5 11038
= 11037 11039
all 11040
spec 34 10741 1365
spec 11041 51 11042
spec 11035 10742 11043
+ 10742 51
+ 10741 11045
+ 11027 51
+ 10758 11047
= 11048 10767
= 11047 1
+ 5049 10749
+ 9407 300
= 11052 10784
spec 10776 51 10777
spec 11053 9431 11054
+ 5049 10991
+ 9407 10994
= 11057 10769
refl 11056
law 11059
subst 11058 10991 10749 10992 11060
+ 11027 1
+ 9407 10805
= 11062 11063
+ 5218 5
+ 11065 1
= 11066 10772
all 11067
spec 23 5049 1365
spec 11068 9431 11069
spec 11064 51 11070
subst 11050 11056 11051 11061 11071
subst 11050 11051 11031 11055 11072
refl 11046
law 11074
subst 11049 11045 11031 11073 11075
+ 11028 1
+ 10758 11062
= 11077 11078
+ 11036 5
+ 11080 1
= 11081 11037
all 11082
spec 23 10741 1365
spec 11083 10742 11084
spec 11079 51 11085
subst 11030 11046 11032 11076 11086
subst 11030 11032 10744 11044 11087
s 10743
= 1 11029
+ 10743 0
s 11091
+ 11028 0
s 11093
= 11094 193
add0 10743
law 11096
refl 11092
law 11098
subst 11095 11091 10743 11097 11099
addS 10743 0
law 11101
subst 11030 11092 11089 11100 11102
refl 11026
law 11104
subst 11090 11026 11089 11103 11105
= 10737 193
= 10736 1
* 1 9431
+ 11109 5
+ 1 11110
* 17 11111
* 5 9409
+ 11113 17
+ 5 11114
* 112 11115
= 11116 1
* 17 11110
+ 70 11118
* 112 11114
+ 148 11120
= 11121 1
+ 5049 11118
+ 9407 11120
= 11124 10769
= 11120 1
* 17 11109
+ 11127 69
* 112 11113
+ 11129 417
= 11130 1
+ 10741 69
+ 10758 417
= 11133 10767
refl 11132
law 11135
subst 11134 69 9431 11014 11136
+ 1 417
= 11130 11138
= 11129 1
* 17 9431
* 1 11141
* 5 10105
= 11143 59
= 10105 1
* 9431 17
spec 10879 17 10880
* 69 17
= 10111 1027
refl 11148
law 11150
subst 11149 69 9431 11014 11151
= 1 10111
* 417 1
* 112 70
= 11154 11155
spec 9655 5 9656
spec 11156 17 11157
subst 11153 11148 11141 11158 11151
subst 11145 11148 11146 11152 11159
subst 11145 11146 10740 11147 11160
refl 11142
law 11162
subst 11144 11141 10740 11161 11163
* 5049 9431
spec 10857 9431 10858
* 70 9431
* 148 9409
= 11168 9410
refl 11167
law 11170
subst 11169 70 5049 10865 11171
= 1 11168
spec 10840 9431 10870
subst 11173 11167 11127 11174 11171
subst 11140 11167 11165 11172 11175
subst 11140 11165 11142 11166 11176
subst 11140 11142 10741 11164 11177
refl 11128
law 11179
subst 11139 11127 10741 11178 11180
subst 11131 11132 10756 11137 11181
+ 11113 1
* 112 11183
+ 11129 322
= 11184 11185
spec 9625 11109 9626
spec 11186 5 11187
subst 11126 11128 10756 11182 11188
refl 11123
law 11190
subst 11125 11118 10756 11189 11191
+ 1 11120
= 11121 11193
refl 11119
law 11195
subst 11194 70 5049 10865 11196
subst 11122 11123 10762 11192 11197
spec 9625 1 9626
spec 8804 11110 11199
subst 11117 11119 10762 11198 11200
subst 11117 10762 10743 10779 11201
= 10736 322
= 10735 1
+ 11110 1
+ 11114 5
= 11206 1
+ 11109 13
+ 11113 8
+ 5 11183
= 11209 11210
* 17 9433
+ 11212 8
+ 11212 1
+ 5 11214
= 11213 11215
all 11216
spec 34 11109 1365
spec 11217 1 11218
spec 11211 5 11219
+ 11109 8
+ 11113 18
= 11222 11183
refl 11221
law 11224
subst 11223 8 13 8994 11225
+ 11114 1
+ 11113 25
= 11227 11228
+ 11212 5
+ 11230 1
= 11231 11213
all 11232
spec 23 11109 1365
spec 11233 5 11234
spec 11229 1 11235
subst 11207 11221 11208 11226 11236
subst 11207 11208 11111 11220 11237
= 10735 13
= 10734 1
* 5 10750
* 17 10753
= 11242 1
+ 5 11109
spec 8119 11109 8120
* 5 5049
+ 8788 11246
* 17 9407
+ 8791 11248
= 11249 1
+ 5 11246
+ 17 11248
= 11252 25
= 11248 1
* 64 17
spec 9725 17 9726
* 59 17
* 69 112
= 11258 1027
refl 11257
law 11260
subst 11259 59 64 10833 11261
= 1 11258
spec 84 17 10843
subst 11263 11257 11246 11264 11261
subst 11254 11257 11255 11262 11265
subst 11254 11255 11109 11256 11266
refl 11251
law 11268
subst 11253 11246 11109 11267 11269
+ 1 11248
= 11249 11271
refl 11247
law 11273
subst 11272 8788 5 3417 11274
subst 11250 11251 11244 11270 11275
spec 8820 5049 8821
subst 11243 11247 11244 11276 11277
subst 11243 11244 11110 11245 11278
= 10734 70
refl 467
law 11281
subst 11280 466 10750 10984 11282
subst 11240 11241 11110 11279 11283
refl 468
law 11285
subst 11239 467 11110 11284 11286
subst 11204 11205 11111 11238 11287
refl 469
law 11289
subst 11203 468 11111 11288 11290
subst 11108 11112 10743 11202 11291
refl 470
law 11293
subst 11107 469 10743 11292 11294
subst 10738 11089 11026 11106 11295
subst 10738 11026 10744 11088 11296
subst 10738 10744 472 11025 11297
gen 11298
gen 11299
gen 11300
mp 476 10732 11301
intro 11302
* 5469 5
* 6098 1
s 11305
= 11304 11306
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
= 58 263
imp 11314 89
all 11315
spec 6858 193 1365
spec 304 1 1365
mp 304 11317 11318
= 113 127
imp 11320 89
all 11321
imp 11322 89
imp 696 186
imp 6715 11324
spec 10388 17 10389
spec 11325 112 11326
+ 193 5
= 11328 17
spec 485 5 1365
+ 6 17
= 11331 1
+ 51 13
+ 168 5
= 1 11334
= 11334 1
+ 3676 5
= 11337 1
+ 51 18
= 11339 300
refl 10242
law 11341
subst 11340 8 13 8994 11342
+ 3676 1
+ 51 25
= 11344 11345
spec 10788 5 10789
spec 11346 1 11347
subst 11338 10242 11333 11343 11348
= 11334 13
= 168 1
+ 5 51
spec 8119 51 8120
= 1 3704
= 3704 1
+ 5 0
s 11356
= 3712 193
add0 5
law 11359
refl 11357
law 11361
subst 11358 11356 5 11360 11362
addS 5 0
law 11364
subst 11355 11357 6 11363 11365
refl 11352
law 11367
subst 11354 11352 6 11366 11368
subst 11351 11352 8952 11353 11369
refl 7
law 11371
subst 11350 6 8952 11370 11372
subst 11336 10786 11333 11349 11373
subst 11335 7 11333 11374 11372
+ 300 5
spec 10788 1 10789
spec 10787 5 11377
= 11331 42
= 6 1
+ 1 51
spec 15 1 1365
spec 14 51 11382
= 1 11352
= 11352 1
+ 1 0
s 11386
= 11357 193
add0 1
law 11389
refl 11387
law 11391
subst 11388 11386 1 11390 11392
addS 1 0
law 11394
subst 11385 11387 193 11393 11395
refl 11381
law 11397
subst 11384 11381 193 11396 11398
subst 11380 11381 300 11383 11399
refl 11328
law 11401
subst 11379 193 300 11400 11402
subst 11332 11376 11333 11378 11403
subst 11332 11333 7 11375 11404
subst 11332 7 17 1365 11405
mp 11329 11330 11406
intro 11407
mp 487 11327 11408
mp 11323 11409 1365
mp 1876 11319 11410
* 7004 5
s 10655
= 11412 11413
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
* 5469 1
* 5468 5468
* 5468 11422
s 11423
= 11421 11424
imp 11425 89
all 11426
= 300 5468
imp 11428 89
all 11429
imp 11430 89
spec 415 444 1365
= 300 629
imp 11433 89
all 11434
imp 11435 89
imp 313 11436
imp 8309 11437
spec 320 168 1365
spec 11438 263 11439
mp 8305 11440 8340
mp 1984 11441 1365
mp 11431 11432 11442
* 624 751
s 11444
* 11445 5
s 10640
= 11446 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
* 622 17
* 622 7003
* 11455 11456
+ 11457 5
* 7004 11458
= 11459 11413
imp 11460 89
all 11461
imp 11462 89
* 367 5468
* 3015 11464
+ 11465 1
spec 11452 11466 1365
* 5469 11466
* 6098 11465
s 11469
= 11468 11470
spec 11461 11465 1365
= 11459 1
* 5469 11465
+ 11474 11421
* 7004 11457
+ 11476 11412
= 11477 1
+ 11474 11424
* 7003 7003
* 7003 11480
s 11481
+ 11476 11482
= 11483 1
* 577 11465
s 11485
+ 11474 11486
* 6036 11457
s 11488
+ 11476 11489
= 11490 1
+ 5469 577
* 11492 11465
s 11493
+ 7004 6036
* 11495 11457
s 11496
* 1 11457
s 11498
= 11497 11499
= 1 6127
= 6127 1
+ 367 168
* 11503 576
s 11504
+ 622 367
* 11506 583
s 11507
= 11508 1
+ 5468 577
s 11510
= 1 11495
+ 7004 1
+ 7003 1
s 11514
= 11513 11515
spec 11 5468 1365
spec 11516 577 11517
refl 11492
law 11519
subst 11512 11492 11511 11518 11520
= 11508 193
* 11506 1
+ 632 372
= 11523 11524
+ 624 5
* 11526 1
+ 7594 59
= 11527 11528
all 11529
spec 80 367 1365
spec 11530 168 11531
spec 11525 576 11532
refl 11505
law 11534
subst 11522 11504 11510 11533 11535
subst 11509 11511 11492 11521 11536
s 3499
= 6127 11538
+ 367 17
s 11540
= 1 11506
addS 367 17
law 11543
refl 11503
law 11545
subst 11542 11503 11541 11544 11546
= 624 193
+ 622 112
= 1 11549
refl 11540
law 11551
subst 11550 11540 127 1365 11552
refl 622
law 11554
subst 11548 127 11540 11553 11555
subst 8963 11541 11503 11547 11556
refl 6098
law 11558
subst 11539 622 11503 11557 11559
subst 11502 11505 11492 11537 11560
subst 11501 6098 11492 11561 11559
refl 11494
law 11563
subst 11500 11492 6098 11562 11564
+ 11474 11485
s 11566
+ 11476 11488
s 11568
= 11569 193
= 1 11496
* 11495 1
* 7004 1
* 6036 1
+ 11573 11574
= 11572 11575
+ 11445 5
* 11577 1
* 11445 1
+ 11579 59
= 11578 11580
all 11581
spec 80 5469 1365
spec 11582 577 11583
spec 11576 11465 11584
refl 11493
law 11586
subst 11571 11493 11566 11585 11587
refl 11567
law 11589
subst 11570 11566 11493 11588 11590
addS 11474 11485
law 11592
subst 11491 11567 11494 11591 11593
subst 11491 11494 11470 11565 11594
+ 11476 193
= 11483 11596
= 1 11488
= 11488 1
* 168 3015
* 576 11464
* 11600 11601
* 583 11456
* 1 11603
= 11604 11481
* 367 11455
= 1 11606
= 11606 1
* 168 5
* 367 11609
* 367 17
* 622 11611
= 11612 632
refl 11610
law 11614
subst 11613 11609 576 1365 11615
+ 11113 9407
+ 9431 11617
+ 5 11618
= 1 11612
= 11612 1
+ 5 9431
* 3678 11622
* 3734 9414
= 11624 1
+ 11622 11617
+ 9414 1
+ 17 10805
= 11627 11628
spec 8694 9431 8695
spec 11629 11617 11630
* 51 11622
* 112 11622
+ 11632 11633
* 51 9414
* 127 9414
+ 11635 11636
= 11637 1
+ 11622 11633
+ 9414 11636
= 11640 11627
= 11636 1
+ 9407 11113
+ 1 5218
= 10773 11644
spec 15 9407 1365
spec 11645 11113 11646
* 112 9431
+ 148 11648
* 127 9409
+ 146 11650
= 11651 1
+ 9407 11648
+ 5218 11650
= 11654 10773
= 11650 1
* 5 417
* 17 3324
= 11658 70
refl 11657
law 11660
subst 11659 417 9409 9812 11661
* 9407 17
* 5218 1
* 17 2887
= 11664 11665
spec 10841 112 10842
spec 11666 17 11667
* 148 17
* 146 112
= 11670 1027
refl 11669
law 11672
subst 11671 148 9407 10140 11673
= 1 11670
* 146 1
* 127 70
= 11676 11677
spec 3625 5 3626
spec 11678 17 11679
subst 11675 11669 11648 11680 11673
subst 11656 11669 11663 11674 11681
subst 11656 11663 11657 11668 11682
subst 11656 11657 11113 11662 11683
refl 11653
law 11685
subst 11655 11648 11113 11684 11686
+ 1 11650
= 11651 11688
refl 11649
law 11690
subst 11689 148 9407 10140 11691
subst 11652 11653 11643 11687 11692
* 127 25
+ 146 2887
= 11694 11695
* 263 8
+ 3621 2892
= 11697 11698
all 11699
spec 74 112 1365
spec 11700 5 11701
spec 11696 9431 11702
subst 11642 11649 11643 11693 11703
subst 11642 11643 11617 11647 11704
refl 11639
law 11706
subst 11641 11633 11617 11705 11707
+ 1 11636
= 11637 11709
= 11635 1
* 51 9431
+ 229 11712
+ 4458 10186
= 11714 1
+ 5 11712
+ 17 10186
= 11717 25
spec 56 9431 1365
refl 11716
law 11720
subst 11718 11712 9431 11719 11721
+ 1 10186
= 11714 11723
refl 11713
law 11725
subst 11724 229 5 10200 11726
subst 11715 11716 11622 11722 11727
spec 10207 9431 10213
subst 11711 11713 11622 11728 11729
refl 11634
law 11731
subst 11710 11632 11622 11730 11732
subst 11638 11639 11626 11708 11733
spec 10307 11622 10308
subst 11625 11634 11626 11734 11735
subst 11625 11626 11619 11631 11736
* 3678 11609
* 3734 11611
= 11739 10305
= 11611 1
* 3676 5
* 3678 17
= 11743 1
+ 229 69
+ 4458 417
= 11746 1
+ 5 69
+ 17 417
= 11749 25
refl 11748
law 11751
subst 11750 69 9431 11014 11752
= 11746 11138
refl 11745
law 11755
subst 11754 229 5 10200 11756
subst 11747 11748 11622 11753 11757
= 10287 10290
spec 8956 17 8957
spec 11759 5 11760
subst 11744 11745 11622 11758 11761
= 11611 5049
refl 11609
law 11764
subst 11763 168 3676 3724 11765
subst 11741 11742 11622 11762 11766
refl 11738
law 11768
subst 11740 11609 11622 11767 11769
* 1 11611
= 11612 11771
subst 11772 367 3678 9786 11615
subst 11621 11738 11623 11770 11773
subst 11621 11623 11619 11737 11774
subst 11620 11610 11619 11775 11615
+ 5 9407
* 3676 11777
+ 17 5218
* 3678 11779
= 11780 1
+ 9431 11113
+ 11777 11782
+ 9409 11212
+ 11779 11784
= 11785 1
+ 9407 11782
+ 5 11787
+ 5218 11784
+ 17 11789
= 11790 25
= 11789 1
+ 9431 11643
+ 5218 11212
+ 9409 11794
= 11795 10805
refl 11793
law 11797
subst 11796 11643 11617 11647 11798
+ 5218 10805
+ 9409 10773
= 11800 11801
+ 858 8
+ 858 1
+ 5 11804
= 11803 11805
all 11806
spec 34 9407 1365
spec 11807 9431 11808
spec 11802 11113 11809
subst 11792 11793 11618 11799 11810
refl 11788
law 11812
subst 11791 11787 11618 11811 11813
+ 11779 1
+ 17 10773
= 11815 11816
spec 8694 9407 8695
spec 11817 11782 11818
subst 11786 11788 11619 11814 11819
* 51 11777
* 17 11777
+ 11821 11822
* 51 11779
* 112 11779
+ 11824 11825
= 11826 1
+ 11777 11822
+ 11779 11825
= 11829 11815
= 11825 1
+ 69 11248
* 112 5218
+ 417 11833
= 11834 1
+ 9431 11248
+ 9409 11833
= 11837 10805
= 11833 1
* 9431 112
spec 10879 112 10880
* 417 127
= 11842 2811
refl 11258
law 11844
subst 11843 69 9431 11014 11845
= 1 11842
spec 11156 112 11157
subst 11847 11258 11248 11848 11845
subst 11839 11258 11840 11846 11849
subst 11839 11840 11113 11841 11850
refl 11836
law 11852
subst 11838 11248 11113 11851 11853
+ 1 11833
= 11834 11855
refl 11832
law 11857
subst 11856 69 9431 11014 11858
subst 11835 11836 11782 11854 11859
* 112 25
+ 417 322
= 11861 11862
spec 9625 5 9626
spec 11863 9407 11864
subst 11831 11832 11782 11860 11865
refl 11828
law 11867
subst 11830 11822 11782 11866 11868
+ 1 11825
= 11826 11870
= 11824 1
+ 229 10916
* 51 5218
+ 4458 11874
= 11875 1
+ 5 10916
+ 17 11874
= 11878 25
spec 56 9407 1365
refl 11877
law 11881
subst 11879 10916 9407 11880 11882
+ 1 11874
= 11875 11884
refl 11873
law 11886
subst 11885 229 5 10200 11887
subst 11876 11877 11777 11883 11888
spec 10207 9407 10213
subst 11872 11873 11777 11889 11890
refl 11823
law 11892
subst 11871 11821 11777 11891 11893
subst 11827 11828 11783 11869 11894
spec 11759 11777 11760
subst 11781 11823 11783 11895 11896
subst 11781 11783 11619 11820 11897
* 3676 3015
* 3678 11455
= 11900 10287
= 11455 1
* 3678 5
* 3734 17
= 11904 1
+ 229 148
+ 4458 146
= 11907 1
+ 5 148
+ 17 146
= 11910 25
refl 11909
law 11912
subst 11911 148 9407 10140 11913
+ 1 146
= 11907 11915
refl 11906
law 11917
subst 11916 229 5 10200 11918
subst 11908 11909 11777 11914 11919
spec 10307 5 10308
subst 11905 11906 11777 11920 11921
= 11455 5049
refl 3015
law 11924
subst 11923 367 3678 9786 11925
subst 11902 11903 11777 11922 11926
refl 11899
law 11928
subst 11901 3015 11777 11927 11929
* 1 11455
= 11606 11931
refl 11600
law 11933
subst 11932 168 3676 3724 11934
subst 11608 11899 11778 11930 11935
subst 11608 11778 11619 11898 11936
subst 11608 11619 11610 11776 11937
subst 11608 11610 5468 11616 11938
subst 11607 11600 5468 11939 11934
* 7003 1
= 11941 11481
= 1 11603
= 11603 1
* 576 367
* 11945 5468
* 583 622
* 11947 7003
* 1 7003
= 11948 11949
* 583 1
= 11951 3499
spec 66 576 1365
spec 11952 367 11953
refl 11946
law 11955
subst 11950 11945 5468 11954 11956
= 1 11948
* 11947 1
* 583 632
= 11959 11960
* 751 5
* 11962 1
* 751 59
= 11963 11964
all 11965
spec 86 576 1365
spec 11966 367 11967
spec 11961 5468 11968
subst 11958 11946 11601 11969 11956
subst 11944 11946 11422 11957 11970
refl 11601
law 11972
subst 11943 11601 11422 11971 11973
refl 11423
law 11975
subst 11942 11422 11601 11974 11976
subst 11605 5468 11600 11940 11977
* 11455 1
* 6036 11979
* 11606 11951
= 11980 11981
* 6082 59
* 751 1
* 629 11984
= 11983 11985
all 11986
* 4372 59
* 1000 70
= 11988 11989
all 11990
all 11991
spec 423 168 1365
spec 11992 576 11993
spec 11987 3015 11994
spec 11982 11464 11995
subst 11599 11602 11423 11978 11996
refl 11485
law 11998
subst 11598 11485 11423 11997 11999
refl 11479
law 12001
subst 11597 11423 11485 12000 12002
subst 11484 11487 11470 11595 12003
+ 11476 1
= 11477 12005
refl 11475
law 12007
subst 12006 11421 11424 1365 12008
subst 11478 11479 11470 12004 12009
+ 11457 1
* 7004 12011
+ 11476 11573
= 12012 12013
* 11445 8
+ 11446 11579
= 12015 12016
all 12017
spec 74 5469 1365
spec 12018 11465 12019
spec 12014 1 12020
subst 11473 11475 11470 12010 12021
mp 11471 11472 12022
intro 12023
mp 11463 11467 12024
intro 12025
mp 11454 1365 12026
intro 12027
gen 12028
mp 11427 11443 12029
intro 12030
dne 12031
mp 11420 1365 12032
intro 12033
gen 12034
mp 11316 11411 12035
intro 12036
dne 12037
mp 11313 1365 12038
intro 12039
gen 12040
mp 218 1365 12041
intro 12042
dne 12043
intro 12044
intro 12045
intro 12046
intro 12047
gen 12048
gen 12049
gen 12050
gen 12051
mp 465 11303 12052
intro 12053
* 3324 69
= 12055 1
* 112 83
* 112 69
* 127 12058
= 12059 1
* 112 9724
* 146 148
= 1 12062
spec 11678 70 11679
refl 419
law 12065
subst 12063 419 12061 12064 12066
= 12059 2887
= 12058 1
* 17 148
= 1 12070
= 12070 1
= 12070 70
refl 9724
law 12074
subst 12073 70 5049 10865 12075
subst 12072 11246 11109 11267 12076
subst 12071 9724 11109 12077 12075
* 17 64
= 11648 1
* 1 69
= 11657 59
refl 12081
law 12083
subst 12082 69 9431 11014 12084
* 5049 5
spec 10857 5 10858
* 70 5
= 11669 5049
refl 12088
law 12090
subst 12089 70 5049 10865 12091
= 1 11669
spec 10840 5 10870
subst 12093 12088 12079 12094 12091
subst 12080 12088 12086 12092 12095
subst 12080 12086 12081 12087 12096
subst 12080 12081 11109 12085 12097
= 12058 322
refl 83
law 12100
subst 12099 59 64 10833 12101
subst 12069 12079 11109 12098 12102
subst 12069 11109 9724 12078 12103
refl 12057
law 12105
subst 12068 83 9724 12104 12106
subst 12060 12061 419 12067 12107
spec 10120 59 10121
subst 12056 12057 419 12108 12109
gen 12110
gen 12111
gen 12112
gen 12113
mp 424 12054 12114
intro 12115
spec 406 1 1365
mp 313 12117 1365
* 168 1
* 17 10739
s 12120
= 12119 12121
imp 12122 89
all 12123
imp 12124 89
s 59
* 6 12126
= 12127 410
spec 12123 12126 1365
s 64
* 193 12130
* 1 1
* 1 12132
s 12133
= 12131 12134
subst 2848 5 193 1365 2856
* 6 5
s 12137
* 5715 12138
= 12139 1
+ 12132 12133
+ 12132 12141
+ 12132 12142
+ 1 12143
+ 1 12144
+ 1 12145
+ 51 12146
+ 51 12147
* 193 193
* 193 12149
s 12150
* 6 6
* 6 12152
s 12153
= 1 12154
= 12154 1
+ 12147 51
+ 408 409
+ 408 12158
+ 408 12159
+ 5 12160
+ 5 12161
+ 5 12162
+ 51 12163
+ 12164 51
= 12165 1
+ 12146 51
+ 51 12167
+ 12163 51
+ 51 12169
= 12170 300
= 12169 1
+ 51 12145
+ 1 12173
spec 10243 12145 10245
+ 12145 51
+ 1 12176
+ 12162 51
+ 5 12178
= 12179 8
= 12178 1
+ 51 12144
+ 1 12182
spec 10243 12144 10245
+ 12144 51
+ 1 12185
+ 12161 51
+ 5 12187
= 12188 8
= 12187 1
+ 51 12143
+ 1 12191
spec 10243 12143 10245
+ 12143 51
+ 1 12194
+ 12160 51
+ 5 12196
= 12197 8
= 12196 1
+ 51 12142
+ 12132 12200
+ 408 300
+ 408 1
+ 51 12203
= 12202 12204
+ 10739 8
+ 10739 1
+ 5 12207
= 12206 12208
all 12209
spec 34 12132 1365
spec 12210 51 12211
spec 12205 12142 12212
+ 12142 51
+ 12132 12214
+ 12159 51
+ 408 12216
= 12217 12203
= 12216 1
+ 51 12141
+ 12132 12220
spec 12205 12141 12212
+ 12141 51
+ 12132 12223
+ 12158 51
+ 408 12225
= 12226 12203
= 12225 1
+ 51 12133
+ 12132 12229
spec 12205 12133 12212
+ 12133 51
+ 12132 12232
+ 409 51
+ 408 12234
= 12235 12203
+ 409 1
+ 1 409
= 12237 12238
spec 15 12133 1365
spec 12239 51 12240
refl 12233
law 12242
subst 12236 12232 12229 12241 12243
+ 12158 1
+ 408 12237
= 12245 12246
+ 10739 5
+ 12248 1
= 12249 12206
all 12250
spec 23 12132 1365
spec 12251 12133 12252
spec 12247 51 12253
subst 12228 12233 12230 12244 12254
subst 12228 12230 12220 12231 12255
refl 12224
law 12257
subst 12227 12223 12220 12256 12258
+ 12159 1
+ 408 12245
= 12260 12261
spec 12251 12141 12252
spec 12262 51 12263
subst 12219 12224 12221 12259 12264
subst 12219 12221 12200 12222 12265
refl 12215
law 12267
subst 12218 12214 12200 12266 12268
+ 12160 1
+ 408 12260
= 12270 12271
spec 12251 12142 12252
spec 12272 51 12273
subst 12199 12215 12201 12269 12274
subst 12199 12201 12191 12213 12275
refl 12195
law 12277
subst 12198 12194 12191 12276 12278
+ 12161 1
+ 5 12270
= 12280 12281
spec 22 12143 8737
spec 12282 51 12283
subst 12190 12195 12192 12279 12284
subst 12190 12192 12182 12193 12285
refl 12186
law 12287
subst 12189 12185 12182 12286 12288
+ 12162 1
+ 5 12280
= 12290 12291
spec 22 12144 8737
spec 12292 51 12293
subst 12181 12186 12183 12289 12294
subst 12181 12183 12173 12184 12295
refl 12177
law 12297
subst 12180 12176 12173 12296 12298
+ 12163 1
+ 5 12290
= 12300 12301
spec 22 12145 8737
spec 12302 51 12303
subst 12172 12177 12174 12299 12304
subst 12172 12174 12147 12175 12305
refl 12168
law 12307
subst 12171 12167 12147 12306 12308
+ 12164 1
+ 51 12300
= 12310 12311
spec 10788 12146 10789
spec 12312 51 12313
subst 12166 12168 12148 12309 12314
s 12147
= 1 12165
+ 12147 0
s 12318
+ 12164 0
s 12320
= 12321 193
add0 12147
law 12323
refl 12319
law 12325
subst 12322 12318 12147 12324 12326
addS 12147 0
law 12328
subst 12166 12319 12316 12327 12329
refl 12157
law 12331
subst 12317 12157 12316 12330 12332
= 12154 193
= 12153 1
+ 1 12132
+ 1 12336
+ 51 12337
* 300 12338
+ 5 408
+ 5 12340
+ 51 12341
* 8952 12342
= 12343 1
+ 1 12142
+ 12338 12345
+ 5 12159
+ 12342 12347
= 12348 1
+ 12337 12345
+ 51 12350
+ 12341 12347
+ 51 12352
= 12353 300
= 12352 1
+ 12336 12345
+ 1 12356
+ 12340 12347
+ 5 12358
= 12359 8
= 12358 1
+ 12132 12345
+ 1 12362
+ 408 12347
+ 5 12364
= 12365 8
+ 408 8
+ 5 12203
= 12367 12368
spec 12210 1 12211
spec 12369 12142 12370
refl 12363
law 12372
subst 12366 12362 12144 12371 12373
+ 12340 1
= 12375 12368
spec 22 12132 8737
spec 12376 12345 12377
subst 12361 12363 12145 12374 12378
refl 12357
law 12380
subst 12360 12356 12145 12379 12381
+ 12341 1
+ 5 12375
= 12383 12384
spec 22 12336 8737
spec 12385 12345 12386
subst 12355 12357 12146 12382 12387
refl 12351
law 12389
subst 12354 12350 12146 12388 12390
+ 12342 1
+ 51 12383
= 12392 12393
spec 10788 12337 10789
spec 12394 12345 12395
subst 12349 12351 12147 12391 12396
* 51 12338
* 1 12338
+ 12398 12399
* 51 12342
* 5 12342
+ 12401 12402
= 12403 1
+ 12338 12399
+ 12342 12402
= 12406 12392
= 12402 1
* 1 12337
+ 52 12409
* 5 12341
+ 8788 12411
= 12412 1
+ 1 12409
+ 5 12411
= 12415 8
= 12411 1
* 1 12336
+ 12132 12418
* 5 12340
+ 408 12420
= 12421 12203
* 5 8
+ 408 59
= 12423 12424
spec 73 1 8841
spec 12425 12132 12426
refl 12419
law 12428
subst 12422 12418 12141 12427 12429
spec 12425 12336 12426
subst 12417 12419 12142 12430 12431
refl 12414
law 12433
subst 12416 12409 12142 12432 12434
+ 1 12411
= 12412 12436
refl 12410
law 12438
subst 12437 52 1 8849 12439
subst 12413 12414 12345 12435 12440
spec 8856 12337 8857
subst 12408 12410 12345 12441 12442
refl 12405
law 12444
subst 12407 12399 12345 12443 12445
+ 1 12402
= 12403 12447
= 12401 1
* 51 12337
+ 10913 12450
* 51 12341
+ 10913 12452
= 12453 1
+ 51 12450
+ 51 12452
= 12456 300
= 12452 1
* 51 12336
+ 55 12459
* 51 12340
+ 229 12461
= 12462 1
+ 1 12459
+ 5 12461
= 12465 8
= 12461 1
* 51 12132
+ 55 12468
* 51 408
+ 229 12470
= 12471 1
+ 1 12468
+ 5 12470
= 12474 8
spec 56 12132 1365
refl 12473
law 12477
subst 12475 12468 12132 12476 12478
+ 1 12470
= 12471 12480
refl 12469
law 12482
subst 12481 55 1 9338 12483
subst 12472 12473 12336 12479 12484
spec 10211 1 10212
spec 10210 12132 12486
subst 12467 12469 12336 12485 12487
refl 12464
law 12489
subst 12466 12459 12336 12488 12490
+ 1 12461
= 12462 12492
refl 12460
law 12494
subst 12493 55 1 9338 12495
subst 12463 12464 12337 12491 12496
spec 10210 12336 12486
subst 12458 12460 12337 12497 12498
refl 12455
law 12500
subst 12457 12450 12337 12499 12501
+ 1 12452
= 12453 12503
refl 12451
law 12505
subst 12504 10913 51 10928 12506
subst 12454 12455 12338 12502 12507
spec 10935 12337 10936
subst 12449 12451 12338 12508 12509
refl 12400
law 12511
subst 12448 12398 12338 12510 12512
subst 12404 12405 12346 12446 12513
spec 8956 1 8957
spec 8955 12338 12515
subst 12344 12400 12346 12514 12516
subst 12344 12346 12147 12397 12517
* 300 12149
* 8952 12152
= 12520 8953
= 12152 1
* 300 300
* 8952 8952
= 12524 1
+ 300 12336
spec 10787 12336 11377
* 1 300
+ 10933 12528
* 51 8952
* 5 8952
+ 12530 12531
= 12532 1
+ 300 12528
+ 8952 12531
= 12535 10786
= 12531 1
+ 52 12132
+ 8788 408
+ 1 408
= 12539 12540
refl 12538
law 12542
subst 12541 52 1 8849 12543
spec 8856 1 8857
subst 12537 12538 12336 12544 12545
refl 12534
law 12547
subst 12536 12528 12336 12546 12548
+ 1 12531
= 12532 12550
= 12530 1
+ 10913 229
= 12553 1
+ 51 55
+ 51 229
= 12556 300
refl 12555
law 12558
subst 12557 55 1 9338 12559
+ 1 229
= 12553 12561
refl 10934
law 12563
subst 12562 10913 51 10928 12564
subst 12554 12555 300 12560 12565
spec 10935 1 10936
subst 12552 10934 300 12566 12567
refl 12529
law 12569
subst 12551 10933 300 12568 12570
subst 12533 12534 12526 12549 12571
spec 8955 300 12515
subst 12525 12529 12526 12572 12573
subst 12525 12526 12338 12527 12574
* 300 193
* 8952 6
= 12577 8953
refl 12576
law 12579
subst 12578 193 300 11400 12580
* 1 6
= 12152 12582
refl 12149
law 12584
subst 12583 193 300 11400 12585
subst 12522 12576 12523 12581 12586
subst 12522 12523 12338 12575 12587
refl 12519
law 12589
subst 12521 12149 12338 12588 12590
* 1 12152
= 12153 12592
refl 12150
law 12594
subst 12593 193 300 11400 12595
subst 12335 12519 12339 12591 12596
subst 12335 12339 12147 12518 12597
refl 12151
law 12599
subst 12334 12150 12147 12598 12600
subst 12156 12316 12157 12333 12601
subst 12156 12157 12148 12315 12602
subst 12155 12151 12148 12603 12600
+ 51 300
+ 51 12336
* 12605 12606
+ 51 8952
+ 51 12340
* 12608 12609
= 12610 1
+ 1 12345
+ 51 12612
+ 12606 12613
+ 5 12347
+ 51 12615
+ 12609 12616
= 12617 1
+ 12336 12613
+ 51 12619
+ 12340 12616
+ 51 12621
= 12622 300
= 12621 1
+ 12132 12613
+ 1 12625
+ 408 12616
+ 5 12627
= 12628 8
= 12627 1
+ 12132 12612
+ 51 12631
+ 408 12615
+ 51 12633
= 12634 300
= 12633 1
spec 12369 12345 12370
subst 12636 12363 12145 12374 12637
refl 12632
law 12639
subst 12635 12631 12145 12638 12640
spec 12205 12612 12212
subst 12630 12632 12173 12641 12642
refl 12626
law 12644
subst 12629 12625 12173 12643 12645
spec 12376 12613 12377
subst 12624 12626 12174 12646 12647
subst 12624 12174 12147 12175 12648
refl 12620
law 12650
subst 12623 12619 12147 12649 12651
+ 12609 1
+ 51 12375
= 12653 12654
spec 10788 12336 10789
spec 12655 12613 12656
subst 12618 12620 12148 12652 12657
* 51 12606
* 300 12606
+ 12659 12660
* 51 12609
* 8952 12609
+ 12662 12663
= 12664 1
+ 12606 12660
+ 12609 12663
= 12667 12653
= 12663 1
+ 1 12141
+ 12606 12670
+ 5 12158
+ 12609 12672
= 12673 1
+ 12336 12670
+ 51 12675
+ 12340 12672
+ 51 12677
= 12678 300
= 12677 1
+ 12132 12670
+ 1 12681
+ 408 12672
+ 5 12683
= 12684 8
spec 12369 12141 12370
refl 12682
law 12687
subst 12685 12681 12345 12686 12688
spec 12376 12670 12377
subst 12680 12682 12612 12689 12690
refl 12676
law 12692
subst 12679 12675 12612 12691 12693
spec 12655 12670 12656
subst 12674 12676 12613 12694 12695
* 1 12606
+ 12659 12697
* 5 12609
+ 12662 12699
= 12700 1
+ 12606 12697
+ 12609 12699
= 12703 12653
= 12699 1
+ 52 12418
+ 8788 12420
= 12707 1
+ 1 12418
+ 5 12420
= 12710 8
refl 12709
law 12712
subst 12711 12418 12141 12427 12713
+ 1 12420
= 12707 12715
refl 12706
law 12717
subst 12716 52 1 8849 12718
subst 12708 12709 12670 12714 12719
spec 8856 12336 8857
subst 12705 12706 12670 12720 12721
refl 12702
law 12723
subst 12704 12697 12670 12722 12724
+ 1 12699
= 12700 12726
= 12662 1
+ 10913 12459
+ 10913 12461
= 12730 1
+ 51 12459
+ 51 12461
= 12733 300
refl 12732
law 12735
subst 12734 12459 12336 12488 12736
= 12730 12492
refl 12729
law 12739
subst 12738 10913 51 10928 12740
subst 12731 12732 12606 12737 12741
spec 10935 12336 10936
subst 12728 12729 12606 12742 12743
refl 12698
law 12745
subst 12727 12659 12606 12744 12746
subst 12701 12702 12671 12725 12747
spec 8955 12606 12515
subst 12669 12698 12671 12748 12749
subst 12669 12671 12613 12696 12750
refl 12666
law 12752
subst 12668 12660 12613 12751 12753
+ 1 12663
= 12664 12755
refl 12661
law 12757
subst 12756 12659 12606 12744 12758
subst 12665 12666 12614 12754 12759
* 12608 1
+ 55 8953
= 12761 12762
spec 8956 300 8957
spec 12763 12606 12764
subst 12611 12661 12614 12760 12765
subst 12611 12614 12148 12658 12766
* 193 1
s 12768
* 12605 12769
* 12608 12138
= 12771 12761
= 12138 1
+ 12336 51
+ 12340 51
= 12775 1
+ 51 12132
+ 1 12777
spec 10243 12132 10245
+ 12132 51
+ 1 12780
+ 408 51
+ 5 12782
= 12783 8
= 12203 12540
spec 15 12132 1365
spec 12785 51 12786
refl 12781
law 12788
subst 12784 12780 12777 12787 12789
spec 12376 51 12377
subst 12776 12781 12778 12790 12791
subst 12776 12778 12606 12779 12792
s 12336
= 1 12775
+ 12336 0
s 12796
+ 12340 0
s 12798
= 12799 193
add0 12336
law 12801
refl 12797
law 12803
subst 12800 12796 12336 12802 12804
addS 12336 0
law 12806
subst 12776 12797 12794 12805 12807
refl 12774
law 12809
subst 12795 12774 12794 12808 12810
= 12138 193
= 12137 1
* 300 1
* 8952 5
= 12815 1
+ 55 12132
+ 229 408
= 12818 12540
refl 12817
law 12820
subst 12819 55 1 9338 12821
spec 8955 1 12515
subst 12816 12817 12336 12822 12823
= 12137 64
refl 12768
law 12826
subst 12825 193 300 11400 12827
subst 12813 12814 12336 12824 12828
refl 12769
law 12830
subst 12812 12768 12336 12829 12831
subst 12773 12794 12774 12811 12832
subst 12773 12774 12606 12793 12833
refl 12770
law 12835
subst 12772 12769 12606 12834 12836
* 1 12138
= 12139 12838
s 193
= 5715 1
+ 300 51
+ 8952 51
= 12843 1
+ 51 11381
+ 51 11352
= 12846 300
refl 12845
law 12848
subst 12847 11381 300 11383 12849
spec 10787 51 11377
subst 12844 12845 12605 12850 12851
s 300
= 1 12843
+ 300 0
s 12855
+ 8952 0
s 12857
= 12858 193
add0 300
law 12860
refl 12856
law 12862
subst 12859 12855 300 12861 12863
addS 300 0
law 12865
subst 12844 12856 12853 12864 12866
refl 12842
law 12868
subst 12854 12842 12853 12867 12869
= 5715 193
refl 12840
law 12872
subst 12871 193 300 11400 12873
subst 12841 12853 12842 12870 12874
subst 12841 12842 12605 12852 12875
* 12840 12769
refl 12877
law 12878
subst 12839 12840 12605 12876 12879
subst 12140 12770 12607 12837 12880
subst 12140 12607 12148 12767 12881
subst 12140 12148 12151 12604 12882
subst 12135 193 5 12136 12883
mp 12128 12129 12884
intro 12885
mp 12125 1365 12886
intro 12887
gen 12888
mp 196 12118 12889
intro 12890
dne 12891
intro 12892
gen 12893
mp 416 12116 12894
intro 12895
spec 198 1 1365
mp 313 2706 1365
mp 2702 12898 2719
intro 12899
mp 192 12897 12900
intro 12901
gen 12902
mp 407 12896 12903
intro 12904
imp 394 89
all 12906
= 7389 17
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 677 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
* 193 5
spec 384 12918 1365
spec 12917 17 12919
imp 685 89
all 12921
imp 12922 89
spec 12921 1 1365
imp 7396 685
* 445 1
+ 12926 5
= 12927 576
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 5183 12932
imp 12933 89
imp 12934 5192
all 12935
= 387 583
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
imp 253 12941
imp 12942 89
= 583 255
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 253 12948
imp 12949 89
imp 12943 12950
all 12951
all 12952
spec 398 112 1365
spec 12953 17 12954
spec 12936 5 12955
spec 12925 1 12956
mp 394 12957 1365
mp 262 12924 12958
intro 12959
mp 12923 1365 12960
intro 12961
gen 12962
mp 12907 12920 12963
intro 12964
dne 12965
gen 12966
gen 12967
gen 12968
mp 405 12905 12969
intro 12970
mp 393 1365 7535
intro 12972
dne 12973
mp 253 1365 12974
mp 391 1365 1365
intro 12976
intro 12977
mp 393 1365 12978
intro 12979
dne 12980
spec 528 1 1365
= 263 1
= 1 7548
subst 12984 387 127 1365 7556
subst 12983 387 255 7557 12985
mp 256 12982 12986
intro 12987
mp 530 1365 12988
intro 12989
gen 12990
mp 390 12981 12991
intro 12992
dne 12993
mp 259 12975 12994
intro 12995
intro 12996
gen 12997
gen 12998
gen 12999
gen 13000
mp 399 12971 13001
intro 13002
= 373 168
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 371 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 383 13013
all 13014
= 7 168
imp 13016 89
all 13017
imp 13018 89
+ 12119 5
= 13020 0
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 13019 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
ind 383
+ 58 0
= 13032 0
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 304 13037
imp 13038 89
spec 13028 0 1365
mp 304 1365 11318
* 193 0
+ 13042 0
= 13043 0
spec 13034 0 1365
* 6 0
+ 13046 0
= 13047 1
mul0 193
law 13049
add0 13042
law 13051
subst 13048 13042 0 13050 13052
mp 13044 13045 13053
intro 13054
mp 13036 13041 13055
intro 13056
mp 13039 13040 13057
intro 13058
mp 13030 13031 13059
+ 632 5
= 13061 367
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
imp 10410 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
mp 377 1365 1365
intro 13072
intro 13073
mp 379 1365 13074
intro 13075
dne 13076
+ 7594 5
= 13078 622
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 10497 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
= 6 367
imp 13089 89
= 5407 622
imp 13091 89
all 13092
imp 13093 89
+ 632 168
= 13095 367
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13094 13100
imp 13101 89
spec 13086 6 1365
imp 11351 89
= 5412 5
imp 13105 89
all 13106
imp 13107 89
imp 13104 13108
imp 1387 13109
spec 210 6 1365
spec 13110 367 13111
mp 6736 13112 1365
mp 13090 13113 1365
mp 13094 1365 13114
+ 372 6
= 13116 168
spec 13097 1 1365
+ 629 168
= 13119 1
s 373
s 7578
= 13122 193
refl 13121
law 13124
subst 13123 373 17 1365 13125
addS 372 5
law 13127
subst 13120 13121 168 13126 13128
mp 13117 13118 13129
intro 13130
mp 13099 13115 13131
intro 13132
mp 13102 13103 13133
intro 13134
mp 13088 1365 13135
intro 13136
+ 632 0
= 13138 367
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 8309 13143
imp 13144 89
spec 13086 0 1365
spec 304 112 1365
mp 8309 1365 13147
* 367 193
+ 13149 0
= 13150 168
spec 13140 193 1365
+ 8017 0
= 13153 1
+ 372 367
= 7862 1
+ 64 1
+ 64 168
= 13157 13158
= 1 622
= 1 168
refl 6
law 13162
subst 13161 6 367 1365 13163
refl 367
law 13165
subst 13160 367 6 13164 13166
+ 58 6
refl 13168
law 13169
subst 13159 6 367 13167 13170
subst 13156 13116 168 13129 13171
mulS 367 1
law 13173
add0 13149
law 13175
subst 13154 13149 13155 13174 13176
subst 13154 13155 168 13172 13177
mp 13151 13152 13178
intro 13179
mp 13142 13148 13180
intro 13181
mp 13145 13146 13182
intro 13183
mp 13088 1365 13184
intro 13185
mp 13090 13137 13186
intro 13187
dne 13188
mp 13088 1365 13189
intro 13190
gen 13191
mp 376 13077 13192
intro 13193
dne 13194
intro 13195
mp 379 1365 7752
intro 13197
dne 13198
mp 371 13196 13199
mp 13071 1365 13200
intro 13201
gen 13202
mp 382 1365 13203
intro 13204
dne 13205
intro 13206
gen 13207
mp 13015 13060 13208
gen 13209
mp 385 13003 13210
intro 13211
= 8 367
imp 13213 89
all 13214
imp 13215 89
imp 13216 352
imp 313 13217
all 13218
imp 13219 356
imp 13220 89
imp 13221 89
imp 313 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 364 13227
all 13228
= 8 0
imp 13230 89
all 13231
imp 13232 89
imp 13233 352
imp 313 13234
all 13235
imp 13236 200
imp 13237 89
imp 13238 89
imp 313 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
ind 364
= 59 168
imp 13246 89
all 13247
imp 13248 89
imp 13233 13249
imp 313 13250
all 13251
imp 102 89
imp 13252 13253
imp 13254 89
imp 13255 89
imp 304 13256
imp 13257 89
spec 13242 193 1365
= 300 0
imp 13260 89
all 13261
imp 13262 89
spec 181 0 1365
spec 2200 1 2201
spec 2199 0 13265
mp 313 13266 1365
mp 13233 13267 1365
mp 13263 13264 13268
intro 13269
dne 13270
intro 13271
intro 13272
gen 13273
mp 13252 1365 13274
mp 102 13275 7371
intro 13276
mp 13255 13041 13277
intro 13278
mp 13258 13259 13279
intro 13280
mp 13244 13245 13281
= 8 622
imp 13283 89
all 13284
imp 13285 89
imp 13286 352
imp 313 13287
all 13288
imp 13289 1872
imp 13290 89
imp 13291 89
imp 313 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
* 5 168
= 300 13298
imp 13299 89
all 13300
imp 13301 89
* 17 367
= 59 13303
imp 13304 89
all 13305
imp 13306 89
imp 13216 13307
imp 313 13308
all 13309
= 113 13298
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 13310 13315
imp 13316 89
imp 13317 89
imp 13302 13318
imp 13319 89
spec 13295 12582 1365
= 300 168
imp 13322 89
all 13323
imp 13324 89
spec 319 6 2858
mp 313 13326 1365
spec 304 5 1365
mp 13325 13327 13328
mp 13302 1365 13329
imp 13161 89
= 70 112
imp 13332 89
all 13333
imp 13334 89
= 70 148
imp 13336 89
all 13337
imp 13338 89
imp 13335 13339
spec 333 1 1365
spec 332 5 13341
spec 13340 168 13342
imp 432 480
imp 313 13344
spec 13345 1 1365
mp 313 13346 1365
spec 335 17 10621
spec 209 168 10619
mp 13216 13349 1365
mp 13331 13350 1365
mp 371 13348 13351
mp 348 13347 13352
mp 352 13343 13353
mp 13307 1365 13354
intro 13355
= 64 13298
spec 13305 5 1365
= 5049 13303
subst 2716 1 168 1365 2718
* 1 367
= 372 13361
spec 66 168 1365
spec 13362 5 13363
subst 13359 168 1 13360 13364
mp 13357 13358 13365
intro 13366
mp 13307 1365 13367
intro 13368
mp 13331 13356 13369
intro 13370
dne 13371
intro 13372
intro 13373
gen 13374
mp 13310 1365 13375
= 8 13298
imp 13377 89
all 13378
imp 13379 89
spec 2317 12582 2326
mp 121 13381 1365
spec 343 1 1365
spec 342 6 13383
mp 13325 13384 13328
mp 13380 13382 13385
mp 13314 13376 13386
intro 13387
mp 13317 13330 13388
intro 13389
mp 13320 13321 13390
intro 13391
intro 13392
mp 121 1365 1365
intro 13394
intro 13395
mp 357 1365 13396
intro 13397
dne 13398
mp 121 13393 13399
intro 13400
mp 355 1365 1365
intro 13402
intro 13403
mp 357 1365 13404
intro 13405
dne 13406
mp 355 13401 13407
intro 13408
mp 358 1365 1365
intro 13410
intro 13411
mp 360 1365 13412
intro 13413
dne 13414
mp 358 13409 13415
intro 13416
mp 360 1365 6693
intro 13418
dne 13419
mp 313 13417 13420
intro 13421
mp 361 13422 1365
mp 13297 1365 13423
intro 13424
gen 13425
mp 363 1365 13426
intro 13427
dne 13428
intro 13429
gen 13430
mp 13229 13282 13431
gen 13432
mp 366 13212 13433
intro 13434
+ 8791 1
= 13436 69
imp 13437 89
all 13438
imp 13439 89
= 25 8791
imp 13441 89
all 13442
imp 13443 89
= 113 9612
imp 13445 89
all 13446
imp 13447 89
+ 9612 1
= 13449 5
imp 13450 89
all 13451
imp 13452 89
imp 13453 121
imp 13448 13454
spec 8251 8788 8252
spec 13455 59 13456
= 5 8788
imp 4064 121
spec 110 5 1365
spec 13459 8788 13460
= 1 8791
refl 8788
law 13463
subst 13462 8788 5 3417 13464
mp 13458 13461 13465
mp 13444 13457 13466
= 13449 148
imp 13468 89
all 13469
imp 13470 89
imp 313 13471
imp 10432 13472
= 147 2962
imp 13474 89
all 13475
imp 13476 89
imp 108 13477
imp 8301 13478
all 13479
* 263 17
+ 13481 1
= 13482 148
imp 13483 89
all 13484
imp 13485 89
imp 108 13486
imp 2355 13487
all 13488
all 13489
spec 157 5 1365
spec 13490 5 13491
spec 13480 51 13492
spec 13473 1 13493
mp 6728 13494 6730
mp 313 13495 1365
mp 13440 13467 13496
intro 13497
gen 13498
gen 13499
mp 344 13435 13500
intro 13501
+ 3704 1
= 13503 11352
imp 13504 89
all 13505
imp 13506 89
= 3759 18
imp 13508 89
all 13509
imp 13510 89
imp 13511 2315
all 13512
spec 166 5 1365
spec 13513 1 13514
spec 164 51 13515
= 169 11352
imp 13517 89
all 13518
imp 13519 89
= 13503 168
imp 13521 89
all 13522
imp 13523 89
+ 3709 1
= 13525 367
imp 13526 89
all 13527
imp 13528 89
= 13525 5
imp 13530 89
all 13531
imp 13532 89
imp 1387 13533
imp 13529 13534
+ 3746 1
= 13536 17
imp 13537 89
all 13538
imp 13539 89
= 13536 5
imp 13541 89
all 13542
imp 13543 89
imp 108 13544
imp 13540 13545
all 13546
spec 125 11352 1365
spec 13547 6 13548
spec 13535 11381 13549
= 11352 6
imp 11355 13533
spec 110 11352 1365
spec 13552 6 13553
subst 13161 6 8952 11370 13163
subst 11355 8952 6 13555 11353
mp 13551 13554 13556
mp 13524 13550 13557
= 7 11352
imp 13559 89
all 13560
imp 13561 89
= 726 168
imp 13563 89
all 13564
imp 13565 89
imp 186 1387
imp 13566 13567
spec 1396 193 1397
spec 13568 11381 13569
mp 173 13570 1365
= 193 11381
imp 11380 186
spec 110 193 1365
spec 13573 11381 13574
subst 11384 11381 300 11383 11398
subst 11380 300 11381 13576 11400
mp 13572 13575 13577
mp 13562 13571 13578
mp 13520 13558 13579
mp 13507 13516 13580
intro 13581
gen 13582
gen 13583
mp 337 13502 13584
intro 13585
= 2887 417
imp 13587 89
all 13588
imp 13589 89
* 112 64
= 13591 69
spec 13588 64 1365
* 127 9431
= 13594 1
* 322 5
* 2962 17
= 13597 5049
refl 13596
law 13599
subst 13598 322 17 1365 13600
= 1 13597
spec 3620 5 3627
subst 13602 13596 13591 13603 13600
subst 13595 13596 69 13601 13604
mp 13592 13593 13605
intro 13606
mp 13590 1365 13607
intro 13608
gen 13609
mp 325 1365 13610
intro 13611
dne 13612
intro 13613
gen 13614
gen 13615
gen 13616
mp 334 13586 13617
intro 13618
+ 10913 1
= 13620 69
imp 13621 89
all 13622
imp 13623 89
= 300 10913
imp 13625 89
all 13626
imp 13627 89
= 13620 5
imp 13629 89
all 13630
imp 13631 89
imp 13632 313
imp 13628 13633
spec 2200 10913 2201
spec 13634 59 13635
= 51 10913
= 51 1
imp 13638 313
spec 110 51 1365
spec 13639 10913 13640
= 1 10913
refl 10913
law 13643
subst 13642 10913 51 10928 13644
mp 13637 13641 13645
mp 13628 13636 13646
= 13620 148
imp 13648 89
all 13649
imp 13650 89
imp 313 13651
imp 557 13652
= 8320 2962
imp 13654 89
all 13655
imp 13656 89
imp 108 13657
imp 428 13658
all 13659
spec 8335 5 8336
spec 13660 51 13661
spec 13653 1 13662
mp 309 13663 1365
mp 313 13664 1365
mp 13624 13647 13665
intro 13666
intro 13667
gen 13668
gen 13669
mp 321 13619 13670
intro 13671
imp 97 304
spec 175 0 1365
spec 13673 1 13674
mp 97 13675 4988
gen 13676
mp 305 13672 13677
intro 13678
= 51 236
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 234 13684
imp 13685 89
= 51 255
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 253 13691
imp 13692 89
s 3603
+ 13694 1
= 13695 269
imp 13696 89
all 13697
imp 13698 89
+ 274 3603
= 51 13700
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 13699 13705
imp 13706 89
imp 13693 13707
imp 247 13708
all 13709
all 13710
imp 13686 89
imp 13711 13712
imp 13713 89
imp 13714 89
imp 13686 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
spec 296 51 1365
s 10913
= 228 13722
imp 13723 89
all 13724
imp 13725 89
* 1 13722
+ 13727 51
= 51 13728
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 13726 13733
imp 13734 89
* 168 51
s 13736
= 7 13737
imp 13738 89
all 13739
imp 13740 89
* 1 13737
+ 13742 5
= 51 13743
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 13741 13748
imp 13749 89
s 9407
+ 13751 1
* 267 51
s 13753
= 13752 13754
imp 13755 89
all 13756
imp 13757 89
* 1 13754
+ 13759 9407
= 51 13760
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 13758 13765
imp 13766 89
imp 13750 13767
imp 247 13768
all 13769
all 13770
imp 13735 89
imp 13771 13772
imp 13773 89
imp 13774 89
imp 13735 13775
imp 13776 89
spec 13718 51 1365
+ 227 0
= 13779 13722
spec 13724 0 1365
= 13779 1
+ 51 51
= 1 13722
= 13722 1
= 1 13783
= 13783 1
+ 51 0
s 13788
= 13789 193
add0 51
law 13791
refl 13789
law 13793
subst 13790 13788 51 13792 13794
addS 51 0
law 13796
subst 13787 13789 227 13795 13797
refl 13783
law 13799
subst 13786 13783 227 13798 13800
= 13722 193
refl 13722
law 13803
subst 13802 10913 51 10928 13804
subst 13785 227 13783 13801 13805
subst 13784 13722 13783 13806 13804
+ 13783 0
add0 13783
law 13809
= 13779 11386
refl 13779
law 13812
subst 13811 227 13783 13801 13813
subst 13782 13808 13783 13810 13814
subst 13782 13783 13722 13807 13815
mp 13780 13781 13816
intro 13817
mp 13726 1365 13818
* 0 13722
+ 13820 51
= 51 13821
spec 13730 0 1365
= 1 13821
= 13821 1
+ 0 51
spec 3 51 1365
= 13821 11381
= 13820 1
* 0 13783
spec 49 13783 1365
= 13820 48
refl 13820
law 13833
subst 13832 13722 13783 13806 13834
subst 13829 13830 0 13831 13835
refl 13821
law 13837
subst 13828 13820 0 13836 13838
subst 13825 13826 51 13827 13839
subst 13824 13821 51 13840 13838
mp 13822 13823 13841
intro 13842
mp 13732 13819 13843
intro 13844
mp 13735 1365 13845
mp 13771 1365 6786
mp 13735 13847 13845
intro 13848
mp 13774 13846 13849
intro 13850
mp 13777 13778 13851
intro 13852
mp 13720 13721 13853
intro 13854
gen 13855
mp 299 13679 13856
intro 13857
mp 186 1365 8098
intro 13859
dne 13860
intro 13861
gen 13862
gen 13863
mp 226 13858 13864
intro 13865
imp 2716 89
spec 209 5 10619
imp 356 348
spec 206 5 1365
spec 13869 1 13870
mp 200 13871 1365
mp 204 13868 13872
spec 13459 1 13460
subst 2716 1 5 1365 2718
mp 104 13874 13875
mp 108 1365 13876
intro 13877
mp 13867 13873 13878
intro 13879
gen 13880
gen 13881
mp 222 13866 13882
intro 13883
spec 1396 1 1397
spec 10387 5 13885
spec 5696 1 5697
mp 108 13887 1365
mp 187 13888 1365
mp 186 13886 13889
mp 204 13890 1365
mp 1378 1379 13891
intro 13892
dne 13893
intro 13894
intro 13895
gen 13896
gen 13897
mp 215 13884 13898
intro 13899
mp 192 12897 1365
= 623 112
imp 13902 89
all 13903
imp 13904 89
spec 13903 1 1365
+ 622 5
= 13907 1
= 1 133
refl 135
law 13910
subst 13909 135 17 1365 13911
subst 2570 17 135 13912 2579
= 13907 128
+ 51 3705
+ 112 193
+ 127 6
= 1 13917
= 13917 1
+ 127 8952
= 13920 1
+ 51 3758
= 13922 300
spec 9182 1 9183
refl 3737
law 13925
subst 13923 113 3705 13924 13926
+ 127 300
+ 51 128
= 13928 13929
spec 9194 51 9195
spec 13930 1 13931
subst 13921 3737 13915 13927 13932
= 13917 128
refl 13916
law 13935
subst 13934 193 300 11400 13936
subst 13919 3736 13915 13933 13937
subst 13918 13916 13915 13938 13936
+ 3678 1
+ 3734 5
= 13941 1
+ 3734 1
= 13943 13929
spec 10788 112 10789
spec 13944 1 13945
subst 13942 3737 13915 13927 13946
= 13907 13
refl 726
law 13949
subst 13948 367 3678 9786 13950
subst 13908 13940 13915 13947 13951
subst 13908 13915 13916 13939 13952
subst 13914 193 5 12136 13953
subst 13908 135 17 13913 13954
mp 10382 13906 13955
intro 13956
mp 13905 1365 13957
intro 13958
gen 13959
mp 196 13901 13960
intro 13961
dne 13962
mp 10385 1365 13963
intro 13964
= 112 113
subst 13966 0 1 2719 3456
subst 4849 25 5 1365 13967
mp 37 1365 13968
intro 13969
dne 13970
mp 10385 1365 13971
intro 13972
mp 192 13965 13973
intro 13974
dne 13975
mp 10385 1365 13976
intro 13977
gen 13978
mp 107 1365 13979
intro 13980
dne 13981
intro 13982
intro 13983
gen 13984
gen 13985
mp 211 13900 13986
intro 13987
= 8 168
imp 13989 89
all 13990
imp 13991 89
imp 223 13992
all 13993
imp 206 13994
all 13995
imp 97 89
imp 13997 13233
all 13998
ind 206
mp 97 1365 4988
intro 14001
dne 14002
intro 14003
gen 14004
mp 13999 14000 14005
= 25 367
imp 14007 89
all 14008
imp 14009 89
spec 175 1 1365
spec 174 17 14011
imp 1872 432
spec 14013 1 1365
= 623 6
imp 14015 89
all 14016
imp 14017 89
imp 696 14018
spec 175 17 1365
spec 14019 1 14020
mp 121 14021 1365
subst 1349 193 5 12136 14022
mp 10385 1365 14023
intro 14024
mp 356 14014 14025
mp 348 14012 14026
subst 13286 193 5 12136 14027
mp 14010 1365 14028
intro 14029
gen 14030
mp 196 13901 14031
intro 14032
dne 14033
mp 13992 1365 14034
intro 14035
spec 97 6 1365
subst 13216 0 1 2719 14037
mp 13992 1365 14038
intro 14039
mp 192 14036 14040
intro 14041
dne 14042
intro 14043
gen 14044
intro 14045
gen 14046
mp 13996 14006 14047
mp 207 13988 14048
intro 14049
= 193 0
imp 14051 89
= 6 193
imp 14053 89
all 14054
imp 14055 89
imp 14052 14056
imp 198 14057
all 14058
= 0 0
imp 14060 89
= 0 193
imp 14062 89
all 14063
imp 14064 89
imp 14061 14065
ind 198
mp 14060 1365 4991
intro 14068
dne 14069
intro 14070
mp 14066 14067 14071
= 193 193
spec 14054 1 1365
refl 193
law 14075
mp 14073 14074 14076
intro 14077
intro 14078
intro 14079
gen 14080
mp 14059 14072 14081
mp 199 14050 14082
intro 14083
mp 186 13886 1365
spec 110 1 1365
spec 109 5 14086
subst 2848 5 1 1365 2856
mp 2716 14087 14088
mp 204 14085 14089
mp 1378 1379 14090
intro 14091
intro 14092
gen 14093
gen 14094
mp 190 14084 14095
intro 14096
nz 1
law 14098
+ 5 193
= 14100 11356
+ 1 6
= 14102 11386
= 6 0
imp 14103 14104
+ 1 168
= 14106 13
= 168 5
imp 14107 14108
all 14109
spec 46 193 1365
spec 14110 0 14111
spec 14105 5 14112
+ 17 6
= 14114 1
= 1 3449
refl 11356
law 14117
subst 14116 11356 5 11360 14118
subst 11336 5 11356 14119 1365
+ 17 8952
= 14121 1
+ 17 300
= 14123 11345
spec 9036 51 9037
spec 14124 1 14125
subst 14122 10242 11333 11343 14126
= 14114 25
refl 14100
law 14129
subst 14128 193 300 11400 14130
subst 14115 10241 11333 14127 14131
subst 14115 11333 7 11375 14132
subst 14115 7 11356 14120 14133
mp 14101 14113 14134
mp 14051 14099 14135
mp 89 1365 14136
intro 14137
gen 14138
mp 179 1365 14139
intro 14140
dne 14141
intro 14142
gen 14143
mp 182 14097 14144
intro 14145
spec 13564 1 1365
+ 367 5
= 14148 193
= 1 135
refl 25
law 14151
subst 14150 25 5 1365 14152
subst 2848 5 25 14153 2856
= 14148 1
+ 51 42
s 25
s 135
= 1 14158
= 14158 1
+ 42 51
+ 5 112
+ 14162 51
= 14163 1
+ 1 3676
spec 10243 17 10245
+ 1 3704
+ 5 3709
= 14168 8
refl 14167
law 14170
subst 14169 3704 3676 3708 14171
+ 14162 1
= 14173 9034
spec 22 17 8737
spec 14174 51 14175
subst 14164 14167 14165 14172 14176
subst 14164 14165 14156 14166 14177
s 42
= 1 14163
+ 42 0
s 14181
+ 14162 0
s 14183
= 14184 193
add0 42
law 14186
refl 14182
law 14188
subst 14185 14181 42 14187 14189
addS 42 0
law 14191
subst 14164 14182 14179 14190 14192
refl 14161
law 14194
subst 14180 14161 14179 14193 14195
= 14158 193
spec 3706 1 3707
refl 14157
law 14199
subst 14197 25 42 14198 14200
subst 14160 14179 14161 14196 14201
subst 14160 14161 14156 14178 14202
subst 14159 14157 14156 14203 14200
+ 3678 5
= 14205 1
+ 51 135
= 14207 300
refl 11345
law 14209
subst 14208 25 42 14198 14210
= 13940 3737
spec 10788 17 10789
spec 14212 1 14213
subst 14206 11345 14156 14211 14214
= 14148 13
refl 169
law 14217
subst 14216 168 3676 3724 14218
subst 14155 11344 14156 14215 14219
subst 14155 14156 14157 14204 14220
subst 14149 25 5 14154 14221
mp 170 14147 14222
intro 14223
mp 13566 1365 14224
intro 14225
gen 14226
mp 107 1365 14227
intro 14228
dne 14229
intro 14230
gen 14231
gen 14232
mp 176 14146 14233
intro 14234
spec 130 1 1365
+ 113 5
= 14237 18
= 3759 113
= 3758 112
imp 14239 14240
= 6248 8
= 6247 5
imp 14242 14243
all 14244
spec 40 113 1365
spec 14245 17 14246
spec 14241 5 14247
+ 3758 17
= 14249 1
+ 1 14162
+ 133 5
= 1 14252
= 14252 1
+ 3671 5
= 14255 1
+ 5 3705
spec 32 112 9052
+ 17 3758
= 14259 25
refl 9034
law 14261
subst 14260 113 3705 13924 14262
+ 3671 1
+ 17 128
= 14264 14265
spec 8694 112 8695
spec 14266 1 14267
subst 14256 9034 14257 14263 14268
subst 14256 14257 14251 14258 14269
= 14252 13
spec 9182 5 9183
refl 159
law 14273
subst 14271 135 14162 14272 14274
subst 14254 14173 14251 14270 14275
subst 14253 159 14251 14276 14274
+ 3705 5
+ 5 127
+ 14279 17
= 14280 1
+ 1 135
+ 5 133
= 14283 8
refl 14282
law 14285
subst 14284 135 14162 14272 14286
+ 14279 1
= 14288 3740
spec 22 112 8737
spec 14289 5 14290
subst 14281 14282 14251 14287 14291
= 14249 42
refl 14237
law 14294
subst 14293 113 3705 13924 14295
subst 14250 14278 14251 14292 14296
subst 14250 14251 159 14277 14297
subst 14250 159 18 1365 14298
mp 14238 14248 14299
mp 114 14236 14300
intro 14301
mp 132 1365 14302
intro 14303
gen 14304
mp 162 1365 14305
intro 14306
dne 14307
intro 14308
gen 14309
gen 14310
gen 14311
mp 167 14235 14312
intro 14313
+ 1107 1
= 14315 146
imp 14316 89
all 14317
imp 14318 89
+ 3521 1
= 14320 1107
imp 14321 89
all 14322
imp 14323 89
+ 9407 2887
+ 1107 14325
= 14326 146
spec 14322 14325 1365
+ 5218 64
+ 3521 14329
= 14330 1027
= 1 8581
refl 539
law 14333
subst 14332 539 127 1365 14334
subst 2545 127 539 14335 2547
* 8581 5
+ 5218 14337
+ 3521 14338
* 8581 1
= 14339 14340
= 1 3758
refl 113
law 14343
subst 14342 113 17 1365 14344
subst 2570 17 113 14345 2579
= 14339 1
+ 9407 858
+ 2834 14348
+ 64 14349
* 539 113
* 8581 3758
= 1 14352
= 14352 1
+ 5 263
* 14355 3705
+ 17 576
* 14357 14279
= 14358 1
+ 64 9407
+ 2834 858
+ 14360 14361
+ 9431 5218
+ 906 5126
+ 14363 14364
= 14365 1
+ 9407 14361
+ 64 14367
+ 5218 14364
+ 9431 14369
= 14370 9449
+ 5218 8664
+ 906 10773
= 14372 14373
spec 11807 2834 11808
spec 14374 858 14375
refl 14368
law 14377
subst 14371 14367 14349 14376 14378
+ 14363 1
+ 9431 10773
= 14380 14381
spec 9559 9407 9560
spec 14382 14361 14383
subst 14366 14368 14350 14379 14384
* 5 3705
* 263 3705
+ 14386 14387
* 17 14279
* 576 14279
+ 14389 14390
= 14391 1
+ 14360 14387
+ 14363 14390
= 14394 14380
= 14390 1
+ 2892 1107
+ 9259 3521
= 14398 1
+ 2834 1107
+ 906 3521
= 14401 8664
spec 9266 112 9267
refl 14400
law 14404
subst 14402 1107 858 14403 14405
+ 1 3521
= 14398 14407
refl 14397
law 14409
subst 14408 2892 2834 9268 14410
subst 14399 14400 14361 14406 14411
* 576 8
+ 9259 9265
= 14413 14414
* 583 8
* 583 5
+ 14417 11951
= 14416 14418
all 14419
spec 74 263 1365
spec 14420 1 14421
spec 14415 112 14422
subst 14396 14397 14361 14412 14423
refl 14393
law 14425
subst 14395 14387 14361 14424 14426
+ 1 14390
= 14391 14428
= 14389 1
+ 59 9407
+ 69 5218
= 14432 11644
refl 14431
law 14434
subst 14433 59 64 10833 14435
spec 8805 1 8806
spec 72 112 14437
subst 14430 14431 14360 14436 14438
refl 14388
law 14440
subst 14429 14386 14360 14439 14441
subst 14392 14393 14362 14427 14442
* 14357 1
+ 70 9265
= 14444 14445
* 135 1
+ 322 59
= 14447 14448
all 14449
spec 80 5 1365
spec 14450 263 14451
spec 14446 3705 14452
subst 14359 14388 14362 14443 14453
subst 14359 14362 14350 14385 14454
* 14355 113
* 14357 3758
= 14457 14444
refl 14456
law 14459
subst 14458 113 3705 13924 14460
* 1 3758
= 14352 14462
spec 8897 5 8898
refl 14351
law 14465
subst 14463 539 14355 14464 14466
subst 14354 14456 14356 14461 14467
subst 14354 14356 14350 14455 14468
subst 14353 14351 14350 14469 14466
+ 2834 9407
+ 64 14471
+ 858 14472
+ 906 5218
+ 9431 14474
+ 5126 14475
= 14476 1
+ 858 14471
+ 64 14478
+ 5126 14474
+ 9431 14480
= 14481 9449
= 14480 1
+ 858 9407
+ 2834 14484
+ 5126 5218
+ 906 14486
= 14487 8664
+ 5126 1
+ 1 5126
= 14489 14490
spec 15 858 1365
spec 14491 9407 14492
refl 14485
law 14494
subst 14488 14484 14348 14493 14495
+ 5126 8664
+ 906 14489
= 14497 14498
+ 5153 8
+ 5153 1
+ 5 14501
= 14500 14502
all 14503
spec 34 858 1365
spec 14504 2834 14505
spec 14499 9407 14506
subst 14483 14485 14349 14496 14507
refl 14479
law 14509
subst 14482 14478 14349 14508 14510
+ 5126 9449
+ 9431 14489
= 14512 14513
spec 14504 64 14505
spec 14514 14471 14515
subst 14477 14479 14350 14511 14516
* 539 1
+ 9407 14518
+ 858 14519
+ 5126 14338
= 14521 14489
= 14338 1
+ 64 2834
+ 9407 14524
+ 9431 906
+ 5218 14526
= 14527 1
+ 9407 2834
+ 64 14529
+ 5218 906
+ 9431 14531
= 14532 9449
spec 11645 2834 11646
refl 14530
law 14535
subst 14533 14529 14471 14534 14536
+ 5218 9449
= 14538 14381
spec 11807 64 11808
spec 14539 2834 14540
subst 14528 14530 14472 14537 14541
= 14338 10773
= 14337 1
* 14355 1
* 14357 5
= 14546 1
+ 59 2892
+ 69 9259
= 14549 1
+ 64 2892
+ 9431 9259
= 14552 9449
refl 14551
law 14554
subst 14553 2892 2834 9268 14555
= 14549 9272
refl 14548
law 14558
subst 14557 59 64 10833 14559
subst 14550 14551 14524 14556 14560
spec 14446 1 14452
subst 14547 14548 14524 14561 14562
= 14337 64
refl 14518
law 14565
subst 14564 539 14355 14464 14566
subst 14544 14545 14524 14563 14567
refl 14519
law 14569
subst 14543 14518 14524 14568 14570
subst 14523 14525 14472 14542 14571
refl 14520
law 14573
subst 14522 14519 14472 14572 14574
+ 1 14338
= 14339 14576
+ 1107 14519
refl 14578
law 14579
subst 14577 1107 858 14403 14580
subst 14347 14520 14473 14575 14581
subst 14347 14473 14350 14517 14582
subst 14347 14350 14351 14470 14583
subst 14341 113 17 14346 14584
subst 14331 539 127 14336 14585
mp 14327 14328 14586
intro 14587
mp 14324 1365 14588
intro 14589
gen 14590
mp 116 1365 14591
intro 14592
dne 14593
mp 14319 1365 14594
intro 14595
gen 14596
mp 131 1365 14597
intro 14598
dne 14599
intro 14600
intro 14601
gen 14602
gen 14603
gen 14604
gen 14605
mp 158 14314 14606
intro 14607
+ 3668 1
= 14609 133
imp 14610 89
all 14611
imp 14612 89
+ 1110 1
= 14614 3668
imp 14615 89
all 14616
imp 14617 89
+ 3668 8
= 14619 133
spec 14616 8 1365
+ 1110 18
= 14622 3705
+ 8581 1
= 14622 14624
= 14622 1
+ 5 3731
+ 1 14627
+ 539 113
+ 8581 3758
= 1 14630
= 14630 1
+ 14355 3705
+ 14357 14279
= 14634 1
+ 1 3731
+ 5 14636
spec 32 3731 9052
+ 263 3705
+ 5 14639
+ 576 14279
+ 17 14641
= 14642 25
= 14641 1
+ 1 3668
+ 5 1110
= 14646 8
spec 8897 112 8898
refl 14645
law 14649
subst 14647 3668 3731 14648 14650
+ 583 8
+ 5 2091
= 14652 14653
all 14654
spec 34 263 1365
spec 14655 1 14656
spec 3696 112 14657
subst 14644 14645 14636 14651 14658
refl 14640
law 14660
subst 14643 14639 14636 14659 14661
+ 14357 1
+ 17 2039
= 14663 14664
spec 8694 263 8695
spec 14665 3705 14666
subst 14635 14640 14637 14662 14667
subst 14635 14637 14628 14638 14668
+ 14355 113
+ 14357 3758
= 14671 14663
refl 14670
law 14673
subst 14672 113 3705 13924 14674
+ 1 3758
= 14630 14676
refl 14629
law 14678
subst 14677 539 14355 14464 14679
subst 14632 14670 14633 14675 14680
subst 14632 14633 14628 14669 14681
subst 14631 14629 14628 14682 14679
+ 3731 13
+ 127 576
+ 14685 8746
= 14686 1
+ 1 14355
+ 112 14688
+ 5 14357
+ 127 14690
= 14691 1
+ 112 14355
+ 1 14693
+ 127 14357
+ 5 14695
= 14696 8
+ 127 25
= 14698 14265
spec 9194 5 9195
spec 14699 263 14700
refl 14694
law 14702
subst 14697 14693 14627 14701 14703
spec 3741 14355 9202
subst 14692 14694 14628 14704 14705
+ 263 13
+ 112 14707
+ 576 8746
+ 127 14709
= 14710 128
= 14709 1
+ 1 539
+ 5 8581
= 14714 8
refl 14713
law 14716
subst 14715 539 14355 14464 14717
spec 3696 5 14657
subst 14712 14713 14688 14718 14719
refl 14708
law 14721
subst 14711 14707 14688 14720 14722
+ 14685 1
+ 127 2039
= 14724 14725
+ 539 1
= 14727 9191
all 14728
spec 23 112 1365
spec 14729 263 14730
spec 14726 13 14731
subst 14687 14708 14689 14723 14732
subst 14687 14689 14628 14706 14733
+ 3731 8
+ 14685 18
= 14736 14724
refl 14735
law 14738
subst 14737 8 13 8994 14739
+ 1 18
= 14622 14741
refl 14619
law 14743
subst 14742 3668 3731 14648 14744
subst 14626 14735 14684 14740 14745
subst 14626 14684 14628 14734 14746
subst 14626 14628 14629 14683 14747
subst 14625 113 17 14346 14748
subst 14623 539 127 14336 14749
mp 14620 14621 14750
intro 14751
mp 14618 1365 14752
intro 14753
gen 14754
mp 116 1365 14755
intro 14756
dne 14757
mp 14613 1365 14758
intro 14759
gen 14760
mp 131 1365 14761
intro 14762
dne 14763
intro 14764
intro 14765
gen 14766
gen 14767
gen 14768
gen 14769
mp 145 14608 14770
intro 14771
= 3739 17
spec 2353 8 1365
+ 263 18
= 14775 1
= 14775 13
= 1 6247
subst 14778 3758 112 1365 6377
refl 112
law 14780
subst 10575 112 3758 14779 14781
+ 1 14279
+ 6247 5
= 1 14784
= 14784 1
+ 6541 5
= 14787 1
+ 5 7580
spec 32 127 9052
+ 17 539
= 14791 25
spec 3685 1 3686
refl 3740
law 14794
subst 14792 128 7580 14793 14795
+ 6541 1
+ 17 1652
= 14797 14798
spec 8694 127 8695
spec 14799 1 14800
subst 14788 3740 14789 14796 14801
subst 14788 14789 14783 14790 14802
= 14784 13
spec 3685 5 3686
refl 3759
law 14806
subst 14804 3758 14279 14805 14807
subst 14786 14288 14783 14803 14808
subst 14785 3759 14783 14809 14807
+ 127 13
+ 263 8746
= 14812 1
+ 5 6247
= 14814 8
refl 14676
law 14816
subst 14815 3758 14279 14805 14817
spec 3697 1 3698
spec 9193 5 14819
subst 14813 14676 14783 14818 14820
= 14775 1652
refl 3739
law 14823
subst 14822 8 13 8994 14824
subst 14776 14811 14783 14821 14825
subst 14776 14783 3759 14810 14826
subst 14777 3758 112 14782 14827
subst 14776 113 17 14346 14828
mp 14773 14774 14829
intro 14830
mp 2355 1365 14831
intro 14832
gen 14833
mp 116 1365 14834
intro 14835
dne 14836
mp 2315 1365 14837
intro 14838
gen 14839
mp 116 1365 14840
intro 14841
dne 14842
intro 14843
intro 14844
gen 14845
gen 14846
gen 14847
mp 126 14772 14848
intro 14849
= 11356 1
spec 106 0 1365
= 3449 1
subst 14853 5 1 1365 11360
mp 14851 14852 14854
intro 14855
intro 14856
gen 14857
gen 14858
mp 111 14850 14859
intro 14860
= 11381 193
spec 100 51 1365
= 1 6
subst 14864 193 300 11400 14076
subst 11385 300 193 14865 11383
mp 14862 14863 14866
intro 14867
gen 14868
mp 103 14861 14869
intro 14870
spec 95 1 1365
spec 3 1 1365
mp 3 14872 14873
intro 14874
gen 14875
mp 98 14871 14876
intro 14877
= 11386 1
spec 90 0 1365
mp 14879 14880 11390
intro 14881
gen 14882
mp 93 14878 14883
intro 14884
* 69 193
* 5 193
* 17 14887
= 14886 14888
imp 84 14889
all 14890
* 59 0
* 1 0
* 5 14893
= 14892 14894
ind 84
* 69 0
= 14897 1
* 5 0
= 5006 70
= 1 14899
mul0 1
law 14902
refl 14893
law 14904
subst 14901 14893 0 14903 14905
refl 14899
law 14907
subst 14900 0 14893 14906 14908
= 1 5006
mul0 5
law 14911
subst 14910 14899 0 14912 14908
subst 2702 14899 14894 14909 14913
mul0 59
law 14915
subst 14898 0 14894 14914 14916
mp 14895 14896 14917
* 417 6
= 14919 1
+ 82 69
* 417 5
+ 14922 417
= 14923 1
+ 83 69
+ 12058 417
= 14926 1
+ 59 5
* 17 14928
+ 69 17
* 112 14930
= 14931 322
* 17 6
= 1 14933
mulS 5 1
law 14935
refl 14887
law 14937
subst 14934 14887 14928 14936 14938
refl 14929
law 14940
subst 14932 14928 14887 14939 14941
= 1 14931
+ 69 1
* 112 14944
+ 12058 322
= 14945 14946
spec 9625 59 9626
spec 14947 5 14948
subst 14943 14929 14925 14949 14941
subst 14927 14929 14888 14942 14950
= 14923 11138
refl 14921
law 14953
subst 14952 82 83 1365 14954
subst 14924 14925 14888 14951 14955
mulS 69 1
law 14957
subst 14920 14921 14888 14956 14958
intro 14959
gen 14960
mp 14891 14918 14961
gen 14962
gen 14963
mp 87 14885 14964
intro 14965
+ 112 17
* 14967 5
= 14968 1
* 1 18
* 5 14967
= 14971 1
+ 5049 64
+ 9407 9431
= 14974 1
+ 70 64
+ 148 9431
= 14977 4956
spec 66 1 1365
spec 65 5 14979
refl 14976
law 14981
subst 14978 64 59 14980 14982
+ 1 9431
= 14974 14984
spec 65 17 14979
refl 14973
law 14987
subst 14985 5049 70 14986 14988
subst 14975 14976 77 14983 14989
* 5 113
+ 9407 59
= 14991 14992
spec 73 17 8841
spec 14993 5 14994
subst 14972 14973 77 14990 14995
* 14967 1
* 1 14967
= 14997 14998
spec 66 18 1365
spec 14999 1 15000
subst 14969 14970 77 14996 15001
gen 15002
gen 15003
gen 15004
mp 81 14966 15005
intro 15006
* 17 14100
* 17 193
+ 69 15009
= 15008 15010
imp 72 15011
all 15012
* 5 11386
+ 59 14899
= 15014 15015
ind 72
* 17 11356
= 15018 1
= 69 1
+ 59 0
+ 69 0
= 15022 14944
refl 15021
law 15024
subst 15023 0 14899 14913 15025
= 1 15022
add0 59
law 15028
subst 15027 15021 59 15029 15025
subst 15020 15021 15015 15026 15030
= 15018 70
refl 15014
law 15033
subst 15032 11386 1 11390 15034
subst 15019 59 15015 15031 15035
mp 15016 15017 15036
* 112 14114
= 15038 1
* 17 9
s 18
* 112 15041
= 15042 1
+ 68 17
* 112 18
+ 15045 112
= 15046 1
+ 71 17
+ 417 148
+ 15049 112
= 15050 1
+ 70 17
+ 69 15052
+ 148 112
+ 417 15054
+ 417 1
= 15055 15056
* 112 6
= 1 15058
mulS 17 1
law 15060
refl 15009
law 15062
subst 15059 15009 15052 15061 15063
refl 15053
law 15065
subst 15057 15052 15009 15064 15066
+ 15049 1
+ 417 4956
= 15068 15069
+ 3324 5
+ 15071 1
+ 3324 8
= 15072 15073
all 15074
spec 23 69 1365
spec 15075 70 15076
spec 15070 17 15077
subst 15051 15053 15010 15067 15078
= 15046 3705
refl 15044
law 15081
subst 15080 68 71 1365 15082
subst 15047 15048 15010 15079 15083
mulS 17 8
law 15085
subst 15043 15044 15010 15084 15086
= 15038 322
addS 5 1
law 15089
refl 15008
law 15091
subst 15088 14100 9 15090 15092
subst 15039 15040 15010 15087 15093
intro 15094
gen 15095
mp 15013 15037 15096
gen 15097
gen 15098
mp 75 15007 15099
intro 15100
= 14887 12918
imp 65 15102
all 15103
= 14893 48
ind 65
= 14899 1
* 0 5
= 1 15108
spec 49 1 1365
refl 48
law 15111
subst 15109 48 0 15110 15112
subst 15107 0 48 15113 14903
mp 15105 15106 15114
= 14933 1
= 14930 1
+ 64 5
* 6 17
= 1 15119
spec 62 1 1365
spec 61 5 15121
refl 12918
law 15123
subst 15120 12918 15118 15122 15124
= 14930 42
refl 14928
law 15127
subst 15126 59 64 1365 15128
subst 15117 15118 12918 15125 15129
subst 15116 14928 12918 15130 14936
intro 15131
gen 15132
mp 15104 15115 15133
gen 15134
mp 67 15101 15135
intro 15136
* 6 193
+ 14887 193
= 15138 15139
imp 61 15140
all 15141
+ 14893 0
= 13042 15143
ind 61
= 13046 1
+ 14899 0
= 1 15147
add0 14893
law 15149
refl 15143
law 15151
subst 15148 15143 14893 15150 15152
subst 2702 14893 15143 15153 14906
subst 15146 0 15143 15154 13050
mp 15144 15145 15155
* 168 6
= 15157 1
+ 11609 168
= 15159 1
+ 60 6
+ 69 5
+ 15162 168
= 15163 1
+ 60 5
s 15165
+ 15162 17
s 15167
= 15168 1
+ 14928 1
s 15170
+ 14930 5
s 15172
= 15173 1
+ 14928 193
+ 14930 6
= 15176 14102
refl 15175
law 15178
subst 15177 14928 14887 14939 15179
= 1 15176
addS 14928 1
law 15182
subst 15181 15175 15171 15183 15179
subst 15174 15175 15139 15180 15184
= 15168 193
+ 15162 1
+ 14944 5
= 15187 15188
+ 509 1
+ 15056 5
= 15190 15191
all 15192
spec 29 59 1365
spec 15193 1 15194
spec 15189 5 15195
refl 15166
law 15197
subst 15186 15165 15170 15196 15198
subst 15169 15171 15139 15185 15199
addS 60 5
law 15201
subst 15164 15166 15139 15200 15202
= 15159 14106
subst 15204 58 60 1365 13170
subst 15160 15161 15139 15203 15205
mulS 6 1
law 15207
subst 15158 13168 15139 15206 15208
intro 15209
gen 15210
mp 15142 15156 15211
gen 15212
mp 63 15137 15213
intro 15214
* 51 193
= 15216 193
imp 56 15217
all 15218
* 51 0
= 15220 0
ind 56
mul0 51
law 15223
mp 15221 15222 15224
* 51 6
= 15226 1
+ 55 51
+ 229 51
= 15229 1
+ 55 0
s 15231
+ 229 0
s 15233
= 15234 1
s 55
= 230 193
refl 15236
law 15238
subst 15237 55 1 1365 15239
= 15234 193
add0 55
law 15242
refl 15232
law 15244
subst 15241 15231 55 15243 15245
subst 15235 15236 193 15240 15246
addS 55 0
law 15248
subst 15230 15232 193 15247 15249
mulS 51 1
law 15251
subst 15227 15228 193 15250 15252
intro 15253
gen 15254
mp 15219 15225 15255
mp 57 15215 15256
intro 15257
= 8788 1
+ 14893 1
+ 14899 5
= 15261 1
= 15261 13
refl 15260
law 15264
subst 15263 14893 0 14903 15265
subst 15262 2 1 14873 15266
mulS 1 0
law 15268
subst 15259 15260 1 15267 15269
gen 15270
mp 54 15258 15271
intro 15272
* 0 193
= 15274 0
imp 49 15275
all 15276
* 0 0
= 15278 0
ind 49
mul0 0
law 15281
mp 15279 15280 15282
* 0 6
= 15284 1
+ 48 0
+ 15108 0
= 15287 1
add0 48
law 15289
subst 15288 48 0 1365 15290
mulS 0 1
law 15292
subst 15285 15286 0 15291 15293
intro 15294
gen 15295
mp 15277 15283 15296
mp 50 15273 15297
intro 15298
= 113 25
imp 15300 4260
= 128 8
= 127 5
imp 15302 15303
all 15304
spec 40 17 1365
spec 15305 5 15306
spec 15301 1 15307
= 135 1
= 14162 1
spec 14 5 11382
subst 15310 13 8 15311 1365
subst 15309 42 8 15312 14198
mp 36 15308 15313
intro 15314
gen 15315
gen 15316
gen 15317
mp 47 15299 15318
intro 15319
+ 17 193
= 15321 14100
imp 15322 37
imp 38 15323
all 15324
= 11356 11386
imp 15326 104
ind 38
subst 14853 11386 1 11390 1365
subst 4064 11356 1 15329 14119
intro 15330
mp 15327 15328 15331
= 14157 9
inj 25 8
law 15334
+ 112 6
= 15336 1
subst 15337 14100 9 15090 1365
= 1 15336
addS 17 1
law 15340
refl 15321
law 15342
subst 15339 15321 14157 15341 15343
subst 14160 15321 9 15338 15344
mp 15333 15335 15345
mp 36 1365 15346
intro 15347
intro 15348
gen 15349
mp 15325 15332 15350
gen 15351
gen 15352
mp 41 15320 15353
intro 15354
+ 112 18
= 15356 1
+ 14967 5
= 15358 1
+ 8746 1
+ 17 112
+ 15361 1
= 15362 9476
spec 8694 17 8695
spec 15363 1 15364
= 15358 13
spec 3706 5 3707
refl 19
law 15368
subst 15366 18 8746 15367 15369
subst 15359 15360 31 15365 15370
= 1 15358
+ 14967 1
= 15373 9475
spec 3761 5 3762
spec 15374 1 15375
subst 15372 19 20 15376 15369
subst 15357 19 31 15371 15377
gen 15378
gen 15379
gen 15380
mp 35 15355 15381
intro 15382
+ 17 13
+ 135 17
= 1 15385
spec 3761 1 3762
spec 8693 5 15387
refl 26
law 15389
subst 15386 26 15384 15388 15390
= 15356 113
refl 20
law 15393
subst 15392 8 13 8994 15394
subst 15357 15384 26 15391 15395
subst 15359 20 26 15396 15376
gen 15397
gen 15398
gen 15399
mp 30 15383 15400
intro 15401
+ 18 193
+ 17 14100
= 15403 15404
imp 21 15405
all 15406
+ 8 0
+ 5 11386
= 15408 15409
ind 21
+ 18 0
= 15412 1
= 18 25
= 1 11356
refl 11386
law 15416
subst 15415 11386 1 11390 15417
refl 8
law 15419
subst 15414 1 11386 15418 15420
add0 8
law 15422
subst 15413 8 15409 15421 15423
mp 15410 15411 15424
+ 14967 6
= 15426 1
s 19
s 15358
= 15429 1
s 20
s 15356
= 15432 1
+ 17 9
+ 112 15041
= 15435 113
= 1 14114
subst 15437 14100 9 15090 14130
refl 15434
law 15439
subst 15436 9 14100 15438 15440
= 1 15435
addS 17 8
law 15443
subst 15442 15434 15431 15444 15440
subst 15433 15434 15404 15441 15445
= 15429 193
refl 15428
law 15448
subst 15447 19 20 1365 15449
subst 15430 15431 15404 15446 15450
addS 18 1
law 15452
subst 15427 15428 15404 15451 15453
intro 15454
gen 15455
mp 15407 15425 15456
gen 15457
gen 15458
mp 24 15402 15459
intro 15460
= 14100 11328
imp 14 15462
all 15463
= 11386 2
ind 14
+ 0 5
= 1 15467
refl 2
law 15469
subst 15468 2 1 14873 15470
subst 14851 1 2 15471 11390
mp 15465 15466 15472
= 15041 1
s 13
= 1 11331
spec 11 1 1365
spec 10 5 15477
subst 15476 11328 15475 15478 11402
= 15041 193
refl 9
law 15481
subst 15480 8 13 1365 15482
subst 15474 15475 11328 15479 15483
subst 14115 9 11328 15484 15090
intro 15485
gen 15486
mp 15464 15473 15487
gen 15488
mp 16 15461 15489
intro 15490
+ 6 193
s 14100
= 15492 15493
imp 10 15494
all 15495
+ 193 0
= 15497 11387
ind 10
+ 6 0
= 15500 1
subst 14053 1 11386 15418 14076
add0 193
law 15503
subst 15501 193 11387 15502 15504
mp 15498 15499 15505
+ 168 6
= 15507 1
s 7
s 11334
= 15510 1
s 9
s 15041
= 15513 193
refl 15512
law 15515
subst 15514 9 14100 15438 15516
= 15510 193
refl 15509
law 15519
subst 15518 7 9 1365 15520
subst 15511 15512 15493 15517 15521
addS 6 1
law 15523
subst 15508 15509 15493 15522 15524
intro 15525
gen 15526
mp 15496 15506 15527
gen 15528
mp 12 15491 15529
intro 15530
+ 0 193
= 15532 193
imp 3 15533
all 15534
+ 0 0
= 15536 0
ind 3
add0 0
law 15539
mp 15537 15538 15540
+ 0 6
= 15542 1
s 2
s 15467
= 15545 193
refl 15544
law 15547
subst 15546 2 1 1365 15548
addS 0 1
law 15550
subst 15543 15544 193 15549 15551
intro 15552
gen 15553
mp 15535 15541 15554
mp 4 15531 15555"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((((n0 = 0) → ((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → (n2 = (Nat.succ 0))) → False)) → False)) → (((((n0 = (Nat.succ 0)) → (n2 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n5) → False)) → False))) → ((((n1 = 0) → False) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n2) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False))))) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False)) → ((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((n0 = 0) → (((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → (n2 = (Nat.succ 0))))) ∧ (((n0 = (Nat.succ 0)) → (n2 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → (n2 = 0)) ∧ ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n5)))) ∧ (((n1 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n2) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → (∃ n7 : Nat, ((n6 + n7) = n1))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (∃ n5 : Nat, ((n4 + n5) = n1))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)))))))))))) :=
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
