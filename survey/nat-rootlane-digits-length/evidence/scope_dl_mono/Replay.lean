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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
= 0 9
= 3 9
v n1
= 12 9
imp 11 13
imp 11 5
s 9
= 12 16
imp 15 17
imp 18 5
imp 14 19
imp 20 5
imp 10 21
= 0 16
= 12 3
imp 23 24
s 16
+ 26 1
v n5
= 27 28
imp 29 5
all 30
imp 31 5
* 16 12
s 33
= 27 34
imp 35 5
all 36
imp 37 5
v n2
* 1 34
+ 40 16
= 39 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 38 46
imp 47 5
s 39
+ 49 1
v n7
= 50 51
imp 52 5
all 53
imp 54 5
s 12
+ 56 1
* 49 3
s 58
= 57 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 12
= 0 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
v n10
* 12 73
s 74
+ 75 1
s 49
* 77 3
s 78
= 76 79
imp 80 5
all 81
imp 82 5
* 1 79
+ 84 74
= 0 85
imp 86 5
all 87
imp 88 5
imp 89 5
imp 83 90
imp 91 5
imp 72 92
imp 55 93
all 94
all 95
s 3
+ 97 1
s 28
* 99 12
s 100
= 98 101
imp 102 5
all 103
imp 104 5
* 1 101
+ 106 3
= 39 107
imp 108 5
all 109
imp 110 5
imp 111 5
imp 105 112
imp 113 5
imp 114 5
imp 96 115
imp 116 5
imp 117 5
imp 48 118
imp 119 5
imp 120 5
all 121
imp 122 5
imp 123 5
all 124
imp 125 5
+ 99 1
= 127 12
imp 128 5
all 129
imp 130 5
imp 126 131
all 132
+ 16 1
= 134 39
imp 135 5
all 136
imp 137 5
= 56 3
v n6
= 50 140
imp 141 5
all 142
imp 143 5
v n11
* 12 145
s 146
+ 147 1
= 148 79
imp 149 5
all 150
imp 151 5
+ 84 146
= 0 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 152 158
imp 159 5
imp 72 160
imp 144 161
all 162
all 163
s 0
* 165 12
s 166
= 98 167
imp 168 5
all 169
imp 170 5
* 1 167
+ 172 3
= 39 173
imp 174 5
all 175
imp 176 5
imp 177 5
imp 171 178
imp 179 5
imp 180 5
imp 164 181
imp 182 5
imp 183 5
imp 48 184
imp 185 5
imp 186 5
all 187
imp 188 5
imp 189 5
all 190
imp 191 5
+ 12 1
= 193 140
imp 194 5
all 195
imp 196 5
imp 192 197
imp 139 198
all 199
all 200
imp 201 5
imp 138 202
imp 203 5
imp 15 204
imp 205 5
imp 133 206
imp 207 5
imp 208 5
imp 14 209
imp 210 5
imp 32 211
imp 212 5
imp 25 213
imp 214 5
imp 215 5
imp 22 216
imp 217 5
= 39 9
= 1 9
imp 219 220
imp 219 5
= 1 16
imp 222 223
imp 224 5
imp 221 225
imp 226 5
imp 10 227
= 1 39
imp 23 229
imp 144 93
all 231
all 232
imp 233 181
imp 234 5
imp 235 5
imp 48 236
imp 237 5
imp 238 5
all 239
imp 240 5
imp 241 5
all 242
imp 243 5
+ 165 1
= 245 12
imp 246 5
all 247
imp 248 5
imp 244 249
all 250
= 134 12
imp 252 5
all 253
imp 254 5
= 56 39
= 193 28
imp 257 5
all 258
imp 259 5
imp 192 260
imp 256 261
all 262
all 263
imp 264 5
imp 255 265
imp 266 5
imp 222 267
imp 268 5
imp 251 269
imp 270 5
imp 271 5
imp 221 272
imp 273 5
imp 32 274
imp 275 5
imp 230 276
imp 277 5
imp 278 5
imp 228 279
imp 280 5
+ 39 1
= 282 12
imp 283 5
all 284
imp 285 5
imp 281 286
imp 218 287
imp 8 288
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
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
= 70 5
imp 894 89
all 895
imp 896 89
imp 192 108
imp 897 898
all 899
all 900
* 5 569
s 902
+ 903 1
= 904 258
imp 905 89
all 906
imp 907 89
+ 263 902
= 127 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
imp 251 916
imp 236 917
all 918
all 919
= 722 219
imp 921 89
all 922
imp 923 89
+ 224 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 920 933
imp 934 89
imp 935 89
imp 232 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 1 51
imp 944 945
all 946
all 947
= 722 859
imp 949 89
all 950
imp 951 89
+ 864 112
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 952 958
imp 959 89
imp 960 89
imp 853 961
imp 962 89
imp 963 89
imp 232 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
= 169 576
imp 973 89
all 974
imp 975 89
* 5 747
s 977
+ 978 1
= 979 258
imp 980 89
all 981
imp 982 89
+ 263 977
= 127 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
imp 251 991
imp 976 992
all 993
all 994
* 620 5
s 996
= 722 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 112
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 89
imp 995 1011
imp 1012 89
imp 1013 89
imp 232 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
* 1 112
= 5 1023
imp 1024 89
imp 1022 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 972 1030
all 1031
all 1032
all 1033
= 619 997
imp 1035 89
all 1036
imp 1037 89
+ 1002 127
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 995 1047
imp 1048 89
imp 1049 89
imp 232 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1022 104
imp 1058 1059
all 1060
all 1061
all 1062
all 1063
* 5 780
s 1065
+ 1066 1
= 1067 258
imp 1068 89
all 1069
imp 1070 89
+ 263 1065
= 127 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 251 1079
imp 740 1080
all 1081
all 1082
imp 1083 834
imp 1084 89
imp 1085 89
imp 232 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
+ 747 569
= 169 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 1080
all 1100
all 1101
* 252 112
s 1103
+ 1104 1
+ 569 127
s 1106
* 1107 5
s 1108
= 1105 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 1103
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 89
imp 1102 1123
imp 1124 89
imp 1125 89
imp 232 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1094 1134
all 1135
all 1136
imp 845 1137
all 1138
all 1139
all 1140
= 169 747
imp 1142 89
all 1143
imp 1144 89
imp 1145 1080
all 1146
all 1147
* 846 5
s 1149
= 619 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 127
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1148 1164
imp 1165 89
imp 1166 89
imp 232 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 976 1080
all 1176
all 1177
imp 1178 1011
imp 1179 89
imp 1180 89
imp 232 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 897
imp 1175 1190
imp 132 1191
all 1192
all 1193
all 1194
all 1195
all 1196
imp 845 302
all 1198
all 1199
imp 302 1200
all 1201
= 289 252
imp 1203 89
all 1204
imp 1205 89
imp 1189 108
imp 1175 1207
imp 132 1208
imp 1206 1209
all 1210
all 1211
all 1212
all 1213
all 1214
imp 186 89
imp 1216 204
all 1217
all 1218
= 217 252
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
= 1241 258
imp 1242 89
all 1243
imp 1244 89
+ 263 1239
= 127 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
imp 251 1253
imp 1145 1254
all 1255
all 1256
= 722 1150
imp 1258 89
all 1259
imp 1260 89
+ 1155 112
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
imp 232 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
+ 620 1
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
= 1293 258
imp 1294 89
all 1295
imp 1296 89
+ 263 1291
= 127 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1297 1303
imp 1304 89
imp 251 1305
imp 740 1306
all 1307
all 1308
imp 1309 834
imp 1310 89
imp 1311 89
imp 232 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 8 569
imp 1321 89
all 1322
imp 1323 89
imp 1320 1324
imp 1289 1325
all 1326
all 1327
imp 1328 89
imp 550 1329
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
= 619 5
imp 1346 89
all 1347
imp 1348 89
imp 117 1349
imp 1349 117
imp 1351 89
imp 1350 1352
imp 1353 89
imp 1094 1354
imp 1345 1355
imp 1223 1356
all 1357
all 1358
all 1359
all 1360
all 1361
= 8 0
imp 1363 89
all 1364
imp 1365 89
imp 1366 191
all 1367
imp 1224 89
hyp
imp 1235 89
imp 740 1254
all 1372
all 1373
imp 1374 834
imp 1375 89
imp 1376 89
imp 232 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1320 89
all 1388
imp 1389 89
spec 892 127 1370
spec 1390 1 1391
imp 117 1286
imp 1286 117
imp 1394 89
imp 1393 1395
= 252 0
imp 1224 1226
imp 1369 1229
imp 1399 89
imp 1398 1400
imp 1401 89
imp 1397 1402
= 252 51
= 17 127
imp 1404 1405
= 217 569
imp 1407 89
all 1408
imp 1409 89
imp 1145 1306
all 1411
all 1412
imp 1413 1270
imp 1414 89
imp 1415 89
imp 232 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
+ 846 1
= 1425 5
imp 1426 89
all 1427
imp 1428 89
imp 1424 1429
all 1430
v n12
* 5 1432
s 1433
+ 1434 1
= 1435 258
imp 1436 89
all 1437
imp 1438 89
+ 263 1433
= 127 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1439 1445
imp 1446 89
imp 251 1447
imp 740 1448
all 1449
all 1450
imp 1451 834
imp 1452 89
imp 1453 89
imp 232 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
= 8 576
imp 1463 89
all 1464
imp 1465 89
imp 1462 1466
imp 1289 1467
all 1468
all 1469
imp 1470 89
imp 550 1471
imp 1472 89
imp 1369 1473
imp 1474 89
imp 1431 1475
imp 1476 89
imp 1477 89
imp 1398 1478
imp 1479 89
imp 1410 1480
imp 1481 89
imp 1406 1482
imp 1483 89
imp 1484 89
imp 1403 1485
imp 1486 89
= 217 576
imp 1488 89
all 1489
imp 1490 89
= 569 0
imp 1397 1225
imp 1397 89
= 112 51
imp 1494 1495
imp 1496 89
imp 1493 1497
imp 1498 89
imp 1492 1499
= 569 51
= 112 252
imp 1501 1502
= 169 780
imp 1504 89
all 1505
imp 1506 89
imp 1507 1448
all 1508
all 1509
s 576
* 1511 5
s 1512
= 722 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 112
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 232 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
+ 1511 1
= 1539 5
imp 1540 89
all 1541
imp 1542 89
imp 1538 1543
all 1544
= 6 252
v n13
* 5 1547
s 1548
+ 1549 1
= 1550 258
imp 1551 89
all 1552
imp 1553 89
+ 263 1548
= 127 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 251 1562
imp 740 1563
all 1564
all 1565
imp 1566 834
imp 1567 89
imp 1568 89
imp 232 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 8 747
imp 1578 89
all 1579
imp 1580 89
imp 1577 1581
imp 1546 1582
all 1583
all 1584
imp 1585 89
imp 417 1586
imp 1587 89
imp 1494 1588
imp 1589 89
imp 1545 1590
imp 1591 89
imp 1592 89
imp 1493 1593
imp 1594 89
imp 1491 1595
imp 1596 89
imp 1503 1597
imp 1598 89
imp 1599 89
imp 1500 1600
imp 1601 89
imp 976 1306
all 1603
all 1604
imp 1605 1011
imp 1606 89
imp 1607 89
imp 232 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 132 1429
imp 1429 132
imp 1618 89
imp 1617 1619
imp 1620 89
imp 1616 1621
imp 1602 1622
imp 1491 1623
= 217 747
imp 1625 89
all 1626
imp 1627 89
= 576 0
imp 1492 1224
imp 1492 89
imp 1631 1235
imp 1632 89
imp 1630 1633
imp 1634 89
imp 1629 1635
= 576 51
= 127 569
imp 1637 1638
= 169 1238
imp 1640 89
all 1641
imp 1642 89
imp 1643 1563
all 1644
all 1645
s 747
* 1647 5
s 1648
= 722 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 112
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 89
imp 1646 1663
imp 1664 89
imp 1665 89
imp 232 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
+ 1647 1
= 1675 5
imp 1676 89
all 1677
imp 1678 89
imp 1674 1679
all 1680
= 6 569
v n14
* 5 1683
s 1684
+ 1685 1
= 1686 258
imp 1687 89
all 1688
imp 1689 89
+ 263 1684
= 127 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1690 1696
imp 1697 89
imp 251 1698
imp 740 1699
all 1700
all 1701
imp 1702 834
imp 1703 89
imp 1704 89
imp 232 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
= 8 780
imp 1714 89
all 1715
imp 1716 89
imp 1713 1717
imp 1682 1718
all 1719
all 1720
imp 1721 89
imp 1206 1722
imp 1723 89
imp 1631 1724
imp 1725 89
imp 1681 1726
imp 1727 89
imp 1728 89
imp 1630 1729
imp 1730 89
imp 1628 1731
imp 1732 89
imp 1639 1733
imp 1734 89
imp 1735 89
imp 1636 1736
imp 1737 89
+ 252 1
= 1739 17
imp 1740 89
all 1741
imp 1742 89
imp 1743 1543
imp 1543 1743
imp 1745 89
imp 1744 1746
imp 1747 89
imp 1462 1748
imp 1738 1749
imp 1628 1750
all 1751
= 217 780
imp 1753 89
all 1754
imp 1755 89
= 747 0
imp 1629 1226
imp 1629 89
imp 1759 1229
imp 1760 89
imp 1758 1761
imp 1762 89
imp 1757 1763
= 747 51
= 17 576
imp 1765 1766
imp 1145 1699
all 1768
all 1769
imp 1770 1270
imp 1771 89
imp 1772 89
imp 232 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
s 780
+ 1782 1
= 1783 5
imp 1784 89
all 1785
imp 1786 89
imp 1781 1787
all 1788
v n15
* 5 1790
s 1791
+ 1792 1
= 1793 258
imp 1794 89
all 1795
imp 1796 89
+ 263 1791
= 127 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
imp 251 1805
imp 740 1806
all 1807
all 1808
imp 1809 834
imp 1810 89
imp 1811 89
imp 232 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
= 8 1238
imp 1821 89
all 1822
imp 1823 89
imp 1820 1824
imp 1289 1825
all 1826
all 1827
imp 1828 89
imp 550 1829
imp 1830 89
imp 1759 1831
imp 1832 89
imp 1789 1833
imp 1834 89
imp 1835 89
imp 1758 1836
imp 1837 89
imp 1756 1838
imp 1839 89
imp 1767 1840
imp 1841 89
imp 1842 89
imp 1764 1843
imp 1844 89
imp 117 1679
imp 1679 117
imp 1847 89
imp 1846 1848
imp 1849 89
imp 1577 1850
imp 1845 1851
imp 1756 1852
all 1853
all 1854
= 217 1238
imp 1856 89
all 1857
imp 1858 89
= 780 0
imp 1860 1233
= 780 51
imp 1862 1236
imp 1145 1806
all 1864
all 1865
imp 1866 1270
imp 1867 89
imp 1868 89
imp 232 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 1286
all 1878
v n16
* 5 1880
s 1881
+ 1882 1
= 1883 258
imp 1884 89
all 1885
imp 1886 89
+ 263 1881
= 127 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 251 1895
imp 740 1896
all 1897
all 1898
imp 1899 834
imp 1900 89
imp 1901 89
imp 232 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 1324
imp 1289 1911
all 1912
all 1913
imp 1914 89
imp 550 1915
imp 1916 89
imp 1228 1917
imp 1918 89
imp 1879 1919
imp 1920 89
imp 1921 89
imp 1227 1922
imp 1923 89
imp 1859 1924
imp 1925 89
imp 1863 1926
imp 1927 89
imp 1928 89
imp 1861 1929
imp 1930 89
imp 1713 1354
imp 1931 1932
imp 1859 1933
all 1934
all 1935
all 1936
spec 1361 252 1370
spec 1937 127 1938
spec 1855 17 1939
spec 1752 5 1940
spec 1624 1 1941
mp 1410 1942 1370
mp 1487 1943 1370
mp 1385 1944 1370
mp 1394 1370 1370
intro 1946
intro 1947
mp 1396 1945 1948
intro 1949
dne 1950
= 1282 618
imp 1952 89
all 1953
imp 1954 89
= 1425 620
imp 1956 89
all 1957
imp 1958 89
imp 1286 1429
imp 1959 1960
= 1539 17
imp 1962 89
all 1963
imp 1964 89
imp 108 1543
imp 1965 1966
all 1967
spec 125 618 1370
spec 1968 356 1969
spec 1961 1 1970
= 1739 127
imp 1972 89
all 1973
imp 1974 89
+ 569 1
= 1976 5
imp 1977 89
all 1978
imp 1979 89
= 1425 6
imp 1981 89
all 1982
imp 1983 89
imp 1980 1984
spec 175 127 1370
spec 1985 112 1986
mp 1975 1987 1370
mp 1955 1971 1988
imp 1616 1286
all 1990
= 6 112
imp 1462 1324
imp 1992 1993
all 1994
all 1995
imp 1996 89
imp 298 1997
imp 1998 89
imp 1228 1999
imp 2000 89
imp 1991 2001
= 5 0
imp 1225 2003
imp 2002 89
imp 2005 89
imp 2004 2006
= 5 112
imp 1404 2008
imp 2007 89
imp 1410 2010
imp 2011 89
imp 2009 2012
= 5 51
imp 1228 2014
imp 2015 89
imp 2004 2016
imp 2017 89
imp 1397 2018
imp 2013 89
imp 2020 89
imp 2019 2021
mp 2020 1370 1370
intro 2023
intro 2024
mp 2022 1370 2025
intro 2026
dne 2027
mp 2011 1370 1370
intro 2029
intro 2030
mp 2013 2028 2031
intro 2032
dne 2033
mp 1410 2034 1370
mp 2005 1370 1370
intro 2036
intro 2037
mp 2007 2035 2038
intro 2039
dne 2040
mp 1991 1370 1370
intro 2042
intro 2043
mp 2002 2041 2044
intro 2045
dne 2046
spec 1990 1 2047
mp 1385 2048 1370
mp 1349 1989 2049
mp 1286 1951 2050
mp 117 1370 2051
intro 2052
gen 2053
mp 1387 1392 2054
intro 2055
dne 2056
intro 2057
= 51 127
imp 2059 89
= 51 1
imp 2061 89
= 217 5
imp 2063 89
all 2064
imp 2065 89
imp 2062 2066
imp 302 2067
spec 210 51 1370
spec 2068 127 2069
= 0 127
imp 2071 89
= 2 252
imp 2073 89
all 2074
imp 2075 89
= 0 1
imp 2077 89
imp 2078 302
imp 97 2079
spec 210 0 1370
spec 2080 127 2081
spec 97 127 1370
mp 2076 2082 2083
refl 0
law 2085
subst 191 0 127 1370 2086
mp 1224 1370 2087
intro 2088
mp 2072 2084 2089
mp 1206 2070 2090
refl 51
law 2092
subst 945 51 127 1370 2093
mp 1235 1370 2094
intro 2095
mp 2060 2091 2096
mp 1223 2058 2097
mp 108 1370 2098
intro 2099
= 25 127
imp 2101 89
all 2102
imp 2103 89
= 113 252
imp 2105 89
all 2106
imp 2107 89
= 1739 5
imp 2109 89
all 2110
imp 2111 89
imp 2112 121
imp 2108 2113
= 128 17
imp 2115 89
all 2116
imp 2117 89
imp 108 692
imp 2118 2119
all 2120
spec 125 5 1370
spec 2121 112 2122
spec 2114 1 2123
= 17 1
imp 2125 121
spec 110 5 1370
spec 2126 112 2127
imp 1235 2008
imp 976 1254
all 2130
all 2131
imp 2132 1011
imp 2133 89
imp 2134 89
imp 232 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 1286
all 2144
imp 1992 1325
all 2146
all 2147
imp 2148 89
imp 298 2149
imp 2150 89
imp 1228 2151
imp 2152 89
imp 2145 2153
imp 2154 89
imp 2155 89
imp 2004 2156
imp 2157 89
imp 1223 2158
imp 2159 89
imp 2129 2160
imp 1224 2018
imp 2161 89
imp 2163 89
imp 2162 2164
mp 2163 1370 1370
intro 2166
intro 2167
mp 2165 1370 2168
intro 2169
dne 2170
mp 2129 1370 1370
intro 2172
intro 2173
mp 2161 2171 2174
intro 2175
dne 2176
mp 1235 2177 1370
mp 2008 2128 2178
mp 2104 2124 2179
imp 692 2112
imp 1975 2181
= 1976 17
imp 2183 89
all 2184
imp 2185 89
imp 108 1980
imp 2186 2187
all 2188
spec 125 112 1370
spec 2189 17 2190
spec 2182 1 2191
mp 132 2192 1370
= 112 1
imp 2194 692
spec 110 17 1370
spec 2195 1 2196
= 1 5
= 1 17
imp 1235 2199
imp 1226 191
imp 1385 1349
all 2202
imp 1226 89
= 6 17
= 8 252
imp 2206 89
all 2207
imp 2208 89
imp 1320 2209
imp 2205 2210
all 2211
all 2212
imp 2213 89
imp 302 2214
imp 2215 89
imp 2204 2216
imp 2217 89
imp 2203 2218
imp 2219 89
imp 2220 89
imp 2201 2221
imp 2222 89
imp 1223 2223
imp 2224 89
imp 2200 2225
imp 2204 945
imp 2227 89
imp 2201 2228
imp 2229 89
imp 1224 2230
imp 2226 89
imp 2232 89
imp 2231 2233
mp 2232 1370 1370
intro 2235
intro 2236
mp 2234 1370 2237
intro 2238
dne 2239
mp 2200 1370 1370
intro 2241
intro 2242
mp 2226 2240 2243
intro 2244
dne 2245
mp 1235 2246 1370
refl 1
law 2248
subst 2198 1 17 2247 2249
mp 2125 2197 2250
mp 121 2193 2251
mp 692 2180 2252
mp 108 1370 2253
intro 2254
mp 1371 2100 2255
intro 2256
dne 2257
mp 108 1370 2258
intro 2259
spec 2126 1 2127
mp 2231 1370 1370
intro 2262
intro 2263
mp 2234 1370 2264
intro 2265
dne 2266
mp 1224 2267 1370
mp 2227 1370 1370
intro 2269
intro 2270
mp 2229 2268 2271
intro 2272
dne 2273
mp 2204 2274 1370
subst 2198 1 51 2275 2249
mp 2162 1370 1370
intro 2277
intro 2278
mp 2165 1370 2279
intro 2280
dne 2281
mp 1224 2282 1370
mp 2015 1370 1370
intro 2284
intro 2285
mp 2017 2283 2286
intro 2287
dne 2288
mp 1228 2289 1370
subst 2125 51 1 2276 2290
mp 104 2261 2291
intro 2292
= 128 0
imp 2294 89
all 2295
imp 2296 89
spec 1367 112 1370
subst 2112 17 0 1370 1370
mp 2297 2298 2299
mp 1225 1370 2300
intro 2301
mp 2204 2293 2302
mp 108 1370 2303
intro 2304
mp 2004 1370 1370
intro 2306
intro 2307
mp 2017 2283 2308
intro 2309
dne 2310
mp 1225 2311 1370
refl 5
law 2313
subst 2199 5 0 2312 2314
spec 97 1 1370
subst 204 0 5 2315 2316
mp 108 1370 2317
intro 2318
mp 1228 2305 2319
intro 2320
dne 2321
mp 108 1370 2322
intro 2323
mp 1369 2260 2324
intro 2325
dne 2326
intro 2327
intro 2328
intro 2329
gen 2330
gen 2331
gen 2332
gen 2333
gen 2334
intro 2335
spec 214 1 1370
spec 213 0 2337
mp 1366 2338 1370
mp 97 2339 2316
intro 2340
gen 2341
mp 1368 2336 2342
intro 2343
imp 1281 89
all 2345
spec 1390 17 1391
= 1282 17
imp 2348 89
all 2349
imp 2350 89
= 1425 17
imp 2352 89
all 2353
imp 2354 89
imp 108 1429
imp 2355 2356
spec 1968 1 1969
spec 2357 5 2358
imp 1507 1306
all 2360
all 2361
imp 2362 1527
imp 2363 89
imp 2364 89
imp 232 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 1429
all 2374
imp 1546 1467
all 2376
all 2377
imp 2378 89
imp 417 2379
imp 2380 89
imp 1369 2381
imp 2382 89
imp 2375 2383
imp 1224 1225
imp 2384 89
imp 2386 89
imp 2385 2387
= 112 127
imp 1404 2389
imp 2388 89
imp 1410 2391
imp 2392 89
imp 2390 2393
imp 1369 1495
imp 2395 89
imp 2385 2396
imp 2397 89
imp 1397 2398
imp 2394 89
imp 2400 89
imp 2399 2401
mp 2400 1370 1370
intro 2403
intro 2404
mp 2402 1370 2405
intro 2406
dne 2407
mp 2392 1370 1370
intro 2409
intro 2410
mp 2394 2408 2411
intro 2412
dne 2413
mp 1410 2414 1370
mp 2386 1370 1370
intro 2416
intro 2417
mp 2388 2415 2418
intro 2419
dne 2420
mp 2375 1370 1370
intro 2422
intro 2423
mp 2384 2421 2424
intro 2425
dne 2426
spec 2374 1 2427
mp 1281 2428 1370
mp 1286 2359 2429
imp 2132 1047
imp 2431 89
imp 2432 89
imp 232 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
= 289 569
imp 2442 89
all 2443
imp 2444 89
= 289 576
imp 2446 89
all 2447
imp 2448 89
= 619 1513
imp 2450 89
all 2451
imp 2452 89
+ 1518 127
= 17 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
imp 2461 89
imp 2362 2462
imp 2463 89
imp 2464 89
imp 232 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 1424 108
imp 2473 2474
imp 1975 2475
imp 2449 2476
= 289 747
imp 2478 89
all 2479
imp 2480 89
= 1976 252
imp 2482 89
all 2483
imp 2484 89
imp 1643 1448
all 2486
all 2487
= 619 1649
imp 2489 89
all 2490
imp 2491 89
+ 1654 127
= 17 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2500 89
imp 2488 2501
imp 2502 89
imp 2503 89
imp 232 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 1538 108
imp 2512 2513
imp 2485 2514
imp 2481 2515
all 2516
= 289 780
imp 2518 89
all 2519
imp 2520 89
+ 576 1
= 2522 112
imp 2523 89
all 2524
imp 2525 89
= 169 1290
imp 2527 89
all 2528
imp 2529 89
imp 2530 1563
all 2531
all 2532
* 1782 5
s 2534
= 619 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 127
= 17 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
imp 2548 89
imp 2533 2549
imp 2550 89
imp 2551 89
imp 232 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 976 1563
all 2561
all 2562
imp 2563 1011
imp 2564 89
imp 2565 89
imp 232 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 108
imp 2560 2575
imp 2526 2576
imp 2521 2577
all 2578
all 2579
= 289 1238
imp 2581 89
all 2582
imp 2583 89
imp 1770 1164
imp 2585 89
imp 2586 89
imp 232 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 976 1699
all 2596
all 2597
imp 2598 1011
imp 2599 89
imp 2600 89
imp 232 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 108
imp 2595 2610
imp 132 2611
imp 2584 2612
all 2613
all 2614
all 2615
spec 1214 252 1370
spec 2616 112 2617
spec 2580 17 2618
spec 2517 1 2619
spec 2477 5 2620
= 289 51
imp 2622 89
all 2623
imp 2624 89
imp 302 302
imp 2625 2626
imp 108 302
imp 298 2628
all 2629
spec 125 51 1370
spec 2630 51 2631
spec 2627 252 2632
spec 293 0 1370
mp 2625 2633 2634
= 289 216
imp 2636 89
all 2637
imp 2638 89
imp 2066 302
imp 2639 2640
spec 2630 216 2631
spec 2641 252 2642
spec 102 51 1370
mp 2639 2643 2644
mp 1410 2645 1370
mp 2445 2635 2646
mp 2445 2621 2647
mp 132 2648 1370
mp 1281 2649 1370
mp 2441 2650 1370
mp 204 2430 2651
mp 2351 1370 2652
intro 2653
gen 2654
mp 2346 2347 2655
intro 2656
dne 2657
intro 2658
mp 1350 1370 2659
imp 797 89
= 722 5
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2666 337
spec 1218 5 1370
spec 2667 17 2668
= 112 193
imp 2670 89
all 2671
spec 395 17 1370
mp 1342 1370 1370
intro 2674
intro 2675
mp 1344 1370 2676
intro 2677
dne 2678
mp 1339 1370 1370
intro 2680
intro 2681
mp 1341 2679 2682
intro 2683
dne 2684
mp 1223 2685 1370
mp 1335 1370 1370
intro 2687
intro 2688
mp 1337 2686 2689
intro 2690
dne 2691
mp 1332 1370 1370
intro 2693
intro 2694
mp 1334 2692 2695
intro 2696
dne 2697
mp 1228 2698 1370
mp 550 1370 1370
intro 2700
intro 2701
mp 1330 2699 2702
intro 2703
dne 2704
mp 550 2673 2705
imp 1462 89
all 2707
imp 2708 89
spec 892 252 1370
spec 2709 1 2710
= 1425 569
imp 2712 89
all 2713
imp 2714 89
spec 181 252 1370
= 113 569
imp 2717 89
all 2718
imp 2719 89
= 1425 112
imp 2721 89
all 2722
imp 2723 89
= 1539 127
imp 2725 89
all 2726
imp 2727 89
imp 692 1543
imp 2728 2729
= 1675 17
imp 2731 89
all 2732
imp 2733 89
imp 108 1679
imp 2734 2735
all 2736
spec 125 620 1370
spec 2737 17 2738
spec 2730 252 2739
mp 2724 2740 1370
imp 108 2112
imp 1743 2742
all 2743
spec 125 17 1370
spec 2744 1 2745
spec 2120 252 2746
= 1282 1150
imp 2748 89
all 2749
imp 2750 89
+ 1155 252
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2751 2757
imp 2758 89
imp 2759 89
imp 1413 2760
imp 2761 89
imp 2762 89
imp 232 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
= 1739 112
imp 2772 89
all 2773
imp 2774 89
= 1425 1513
imp 2776 89
all 2777
imp 2778 89
+ 1518 569
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 2787 89
imp 1510 2788
imp 2789 89
imp 2790 89
imp 232 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 976 1448
all 2800
all 2801
imp 2802 1011
imp 2803 89
imp 2804 89
imp 232 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 692
imp 2799 2814
imp 2775 2815
imp 2481 2816
= 1976 127
imp 2818 89
all 2819
imp 2820 89
imp 1646 2501
imp 2822 89
imp 2823 89
imp 232 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 1145 1563
all 2833
all 2834
imp 2835 1270
imp 2836 89
imp 2837 89
imp 232 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 108
imp 2832 2847
imp 2821 2848
imp 2521 2849
all 2850
imp 2530 1699
all 2852
all 2853
imp 2854 2549
imp 2855 89
imp 2856 89
imp 232 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 2610
imp 2526 2866
imp 2584 2867
all 2868
all 2869
= 289 1290
imp 2871 89
all 2872
imp 2873 89
imp 1866 1164
imp 2875 89
imp 2876 89
imp 232 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 976 1806
all 2886
all 2887
imp 2888 1011
imp 2889 89
imp 2890 89
imp 232 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 108
imp 2885 2900
imp 132 2901
imp 2874 2902
all 2903
all 2904
all 2905
spec 1214 569 1370
spec 2906 112 2907
spec 2870 5 2908
spec 2851 17 2909
spec 2817 1 2910
spec 2627 569 2632
mp 2625 2912 2634
spec 2641 569 2642
mp 2639 2914 2644
mp 1491 2915 1370
mp 2449 2913 2916
mp 2449 2911 2917
= 619 168
imp 2919 89
all 2920
imp 2921 89
= 1282 6
imp 2923 89
all 2924
imp 2925 89
imp 2926 2112
spec 325 112 1370
spec 2927 5 2928
subst 1286 127 6 1370 1370
mp 2922 2929 2930
mp 2118 2918 2931
mp 2771 2932 1370
mp 1320 2933 1370
mp 121 2747 2934
= 168 252
imp 2813 1466
imp 2936 2937
imp 1682 1582
all 2939
all 2940
imp 2941 89
imp 1206 2942
imp 2488 1663
imp 2944 89
imp 2945 89
imp 232 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 1543
all 2955
imp 2943 89
imp 1494 2957
imp 2958 89
imp 2956 2959
imp 1397 1224
imp 2960 89
imp 2962 89
imp 2961 2963
= 127 252
imp 1501 2965
imp 2964 89
imp 1491 2967
imp 2968 89
imp 2966 2969
imp 1494 1235
imp 2971 89
imp 2961 2972
imp 2973 89
imp 1492 2974
imp 2970 89
imp 2976 89
imp 2975 2977
mp 2976 1370 1370
intro 2979
intro 2980
mp 2978 1370 2981
intro 2982
dne 2983
mp 2968 1370 1370
intro 2985
intro 2986
mp 2970 2984 2987
intro 2988
dne 2989
mp 1491 2990 1370
mp 2962 1370 1370
intro 2992
intro 2993
mp 2964 2991 2994
intro 2995
dne 2996
mp 2958 1370 1370
intro 2998
intro 2999
mp 2960 2997 3000
intro 3001
dne 3002
mp 1494 3003 1370
mp 2941 1370 1370
intro 3005
intro 3006
mp 2943 3004 3007
intro 3008
dne 3009
spec 2940 5 3010
spec 2938 1 3011
= 1 252
refl 127
law 3014
subst 3013 127 6 1370 3015
mp 1289 3012 3016
mp 1320 3017 1370
mp 1324 2935 3018
mp 2720 2741 3019
mp 2715 2716 3020
mp 89 1370 3021
intro 3022
gen 3023
mp 1389 2711 3024
intro 3025
dne 3026
mp 89 1370 3027
intro 3028
gen 3029
mp 2672 2706 3030
intro 3031
dne 3032
intro 3033
mp 2661 2669 3034
mp 117 1370 3035
intro 3036
= 1 112
mp 1227 1370 1370
intro 3039
intro 3040
mp 1337 2686 3041
intro 3042
dne 3043
mp 1225 3044 1370
refl 17
law 3046
subst 3038 17 0 3045 3047
spec 97 5 1370
subst 337 0 17 3048 3049
mp 117 1370 3050
intro 3051
mp 1228 3037 3052
intro 3053
dne 3054
intro 3055
mp 1351 2660 3056
intro 3057
intro 3058
intro 3059
intro 3060
gen 3061
gen 3062
gen 3063
gen 3064
gen 3065
mp 1362 2344 3066
intro 3067
imp 204 89
spec 616 1 1370
spec 615 5 3070
mp 3069 3071 1370
mp 186 1370 3072
intro 3073
dne 3074
intro 3075
gen 3076
gen 3077
mp 1219 3068 3078
intro 3079
= 311 5
imp 3081 89
all 3082
imp 3083 89
imp 192 121
imp 3084 3085
spec 900 5 1370
spec 3086 1 3087
imp 1507 1254
all 3089
all 3090
= 1282 1513
imp 3092 89
all 3093
imp 3094 89
+ 1518 252
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 89
imp 3091 3104
imp 3105 89
imp 3106 89
imp 232 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 1281 3084
imp 3115 3116
imp 1975 3117
imp 1643 1306
all 3119
all 3120
imp 3121 2501
imp 3122 89
imp 3123 89
imp 232 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 2373 897
imp 3132 3133
imp 2485 3134
all 3135
imp 2530 1448
all 3137
all 3138
imp 3139 2549
imp 3140 89
imp 3141 89
imp 232 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 2813 897
imp 3150 3151
imp 2526 3152
all 3153
all 3154
imp 2835 1164
imp 3156 89
imp 3157 89
imp 232 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 2574 897
imp 3166 3167
imp 132 3168
all 3169
all 3170
all 3171
spec 1196 127 1370
spec 3172 112 3173
spec 3155 17 3174
spec 3136 5 3175
spec 3118 1 3176
mp 132 3177 1370
mp 1175 3178 1370
mp 1189 3179 1370
mp 897 3088 3180
imp 302 2078
spec 189 0 1370
spec 3182 1 3183
imp 1281 302
imp 1320 302
all 3186
spec 1201 127 1370
mp 1206 3188 1370
spec 3187 17 3189
spec 3185 1 3190
mp 1189 3191 1370
mp 302 3184 3192
subst 2198 1 0 1370 2249
mp 2077 3193 3194
intro 3195
mp 192 3181 3196
intro 3197
intro 3198
intro 3199
intro 3200
gen 3201
gen 3202
gen 3203
gen 3204
gen 3205
mp 1215 3080 3206
intro 3207
imp 972 302
all 3209
imp 1199 3210
all 3211
imp 944 302
all 3213
ind 1199
imp 236 830
all 3216
all 3217
imp 3218 933
imp 3219 89
imp 3220 89
imp 232 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 945
spec 947 5 1370
spec 3230 1 3231
mp 944 3232 1370
subst 2198 1 51 3233 2249
spec 92 51 1370
subst 302 51 1 3234 3235
intro 3236
gen 3237
mp 3214 3215 3238
= 169 1511
imp 3240 89
all 3241
imp 3242 89
imp 3243 992
all 3244
all 3245
s 620
* 3247 5
s 3248
= 722 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 112
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
imp 3262 89
imp 3246 3263
imp 3264 89
imp 3265 89
imp 232 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 1148 1270
imp 3275 89
imp 3276 89
imp 232 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
* 1 127
= 5 3286
imp 3287 89
imp 3285 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3274 3293
imp 850 1080
all 3295
all 3296
imp 3297 961
imp 3298 89
imp 3299 89
imp 232 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
* 1 252
= 5 3309
imp 3310 89
imp 2143 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3308 3316
all 3317
spec 1033 17 1370
spec 3318 5 3319
spec 3294 1 3320
mp 972 3321 1370
mp 1024 1370 1370
intro 3323
intro 3324
mp 1026 1370 3325
intro 3326
dne 3327
subst 2199 5 1023 3328 2314
spec 309 1 1370
spec 308 112 3330
imp 3285 302
spec 3332 1 1370
mp 1022 1370 1370
intro 3334
intro 3335
mp 1026 1370 3336
intro 3337
dne 3338
mp 1022 3333 3339
mp 302 3331 3340
mp 417 3341 1370
subst 302 1023 5 3329 3342
mp 298 1370 3343
intro 3344
gen 3345
mp 1029 3322 3346
intro 3347
dne 3348
intro 3349
gen 3350
intro 3351
gen 3352
mp 3212 3239 3353
intro 3354
gen 3355
mp 1202 3208 3356
intro 3357
* 127 1
= 3359 112
imp 3360 89
all 3361
imp 3362 89
* 252 1
= 3364 5
imp 3365 89
all 3366
imp 3367 89
imp 2362 3104
imp 3369 89
imp 3370 89
imp 232 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
* 569 112
s 3380
+ 3381 1
= 3382 1513
imp 3383 89
all 3384
imp 3385 89
+ 1518 3380
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 89
imp 2362 3395
imp 3396 89
imp 3397 89
imp 232 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
* 576 127
s 3407
+ 3408 1
= 3409 1649
imp 3410 89
all 3411
imp 3412 89
+ 1654 3407
= 17 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3413 3419
imp 3420 89
imp 3421 89
imp 2488 3422
imp 3423 89
imp 3424 89
imp 232 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
* 127 5
= 3434 1
imp 2954 3435
imp 3433 3436
= 722 2535
imp 3438 89
all 3439
imp 3440 89
+ 2540 112
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 3449 89
imp 2533 3450
imp 3451 89
imp 3452 89
imp 232 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 104
imp 2560 3462
all 3463
imp 2598 1047
imp 3465 89
imp 3466 89
imp 232 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 2609 104
imp 3475 3476
all 3477
all 3478
spec 1063 569 1370
spec 3479 127 3480
spec 3464 311 3481
spec 3437 17 3482
imp 568 1448
all 3484
all 3485
* 356 5
s 3487
= 3409 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 3407
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
imp 3501 89
imp 3486 3502
imp 3503 89
imp 3504 89
imp 232 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
+ 1290 576
= 169 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 1448
all 3519
all 3520
* 576 112
s 3522
+ 3523 1
+ 780 252
s 3525
* 3526 5
s 3527
= 3524 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 3522
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
imp 3541 89
imp 3521 3542
imp 3543 89
imp 3544 89
imp 232 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 2813 3553
+ 1432 569
= 169 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 1563
all 3560
all 3561
* 747 112
s 3563
+ 3564 1
+ 1238 127
s 3566
* 3567 5
s 3568
= 3565 3569
imp 3570 89
all 3571
imp 3572 89
* 1 3569
+ 3574 3563
= 17 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3573 3580
imp 3581 89
imp 3582 89
imp 3562 3583
imp 3584 89
imp 3585 89
imp 232 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 1577 3594
all 3595
= 1425 1649
imp 3597 89
all 3598
imp 3599 89
+ 1654 569
= 17 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3600 3606
imp 3607 89
imp 3608 89
imp 3121 3609
imp 3610 89
imp 3611 89
imp 232 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3139 3450
imp 3621 89
imp 3622 89
imp 232 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
+ 1547 569
= 169 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 1699
all 3637
all 3638
+ 1290 127
s 3640
* 3641 5
s 3642
= 1105 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 1103
= 17 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
imp 3656 89
imp 3639 3657
imp 3658 89
imp 3659 89
imp 232 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 1713 3668
all 3669
all 3670
imp 3631 3671
imp 1099 1806
all 3673
all 3674
imp 3675 1123
imp 3676 89
imp 3677 89
imp 232 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 1820 3686
all 3687
all 3688
imp 1577 3689
all 3690
spec 1140 569 1370
spec 3691 252 3692
spec 3672 112 3693
mp 3620 3694 1370
spec 3596 5 3695
spec 3554 1 3696
mp 1320 3697 1370
subst 3513 532 127 1370 3698
mp 3406 3483 3699
mp 3379 3700 1370
= 311 311
= 3359 3434
imp 3703 89
spec 3704 1 1370
refl 311
law 3706
mp 3702 3705 3707
intro 3708
subst 3368 311 17 3701 3709
mp 3363 1370 3710
intro 3711
gen 3712
mp 1389 2711 3713
intro 3714
dne 3715
mp 315 1370 3716
intro 3717
gen 3718
mp 131 1370 3719
intro 3720
dne 3721
intro 3722
intro 3723
intro 3724
gen 3725
gen 3726
gen 3727
gen 3728
gen 3729
mp 1197 3358 3730
intro 3731
+ 747 846
= 169 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 1080
all 3738
all 3739
+ 569 618
s 3741
* 3742 5
s 3743
= 1105 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 1103
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 89
imp 3740 3758
imp 3759 89
imp 3760 89
imp 232 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3308 3769
all 3770
imp 1136 3771
all 3772
imp 236 992
all 3774
all 3775
imp 3776 933
imp 3777 89
imp 3778 89
imp 232 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
+ 576 0
= 169 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 992
all 3793
all 3794
* 127 112
s 3796
+ 3797 1
+ 252 0
s 3799
* 3800 5
s 3801
= 3798 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 3796
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 89
imp 3795 3816
imp 3817 89
imp 3818 89
imp 232 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3787 3827
all 3828
ind 1136
+ 747 0
= 169 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 1080
all 3836
all 3837
+ 569 0
s 3839
* 3840 5
s 3841
= 722 3842
imp 3843 89
all 3844
imp 3845 89
* 1 3842
+ 3847 112
= 17 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3846 3853
imp 3854 89
imp 3855 89
imp 3838 3856
imp 3857 89
imp 3858 89
imp 232 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
= 1 69
= 70 17
imp 236 1080
all 3870
all 3871
imp 3872 933
imp 3873 89
imp 3874 89
imp 232 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 945
spec 947 112 1370
spec 3884 1 3885
mp 3787 3886 1370
subst 2198 1 51 3887 2249
spec 53 5 1370
subst 3869 51 1 3888 3889
refl 59
law 3891
subst 3868 59 5 3890 3892
imp 568 1080
all 3894
all 3895
= 1282 3488
imp 3897 89
all 3898
imp 3899 89
+ 3493 252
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
imp 232 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
+ 17 0
+ 112 0
= 1 3922
add0 17
law 3924
refl 3921
law 3926
subst 3923 3921 17 3925 3927
subst 3920 17 3921 3928 1370
subst 3867 5 59 3893 3929
intro 3930
gen 3931
mp 3829 3830 3932
imp 3243 1254
all 3934
all 3935
imp 3936 3263
imp 3937 89
imp 3938 89
imp 232 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
* 1 569
= 5 3948
imp 3949 89
imp 1424 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3947 3955
imp 850 1306
all 3957
all 3958
imp 3959 961
imp 3960 89
imp 3961 89
imp 232 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
* 1 576
= 5 3971
imp 3972 89
imp 2813 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3970 3978
all 3979
spec 1033 127 1370
spec 3980 5 3981
spec 3956 1 3982
mp 3308 3983 1370
+ 780 1511
= 169 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 1254
all 3990
all 3991
* 569 127
s 3993
+ 3994 1
+ 576 620
s 3996
* 3997 5
s 3998
= 3995 3999
imp 4000 89
all 4001
imp 4002 89
* 1 3999
+ 4004 3993
= 17 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4003 4010
imp 4011 89
imp 4012 89
imp 3992 4013
imp 4014 89
imp 4015 89
imp 232 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
+ 1238 1647
= 169 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 1306
all 4030
all 4031
s 3733
* 4033 5
s 4034
= 722 4035
imp 4036 89
all 4037
imp 4038 89
* 1 4035
+ 4040 112
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4039 4046
imp 4047 89
imp 4048 89
imp 4032 4049
imp 4050 89
imp 4051 89
imp 232 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
* 311 252
* 3434 569
= 4062 1
* 112 3309
* 127 902
= 4065 3359
subst 2199 5 3309 1370 2314
refl 4064
law 4068
subst 4066 3309 5 4067 4069
* 1 854
= 1 4065
= 4065 1
* 1023 252
* 5 127
* 4075 1
* 5 3359
= 4076 4077
spec 86 1 1370
spec 85 112 4079
spec 4078 252 4080
= 4062 3948
= 3359 3286
spec 66 112 1370
spec 4083 1 4084
refl 4061
law 4086
subst 4082 311 1023 4085 4087
= 1 4062
* 3434 1
* 127 59
= 4090 4091
* 252 5
* 4093 1
* 252 59
= 4094 4095
all 4096
spec 86 112 1370
spec 4097 1 4098
spec 4092 252 4099
subst 4089 4061 4064 4100 4087
subst 4073 4061 4074 4088 4101
subst 4073 4074 4071 4081 4102
subst 4072 4064 4071 4103 4069
subst 4063 4074 4071 4081 4088
subst 4063 4071 4064 4104 4105
subst 4063 4064 148 4070 4106
imp 568 1306
all 4108
all 4109
* 3407 780
s 4111
+ 4112 1
= 4113 3488
imp 4114 89
all 4115
imp 4116 89
+ 3493 4111
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4117 4123
imp 4124 89
imp 4125 89
imp 4110 4126
imp 4127 89
imp 4128 89
imp 232 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
s 133
+ 127 168
+ 252 112
s 4140
= 4141 1
+ 17 127
+ 51 4143
+ 252 356
= 1 4145
= 4145 1
+ 51 17
+ 127 4148
+ 51 112
+ 252 4150
= 4151 1
+ 51 133
+ 51 4140
= 4154 289
+ 1 252
= 1739 4156
spec 15 127 1370
spec 4157 17 4158
refl 4153
law 4160
subst 4155 133 4143 4159 4161
+ 252 289
+ 51 1739
= 4163 4164
+ 569 8
+ 5 1976
= 4166 4167
all 4168
spec 34 127 1370
spec 4169 51 4170
spec 4165 17 4171
subst 4152 4153 4144 4162 4172
= 4145 1739
= 356 1
+ 17 51
+ 1 112
= 113 4177
spec 15 17 1370
spec 4178 51 4179
+ 112 51
= 1 4181
= 4181 1
s 3921
s 3922
= 4185 193
refl 4184
law 4187
subst 4186 3921 17 3925 4188
addS 17 0
law 4190
subst 4183 4184 168 4189 4191
refl 4176
law 4193
subst 4182 4176 168 4192 4194
subst 4175 4176 4148 4180 4195
refl 4139
law 4197
subst 4174 168 4148 4196 4198
subst 4147 4149 4144 4173 4199
subst 4146 4139 4144 4200 4198
+ 4143 51
+ 112 252
+ 4203 51
= 4204 1
+ 51 127
+ 17 4206
+ 112 289
+ 51 113
= 4208 4209
+ 127 8
+ 5 128
= 4211 4212
all 4213
spec 34 17 1370
spec 4214 51 4215
spec 4210 127 4216
+ 127 51
+ 17 4218
+ 252 51
+ 112 4220
= 4221 113
spec 4157 51 4158
refl 4219
law 4224
subst 4222 4218 4206 4223 4225
+ 4203 1
+ 112 1739
= 4227 4228
+ 127 5
+ 4230 1
= 4231 4211
all 4232
spec 23 17 1370
spec 4233 127 4234
spec 4229 51 4235
subst 4205 4219 4207 4226 4236
subst 4205 4207 4144 4217 4237
s 4143
= 1 4204
+ 4143 0
s 4241
+ 4203 0
s 4243
= 4244 193
add0 4143
law 4246
refl 4242
law 4248
subst 4245 4241 4143 4247 4249
addS 4143 0
law 4251
subst 4205 4242 4239 4250 4252
refl 4202
law 4254
subst 4240 4202 4239 4253 4255
= 4141 193
refl 4138
law 4258
subst 4257 133 4143 4159 4259
subst 4142 4239 4202 4256 4260
subst 4142 4202 4144 4238 4261
subst 4142 4144 4139 4201 4262
+ 780 576
= 169 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 1254
all 4269
all 4270
+ 576 252
s 4272
* 4273 5
s 4274
= 3382 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 3380
= 17 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
imp 4288 89
imp 4271 4289
imp 4290 89
imp 4291 89
imp 232 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
+ 1238 747
= 169 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 1306
all 4306
all 4307
s 1095
* 4309 5
s 4310
= 722 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 112
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
imp 4324 89
imp 4308 4325
imp 4326 89
imp 4327 89
imp 232 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
s 4301
= 169 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 1306
all 4342
all 4343
* 112 780
s 4345
+ 4346 1
s 4309
* 4348 5
s 4349
= 4347 4350
imp 4351 89
all 4352
imp 4353 89
* 1 4350
+ 4355 4345
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4354 4361
imp 4362 89
imp 4363 89
imp 4344 4364
imp 4365 89
imp 4366 89
imp 232 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4336 4375
imp 850 1448
all 4377
all 4378
* 112 1238
s 4380
+ 4381 1
= 4382 859
imp 4383 89
all 4384
imp 4385 89
+ 864 4380
= 17 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4386 4392
imp 4393 89
imp 4394 89
imp 4379 4395
imp 4396 89
imp 4397 89
imp 232 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 1462 4406
all 4407
spec 887 252 1370
spec 4408 133 4409
spec 4376 311 4410
= 3524 4311
imp 4412 89
all 4413
imp 4414 89
+ 4316 3522
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4415 4421
imp 4422 89
imp 4423 89
imp 4308 4424
imp 4425 89
imp 4426 89
imp 232 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 1424 4435
spec 4436 1 1370
mp 2143 4437 1370
mp 4300 4411 4438
subst 4137 4138 4139 4263 4439
subst 4060 4061 148 4107 4440
intro 4441
mp 3310 1370 1370
intro 4443
intro 4444
mp 3312 1370 4445
intro 4446
dne 4447
mp 3310 4442 4448
intro 4449
mp 2143 1370 1370
intro 4451
intro 4452
mp 3312 1370 4453
intro 4454
dne 4455
mp 2143 4450 4456
intro 4457
mp 3313 4458 1370
mp 4024 1370 4459
intro 4460
gen 4461
mp 3315 3984 4462
intro 4463
dne 4464
intro 4465
gen 4466
intro 4467
gen 4468
mp 3773 3933 4469
intro 4470
gen 4471
gen 4472
gen 4473
mp 1141 3732 4474
intro 4475
= 619 3249
imp 4477 89
all 4478
imp 4479 89
+ 3254 127
= 17 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
imp 4488 89
imp 3246 4489
imp 4490 89
imp 4491 89
imp 232 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 3274 104
imp 4500 4501
all 4502
all 4503
imp 1062 4504
all 4505
= 619 219
imp 4507 89
all 4508
imp 4509 89
+ 224 127
= 17 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4510 4516
imp 4517 89
imp 4518 89
imp 3218 4519
imp 4520 89
imp 4521 89
imp 232 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 3229 104
imp 4530 4531
all 4532
all 4533
ind 1062
imp 3787 945
spec 947 17 1370
spec 4536 1 4537
mp 3229 4538 1370
subst 2198 1 51 4539 2249
spec 4536 5 4537
mp 4530 4541 1370
subst 2125 51 1 4540 4542
intro 4543
intro 4544
gen 4545
gen 4546
mp 4534 4535 4547
= 17 3286
imp 4549 89
imp 3285 4550
imp 4551 89
imp 4552 89
all 4553
= 169 1647
imp 4555 89
all 4556
imp 4557 89
imp 4558 1080
all 4559
all 4560
s 846
* 4562 5
s 4563
= 722 4564
imp 4565 89
all 4566
imp 4567 89
* 1 4564
+ 4569 112
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4568 4575
imp 4576 89
imp 4577 89
imp 4561 4578
imp 4579 89
imp 4580 89
imp 232 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 3091 1527
imp 4590 89
imp 4591 89
imp 232 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 3311
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4589 4605
imp 850 1254
all 4607
all 4608
imp 4609 961
imp 4610 89
imp 4611 89
imp 232 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 1616 3950
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4620 4625
all 4626
spec 1033 112 1370
spec 4627 17 4628
spec 4606 5 4629
mp 4500 4630 1370
= 17 3309
imp 4632 89
imp 4600 4633
imp 4634 89
imp 4635 89
all 4636
= 619 4564
imp 4638 89
all 4639
imp 4640 89
+ 4569 127
= 17 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4641 4647
imp 4648 89
imp 4649 89
imp 4561 4650
imp 4651 89
imp 4652 89
imp 232 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
= 169 1782
imp 4662 89
all 4663
imp 4664 89
imp 4665 1254
all 4666
all 4667
s 1511
* 4669 5
s 4670
= 722 4671
imp 4672 89
all 4673
imp 4674 89
* 1 4671
+ 4676 112
= 17 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4675 4682
imp 4683 89
imp 4684 89
imp 4668 4685
imp 4686 89
imp 4687 89
imp 232 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 3121 1663
imp 4697 89
imp 4698 89
imp 232 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 3950
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4696 4712
spec 3980 112 3981
spec 4713 5 4714
mp 4661 4715 1370
= 112 17
= 127 1
* 17 569
= 4719 1
mp 4632 1370 1370
intro 4721
intro 4722
mp 4634 1370 4723
intro 4724
dne 4725
subst 3038 17 3309 4726 3047
= 4719 3948
imp 3091 2462
imp 4729 89
imp 4730 89
imp 232 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
= 1282 1649
imp 4740 89
all 4741
imp 4742 89
+ 1654 252
= 17 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 4751 89
imp 3121 4752
imp 4753 89
imp 4754 89
imp 232 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4707 2125
imp 4763 4764
imp 3631 104
imp 3150 4766
all 4767
spec 4768 5 1370
spec 4765 1 4769
= 112 253
imp 4771 89
imp 4739 4772
mp 4739 1370 1370
intro 4774
intro 4775
mp 4773 1370 4776
intro 4777
dne 4778
mp 4739 4770 4779
mp 4600 1370 1370
intro 4781
intro 4782
mp 4634 1370 4783
intro 4784
dne 4785
mp 4600 4780 4786
refl 253
law 4788
subst 4728 5 1 4787 4789
subst 4720 3309 17 4727 4790
mp 4771 1370 1370
intro 4792
intro 4793
mp 4773 1370 4794
intro 4795
dne 4796
subst 4718 253 17 4791 4797
mp 4717 1370 4798
intro 4799
gen 4800
mp 4637 4716 4801
intro 4802
dne 4803
mp 37 1370 4804
intro 4805
gen 4806
mp 4554 4631 4807
intro 4808
dne 4809
intro 4810
intro 4811
gen 4812
gen 4813
intro 4814
gen 4815
mp 4506 4548 4816
gen 4817
mp 1064 4476 4818
intro 4819
imp 4554 89
= 112 3309
imp 4822 89
imp 4600 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
* 620 17
s 4829
= 7 4830
imp 4831 89
all 4832
imp 4833 89
* 1 4830
+ 4835 5
= 112 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4834 4841
imp 4842 89
imp 4843 89
all 4844
= 252 244
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 242 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
all 4855
spec 393 5 1370
spec 4856 1 4857
spec 391 112 4858
= 127 3948
imp 4860 89
imp 4707 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
spec 4864 1 1370
= 127 225
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 223 4872
imp 4873 89
= 569 244
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 242 4879
imp 4880 89
= 569 1072
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 1071 4886
imp 4887 89
imp 4881 4888
imp 1145 4889
all 4890
all 4891
= 169 1150
imp 4893 89
all 4894
imp 4895 89
+ 1155 17
= 127 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4896 4902
imp 4903 89
imp 4904 89
imp 4892 4905
imp 4906 89
imp 4907 89
imp 4874 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
spec 4598 17 1370
* 51 17
s 4915
= 217 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 51
= 112 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
* 256 127
s 4930
= 979 4931
imp 4932 89
all 4933
imp 4934 89
* 1 4931
+ 4936 977
= 252 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4935 4942
imp 4943 89
imp 804 4944
imp 976 4945
all 4946
all 4947
imp 4948 4844
imp 4949 89
imp 4950 89
imp 4929 4951
imp 4952 89
spec 4911 5 1370
mp 4929 1370 1370
= 722 1647
imp 4956 89
all 4957
imp 4958 89
= 7 441
imp 4960 89
all 4961
imp 4962 89
* 1 441
+ 4964 5
= 569 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
s 356
* 4973 252
s 4974
= 1067 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 1065
= 569 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
imp 4972 4988
imp 4959 4989
* 256 569
s 4991
= 1241 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 1239
= 576 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
imp 585 5005
imp 4665 5006
all 5007
spec 5008 5 1370
spec 4990 1 5009
= 2522 1511
imp 5011 89
all 5012
imp 5013 89
= 722 747
imp 5015 89
all 5016
imp 5017 89
+ 747 1
= 5019 5
imp 5020 89
all 5021
imp 5022 89
imp 5023 2665
imp 5018 5024
= 619 17
imp 5026 89
all 5027
imp 5028 89
imp 108 1349
imp 5029 5030
all 5031
spec 125 6 1370
spec 5032 569 5033
spec 5025 846 5034
mp 976 5035 1370
spec 102 569 1370
mp 5014 5036 5037
mp 3243 5010 5038
mp 804 5039 1370
intro 5040
intro 5041
gen 5042
gen 5043
mp 4948 1370 5044
mp 4843 5045 1370
intro 5046
mp 4950 4955 5047
intro 5048
mp 4953 4954 5049
intro 5050
mp 4913 4914 5051
intro 5052
mp 4600 1370 5053
* 3247 17
s 5055
= 904 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 902
= 112 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
= 619 5056
imp 5070 89
all 5071
imp 5072 89
+ 5061 127
= 112 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
* 4562 112
s 5082
= 1282 5083
imp 5084 89
all 5085
imp 5086 89
* 1 5083
+ 5088 252
= 127 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5087 5094
imp 5095 89
= 7 5083
imp 5097 89
all 5098
imp 5099 89
+ 5088 5
= 127 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5100 5106
imp 5107 89
imp 5108 4718
imp 5096 5109
* 4669 127
s 5111
= 169 5112
imp 5113 89
all 5114
imp 5115 89
* 1 5112
+ 5117 17
= 252 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5116 5123
imp 5124 89
= 7 5112
imp 5126 89
all 5127
imp 5128 89
+ 5117 5
= 252 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 5129 5135
imp 5136 89
imp 5137 104
imp 5125 5138
all 5139
= 169 441
imp 5141 89
all 5142
imp 5143 89
+ 4964 17
= 569 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5144 5150
imp 5151 89
imp 4972 104
imp 5152 5153
all 5154
all 5155
= 576 519
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 517 5161
imp 5162 89
= 576 674
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 673 5168
imp 5169 89
imp 5170 104
imp 5163 5171
all 5172
all 5173
all 5174
spec 687 17 1370
spec 5175 5 5176
spec 5156 618 5177
spec 5140 112 5178
spec 5110 3309 5179
mp 5081 5180 1370
= 1282 620
imp 5182 89
all 5183
imp 5184 89
= 1425 846
imp 5186 89
all 5187
imp 5188 89
* 846 112
s 5190
= 7 5191
imp 5192 89
all 5193
imp 5194 89
* 1 5191
+ 5196 5
= 127 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5195 5202
imp 5203 89
= 817 5083
imp 5205 89
all 5206
imp 5207 89
+ 5088 815
= 127 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5208 5214
imp 5215 89
imp 5204 5216
imp 5189 5217
imp 3243 4945
all 5219
spec 5220 127 1370
spec 5218 1 5221
spec 92 618 1370
mp 5185 5222 5223
mp 4843 5224 1370
mp 5069 5181 5225
mp 4822 5054 5226
intro 5227
mp 4825 4867 5228
intro 5229
mp 4866 1370 5230
intro 5231
gen 5232
mp 4845 4859 5233
intro 5234
dne 5235
intro 5236
mp 960 1370 1370
intro 5238
intro 5239
mp 962 1370 5240
intro 5241
dne 5242
mp 960 5237 5243
intro 5244
mp 853 1370 1370
intro 5246
intro 5247
mp 962 1370 5248
intro 5249
dne 5250
mp 853 5245 5251
intro 5252
mp 963 1370 1370
intro 5254
intro 5255
mp 965 1370 5256
intro 5257
dne 5258
mp 963 5253 5259
intro 5260
mp 232 1370 1370
intro 5262
intro 5263
mp 965 1370 5264
intro 5265
dne 5266
mp 232 5261 5267
intro 5268
mp 966 5269 1370
mp 4828 1370 5270
intro 5271
gen 5272
mp 968 1370 5273
intro 5274
dne 5275
mp 4821 1370 5276
intro 5277
gen 5278
mp 971 1370 5279
intro 5280
dne 5281
intro 5282
gen 5283
gen 5284
gen 5285
mp 1034 4820 5286
intro 5287
= 619 4916
imp 5289 89
all 5290
imp 5291 89
+ 4921 127
= 112 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5292 5298
imp 5299 89
= 7 4916
imp 5301 89
all 5302
imp 5303 89
+ 4921 5
= 112 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
imp 5312 2194
imp 5300 5313
* 51 112
s 5315
= 169 5316
imp 5317 89
all 5318
imp 5319 89
* 1 5316
+ 5321 17
= 127 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5320 5327
imp 5328 89
= 7 5316
imp 5330 89
all 5331
imp 5332 89
+ 5321 5
= 127 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5333 5339
imp 5340 89
imp 5341 104
imp 5329 5342
all 5343
= 569 519
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 517 5349
imp 5350 89
= 569 674
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 673 5356
imp 5357 89
imp 5358 104
imp 5351 5359
all 5360
all 5361
all 5362
spec 687 5 1370
spec 5363 1 5364
spec 685 0 5365
spec 5344 17 5366
spec 5314 51 5367
mp 932 5368 1370
mp 232 5369 1370
intro 5370
mp 932 1370 1370
intro 5372
intro 5373
mp 934 1370 5374
intro 5375
dne 5376
mp 932 5371 5377
intro 5378
mp 920 1370 1370
intro 5380
intro 5381
mp 934 1370 5382
intro 5383
dne 5384
mp 920 5379 5385
intro 5386
mp 935 1370 1370
intro 5388
intro 5389
mp 937 1370 5390
intro 5391
dne 5392
mp 935 5387 5393
intro 5394
mp 937 1370 5264
intro 5396
dne 5397
mp 232 5395 5398
intro 5399
mp 938 5400 1370
mp 1229 1370 5401
intro 5402
gen 5403
mp 940 1370 5404
intro 5405
dne 5406
mp 2014 1370 5407
intro 5408
gen 5409
mp 943 1370 5410
intro 5411
dne 5412
intro 5413
gen 5414
gen 5415
mp 948 5288 5416
intro 5417
+ 148 1
= 5419 17
imp 5420 89
all 5421
imp 5422 89
= 113 148
imp 5424 89
all 5425
imp 5426 89
= 128 146
imp 5428 89
all 5429
imp 5430 89
= 147 5
imp 5432 89
all 5433
imp 5434 89
imp 5435 692
imp 5431 5436
spec 2744 70 2745
spec 5437 5 5438
= 128 3434
imp 5440 89
all 5441
imp 5442 89
imp 302 5443
spec 332 17 1370
spec 5444 1 5445
spec 2080 1 2081
mp 97 5447 2316
subst 191 0 1 1370 2086
mp 191 1370 5449
intro 5450
mp 2078 5448 5451
mp 302 5446 5452
mp 5427 5439 5453
= 148 1
imp 5455 5435
spec 110 70 1370
spec 5456 5 5457
mp 894 5458 1370
mp 5423 5454 5459
intro 5460
* 17 0
mul0 17
law 5463
= 148 311
refl 70
law 5466
subst 5465 1 0 1370 5467
subst 5455 5462 0 5464 5468
= 1 148
subst 5470 70 5 1370 5467
subst 2125 70 0 5469 5471
mp 2003 1370 5472
intro 5473
mp 192 5461 5474
mp 117 1370 5475
intro 5476
gen 5477
mp 896 1370 5478
intro 5479
dne 5480
intro 5481
intro 5482
gen 5483
gen 5484
mp 901 5418 5485
intro 5486
imp 972 89
all 5488
imp 5489 89
imp 891 5490
all 5491
imp 944 89
all 5493
imp 5494 89
ind 891
spec 5493 51 1370
spec 287 1 1370
mp 287 5497 5498
intro 5499
mp 5495 5496 5500
imp 3274 89
all 5502
imp 5503 89
* 1 17
spec 5502 5505 1370
* 112 569
s 5507
+ 5508 1
= 5509 3249
imp 5510 89
all 5511
imp 5512 89
+ 3254 5507
= 17 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
imp 5521 89
imp 3246 5522
imp 5523 89
imp 5524 89
imp 232 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 1022 5533
* 112 576
s 5535
+ 5536 1
= 5537 859
imp 5538 89
all 5539
imp 5540 89
+ 864 5535
= 17 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5541 5547
imp 5548 89
imp 5549 89
imp 3297 5550
imp 5551 89
imp 5552 89
imp 232 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 1094 5561
all 5562
spec 887 17 1370
spec 5563 5 5564
spec 5534 1 5565
mp 845 5566 1370
mp 884 5506 5567
intro 5568
mp 5504 1370 5569
intro 5570
gen 5571
mp 890 1370 5572
intro 5573
dne 5574
intro 5575
gen 5576
mp 5492 5501 5577
gen 5578
mp 893 5487 5579
intro 5580
* 127 569
s 5582
+ 5583 1
= 5584 3249
imp 5585 89
all 5586
imp 5587 89
+ 3254 5582
= 17 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 5596 89
imp 3246 5597
imp 5598 89
imp 5599 89
imp 232 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
* 252 576
s 5609
+ 5610 1
= 5611 4564
imp 5612 89
all 5613
imp 5614 89
+ 4569 5609
= 17 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5615 5621
imp 5622 89
imp 5623 89
imp 4561 5624
imp 5625 89
imp 5626 89
imp 232 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
= 7 438
imp 5636 89
all 5637
imp 5638 89
* 1 438
+ 5640 5
= 569 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
imp 5648 251
imp 4558 5649
all 5650
all 5651
imp 5652 89
imp 5623 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 585 251
imp 4665 5661
all 5662
all 5663
imp 5664 89
imp 4684 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
* 17 127
= 780 749
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 746 5679
imp 5680 89
imp 5681 251
imp 740 5682
all 5683
all 5684
imp 5685 89
imp 736 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
all 5694
all 5695
spec 772 5 1370
spec 5696 1 5697
spec 770 356 5698
spec 5673 5674 5699
* 569 747
s 5701
+ 5702 1
= 5703 4671
imp 5704 89
all 5705
imp 5706 89
+ 4676 5701
= 17 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 89
imp 4668 5716
imp 5717 89
imp 5718 89
imp 232 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
s 1238
= 169 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 1306
all 5733
all 5734
* 576 780
s 5736
+ 5737 1
s 1647
* 5739 5
s 5740
= 5738 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 5736
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5754 89
imp 5735 5755
imp 5756 89
imp 5757 89
imp 232 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
= 112 225
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 223 5771
imp 5772 89
= 252 1246
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 1245 5778
imp 5779 89
imp 4852 5780
imp 4665 5781
all 5782
all 5783
= 112 5708
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5707 5789
imp 5790 89
imp 5791 89
imp 5784 5792
imp 5793 89
imp 5794 89
imp 5773 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
spec 5764 5 1370
spec 5798 1 1370
= 217 5316
imp 5803 89
all 5804
imp 5805 89
+ 5321 51
= 127 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5806 5812
imp 5813 89
= 289 846
imp 5815 89
all 5816
imp 5817 89
= 289 1511
imp 5819 89
all 5820
imp 5821 89
* 51 127
s 5823
= 7 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 5
= 252 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 5837 5312
imp 5822 5838
spec 5651 0 1370
spec 5839 51 5840
spec 293 252 1370
mp 5818 5841 5842
mp 5814 5843 1370
mp 232 1370 5844
= 5 576
imp 5846 89
* 256 252
s 5848
= 1067 5849
imp 5850 89
all 5851
imp 5852 89
* 1 5849
+ 5854 1065
= 569 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
+ 256 1
= 5863 1647
imp 5864 89
all 5865
imp 5866 89
+ 4973 1
= 5868 1782
imp 5869 89
all 5870
imp 5871 89
* 4973 569
s 5873
= 7 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 5
= 576 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
* 4973 127
s 5888
= 7 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 5
= 252 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
imp 5887 5902
imp 5872 5903
* 1 747
imp 756 5648
imp 5732 5906
all 5907
spec 5908 6 1370
spec 5904 5905 5909
= 5868 6
imp 5911 89
all 5912
imp 5913 89
imp 2665 5914
spec 175 6 1370
spec 5915 576 5916
mp 1145 5917 1370
mp 5867 5910 5918
= 722 780
imp 5920 89
all 5921
imp 5922 89
* 356 569
s 5924
= 7 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 5
= 576 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
= 1241 5874
imp 5939 89
all 5940
imp 5941 89
+ 5879 1239
= 576 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
imp 5938 5950
imp 5923 5951
* 256 576
s 5953
= 1293 5954
imp 5955 89
all 5956
imp 5957 89
* 1 5954
+ 5959 1291
= 747 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5958 5965
imp 5966 89
imp 756 5967
imp 1643 5968
all 5969
spec 5970 5 1370
spec 5952 1 5971
mp 1145 5972 1370
all 5908
s 1290
= 169 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 790
all 5980
all 5981
= 722 1782
imp 5983 89
all 5984
imp 5985 89
imp 681 5938
imp 5986 5987
imp 5982 5988
s 1432
= 169 5990
imp 5991 89
all 5992
imp 5993 89
* 168 780
s 5995
= 7 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 5
= 1238 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
imp 6009 756
imp 5994 6010
all 6011
all 6012
imp 5648 756
imp 5732 6014
imp 6013 6015
all 6016
* 168 1238
s 6018
= 7 6019
imp 6020 89
all 6021
imp 6022 89
* 1 6019
+ 6024 5
= 1290 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6023 6030
imp 6031 89
imp 6032 789
imp 568 6033
all 6034
all 6035
imp 585 789
imp 797 6037
imp 6036 6038
all 6039
all 6040
* 168 1290
s 6042
= 7 6043
imp 6044 89
all 6045
imp 6046 89
* 1 6043
+ 6048 5
= 1432 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6047 6054
imp 6055 89
= 1238 578
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 575 6061
imp 6062 89
imp 6056 6063
imp 568 6064
all 6065
all 6066
= 747 700
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 698 6072
imp 6073 89
imp 6074 6009
imp 797 6075
imp 6067 6076
all 6077
all 6078
all 6079
* 168 1432
s 6081
= 7 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 5
= 1547 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
imp 6095 585
imp 568 6096
all 6097
all 6098
imp 804 6032
imp 797 6100
imp 6099 6101
all 6102
all 6103
all 6104
all 6105
= 1683 782
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 779 6111
imp 6112 89
imp 6113 585
imp 568 6114
all 6115
all 6116
= 1432 578
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 575 6122
imp 6123 89
imp 804 6124
imp 797 6125
imp 6117 6126
all 6127
all 6128
all 6129
all 6130
all 6131
spec 813 252 1370
spec 6132 127 6133
spec 6106 112 6134
spec 6080 17 6135
spec 6041 1511 6136
spec 6017 5 6137
spec 5989 1 6138
mp 5974 6139 1370
mp 4558 6140 1370
mp 251 6141 1370
mp 5648 5973 6142
mp 5862 5919 6143
intro 6144
= 25 747
imp 6146 89
all 6147
imp 6148 89
imp 2125 89
imp 6150 2665
imp 121 6151
spec 210 5 1370
spec 6152 576 6153
= 722 6
imp 6155 89
all 6156
imp 6157 89
imp 6158 121
spec 325 5 1370
spec 6159 576 6160
mp 4558 6161 1370
mp 6149 6154 6162
mp 5847 6163 1370
mp 1145 6145 6164
mp 1079 1370 6165
intro 6166
* 17 1238
s 6168
+ 6169 1
s 6
* 6171 127
s 6172
= 6170 6173
imp 6174 89
all 6175
imp 6176 89
* 1 6173
+ 6178 6168
= 252 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
subst 2199 5 576 1370 2314
s 1782
* 6188 127
s 6189
= 1241 6190
imp 6191 89
all 6192
imp 6193 89
* 1 6190
+ 6195 1239
= 252 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6194 6201
imp 6202 89
* 1647 112
s 6204
= 7 6205
imp 6206 89
all 6207
imp 6208 89
* 1 6205
+ 6210 5
= 127 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6209 6216
imp 6217 89
= 1539 6205
imp 6219 89
all 6220
imp 6221 89
+ 6210 576
= 127 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6222 6228
imp 6229 89
* 1782 127
s 6231
= 1675 6232
imp 6233 89
all 6234
imp 6235 89
* 1 6232
+ 6237 747
= 252 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6236 6243
imp 6244 89
= 7 6232
imp 6246 89
all 6247
imp 6248 89
+ 6237 5
= 252 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6249 6255
imp 6256 89
= 576 1
imp 6257 6258
imp 6245 6259
* 5728 252
s 6261
= 169 6262
imp 6263 89
all 6264
imp 6265 89
* 1 6262
+ 6267 17
= 569 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6266 6273
imp 6274 89
= 7 6262
imp 6276 89
all 6277
imp 6278 89
+ 6267 5
= 569 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6279 6285
imp 6286 89
imp 6287 104
imp 6275 6288
all 6289
= 169 5925
imp 6291 89
all 6292
imp 6293 89
+ 5930 17
= 576 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6294 6300
imp 6301 89
imp 5938 104
imp 6302 6303
all 6304
all 6305
= 747 519
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 517 6311
imp 6312 89
= 747 674
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 673 6318
imp 6319 89
imp 6320 104
imp 6313 6321
all 6322
all 6323
all 6324
spec 687 112 1370
spec 6325 17 6326
spec 6306 576 6327
spec 6290 569 6328
spec 6260 1 6329
* 1647 252
s 6331
= 1539 6332
imp 6333 89
all 6334
imp 6335 89
* 1 6332
+ 6337 576
= 569 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6336 6343
imp 6344 89
= 1675 1647
imp 6346 89
all 6347
imp 6348 89
= 1783 1782
imp 6350 89
all 6351
imp 6352 89
* 1782 569
s 6354
= 7 6355
imp 6356 89
all 6357
imp 6358 89
* 1 6355
+ 6360 5
= 576 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
imp 6368 6257
imp 6353 6369
spec 5908 576 1370
spec 6370 569 6371
spec 92 1511 1370
mp 6349 6372 6373
mp 6345 6374 1370
mp 6230 6330 6375
= 169 482
imp 6377 89
all 6378
imp 6379 89
* 1 482
+ 6381 17
= 252 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6380 6387
imp 6388 89
subst 6389 5 576 1370 1370
mp 6218 6376 6390
subst 6203 569 1 6391 1370
subst 6186 576 5 6187 6392
mp 1079 1370 6393
intro 6394
mp 5847 6167 6395
intro 6396
dne 6397
intro 6398
intro 6399
gen 6400
gen 6401
mp 4561 1370 6402
mp 5623 6403 1370
intro 6404
mp 5626 5845 6405
intro 6406
mp 5629 5802 6407
intro 6408
mp 5800 5801 6409
intro 6410
intro 6411
mp 5652 1370 1370
intro 6413
intro 6414
mp 5654 1370 6415
intro 6416
dne 6417
mp 5652 6412 6418
intro 6419
mp 5623 1370 1370
intro 6421
intro 6422
mp 5654 1370 6423
intro 6424
dne 6425
mp 5623 6420 6426
intro 6427
mp 5655 6428 1370
mp 5766 1370 6429
intro 6430
gen 6431
mp 5657 1370 6432
intro 6433
dne 6434
mp 5727 1370 6435
intro 6436
gen 6437
mp 5660 5700 6438
intro 6439
dne 6440
intro 6441
mp 736 1370 1370
intro 6443
intro 6444
mp 835 1370 6445
intro 6446
dne 6447
mp 736 6442 6448
intro 6449
mp 833 1370 1370
intro 6451
intro 6452
mp 835 1370 6453
intro 6454
dne 6455
mp 833 6450 6456
intro 6457
mp 836 1370 1370
intro 6459
intro 6460
mp 838 1370 6461
intro 6462
dne 6463
mp 836 6458 6464
intro 6465
mp 838 1370 5264
intro 6467
dne 6468
mp 232 6466 6469
intro 6470
mp 839 6471 1370
mp 5635 1370 6472
intro 6473
gen 6474
mp 841 1370 6475
intro 6476
dne 6477
mp 5608 1370 6478
intro 6479
gen 6480
mp 844 1370 6481
intro 6482
dne 6483
intro 6484
gen 6485
gen 6486
gen 6487
mp 888 5581 6488
intro 6489
* 356 576
s 6491
= 7 6492
imp 6493 89
all 6494
imp 6495 89
* 1 6492
+ 6497 5
= 747 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6496 6503
imp 6504 89
imp 6505 89
all 6506
imp 789 89
all 6508
imp 6509 89
= 1238 244
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 242 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
all 6520
spec 393 569 1370
spec 6521 252 6522
spec 6510 5 6523
= 169 6492
imp 6525 89
all 6526
imp 6527 89
+ 6497 17
= 747 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6528 6534
imp 6535 89
* 618 747
s 6537
= 7 6538
imp 6539 89
all 6540
imp 6541 89
* 1 6538
+ 6543 5
= 780 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6542 6549
imp 6550 89
* 618 569
s 6552
= 169 6553
imp 6554 89
all 6555
imp 6556 89
* 1 6553
+ 6558 17
= 576 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 6557 6564
imp 6565 89
= 7 6553
imp 6567 89
all 6568
imp 6569 89
+ 6558 5
= 576 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 6578 104
imp 6566 6579
* 620 576
s 6581
= 169 6582
imp 6583 89
all 6584
imp 6585 89
* 1 6582
+ 6587 17
= 747 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 6586 6593
imp 6594 89
= 7 6582
imp 6596 89
all 6597
imp 6598 89
+ 6587 5
= 747 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6599 6605
imp 6606 89
imp 6607 104
imp 6595 6608
all 6609
* 356 747
s 6611
= 169 6612
imp 6613 89
all 6614
imp 6615 89
* 1 6612
+ 6617 17
= 780 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6616 6623
imp 6624 89
= 7 6612
imp 6626 89
all 6627
imp 6628 89
+ 6617 5
= 780 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
imp 6637 104
imp 6625 6638
all 6639
all 6640
= 1238 519
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 517 6646
imp 6647 89
= 1238 674
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 673 6653
imp 6654 89
imp 6655 104
imp 6648 6656
all 6657
all 6658
all 6659
spec 687 252 1370
spec 6660 127 6661
spec 6641 17 6662
spec 6610 1 6663
spec 6580 5 6664
= 722 127
imp 6666 89
all 6667
imp 6668 89
= 619 252
imp 6670 89
all 6671
imp 6672 89
imp 6551 6578
imp 6673 6674
imp 740 6010
all 6676
spec 6677 17 1370
spec 6675 1 6678
mp 6669 6679 1370
mp 6505 6680 1370
mp 4972 6665 6681
mp 5152 6682 1370
subst 6551 1 5 6683 1370
mp 6536 1370 6684
intro 6685
gen 6686
mp 6507 6524 6687
intro 6688
dne 6689
intro 6690
intro 6691
intro 6692
gen 6693
gen 6694
gen 6695
gen 6696
gen 6697
gen 6698
gen 6699
mp 814 6490 6700
intro 6701
imp 421 341
imp 302 6703
all 6704
+ 252 17
+ 6706 1
= 6707 5
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6705 6712
imp 6713 89
imp 6714 89
imp 302 6715
imp 6716 89
imp 6717 89
all 6718
+ 569 112
+ 6720 1
= 6721 5
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 344 6726
imp 6727 89
imp 6728 89
imp 302 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
spec 354 113 1370
spec 6734 5 6735
imp 789 251
imp 976 6737
all 6738
all 6739
imp 6740 89
imp 1046 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 756 707
imp 740 6750
all 6751
all 6752
imp 6753 89
all 6754
imp 2209 341
imp 302 6756
all 6757
imp 789 707
imp 976 6759
all 6760
all 6761
imp 6762 89
all 6763
imp 6764 89
imp 1980 6765
imp 6758 6766
imp 302 6767
= 2522 5
imp 6769 89
all 6770
imp 6771 89
imp 6009 707
imp 568 6773
all 6774
all 6775
imp 6776 89
all 6777
imp 6778 89
imp 6772 6779
imp 344 6780
imp 302 6781
all 6782
= 1290 578
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 575 6788
imp 6789 89
imp 6790 707
imp 568 6791
all 6792
all 6793
imp 6794 89
all 6795
imp 6796 89
imp 5023 6797
imp 344 6798
imp 302 6799
all 6800
all 6801
spec 720 127 1370
spec 6802 112 6803
spec 6783 17 6804
spec 6768 1 6805
mp 302 6806 1370
mp 6705 6807 1370
= 1739 6706
imp 6809 89
all 6810
imp 6811 89
= 1976 6720
imp 6813 89
all 6814
imp 6815 89
imp 6725 1980
imp 6816 6817
= 2522 17
imp 6819 89
all 6820
imp 6821 89
imp 108 6772
imp 6822 6823
all 6824
spec 125 127 1370
spec 6825 4230 6826
spec 6818 1 6827
= 4230 4230
spec 6810 5 1370
refl 4230
law 6831
mp 6829 6830 6832
intro 6833
mp 6812 6828 6834
mp 6711 6835 1370
mp 2112 6808 6836
imp 6009 251
imp 1145 6838
all 6839
all 6840
imp 6841 89
imp 2759 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
* 620 112
s 6851
= 619 6852
imp 6853 89
all 6854
imp 6855 89
* 1 6852
+ 6857 127
= 5 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6856 6863
imp 6864 89
= 127 5641
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 5639 6870
imp 6871 89
= 112 5641
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 5639 6877
imp 6878 89
imp 6872 6879
imp 976 6880
all 6881
all 6882
imp 6883 89
imp 6865 6884
imp 6885 89
imp 6886 89
all 6887
imp 2209 473
imp 302 6889
all 6890
imp 1324 554
imp 302 6892
all 6893
* 846 127
s 6895
= 169 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 17
= 5 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
= 252 578
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 575 6914
imp 6915 89
imp 6916 592
imp 1145 6917
all 6918
all 6919
imp 6920 89
imp 6909 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 337 6926
imp 6894 6927
imp 550 6928
imp 337 425
imp 302 6930
all 6931
= 5 5145
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 5144 6937
imp 6938 89
= 569 749
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 746 6944
imp 6945 89
= 112 749
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 746 6951
imp 6952 89
imp 6946 6953
imp 568 6954
all 6955
all 6956
imp 6957 89
imp 6939 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 421 6963
imp 6932 6964
imp 417 6965
all 6966
spec 608 1 1370
spec 607 5 6968
spec 6967 112 6969
spec 6929 17 6970
mp 298 6971 1370
mp 6891 6972 1370
= 6721 17
imp 6974 89
all 6975
imp 6976 89
= 113 6720
imp 6978 89
all 6979
imp 6980 89
+ 576 127
= 128 6982
imp 6983 89
all 6984
imp 6985 89
+ 6982 1
= 6987 5
imp 6988 89
all 6989
imp 6990 89
imp 6991 692
imp 6986 6992
spec 2744 6706 2745
spec 6993 5 6994
+ 17 252
= 6996 6706
spec 6979 252 1370
spec 4178 252 4179
mp 6997 6998 6999
intro 7000
mp 6981 6995 7001
mp 6977 7002 1370
mp 117 6973 7003
imp 6032 251
imp 1507 7005
all 7006
all 7007
imp 7008 89
imp 2787 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
spec 7015 1 1370
imp 789 6879
imp 976 7019
all 7020
all 7021
imp 7022 89
imp 6865 7023
imp 7024 89
spec 6845 17 1370
mp 6865 1370 1370
= 252 5931
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 5929 7032
imp 7033 89
= 127 5931
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 5929 7039
imp 7040 89
imp 7034 7041
imp 5018 7042
= 252 749
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 746 7048
imp 7049 89
imp 6946 7050
imp 1507 7051
all 7052
spec 7053 5 1370
spec 7043 1 7054
mp 976 7055 1370
* 356 780
s 7057
= 7 7058
imp 7059 89
all 7060
imp 7061 89
* 1 7058
+ 7063 5
= 1238 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7062 7069
imp 7070 89
imp 7071 7034
imp 5018 7072
imp 6032 6946
imp 1507 7074
all 7075
spec 7076 5 1370
spec 7073 1 7077
mp 976 7078 1370
mp 789 7079 1370
mp 6872 7056 7080
intro 7081
intro 7082
gen 7083
gen 7084
mp 7022 7027 7085
intro 7086
mp 7025 7026 7087
intro 7088
mp 6847 7018 7089
intro 7090
intro 7091
mp 6883 1370 1370
intro 7093
intro 7094
mp 6885 1370 7095
intro 7096
dne 7097
mp 6883 7092 7098
intro 7099
intro 7027
intro 7101
mp 6885 1370 7102
intro 7103
dne 7104
mp 6865 7100 7105
intro 7106
mp 6886 7107 1370
mp 7017 1370 7108
intro 7109
gen 7110
mp 6888 7004 7111
intro 7112
dne 7113
mp 6850 1370 7114
intro 7115
gen 7116
mp 6755 6837 7117
intro 7118
dne 7119
intro 7120
mp 6711 1370 1370
intro 7122
intro 7123
mp 6713 1370 7124
intro 7125
dne 7126
mp 6711 7121 7127
intro 7128
mp 6705 1370 1370
intro 7130
intro 7131
mp 6713 1370 7132
intro 7133
dne 7134
mp 6705 7129 7135
intro 7136
mp 6714 1370 1370
intro 7138
intro 7139
mp 6716 1370 7140
intro 7141
dne 7142
mp 6714 7137 7143
intro 7144
mp 302 1370 1370
intro 7146
intro 7147
mp 6716 1370 7148
intro 7149
dne 7150
mp 302 7145 7151
intro 7152
mp 6717 7153 1370
mp 6749 1370 7154
intro 7155
gen 7156
mp 6719 6736 7157
intro 7158
dne 7159
gen 7160
gen 7161
gen 7162
gen 7163
mp 773 6702 7164
intro 7165
= 169 127
imp 7167 89
all 7168
imp 7169 89
imp 756 6879
imp 7170 7171
all 7172
all 7173
imp 7174 89
all 7175
imp 7176 89
imp 337 7177
all 7178
= 25 17
imp 7180 89
all 7181
imp 7182 89
spec 7178 5 1370
spec 92 5 1370
mp 7183 7184 7185
intro 7186
= 169 618
imp 7188 89
all 7189
imp 7190 89
imp 7191 7171
all 7192
all 7193
imp 7194 89
all 7195
imp 7196 89
imp 480 7197
imp 7178 7198
all 7199
= 2 17
imp 7201 89
all 7202
imp 7203 89
imp 236 708
all 7205
all 7206
imp 7207 89
all 7208
imp 7209 89
imp 7204 7210
ind 7178
= 0 244
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 242 7217
imp 7218 89
imp 5648 7219
imp 236 7220
all 7221
all 7222
spec 7208 0 1370
= 169 17
imp 7225 89
all 7226
imp 7227 89
spec 181 5 1370
= 722 0
imp 7230 89
all 7231
imp 7232 89
imp 97 2665
imp 7233 7234
spec 5032 0 5033
spec 7235 5 7236
mp 236 7237 1370
mp 7204 7238 3049
mp 7228 7229 7239
intro 7240
dne 7241
intro 7242
intro 7243
gen 7244
gen 7245
mp 7223 7224 7246
intro 7247
intro 7248
mp 7211 7212 7249
mp 337 1370 1370
= 169 620
imp 7252 89
all 7253
imp 7254 89
imp 789 592
imp 7255 7256
all 7257
all 7258
imp 7259 89
all 7260
imp 7261 89
imp 5938 89
all 7263
imp 756 89
all 7265
imp 7266 89
= 780 244
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 242 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
all 7277
spec 393 252 1370
spec 7278 127 7279
spec 7267 5 7280
imp 6009 6953
imp 850 7282
all 7283
all 7284
imp 7285 89
all 7286
imp 7287 89
* 618 252
s 7289
= 169 7290
imp 7291 89
all 7292
imp 7293 89
* 1 7290
+ 7295 17
= 5 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7294 7301
imp 7302 89
imp 7050 6953
imp 740 7304
all 7305
all 7306
imp 7307 89
imp 7303 7308
imp 7309 89
imp 7310 89
all 7311
= 59 569
imp 7313 89
all 7314
imp 7315 89
imp 2209 7316
imp 302 7317
all 7318
* 620 569
s 7320
= 169 7321
imp 7322 89
all 7323
imp 7324 89
* 1 7321
+ 7326 17
= 5 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7325 7332
imp 7333 89
= 569 782
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 779 7339
imp 7340 89
= 112 782
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 779 7346
imp 7347 89
imp 7341 7348
imp 976 7349
all 7350
all 7351
imp 7352 89
imp 7334 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 2209 7358
imp 7319 7359
imp 1206 7360
= 59 576
imp 7362 89
all 7363
imp 7364 89
imp 337 7365
imp 302 7366
all 7367
= 5 6529
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 6528 7373
imp 7374 89
= 576 6002
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 6000 7380
imp 7381 89
= 112 6002
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 6000 7387
imp 7388 89
imp 7382 7389
imp 568 7390
all 7391
all 7392
imp 7393 89
imp 7375 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 1324 7399
imp 7368 7400
imp 2445 7401
all 7402
= 747 578
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 575 7408
imp 7409 89
imp 7410 592
imp 568 7411
all 7412
all 7413
imp 7414 89
imp 564 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 337 7420
imp 557 7421
imp 550 7422
all 7423
all 7424
spec 608 5 1370
spec 7425 112 7426
spec 7403 17 7427
spec 7361 1 7428
mp 417 7429 1370
imp 1466 7316
imp 302 7431
spec 7432 1 1370
mp 302 7433 1370
= 128 569
imp 7435 89
all 7436
imp 7437 89
= 25 252
imp 7439 89
all 7440
imp 7441 89
imp 2112 108
imp 7442 7443
spec 125 1 1370
spec 124 112 7445
spec 7444 252 7446
mp 421 7447 1370
mp 7438 7448 1370
mp 1324 7434 7449
intro 7450
intro 7451
gen 7452
mp 428 7430 7453
= 2522 127
imp 7455 89
all 7456
imp 7457 89
imp 5023 108
imp 6149 7459
spec 124 569 7445
spec 7460 112 7461
* 618 576
s 7463
= 7 7464
imp 7465 89
all 7466
imp 7467 89
* 1 7464
+ 7469 5
= 747 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7468 7475
imp 7476 89
imp 7477 1581
imp 789 1717
all 7479
imp 6517 1824
all 7481
all 7482
spec 613 569 1370
spec 7483 252 7484
spec 7480 17 7485
spec 7478 1 7486
mp 5938 7487 1370
mp 1466 7462 7488
mp 7458 7489 1370
mp 421 7454 7490
imp 6032 7348
imp 3243 7492
all 7493
all 7494
imp 7495 89
all 7496
imp 7497 89
spec 7496 1 1370
= 5 252
imp 7500 89
= 722 576
imp 7502 89
all 7503
imp 7504 89
= 569 6630
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 6629 7510
imp 7511 89
= 127 6630
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 6629 7517
imp 7518 89
imp 7512 7519
imp 7505 7520
= 252 6002
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 6000 7526
imp 7527 89
imp 7382 7528
imp 1145 7529
all 7530
spec 7531 5 1370
spec 7521 1 7532
mp 740 7533 1370
* 356 1238
s 7535
= 7 7536
imp 7537 89
all 7538
imp 7539 89
* 1 7536
+ 7541 5
= 1290 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7540 7547
imp 7548 89
imp 7549 7512
imp 7505 7550
imp 6056 7382
imp 1145 7552
all 7553
spec 7554 5 1370
spec 7551 1 7555
mp 740 7556 1370
mp 6009 7557 1370
mp 7050 7534 7558
intro 7559
= 25 569
imp 7561 89
all 7562
imp 7563 89
spec 6152 252 6153
spec 6159 252 6160
mp 850 7566 1370
mp 7564 7565 7567
mp 7501 7568 1370
mp 740 7560 7569
mp 6953 1370 7570
intro 7571
* 6 747
s 7573
= 169 7574
imp 7575 89
all 7576
imp 7577 89
* 1 7574
+ 7579 17
= 127 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7578 7585
imp 7586 89
subst 2199 5 252 1370 2314
* 846 780
s 7589
= 7 7590
imp 7591 89
all 7592
imp 7593 89
* 1 7590
+ 7595 5
= 1238 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7594 7601
imp 7602 89
* 1511 747
s 7604
= 7 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 5
= 127 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
= 619 7590
imp 7619 89
all 7620
imp 7621 89
+ 7595 127
= 1238 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
* 1511 1238
s 7631
= 1282 7632
imp 7633 89
all 7634
imp 7635 89
* 1 7632
+ 7637 252
= 1290 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7636 7643
imp 7644 89
= 7 7632
imp 7646 89
all 7647
imp 7648 89
+ 7637 5
= 1290 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7649 7655
imp 7656 89
imp 7657 4718
imp 7645 7658
* 1647 1290
s 7660
= 169 7661
imp 7662 89
all 7663
imp 7664 89
* 1 7661
+ 7666 17
= 1432 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7665 7672
imp 7673 89
= 7 7661
imp 7675 89
all 7676
imp 7677 89
+ 7666 5
= 1432 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7678 7684
imp 7685 89
imp 7686 104
imp 7674 7687
all 7688
* 356 1432
s 7690
= 169 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 17
= 1547 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
= 7 7691
imp 7705 89
all 7706
imp 7707 89
+ 7696 5
= 1547 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7708 7714
imp 7715 89
imp 7716 104
imp 7704 7717
all 7718
all 7719
= 1683 519
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 517 7725
imp 7726 89
= 1683 674
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 673 7732
imp 7733 89
imp 7734 104
imp 7727 7735
all 7736
all 7737
all 7738
spec 687 780 1370
spec 7739 747 7740
spec 7720 252 7741
spec 7689 112 7742
spec 7659 1 7743
mp 7630 7744 1370
mp 7603 7745 1370
subst 7618 112 1 7746 1370
intro 7747
* 6 1238
s 7749
= 169 7750
imp 7751 89
all 7752
imp 7753 89
* 1 7750
+ 7755 17
= 1290 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7754 7761
imp 7762 89
= 1 569
refl 252
law 7765
subst 7764 252 5 7588 7766
subst 7763 5 252 7767 1370
mp 7603 7748 7768
subst 7587 252 5 7588 7769
mp 6953 1370 7770
intro 7771
mp 7501 7572 7772
intro 7773
dne 7774
intro 7775
intro 7776
gen 7777
gen 7778
mp 7285 7499 7779
intro 7780
intro 7781
mp 7307 1370 1370
intro 7783
intro 7784
mp 7309 1370 7785
intro 7786
dne 7787
mp 7307 7782 7788
intro 7789
mp 7303 1370 1370
intro 7791
intro 7792
mp 7309 1370 7793
intro 7794
dne 7795
mp 7303 7790 7796
intro 7797
mp 7310 7798 1370
mp 7498 1370 7799
intro 7800
gen 7801
mp 7312 7491 7802
intro 7803
dne 7804
mp 7288 1370 7805
intro 7806
gen 7807
mp 7264 7281 7808
intro 7809
dne 7810
mp 7262 1370 7811
intro 7812
gen 7813
mp 7176 7251 7814
intro 7815
dne 7816
intro 7817
= 25 168
imp 7819 89
all 7820
imp 7821 89
imp 186 108
imp 7822 7823
spec 124 193 7445
spec 7824 17 7825
spec 102 1 1370
mp 102 7826 7827
mp 480 7828 1370
mp 337 7818 7829
intro 7830
intro 7831
gen 7832
mp 7200 7250 7833
mp 7179 7187 7834
intro 7835
intro 7836
intro 7837
gen 7838
gen 7839
gen 7840
gen 7841
mp 721 7166 7842
intro 7843
+ 527 5
= 7845 252
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 673 7850
imp 7851 89
+ 527 17
= 7853 252
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 517 7858
imp 7859 89
= 722 7290
imp 7861 89
all 7862
imp 7863 89
* 7290 1
+ 7865 112
= 7866 569
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7864 7871
imp 7872 89
= 7 7290
imp 7874 89
all 7875
imp 7876 89
+ 7865 5
= 7878 569
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7877 7883
imp 7884 89
imp 7885 2125
imp 7873 7886
* 7321 1
+ 7888 17
= 7889 576
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7325 7894
imp 7895 89
= 7 7321
imp 7897 89
all 7898
imp 7899 89
+ 7888 5
= 7901 576
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 7900 7906
imp 7907 89
imp 7908 104
imp 7896 7909
all 7910
= 644 747
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 643 7916
imp 7917 89
= 362 747
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 360 7923
imp 7924 89
imp 7925 104
imp 7918 7926
all 7927
all 7928
spec 663 127 1370
spec 7929 237 7930
spec 7911 5 7931
spec 7887 1 7932
+ 7295 5
= 569 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7877 7939
imp 7940 89
imp 7941 7885
* 571 1
+ 7943 5
= 7944 576
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 575 7949
imp 7950 89
imp 585 7951
all 7952
= 747 244
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 242 7958
imp 7959 89
= 376 747
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 242 7965
imp 7966 89
imp 7960 7967
all 7968
all 7969
spec 668 127 1370
spec 7970 112 7971
spec 7953 17 7972
spec 7942 5 7973
mp 526 7974 1370
mp 7860 7933 7975
spec 7942 1 7973
mp 681 7977 1370
mp 7852 7976 7978
intro 7979
intro 7980
gen 7981
gen 7982
gen 7983
gen 7984
gen 7985
mp 688 7844 7986
intro 7987
mp 242 1370 1370
intro 7989
intro 7990
mp 250 1370 7991
intro 7992
dne 7993
mp 242 1370 7994
mp 248 1370 1370
intro 7996
intro 7997
mp 250 1370 7998
intro 7999
dne 8000
spec 7855 1 1370
* 485 5
+ 8003 17
= 8004 1
subst 3013 127 244 1370 3015
= 8004 42
= 527 518
spec 66 238 1370
spec 8008 1 8009
refl 376
law 8011
subst 8007 375 243 8010 8012
subst 8005 244 127 8006 8013
mp 377 8002 8014
intro 8015
mp 7857 1370 8016
intro 8017
gen 8018
mp 247 8001 8019
intro 8020
dne 8021
mp 380 7995 8022
intro 8023
intro 8024
gen 8025
gen 8026
gen 8027
gen 8028
mp 669 7988 8029
intro 8030
imp 630 89
all 8032
+ 625 17
= 626 8034
+ 1 127
= 8036 4177
= 127 112
imp 8037 8038
= 4156 13
= 252 5
imp 8040 8041
all 8042
spec 46 112 1370
spec 8043 17 8044
spec 8039 625 8045
+ 4829 127
= 8047 1
= 569 1
* 620 1
+ 8050 112
+ 4829 112
= 8051 8052
imp 337 2125
imp 121 8054
spec 214 5 1370
spec 8055 1 8056
= 722 620
imp 8058 89
all 8059
imp 8060 89
= 619 846
imp 8062 89
all 8063
imp 8064 89
+ 996 112
= 8066 569
+ 8050 127
= 8068 569
imp 8069 204
imp 8067 8070
imp 8065 8071
= 1282 1511
imp 8073 89
all 8074
imp 8075 89
+ 1149 127
= 8077 576
* 846 1
+ 8079 252
= 8080 576
imp 8081 204
imp 8078 8082
imp 8076 8083
all 8084
= 1425 1647
imp 8086 89
all 8087
imp 8088 89
+ 1512 252
= 8090 747
* 1511 1
+ 8092 17
= 8093 747
imp 8094 204
imp 8091 8095
imp 8089 8096
all 8097
all 8098
= 619 1782
imp 8100 89
all 8101
imp 8102 89
+ 1648 112
= 8104 780
* 1647 1
+ 8106 17
= 8107 780
imp 8108 204
imp 8105 8109
imp 8103 8110
all 8111
all 8112
all 8113
= 626 1238
= 629 1238
imp 8116 204
imp 8115 8117
imp 624 8118
all 8119
all 8120
all 8121
all 8122
spec 638 252 1370
spec 8123 127 8124
spec 8114 17 8125
spec 8099 112 8126
spec 8085 1 8127
spec 8072 5 8128
mp 8061 8129 1370
mp 630 8130 1370
mp 627 8131 1370
mp 108 8057 8132
= 1282 846
imp 8134 89
all 8135
imp 8136 89
= 8047 569
= 8051 569
imp 8139 337
imp 8138 8140
imp 8137 8141
= 1425 1511
imp 8143 89
all 8144
imp 8145 89
+ 1149 252
= 8147 576
+ 8079 127
= 8149 576
imp 8150 204
imp 8148 8151
imp 8146 8152
all 8153
= 1539 1647
imp 8155 89
all 8156
imp 8157 89
+ 1512 569
= 8159 747
imp 8160 8095
imp 8158 8161
all 8162
all 8163
spec 8114 112 8125
spec 8164 17 8165
spec 8154 5 8166
spec 8142 1 8167
mp 624 8168 1370
mp 627 8169 1370
mp 630 8170 1370
mp 204 8133 8171
subst 2199 5 1 8172 2314
subst 2198 1 5 8173 2249
refl 8034
law 8175
subst 8053 5 1 8174 8176
= 1 8066
refl 629
law 8179
subst 8178 629 252 1370 8180
subst 8049 629 8034 8177 8181
subst 8048 252 8034 8182 1370
mp 8035 8046 8183
mp 4717 1370 8184
intro 8185
gen 8186
mp 8033 1370 8187
intro 8188
dne 8189
mp 37 1370 8190
intro 8191
gen 8192
mp 647 1370 8193
intro 8194
dne 8195
intro 8196
mp 655 1370 1370
intro 8198
intro 8199
mp 657 1370 8200
intro 8201
dne 8202
mp 655 8197 8203
intro 8204
mp 360 1370 1370
intro 8206
intro 8207
mp 657 1370 8208
intro 8209
dne 8210
mp 360 8205 8211
intro 8212
mp 658 8213 1370
intro 8214
mp 648 1370 1370
intro 8216
intro 8217
mp 650 1370 8218
intro 8219
dne 8220
mp 648 8215 8221
intro 8222
mp 643 1370 1370
intro 8224
intro 8225
mp 650 1370 8226
intro 8227
dne 8228
mp 643 8223 8229
intro 8230
mp 651 8231 1370
intro 8232
intro 8233
gen 8234
gen 8235
gen 8236
gen 8237
mp 664 8031 8238
intro 8239
s 8047
+ 8241 1
= 8242 8047
imp 8243 89
all 8244
imp 8245 89
spec 181 626 1370
+ 8066 1
= 8248 8047
imp 8249 89
all 8250
imp 8251 89
= 8242 8066
imp 8253 89
all 8254
imp 8255 89
+ 5190 252
s 8257
+ 8258 1
* 846 17
+ 8260 127
= 8259 8261
imp 8262 89
all 8263
imp 8264 89
+ 8261 1
= 8266 5
imp 8267 89
all 8268
imp 8269 89
= 8259 5
imp 8271 89
all 8272
imp 8273 89
imp 8270 8274
imp 8265 8275
* 1511 127
+ 8277 569
s 8278
+ 8279 1
= 8280 17
imp 8281 89
all 8282
imp 8283 89
= 8280 5
imp 8285 89
all 8286
imp 8287 89
imp 108 8288
imp 8284 8289
all 8290
s 626
spec 125 8292 1370
spec 8291 629 8293
spec 8276 626 8294
+ 4829 620
+ 8296 1
= 8297 8066
imp 8298 89
all 8299
imp 8300 89
= 8242 8296
imp 8302 89
all 8303
imp 8304 89
+ 5190 846
= 8259 8306
imp 8307 89
all 8308
imp 8309 89
+ 8306 1
= 8311 5
imp 8312 89
all 8313
imp 8314 89
imp 8315 8274
imp 8310 8316
+ 625 618
spec 8291 8318 8293
spec 8317 629 8319
+ 4829 618
+ 8321 1
= 8322 8296
imp 8323 89
all 8324
imp 8325 89
= 8242 8321
imp 8327 89
all 8328
imp 8329 89
+ 5190 620
= 8259 8331
imp 8332 89
all 8333
imp 8334 89
+ 8331 1
= 8336 5
imp 8337 89
all 8338
imp 8339 89
imp 8340 8274
imp 8335 8341
+ 625 356
spec 8291 8343 8293
spec 8342 8318 8344
= 8292 8343
= 8241 1
imp 8347 8274
spec 110 8292 1370
spec 8348 8343 8349
= 1 8321
addS 625 112
law 8352
refl 8343
law 8354
subst 8351 8343 8292 8353 8355
mp 8346 8350 8356
mp 8330 8345 8357
+ 4829 1
= 8359 4829
imp 8360 89
all 8361
imp 8362 89
+ 5190 1
= 8364 5190
imp 8365 89
all 8366
imp 8367 89
+ 5190 5
= 8336 8369
imp 8370 89
all 8371
imp 8372 89
imp 1286 8373
imp 8368 8374
+ 8277 1
= 8376 8277
imp 8377 89
all 8378
imp 8379 89
+ 8277 17
+ 8381 1
+ 8277 5
= 8382 8383
imp 8384 89
all 8385
imp 8386 89
imp 108 8387
imp 8380 8388
all 8389
+ 6331 1
= 8391 112
imp 8392 89
all 8393
imp 8394 89
+ 6331 17
+ 8396 1
= 8397 135
imp 8398 89
all 8399
imp 8400 89
imp 108 8401
imp 8395 8402
all 8403
all 8404
spec 144 625 1370
spec 8405 625 8406
spec 8390 356 8407
spec 8375 618 8408
spec 92 625 1370
mp 8363 8409 8410
mp 624 8411 1370
mp 8326 8358 8412
mp 8305 8320 8413
+ 996 1
= 8415 8066
imp 8416 89
all 8417
imp 8418 89
= 8297 996
imp 8420 89
all 8421
imp 8422 89
= 8311 8260
imp 8424 89
all 8425
imp 8426 89
+ 8260 1
= 8428 5
imp 8429 89
all 8430
imp 8431 89
imp 8432 8315
imp 8427 8433
+ 8277 1511
+ 8435 1
= 8436 17
imp 8437 89
all 8438
imp 8439 89
= 8436 5
imp 8441 89
all 8442
imp 8443 89
imp 108 8444
imp 8440 8445
all 8446
spec 125 8318 1370
spec 8447 628 8448
spec 8434 629 8449
* 620 168
+ 8451 1
= 8452 996
imp 8453 89
all 8454
imp 8455 89
= 8297 8451
imp 8457 89
all 8458
imp 8459 89
* 846 356
= 8311 8461
imp 8462 89
all 8463
imp 8464 89
+ 8461 1
= 8466 5
imp 8467 89
all 8468
imp 8469 89
imp 8470 8315
imp 8465 8471
* 618 6
spec 8447 8473 8448
spec 8472 628 8474
= 8318 8473
= 8296 1
imp 8477 8315
spec 110 8318 1370
spec 8478 8473 8479
= 1 8451
mulS 618 5
law 8482
refl 8473
law 8484
subst 8481 8473 8318 8483 8485
mp 8476 8480 8486
mp 8460 8475 8487
= 8466 1149
imp 8489 89
all 8490
imp 8491 89
imp 2665 8492
imp 5189 8493
= 1539 1511
imp 8495 89
all 8496
imp 8497 89
* 1511 17
+ 8499 1
= 8500 1512
imp 8501 89
all 8502
imp 8503 89
imp 108 8504
imp 8498 8505
all 8506
= 1675 112
imp 8508 89
all 8509
imp 8510 89
* 1647 17
+ 8512 1
= 8513 148
imp 8514 89
all 8515
imp 8516 89
imp 108 8517
imp 8511 8518
all 8519
all 8520
spec 157 618 1370
spec 8521 618 8522
spec 8507 6 8523
spec 8494 1 8524
mp 5185 8525 5223
mp 186 8526 1370
mp 8456 8488 8527
mp 8423 8450 8528
= 629 629
spec 8417 17 1370
mp 8530 8531 8180
intro 8532
mp 8419 8529 8533
mp 8301 8414 8534
mp 8256 8295 8535
= 629 626
= 8066 1
imp 8538 8270
spec 110 629 1370
spec 8539 626 8540
= 1 8047
refl 626
law 8543
subst 8542 626 252 1370 8544
subst 8538 252 626 8545 1370
mp 8537 8541 8546
mp 8252 8536 8547
mp 8246 8247 8548
intro 8549
mp 186 8550 3072
intro 8551
dne 8552
intro 8553
intro 8554
intro 8555
gen 8556
gen 8557
gen 8558
gen 8559
gen 8560
gen 8561
mp 639 8240 8562
intro 8563
imp 2198 89
spec 210 1 1370
spec 209 5 8566
imp 345 337
spec 206 5 1370
spec 8568 1 8569
mp 200 8570 1370
mp 204 8567 8571
subst 2198 1 5 1370 2249
mp 104 2261 8573
mp 108 1370 8574
intro 8575
mp 8565 8572 8576
intro 8577
gen 8578
gen 8579
mp 617 8564 8580
intro 8581
+ 5 243
= 8583 127
spec 7440 243 1370
* 5 485
+ 17 8586
= 8587 1
= 25 42
spec 15 5 1370
spec 8589 243 8590
subst 8588 244 127 8006 8591
mp 8584 8585 8592
intro 8593
mp 7442 1370 8594
intro 8595
gen 8596
mp 247 8001 8597
intro 8598
dne 8599
intro 8600
gen 8601
gen 8602
gen 8603
gen 8604
mp 614 8582 8605
intro 8606
= 7 127
imp 8608 89
all 8609
imp 8610 89
* 6 252
s 8612
* 8613 1
* 7290 17
s 8615
= 8614 8616
imp 8617 89
all 8618
imp 8619 89
imp 8611 8620
all 8621
imp 8622 89
all 8623
imp 204 425
imp 302 8625
all 8626
* 6 569
s 8628
* 8629 1
* 5925 17
s 8631
= 8630 8632
imp 8633 89
all 8634
imp 8635 89
imp 480 8636
all 8637
imp 8638 89
all 8639
imp 8640 89
imp 8627 8641
imp 417 8642
spec 499 17 1370
spec 8643 5 8644
mp 550 8645 1370
mp 557 8646 1370
+ 7295 112
= 5 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 7864 8653
imp 8654 89
imp 756 6953
imp 740 8656
all 8657
all 8658
imp 8659 89
imp 8655 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
s 8003
* 484 252
+ 8667 17
* 8666 8668
+ 252 8669
= 8670 519
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 517 8675
imp 8676 89
* 7321 112
s 8678
* 7320 576
+ 8680 127
* 8679 8681
+ 576 8682
= 8683 578
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 575 8688
imp 8689 89
imp 585 8690
imp 568 8691
all 8692
all 8693
imp 8694 89
imp 8677 8695
imp 8696 89
s 375
* 237 127
+ 8699 5
* 8698 8700
+ 127 8701
spec 8663 8702 1370
= 25 484
imp 8704 89
all 8705
imp 8706 89
imp 121 6158
spec 175 5 1370
spec 8708 237 8709
= 128 484
imp 8711 89
all 8712
imp 8713 89
spec 2114 237 2123
mp 2104 8715 1370
+ 5823 1
= 8717 484
imp 8718 89
all 8719
imp 8720 89
= 128 5823
imp 8722 89
all 8723
imp 8724 89
* 51 252
= 1739 8726
imp 8727 89
all 8728
imp 8729 89
+ 8726 1
= 8731 5
imp 8732 89
all 8733
imp 8734 89
imp 8735 2112
imp 8730 8736
spec 2189 5315 2190
spec 8737 237 8738
= 112 5315
imp 4718 2112
spec 110 112 1370
spec 8741 5315 8742
= 1 5823
spec 56 112 1370
refl 5315
law 8746
subst 8744 5315 112 8745 8747
mp 8740 8743 8748
mp 8725 8739 8749
= 128 127
imp 8751 89
all 8752
imp 8753 89
= 289 356
imp 8755 89
all 8756
imp 8757 89
= 289 618
imp 8759 89
all 8760
imp 8761 89
= 8731 625
imp 8763 89
all 8764
imp 8765 89
imp 2112 8766
imp 8762 8767
= 289 620
imp 8769 89
all 8770
imp 8771 89
+ 4915 1
= 8773 996
imp 8774 89
all 8775
imp 8776 89
imp 108 8777
imp 8772 8778
all 8779
= 8773 148
imp 8781 89
all 8782
imp 8783 89
imp 108 8784
imp 550 8785
all 8786
all 8787
spec 157 51 1370
spec 8788 168 8789
spec 8780 112 8790
spec 8768 112 8791
spec 293 17 1370
mp 8758 8792 8793
spec 92 112 1370
mp 8754 8794 8795
mp 8721 8750 8796
mp 8714 8716 8797
mp 8707 8710 8798
mp 517 1370 8799
* 1 8700
+ 8801 127
* 8802 238
+ 8803 5
= 8702 8804
spec 8672 8802 1370
s 527
* 8807 8668
+ 252 8808
* 1 8668
+ 8810 252
* 8811 485
+ 8812 17
= 8809 8813
s 7865
* 7289 569
+ 8816 5
* 8815 8817
+ 569 8818
* 1 8817
+ 8820 569
* 8821 7290
+ 8822 5
= 8819 8823
all 8824
s 7888
* 7320 17
+ 8827 5
* 8826 8828
+ 17 8829
* 1 8828
+ 8831 17
* 8832 7321
+ 8833 5
= 8830 8834
all 8835
all 8836
spec 512 237 1370
spec 8837 127 8838
spec 8825 5 8839
spec 8814 1 8840
mp 8805 8806 8841
intro 8842
mp 8674 8800 8843
intro 8844
mp 8677 1370 8845
= 7943 8682
imp 8847 89
all 8848
imp 8849 89
* 6492 1
= 8851 5
imp 8852 89
all 8853
imp 8854 89
+ 747 5
= 8856 6529
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 6528 8861
imp 8862 89
imp 8855 8863
imp 6536 8864
+ 8816 112
* 8616 8866
= 169 6538
imp 8868 89
all 8869
imp 8870 89
+ 6543 17
= 780 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8871 8877
imp 8878 89
* 6538 1
= 8880 5
imp 8881 89
all 8882
imp 8883 89
+ 780 5
= 8885 8872
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8871 8890
imp 8891 89
imp 8884 8892
imp 8879 8893
all 8894
= 169 7058
imp 8896 89
all 8897
imp 8898 89
+ 7063 17
= 1238 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
* 7058 1
= 8908 5
imp 8909 89
all 8910
imp 8911 89
+ 1238 5
= 8913 8900
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 8899 8918
imp 8919 89
imp 8912 8920
imp 8907 8921
all 8922
all 8923
= 1290 519
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
imp 517 8929
imp 8930 89
+ 1290 5
= 8932 519
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 517 8937
imp 8938 89
imp 531 8939
imp 8931 8940
all 8941
all 8942
all 8943
spec 545 569 1370
spec 8944 252 8945
spec 8924 5 8946
spec 8895 1 8947
spec 8865 8867 8948
mp 585 8949 1370
= 7943 8679
imp 8951 89
all 8952
imp 8953 89
* 846 576
s 8955
* 8956 127
s 8957
= 8851 8958
imp 8959 89
all 8960
imp 8961 89
* 8958 5
= 8851 8963
imp 8964 89
all 8965
imp 8966 89
imp 8962 8967
= 8880 17
imp 8969 89
all 8970
imp 8971 89
= 8880 69
imp 8973 89
all 8974
imp 8975 89
imp 8972 8976
all 8977
spec 322 8613 1370
spec 8978 8616 8979
spec 8968 8866 8980
= 7 569
imp 8982 89
all 8983
imp 8984 89
* 6 576
s 8986
* 8987 1
= 8988 8958
imp 8989 89
all 8990
imp 8991 89
imp 8985 8992
spec 8993 5 1370
mp 568 8994 1370
mp 8954 8981 8995
mp 8850 8950 8996
intro 8997
intro 8998
gen 8999
gen 9000
mp 8694 8846 9001
intro 9002
mp 8697 8703 9003
intro 9004
mp 8665 1370 9005
intro 9006
gen 9007
mp 8624 8647 9008
intro 9009
dne 9010
intro 9011
intro 9012
intro 9013
gen 9014
gen 9015
gen 9016
gen 9017
mp 609 8607 9018
intro 9019
mp 517 1370 1370
intro 9021
intro 9022
mp 525 1370 9023
intro 9024
dne 9025
mp 517 1370 9026
mp 523 1370 1370
intro 9028
intro 9029
mp 525 1370 9030
intro 9031
dne 9032
+ 569 17
= 9034 8648
imp 9035 89
all 9036
imp 9037 89
= 7865 17
imp 9039 89
all 9040
+ 576 112
+ 7326 127
= 9042 9043
imp 9044 89
all 9045
imp 9046 89
* 8 7290
+ 9048 112
= 9034 9049
spec 9045 8 1370
* 18 7321
+ 9052 127
= 4177 9053
* 5 7290
+ 9055 112
= 1 576
refl 569
law 9058
subst 9057 569 9056 1370 9059
* 17 7321
+ 9061 127
+ 9062 1
= 9063 9053
* 7321 5
= 1 9065
refl 7865
law 9067
subst 9066 7865 17 1370 9068
subst 3038 17 7865 9069 3047
+ 9062 9065
= 9071 1
* 127 252
* 1 9073
* 5 9073
+ 253 112
+ 9075 9076
+ 5 9077
+ 3309 9078
+ 9074 9079
+ 1 9080
= 1 9053
= 9053 1
+ 9075 253
+ 5 9084
+ 3309 9085
+ 9074 9086
+ 1 9087
+ 9088 112
* 252 569
* 5 9090
* 17 9090
+ 9092 4719
+ 17 9093
+ 902 9094
+ 9091 9095
+ 5 9096
+ 9097 127
= 9098 1
+ 9087 112
+ 1 9100
+ 9096 127
+ 5 9102
= 9103 8
= 9102 1
+ 9086 112
+ 9074 9106
+ 9095 127
+ 9091 9108
+ 9091 1
= 9109 9110
= 9108 1
+ 9085 112
+ 3309 9113
+ 9094 127
+ 902 9115
+ 902 1
= 9116 9117
= 9115 1
+ 9084 112
+ 5 9120
+ 9093 127
+ 17 9122
= 9123 25
+ 9093 1
+ 4719 1
+ 9092 9126
= 9125 9127
* 569 576
* 112 9129
+ 9130 5
+ 9131 1
+ 9130 8
= 9132 9133
all 9134
spec 23 9075 1370
spec 9135 253 9136
spec 9128 112 9137
refl 9121
law 9139
subst 9124 9120 9077 9138 9140
+ 9094 1
+ 17 9125
= 9142 9143
+ 112 8
= 159 9145
all 9146
spec 23 5 1370
spec 9147 9084 9148
spec 9144 112 9149
subst 9119 9121 9078 9141 9150
refl 9114
law 9152
subst 9118 9113 9078 9151 9153
+ 9095 1
+ 902 9142
= 9155 9156
* 17 576
+ 9158 5
+ 9159 1
+ 9158 8
= 9160 9161
all 9162
spec 23 3309 1370
spec 9163 9085 9164
spec 9157 112 9165
subst 9112 9114 9079 9154 9166
refl 9107
law 9168
subst 9111 9106 9079 9167 9169
+ 9096 1
+ 9091 9155
= 9171 9172
* 17 9129
+ 9174 5
+ 9175 1
+ 9174 8
= 9176 9177
all 9178
spec 23 9074 1370
spec 9179 9086 9180
spec 9173 112 9181
subst 9105 9107 9080 9170 9182
refl 9101
law 9184
subst 9104 9100 9080 9183 9185
+ 9097 1
+ 5 9171
= 9187 9188
spec 23 1 1370
spec 22 9087 9190
spec 9189 112 9191
subst 9099 9101 9081 9186 9192
= 9053 8036
= 9052 1
+ 9073 252
+ 51 9196
* 13 9197
+ 5 17
+ 9090 569
+ 51 9200
* 9199 9201
= 9202 1
+ 9074 3309
+ 1 9204
+ 9205 9085
+ 9091 902
+ 5 9207
+ 9208 9094
= 9209 1
+ 9204 9085
+ 1 9211
+ 9207 9094
+ 5 9213
= 9214 8
+ 9207 1
+ 9091 9117
= 9216 9217
spec 9179 3309 9180
spec 9218 9085 9219
refl 9212
law 9221
subst 9215 9211 9087 9220 9222
+ 9208 1
+ 5 9216
= 9224 9225
spec 22 9204 9190
spec 9226 9085 9227
subst 9210 9212 9088 9223 9228
* 1 9197
* 5 9197
+ 9230 9231
* 5 9201
* 17 9201
+ 9233 9234
= 9235 1
+ 9205 9231
+ 9208 9234
= 9238 9224
= 9234 1
* 5 51
* 5 9196
+ 9241 9242
* 17 51
* 17 9200
+ 9244 9245
= 9246 1
+ 5 9242
+ 17 9245
= 9249 25
+ 9090 1
* 17 9251
+ 9092 70
= 9252 9253
* 112 8
+ 148 311
= 9255 9256
all 9257
spec 74 5 1370
spec 9258 9073 9259
spec 9254 252 9260
refl 9248
law 9262
subst 9250 9242 9084 9261 9263
+ 1 9245
= 9246 9265
refl 9243
law 9267
subst 9266 9241 5 3889 9268
subst 9247 9248 9085 9264 9269
* 17 289
+ 9244 70
= 9271 9272
spec 9258 51 9259
spec 9273 9196 9274
subst 9240 9243 9085 9270 9275
refl 9237
law 9277
subst 9239 9231 9085 9276 9278
+ 1 9234
= 9235 9280
= 9233 1
* 1 9196
+ 52 9283
* 5 9200
+ 9241 9285
= 9286 1
+ 1 9283
+ 5 9285
= 9289 8
* 5 9251
+ 9091 59
= 9291 9292
spec 74 1 1370
spec 73 9073 9294
spec 9293 252 9295
refl 9288
law 9297
subst 9290 9283 9204 9296 9298
+ 1 9285
= 9286 9300
spec 53 1 1370
refl 9284
law 9303
subst 9301 52 1 9302 9304
subst 9287 9288 9205 9299 9305
* 5 289
+ 9241 59
= 9307 9308
spec 73 51 9294
spec 9309 9196 9310
subst 9282 9284 9205 9306 9311
refl 9232
law 9313
subst 9281 9230 9205 9312 9314
subst 9236 9237 9206 9279 9315
* 9199 1
+ 59 70
= 9317 9318
spec 80 1 1370
spec 79 5 9320
spec 9319 9197 9321
subst 9203 9232 9206 9316 9322
subst 9203 9206 9088 9229 9323
* 13 7290
* 9199 7321
= 9326 9317
= 7321 1
+ 9196 51
+ 9200 51
= 9330 1
+ 51 252
+ 9073 9332
+ 9090 289
+ 51 9251
= 9334 9335
+ 9129 8
+ 9129 1
+ 5 9338
= 9337 9339
all 9340
spec 34 9073 1370
spec 9341 51 9342
spec 9336 252 9343
+ 9073 4220
+ 569 51
+ 9090 9346
= 9347 9251
+ 1 569
= 1976 9349
spec 15 252 1370
spec 9350 51 9351
refl 9345
law 9353
subst 9348 4220 9332 9352 9354
+ 9200 1
+ 9090 1976
= 9356 9357
+ 9129 5
+ 9359 1
= 9360 9337
all 9361
spec 23 9073 1370
spec 9362 252 9363
spec 9358 51 9364
subst 9331 9345 9333 9355 9365
subst 9331 9333 9197 9344 9366
s 9196
= 1 9330
+ 9196 0
s 9370
+ 9200 0
s 9372
= 9373 193
add0 9196
law 9375
refl 9371
law 9377
subst 9374 9370 9196 9376 9378
addS 9196 0
law 9380
subst 9331 9371 9368 9379 9381
refl 9329
law 9383
subst 9369 9329 9368 9382 9384
= 7321 193
= 7320 1
* 4206 252
* 9332 569
= 9389 1
+ 252 9073
spec 9350 9073 9351
+ 8726 9073
* 51 569
+ 9394 9090
+ 1 9090
= 9395 9396
spec 56 252 1370
refl 9393
law 9399
subst 9397 8726 252 9398 9400
* 9332 1
+ 55 3364
= 9402 9403
+ 51 5
* 9405 1
+ 55 59
= 9406 9407
all 9408
spec 80 51 1370
spec 9409 127 9410
spec 9404 252 9411
subst 9390 9393 9391 9401 9412
subst 9390 9391 9196 9392 9413
= 7320 3948
= 620 1
= 1 4220
= 4220 1
+ 127 0
s 9419
= 3800 193
add0 127
law 9422
refl 9420
law 9424
subst 9421 9419 127 9423 9425
addS 127 0
law 9427
subst 9418 9420 618 9426 9428
refl 4218
law 9430
subst 9417 4218 618 9429 9431
subst 9416 4218 4206 4223 9432
refl 7289
law 9434
subst 9415 618 4206 9433 9435
subst 9387 9388 9196 9414 9436
refl 7290
law 9438
subst 9386 7289 9196 9437 9439
subst 9328 9368 9329 9385 9440
subst 9328 9329 9197 9367 9441
refl 9325
law 9443
subst 9327 7290 9197 9442 9444
= 9052 7326
spec 8589 1 8590
refl 9048
law 9448
subst 9446 8 13 9447 9449
subst 9195 9325 9198 9445 9450
subst 9195 9198 9088 9324 9451
refl 9049
law 9453
subst 9194 9048 9088 9452 9454
subst 9083 9089 9081 9193 9455
subst 9082 9049 9081 9456 9454
+ 9078 9205
+ 4719 127
+ 9092 9459
+ 17 9460
+ 9461 9208
= 9462 1
+ 3309 9077
+ 9074 9464
+ 1 9465
+ 5 9466
+ 902 9460
+ 9091 9468
+ 5 9469
+ 17 9470
= 9471 1
+ 5 9465
+ 1 9473
+ 17 9469
+ 5 9475
= 9476 8
= 9475 1
+ 5 9464
+ 9074 9479
+ 17 9468
+ 9091 9481
= 9482 9110
+ 17 9117
+ 902 25
= 9484 9485
+ 5 113
= 9145 9487
all 9488
spec 34 5 1370
spec 9489 3309 9490
spec 9486 9077 9491
refl 9480
law 9493
subst 9483 9479 9079 9492 9494
+ 17 9110
+ 9091 25
= 9496 9497
spec 9489 9074 9490
spec 9498 9464 9499
subst 9478 9480 9080 9495 9500
refl 9474
law 9502
subst 9477 9473 9080 9501 9503
spec 9489 1 9490
spec 32 9465 9505
subst 9472 9474 9081 9504 9506
+ 9077 9205
+ 5 9508
+ 9460 9208
+ 17 9510
= 9511 25
= 9510 1
+ 3309 9076
+ 9074 9514
+ 1 9515
+ 9075 9516
+ 902 9459
+ 9091 9518
+ 5 9519
+ 9092 9520
= 9521 1
+ 9075 9515
+ 1 9523
+ 9092 9519
+ 5 9525
= 9526 8
= 9525 1
+ 9075 9514
+ 9074 9529
+ 9092 9518
+ 9091 9531
= 9532 9110
+ 9092 9117
+ 9092 1
+ 902 9535
= 9534 9536
+ 9130 1
+ 5 9538
= 9133 9539
all 9540
spec 34 9075 1370
spec 9541 3309 9542
spec 9537 9076 9543
refl 9530
law 9545
subst 9533 9529 9464 9544 9546
+ 9092 9110
+ 9091 9535
= 9548 9549
spec 9541 9074 9542
spec 9550 9514 9551
subst 9528 9530 9465 9547 9552
refl 9524
law 9554
subst 9527 9523 9465 9553 9555
+ 9092 8
+ 5 9535
= 9557 9558
spec 9541 1 9542
spec 9559 9515 9560
subst 9522 9524 9466 9556 9561
+ 9076 9205
+ 9075 9563
+ 9459 9208
+ 9092 9565
= 9566 9535
= 9565 1
+ 3309 112
+ 9074 9569
+ 1 9570
+ 253 9571
+ 902 127
+ 9091 9573
+ 5 9574
+ 4719 9575
= 9576 1
+ 253 9570
+ 1 9578
+ 4719 9574
+ 5 9580
= 9581 8
= 9580 1
+ 253 9569
+ 9074 9584
+ 4719 9573
+ 9091 9586
= 9587 9110
+ 4719 9117
+ 902 9126
= 9589 9590
+ 5535 8
+ 5535 1
+ 5 9593
= 9592 9594
all 9595
spec 34 253 1370
spec 9596 3309 9597
spec 9591 112 9598
refl 9585
law 9600
subst 9588 9584 9514 9599 9601
+ 4719 9110
+ 9091 9126
= 9603 9604
spec 9596 9074 9597
spec 9605 9569 9606
subst 9583 9585 9515 9602 9607
refl 9579
law 9609
subst 9582 9578 9515 9608 9610
+ 4719 8
+ 5 9126
= 9612 9613
spec 9596 1 9597
spec 9614 9570 9615
subst 9577 9579 9516 9611 9616
+ 112 9205
+ 253 9618
+ 127 9208
+ 4719 9620
= 9621 9126
= 9620 1
+ 112 9204
+ 1 9624
+ 127 9207
+ 5 9626
= 9627 8
= 9626 1
+ 112 3309
+ 9074 9630
+ 127 902
+ 9091 9632
= 9633 9110
= 128 8036
spec 15 112 1370
spec 9635 3309 9636
refl 9631
law 9638
subst 9634 9630 9569 9637 9639
+ 127 9110
+ 9091 128
= 9641 9642
+ 252 8
+ 5 1739
= 9644 9645
all 9646
spec 34 112 1370
spec 9647 9074 9648
spec 9643 3309 9649
subst 9629 9631 9570 9640 9650
refl 9625
law 9652
subst 9628 9624 9570 9651 9653
spec 9647 1 9648
spec 4213 9204 9655
subst 9623 9625 9571 9654 9656
refl 9619
law 9658
subst 9622 9618 9571 9657 9659
+ 9459 1
+ 4719 128
= 9661 9662
+ 5535 5
+ 9664 1
= 9665 9592
all 9666
spec 23 253 1370
spec 9667 112 9668
spec 9663 9205 9669
subst 9568 9619 9572 9660 9670
subst 9568 9572 9516 9617 9671
refl 9564
law 9673
subst 9567 9563 9516 9672 9674
+ 9460 1
+ 9092 9661
= 9676 9677
spec 9135 9076 9136
spec 9678 9205 9679
subst 9513 9564 9517 9675 9680
subst 9513 9517 9466 9562 9681
refl 9509
law 9683
subst 9512 9508 9466 9682 9684
+ 9461 1
+ 17 9676
= 9686 9687
spec 9147 9077 9148
spec 9688 9205 9689
subst 9463 9509 9467 9685 9690
subst 9463 9467 9081 9507 9691
+ 9078 7865
+ 9461 9065
= 9694 9686
= 9065 1
* 9197 1
* 9201 5
= 9698 1
* 9196 1
+ 55 9700
* 9200 5
+ 218 9702
= 9703 1
+ 1 9700
+ 5 9702
= 9706 8
= 9702 1
* 9073 1
+ 9709 3364
* 9090 5
* 569 5
+ 9711 9712
= 9713 1
+ 9074 3364
+ 9091 9712
= 9716 9110
* 569 1
= 9718 3948
spec 66 252 1370
spec 9719 1 9720
refl 9715
law 9722
subst 9717 3364 3309 9721 9723
+ 1 9712
= 9713 9725
= 9711 1
* 127 3309
* 252 902
= 9729 1
* 3286 252
* 253 1
* 5 3364
= 9732 9733
spec 85 127 4079
spec 9734 252 9735
* 3359 252
* 4093 569
= 9738 3948
= 3364 3309
spec 66 127 1370
spec 9740 1 9741
refl 9737
law 9743
subst 9739 3359 3286 9742 9744
= 1 9738
* 9712 1
* 569 59
= 9747 9748
all 9749
spec 86 127 1370
spec 9750 1 9751
spec 4096 252 9752
subst 9746 9737 9728 9753 9744
subst 9730 9737 9731 9745 9754
subst 9730 9731 9074 9736 9755
* 127 3364
* 252 9712
= 9758 3364
refl 9757
law 9760
subst 9759 3364 3309 9721 9761
* 9090 1
* 252 9718
= 9763 9764
spec 9750 252 9751
spec 9765 1 9766
subst 9727 9757 9728 9762 9767
subst 9727 9728 9074 9756 9768
refl 9710
law 9770
subst 9726 9709 9074 9769 9771
subst 9714 9715 9204 9724 9772
* 9200 1
+ 9763 9718
= 9774 9775
* 9359 1
* 9129 1
+ 9778 59
= 9777 9779
all 9780
spec 80 9073 1370
spec 9781 252 9782
spec 9776 1 9783
subst 9708 9710 9204 9773 9784
refl 9705
law 9786
subst 9707 9700 9204 9785 9787
+ 1 9702
= 9703 9789
spec 56 1 1370
refl 9701
law 9792
subst 9790 55 1 9791 9793
subst 9704 9705 9205 9788 9794
* 9201 1
+ 55 9774
= 9796 9797
spec 9409 9196 9410
spec 9798 1 9799
subst 9699 9701 9205 9795 9800
= 9065 64
subst 9802 7290 9197 9442 9068
subst 9696 9697 9205 9801 9803
refl 9693
law 9805
subst 9695 7865 9205 9804 9806
+ 1 9065
= 9071 9808
= 9062 1
= 9062 8036
= 9061 1
= 9061 70
refl 9055
law 9814
subst 9813 7290 9197 9442 9815
subst 9812 9231 9085 9276 9816
refl 9056
law 9818
subst 9811 9055 9085 9817 9819
subst 9810 9113 9078 9151 9820
+ 9056 7865
refl 9822
law 9823
subst 9809 9056 9078 9821 9824
subst 9072 9693 9458 9807 9825
subst 9072 9458 9081 9692 9826
subst 9072 9081 9049 9457 9827
subst 9064 7865 17 9070 9828
subst 9054 9056 569 9060 9829
mp 9050 9051 9830
intro 9831
mp 9047 1370 9832
intro 9833
gen 9834
mp 9041 1370 9835
intro 9836
dne 9837
mp 9038 1370 9838
intro 9839
gen 9840
mp 522 9033 9841
intro 9842
dne 9843
mp 536 9027 9844
intro 9845
intro 9846
intro 9847
gen 9848
gen 9849
gen 9850
gen 9851
gen 9852
mp 546 9020 9853
intro 9854
+ 3796 17
* 723 9856
+ 112 9857
= 9858 1
* 5 112
* 1 9860
* 17 112
* 1 9862
* 112 112
* 17 9864
* 1 9865
+ 17 9862
+ 5 9867
+ 9866 9868
+ 9863 9869
+ 9861 9870
+ 64 9871
* 5 9856
+ 9873 112
* 9874 618
+ 9875 17
= 1 9876
= 9876 1
+ 9866 9867
+ 9863 9879
+ 9861 9880
+ 64 9881
+ 9882 5
* 5 17
* 5 5674
* 112 127
* 5 9886
* 127 127
* 112 9888
* 5 9889
+ 112 9886
+ 9890 9891
+ 9887 9892
+ 9885 9893
+ 9884 9894
+ 9895 17
= 9896 1
+ 9881 5
+ 64 9898
+ 9894 17
+ 9884 9900
+ 9884 1
= 9901 9902
= 9900 1
+ 9880 5
+ 9861 9905
+ 9893 17
+ 9885 9907
+ 9885 1
= 9908 9909
= 9907 1
+ 9879 5
+ 9863 9912
+ 9892 17
+ 9887 9914
+ 9887 1
= 9915 9916
= 9914 1
+ 9867 5
+ 9866 9919
+ 9891 17
+ 9890 9921
+ 9890 1
= 9922 9923
= 9921 1
+ 5 9862
+ 17 9926
+ 112 25
+ 17 113
= 9928 9929
spec 4214 5 4215
spec 9930 9862 9931
+ 9862 5
+ 17 9933
+ 9886 17
+ 112 9935
= 9936 113
+ 9886 1
+ 1 9886
= 9938 9939
spec 15 9862 1370
spec 9940 5 9941
refl 9934
law 9943
subst 9937 9933 9926 9942 9944
+ 9891 1
+ 112 9938
= 9946 9947
spec 4233 9862 4234
spec 9948 5 9949
subst 9925 9934 9927 9945 9950
subst 9925 9927 9868 9932 9951
refl 9920
law 9953
subst 9924 9919 9868 9952 9954
+ 9892 1
+ 9890 9946
= 9956 9957
* 252 252
* 127 9959
* 17 9960
+ 9961 5
+ 9962 1
+ 9961 8
= 9963 9964
all 9965
spec 23 9866 1370
spec 9966 9867 9967
spec 9958 5 9968
subst 9918 9920 9869 9955 9969
refl 9913
law 9971
subst 9917 9912 9869 9970 9972
+ 9893 1
+ 9887 9956
= 9974 9975
* 17 9073
+ 9977 5
+ 9978 1
+ 9977 8
= 9979 9980
all 9981
spec 23 9863 1370
spec 9982 9879 9983
spec 9976 5 9984
subst 9911 9913 9870 9973 9985
refl 9906
law 9987
subst 9910 9905 9870 9986 9988
+ 9894 1
+ 9885 9974
= 9990 9991
* 17 854
+ 9993 5
+ 9994 1
+ 9993 8
= 9995 9996
all 9997
spec 23 9861 1370
spec 9998 9880 9999
spec 9992 5 10000
subst 9904 9906 9871 9989 10001
refl 9899
law 10003
subst 9903 9898 9871 10002 10004
+ 9895 1
+ 9884 9990
= 10006 10007
+ 9933 1
+ 9862 8
= 10009 10010
all 10011
spec 23 64 1370
spec 10012 9881 10013
spec 10008 5 10014
subst 9897 9899 9872 10005 10015
= 9876 42
= 9875 1
+ 9863 17
+ 64 10019
* 10020 4150
+ 9887 112
+ 9884 10022
* 10023 4206
= 10024 1
+ 64 9861
+ 10026 9880
+ 9884 9885
+ 10028 1
+ 9884 9909
= 10029 10030
spec 10012 9861 10013
spec 10031 9880 10032
* 64 4150
* 10019 4150
+ 10034 10035
* 9884 4206
* 10022 4206
+ 10037 10038
= 10039 1
+ 10026 10035
+ 10028 10038
= 10042 10029
= 10038 1
+ 9863 9866
+ 10045 9867
+ 9887 9890
+ 10047 1
+ 9887 9923
= 10048 10049
spec 9982 9866 9983
spec 10050 9867 10051
* 9863 4150
* 17 4150
+ 10053 10054
* 9887 4206
* 112 4206
+ 10056 10057
= 10058 1
+ 10045 10054
+ 10047 10057
= 10061 10048
= 10057 1
+ 9244 9862
* 112 51
+ 10065 9886
= 10066 9939
spec 53 17 1370
refl 10064
law 10069
subst 10067 9244 17 10068 10070
* 112 289
+ 10065 311
= 10072 10073
* 127 8
+ 3434 3359
= 10075 10076
all 10077
spec 74 17 1370
spec 10078 51 10079
spec 10074 112 10080
subst 10063 10064 9867 10071 10081
refl 10060
law 10083
subst 10062 10054 9867 10082 10084
+ 1 10057
= 10058 10086
= 10056 1
* 9863 51
* 9863 112
+ 10089 10090
* 9887 51
* 9887 127
+ 10092 10093
= 10094 1
+ 9863 10090
+ 9887 10093
= 10097 9916
= 10093 1
* 9862 112
* 1 10100
* 9886 127
* 5 10102
= 10103 59
* 9886 1
* 112 3359
= 10105 10106
all 4092
spec 86 17 1370
spec 10108 112 10109
spec 10107 112 10110
refl 10101
law 10112
subst 10104 10100 9865 10111 10113
* 9887 1
* 5 10105
= 10115 10116
spec 85 9862 4079
spec 10117 112 10118
subst 10099 10101 9866 10114 10119
refl 10096
law 10121
subst 10098 10090 9866 10120 10122
+ 1 10093
= 10094 10124
spec 53 9863 1370
refl 10091
law 10127
subst 10125 10089 9863 10126 10128
subst 10095 10096 10045 10123 10129
* 9887 289
+ 10092 10115
= 10131 10132
* 9977 8
* 9977 5
* 9977 1
+ 10135 10136
= 10134 10137
all 10138
spec 74 9863 1370
spec 10139 51 10140
spec 10133 112 10141
subst 10088 10091 10045 10130 10142
refl 10055
law 10144
subst 10087 10053 10045 10143 10145
subst 10059 10060 10046 10085 10146
* 10022 1
+ 10115 311
= 10148 10149
* 9978 1
+ 10136 59
= 10151 10152
all 10153
spec 80 9863 1370
spec 10154 17 10155
spec 10150 4150 10156
subst 10044 10055 10046 10147 10157
subst 10044 10046 9880 10052 10158
refl 10041
law 10160
subst 10043 10035 9880 10159 10161
+ 1 10038
= 10039 10163
= 10037 1
* 64 51
* 64 112
+ 10166 10167
* 9884 51
* 9884 127
+ 10169 10170
= 10171 1
+ 64 10167
+ 9884 10170
= 10174 9902
* 9884 1
* 5 70
= 10176 10177
spec 85 5 4079
spec 10178 112 10179
refl 10173
law 10181
subst 10175 10167 9861 10180 10182
+ 1 10170
= 10171 10184
spec 53 64 1370
refl 10168
law 10187
subst 10185 10166 64 10186 10188
subst 10172 10173 10026 10183 10189
* 9884 289
+ 10169 10176
= 10191 10192
* 9862 8
* 9862 5
* 9862 1
+ 10195 10196
= 10194 10197
all 10198
spec 74 64 1370
spec 10199 51 10200
spec 10193 112 10201
subst 10165 10168 10026 10190 10202
refl 10036
law 10204
subst 10164 10034 10026 10203 10205
subst 10040 10041 10027 10162 10206
* 10023 1
+ 10176 10148
= 10208 10209
* 9933 1
+ 10196 59
= 10211 10212
all 10213
spec 80 64 1370
spec 10214 10019 10215
spec 10210 4150 10216
subst 10025 10036 10027 10207 10217
subst 10025 10027 9882 10033 10218
* 10020 356
* 10023 618
= 10221 10208
= 618 1
spec 9635 51 9636
= 1 4218
= 4218 1
= 9420 193
add0 112
law 10228
refl 4185
law 10230
subst 10227 3922 112 10229 10231
addS 112 0
law 10233
subst 10226 4185 356 10232 10234
refl 4181
law 10236
subst 10225 4181 356 10235 10237
subst 10223 4181 4150 10224 10238
refl 10220
law 10240
subst 10222 356 4150 10239 10241
* 1 618
= 9875 10243
= 9874 1
+ 64 9863
+ 10246 17
+ 9884 9887
+ 10248 1
+ 9884 9916
= 10249 10250
spec 10012 9863 10013
spec 10251 17 10252
= 9874 4177
= 9873 1
* 1 9926
* 5 25
+ 9884 59
= 10257 10258
spec 73 5 9294
spec 10259 9862 10260
= 9873 59
= 9856 1
= 9856 42
spec 4083 17 4084
refl 502
law 10266
subst 10264 406 9862 10265 10267
subst 10263 9933 9926 9942 10268
refl 505
law 10270
subst 10262 502 9926 10269 10271
subst 10255 10256 10246 10261 10272
refl 506
law 10274
subst 10254 505 10246 10273 10275
subst 10245 10247 10020 10253 10276
refl 507
law 10278
subst 10244 506 10020 10277 10279
subst 10018 10220 10021 10242 10280
subst 10018 10021 9882 10219 10281
refl 508
law 10283
subst 10017 507 9882 10282 10284
subst 9878 9883 9872 10016 10285
subst 9877 508 9872 10286 10284
+ 9866 9926
+ 9863 10288
+ 9861 10289
+ 64 10290
+ 17 10291
+ 17 9886
+ 9890 10293
+ 9887 10294
+ 9885 10295
+ 9884 10296
+ 112 10297
= 10298 1
+ 17 10290
+ 64 10300
+ 112 10296
+ 9884 10302
= 10303 9902
= 10302 1
+ 17 10289
+ 9861 10306
+ 112 10295
+ 9885 10308
= 10309 9909
= 10308 1
+ 17 10288
+ 9863 10312
+ 112 10294
+ 9887 10314
= 10315 9916
= 10314 1
+ 9866 9927
+ 112 10293
+ 9890 10319
= 10320 9923
refl 10318
law 10322
subst 10321 9927 9868 9932 10323
+ 112 9923
+ 9890 113
= 10325 10326
spec 4214 9866 4215
spec 10327 9926 10328
subst 10317 10318 9869 10324 10329
refl 10313
law 10331
subst 10316 10312 9869 10330 10332
+ 112 9916
+ 9887 113
= 10334 10335
spec 4214 9863 4215
spec 10336 10288 10337
subst 10311 10313 9870 10333 10338
refl 10307
law 10340
subst 10310 10306 9870 10339 10341
+ 112 9909
+ 9885 113
= 10343 10344
spec 4214 9861 4215
spec 10345 10289 10346
subst 10305 10307 9871 10342 10347
refl 10301
law 10349
subst 10304 10300 9871 10348 10350
+ 112 9902
+ 9884 113
= 10352 10353
spec 4214 64 4215
spec 10354 10290 10355
subst 10299 10301 9872 10351 10356
= 9858 113
= 9857 1
+ 1 1023
+ 51 10360
* 10361 9926
+ 5 4075
+ 51 10363
* 10364 10293
= 10365 1
+ 9861 10045
+ 64 10367
+ 9926 10368
+ 9885 10047
+ 9884 10370
+ 10293 10371
= 10372 1
+ 9866 9862
+ 9863 10374
+ 9861 10375
+ 64 10376
+ 5 10377
+ 9890 9886
+ 9887 10379
+ 9885 10380
+ 9884 10381
+ 17 10382
= 10383 1
+ 5 10376
+ 64 10385
+ 17 10381
+ 9884 10387
= 10388 9902
= 10387 1
+ 5 10375
+ 9861 10391
+ 17 10380
+ 9885 10393
= 10394 9909
= 10393 1
+ 5 10374
+ 9863 10397
+ 17 10379
+ 9887 10399
= 10400 9916
+ 17 9923
+ 9890 25
= 10402 10403
spec 9489 9866 9490
spec 10404 9862 10405
refl 10398
law 10407
subst 10401 10397 10288 10406 10408
+ 17 9916
+ 9887 25
= 10410 10411
spec 9489 9863 9490
spec 10412 10374 10413
subst 10396 10398 10289 10409 10414
refl 10392
law 10416
subst 10395 10391 10289 10415 10417
+ 17 9909
+ 9885 25
= 10419 10420
spec 9489 9861 9490
spec 10421 10375 10422
subst 10390 10392 10290 10418 10423
refl 10386
law 10425
subst 10389 10385 10290 10424 10426
+ 17 9902
+ 9884 25
= 10428 10429
spec 9489 64 9490
spec 10430 10376 10431
subst 10384 10386 10291 10427 10432
+ 9862 10368
+ 5 10434
+ 9886 10371
+ 17 10436
= 10437 25
= 10436 1
+ 9862 10367
+ 64 10440
+ 9886 10370
+ 9884 10442
= 10443 9902
= 10442 1
+ 9862 10045
+ 9861 10446
+ 9886 10047
+ 9885 10448
= 10449 9909
= 10448 1
+ 9862 9866
+ 9863 10452
+ 9886 9890
+ 9887 10454
= 10455 9916
spec 9940 9866 9941
refl 10453
law 10458
subst 10456 10452 10374 10457 10459
+ 9886 9916
+ 9887 9938
= 10461 10462
+ 9073 8
+ 9073 1
+ 5 10465
= 10464 10466
all 10467
spec 34 9862 1370
spec 10468 9863 10469
spec 10463 9866 10470
subst 10451 10453 10375 10460 10471
refl 10447
law 10473
subst 10450 10446 10375 10472 10474
+ 9886 9909
+ 9885 9938
= 10476 10477
spec 10468 9861 10469
spec 10478 10045 10479
subst 10445 10447 10376 10475 10480
refl 10441
law 10482
subst 10444 10440 10376 10481 10483
+ 9886 9902
+ 9884 9938
= 10485 10486
spec 10468 64 10469
spec 10487 10367 10488
subst 10439 10441 10377 10484 10489
refl 10435
law 10491
subst 10438 10434 10377 10490 10492
+ 10293 1
+ 17 9938
= 10494 10495
spec 9147 9862 9148
spec 10496 10368 10497
subst 10373 10435 10378 10493 10498
subst 10373 10378 10291 10433 10499
* 51 9926
* 10360 9926
+ 10501 10502
* 51 10293
* 10363 10293
+ 10504 10505
= 10506 1
+ 9926 10502
+ 10293 10505
= 10509 10494
= 10505 1
+ 9861 9866
+ 10246 10512
+ 9885 9890
+ 10248 10514
= 10515 1
+ 9863 10512
+ 64 10517
+ 9887 10514
+ 9884 10519
= 10520 9902
+ 9887 9909
+ 9885 9916
= 10522 10523
+ 9977 1
+ 5 10525
= 9980 10526
all 10527
spec 34 9863 1370
spec 10528 9861 10529
spec 10524 9866 10530
refl 10518
law 10532
subst 10521 10517 10367 10531 10533
spec 10251 10512 10252
subst 10516 10518 10368 10534 10535
* 1023 9926
+ 10256 10537
* 5 10293
* 4075 10293
+ 10539 10540
= 10541 1
+ 10246 10537
+ 10248 10540
= 10544 10249
= 10540 1
* 1023 5
* 1023 9862
+ 10547 10548
* 4075 17
* 4075 9886
+ 10550 10551
= 10552 1
+ 9861 10548
+ 9885 10551
= 10555 9909
= 10551 1
* 112 9862
* 1 10558
* 127 9886
* 5 10560
= 10561 59
= 10560 1
* 406 112
* 3796 127
= 10565 3286
refl 10564
law 10567
subst 10566 406 9862 10265 10568
= 1 10565
* 3796 1
* 127 311
= 10571 10572
spec 4097 17 4098
spec 10573 112 10574
subst 10570 10564 10558 10575 10568
subst 10563 10564 10100 10569 10576
subst 10563 10100 9865 10111 10577
refl 10559
law 10579
subst 10562 10558 9865 10578 10580
spec 4078 9862 4080
subst 10557 10559 9866 10581 10582
refl 10554
law 10584
subst 10556 10548 9866 10583 10585
+ 1 10551
= 10552 10587
= 10550 1
* 1 148
* 5 146
= 10591 59
spec 4083 5 4084
refl 10590
law 10594
subst 10592 148 9860 10593 10595
spec 4078 5 4080
subst 10589 10590 9861 10596 10597
refl 10549
law 10599
subst 10588 10547 9861 10598 10600
subst 10553 10554 10512 10586 10601
* 4075 25
+ 10550 4076
= 10603 10604
* 17 252
* 10606 8
* 10606 5
* 10606 1
+ 10608 10609
= 10607 10610
all 10611
spec 74 1023 1370
spec 10612 5 10613
spec 10605 9862 10614
subst 10546 10549 10512 10602 10615
refl 10543
law 10617
subst 10545 10537 10512 10616 10618
+ 1 10540
= 10541 10620
refl 10538
law 10622
subst 10621 10256 10246 10261 10623
subst 10542 10543 10513 10619 10624
* 10363 1
+ 59 4076
= 10626 10627
spec 79 1023 9320
spec 10628 9926 10629
subst 10511 10538 10513 10625 10630
subst 10511 10513 10368 10536 10631
refl 10508
law 10633
subst 10510 10502 10368 10632 10634
+ 1 10505
= 10506 10636
= 10504 1
* 51 9862
+ 218 10639
* 51 9886
+ 4915 10641
= 10642 1
+ 5 10639
+ 17 10641
= 10645 25
spec 56 9862 1370
refl 10644
law 10648
subst 10646 10639 9862 10647 10649
+ 1 10641
= 10642 10651
spec 56 5 1370
refl 10640
law 10654
subst 10652 218 5 10653 10655
subst 10643 10644 9926 10650 10656
* 51 25
+ 4915 55
= 10658 10659
* 51 8
+ 218 55
= 10661 10662
all 10663
spec 74 51 1370
spec 10664 5 10665
spec 10660 9862 10666
subst 10638 10640 9926 10657 10667
refl 10503
law 10669
subst 10637 10501 9926 10668 10670
subst 10507 10508 10369 10635 10671
* 10364 1
+ 55 10626
= 10673 10674
spec 9409 10360 9410
spec 10675 9926 10676
subst 10366 10503 10369 10672 10677
subst 10366 10369 10291 10500 10678
* 10361 502
* 10364 9856
= 10681 10673
refl 10680
law 10683
subst 10682 502 9926 10269 10684
* 1 9856
= 9857 10686
= 723 1
+ 10360 51
+ 10363 51
= 10690 1
+ 51 1023
+ 1 10692
+ 5 289
+ 51 8
= 10694 10695
spec 34 1 1370
spec 33 51 10697
spec 10696 1023 10698
+ 1023 51
+ 1 10700
+ 4075 51
+ 5 10702
= 10703 8
+ 4075 1
+ 1 4075
= 10705 10706
spec 15 1023 1370
spec 10707 51 10708
refl 10701
law 10710
subst 10704 10700 10692 10709 10711
+ 10363 1
+ 5 10705
= 10713 10714
spec 22 1023 9190
spec 10715 51 10716
subst 10691 10701 10693 10712 10717
subst 10691 10693 10361 10699 10718
s 10360
= 1 10690
+ 10360 0
s 10722
+ 10363 0
s 10724
= 10725 193
add0 10360
law 10727
refl 10723
law 10729
subst 10726 10722 10360 10728 10730
addS 10360 0
law 10732
subst 10691 10723 10720 10731 10733
refl 10689
law 10735
subst 10721 10689 10720 10734 10736
= 723 193
= 625 1
* 4150 1
* 4206 5
= 10741 1
+ 55 311
+ 218 3434
= 10744 1
+ 1 311
+ 5 3434
= 10747 8
refl 10746
law 10749
subst 10748 311 1023 4085 10750
+ 1 3434
= 10744 10752
refl 10743
law 10754
subst 10753 55 1 9791 10755
subst 10745 10746 10360 10751 10756
* 4206 1
+ 55 3359
= 10758 10759
spec 9409 112 9410
spec 10760 1 10761
subst 10742 10743 10360 10757 10762
= 625 64
refl 361
law 10765
subst 10764 356 4150 10239 10766
subst 10739 10740 10360 10763 10767
refl 501
law 10769
subst 10738 361 10360 10768 10770
subst 10688 10720 10689 10737 10771
subst 10688 10689 10361 10719 10772
refl 503
law 10774
subst 10687 501 10361 10773 10775
subst 10359 10680 10362 10685 10776
subst 10359 10362 10291 10679 10777
refl 504
law 10779
subst 10358 503 10291 10778 10780
subst 9859 10292 9872 10357 10781
subst 9859 9872 508 10287 10782
gen 10783
gen 10784
gen 10785
gen 10786
mp 513 9855 10787
intro 10788
imp 480 8620
all 10790
imp 10791 89
all 10792
imp 10793 89
imp 204 10794
all 10795
spec 10795 1 1370
spec 92 1 1370
mp 92 10797 10798
intro 10799
imp 360 8620
all 10801
imp 10802 89
all 10803
imp 10804 89
imp 436 10805
imp 10795 10806
all 10807
= 7 0
imp 10809 89
all 10810
imp 10811 89
imp 10812 491
all 10813
imp 10814 89
all 10815
imp 10816 89
imp 97 10817
ind 10795
* 6 112
s 10820
* 10821 1
* 238 0
s 10823
= 10822 10824
imp 10825 89
all 10826
imp 10827 89
imp 10812 10828
all 10829
spec 10815 0 1370
spec 181 1 1370
imp 97 186
imp 236 10833
= 722 17
imp 10835 89
all 10836
imp 10837 89
imp 108 2665
imp 10838 10839
all 10840
spec 125 193 1370
spec 10841 0 10842
spec 10834 1 10843
mp 10812 10844 1370
mp 97 10845 2316
mp 180 10832 10846
intro 10847
dne 10848
intro 10849
gen 10850
mp 10830 10831 10851
intro 10852
intro 10853
mp 10818 10819 10854
spec 7824 5 7825
mp 102 10856 7827
mp 436 10857 1370
mp 204 1370 10858
= 7 618
imp 10860 89
all 10861
imp 10862 89
* 7321 17
s 10864
= 8630 10865
imp 10866 89
all 10867
imp 10868 89
imp 10863 10869
all 10870
imp 10871 89
all 10872
imp 10873 89
* 441 5
= 10875 8815
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
= 113 112
imp 10882 89
all 10883
imp 10884 89
* 571 5
= 10886 8826
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 8611 10893
imp 8754 10894
imp 7319 10895
imp 1206 10896
imp 1324 7365
imp 302 10898
all 10899
* 742 5
s 8851
= 10901 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 436 10909
imp 7442 10910
imp 10900 10911
imp 2445 10912
all 10913
= 59 747
imp 10915 89
all 10916
imp 10917 89
imp 421 10918
imp 302 10919
all 10920
* 775 5
* 6612 1
s 10923
= 10922 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 436 10931
imp 432 10932
imp 10921 10933
imp 2449 10934
all 10935
all 10936
spec 457 112 1370
spec 10937 17 10938
spec 10914 17 10939
spec 10897 5 10940
mp 417 10941 1370
mp 428 10942 1370
spec 92 17 1370
mp 10885 10943 10944
mp 797 10945 1370
= 7 620
imp 10947 89
all 10948
imp 10949 89
* 8956 17
s 10951
= 8988 10952
imp 10953 89
all 10954
imp 10955 89
imp 10950 10956
all 10957
imp 10958 89
all 10959
imp 10960 89
= 7 846
imp 10962 89
all 10963
imp 10964 89
* 7574 1
* 7605 17
s 10967
= 10966 10968
imp 10969 89
all 10970
imp 10971 89
imp 10965 10972
all 10973
imp 10974 89
all 10975
imp 10976 89
* 127 10952
+ 10978 17
* 8956 10979
s 10980
= 8988 10981
imp 10982 89
all 10983
imp 10984 89
imp 10950 10985
all 10986
* 17 8815
+ 10988 1
spec 10975 10989 1370
* 775 1
= 10991 5
imp 10992 89
all 10993
imp 10994 89
s 9065
* 8679 10996
* 112 10996
+ 10998 5
* 7321 10999
s 11000
= 1 10981
* 8956 1
s 11003
* 127 11004
+ 11005 1
* 8956 11006
s 11007
* 8958 11004
= 11008 11009
* 7605 1
s 11011
* 5 11012
+ 11013 1
* 7605 11014
s 11015
* 7605 5
s 11017
* 11018 11012
= 11016 11019
all 11020
spec 468 7321 1370
spec 11021 112 11022
spec 11010 5 11023
refl 11001
law 11025
subst 11002 11001 10997 11024 11026
= 1 127
imp 11028 89
* 8958 10952
= 8988 11030
imp 11031 89
all 11032
imp 11033 89
* 7605 252
s 11035
= 10991 11036
imp 11037 89
all 11038
imp 11039 89
* 11036 5
= 10991 11041
imp 11042 89
all 11043
imp 11044 89
imp 11040 11045
= 8908 17
imp 11047 89
all 11048
imp 11049 89
= 8908 69
imp 11051 89
all 11052
imp 11053 89
imp 11050 11054
all 11055
* 193 569
s 11057
spec 322 11058 1370
spec 11056 8679 11059
spec 11046 10996 11060
= 7 252
imp 11062 89
all 11063
imp 11064 89
= 10966 11036
imp 11066 89
all 11067
imp 11068 89
imp 8985 11069
spec 11070 1 1370
spec 209 127 8566
spec 325 1 1370
spec 324 127 11073
mp 10950 11074 1370
mp 2209 11072 11075
mp 11029 11076 1370
mp 11065 11071 11077
mp 8992 11061 11078
mp 11034 1370 11079
intro 11080
* 7605 112
s 11082
* 11036 11083
= 10966 11084
imp 11085 89
all 11086
imp 11087 89
subst 2198 1 127 1370 2249
* 846 747
s 11090
* 11091 1
= 11092 5
imp 11093 89
all 11094
imp 11095 89
* 10996 8679
= 1 11030
* 8958 1
* 1 8958
= 11099 11100
spec 66 8679 1370
spec 11101 10996 11102
refl 10997
law 11104
subst 11098 10997 11097 11103 11105
* 6582 1
= 11107 10952
imp 11108 89
all 11109
imp 11110 89
= 11092 11083
imp 11112 89
all 11113
imp 11114 89
* 11083 5
= 11092 11116
imp 11117 89
all 11118
imp 11119 89
imp 11115 11120
* 1511 780
s 11122
* 11123 1
= 11124 17
imp 11125 89
all 11126
imp 11127 89
= 11124 69
imp 11129 89
all 11130
imp 11131 89
imp 11128 11132
all 11133
spec 322 6553 1370
spec 11134 10996 11135
spec 11121 8679 11136
* 6553 17
= 11138 10996
spec 11109 17 1370
mp 11139 11140 1370
intro 11141
mp 11111 11137 11142
subst 11096 11097 10997 11106 11143
subst 11088 127 1 11089 11144
mp 11034 1370 11145
intro 11146
mp 11029 11081 11147
intro 11148
dne 11149
subst 10995 10997 11001 11027 11150
intro 11151
gen 11152
mp 10987 10990 11153
intro 11154
mp 10977 1370 11155
intro 11156
gen 11157
mp 10878 1370 11158
intro 11159
dne 11160
mp 10961 1370 11161
intro 11162
gen 11163
mp 10881 10946 11164
intro 11165
dne 11166
mp 10874 1370 11167
intro 11168
gen 11169
mp 10793 10859 11170
intro 11171
dne 11172
intro 11173
intro 11174
gen 11175
mp 10808 10855 11176
mp 10796 10800 11177
intro 11178
intro 11179
gen 11180
gen 11181
mp 500 10789 11182
intro 11183
s 148
* 17 11185
+ 11186 5
* 112 11187
s 11188
= 11189 1
* 17 17
* 5 11191
* 1 11192
+ 5505 9884
+ 11193 11194
+ 51 11195
s 406
* 11197 11185
= 1 11198
= 11198 1
+ 51 9884
+ 51 5505
* 11201 11202
+ 51 9862
+ 51 9860
* 11204 11205
= 11206 1
+ 11193 9884
+ 11202 11208
* 5 9865
+ 11210 9862
+ 11205 11211
= 11212 1
+ 5505 11208
+ 51 11214
+ 9860 11211
+ 51 11216
= 11217 289
+ 11210 1
+ 9860 11219
+ 9860 1
+ 11210 11221
= 11220 11222
+ 5674 8
+ 5674 1
+ 5 11225
= 11224 11226
all 11227
spec 34 5505 1370
spec 11228 11193 11229
spec 11223 9884 11230
refl 11215
law 11232
subst 11218 11214 11195 11231 11233
+ 11205 1
+ 51 11221
= 11235 11236
+ 9405 1
= 11238 10695
all 11239
spec 23 51 1370
spec 11240 5505 11241
spec 11237 11208 11242
subst 11213 11215 11196 11234 11243
* 51 11202
* 9884 11202
+ 11245 11246
* 51 11205
* 9862 11205
+ 11248 11249
= 11250 1
+ 11202 11246
+ 11205 11249
= 11253 11235
= 11249 1
+ 9884 11193
+ 9862 1
+ 1 9862
= 11257 11258
spec 15 9884 1370
spec 11259 11193 11260
* 9884 5505
+ 10169 11262
* 9862 51
* 9862 9860
+ 11264 11265
= 11266 1
+ 9884 11262
+ 9862 11265
= 11269 11257
= 11265 1
* 1 11191
* 5 11272
* 5 9864
* 17 11274
= 11275 1
* 64 11191
spec 10178 11191 10179
* 59 11191
* 69 9864
* 1 9864
= 11280 11281
= 70 5505
spec 66 5 1370
spec 11283 1 11284
refl 11279
law 11286
subst 11282 59 64 11285 11287
= 1 11280
* 148 1
* 112 59
= 11290 11291
all 11292
spec 86 5 1370
spec 11293 1 11294
spec 84 11191 11295
subst 11289 11279 11273 11296 11287
subst 11276 11279 11277 11288 11297
subst 11276 11277 11193 11278 11298
* 17 5505
* 5 11300
* 112 9860
* 17 11302
= 11303 70
= 11302 1
* 5505 17
* 9860 1
* 5 311
= 11307 11308
spec 85 17 4079
spec 11309 17 11310
* 70 17
* 148 112
= 11313 1023
= 311 1023
spec 66 17 1370
spec 11315 1 11316
refl 11312
law 11318
subst 11314 70 5505 11317 11319
= 1 11313
spec 10108 1 10109
spec 11292 17 11322
subst 11321 11312 11300 11323 11319
subst 11305 11312 11306 11320 11324
subst 11305 11306 11272 11311 11325
refl 11301
law 11327
subst 11304 11300 11272 11326 11328
* 17 311
= 10196 11330
spec 11293 17 11294
spec 11331 5505 11332
subst 11271 11301 11273 11329 11333
subst 11271 11273 11193 11299 11334
refl 11268
law 11336
subst 11270 11262 11193 11335 11337
+ 1 11265
= 11266 11339
spec 53 9884 1370
refl 11263
law 11342
subst 11340 10169 9884 11341 11343
subst 11267 11268 11256 11338 11344
* 9862 289
+ 11264 10196
= 11346 11347
* 9886 8
* 9886 5
+ 11350 10105
= 11349 11351
all 11352
spec 74 9884 1370
spec 11353 51 11354
spec 11348 5505 11355
subst 11255 11263 11256 11345 11356
subst 11255 11256 11208 11261 11357
refl 11252
law 11359
subst 11254 11246 11208 11358 11360
+ 1 11249
= 11250 11362
= 11248 1
* 51 51
* 51 5505
+ 11365 11366
* 51 9860
+ 11365 11368
= 11369 1
+ 51 11366
+ 51 11368
= 11372 289
spec 56 5505 1370
refl 11371
law 11375
subst 11373 11366 5505 11374 11376
+ 1 11368
= 11369 11378
spec 56 51 1370
refl 11367
law 11381
subst 11379 11365 51 11380 11382
subst 11370 11371 11202 11377 11383
* 51 289
+ 11365 55
= 11385 11386
spec 10664 51 10665
spec 11387 5505 11388
subst 11364 11367 11202 11384 11389
refl 11247
law 11391
subst 11363 11245 11202 11390 11392
subst 11251 11252 11209 11361 11393
* 11204 1
+ 55 10196
= 11395 11396
spec 9409 9884 9410
spec 11397 11202 11398
subst 11207 11247 11209 11394 11399
subst 11207 11209 11196 11244 11400
* 11201 459
* 11204 11185
= 11403 11395
= 11185 1
+ 5505 51
+ 1 9860
= 11221 11407
spec 15 5505 1370
spec 11408 51 11409
s 5505
+ 9860 51
= 1 11412
= 11412 1
+ 5505 0
s 11415
+ 9860 0
s 11417
= 11418 193
add0 5505
law 11420
refl 11416
law 11422
subst 11419 11415 5505 11421 11423
addS 5505 0
law 11425
subst 11414 11416 11411 11424 11426
refl 11406
law 11428
subst 11413 11406 11411 11427 11429
= 11185 193
refl 459
law 11432
subst 11431 70 5505 11317 11433
subst 11405 11411 11406 11430 11434
subst 11405 11406 11202 11410 11435
refl 11402
law 11437
subst 11404 459 11202 11436 11438
* 1 11185
= 11198 11440
= 11197 1
+ 9884 51
spec 11259 51 11260
s 9884
+ 9862 51
= 1 11446
= 11446 1
+ 9884 0
s 11449
+ 9862 0
s 11451
= 11452 193
add0 9884
law 11454
refl 11450
law 11456
subst 11453 11449 9884 11455 11457
addS 9884 0
law 11459
subst 11448 11450 11445 11458 11460
refl 11443
law 11462
subst 11447 11443 11445 11461 11463
= 11197 193
spec 11315 5 11316
refl 464
law 11467
subst 11465 69 9884 11466 11468
subst 11442 11445 11443 11464 11469
subst 11442 11443 11201 11444 11470
refl 465
law 11472
subst 11441 464 11201 11471 11473
subst 11200 11402 11203 11439 11474
subst 11200 11203 11196 11401 11475
subst 11199 465 11196 11476 11473
+ 11195 51
+ 9860 9862
+ 11210 11479
+ 11480 51
= 11481 1
+ 51 11194
+ 11193 11483
+ 11210 289
+ 51 11219
= 11485 11486
* 17 9889
+ 11488 8
+ 11488 1
+ 5 11490
= 11489 11491
all 11492
spec 34 11193 1370
spec 11493 51 11494
spec 11487 11194 11495
+ 11194 51
+ 11193 11497
+ 11479 51
+ 11210 11499
= 11500 11219
= 11499 1
+ 5505 11201
+ 9860 289
= 11504 11236
spec 11228 51 11229
spec 11505 9884 11506
+ 5505 11443
+ 9860 11446
= 11509 11221
refl 11508
law 11511
subst 11510 11443 11201 11444 11512
+ 11479 1
+ 9860 11257
= 11514 11515
+ 5674 5
+ 11517 1
= 11518 11224
all 11519
spec 23 5505 1370
spec 11520 9884 11521
spec 11516 51 11522
subst 11502 11508 11503 11513 11523
subst 11502 11503 11483 11507 11524
refl 11498
law 11526
subst 11501 11497 11483 11525 11527
+ 11480 1
+ 11210 11514
= 11529 11530
+ 11488 5
+ 11532 1
= 11533 11489
all 11534
spec 23 11193 1370
spec 11535 11194 11536
spec 11531 51 11537
subst 11482 11498 11484 11528 11538
subst 11482 11484 11196 11496 11539
s 11195
= 1 11481
+ 11195 0
s 11543
+ 11480 0
s 11545
= 11546 193
add0 11195
law 11548
refl 11544
law 11550
subst 11547 11543 11195 11549 11551
addS 11195 0
law 11553
subst 11482 11544 11541 11552 11554
refl 11478
law 11556
subst 11542 11478 11541 11555 11557
= 11189 193
= 11188 1
* 1 9884
+ 11561 5
+ 1 11562
* 17 11563
* 5 9862
+ 11565 17
+ 5 11566
* 112 11567
= 11568 1
* 17 11562
+ 70 11570
* 112 11566
+ 148 11572
= 11573 1
+ 5505 11570
+ 9860 11572
= 11576 11221
= 11572 1
* 17 11561
+ 11579 69
* 112 11565
+ 11581 406
= 11582 1
+ 11193 69
+ 11210 406
= 11585 11219
refl 11584
law 11587
subst 11586 69 9884 11466 11588
+ 1 406
= 11582 11590
= 11581 1
* 17 9884
* 1 11593
* 5 10558
= 11595 59
= 10558 1
* 9884 17
spec 11331 17 11332
* 69 17
= 10564 1023
refl 11600
law 11602
subst 11601 69 9884 11466 11603
= 1 10564
* 406 1
* 112 70
= 11606 11607
spec 10108 5 10109
spec 11608 17 11609
subst 11605 11600 11593 11610 11603
subst 11597 11600 11598 11604 11611
subst 11597 11598 11192 11599 11612
refl 11594
law 11614
subst 11596 11593 11192 11613 11615
* 5505 9884
spec 11309 9884 11310
* 70 9884
* 148 9862
= 11620 9863
refl 11619
law 11622
subst 11621 70 5505 11317 11623
= 1 11620
spec 11292 9884 11322
subst 11625 11619 11579 11626 11623
subst 11592 11619 11617 11624 11627
subst 11592 11617 11594 11618 11628
subst 11592 11594 11193 11616 11629
refl 11580
law 11631
subst 11591 11579 11193 11630 11632
subst 11583 11584 11208 11589 11633
+ 11565 1
* 112 11635
+ 11581 311
= 11636 11637
spec 10078 11561 10079
spec 11638 5 11639
subst 11578 11580 11208 11634 11640
refl 11575
law 11642
subst 11577 11570 11208 11641 11643
+ 1 11572
= 11573 11645
refl 11571
law 11647
subst 11646 70 5505 11317 11648
subst 11574 11575 11214 11644 11649
spec 10078 1 10079
spec 9257 11562 11651
subst 11569 11571 11214 11650 11652
subst 11569 11214 11195 11231 11653
= 11188 311
= 11187 1
+ 11562 1
+ 11566 5
= 11658 1
+ 11561 13
+ 11565 8
+ 5 11635
= 11661 11662
* 17 9886
+ 11664 8
+ 11664 1
+ 5 11666
= 11665 11667
all 11668
spec 34 11561 1370
spec 11669 1 11670
spec 11663 5 11671
+ 11561 8
+ 11565 18
= 11674 11635
refl 11673
law 11676
subst 11675 8 13 9447 11677
+ 11566 1
+ 11565 25
= 11679 11680
+ 11664 5
+ 11682 1
= 11683 11665
all 11684
spec 23 11561 1370
spec 11685 5 11686
spec 11681 1 11687
subst 11659 11673 11660 11678 11688
subst 11659 11660 11563 11672 11689
= 11187 13
= 11186 1
* 5 11202
* 17 11205
= 11694 1
+ 5 11561
spec 8589 11561 8590
* 5 5505
+ 9241 11698
* 17 9860
+ 9244 11700
= 11701 1
+ 5 11698
+ 17 11700
= 11704 25
= 11700 1
* 64 17
spec 10178 17 10179
* 59 17
* 69 112
= 11710 1023
refl 11709
law 11712
subst 11711 59 64 11285 11713
= 1 11710
spec 84 17 11295
subst 11715 11709 11698 11716 11713
subst 11706 11709 11707 11714 11717
subst 11706 11707 11561 11708 11718
refl 11703
law 11720
subst 11705 11698 11561 11719 11721
+ 1 11700
= 11701 11723
refl 11699
law 11725
subst 11724 9241 5 3889 11726
subst 11702 11703 11696 11722 11727
spec 9273 5505 9274
subst 11695 11699 11696 11728 11729
subst 11695 11696 11562 11697 11730
= 11186 70
refl 460
law 11733
subst 11732 459 11202 11436 11734
subst 11692 11693 11562 11731 11735
refl 461
law 11737
subst 11691 460 11562 11736 11738
subst 11656 11657 11563 11690 11739
refl 462
law 11741
subst 11655 461 11563 11740 11742
subst 11560 11564 11195 11654 11743
refl 463
law 11745
subst 11559 462 11195 11744 11746
subst 11190 11541 11478 11558 11747
subst 11190 11478 11196 11540 11748
subst 11190 11196 465 11477 11749
gen 11750
gen 11751
gen 11752
mp 469 11184 11753
intro 11754
* 5925 5
* 6553 1
s 11757
= 11756 11758
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
= 58 252
imp 11766 89
all 11767
spec 7318 193 1370
spec 293 1 1370
mp 293 11769 11770
= 113 127
imp 11772 89
all 11773
imp 11774 89
imp 692 186
imp 7170 11776
spec 10841 17 10842
spec 11777 112 11778
+ 193 5
= 11780 17
spec 478 5 1370
+ 6 17
= 11783 1
+ 51 13
+ 168 5
= 1 11786
= 11786 1
+ 4148 5
= 11789 1
+ 51 18
= 11791 289
refl 10695
law 11793
subst 11792 8 13 9447 11794
+ 4148 1
+ 51 25
= 11796 11797
spec 11240 5 11241
spec 11798 1 11799
subst 11790 10695 11785 11795 11800
= 11786 13
= 168 1
+ 5 51
spec 8589 51 8590
= 1 4176
= 4176 1
+ 5 0
s 11808
= 4184 193
add0 5
law 11811
refl 11809
law 11813
subst 11810 11808 5 11812 11814
addS 5 0
law 11816
subst 11807 11809 6 11815 11817
refl 11804
law 11819
subst 11806 11804 6 11818 11820
subst 11803 11804 9405 11805 11821
refl 7
law 11823
subst 11802 6 9405 11822 11824
subst 11788 11238 11785 11801 11825
subst 11787 7 11785 11826 11824
+ 289 5
spec 11240 1 11241
spec 11239 5 11829
= 11783 42
= 6 1
+ 1 51
spec 15 1 1370
spec 14 51 11834
= 1 11804
= 11804 1
+ 1 0
s 11838
= 11809 193
add0 1
law 11841
refl 11839
law 11843
subst 11840 11838 1 11842 11844
addS 1 0
law 11846
subst 11837 11839 193 11845 11847
refl 11833
law 11849
subst 11836 11833 193 11848 11850
subst 11832 11833 289 11835 11851
refl 11780
law 11853
subst 11831 193 289 11852 11854
subst 11784 11828 11785 11830 11855
subst 11784 11785 7 11827 11856
subst 11784 7 17 1370 11857
mp 11781 11782 11858
intro 11859
mp 480 11779 11860
mp 11775 11861 1370
mp 8611 11771 11862
* 7464 5
s 11107
= 11864 11865
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
* 5925 1
* 5924 5924
* 5924 11874
s 11875
= 11873 11876
imp 11877 89
all 11878
= 289 5924
imp 11880 89
all 11881
imp 11882 89
spec 404 437 1370
= 289 625
imp 11885 89
all 11886
imp 11887 89
imp 302 11888
imp 8762 11889
spec 309 168 1370
spec 11890 252 11891
mp 8758 11892 8793
mp 2445 11893 1370
mp 11883 11884 11894
* 620 747
s 11896
* 11897 5
s 11092
= 11898 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
* 618 17
* 618 7463
* 11907 11908
+ 11909 5
* 7464 11910
= 11911 11865
imp 11912 89
all 11913
imp 11914 89
* 356 5924
* 3487 11916
+ 11917 1
spec 11904 11918 1370
* 5925 11918
* 6553 11917
s 11921
= 11920 11922
spec 11913 11917 1370
= 11911 1
* 5925 11917
+ 11926 11873
* 7464 11909
+ 11928 11864
= 11929 1
+ 11926 11876
* 7463 7463
* 7463 11932
s 11933
+ 11928 11934
= 11935 1
* 570 11917
s 11937
+ 11926 11938
* 6491 11909
s 11940
+ 11928 11941
= 11942 1
+ 5925 570
* 11944 11917
s 11945
+ 7464 6491
* 11947 11909
s 11948
* 1 11909
s 11950
= 11949 11951
= 1 6582
= 6582 1
+ 356 168
* 11955 569
s 11956
+ 618 356
* 11958 576
s 11959
= 11960 1
+ 5924 570
s 11962
= 1 11947
+ 7464 1
+ 7463 1
s 11966
= 11965 11967
spec 11 5924 1370
spec 11968 570 11969
refl 11944
law 11971
subst 11964 11944 11963 11970 11972
= 11960 193
* 11958 1
+ 628 361
= 11975 11976
+ 620 5
* 11978 1
+ 8050 59
= 11979 11980
all 11981
spec 80 356 1370
spec 11982 168 11983
spec 11977 569 11984
refl 11957
law 11986
subst 11974 11956 11962 11985 11987
subst 11961 11963 11944 11973 11988
s 3971
= 6582 11990
+ 356 17
s 11992
= 1 11958
addS 356 17
law 11995
refl 11955
law 11997
subst 11994 11955 11993 11996 11998
= 620 193
+ 618 112
= 1 12001
refl 11992
law 12003
subst 12002 11992 127 1370 12004
refl 618
law 12006
subst 12000 127 11992 12005 12007
subst 9416 11993 11955 11999 12008
refl 6553
law 12010
subst 11991 618 11955 12009 12011
subst 11954 11957 11944 11989 12012
subst 11953 6553 11944 12013 12011
refl 11946
law 12015
subst 11952 11944 6553 12014 12016
+ 11926 11937
s 12018
+ 11928 11940
s 12020
= 12021 193
= 1 11948
* 11947 1
* 7464 1
* 6491 1
+ 12025 12026
= 12024 12027
+ 11897 5
* 12029 1
* 11897 1
+ 12031 59
= 12030 12032
all 12033
spec 80 5925 1370
spec 12034 570 12035
spec 12028 11917 12036
refl 11945
law 12038
subst 12023 11945 12018 12037 12039
refl 12019
law 12041
subst 12022 12018 11945 12040 12042
addS 11926 11937
law 12044
subst 11943 12019 11946 12043 12045
subst 11943 11946 11922 12017 12046
+ 11928 193
= 11935 12048
= 1 11940
= 11940 1
* 168 3487
* 569 11916
* 12052 12053
* 576 11908
* 1 12055
= 12056 11933
* 356 11907
= 1 12058
= 12058 1
* 168 5
* 356 12061
* 356 17
* 618 12063
= 12064 628
refl 12062
law 12066
subst 12065 12061 569 1370 12067
+ 11565 9860
+ 9884 12069
+ 5 12070
= 1 12064
= 12064 1
+ 5 9884
* 4150 12074
* 4206 9867
= 12076 1
+ 12074 12069
+ 9867 1
+ 17 11257
= 12079 12080
spec 9147 9884 9148
spec 12081 12069 12082
* 51 12074
* 112 12074
+ 12084 12085
* 51 9867
* 127 9867
+ 12087 12088
= 12089 1
+ 12074 12085
+ 9867 12088
= 12092 12079
= 12088 1
+ 9860 11565
+ 1 5674
= 11225 12096
spec 15 9860 1370
spec 12097 11565 12098
* 112 9884
+ 148 12100
* 127 9862
+ 146 12102
= 12103 1
+ 9860 12100
+ 5674 12102
= 12106 11225
= 12102 1
* 5 406
* 17 3796
= 12110 70
refl 12109
law 12112
subst 12111 406 9862 10265 12113
* 9860 17
* 5674 1
* 17 3359
= 12116 12117
spec 11293 112 11294
spec 12118 17 12119
* 148 17
* 146 112
= 12122 1023
refl 12121
law 12124
subst 12123 148 9860 10593 12125
= 1 12122
* 146 1
* 127 70
= 12128 12129
spec 4097 5 4098
spec 12130 17 12131
subst 12127 12121 12100 12132 12125
subst 12108 12121 12115 12126 12133
subst 12108 12115 12109 12120 12134
subst 12108 12109 11565 12114 12135
refl 12105
law 12137
subst 12107 12100 11565 12136 12138
+ 1 12102
= 12103 12140
refl 12101
law 12142
subst 12141 148 9860 10593 12143
subst 12104 12105 12095 12139 12144
* 127 25
+ 146 3359
= 12146 12147
* 252 8
+ 4093 3364
= 12149 12150
all 12151
spec 74 112 1370
spec 12152 5 12153
spec 12148 9884 12154
subst 12094 12101 12095 12145 12155
subst 12094 12095 12069 12099 12156
refl 12091
law 12158
subst 12093 12085 12069 12157 12159
+ 1 12088
= 12089 12161
= 12087 1
* 51 9884
+ 218 12164
+ 4915 10639
= 12166 1
+ 5 12164
+ 17 10639
= 12169 25
spec 56 9884 1370
refl 12168
law 12172
subst 12170 12164 9884 12171 12173
+ 1 10639
= 12166 12175
refl 12165
law 12177
subst 12176 218 5 10653 12178
subst 12167 12168 12074 12174 12179
spec 10660 9884 10666
subst 12163 12165 12074 12180 12181
refl 12086
law 12183
subst 12162 12084 12074 12182 12184
subst 12090 12091 12078 12160 12185
spec 10760 12074 10761
subst 12077 12086 12078 12186 12187
subst 12077 12078 12071 12083 12188
* 4150 12061
* 4206 12063
= 12191 10758
= 12063 1
* 4148 5
* 4150 17
= 12195 1
+ 218 69
+ 4915 406
= 12198 1
+ 5 69
+ 17 406
= 12201 25
refl 12200
law 12203
subst 12202 69 9884 11466 12204
= 12198 11590
refl 12197
law 12207
subst 12206 218 5 10653 12208
subst 12199 12200 12074 12205 12209
= 10740 10743
spec 9409 17 9410
spec 12211 5 12212
subst 12196 12197 12074 12210 12213
= 12063 5505
refl 12061
law 12216
subst 12215 168 4148 4196 12217
subst 12193 12194 12074 12214 12218
refl 12190
law 12220
subst 12192 12061 12074 12219 12221
* 1 12063
= 12064 12223
subst 12224 356 4150 10239 12067
subst 12073 12190 12075 12222 12225
subst 12073 12075 12071 12189 12226
subst 12072 12062 12071 12227 12067
+ 5 9860
* 4148 12229
+ 17 5674
* 4150 12231
= 12232 1
+ 9884 11565
+ 12229 12234
+ 9862 11664
+ 12231 12236
= 12237 1
+ 9860 12234
+ 5 12239
+ 5674 12236
+ 17 12241
= 12242 25
= 12241 1
+ 9884 12095
+ 5674 11664
+ 9862 12246
= 12247 11257
refl 12245
law 12249
subst 12248 12095 12069 12099 12250
+ 5674 11257
+ 9862 11225
= 12252 12253
+ 854 8
+ 854 1
+ 5 12256
= 12255 12257
all 12258
spec 34 9860 1370
spec 12259 9884 12260
spec 12254 11565 12261
subst 12244 12245 12070 12251 12262
refl 12240
law 12264
subst 12243 12239 12070 12263 12265
+ 12231 1
+ 17 11225
= 12267 12268
spec 9147 9860 9148
spec 12269 12234 12270
subst 12238 12240 12071 12266 12271
* 51 12229
* 17 12229
+ 12273 12274
* 51 12231
* 112 12231
+ 12276 12277
= 12278 1
+ 12229 12274
+ 12231 12277
= 12281 12267
= 12277 1
+ 69 11700
* 112 5674
+ 406 12285
= 12286 1
+ 9884 11700
+ 9862 12285
= 12289 11257
= 12285 1
* 9884 112
spec 11331 112 11332
* 406 127
= 12294 3286
refl 11710
law 12296
subst 12295 69 9884 11466 12297
= 1 12294
spec 11608 112 11609
subst 12299 11710 11700 12300 12297
subst 12291 11710 12292 12298 12301
subst 12291 12292 11565 12293 12302
refl 12288
law 12304
subst 12290 11700 11565 12303 12305
+ 1 12285
= 12286 12307
refl 12284
law 12309
subst 12308 69 9884 11466 12310
subst 12287 12288 12234 12306 12311
* 112 25
+ 406 311
= 12313 12314
spec 10078 5 10079
spec 12315 9860 12316
subst 12283 12284 12234 12312 12317
refl 12280
law 12319
subst 12282 12274 12234 12318 12320
+ 1 12277
= 12278 12322
= 12276 1
+ 218 11368
* 51 5674
+ 4915 12326
= 12327 1
+ 5 11368
+ 17 12326
= 12330 25
spec 56 9860 1370
refl 12329
law 12333
subst 12331 11368 9860 12332 12334
+ 1 12326
= 12327 12336
refl 12325
law 12338
subst 12337 218 5 10653 12339
subst 12328 12329 12229 12335 12340
spec 10660 9860 10666
subst 12324 12325 12229 12341 12342
refl 12275
law 12344
subst 12323 12273 12229 12343 12345
subst 12279 12280 12235 12321 12346
spec 12211 12229 12212
subst 12233 12275 12235 12347 12348
subst 12233 12235 12071 12272 12349
* 4148 3487
* 4150 11907
= 12352 10740
= 11907 1
* 4150 5
* 4206 17
= 12356 1
+ 218 148
+ 4915 146
= 12359 1
+ 5 148
+ 17 146
= 12362 25
refl 12361
law 12364
subst 12363 148 9860 10593 12365
+ 1 146
= 12359 12367
refl 12358
law 12369
subst 12368 218 5 10653 12370
subst 12360 12361 12229 12366 12371
spec 10760 5 10761
subst 12357 12358 12229 12372 12373
= 11907 5505
refl 3487
law 12376
subst 12375 356 4150 10239 12377
subst 12354 12355 12229 12374 12378
refl 12351
law 12380
subst 12353 3487 12229 12379 12381
* 1 11907
= 12058 12383
refl 12052
law 12385
subst 12384 168 4148 4196 12386
subst 12060 12351 12230 12382 12387
subst 12060 12230 12071 12350 12388
subst 12060 12071 12062 12228 12389
subst 12060 12062 5924 12068 12390
subst 12059 12052 5924 12391 12386
* 7463 1
= 12393 11933
= 1 12055
= 12055 1
* 569 356
* 12397 5924
* 576 618
* 12399 7463
* 1 7463
= 12400 12401
* 576 1
= 12403 3971
spec 66 569 1370
spec 12404 356 12405
refl 12398
law 12407
subst 12402 12397 5924 12406 12408
= 1 12400
* 12399 1
* 576 628
= 12411 12412
* 747 5
* 12414 1
* 747 59
= 12415 12416
all 12417
spec 86 569 1370
spec 12418 356 12419
spec 12413 5924 12420
subst 12410 12398 12053 12421 12408
subst 12396 12398 11874 12409 12422
refl 12053
law 12424
subst 12395 12053 11874 12423 12425
refl 11875
law 12427
subst 12394 11874 12053 12426 12428
subst 12057 5924 12052 12392 12429
* 11907 1
* 6491 12431
* 12058 12403
= 12432 12433
* 6537 59
* 747 1
* 625 12436
= 12435 12437
all 12438
* 4829 59
* 996 70
= 12440 12441
all 12442
all 12443
spec 412 168 1370
spec 12444 569 12445
spec 12439 3487 12446
spec 12434 11916 12447
subst 12051 12054 11875 12430 12448
refl 11937
law 12450
subst 12050 11937 11875 12449 12451
refl 11931
law 12453
subst 12049 11875 11937 12452 12454
subst 11936 11939 11922 12047 12455
+ 11928 1
= 11929 12457
refl 11927
law 12459
subst 12458 11873 11876 1370 12460
subst 11930 11931 11922 12456 12461
+ 11909 1
* 7464 12463
+ 11928 12025
= 12464 12465
* 11897 8
+ 11898 12031
= 12467 12468
all 12469
spec 74 5925 1370
spec 12470 11917 12471
spec 12466 1 12472
subst 11925 11927 11922 12462 12473
mp 11923 11924 12474
intro 12475
mp 11915 11919 12476
intro 12477
mp 11906 1370 12478
intro 12479
gen 12480
mp 11879 11895 12481
intro 12482
dne 12483
mp 11872 1370 12484
intro 12485
gen 12486
mp 11768 11863 12487
intro 12488
dne 12489
mp 11765 1370 12490
intro 12491
gen 12492
mp 435 1370 12493
intro 12494
dne 12495
intro 12496
intro 12497
intro 12498
intro 12499
gen 12500
gen 12501
gen 12502
gen 12503
mp 458 11755 12504
intro 12505
* 3796 69
= 12507 1
* 112 83
* 112 69
* 127 12510
= 12511 1
* 112 10177
* 146 148
= 1 12514
spec 12130 70 12131
refl 408
law 12517
subst 12515 408 12513 12516 12518
= 12511 3359
= 12510 1
* 17 148
= 1 12522
= 12522 1
= 12522 70
refl 10177
law 12526
subst 12525 70 5505 11317 12527
subst 12524 11698 11561 11719 12528
subst 12523 10177 11561 12529 12527
* 17 64
= 12100 1
* 1 69
= 12109 59
refl 12533
law 12535
subst 12534 69 9884 11466 12536
* 5505 5
spec 11309 5 11310
* 70 5
= 12121 5505
refl 12540
law 12542
subst 12541 70 5505 11317 12543
= 1 12121
spec 11292 5 11322
subst 12545 12540 12531 12546 12543
subst 12532 12540 12538 12544 12547
subst 12532 12538 12533 12539 12548
subst 12532 12533 11561 12537 12549
= 12510 311
refl 83
law 12552
subst 12551 59 64 11285 12553
subst 12521 12531 11561 12550 12554
subst 12521 11561 10177 12530 12555
refl 12509
law 12557
subst 12520 83 10177 12556 12558
subst 12512 12513 408 12519 12559
spec 10573 59 10574
subst 12508 12509 408 12560 12561
gen 12562
gen 12563
gen 12564
gen 12565
mp 413 12506 12566
intro 12567
spec 395 1 1370
mp 302 12569 1370
* 168 1
* 17 11191
s 12572
= 12571 12573
imp 12574 89
all 12575
imp 12576 89
s 59
* 6 12578
= 12579 399
spec 12575 12578 1370
s 64
* 193 12582
* 1 1
* 1 12584
s 12585
= 12583 12586
subst 2199 5 193 1370 2314
* 6 5
s 12589
* 6171 12590
= 12591 1
+ 12584 12585
+ 12584 12593
+ 12584 12594
+ 1 12595
+ 1 12596
+ 1 12597
+ 51 12598
+ 51 12599
* 193 193
* 193 12601
s 12602
* 6 6
* 6 12604
s 12605
= 1 12606
= 12606 1
+ 12599 51
+ 397 398
+ 397 12610
+ 397 12611
+ 5 12612
+ 5 12613
+ 5 12614
+ 51 12615
+ 12616 51
= 12617 1
+ 12598 51
+ 51 12619
+ 12615 51
+ 51 12621
= 12622 289
= 12621 1
+ 51 12597
+ 1 12625
spec 10696 12597 10698
+ 12597 51
+ 1 12628
+ 12614 51
+ 5 12630
= 12631 8
= 12630 1
+ 51 12596
+ 1 12634
spec 10696 12596 10698
+ 12596 51
+ 1 12637
+ 12613 51
+ 5 12639
= 12640 8
= 12639 1
+ 51 12595
+ 1 12643
spec 10696 12595 10698
+ 12595 51
+ 1 12646
+ 12612 51
+ 5 12648
= 12649 8
= 12648 1
+ 51 12594
+ 12584 12652
+ 397 289
+ 397 1
+ 51 12655
= 12654 12656
+ 11191 8
+ 11191 1
+ 5 12659
= 12658 12660
all 12661
spec 34 12584 1370
spec 12662 51 12663
spec 12657 12594 12664
+ 12594 51
+ 12584 12666
+ 12611 51
+ 397 12668
= 12669 12655
= 12668 1
+ 51 12593
+ 12584 12672
spec 12657 12593 12664
+ 12593 51
+ 12584 12675
+ 12610 51
+ 397 12677
= 12678 12655
= 12677 1
+ 51 12585
+ 12584 12681
spec 12657 12585 12664
+ 12585 51
+ 12584 12684
+ 398 51
+ 397 12686
= 12687 12655
+ 398 1
+ 1 398
= 12689 12690
spec 15 12585 1370
spec 12691 51 12692
refl 12685
law 12694
subst 12688 12684 12681 12693 12695
+ 12610 1
+ 397 12689
= 12697 12698
+ 11191 5
+ 12700 1
= 12701 12658
all 12702
spec 23 12584 1370
spec 12703 12585 12704
spec 12699 51 12705
subst 12680 12685 12682 12696 12706
subst 12680 12682 12672 12683 12707
refl 12676
law 12709
subst 12679 12675 12672 12708 12710
+ 12611 1
+ 397 12697
= 12712 12713
spec 12703 12593 12704
spec 12714 51 12715
subst 12671 12676 12673 12711 12716
subst 12671 12673 12652 12674 12717
refl 12667
law 12719
subst 12670 12666 12652 12718 12720
+ 12612 1
+ 397 12712
= 12722 12723
spec 12703 12594 12704
spec 12724 51 12725
subst 12651 12667 12653 12721 12726
subst 12651 12653 12643 12665 12727
refl 12647
law 12729
subst 12650 12646 12643 12728 12730
+ 12613 1
+ 5 12722
= 12732 12733
spec 22 12595 9190
spec 12734 51 12735
subst 12642 12647 12644 12731 12736
subst 12642 12644 12634 12645 12737
refl 12638
law 12739
subst 12641 12637 12634 12738 12740
+ 12614 1
+ 5 12732
= 12742 12743
spec 22 12596 9190
spec 12744 51 12745
subst 12633 12638 12635 12741 12746
subst 12633 12635 12625 12636 12747
refl 12629
law 12749
subst 12632 12628 12625 12748 12750
+ 12615 1
+ 5 12742
= 12752 12753
spec 22 12597 9190
spec 12754 51 12755
subst 12624 12629 12626 12751 12756
subst 12624 12626 12599 12627 12757
refl 12620
law 12759
subst 12623 12619 12599 12758 12760
+ 12616 1
+ 51 12752
= 12762 12763
spec 11240 12598 11241
spec 12764 51 12765
subst 12618 12620 12600 12761 12766
s 12599
= 1 12617
+ 12599 0
s 12770
+ 12616 0
s 12772
= 12773 193
add0 12599
law 12775
refl 12771
law 12777
subst 12774 12770 12599 12776 12778
addS 12599 0
law 12780
subst 12618 12771 12768 12779 12781
refl 12609
law 12783
subst 12769 12609 12768 12782 12784
= 12606 193
= 12605 1
+ 1 12584
+ 1 12788
+ 51 12789
* 289 12790
+ 5 397
+ 5 12792
+ 51 12793
* 9405 12794
= 12795 1
+ 1 12594
+ 12790 12797
+ 5 12611
+ 12794 12799
= 12800 1
+ 12789 12797
+ 51 12802
+ 12793 12799
+ 51 12804
= 12805 289
= 12804 1
+ 12788 12797
+ 1 12808
+ 12792 12799
+ 5 12810
= 12811 8
= 12810 1
+ 12584 12797
+ 1 12814
+ 397 12799
+ 5 12816
= 12817 8
+ 397 8
+ 5 12655
= 12819 12820
spec 12662 1 12663
spec 12821 12594 12822
refl 12815
law 12824
subst 12818 12814 12596 12823 12825
+ 12792 1
= 12827 12820
spec 22 12584 9190
spec 12828 12797 12829
subst 12813 12815 12597 12826 12830
refl 12809
law 12832
subst 12812 12808 12597 12831 12833
+ 12793 1
+ 5 12827
= 12835 12836
spec 22 12788 9190
spec 12837 12797 12838
subst 12807 12809 12598 12834 12839
refl 12803
law 12841
subst 12806 12802 12598 12840 12842
+ 12794 1
+ 51 12835
= 12844 12845
spec 11240 12789 11241
spec 12846 12797 12847
subst 12801 12803 12599 12843 12848
* 51 12790
* 1 12790
+ 12850 12851
* 51 12794
* 5 12794
+ 12853 12854
= 12855 1
+ 12790 12851
+ 12794 12854
= 12858 12844
= 12854 1
* 1 12789
+ 52 12861
* 5 12793
+ 9241 12863
= 12864 1
+ 1 12861
+ 5 12863
= 12867 8
= 12863 1
* 1 12788
+ 12584 12870
* 5 12792
+ 397 12872
= 12873 12655
* 5 8
+ 397 59
= 12875 12876
spec 73 1 9294
spec 12877 12584 12878
refl 12871
law 12880
subst 12874 12870 12593 12879 12881
spec 12877 12788 12878
subst 12869 12871 12594 12882 12883
refl 12866
law 12885
subst 12868 12861 12594 12884 12886
+ 1 12863
= 12864 12888
refl 12862
law 12890
subst 12889 52 1 9302 12891
subst 12865 12866 12797 12887 12892
spec 9309 12789 9310
subst 12860 12862 12797 12893 12894
refl 12857
law 12896
subst 12859 12851 12797 12895 12897
+ 1 12854
= 12855 12899
= 12853 1
* 51 12789
+ 11365 12902
* 51 12793
+ 11365 12904
= 12905 1
+ 51 12902
+ 51 12904
= 12908 289
= 12904 1
* 51 12788
+ 55 12911
* 51 12792
+ 218 12913
= 12914 1
+ 1 12911
+ 5 12913
= 12917 8
= 12913 1
* 51 12584
+ 55 12920
* 51 397
+ 218 12922
= 12923 1
+ 1 12920
+ 5 12922
= 12926 8
spec 56 12584 1370
refl 12925
law 12929
subst 12927 12920 12584 12928 12930
+ 1 12922
= 12923 12932
refl 12921
law 12934
subst 12933 55 1 9791 12935
subst 12924 12925 12788 12931 12936
spec 10664 1 10665
spec 10663 12584 12938
subst 12919 12921 12788 12937 12939
refl 12916
law 12941
subst 12918 12911 12788 12940 12942
+ 1 12913
= 12914 12944
refl 12912
law 12946
subst 12945 55 1 9791 12947
subst 12915 12916 12789 12943 12948
spec 10663 12788 12938
subst 12910 12912 12789 12949 12950
refl 12907
law 12952
subst 12909 12902 12789 12951 12953
+ 1 12904
= 12905 12955
refl 12903
law 12957
subst 12956 11365 51 11380 12958
subst 12906 12907 12790 12954 12959
spec 11387 12789 11388
subst 12901 12903 12790 12960 12961
refl 12852
law 12963
subst 12900 12850 12790 12962 12964
subst 12856 12857 12798 12898 12965
spec 9409 1 9410
spec 9408 12790 12967
subst 12796 12852 12798 12966 12968
subst 12796 12798 12599 12849 12969
* 289 12601
* 9405 12604
= 12972 9406
= 12604 1
* 289 289
* 9405 9405
= 12976 1
+ 289 12788
spec 11239 12788 11829
* 1 289
+ 11385 12980
* 51 9405
* 5 9405
+ 12982 12983
= 12984 1
+ 289 12980
+ 9405 12983
= 12987 11238
= 12983 1
+ 52 12584
+ 9241 397
+ 1 397
= 12991 12992
refl 12990
law 12994
subst 12993 52 1 9302 12995
spec 9309 1 9310
subst 12989 12990 12788 12996 12997
refl 12986
law 12999
subst 12988 12980 12788 12998 13000
+ 1 12983
= 12984 13002
= 12982 1
+ 11365 218
= 13005 1
+ 51 55
+ 51 218
= 13008 289
refl 13007
law 13010
subst 13009 55 1 9791 13011
+ 1 218
= 13005 13013
refl 11386
law 13015
subst 13014 11365 51 11380 13016
subst 13006 13007 289 13012 13017
spec 11387 1 11388
subst 13004 11386 289 13018 13019
refl 12981
law 13021
subst 13003 11385 289 13020 13022
subst 12985 12986 12978 13001 13023
spec 9408 289 12967
subst 12977 12981 12978 13024 13025
subst 12977 12978 12790 12979 13026
* 289 193
* 9405 6
= 13029 9406
refl 13028
law 13031
subst 13030 193 289 11852 13032
* 1 6
= 12604 13034
refl 12601
law 13036
subst 13035 193 289 11852 13037
subst 12974 13028 12975 13033 13038
subst 12974 12975 12790 13027 13039
refl 12971
law 13041
subst 12973 12601 12790 13040 13042
* 1 12604
= 12605 13044
refl 12602
law 13046
subst 13045 193 289 11852 13047
subst 12787 12971 12791 13043 13048
subst 12787 12791 12599 12970 13049
refl 12603
law 13051
subst 12786 12602 12599 13050 13052
subst 12608 12768 12609 12785 13053
subst 12608 12609 12600 12767 13054
subst 12607 12603 12600 13055 13052
+ 51 289
+ 51 12788
* 13057 13058
+ 51 9405
+ 51 12792
* 13060 13061
= 13062 1
+ 1 12797
+ 51 13064
+ 13058 13065
+ 5 12799
+ 51 13067
+ 13061 13068
= 13069 1
+ 12788 13065
+ 51 13071
+ 12792 13068
+ 51 13073
= 13074 289
= 13073 1
+ 12584 13065
+ 1 13077
+ 397 13068
+ 5 13079
= 13080 8
= 13079 1
+ 12584 13064
+ 51 13083
+ 397 13067
+ 51 13085
= 13086 289
= 13085 1
spec 12821 12797 12822
subst 13088 12815 12597 12826 13089
refl 13084
law 13091
subst 13087 13083 12597 13090 13092
spec 12657 13064 12664
subst 13082 13084 12625 13093 13094
refl 13078
law 13096
subst 13081 13077 12625 13095 13097
spec 12828 13065 12829
subst 13076 13078 12626 13098 13099
subst 13076 12626 12599 12627 13100
refl 13072
law 13102
subst 13075 13071 12599 13101 13103
+ 13061 1
+ 51 12827
= 13105 13106
spec 11240 12788 11241
spec 13107 13065 13108
subst 13070 13072 12600 13104 13109
* 51 13058
* 289 13058
+ 13111 13112
* 51 13061
* 9405 13061
+ 13114 13115
= 13116 1
+ 13058 13112
+ 13061 13115
= 13119 13105
= 13115 1
+ 1 12593
+ 13058 13122
+ 5 12610
+ 13061 13124
= 13125 1
+ 12788 13122
+ 51 13127
+ 12792 13124
+ 51 13129
= 13130 289
= 13129 1
+ 12584 13122
+ 1 13133
+ 397 13124
+ 5 13135
= 13136 8
spec 12821 12593 12822
refl 13134
law 13139
subst 13137 13133 12797 13138 13140
spec 12828 13122 12829
subst 13132 13134 13064 13141 13142
refl 13128
law 13144
subst 13131 13127 13064 13143 13145
spec 13107 13122 13108
subst 13126 13128 13065 13146 13147
* 1 13058
+ 13111 13149
* 5 13061
+ 13114 13151
= 13152 1
+ 13058 13149
+ 13061 13151
= 13155 13105
= 13151 1
+ 52 12870
+ 9241 12872
= 13159 1
+ 1 12870
+ 5 12872
= 13162 8
refl 13161
law 13164
subst 13163 12870 12593 12879 13165
+ 1 12872
= 13159 13167
refl 13158
law 13169
subst 13168 52 1 9302 13170
subst 13160 13161 13122 13166 13171
spec 9309 12788 9310
subst 13157 13158 13122 13172 13173
refl 13154
law 13175
subst 13156 13149 13122 13174 13176
+ 1 13151
= 13152 13178
= 13114 1
+ 11365 12911
+ 11365 12913
= 13182 1
+ 51 12911
+ 51 12913
= 13185 289
refl 13184
law 13187
subst 13186 12911 12788 12940 13188
= 13182 12944
refl 13181
law 13191
subst 13190 11365 51 11380 13192
subst 13183 13184 13058 13189 13193
spec 11387 12788 11388
subst 13180 13181 13058 13194 13195
refl 13150
law 13197
subst 13179 13111 13058 13196 13198
subst 13153 13154 13123 13177 13199
spec 9408 13058 12967
subst 13121 13150 13123 13200 13201
subst 13121 13123 13065 13148 13202
refl 13118
law 13204
subst 13120 13112 13065 13203 13205
+ 1 13115
= 13116 13207
refl 13113
law 13209
subst 13208 13111 13058 13196 13210
subst 13117 13118 13066 13206 13211
* 13060 1
+ 55 9406
= 13213 13214
spec 9409 289 9410
spec 13215 13058 13216
subst 13063 13113 13066 13212 13217
subst 13063 13066 12600 13110 13218
* 193 1
s 13220
* 13057 13221
* 13060 12590
= 13223 13213
= 12590 1
+ 12788 51
+ 12792 51
= 13227 1
+ 51 12584
+ 1 13229
spec 10696 12584 10698
+ 12584 51
+ 1 13232
+ 397 51
+ 5 13234
= 13235 8
= 12655 12992
spec 15 12584 1370
spec 13237 51 13238
refl 13233
law 13240
subst 13236 13232 13229 13239 13241
spec 12828 51 12829
subst 13228 13233 13230 13242 13243
subst 13228 13230 13058 13231 13244
s 12788
= 1 13227
+ 12788 0
s 13248
+ 12792 0
s 13250
= 13251 193
add0 12788
law 13253
refl 13249
law 13255
subst 13252 13248 12788 13254 13256
addS 12788 0
law 13258
subst 13228 13249 13246 13257 13259
refl 13226
law 13261
subst 13247 13226 13246 13260 13262
= 12590 193
= 12589 1
* 289 1
* 9405 5
= 13267 1
+ 55 12584
+ 218 397
= 13270 12992
refl 13269
law 13272
subst 13271 55 1 9791 13273
spec 9408 1 12967
subst 13268 13269 12788 13274 13275
= 12589 64
refl 13220
law 13278
subst 13277 193 289 11852 13279
subst 13265 13266 12788 13276 13280
refl 13221
law 13282
subst 13264 13220 12788 13281 13283
subst 13225 13246 13226 13263 13284
subst 13225 13226 13058 13245 13285
refl 13222
law 13287
subst 13224 13221 13058 13286 13288
* 1 12590
= 12591 13290
s 193
= 6171 1
+ 289 51
+ 9405 51
= 13295 1
+ 51 11833
+ 51 11804
= 13298 289
refl 13297
law 13300
subst 13299 11833 289 11835 13301
spec 11239 51 11829
subst 13296 13297 13057 13302 13303
s 289
= 1 13295
+ 289 0
s 13307
+ 9405 0
s 13309
= 13310 193
add0 289
law 13312
refl 13308
law 13314
subst 13311 13307 289 13313 13315
addS 289 0
law 13317
subst 13296 13308 13305 13316 13318
refl 13294
law 13320
subst 13306 13294 13305 13319 13321
= 6171 193
refl 13292
law 13324
subst 13323 193 289 11852 13325
subst 13293 13305 13294 13322 13326
subst 13293 13294 13057 13304 13327
* 13292 13221
refl 13329
law 13330
subst 13291 13292 13057 13328 13331
subst 12592 13222 13059 13289 13332
subst 12592 13059 12600 13219 13333
subst 12592 12600 12603 13056 13334
subst 12587 193 5 12588 13335
mp 12580 12581 13336
intro 13337
mp 12577 1370 13338
intro 13339
gen 13340
mp 196 12570 13341
intro 13342
dne 13343
intro 13344
gen 13345
mp 405 12568 13346
intro 13347
spec 198 1 1370
mp 302 3184 1370
mp 2077 13350 3194
intro 13351
mp 192 13349 13352
intro 13353
gen 13354
mp 396 13348 13355
intro 13356
imp 383 89
all 13358
= 7845 17
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 673 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
* 193 5
spec 373 13370 1370
spec 13369 17 13371
imp 681 89
all 13373
imp 13374 89
spec 13373 1 1370
imp 7852 681
* 438 1
+ 13378 5
= 13379 569
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 5639 13384
imp 13385 89
imp 13386 5648
all 13387
= 376 576
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 242 13393
imp 13394 89
= 576 244
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 242 13400
imp 13401 89
imp 13395 13402
all 13403
all 13404
spec 387 112 1370
spec 13405 17 13406
spec 13388 5 13407
spec 13377 1 13408
mp 383 13409 1370
mp 251 13376 13410
intro 13411
mp 13375 1370 13412
intro 13413
gen 13414
mp 13359 13372 13415
intro 13416
dne 13417
gen 13418
gen 13419
gen 13420
mp 394 13357 13421
intro 13422
mp 382 1370 7991
intro 13424
dne 13425
mp 242 1370 13426
mp 380 1370 1370
intro 13428
intro 13429
mp 382 1370 13430
intro 13431
dne 13432
spec 521 1 1370
= 252 1
= 1 8004
subst 13436 376 127 1370 8012
subst 13435 376 244 8013 13437
mp 245 13434 13438
intro 13439
mp 523 1370 13440
intro 13441
gen 13442
mp 379 13433 13443
intro 13444
dne 13445
mp 248 13427 13446
intro 13447
intro 13448
gen 13449
gen 13450
gen 13451
gen 13452
mp 388 13423 13453
intro 13454
= 362 168
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 360 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 372 13465
all 13466
= 7 168
imp 13468 89
all 13469
imp 13470 89
+ 12571 5
= 13472 0
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 13471 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
ind 372
+ 58 0
= 13484 0
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 293 13489
imp 13490 89
spec 13480 0 1370
mp 293 1370 11770
* 193 0
+ 13494 0
= 13495 0
spec 13486 0 1370
* 6 0
+ 13498 0
= 13499 1
mul0 193
law 13501
add0 13494
law 13503
subst 13500 13494 0 13502 13504
mp 13496 13497 13505
intro 13506
mp 13488 13493 13507
intro 13508
mp 13491 13492 13509
intro 13510
mp 13482 13483 13511
+ 628 5
= 13513 356
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 10863 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
mp 366 1370 1370
intro 13524
intro 13525
mp 368 1370 13526
intro 13527
dne 13528
+ 8050 5
= 13530 618
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 10950 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
= 6 356
imp 13541 89
= 5863 618
imp 13543 89
all 13544
imp 13545 89
+ 628 168
= 13547 356
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13546 13552
imp 13553 89
spec 13538 6 1370
imp 11803 89
= 5868 5
imp 13557 89
all 13558
imp 13559 89
imp 13556 13560
imp 2665 13561
spec 210 6 1370
spec 13562 356 13563
mp 7191 13564 1370
mp 13542 13565 1370
mp 13546 1370 13566
+ 361 6
= 13568 168
spec 13549 1 1370
+ 625 168
= 13571 1
s 362
s 8034
= 13574 193
refl 13573
law 13576
subst 13575 362 17 1370 13577
addS 361 5
law 13579
subst 13572 13573 168 13578 13580
mp 13569 13570 13581
intro 13582
mp 13551 13567 13583
intro 13584
mp 13554 13555 13585
intro 13586
mp 13540 1370 13587
intro 13588
+ 628 0
= 13590 356
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
imp 8762 13595
imp 13596 89
spec 13538 0 1370
spec 293 112 1370
mp 8762 1370 13599
* 356 193
+ 13601 0
= 13602 168
spec 13592 193 1370
+ 8473 0
= 13605 1
+ 361 356
= 8318 1
+ 64 1
+ 64 168
= 13609 13610
= 1 618
= 1 168
refl 6
law 13614
subst 13613 6 356 1370 13615
refl 356
law 13617
subst 13612 356 6 13616 13618
+ 58 6
refl 13620
law 13621
subst 13611 6 356 13619 13622
subst 13608 13568 168 13581 13623
mulS 356 1
law 13625
add0 13601
law 13627
subst 13606 13601 13607 13626 13628
subst 13606 13607 168 13624 13629
mp 13603 13604 13630
intro 13631
mp 13594 13600 13632
intro 13633
mp 13597 13598 13634
intro 13635
mp 13540 1370 13636
intro 13637
mp 13542 13589 13638
intro 13639
dne 13640
mp 13540 1370 13641
intro 13642
gen 13643
mp 365 13529 13644
intro 13645
dne 13646
intro 13647
mp 368 1370 8208
intro 13649
dne 13650
mp 360 13648 13651
mp 13523 1370 13652
intro 13653
gen 13654
mp 371 1370 13655
intro 13656
dne 13657
intro 13658
gen 13659
mp 13467 13512 13660
gen 13661
mp 374 13455 13662
intro 13663
= 8 356
imp 13665 89
all 13666
imp 13667 89
imp 13668 341
imp 302 13669
all 13670
imp 13671 345
imp 13672 89
imp 13673 89
imp 302 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 353 13679
all 13680
imp 1366 341
imp 302 13682
all 13683
imp 13684 200
imp 13685 89
imp 13686 89
imp 302 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
ind 353
= 59 168
imp 13694 89
all 13695
imp 13696 89
imp 1366 13697
imp 302 13698
all 13699
imp 102 89
imp 13700 13701
imp 13702 89
imp 13703 89
imp 293 13704
imp 13705 89
spec 13690 193 1370
= 289 0
imp 13708 89
all 13709
imp 13710 89
spec 181 0 1370
spec 2630 1 2631
spec 2629 0 13713
mp 302 13714 1370
mp 1366 13715 1370
mp 13711 13712 13716
intro 13717
dne 13718
intro 13719
intro 13720
gen 13721
mp 13700 1370 13722
mp 102 13723 7827
intro 13724
mp 13703 13493 13725
intro 13726
mp 13706 13707 13727
intro 13728
mp 13692 13693 13729
= 8 618
imp 13731 89
all 13732
imp 13733 89
imp 13734 341
imp 302 13735
all 13736
imp 692 89
imp 13737 13738
imp 13739 89
imp 13740 89
imp 302 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
* 5 168
= 289 13747
imp 13748 89
all 13749
imp 13750 89
* 17 356
= 59 13752
imp 13753 89
all 13754
imp 13755 89
imp 13668 13756
imp 302 13757
all 13758
= 113 13747
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13759 13764
imp 13765 89
imp 13766 89
imp 13751 13767
imp 13768 89
spec 13744 13034 1370
= 289 168
imp 13771 89
all 13772
imp 13773 89
spec 308 6 3330
mp 302 13775 1370
spec 293 5 1370
mp 13774 13776 13777
mp 13751 1370 13778
imp 13613 89
= 70 112
imp 13781 89
all 13782
imp 13783 89
= 70 148
imp 13785 89
all 13786
imp 13787 89
imp 13784 13788
spec 322 1 1370
spec 321 5 13790
spec 13789 168 13791
imp 421 473
imp 302 13793
spec 13794 1 1370
mp 302 13795 1370
spec 324 17 11073
spec 209 168 8566
mp 13668 13798 1370
mp 13780 13799 1370
mp 360 13797 13800
mp 337 13796 13801
mp 341 13792 13802
mp 13756 1370 13803
intro 13804
= 64 13747
spec 13754 5 1370
= 5505 13752
subst 2198 1 168 1370 2249
* 1 356
= 361 13810
spec 66 168 1370
spec 13811 5 13812
subst 13808 168 1 13809 13813
mp 13806 13807 13814
intro 13815
mp 13756 1370 13816
intro 13817
mp 13780 13805 13818
intro 13819
dne 13820
intro 13821
intro 13822
gen 13823
mp 13759 1370 13824
= 8 13747
imp 13826 89
all 13827
imp 13828 89
spec 2120 13034 2746
mp 121 13830 1370
spec 332 1 1370
spec 331 6 13832
mp 13774 13833 13777
mp 13829 13831 13834
mp 13763 13825 13835
intro 13836
mp 13766 13779 13837
intro 13838
mp 13769 13770 13839
intro 13840
intro 13841
mp 121 1370 1370
intro 13843
intro 13844
mp 346 1370 13845
intro 13846
dne 13847
mp 121 13842 13848
intro 13849
mp 344 1370 1370
intro 13851
intro 13852
mp 346 1370 13853
intro 13854
dne 13855
mp 344 13850 13856
intro 13857
mp 347 1370 1370
intro 13859
intro 13860
mp 349 1370 13861
intro 13862
dne 13863
mp 347 13858 13864
intro 13865
mp 349 1370 7148
intro 13867
dne 13868
mp 302 13866 13869
intro 13870
mp 350 13871 1370
mp 13746 1370 13872
intro 13873
gen 13874
mp 352 1370 13875
intro 13876
dne 13877
intro 13878
gen 13879
mp 13681 13730 13880
gen 13881
mp 355 13664 13882
intro 13883
+ 9244 1
= 13885 69
imp 13886 89
all 13887
imp 13888 89
= 25 9244
imp 13890 89
all 13891
imp 13892 89
= 113 10065
imp 13894 89
all 13895
imp 13896 89
+ 10065 1
= 13898 5
imp 13899 89
all 13900
imp 13901 89
imp 13902 121
imp 13897 13903
spec 2121 9241 2122
spec 13904 59 13905
= 5 9241
spec 2126 9241 2127
= 1 9244
refl 9241
law 13910
subst 13909 9241 5 3889 13911
mp 13907 13908 13912
mp 13893 13906 13913
= 13898 148
imp 13915 89
all 13916
imp 13917 89
imp 302 13918
imp 10885 13919
= 147 3434
imp 13921 89
all 13922
imp 13923 89
imp 108 13924
imp 8754 13925
all 13926
* 252 17
+ 13928 1
= 13929 148
imp 13930 89
all 13931
imp 13932 89
imp 108 13933
imp 2775 13934
all 13935
all 13936
spec 157 5 1370
spec 13937 5 13938
spec 13927 51 13939
spec 13920 1 13940
mp 7183 13941 7185
mp 302 13942 1370
mp 13889 13914 13943
intro 13944
gen 13945
gen 13946
mp 333 13884 13947
intro 13948
+ 4176 1
= 13950 11804
imp 13951 89
all 13952
imp 13953 89
= 4231 18
imp 13955 89
all 13956
imp 13957 89
imp 13958 2118
all 13959
spec 166 5 1370
spec 13960 1 13961
spec 164 51 13962
= 169 11804
imp 13964 89
all 13965
imp 13966 89
= 13950 168
imp 13968 89
all 13969
imp 13970 89
+ 4181 1
= 13972 356
imp 13973 89
all 13974
imp 13975 89
= 13972 5
imp 13977 89
all 13978
imp 13979 89
imp 2665 13980
imp 13976 13981
+ 4218 1
= 13983 17
imp 13984 89
all 13985
imp 13986 89
= 13983 5
imp 13988 89
all 13989
imp 13990 89
imp 108 13991
imp 13987 13992
all 13993
spec 125 11804 1370
spec 13994 6 13995
spec 13982 11833 13996
= 11804 6
imp 11807 13980
spec 110 11804 1370
spec 13999 6 14000
subst 13613 6 9405 11822 13615
subst 11807 9405 6 14002 11805
mp 13998 14001 14003
mp 13971 13997 14004
= 7 11804
imp 14006 89
all 14007
imp 14008 89
= 722 168
imp 14010 89
all 14011
imp 14012 89
imp 186 2665
imp 14013 14014
spec 5032 193 5033
spec 14015 11833 14016
mp 173 14017 1370
= 193 11833
imp 11832 186
spec 110 193 1370
spec 14020 11833 14021
subst 11836 11833 289 11835 11850
subst 11832 289 11833 14023 11852
mp 14019 14022 14024
mp 14009 14018 14025
mp 13967 14005 14026
mp 13954 13963 14027
intro 14028
gen 14029
gen 14030
mp 326 13949 14031
intro 14032
= 3359 406
imp 14034 89
all 14035
imp 14036 89
* 112 64
= 14038 69
spec 14035 64 1370
* 127 9884
= 14041 1
* 311 5
* 3434 17
= 14044 5505
refl 14043
law 14046
subst 14045 311 17 1370 14047
= 1 14044
spec 4092 5 4099
subst 14049 14043 14038 14050 14047
subst 14042 14043 69 14048 14051
mp 14039 14040 14052
intro 14053
mp 14037 1370 14054
intro 14055
gen 14056
mp 314 1370 14057
intro 14058
dne 14059
intro 14060
gen 14061
gen 14062
gen 14063
mp 323 14033 14064
intro 14065
+ 11365 1
= 14067 69
imp 14068 89
all 14069
imp 14070 89
= 289 11365
imp 14072 89
all 14073
imp 14074 89
= 14067 5
imp 14076 89
all 14077
imp 14078 89
imp 14079 302
imp 14075 14080
spec 2630 11365 2631
spec 14081 59 14082
= 51 11365
imp 2061 302
spec 110 51 1370
spec 14085 11365 14086
= 1 11365
refl 11365
law 14089
subst 14088 11365 51 11380 14090
mp 14084 14087 14091
mp 14075 14083 14092
= 14067 148
imp 14094 89
all 14095
imp 14096 89
imp 302 14097
imp 550 14098
= 8773 3434
imp 14100 89
all 14101
imp 14102 89
imp 108 14103
imp 417 14104
all 14105
spec 8788 5 8789
spec 14106 51 14107
spec 14099 1 14108
mp 298 14109 1370
mp 302 14110 1370
mp 14071 14093 14111
intro 14112
intro 14113
gen 14114
gen 14115
mp 310 14066 14116
intro 14117
imp 97 293
spec 175 0 1370
spec 14119 1 14120
mp 97 14121 2316
gen 14122
mp 294 14118 14123
intro 14124
= 51 225
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 223 14130
imp 14131 89
= 51 244
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 242 14137
imp 14138 89
s 4075
+ 14140 1
= 14141 258
imp 14142 89
all 14143
imp 14144 89
+ 263 4075
= 51 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14145 14151
imp 14152 89
imp 14139 14153
imp 236 14154
all 14155
all 14156
imp 14132 89
imp 14157 14158
imp 14159 89
imp 14160 89
imp 14132 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
spec 285 51 1370
s 11365
= 217 14168
imp 14169 89
all 14170
imp 14171 89
* 1 14168
+ 14173 51
= 51 14174
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 14172 14179
imp 14180 89
* 168 51
s 14182
= 7 14183
imp 14184 89
all 14185
imp 14186 89
* 1 14183
+ 14188 5
= 51 14189
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 14187 14194
imp 14195 89
s 9860
+ 14197 1
* 256 51
s 14199
= 14198 14200
imp 14201 89
all 14202
imp 14203 89
* 1 14200
+ 14205 9860
= 51 14206
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 14204 14211
imp 14212 89
imp 14196 14213
imp 236 14214
all 14215
all 14216
imp 14181 89
imp 14217 14218
imp 14219 89
imp 14220 89
imp 14181 14221
imp 14222 89
spec 14164 51 1370
+ 216 0
= 14225 14168
spec 14170 0 1370
= 14225 1
+ 51 51
= 1 14168
= 14168 1
= 1 14229
= 14229 1
+ 51 0
s 14234
= 14235 193
add0 51
law 14237
refl 14235
law 14239
subst 14236 14234 51 14238 14240
addS 51 0
law 14242
subst 14233 14235 216 14241 14243
refl 14229
law 14245
subst 14232 14229 216 14244 14246
= 14168 193
refl 14168
law 14249
subst 14248 11365 51 11380 14250
subst 14231 216 14229 14247 14251
subst 14230 14168 14229 14252 14250
+ 14229 0
add0 14229
law 14255
= 14225 11838
refl 14225
law 14258
subst 14257 216 14229 14247 14259
subst 14228 14254 14229 14256 14260
subst 14228 14229 14168 14253 14261
mp 14226 14227 14262
intro 14263
mp 14172 1370 14264
* 0 14168
+ 14266 51
= 51 14267
spec 14176 0 1370
= 1 14267
= 14267 1
+ 0 51
spec 3 51 1370
= 14267 11833
= 14266 1
* 0 14229
spec 49 14229 1370
= 14266 48
refl 14266
law 14279
subst 14278 14168 14229 14252 14280
subst 14275 14276 0 14277 14281
refl 14267
law 14283
subst 14274 14266 0 14282 14284
subst 14271 14272 51 14273 14285
subst 14270 14267 51 14286 14284
mp 14268 14269 14287
intro 14288
mp 14178 14265 14289
intro 14290
mp 14181 1370 14291
mp 14217 1370 7246
mp 14181 14293 14291
intro 14294
mp 14220 14292 14295
intro 14296
mp 14223 14224 14297
intro 14298
mp 14166 14167 14299
intro 14300
gen 14301
mp 288 14125 14302
intro 14303
spec 5032 1 5033
spec 10840 5 14305
spec 6152 1 6153
mp 108 14307 1370
mp 187 14308 1370
mp 186 14306 14309
mp 204 14310 1370
mp 7228 7229 14311
intro 14312
dne 14313
intro 14314
intro 14315
gen 14316
gen 14317
mp 215 14304 14318
intro 14319
mp 192 13349 1370
= 619 112
imp 14322 89
all 14323
imp 14324 89
spec 14323 1 1370
+ 618 5
= 14327 1
= 1 133
refl 135
law 14330
subst 14329 135 17 1370 14331
subst 3038 17 135 14332 3047
= 14327 128
+ 51 4177
+ 112 193
+ 127 6
= 1 14337
= 14337 1
+ 127 9405
= 14340 1
+ 51 4230
= 14342 289
spec 9635 1 9636
refl 4209
law 14345
subst 14343 113 4177 14344 14346
+ 127 289
+ 51 128
= 14348 14349
spec 9647 51 9648
spec 14350 1 14351
subst 14341 4209 14335 14347 14352
= 14337 128
refl 14336
law 14355
subst 14354 193 289 11852 14356
subst 14339 4208 14335 14353 14357
subst 14338 14336 14335 14358 14356
+ 4150 1
+ 4206 5
= 14361 1
+ 4206 1
= 14363 14349
spec 11240 112 11241
spec 14364 1 14365
subst 14362 4209 14335 14347 14366
= 14327 13
refl 722
law 14369
subst 14368 356 4150 10239 14370
subst 14328 14360 14335 14367 14371
subst 14328 14335 14336 14359 14372
subst 14334 193 5 12588 14373
subst 14328 135 17 14333 14374
mp 10835 14326 14375
intro 14376
mp 14325 1370 14377
intro 14378
gen 14379
mp 196 14321 14380
intro 14381
dne 14382
mp 10838 1370 14383
intro 14384
= 112 113
subst 14386 0 1 3194 3928
subst 2194 25 5 1370 14387
mp 37 1370 14388
intro 14389
dne 14390
mp 10838 1370 14391
intro 14392
mp 192 14385 14393
intro 14394
dne 14395
mp 10838 1370 14396
intro 14397
gen 14398
mp 107 1370 14399
intro 14400
dne 14401
intro 14402
intro 14403
gen 14404
gen 14405
mp 211 14320 14406
intro 14407
= 8 168
imp 14409 89
all 14410
imp 14411 89
imp 1216 14412
all 14413
imp 206 14414
all 14415
imp 97 89
imp 14417 1366
all 14418
ind 206
mp 97 1370 2316
intro 14421
dne 14422
intro 14423
gen 14424
mp 14419 14420 14425
= 25 356
imp 14427 89
all 14428
imp 14429 89
spec 175 1 1370
spec 174 17 14431
imp 13738 421
spec 14433 1 1370
= 619 6
imp 14435 89
all 14436
imp 14437 89
imp 692 14438
spec 175 17 1370
spec 14439 1 14440
mp 121 14441 1370
subst 1349 193 5 12588 14442
mp 10838 1370 14443
intro 14444
mp 345 14434 14445
mp 337 14432 14446
subst 13734 193 5 12588 14447
mp 14430 1370 14448
intro 14449
gen 14450
mp 196 14321 14451
intro 14452
dne 14453
mp 14412 1370 14454
intro 14455
spec 97 6 1370
subst 13668 0 1 3194 14457
mp 14412 1370 14458
intro 14459
mp 192 14456 14460
intro 14461
dne 14462
intro 14463
gen 14464
intro 14465
gen 14466
mp 14416 14426 14467
mp 207 14408 14468
intro 14469
= 193 0
imp 14471 89
= 6 193
imp 14473 89
all 14474
imp 14475 89
imp 14472 14476
imp 198 14477
all 14478
= 0 0
imp 14480 89
= 0 193
imp 14482 89
all 14483
imp 14484 89
imp 14481 14485
ind 198
mp 14480 1370 2086
intro 14488
dne 14489
intro 14490
mp 14486 14487 14491
= 193 193
spec 14474 1 1370
refl 193
law 14495
mp 14493 14494 14496
intro 14497
intro 14498
intro 14499
gen 14500
mp 14479 14492 14501
mp 199 14470 14502
intro 14503
mp 186 14306 1370
spec 110 1 1370
spec 109 5 14506
subst 2199 5 1 1370 2314
mp 2198 14507 14508
mp 204 14505 14509
mp 7228 7229 14510
intro 14511
intro 14512
gen 14513
gen 14514
mp 190 14504 14515
intro 14516
nz 1
law 14518
+ 5 193
= 14520 11808
+ 1 6
= 14522 11838
= 6 0
imp 14523 14524
+ 1 168
= 14526 13
= 168 5
imp 14527 14528
all 14529
spec 46 193 1370
spec 14530 0 14531
spec 14525 5 14532
+ 17 6
= 14534 1
= 1 3921
refl 11808
law 14537
subst 14536 11808 5 11812 14538
subst 11788 5 11808 14539 1370
+ 17 9405
= 14541 1
+ 17 289
= 14543 11797
spec 9489 51 9490
spec 14544 1 14545
subst 14542 10695 11785 11795 14546
= 14534 25
refl 14520
law 14549
subst 14548 193 289 11852 14550
subst 14535 10694 11785 14547 14551
subst 14535 11785 7 11827 14552
subst 14535 7 11808 14540 14553
mp 14521 14533 14554
mp 14471 14519 14555
mp 89 1370 14556
intro 14557
gen 14558
mp 179 1370 14559
intro 14560
dne 14561
intro 14562
gen 14563
mp 182 14517 14564
intro 14565
spec 14011 1 1370
+ 356 5
= 14568 193
= 1 135
refl 25
law 14571
subst 14570 25 5 1370 14572
subst 2199 5 25 14573 2314
= 14568 1
+ 51 42
s 25
s 135
= 1 14578
= 14578 1
+ 42 51
+ 5 112
+ 14582 51
= 14583 1
+ 1 4148
spec 10696 17 10698
+ 1 4176
+ 5 4181
= 14588 8
refl 14587
law 14590
subst 14589 4176 4148 4180 14591
+ 14582 1
= 14593 9487
spec 22 17 9190
spec 14594 51 14595
subst 14584 14587 14585 14592 14596
subst 14584 14585 14576 14586 14597
s 42
= 1 14583
+ 42 0
s 14601
+ 14582 0
s 14603
= 14604 193
add0 42
law 14606
refl 14602
law 14608
subst 14605 14601 42 14607 14609
addS 42 0
law 14611
subst 14584 14602 14599 14610 14612
refl 14581
law 14614
subst 14600 14581 14599 14613 14615
= 14578 193
spec 4178 1 4179
refl 14577
law 14619
subst 14617 25 42 14618 14620
subst 14580 14599 14581 14616 14621
subst 14580 14581 14576 14598 14622
subst 14579 14577 14576 14623 14620
+ 4150 5
= 14625 1
+ 51 135
= 14627 289
refl 11797
law 14629
subst 14628 25 42 14618 14630
= 14360 4209
spec 11240 17 11241
spec 14632 1 14633
subst 14626 11797 14576 14631 14634
= 14568 13
refl 169
law 14637
subst 14636 168 4148 4196 14638
subst 14575 11796 14576 14635 14639
subst 14575 14576 14577 14624 14640
subst 14569 25 5 14574 14641
mp 170 14567 14642
intro 14643
mp 14013 1370 14644
intro 14645
gen 14646
mp 107 1370 14647
intro 14648
dne 14649
intro 14650
gen 14651
gen 14652
mp 176 14566 14653
intro 14654
spec 130 1 1370
+ 113 5
= 14657 18
= 4231 113
= 4230 112
imp 14659 14660
= 6707 8
= 6706 5
imp 14662 14663
all 14664
spec 40 113 1370
spec 14665 17 14666
spec 14661 5 14667
+ 4230 17
= 14669 1
+ 1 14582
+ 133 5
= 1 14672
= 14672 1
+ 4143 5
= 14675 1
+ 5 4177
spec 32 112 9505
+ 17 4230
= 14679 25
refl 9487
law 14681
subst 14680 113 4177 14344 14682
+ 4143 1
+ 17 128
= 14684 14685
spec 9147 112 9148
spec 14686 1 14687
subst 14676 9487 14677 14683 14688
subst 14676 14677 14671 14678 14689
= 14672 13
spec 9635 5 9636
refl 159
law 14693
subst 14691 135 14582 14692 14694
subst 14674 14593 14671 14690 14695
subst 14673 159 14671 14696 14694
+ 4177 5
+ 5 127
+ 14699 17
= 14700 1
+ 1 135
+ 5 133
= 14703 8
refl 14702
law 14705
subst 14704 135 14582 14692 14706
+ 14699 1
= 14708 4212
spec 22 112 9190
spec 14709 5 14710
subst 14701 14702 14671 14707 14711
= 14669 42
refl 14657
law 14714
subst 14713 113 4177 14344 14715
subst 14670 14698 14671 14712 14716
subst 14670 14671 159 14697 14717
subst 14670 159 18 1370 14718
mp 14658 14668 14719
mp 114 14656 14720
intro 14721
mp 132 1370 14722
intro 14723
gen 14724
mp 162 1370 14725
intro 14726
dne 14727
intro 14728
gen 14729
gen 14730
gen 14731
mp 167 14655 14732
intro 14733
+ 1103 1
= 14735 146
imp 14736 89
all 14737
imp 14738 89
+ 3993 1
= 14740 1103
imp 14741 89
all 14742
imp 14743 89
+ 9860 3359
+ 1103 14745
= 14746 146
spec 14742 14745 1370
+ 5674 64
+ 3993 14749
= 14750 1023
= 1 9034
refl 532
law 14753
subst 14752 532 127 1370 14754
subst 3013 127 532 14755 3015
* 9034 5
+ 5674 14757
+ 3993 14758
* 9034 1
= 14759 14760
= 1 4230
refl 113
law 14763
subst 14762 113 17 1370 14764
subst 3038 17 113 14765 3047
= 14759 1
+ 9860 854
+ 3309 14768
+ 64 14769
* 532 113
* 9034 4230
= 1 14772
= 14772 1
+ 5 252
* 14775 4177
+ 17 569
* 14777 14699
= 14778 1
+ 64 9860
+ 3309 854
+ 14780 14781
+ 9884 5674
+ 902 5582
+ 14783 14784
= 14785 1
+ 9860 14781
+ 64 14787
+ 5674 14784
+ 9884 14789
= 14790 9902
+ 5674 9117
+ 902 11225
= 14792 14793
spec 12259 3309 12260
spec 14794 854 14795
refl 14788
law 14797
subst 14791 14787 14769 14796 14798
+ 14783 1
+ 9884 11225
= 14800 14801
spec 10012 9860 10013
spec 14802 14781 14803
subst 14786 14788 14770 14799 14804
* 5 4177
* 252 4177
+ 14806 14807
* 17 14699
* 569 14699
+ 14809 14810
= 14811 1
+ 14780 14807
+ 14783 14810
= 14814 14800
= 14810 1
+ 3364 1103
+ 9712 3993
= 14818 1
+ 3309 1103
+ 902 3993
= 14821 9117
spec 9719 112 9720
refl 14820
law 14824
subst 14822 1103 854 14823 14825
+ 1 3993
= 14818 14827
refl 14817
law 14829
subst 14828 3364 3309 9721 14830
subst 14819 14820 14781 14826 14831
* 569 8
+ 9712 9718
= 14833 14834
* 576 8
* 576 5
+ 14837 12403
= 14836 14838
all 14839
spec 74 252 1370
spec 14840 1 14841
spec 14835 112 14842
subst 14816 14817 14781 14832 14843
refl 14813
law 14845
subst 14815 14807 14781 14844 14846
+ 1 14810
= 14811 14848
= 14809 1
+ 59 9860
+ 69 5674
= 14852 12096
refl 14851
law 14854
subst 14853 59 64 11285 14855
spec 9258 1 9259
spec 72 112 14857
subst 14850 14851 14780 14856 14858
refl 14808
law 14860
subst 14849 14806 14780 14859 14861
subst 14812 14813 14782 14847 14862
* 14777 1
+ 70 9718
= 14864 14865
* 135 1
+ 311 59
= 14867 14868
all 14869
spec 80 5 1370
spec 14870 252 14871
spec 14866 4177 14872
subst 14779 14808 14782 14863 14873
subst 14779 14782 14770 14805 14874
* 14775 113
* 14777 4230
= 14877 14864
refl 14876
law 14879
subst 14878 113 4177 14344 14880
* 1 4230
= 14772 14882
spec 9350 5 9351
refl 14771
law 14885
subst 14883 532 14775 14884 14886
subst 14774 14876 14776 14881 14887
subst 14774 14776 14770 14875 14888
subst 14773 14771 14770 14889 14886
+ 3309 9860
+ 64 14891
+ 854 14892
+ 902 5674
+ 9884 14894
+ 5582 14895
= 14896 1
+ 854 14891
+ 64 14898
+ 5582 14894
+ 9884 14900
= 14901 9902
= 14900 1
+ 854 9860
+ 3309 14904
+ 5582 5674
+ 902 14906
= 14907 9117
+ 5582 1
+ 1 5582
= 14909 14910
spec 15 854 1370
spec 14911 9860 14912
refl 14905
law 14914
subst 14908 14904 14768 14913 14915
+ 5582 9117
+ 902 14909
= 14917 14918
+ 5609 8
+ 5609 1
+ 5 14921
= 14920 14922
all 14923
spec 34 854 1370
spec 14924 3309 14925
spec 14919 9860 14926
subst 14903 14905 14769 14916 14927
refl 14899
law 14929
subst 14902 14898 14769 14928 14930
+ 5582 9902
+ 9884 14909
= 14932 14933
spec 14924 64 14925
spec 14934 14891 14935
subst 14897 14899 14770 14931 14936
* 532 1
+ 9860 14938
+ 854 14939
+ 5582 14758
= 14941 14909
= 14758 1
+ 64 3309
+ 9860 14944
+ 9884 902
+ 5674 14946
= 14947 1
+ 9860 3309
+ 64 14949
+ 5674 902
+ 9884 14951
= 14952 9902
spec 12097 3309 12098
refl 14950
law 14955
subst 14953 14949 14891 14954 14956
+ 5674 9902
= 14958 14801
spec 12259 64 12260
spec 14959 3309 14960
subst 14948 14950 14892 14957 14961
= 14758 11225
= 14757 1
* 14775 1
* 14777 5
= 14966 1
+ 59 3364
+ 69 9712
= 14969 1
+ 64 3364
+ 9884 9712
= 14972 9902
refl 14971
law 14974
subst 14973 3364 3309 9721 14975
= 14969 9725
refl 14968
law 14978
subst 14977 59 64 11285 14979
subst 14970 14971 14944 14976 14980
spec 14866 1 14872
subst 14967 14968 14944 14981 14982
= 14757 64
refl 14938
law 14985
subst 14984 532 14775 14884 14986
subst 14964 14965 14944 14983 14987
refl 14939
law 14989
subst 14963 14938 14944 14988 14990
subst 14943 14945 14892 14962 14991
refl 14940
law 14993
subst 14942 14939 14892 14992 14994
+ 1 14758
= 14759 14996
+ 1103 14939
refl 14998
law 14999
subst 14997 1103 854 14823 15000
subst 14767 14940 14893 14995 15001
subst 14767 14893 14770 14937 15002
subst 14767 14770 14771 14890 15003
subst 14761 113 17 14766 15004
subst 14751 532 127 14756 15005
mp 14747 14748 15006
intro 15007
mp 14744 1370 15008
intro 15009
gen 15010
mp 116 1370 15011
intro 15012
dne 15013
mp 14739 1370 15014
intro 15015
gen 15016
mp 131 1370 15017
intro 15018
dne 15019
intro 15020
intro 15021
gen 15022
gen 15023
gen 15024
gen 15025
mp 158 14734 15026
intro 15027
+ 4140 1
= 15029 133
imp 15030 89
all 15031
imp 15032 89
+ 1106 1
= 15034 4140
imp 15035 89
all 15036
imp 15037 89
+ 4140 8
= 15039 133
spec 15036 8 1370
+ 1106 18
= 15042 4177
+ 9034 1
= 15042 15044
= 15042 1
+ 5 4203
+ 1 15047
+ 532 113
+ 9034 4230
= 1 15050
= 15050 1
+ 14775 4177
+ 14777 14699
= 15054 1
+ 1 4203
+ 5 15056
spec 32 4203 9505
+ 252 4177
+ 5 15059
+ 569 14699
+ 17 15061
= 15062 25
= 15061 1
+ 1 4140
+ 5 1106
= 15066 8
spec 9350 112 9351
refl 15065
law 15069
subst 15067 4140 4203 15068 15070
+ 576 8
+ 5 2522
= 15072 15073
all 15074
spec 34 252 1370
spec 15075 1 15076
spec 4168 112 15077
subst 15064 15065 15056 15071 15078
refl 15060
law 15080
subst 15063 15059 15056 15079 15081
+ 14777 1
+ 17 1976
= 15083 15084
spec 9147 252 9148
spec 15085 4177 15086
subst 15055 15060 15057 15082 15087
subst 15055 15057 15048 15058 15088
+ 14775 113
+ 14777 4230
= 15091 15083
refl 15090
law 15093
subst 15092 113 4177 14344 15094
+ 1 4230
= 15050 15096
refl 15049
law 15098
subst 15097 532 14775 14884 15099
subst 15052 15090 15053 15095 15100
subst 15052 15053 15048 15089 15101
subst 15051 15049 15048 15102 15099
+ 4203 13
+ 127 569
+ 15105 9199
= 15106 1
+ 1 14775
+ 112 15108
+ 5 14777
+ 127 15110
= 15111 1
+ 112 14775
+ 1 15113
+ 127 14777
+ 5 15115
= 15116 8
+ 127 25
= 15118 14685
spec 9647 5 9648
spec 15119 252 15120
refl 15114
law 15122
subst 15117 15113 15047 15121 15123
spec 4213 14775 9655
subst 15112 15114 15048 15124 15125
+ 252 13
+ 112 15127
+ 569 9199
+ 127 15129
= 15130 128
= 15129 1
+ 1 532
+ 5 9034
= 15134 8
refl 15133
law 15136
subst 15135 532 14775 14884 15137
spec 4168 5 15077
subst 15132 15133 15108 15138 15139
refl 15128
law 15141
subst 15131 15127 15108 15140 15142
+ 15105 1
+ 127 1976
= 15144 15145
+ 532 1
= 15147 9644
all 15148
spec 23 112 1370
spec 15149 252 15150
spec 15146 13 15151
subst 15107 15128 15109 15143 15152
subst 15107 15109 15048 15126 15153
+ 4203 8
+ 15105 18
= 15156 15144
refl 15155
law 15158
subst 15157 8 13 9447 15159
+ 1 18
= 15042 15161
refl 15039
law 15163
subst 15162 4140 4203 15068 15164
subst 15046 15155 15104 15160 15165
subst 15046 15104 15048 15154 15166
subst 15046 15048 15049 15103 15167
subst 15045 113 17 14766 15168
subst 15043 532 127 14756 15169
mp 15040 15041 15170
intro 15171
mp 15038 1370 15172
intro 15173
gen 15174
mp 116 1370 15175
intro 15176
dne 15177
mp 15033 1370 15178
intro 15179
gen 15180
mp 131 1370 15181
intro 15182
dne 15183
intro 15184
intro 15185
gen 15186
gen 15187
gen 15188
gen 15189
mp 145 15028 15190
intro 15191
= 4211 17
spec 2773 8 1370
+ 252 18
= 15195 1
= 15195 13
= 1 6706
subst 15198 4230 112 1370 6832
refl 112
law 15200
subst 11028 112 4230 15199 15201
+ 1 14699
+ 6706 5
= 1 15204
= 15204 1
+ 6996 5
= 15207 1
+ 5 8036
spec 32 127 9505
+ 17 532
= 15211 25
spec 4157 1 4158
refl 4212
law 15214
subst 15212 128 8036 15213 15215
+ 6996 1
+ 17 1739
= 15217 15218
spec 9147 127 9148
spec 15219 1 15220
subst 15208 4212 15209 15216 15221
subst 15208 15209 15203 15210 15222
= 15204 13
spec 4157 5 4158
refl 4231
law 15226
subst 15224 4230 14699 15225 15227
subst 15206 14708 15203 15223 15228
subst 15205 4231 15203 15229 15227
+ 127 13
+ 252 9199
= 15232 1
+ 5 6706
= 15234 8
refl 15096
law 15236
subst 15235 4230 14699 15225 15237
spec 4169 1 4170
spec 9646 5 15239
subst 15233 15096 15203 15238 15240
= 15195 1739
refl 4211
law 15243
subst 15242 8 13 9447 15244
subst 15196 15231 15203 15241 15245
subst 15196 15203 4231 15230 15246
subst 15197 4230 112 15202 15247
subst 15196 113 17 14766 15248
mp 15193 15194 15249
intro 15250
mp 2775 1370 15251
intro 15252
gen 15253
mp 116 1370 15254
intro 15255
dne 15256
mp 2118 1370 15257
intro 15258
gen 15259
mp 116 1370 15260
intro 15261
dne 15262
intro 15263
intro 15264
gen 15265
gen 15266
gen 15267
mp 126 15192 15268
intro 15269
= 11808 1
spec 106 0 1370
= 3921 1
subst 15273 5 1 1370 11812
mp 15271 15272 15274
intro 15275
intro 15276
gen 15277
gen 15278
mp 111 15270 15279
intro 15280
= 11833 193
spec 100 51 1370
= 1 6
subst 15284 193 289 11852 14496
subst 11837 289 193 15285 11835
mp 15282 15283 15286
intro 15287
gen 15288
mp 103 15281 15289
intro 15290
spec 95 1 1370
spec 3 1 1370
mp 3 15292 15293
intro 15294
gen 15295
mp 98 15291 15296
intro 15297
= 11838 1
spec 90 0 1370
mp 15299 15300 11842
intro 15301
gen 15302
mp 93 15298 15303
intro 15304
* 69 193
* 5 193
* 17 15307
= 15306 15308
imp 84 15309
all 15310
* 59 0
* 1 0
* 5 15313
= 15312 15314
ind 84
* 69 0
= 15317 1
* 5 0
= 5462 70
= 1 15319
mul0 1
law 15322
refl 15313
law 15324
subst 15321 15313 0 15323 15325
refl 15319
law 15327
subst 15320 0 15313 15326 15328
= 1 5462
mul0 5
law 15331
subst 15330 15319 0 15332 15328
subst 2077 15319 15314 15329 15333
mul0 59
law 15335
subst 15318 0 15314 15334 15336
mp 15315 15316 15337
* 406 6
= 15339 1
+ 82 69
* 406 5
+ 15342 406
= 15343 1
+ 83 69
+ 12510 406
= 15346 1
+ 59 5
* 17 15348
+ 69 17
* 112 15350
= 15351 311
* 17 6
= 1 15353
mulS 5 1
law 15355
refl 15307
law 15357
subst 15354 15307 15348 15356 15358
refl 15349
law 15360
subst 15352 15348 15307 15359 15361
= 1 15351
+ 69 1
* 112 15364
+ 12510 311
= 15365 15366
spec 10078 59 10079
spec 15367 5 15368
subst 15363 15349 15345 15369 15361
subst 15347 15349 15308 15362 15370
= 15343 11590
refl 15341
law 15373
subst 15372 82 83 1370 15374
subst 15344 15345 15308 15371 15375
mulS 69 1
law 15377
subst 15340 15341 15308 15376 15378
intro 15379
gen 15380
mp 15311 15338 15381
gen 15382
gen 15383
mp 87 15305 15384
intro 15385
+ 112 17
* 15387 5
= 15388 1
* 1 18
* 5 15387
= 15391 1
+ 5505 64
+ 9860 9884
= 15394 1
+ 70 64
+ 148 9884
= 15397 5419
spec 66 1 1370
spec 65 5 15399
refl 15396
law 15401
subst 15398 64 59 15400 15402
+ 1 9884
= 15394 15404
spec 65 17 15399
refl 15393
law 15407
subst 15405 5505 70 15406 15408
subst 15395 15396 77 15403 15409
* 5 113
+ 9860 59
= 15411 15412
spec 73 17 9294
spec 15413 5 15414
subst 15392 15393 77 15410 15415
* 15387 1
* 1 15387
= 15417 15418
spec 66 18 1370
spec 15419 1 15420
subst 15389 15390 77 15416 15421
gen 15422
gen 15423
gen 15424
mp 81 15386 15425
intro 15426
* 17 14520
* 17 193
+ 69 15429
= 15428 15430
imp 72 15431
all 15432
* 5 11838
+ 59 15319
= 15434 15435
ind 72
* 17 11808
= 15438 1
= 69 1
+ 59 0
+ 69 0
= 15442 15364
refl 15441
law 15444
subst 15443 0 15319 15333 15445
= 1 15442
add0 59
law 15448
subst 15447 15441 59 15449 15445
subst 15440 15441 15435 15446 15450
= 15438 70
refl 15434
law 15453
subst 15452 11838 1 11842 15454
subst 15439 59 15435 15451 15455
mp 15436 15437 15456
* 112 14534
= 15458 1
* 17 9
s 18
* 112 15461
= 15462 1
+ 68 17
* 112 18
+ 15465 112
= 15466 1
+ 71 17
+ 406 148
+ 15469 112
= 15470 1
+ 70 17
+ 69 15472
+ 148 112
+ 406 15474
+ 406 1
= 15475 15476
* 112 6
= 1 15478
mulS 17 1
law 15480
refl 15429
law 15482
subst 15479 15429 15472 15481 15483
refl 15473
law 15485
subst 15477 15472 15429 15484 15486
+ 15469 1
+ 406 5419
= 15488 15489
+ 3796 5
+ 15491 1
+ 3796 8
= 15492 15493
all 15494
spec 23 69 1370
spec 15495 70 15496
spec 15490 17 15497
subst 15471 15473 15430 15487 15498
= 15466 4177
refl 15464
law 15501
subst 15500 68 71 1370 15502
subst 15467 15468 15430 15499 15503
mulS 17 8
law 15505
subst 15463 15464 15430 15504 15506
= 15458 311
addS 5 1
law 15509
refl 15428
law 15511
subst 15508 14520 9 15510 15512
subst 15459 15460 15430 15507 15513
intro 15514
gen 15515
mp 15433 15457 15516
gen 15517
gen 15518
mp 75 15427 15519
intro 15520
= 15307 13370
imp 65 15522
all 15523
= 15313 48
ind 65
= 15319 1
* 0 5
= 1 15528
spec 49 1 1370
refl 48
law 15531
subst 15529 48 0 15530 15532
subst 15527 0 48 15533 15323
mp 15525 15526 15534
= 15353 1
= 15350 1
+ 64 5
* 6 17
= 1 15539
spec 62 1 1370
spec 61 5 15541
refl 13370
law 15543
subst 15540 13370 15538 15542 15544
= 15350 42
refl 15348
law 15547
subst 15546 59 64 1370 15548
subst 15537 15538 13370 15545 15549
subst 15536 15348 13370 15550 15356
intro 15551
gen 15552
mp 15524 15535 15553
gen 15554
mp 67 15521 15555
intro 15556
* 6 193
+ 15307 193
= 15558 15559
imp 61 15560
all 15561
+ 15313 0
= 13494 15563
ind 61
= 13498 1
+ 15319 0
= 1 15567
add0 15313
law 15569
refl 15563
law 15571
subst 15568 15563 15313 15570 15572
subst 2077 15313 15563 15573 15326
subst 15566 0 15563 15574 13502
mp 15564 15565 15575
* 168 6
= 15577 1
+ 12061 168
= 15579 1
+ 60 6
+ 69 5
+ 15582 168
= 15583 1
+ 60 5
s 15585
+ 15582 17
s 15587
= 15588 1
+ 15348 1
s 15590
+ 15350 5
s 15592
= 15593 1
+ 15348 193
+ 15350 6
= 15596 14522
refl 15595
law 15598
subst 15597 15348 15307 15359 15599
= 1 15596
addS 15348 1
law 15602
subst 15601 15595 15591 15603 15599
subst 15594 15595 15559 15600 15604
= 15588 193
+ 15582 1
+ 15364 5
= 15607 15608
+ 502 1
+ 15476 5
= 15610 15611
all 15612
spec 29 59 1370
spec 15613 1 15614
spec 15609 5 15615
refl 15586
law 15617
subst 15606 15585 15590 15616 15618
subst 15589 15591 15559 15605 15619
addS 60 5
law 15621
subst 15584 15586 15559 15620 15622
= 15579 14526
subst 15624 58 60 1370 13622
subst 15580 15581 15559 15623 15625
mulS 6 1
law 15627
subst 15578 13620 15559 15626 15628
intro 15629
gen 15630
mp 15562 15576 15631
gen 15632
mp 63 15557 15633
intro 15634
* 51 193
= 15636 193
imp 56 15637
all 15638
* 51 0
= 15640 0
ind 56
mul0 51
law 15643
mp 15641 15642 15644
* 51 6
= 15646 1
+ 55 51
+ 218 51
= 15649 1
+ 55 0
s 15651
+ 218 0
s 15653
= 15654 1
s 55
= 219 193
refl 15656
law 15658
subst 15657 55 1 1370 15659
= 15654 193
add0 55
law 15662
refl 15652
law 15664
subst 15661 15651 55 15663 15665
subst 15655 15656 193 15660 15666
addS 55 0
law 15668
subst 15650 15652 193 15667 15669
mulS 51 1
law 15671
subst 15647 15648 193 15670 15672
intro 15673
gen 15674
mp 15639 15645 15675
mp 57 15635 15676
intro 15677
= 9241 1
+ 15313 1
+ 15319 5
= 15681 1
= 15681 13
refl 15680
law 15684
subst 15683 15313 0 15323 15685
subst 15682 2 1 15293 15686
mulS 1 0
law 15688
subst 15679 15680 1 15687 15689
gen 15690
mp 54 15678 15691
intro 15692
* 0 193
= 15694 0
imp 49 15695
all 15696
* 0 0
= 15698 0
ind 49
mul0 0
law 15701
mp 15699 15700 15702
* 0 6
= 15704 1
+ 48 0
+ 15528 0
= 15707 1
add0 48
law 15709
subst 15708 48 0 1370 15710
mulS 0 1
law 15712
subst 15705 15706 0 15711 15713
intro 15714
gen 15715
mp 15697 15703 15716
mp 50 15693 15717
intro 15718
= 113 25
imp 15720 4717
= 128 8
= 127 5
imp 15722 15723
all 15724
spec 40 17 1370
spec 15725 5 15726
spec 15721 1 15727
= 135 1
= 14582 1
spec 14 5 11834
subst 15730 13 8 15731 1370
subst 15729 42 8 15732 14618
mp 36 15728 15733
intro 15734
gen 15735
gen 15736
gen 15737
mp 47 15719 15738
intro 15739
+ 17 193
= 15741 14520
imp 15742 37
imp 38 15743
all 15744
= 11808 11838
imp 15746 104
ind 38
subst 15273 11838 1 11842 1370
subst 2125 11808 1 15749 14539
intro 15750
mp 15747 15748 15751
= 14577 9
inj 25 8
law 15754
+ 112 6
= 15756 1
subst 15757 14520 9 15510 1370
= 1 15756
addS 17 1
law 15760
refl 15741
law 15762
subst 15759 15741 14577 15761 15763
subst 14580 15741 9 15758 15764
mp 15753 15755 15765
mp 36 1370 15766
intro 15767
intro 15768
gen 15769
mp 15745 15752 15770
gen 15771
gen 15772
mp 41 15740 15773
intro 15774
+ 112 18
= 15776 1
+ 15387 5
= 15778 1
+ 9199 1
+ 17 112
+ 15781 1
= 15782 9929
spec 9147 17 9148
spec 15783 1 15784
= 15778 13
spec 4178 5 4179
refl 19
law 15788
subst 15786 18 9199 15787 15789
subst 15779 15780 31 15785 15790
= 1 15778
+ 15387 1
= 15793 9928
spec 4233 5 4234
spec 15794 1 15795
subst 15792 19 20 15796 15789
subst 15777 19 31 15791 15797
gen 15798
gen 15799
gen 15800
mp 35 15775 15801
intro 15802
+ 17 13
+ 135 17
= 1 15805
spec 4233 1 4234
spec 9146 5 15807
refl 26
law 15809
subst 15806 26 15804 15808 15810
= 15776 113
refl 20
law 15813
subst 15812 8 13 9447 15814
subst 15777 15804 26 15811 15815
subst 15779 20 26 15816 15796
gen 15817
gen 15818
gen 15819
mp 30 15803 15820
intro 15821
+ 18 193
+ 17 14520
= 15823 15824
imp 21 15825
all 15826
+ 8 0
+ 5 11838
= 15828 15829
ind 21
+ 18 0
= 15832 1
= 18 25
= 1 11808
refl 11838
law 15836
subst 15835 11838 1 11842 15837
refl 8
law 15839
subst 15834 1 11838 15838 15840
add0 8
law 15842
subst 15833 8 15829 15841 15843
mp 15830 15831 15844
+ 15387 6
= 15846 1
s 19
s 15778
= 15849 1
s 20
s 15776
= 15852 1
+ 17 9
+ 112 15461
= 15855 113
= 1 14534
subst 15857 14520 9 15510 14550
refl 15854
law 15859
subst 15856 9 14520 15858 15860
= 1 15855
addS 17 8
law 15863
subst 15862 15854 15851 15864 15860
subst 15853 15854 15824 15861 15865
= 15849 193
refl 15848
law 15868
subst 15867 19 20 1370 15869
subst 15850 15851 15824 15866 15870
addS 18 1
law 15872
subst 15847 15848 15824 15871 15873
intro 15874
gen 15875
mp 15827 15845 15876
gen 15877
gen 15878
mp 24 15822 15879
intro 15880
= 14520 11780
imp 14 15882
all 15883
= 11838 2
ind 14
+ 0 5
= 1 15887
refl 2
law 15889
subst 15888 2 1 15293 15890
subst 15271 1 2 15891 11842
mp 15885 15886 15892
= 15461 1
s 13
= 1 11783
spec 11 1 1370
spec 10 5 15897
subst 15896 11780 15895 15898 11854
= 15461 193
refl 9
law 15901
subst 15900 8 13 1370 15902
subst 15894 15895 11780 15899 15903
subst 14535 9 11780 15904 15510
intro 15905
gen 15906
mp 15884 15893 15907
gen 15908
mp 16 15881 15909
intro 15910
+ 6 193
s 14520
= 15912 15913
imp 10 15914
all 15915
+ 193 0
= 15917 11839
ind 10
+ 6 0
= 15920 1
subst 14473 1 11838 15838 14496
add0 193
law 15923
subst 15921 193 11839 15922 15924
mp 15918 15919 15925
+ 168 6
= 15927 1
s 7
s 11786
= 15930 1
s 9
s 15461
= 15933 193
refl 15932
law 15935
subst 15934 9 14520 15858 15936
= 15930 193
refl 15929
law 15939
subst 15938 7 9 1370 15940
subst 15931 15932 15913 15937 15941
addS 6 1
law 15943
subst 15928 15929 15913 15942 15944
intro 15945
gen 15946
mp 15916 15926 15947
gen 15948
mp 12 15911 15949
intro 15950
+ 0 193
= 15952 193
imp 3 15953
all 15954
+ 0 0
= 15956 0
ind 3
add0 0
law 15959
mp 15957 15958 15960
+ 0 6
= 15962 1
s 2
s 15887
= 15965 193
refl 15964
law 15967
subst 15966 2 1 1370 15968
addS 0 1
law 15970
subst 15963 15964 193 15969 15971
intro 15972
gen 15973
mp 15955 15961 15974
mp 4 15951 15975"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((((n0 = 0) → ((((n1 = 0) → (n3 = 0)) → ((((n1 = 0) → False) → (n3 = (Nat.succ 0))) → False)) → False)) → (((((n0 = (Nat.succ 0)) → (n3 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((n1 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n5) → False)) → False))) → ((((n1 = 0) → False) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n3) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False))))) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → (((((n0 = 0) → ((((n2 = 0) → (n4 = 0)) → ((((n2 = 0) → False) → (n4 = (Nat.succ 0))) → False)) → False)) → (((((n0 = (Nat.succ 0)) → (n4 = n2)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((n2 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n5) → False)) → False))) → ((((n2 = 0) → False) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n4) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n2) → False)) → False))))) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((((n0 = 0) → (((n1 = 0) → (n3 = 0)) ∧ (((n1 = 0) → False) → (n3 = (Nat.succ 0))))) ∧ (((n0 = (Nat.succ 0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → (n3 = 0)) ∧ ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n5)))) ∧ (((n1 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n3) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → (∃ n7 : Nat, ((n6 + n7) = n1))))))))))))) → ((((n0 = 0) → (((n2 = 0) → (n4 = 0)) ∧ (((n2 = 0) → False) → (n4 = (Nat.succ 0))))) ∧ (((n0 = (Nat.succ 0)) → (n4 = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → (n4 = 0)) ∧ ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, (((Nat.succ n2) + n6) = n5)))) ∧ (((n2 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n4) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → (∃ n7 : Nat, ((n6 + n7) = n2))))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
