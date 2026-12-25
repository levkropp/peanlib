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
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n9
= 42 43
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 40 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 4
+ 67 2
* 41 50
s 69
= 68 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 4
= 57 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 41
* 87 50
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 57 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 66 103
imp 47 104
all 105
all 106
all 107
s 57
+ 109 2
v n6
s 111
* 112 4
s 113
= 110 114
imp 115 8
all 116
imp 117 8
* 2 114
+ 119 57
= 12 120
imp 121 8
all 122
imp 123 8
imp 124 8
imp 118 125
imp 126 8
imp 127 8
imp 108 128
imp 129 8
imp 130 8
imp 38 131
imp 132 8
imp 133 8
imp 21 134
imp 135 8
imp 136 8
all 137
imp 138 8
imp 139 8
all 140
imp 141 8
s 43
= 42 143
imp 144 8
all 145
imp 146 8
imp 147 104
all 148
all 149
all 150
s 50
+ 152 2
s 112
* 154 4
s 155
= 153 156
imp 157 8
all 158
imp 159 8
* 2 156
+ 161 50
= 12 162
imp 163 8
all 164
imp 165 8
imp 166 8
imp 160 167
imp 168 8
imp 169 8
imp 151 170
imp 171 8
imp 172 8
imp 38 173
imp 174 8
imp 175 8
imp 21 176
imp 177 8
imp 178 8
all 179
imp 180 8
imp 181 8
all 182
imp 183 8
+ 39 2
* 22 12
= 185 186
imp 187 8
all 188
imp 189 8
+ 12 2
= 191 24
imp 190 192
+ 186 2
= 194 39
imp 195 8
all 196
imp 197 8
= 2 0
imp 198 199
imp 200 8
imp 193 201
imp 202 8
* 22 43
= 42 204
imp 205 8
all 206
imp 207 8
imp 208 104
all 209
all 210
all 211
* 57 39
s 213
+ 214 2
* 22 111
s 216
* 217 4
s 218
= 215 219
imp 220 8
all 221
imp 222 8
* 2 219
+ 224 213
= 12 225
imp 226 8
all 227
imp 228 8
imp 229 8
imp 223 230
imp 231 8
imp 232 8
imp 212 233
imp 234 8
imp 235 8
imp 38 236
imp 237 8
imp 238 8
imp 21 239
imp 240 8
imp 241 8
all 242
imp 243 8
imp 244 8
all 245
imp 246 8
s 204
= 42 248
imp 249 8
all 250
imp 251 8
imp 252 104
all 253
all 254
all 255
* 50 50
* 57 57
+ 257 258
s 259
+ 260 2
s 217
* 262 4
s 263
= 261 264
imp 265 8
all 266
imp 267 8
* 2 264
+ 269 259
= 12 270
imp 271 8
all 272
imp 273 8
imp 274 8
imp 268 275
imp 276 8
imp 277 8
imp 256 278
imp 279 8
imp 280 8
imp 38 281
imp 282 8
imp 283 8
imp 21 284
imp 285 8
imp 286 8
all 287
imp 288 8
imp 289 8
all 290
imp 291 8
s 248
= 42 293
imp 294 8
all 295
imp 296 8
imp 297 104
all 298
all 299
all 300
* 22 57
+ 302 50
* 50 303
s 304
+ 305 2
s 262
* 307 4
s 308
= 306 309
imp 310 8
all 311
imp 312 8
* 2 309
+ 314 304
= 12 315
imp 316 8
all 317
imp 318 8
imp 319 8
imp 313 320
imp 321 8
imp 322 8
imp 301 323
imp 324 8
imp 325 8
imp 38 326
imp 327 8
imp 328 8
imp 21 329
imp 330 8
imp 331 8
all 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
imp 292 338
imp 339 8
imp 340 8
imp 247 341
imp 342 8
imp 203 343
imp 184 344
imp 142 345
all 346
all 347
all 348
all 349"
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
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
s 51
+ 232 1
* 232 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
s 249
+ 250 1
= 251 0
imp 252 89
all 253
imp 254 89
* 249 127
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n5
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 250 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 262 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
s 18
+ 287 1
s 250
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 18
= 262 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 286 304
imp 271 305
imp 255 306
all 307
all 308
all 309
imp 231 89
imp 310 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
imp 231 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 216 6
imp 326 89
all 327
imp 328 89
all 329
= 251 51
imp 331 89
all 332
imp 333 89
imp 334 306
all 335
all 336
all 337
imp 248 89
imp 338 339
imp 340 89
imp 341 89
imp 248 342
imp 343 89
imp 344 89
imp 231 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
= 7 249
imp 354 89
all 355
imp 356 89
* 249 1
+ 358 5
= 359 17
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
all 367
imp 368 89
all 369
all 370
* 168 112
s 372
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 127
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
* 1 373
+ 387 5
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 377 393
imp 394 89
imp 386 395
all 396
all 397
all 398
all 399
imp 395 89
all 401
imp 402 89
all 403
all 404
all 405
= 216 17
imp 407 89
all 408
imp 409 89
= 216 5
imp 411 89
all 412
imp 413 89
= 216 69
imp 415 89
all 416
imp 417 89
imp 414 418
imp 410 419
all 420
all 421
* 112 1
= 423 17
imp 424 89
all 425
imp 426 89
= 423 69
imp 428 89
all 429
imp 430 89
imp 427 431
all 432
all 433
all 434
imp 173 108
all 436
all 437
= 25 69
imp 439 89
all 440
imp 441 89
imp 414 442
all 443
all 444
= 8 112
imp 446 89
all 447
imp 448 89
= 59 17
imp 450 89
all 451
imp 452 89
imp 449 453
imp 414 454
all 455
imp 121 89
imp 456 457
imp 458 89
imp 459 89
imp 414 460
imp 461 89
imp 462 89
all 463
imp 464 89
all 465
all 466
imp 414 197
all 468
* 5 5
* 5 470
s 471
= 58 472
imp 473 89
all 474
imp 475 89
imp 414 476
all 477
* 112 17
* 479 59
* 148 70
= 480 481
all 482
all 483
all 484
all 485
= 216 127
imp 487 89
all 488
imp 489 89
= 8 127
imp 491 89
all 492
imp 493 89
= 59 262
imp 495 89
all 496
imp 497 89
imp 494 498
imp 414 499
all 500
= 25 112
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
* 168 262
s 510
* 511 5
* 249 262
s 513
* 514 1
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 509 523
imp 505 524
imp 501 525
imp 490 526
all 527
all 528
all 529
all 530
s 70
* 5 532
+ 533 1
* 17 534
s 535
s 69
* 537 532
= 536 538
all 539
all 540
all 541
= 59 112
imp 543 89
all 544
imp 545 89
imp 204 546
imp 414 547
all 548
= 7 112
imp 550 89
all 551
imp 552 89
* 6 127
s 554
* 555 1
* 257 17
s 557
= 556 558
imp 559 89
all 560
imp 561 89
imp 553 562
all 563
imp 564 89
all 565
imp 566 89
imp 549 567
imp 410 568
all 569
all 570
s 358
+ 479 5
* 572 573
+ 17 574
* 1 573
+ 576 17
* 577 249
+ 578 5
= 575 579
all 580
all 581
all 582
all 583
* 257 1
= 585 5
imp 586 89
all 587
imp 588 89
+ 262 5
= 590 264
imp 591 89
all 592
imp 593 89
imp 594 89
imp 261 595
imp 596 89
imp 589 597
imp 271 598
all 599
all 600
all 601
all 602
all 603
= 216 112
imp 605 89
all 606
imp 607 89
= 59 127
imp 609 89
all 610
imp 611 89
imp 449 612
imp 414 613
all 614
= 5 264
imp 616 89
all 617
imp 618 89
imp 619 89
imp 261 620
imp 621 89
= 169 262
imp 623 89
all 624
imp 625 89
v n6
* 168 627
s 628
= 7 629
imp 630 89
all 631
imp 632 89
v n7
* 1 629
+ 635 5
= 634 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 633 641
imp 642 89
= 112 636
imp 644 89
all 645
imp 646 89
imp 647 89
imp 633 648
imp 649 89
imp 643 650
imp 626 651
all 652
all 653
imp 654 89
imp 622 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 449 660
imp 615 661
imp 608 662
all 663
all 664
all 665
all 666
imp 395 494
all 668
all 669
all 670
all 671
imp 200 509
all 673
all 674
s 127
+ 676 1
s 262
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 262
* 676 1
+ 686 17
= 687 262
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 249
imp 698 89
all 699
imp 700 89
+ 358 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 359 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 357 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 395 386
all 723
all 724
all 725
all 726
= 7 257
imp 728 89
all 729
imp 730 89
+ 263 5
= 262 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 271 740
all 741
all 742
all 743
all 744
all 745
= 128 5
imp 747 89
all 748
imp 749 89
* 168 127
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 112 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
imp 643 765
imp 626 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 456 773
imp 414 774
all 775
all 776
all 777
all 778
+ 249 1
s 683
= 780 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 112
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 169 627
imp 795 89
all 796
imp 797 89
* 168 634
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n8
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 395
imp 798 815
all 816
all 817
imp 818 89
imp 794 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
all 829
all 830
* 168 805
s 832
= 7 833
imp 834 89
all 835
imp 836 89
v n9
* 1 833
+ 839 5
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
imp 847 643
imp 626 848
all 849
all 850
= 169 112
imp 852 89
all 853
imp 854 89
= 262 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 643
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
s 634
= 251 873
imp 874 89
all 875
imp 876 89
imp 877 306
all 878
all 879
all 880
s 676
* 882 5
s 883
= 780 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 112
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 248 901
imp 902 89
imp 903 89
imp 231 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 251 805
imp 913 89
all 914
imp 915 89
imp 916 306
all 917
all 918
all 919
* 678 5
s 921
= 780 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 112
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 920 936
imp 937 89
imp 938 89
imp 248 939
imp 940 89
imp 941 89
imp 231 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 251 952
imp 953 89
all 954
imp 955 89
imp 956 306
all 957
all 958
all 959
+ 112 127
s 961
+ 962 1
s 678
s 964
* 965 5
s 966
= 963 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 961
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 960 981
imp 982 89
imp 983 89
imp 248 984
imp 985 89
imp 986 89
imp 231 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
imp 950 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 912 1001
all 1002
all 1003
imp 912 89
all 1005
imp 1006 89
all 1007
= 251 634
imp 1009 89
all 1010
imp 1011 89
imp 1012 306
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 248 1020
imp 1021 89
imp 1022 89
imp 231 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
all 1034
= 780 218
imp 1036 89
all 1037
imp 1038 89
+ 223 112
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 310 1048
imp 1049 89
imp 1050 89
imp 248 1051
imp 1052 89
imp 1053 89
imp 231 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 191
all 1063
= 780 235
imp 1065 89
all 1066
imp 1067 89
+ 240 112
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 338 1077
imp 1078 89
imp 1079 89
imp 248 1080
imp 1081 89
imp 1082 89
imp 231 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 1 51
imp 1091 1092
all 1093
s 873
= 251 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 306
all 1100
all 1101
all 1102
s 882
* 1104 5
s 1105
= 780 1106
imp 1107 89
all 1108
imp 1109 89
* 1 1106
+ 1111 112
= 17 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1110 1117
imp 1118 89
imp 1119 89
imp 1103 1120
imp 1121 89
imp 1122 89
imp 248 1123
imp 1124 89
imp 1125 89
imp 231 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 251 838
imp 1135 89
all 1136
imp 1137 89
imp 1138 306
all 1139
all 1140
all 1141
s 627
* 1143 5
s 1144
= 677 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 127
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 248 1162
imp 1163 89
imp 1164 89
imp 231 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
s 838
= 251 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 306
all 1179
all 1180
all 1181
s 1143
* 1183 5
s 1184
= 780 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 112
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1182 1199
imp 1200 89
imp 1201 89
imp 248 1202
imp 1203 89
imp 1204 89
imp 231 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
= 17 8
imp 1214 89
imp 1213 1215
imp 1216 89
imp 1217 89
imp 1173 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1134 1226
all 1227
all 1228
= 677 922
imp 1230 89
all 1231
imp 1232 89
+ 927 127
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1233 1239
imp 1240 89
imp 1241 89
imp 920 1242
imp 1243 89
imp 1244 89
imp 248 1245
imp 1246 89
imp 1247 89
imp 231 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 950 104
imp 1256 1257
all 1258
all 1259
= 251 951
imp 1261 89
all 1262
imp 1263 89
imp 1264 306
all 1265
all 1266
all 1267
* 964 5
s 1269
= 677 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 127
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1268 1284
imp 1285 89
imp 1286 89
imp 248 1287
imp 1288 89
imp 1289 89
imp 231 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
= 780 1270
imp 1299 89
all 1300
imp 1301 89
+ 1275 112
= 17 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1302 1308
imp 1309 89
imp 1310 89
imp 1268 1311
imp 1312 89
imp 1313 89
imp 248 1314
imp 1315 89
imp 1316 89
imp 231 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 104
imp 1298 1326
all 1327
all 1328
imp 1329 89
imp 1260 1330
imp 1331 89
all 1332
all 1260
+ 127 112
s 1335
+ 1336 1
= 1337 967
imp 1338 89
all 1339
imp 1340 89
+ 972 1335
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 960 1350
imp 1351 89
imp 1352 89
imp 248 1353
imp 1354 89
imp 1355 89
imp 231 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1325 1364
imp 1256 1365
all 1366
all 1367
all 1368
+ 678 1
= 1370 1145
imp 1371 89
all 1372
imp 1373 89
+ 1150 262
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 89
imp 1142 1383
imp 1384 89
imp 1385 89
imp 248 1386
imp 1387 89
imp 1388 89
imp 231 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 677 1185
imp 1398 89
all 1399
imp 1400 89
+ 1190 127
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 1182 1410
imp 1411 89
imp 1412 89
imp 248 1413
imp 1414 89
imp 1415 89
imp 231 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 1174
= 251 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 306
all 1430
all 1431
all 1432
s 1183
* 1434 5
s 1435
= 780 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 112
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1433 1450
imp 1451 89
imp 1452 89
imp 248 1453
imp 1454 89
imp 1455 89
imp 231 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 1 18
imp 1464 1465
imp 1424 1466
imp 1397 1467
all 1468
all 1469
all 1470
all 1471
v n11
+ 1473 805
s 1474
= 251 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 306
all 1480
all 1481
all 1482
* 634 127
* 627 112
+ 1484 1485
s 1486
+ 1487 1
+ 805 262
s 1489
s 1490
* 1491 5
s 1492
= 1488 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 1486
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1483 1507
imp 1508 89
imp 1509 89
imp 248 1510
imp 1511 89
imp 1512 89
imp 231 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
s 1475
= 251 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 306
all 1527
all 1528
all 1529
* 634 112
* 627 1335
+ 1531 1532
s 1533
+ 1534 1
s 1491
* 1536 5
s 1537
= 1535 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 1533
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 89
imp 1530 1552
imp 1553 89
imp 1554 89
imp 248 1555
imp 1556 89
imp 1557 89
imp 231 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1521 1567
imp 1568 89
imp 1325 1569
imp 1256 1570
all 1571
all 1572
all 1573
imp 1325 1574
imp 1256 1575
all 1576
all 1577
all 1578
* 232 805
s 1580
= 251 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 306
all 1586
all 1587
all 1588
* 127 127
* 112 112
+ 1590 1591
s 1592
+ 1593 1
* 232 262
s 1595
s 1596
* 1597 5
s 1598
= 1594 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 1592
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1589 1613
imp 1614 89
imp 1615 89
imp 248 1616
imp 1617 89
imp 1618 89
imp 231 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
s 1581
= 251 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 306
all 1633
all 1634
all 1635
* 127 112
* 112 1335
+ 1637 1638
s 1639
+ 1640 1
s 1597
* 1642 5
s 1643
= 1641 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 1639
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 89
imp 1636 1658
imp 1659 89
imp 1660 89
imp 248 1661
imp 1662 89
imp 1663 89
imp 231 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1627 1673
imp 1674 89
imp 1325 1675
imp 1256 1676
all 1677
all 1678
all 1679
imp 1325 108
imp 1256 1681
all 1682
all 1683
all 1684
* 232 1473
= 251 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 306
all 1691
all 1692
all 1693
+ 873 1
* 1581 5
s 1696
= 1695 1697
imp 1698 89
all 1699
imp 1700 89
* 1 1697
+ 1702 634
= 17 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1701 1708
imp 1709 89
imp 1710 89
imp 1694 1711
imp 1712 89
imp 1713 89
imp 248 1714
imp 1715 89
imp 1716 89
imp 231 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
= 251 1473
imp 1726 89
all 1727
imp 1728 89
imp 1729 306
all 1730
all 1731
all 1732
+ 1143 1
* 951 5
s 1735
= 1734 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 627
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1733 1750
imp 1751 89
imp 1752 89
imp 248 1753
imp 1754 89
imp 1755 89
imp 231 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
+ 1473 51
= 251 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 306
all 1770
all 1771
all 1772
+ 805 51
s 1774
* 1775 5
s 1776
= 1370 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 262
= 17 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
imp 1790 89
imp 1773 1791
imp 1792 89
imp 1793 89
imp 248 1794
imp 1795 89
imp 1796 89
imp 231 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
= 677 1736
imp 1806 89
all 1807
imp 1808 89
+ 1741 127
= 17 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1809 1815
imp 1816 89
imp 1817 89
imp 1733 1818
imp 1819 89
imp 1820 89
imp 248 1821
imp 1822 89
imp 1823 89
imp 231 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
* 232 112
= 25 1833
imp 1834 89
all 1835
imp 1836 89
* 232 17
= 8 1838
imp 1837 1839
+ 1833 1
= 1841 17
imp 1842 89
all 1843
imp 1844 89
imp 1845 191
imp 1846 89
imp 1840 1847
imp 1848 89
= 127 423
imp 1849 1850
imp 1832 1851
imp 1805 1852
imp 1764 1853
imp 1725 1854
all 1855
all 1856
all 1857
all 1858
all 1859
all 1860
* 232 838
s 1862
= 251 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 306
all 1868
all 1869
all 1870
* 262 262
+ 1590 1872
s 1873
+ 1874 1
* 232 627
s 1876
s 1877
* 1878 5
s 1879
= 1875 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 1873
= 17 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
imp 1893 89
imp 1871 1894
imp 1895 89
imp 1896 89
imp 248 1897
imp 1898 89
imp 1899 89
imp 231 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
s 1863
= 251 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 306
all 1914
all 1915
all 1916
+ 1595 127
* 127 1918
s 1919
+ 1920 1
s 1878
* 1922 5
s 1923
= 1921 1924
imp 1925 89
all 1926
imp 1927 89
* 1 1924
+ 1929 1919
= 17 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1928 1935
imp 1936 89
imp 1937 89
imp 1917 1938
imp 1939 89
imp 1940 89
imp 248 1941
imp 1942 89
imp 1943 89
imp 231 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1908 1953
imp 1954 89
= 251 1862
imp 1956 89
all 1957
imp 1958 89
imp 1959 306
all 1960
all 1961
all 1962
* 262 112
s 1964
+ 1965 1
* 1877 5
s 1967
= 1966 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 1964
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
imp 1981 89
imp 1963 1982
imp 1983 89
imp 1984 89
imp 248 1985
imp 1986 89
imp 1987 89
imp 231 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
hyp
v n10
* 232 1998
= 251 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 306
all 2004
all 2005
all 2006
* 232 634
s 2008
* 2009 5
s 2010
= 780 2011
imp 2012 89
all 2013
imp 2014 89
* 1 2011
+ 2016 112
= 17 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2015 2022
imp 2023 89
imp 2024 89
imp 2007 2025
imp 2026 89
imp 2027 89
imp 248 2028
imp 2029 89
imp 2030 89
imp 231 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
spec 1034 1833 1997
* 627 127
s 2043
+ 2044 1
= 2045 2011
imp 2046 89
all 2047
imp 2048 89
+ 2016 2043
= 17 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 2057 89
imp 2007 2058
imp 2059 89
imp 2060 89
imp 248 2061
imp 2062 89
imp 2063 89
imp 231 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
= 780 1697
imp 2073 89
all 2074
imp 2075 89
+ 1702 112
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 2084 89
imp 1694 2085
imp 2086 89
imp 2087 89
imp 248 2088
imp 2089 89
imp 2090 89
imp 231 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
= 128 1833
imp 2100 89
all 2101
imp 2102 89
= 135 1838
imp 2103 2104
= 1841 127
imp 2106 89
all 2107
imp 2108 89
= 5 0
imp 2109 2110
imp 2111 89
imp 2105 2112
imp 2113 89
= 251 1998
imp 2115 89
all 2116
imp 2117 89
imp 2118 306
all 2119
all 2120
all 2121
* 873 5
s 2123
= 1734 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 627
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 89
imp 2122 2138
imp 2139 89
imp 2140 89
imp 248 2141
imp 2142 89
imp 2143 89
imp 231 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
+ 1998 51
= 251 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 306
all 2158
all 2159
all 2160
+ 634 51
s 2162
* 2163 5
s 2164
= 1370 2165
imp 2166 89
all 2167
imp 2168 89
* 1 2165
+ 2170 262
= 17 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2169 2176
imp 2177 89
imp 2178 89
imp 2161 2179
imp 2180 89
imp 2181 89
imp 248 2182
imp 2183 89
imp 2184 89
imp 231 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
= 677 1697
imp 2194 89
all 2195
imp 2196 89
+ 1702 127
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2197 2203
imp 2204 89
imp 2205 89
imp 1694 2206
imp 2207 89
imp 2208 89
imp 248 2209
imp 2210 89
imp 2211 89
imp 231 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 1695 1736
imp 2221 89
all 2222
imp 2223 89
+ 1741 634
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 1733 2233
imp 2234 89
imp 2235 89
imp 248 2236
imp 2237 89
imp 2238 89
imp 231 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
= 1734 1777
imp 2248 89
all 2249
imp 2250 89
+ 1782 627
= 17 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2251 2257
imp 2258 89
imp 2259 89
imp 1773 2260
imp 2261 89
imp 2262 89
imp 248 2263
imp 2264 89
imp 2265 89
imp 231 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
+ 262 1
* 232 127
= 2275 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 2100
+ 2276 1
= 2282 262
imp 2283 89
all 2284
imp 2285 89
imp 2286 191
imp 2287 89
imp 2281 2288
imp 2289 89
* 127 1
= 5 2291
imp 2290 2292
imp 2247 2293
imp 2274 2294
imp 2247 2295
imp 2220 2296
v n12
* 232 2298
= 251 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 306
all 2304
all 2305
all 2306
* 1863 5
s 2308
= 1370 2309
imp 2310 89
all 2311
imp 2312 89
* 1 2309
+ 2314 262
= 17 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2313 2320
imp 2321 89
imp 2322 89
imp 2307 2323
imp 2324 89
imp 2325 89
imp 248 2326
imp 2327 89
imp 2328 89
imp 231 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
= 251 2298
imp 2338 89
all 2339
imp 2340 89
imp 2341 306
all 2342
all 2343
all 2344
+ 951 1
* 1174 5
s 2347
= 2346 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 805
= 17 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
imp 2361 89
imp 2345 2362
imp 2363 89
imp 2364 89
imp 248 2365
imp 2366 89
imp 2367 89
imp 231 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
+ 2298 51
= 251 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 306
all 2382
all 2383
all 2384
+ 838 51
s 2386
* 2387 5
s 2388
= 1695 2389
imp 2390 89
all 2391
imp 2392 89
* 1 2389
+ 2394 634
= 17 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2393 2400
imp 2401 89
imp 2402 89
imp 2385 2403
imp 2404 89
imp 2405 89
imp 248 2406
imp 2407 89
imp 2408 89
imp 231 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
= 677 2348
imp 2418 89
all 2419
imp 2420 89
+ 2353 127
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2421 2427
imp 2428 89
imp 2429 89
imp 2345 2430
imp 2431 89
imp 2432 89
imp 248 2433
imp 2434 89
imp 2435 89
imp 231 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
= 25 1595
imp 2445 89
all 2446
imp 2447 89
= 8 2276
imp 2448 2449
+ 1595 1
= 2451 17
imp 2452 89
all 2453
imp 2454 89
imp 2455 191
imp 2456 89
imp 2450 2457
imp 2458 89
* 262 1
= 17 2460
imp 2459 2461
imp 2444 2462
imp 2417 2463
imp 2376 2464
imp 2337 2465
all 2466
v n13
* 232 2468
= 251 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 306
all 2474
all 2475
all 2476
s 1999
* 2478 5
s 2479
= 1734 2480
imp 2481 89
all 2482
imp 2483 89
* 1 2480
+ 2485 627
= 17 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2484 2491
imp 2492 89
imp 2493 89
imp 2477 2494
imp 2495 89
imp 2496 89
imp 248 2497
imp 2498 89
imp 2499 89
imp 231 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
= 251 2468
imp 2509 89
all 2510
imp 2511 89
imp 2512 306
all 2513
all 2514
all 2515
+ 1174 1
s 1998
* 2518 5
s 2519
= 2517 2520
imp 2521 89
all 2522
imp 2523 89
* 1 2520
+ 2525 838
= 17 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2524 2531
imp 2532 89
imp 2533 89
imp 2516 2534
imp 2535 89
imp 2536 89
imp 248 2537
imp 2538 89
imp 2539 89
imp 231 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
+ 2468 51
= 251 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 306
all 2554
all 2555
all 2556
s 2153
* 2558 5
s 2559
= 1370 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 262
= 17 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
imp 2573 89
imp 2557 2574
imp 2575 89
imp 2576 89
imp 248 2577
imp 2578 89
imp 2579 89
imp 231 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
= 677 2520
imp 2589 89
all 2590
imp 2591 89
+ 2525 127
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2592 2598
imp 2599 89
imp 2600 89
imp 2516 2601
imp 2602 89
imp 2603 89
imp 248 2604
imp 2605 89
imp 2606 89
imp 231 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
* 627 1
= 112 2616
imp 1849 2617
imp 2615 2618
imp 2588 2619
imp 2548 2620
imp 2508 2621
all 2622
all 2623
v n14
* 232 2625
= 251 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 306
all 2631
all 2632
all 2633
s 1686
* 2635 5
s 2636
= 1695 2637
imp 2638 89
all 2639
imp 2640 89
* 1 2637
+ 2642 634
= 17 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2641 2648
imp 2649 89
imp 2650 89
imp 2634 2651
imp 2652 89
imp 2653 89
imp 248 2654
imp 2655 89
imp 2656 89
imp 231 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
= 251 2625
imp 2666 89
all 2667
imp 2668 89
imp 2669 306
all 2670
all 2671
all 2672
s 1473
* 2674 5
s 2675
= 1734 2676
imp 2677 89
all 2678
imp 2679 89
* 1 2676
+ 2681 627
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
imp 2689 89
imp 2673 2690
imp 2691 89
imp 2692 89
imp 248 2693
imp 2694 89
imp 2695 89
imp 231 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
+ 2625 51
= 251 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 306
all 2710
all 2711
all 2712
s 1765
* 2714 5
s 2715
= 1370 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 262
= 17 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
imp 2729 89
imp 2713 2730
imp 2731 89
imp 2732 89
imp 248 2733
imp 2734 89
imp 2735 89
imp 231 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 677 2676
imp 2745 89
all 2746
imp 2747 89
+ 2681 127
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2748 2754
imp 2755 89
imp 2756 89
imp 2673 2757
imp 2758 89
imp 2759 89
imp 248 2760
imp 2761 89
imp 2762 89
imp 231 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 1851
imp 2744 2772
imp 2704 2773
imp 2665 2774
all 2775
all 2776
all 2777
v n15
* 232 2779
= 251 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 306
all 2785
all 2786
all 2787
s 2299
* 2789 5
s 2790
= 1695 2791
imp 2792 89
all 2793
imp 2794 89
* 1 2791
+ 2796 634
= 17 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2795 2802
imp 2803 89
imp 2804 89
imp 2788 2805
imp 2806 89
imp 2807 89
imp 248 2808
imp 2809 89
imp 2810 89
imp 231 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
= 251 2779
imp 2820 89
all 2821
imp 2822 89
imp 2823 306
all 2824
all 2825
all 2826
s 2298
* 2828 5
s 2829
= 1734 2830
imp 2831 89
all 2832
imp 2833 89
* 1 2830
+ 2835 627
= 17 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2834 2841
imp 2842 89
imp 2843 89
imp 2827 2844
imp 2845 89
imp 2846 89
imp 248 2847
imp 2848 89
imp 2849 89
imp 231 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
+ 2779 51
= 251 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 306
all 2864
all 2865
all 2866
s 2377
* 2868 5
s 2869
= 1370 2870
imp 2871 89
all 2872
imp 2873 89
* 1 2870
+ 2875 262
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
imp 2883 89
imp 2867 2884
imp 2885 89
imp 2886 89
imp 248 2887
imp 2888 89
imp 2889 89
imp 231 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
= 677 2830
imp 2899 89
all 2900
imp 2901 89
+ 2835 127
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2902 2908
imp 2909 89
imp 2910 89
imp 2827 2911
imp 2912 89
imp 2913 89
imp 248 2914
imp 2915 89
imp 2916 89
imp 231 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 1851
imp 2898 2926
imp 2858 2927
imp 2819 2928
all 2929
all 2930
all 2931
all 2932
spec 1860 127 1997
spec 2933 1 2934
spec 2778 112 2935
spec 2624 17 2936
spec 2467 112 2937
spec 2297 5 2938
mp 2039 2939 1997
mp 2152 2940 1997
= 251 627
imp 2942 89
all 2943
imp 2944 89
imp 2945 306
all 2946
all 2947
all 2948
* 249 5
s 2950
= 1734 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 627
= 17 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
imp 2964 89
imp 2949 2965
imp 2966 89
imp 2967 89
imp 248 2968
imp 2969 89
imp 2970 89
imp 231 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
+ 127 51
= 678 1
+ 51 127
+ 262 51
= 1 2983
+ 1 262
= 2275 2985
spec 15 127 1997
spec 2986 51 2987
refl 2980
law 2989
subst 2984 2980 2982 2988 2990
= 2983 1
+ 127 0
s 2993
+ 262 0
s 2995
= 2996 193
add0 127
law 2998
refl 2994
law 3000
subst 2997 2993 127 2999 3001
addS 127 0
law 3003
subst 2992 2994 676 3002 3004
subst 2984 2980 676 3005 2990
subst 2981 2980 2982 2988 3006
subst 2981 2982 2980 2991 3007
subst 2979 676 2980 3008 1997
mp 2193 2941 3009
mp 2152 3010 1997
mp 2114 3011 1997
subst 2099 1 148 3012 1997
mp 2072 1997 3013
intro 3014
gen 3015
mp 2041 2042 3016
intro 3017
dne 3018
mp 1996 1997 3019
= 251 2478
imp 3021 89
all 3022
imp 3023 89
imp 3024 306
all 3025
all 3026
all 3027
s 2009
* 3029 5
s 3030
= 780 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 112
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3028 3045
imp 3046 89
imp 3047 89
imp 248 3048
imp 3049 89
imp 3050 89
imp 231 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
* 17 17
+ 3060 470
+ 470 3060
+ 1591 1
+ 1 1591
= 3063 3064
spec 15 3060 1997
spec 3065 470 3066
+ 1872 1590
s 3068
+ 3069 1
= 3070 1880
imp 3071 89
all 3072
imp 3073 89
+ 1885 3068
= 17 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
imp 3082 89
imp 1871 3083
imp 3084 89
imp 3085 89
imp 248 3086
imp 3087 89
imp 3088 89
imp 231 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
* 262 127
+ 262 127
* 127 3099
+ 3098 3100
s 3101
+ 3102 1
= 3103 1924
imp 3104 89
all 3105
imp 3106 89
+ 1929 3101
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 3115 89
imp 1917 3116
imp 3117 89
imp 3118 89
imp 248 3119
imp 3120 89
imp 3121 89
imp 231 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3097 3131
= 251 2518
imp 3133 89
all 3134
imp 3135 89
imp 3136 306
all 3137
all 3138
all 3139
* 1095 5
s 3141
= 780 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 112
= 17 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
imp 3155 89
imp 3140 3156
imp 3157 89
imp 3158 89
imp 248 3159
imp 3160 89
imp 3161 89
imp 231 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
* 627 627
+ 3171 1591
s 3172
+ 3173 1
= 3174 3031
imp 3175 89
all 3176
imp 3177 89
+ 3036 3172
= 17 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3178 3184
imp 3185 89
imp 3186 89
imp 3028 3187
imp 3188 89
imp 3189 89
imp 248 3190
imp 3191 89
imp 3192 89
imp 231 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
s 2478
= 251 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 306
all 3207
all 3208
all 3209
+ 627 112
* 112 3211
+ 1485 3212
s 3213
+ 3214 1
s 3029
* 3216 5
s 3217
= 3215 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 3213
= 17 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
imp 3231 89
imp 3210 3232
imp 3233 89
imp 3234 89
imp 248 3235
imp 3236 89
imp 3237 89
imp 231 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3201 3247
imp 3248 89
imp 3170 3249
imp 2152 3250
= 251 2674
imp 3252 89
all 3253
imp 3254 89
imp 3255 306
all 3256
all 3257
all 3258
* 952 5
s 3260
= 780 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 112
= 17 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 89
imp 3259 3275
imp 3276 89
imp 3277 89
imp 248 3278
imp 3279 89
imp 3280 89
imp 231 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
= 251 2635
imp 3290 89
all 3291
imp 3292 89
imp 3293 306
all 3294
all 3295
all 3296
* 1628 5
s 3298
= 1594 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 1592
= 17 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
imp 3312 89
imp 3297 3313
imp 3314 89
imp 3315 89
imp 248 3316
imp 3317 89
imp 3318 89
imp 231 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
s 2635
= 251 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 306
all 3333
all 3334
all 3335
s 1628
* 3337 5
s 3338
= 1641 3339
imp 3340 89
all 3341
imp 3342 89
* 1 3339
+ 3344 1639
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3343 3350
imp 3351 89
imp 3352 89
imp 3336 3353
imp 3354 89
imp 3355 89
imp 248 3356
imp 3357 89
imp 3358 89
imp 231 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3327 3368
imp 3369 89
imp 3289 3370
imp 1832 3371
all 3372
spec 1679 112 1997
spec 3373 17 3374
spec 3251 5 3375
mp 1397 3376 1997
mp 1424 3377 1997
mp 3097 1997 1997
intro 3379
intro 3380
mp 3132 3378 3381
intro 3382
dne 3383
subst 3059 3061 3062 3067 3384
mp 1908 1997 3385
= 780 3218
imp 3387 89
all 3388
imp 3389 89
+ 3223 112
= 17 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3390 3396
imp 3397 89
imp 3398 89
imp 3210 3399
imp 3400 89
imp 3401 89
imp 248 3402
imp 3403 89
imp 3404 89
imp 231 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
* 5 18
+ 69 3414
+ 1838 5
* 5 3416
+ 112 17
* 17 3418
+ 479 3419
= 3420 1
* 5 17
+ 3422 3422
+ 470 3423
+ 1833 17
* 17 3425
= 1 3426
= 3426 1
+ 17 17
+ 5 3429
* 5 3430
+ 112 112
+ 17 3432
* 17 3433
= 3434 1
* 5 3429
+ 470 3436
* 17 3432
+ 3060 3438
+ 3060 1
= 3439 3440
* 17 113
* 17 112
+ 3443 70
= 3442 3444
* 112 8
+ 148 423
= 3446 3447
all 3448
spec 74 5 1997
spec 3449 17 3450
spec 3445 17 3451
refl 3437
law 3453
subst 3441 3436 3423 3452 3454
* 17 25
+ 3060 70
= 3456 3457
spec 3449 5 3450
spec 3458 3429 3459
subst 3435 3437 3424 3455 3460
= 3426 70
= 3425 1
+ 3429 5
+ 3432 17
= 3465 1
+ 5 17
+ 17 3467
+ 112 25
+ 17 113
= 3469 3470
+ 127 8
+ 5 128
= 3472 3473
all 3474
spec 34 17 1997
spec 3475 5 3476
spec 3471 17 3477
+ 17 18
+ 112 3418
= 3480 113
+ 1 112
= 113 3482
spec 15 17 1997
spec 3483 5 3484
refl 3479
law 3486
subst 3481 18 3467 3485 3487
+ 3432 1
+ 112 113
= 3489 3490
+ 127 5
+ 3492 1
= 3493 3472
all 3494
spec 23 17 1997
spec 3495 17 3496
spec 3491 5 3497
subst 3466 3479 3468 3488 3498
subst 3466 3468 3430 3478 3499
= 3425 42
= 1833 1
+ 51 51
* 3503 17
* 3503 112
= 3505 1
* 51 17
+ 3507 3507
* 51 112
+ 3509 3509
= 3510 1
+ 17 3507
+ 112 3509
= 3513 113
spec 56 17 1997
refl 3512
law 3516
subst 3514 3507 17 3515 3517
+ 1 3509
= 3510 3519
refl 3508
law 3521
subst 3520 3507 17 3515 3522
subst 3511 3512 3429 3518 3523
* 3503 1
+ 55 55
= 3525 3526
+ 51 5
* 3528 1
+ 55 59
= 3529 3530
all 3531
spec 80 51 1997
spec 3532 51 3533
spec 3527 17 3534
subst 3506 3508 3429 3524 3535
* 1 112
= 1833 3537
= 1 3503
= 3503 1
+ 51 0
s 3541
= 3542 193
add0 51
law 3544
refl 3542
law 3546
subst 3543 3541 51 3545 3547
addS 51 0
law 3549
subst 3540 3542 232 3548 3550
refl 3503
law 3552
subst 3539 3503 232 3551 3553
refl 1838
law 3555
subst 3538 232 3503 3554 3556
subst 3502 3504 3429 3536 3557
refl 3416
law 3559
subst 3501 1838 3429 3558 3560
subst 3463 3464 3430 3500 3561
refl 3417
law 3563
subst 3462 3416 3430 3562 3564
subst 3428 3431 3424 3461 3565
subst 3427 3417 3424 3566 3564
+ 470 3422
+ 3422 3568
+ 3443 3440
+ 3443 1
+ 3060 3571
= 3570 3572
* 112 127
+ 3574 8
+ 3574 1
+ 5 3576
= 3575 3577
all 3578
spec 34 3422 1997
spec 3579 470 3580
spec 3573 3422 3581
+ 3422 3414
+ 3443 3419
= 3584 3571
= 3419 1
* 5 3467
spec 3458 17 3459
= 3419 70
refl 3414
law 3590
subst 3589 18 3467 3485 3591
subst 3586 3587 3568 3588 3592
refl 3583
law 3594
subst 3585 3414 3568 3593 3595
+ 1 3419
= 3420 3597
= 423 3537
spec 66 17 1997
spec 3599 5 3600
refl 3415
law 3602
subst 3598 69 3422 3601 3603
subst 3421 3583 3569 3596 3604
subst 3421 3569 3424 3582 3605
subst 3421 3424 3417 3567 3606
mp 3130 1997 1997
intro 3608
intro 3609
mp 3132 3378 3610
intro 3611
dne 3612
subst 3413 3415 3417 3607 3613
mp 1952 3386 3614
intro 3615
mp 1955 3020 3616
intro 3617
intro 3618
intro 3619
intro 3620
gen 3621
gen 3622
gen 3623
gen 3624
intro 3625
+ 1591 3060
+ 127 3627
+ 423 3627
= 3628 3629
* 127 5
+ 3631 1
= 2275 3632
= 262 3631
imp 3633 3634
+ 627 1
= 3636 8
= 627 5
imp 3637 3638
all 3639
spec 40 127 1997
spec 3640 423 3641
spec 3635 3627 3642
+ 262 1592
= 3644 1
= 1639 1
* 112 1838
+ 3647 3060
* 127 1833
+ 3649 1591
= 3650 1
* 112 113
+ 3652 3060
* 127 3492
+ 3654 1591
= 3655 1
+ 3060 1591
+ 3537 3657
+ 3631 1592
= 1 3659
= 3659 1
+ 3537 3627
* 5 127
+ 3663 1592
+ 3663 1
= 3664 3665
+ 1590 1
+ 1 1590
= 3667 3668
spec 15 1591 1997
spec 3669 3060 3670
refl 3662
law 3672
subst 3666 3627 3657 3671 3673
+ 1 1592
= 3659 3675
* 1 127
= 2291 3677
spec 66 112 1997
spec 3678 1 3679
refl 3629
law 3681
subst 3676 423 3537 3680 3682
subst 3661 3662 3658 3674 3683
subst 3660 3629 3658 3684 3682
+ 3537 1591
+ 3686 3060
+ 3663 1590
+ 3688 1591
= 3689 1
+ 3688 1
+ 3663 3667
= 3691 3692
* 17 262
+ 3694 5
+ 3695 1
+ 3694 8
= 3696 3697
all 3698
spec 23 3537 1997
spec 3699 1591 3700
spec 3693 3060 3701
subst 3690 3662 3658 3674 3702
= 3655 3064
= 3654 1
* 112 3482
+ 5 127
* 127 3707
= 3708 1
+ 423 1591
+ 3631 1590
= 3711 3668
refl 3710
law 3713
subst 3712 423 3537 3680 3714
* 127 8
+ 3631 2291
= 3716 3717
* 262 8
* 262 5
+ 3720 2460
= 3719 3721
all 3722
spec 74 112 1997
spec 3723 1 3724
spec 3718 112 3725
subst 3709 3710 3686 3715 3726
= 3654 2291
+ 1 127
= 128 3729
spec 15 112 1997
spec 3730 1 3731
refl 3652
law 3733
subst 3728 113 3482 3732 3734
subst 3705 3706 3686 3727 3735
refl 3653
law 3737
subst 3704 3652 3686 3736 3738
subst 3656 3687 3658 3703 3739
subst 3656 3658 3629 3685 3740
+ 2291 1591
= 3650 3742
= 1 3492
= 3492 1
mp 1840 1997 1997
intro 3746
intro 3747
mp 1848 1997 3748
intro 3749
dne 3750
= 113 1833
imp 3752 89
all 3753
imp 3754 89
= 113 127
imp 3756 89
all 3757
imp 3758 89
imp 750 121
imp 3759 3760
= 128 17
imp 3762 89
all 3763
imp 3764 89
imp 108 750
imp 3765 3766
all 3767
spec 125 5 1997
spec 3768 17 3769
spec 3761 1838 3770
= 1370 3261
imp 3772 89
all 3773
imp 3774 89
+ 3266 262
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3775 3781
imp 3782 89
imp 3783 89
imp 3259 3784
imp 3785 89
imp 3786 89
imp 248 3787
imp 3788 89
imp 3789 89
imp 231 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
= 1370 2348
imp 3799 89
all 3800
imp 3801 89
+ 2353 262
= 17 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3802 3808
imp 3809 89
imp 3810 89
imp 2345 3811
imp 3812 89
imp 3813 89
imp 248 3814
imp 3815 89
imp 3816 89
imp 231 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
= 251 2828
imp 3826 89
all 3827
imp 3828 89
imp 3829 306
all 3830
all 3831
all 3832
* 1425 5
s 3834
= 780 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 112
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
imp 3848 89
imp 3833 3849
imp 3850 89
imp 3851 89
imp 248 3852
imp 3853 89
imp 3854 89
imp 231 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 121
imp 3825 3864
s 2468
= 251 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 306
all 3871
all 3872
all 3873
s 2518
* 3875 5
s 3876
= 780 3877
imp 3878 89
all 3879
imp 3880 89
* 1 3877
+ 3882 112
= 17 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3881 3888
imp 3889 89
imp 3890 89
imp 3874 3891
imp 3892 89
imp 3893 89
imp 248 3894
imp 3895 89
imp 3896 89
imp 231 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 108
imp 2615 3906
all 3907
spec 1684 262 1997
spec 3908 5 3909
spec 3865 17 3910
mp 1832 3911 1997
+ 627 51
= 3913 1
+ 51 262
= 1 1143
= 1143 1
+ 1 627
= 3636 3918
spec 15 262 1997
spec 3919 51 3920
= 1 3913
+ 627 0
s 3923
= 3924 193
add0 262
law 3926
refl 2996
law 3928
subst 3925 2995 262 3927 3929
addS 262 0
law 3931
subst 3914 2996 678 3930 3932
refl 2983
law 3934
subst 3922 2983 678 3933 3935
subst 3917 2983 3915 3921 3936
refl 678
law 3938
subst 3916 678 3915 3937 3939
subst 3914 3915 678 3940 3921
subst 2979 2983 678 3941 1997
mp 3798 3912 3942
mp 505 3771 3943
= 3429 1838
spec 3753 17 1997
= 1 1833
subst 3947 1838 3429 3558 3556
mp 3945 3946 3948
intro 3949
mp 3755 3944 3950
mp 1837 3751 3951
= 13 3492
= 1 17
= 780 2348
imp 3955 89
all 3956
imp 3957 89
+ 2353 112
= 17 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
imp 3966 89
imp 2345 3967
imp 3968 89
imp 3969 89
imp 248 3970
imp 3971 89
imp 3972 89
imp 231 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
= 17 1
imp 3981 3982
imp 3825 3983
= 780 2520
imp 3985 89
all 3986
imp 3987 89
+ 2525 112
= 17 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3988 3994
imp 3995 89
imp 3996 89
imp 2516 3997
imp 3998 89
imp 3999 89
imp 248 4000
imp 4001 89
imp 4002 89
imp 231 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 104
imp 2615 4012
all 4013
spec 1260 262 1997
spec 4014 5 4015
spec 3984 112 4016
mp 1832 4017 1997
mp 1764 4018 1997
refl 5
law 4020
subst 3954 5 112 4019 4021
refl 113
law 4023
subst 3953 112 5 4022 4024
refl 8
law 4026
subst 1465 8 113 4025 4027
subst 3745 8 1838 3952 4028
subst 3744 113 1838 4029 4024
refl 3648
law 4031
subst 3743 1838 113 4030 4032
subst 3651 3653 3629 3741 4033
+ 3443 3443
+ 3060 4035
= 1 3650
+ 4035 3060
+ 3574 3574
+ 4039 1591
= 4040 1
+ 3060 3443
+ 3443 4042
+ 3574 3063
+ 1591 3576
= 4044 4045
* 127 262
+ 4047 8
+ 4047 1
+ 5 4049
= 4048 4050
all 4051
spec 34 3443 1997
spec 4052 3060 4053
spec 4046 3443 4054
+ 3443 3060
+ 3443 4056
+ 3574 1591
+ 3574 4058
= 4059 3576
+ 1 3574
= 3576 4061
spec 15 3443 1997
spec 4062 3060 4063
refl 4057
law 4065
subst 4060 4056 4042 4064 4066
+ 4039 1
+ 3574 3576
= 4068 4069
+ 4047 5
+ 4071 1
= 4072 4048
all 4073
spec 23 3443 1997
spec 4074 3443 4075
spec 4070 3060 4076
subst 4041 4057 4043 4067 4077
subst 4041 4043 4036 4055 4078
= 3650 3064
= 3649 1
* 112 3429
* 127 3432
= 4083 1
+ 479 479
+ 1637 1637
= 4086 1
+ 3443 479
+ 3574 1637
= 4089 3576
spec 3678 17 3679
refl 4088
law 4092
subst 4090 479 3443 4091 4093
+ 1 1637
= 4086 4095
refl 4085
law 4097
subst 4096 479 3443 4091 4098
subst 4087 4088 4035 4094 4099
* 127 113
+ 1637 2291
= 4101 4102
spec 3723 17 3724
spec 4103 17 4104
subst 4084 4085 4035 4100 4105
= 3649 2291
refl 3647
law 4108
subst 4107 1838 3429 3558 4109
subst 4081 4082 4035 4106 4110
subst 4080 3647 4035 4111 4032
subst 3651 4038 4036 4079 4112
subst 4037 3648 4036 4113 4032
+ 3574 1638
= 4115 3576
= 1638 1
+ 17 112
* 17 4118
+ 1591 423
= 3652 4120
all 3718
spec 74 17 1997
spec 4122 17 4123
spec 4121 112 4124
= 1638 423
spec 3730 17 3731
refl 3419
law 4128
subst 4126 3418 4118 4127 4129
subst 4117 4119 4042 4125 4130
refl 3584
law 4132
subst 4116 3419 4042 4131 4133
+ 1 1638
= 1639 4135
refl 3420
law 4137
subst 4136 479 3443 4091 4138
subst 3646 3584 4043 4134 4139
subst 3646 4043 4036 4055 4140
subst 3646 4036 3648 4114 4141
subst 3646 3648 3629 4034 4142
= 1 1639
* 627 262
+ 627 262
* 262 4146
+ 4145 4147
s 4148
+ 4149 1
= 4150 3339
imp 4151 89
all 4152
imp 4153 89
+ 3344 4148
= 17 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
imp 4162 89
imp 3336 4163
imp 4164 89
imp 4165 89
imp 248 4166
imp 4167 89
imp 4168 89
imp 231 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
+ 3171 1872
s 4178
+ 4179 1
= 4180 3299
imp 4181 89
all 4182
imp 4183 89
+ 3304 4178
= 17 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4184 4190
imp 4191 89
imp 4192 89
imp 3297 4193
imp 4194 89
imp 4195 89
imp 248 4196
imp 4197 89
imp 4198 89
imp 231 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
= 2346 2309
imp 4208 89
all 4209
imp 4210 89
+ 2314 805
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 89
imp 2307 4220
imp 4221 89
imp 4222 89
imp 248 4223
imp 4224 89
imp 4225 89
imp 231 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
= 251 2789
imp 4235 89
all 4236
imp 4237 89
imp 4238 306
all 4239
all 4240
all 4241
* 634 634
+ 4243 3171
s 4244
+ 4245 1
* 1909 5
s 4247
= 4246 4248
imp 4249 89
all 4250
imp 4251 89
* 1 4248
+ 4253 4244
= 17 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4252 4259
imp 4260 89
imp 4261 89
imp 4242 4262
imp 4263 89
imp 4264 89
imp 248 4265
imp 4266 89
imp 4267 89
imp 231 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
s 2789
= 251 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 306
all 4282
all 4283
all 4284
s 1909
* 4286 5
s 4287
= 780 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 112
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
imp 4285 4302
imp 4303 89
imp 4304 89
imp 248 4305
imp 4306 89
imp 4307 89
imp 231 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
= 1 3644
imp 4316 4317
imp 4276 4318
imp 4234 4319
= 2517 2480
imp 4321 89
all 4322
imp 4323 89
+ 2485 838
= 17 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4324 4330
imp 4331 89
imp 4332 89
imp 2477 4333
imp 4334 89
imp 4335 89
imp 248 4336
imp 4337 89
imp 4338 89
imp 231 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
s 2469
= 251 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 306
all 4353
all 4354
all 4355
* 3202 5
s 4357
= 677 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 127
= 17 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
imp 4371 89
imp 4356 4372
imp 4373 89
imp 4374 89
imp 248 4375
imp 4376 89
imp 4377 89
imp 231 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
s 4348
= 251 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 306
all 4392
all 4393
all 4394
s 3202
* 4396 5
s 4397
= 780 4398
imp 4399 89
all 4400
imp 4401 89
* 1 4398
+ 4403 112
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
imp 4411 89
imp 4395 4412
imp 4413 89
imp 4414 89
imp 248 4415
imp 4416 89
imp 4417 89
imp 231 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
+ 627 5
= 1 4427
imp 4426 4428
imp 4386 4429
imp 4347 4430
all 4431
= 1370 2637
imp 4433 89
all 4434
imp 4435 89
+ 2642 262
= 17 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
imp 4444 89
imp 2634 4445
imp 4446 89
imp 4447 89
imp 248 4448
imp 4449 89
imp 4450 89
imp 231 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
s 2626
= 251 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 306
all 4465
all 4466
all 4467
* 3328 5
s 4469
= 677 4470
imp 4471 89
all 4472
imp 4473 89
* 1 4470
+ 4475 127
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4474 4481
imp 4482 89
imp 4483 89
imp 4468 4484
imp 4485 89
imp 4486 89
imp 248 4487
imp 4488 89
imp 4489 89
imp 231 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
s 4460
= 251 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 306
all 4504
all 4505
all 4506
s 3328
* 4508 5
s 4509
= 780 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 112
= 17 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
imp 4523 89
imp 4507 4524
imp 4525 89
imp 4526 89
imp 248 4527
imp 4528 89
imp 4529 89
imp 231 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 1465
imp 4498 4539
imp 4459 4540
all 4541
all 4542
spec 1471 1595 1997
spec 4543 127 4544
spec 4432 3627 4545
spec 4320 3420 4546
mp 1725 4547 1997
imp 4177 89
imp 4207 4549
= 1695 2348
imp 4551 89
all 4552
imp 4553 89
+ 2353 634
= 17 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4554 4560
imp 4561 89
imp 4562 89
imp 2345 4563
imp 4564 89
imp 4565 89
imp 248 4566
imp 4567 89
imp 4568 89
imp 231 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
+ 4243 1591
s 4578
+ 4579 1
= 4580 4248
imp 4581 89
all 4582
imp 4583 89
+ 4253 4578
= 17 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
imp 4592 89
imp 4242 4593
imp 4594 89
imp 4595 89
imp 248 4596
imp 4597 89
imp 4598 89
imp 231 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
+ 634 112
* 112 4608
+ 1531 4609
s 4610
+ 4611 1
= 4612 4288
imp 4613 89
all 4614
imp 4615 89
+ 4293 4610
= 17 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4616 4622
imp 4623 89
imp 4624 89
imp 4285 4625
imp 4626 89
imp 4627 89
imp 248 4628
imp 4629 89
imp 4630 89
imp 231 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4607 4640
imp 4641 89
imp 3863 4642
imp 4577 4643
= 1594 4358
imp 4645 89
all 4646
imp 4647 89
+ 4363 1592
= 17 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4648 4654
imp 4655 89
imp 4656 89
imp 4356 4657
imp 4658 89
imp 4659 89
imp 248 4660
imp 4661 89
imp 4662 89
imp 231 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
= 1641 4398
imp 4672 89
all 4673
imp 4674 89
+ 4403 1639
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
imp 4683 89
imp 4395 4684
imp 4685 89
imp 4686 89
imp 248 4687
imp 4688 89
imp 4689 89
imp 231 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4671 4699
imp 4700 89
imp 3905 4701
imp 2615 4702
all 4703
spec 1679 262 1997
spec 4704 112 4705
spec 4644 17 4706
mp 1764 4707 1997
mp 3798 4708 3942
mp 4207 1997 1997
intro 4710
intro 4711
mp 4550 4709 4712
intro 4713
dne 4714
mp 4207 4548 4715
mp 4177 1997 1997
intro 4717
intro 4718
mp 4550 4709 4719
intro 4720
dne 4721
mp 4177 4716 4722
subst 4144 3420 3628 4723 4138
subst 3645 3420 3629 4143 4724
mp 3630 3643 4725
intro 4726
intro 4727
intro 4728
intro 4729
intro 4730
gen 4731
gen 4732
gen 4733
gen 4734
gen 4735
gen 4736
mp 1861 3626 4737
intro 4738
= 17 0
imp 4740 89
= 112 193
imp 4742 89
all 4743
spec 198 17 1997
mp 4741 4745 1997
spec 1034 1 1997
spec 130 1 1997
= 1 112
= 1370 1106
imp 4750 89
all 4751
imp 4752 89
+ 1111 262
= 17 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4753 4759
imp 4760 89
imp 4761 89
imp 1103 4762
imp 4763 89
imp 4764 89
imp 248 4765
imp 4766 89
imp 4767 89
imp 231 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
= 1734 884
imp 4777 89
all 4778
imp 4779 89
+ 889 627
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
imp 881 4789
imp 4790 89
imp 4791 89
imp 248 4792
imp 4793 89
imp 4794 89
imp 231 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
= 1695 1270
imp 4804 89
all 4805
imp 4806 89
+ 1275 634
= 17 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4807 4813
imp 4814 89
imp 4815 89
imp 1268 4816
imp 4817 89
imp 4818 89
imp 248 4819
imp 4820 89
imp 4821 89
imp 231 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
= 780 967
imp 4831 89
all 4832
imp 4833 89
+ 972 112
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4834 4840
imp 4841 89
imp 4842 89
imp 960 4843
imp 4844 89
imp 4845 89
imp 248 4846
imp 4847 89
imp 4848 89
imp 231 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
= 1 3707
imp 4857 4858
imp 4830 4859
imp 1256 4860
= 1370 2124
imp 4862 89
all 4863
imp 4864 89
+ 2129 262
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4865 4871
imp 4872 89
imp 4873 89
imp 2122 4874
imp 4875 89
imp 4876 89
imp 248 4877
imp 4878 89
imp 4879 89
imp 231 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
= 677 3142
imp 4889 89
all 4890
imp 4891 89
+ 3147 127
= 17 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4892 4898
imp 4899 89
imp 4900 89
imp 3140 4901
imp 4902 89
imp 4903 89
imp 248 4904
imp 4905 89
imp 4906 89
imp 231 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
= 251 3875
imp 4916 89
all 4917
imp 4918 89
imp 4919 306
all 4920
all 4921
all 4922
s 1095
* 4924 5
s 4925
= 780 4926
imp 4927 89
all 4928
imp 4929 89
* 1 4926
+ 4931 112
= 17 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4930 4937
imp 4938 89
imp 4939 89
imp 4923 4940
imp 4941 89
imp 4942 89
imp 248 4943
imp 4944 89
imp 4945 89
imp 231 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 1465
imp 4915 4955
imp 4888 4956
all 4957
all 4958
spec 1471 5 1997
spec 4959 1 4960
spec 1469 112 4961
spec 4861 17 4962
mp 1031 4963 1997
= 1695 2951
imp 4965 89
all 4966
imp 4967 89
+ 2956 634
= 17 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4968 4974
imp 4975 89
imp 4976 89
imp 2949 4977
imp 4978 89
imp 4979 89
imp 248 4980
imp 4981 89
imp 4982 89
imp 231 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
subst 4991 127 6 1997 1997
mp 4803 4964 4992
s 6
= 678 193
refl 676
law 4996
subst 4995 127 6 1997 4997
subst 2979 676 4994 4998 1997
mp 4776 4993 4999
refl 17
law 5001
subst 4749 17 3482 5000 5002
subst 3745 3482 17 5003 3732
mp 114 4748 5004
intro 5005
mp 132 1997 5006
intro 5007
gen 5008
mp 1033 4747 5009
intro 5010
dne 5011
mp 117 1997 5012
intro 5013
gen 5014
mp 4744 4746 5015
intro 5016
dne 5017
mp 108 1997 5018
intro 5019
= 677 218
imp 5021 89
all 5022
imp 5023 89
+ 223 127
= 17 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
imp 5032 89
imp 310 5033
imp 5034 89
imp 5035 89
imp 248 5036
imp 5037 89
imp 5038 89
imp 231 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
spec 1063 5 1997
= 1370 2951
imp 5049 89
all 5050
imp 5051 89
+ 2956 262
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
imp 5060 89
imp 2949 5061
imp 5062 89
imp 5063 89
imp 248 5064
imp 5065 89
imp 5066 89
imp 231 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
subst 5075 17 0 1997 1997
mp 5047 5048 5076
subst 3954 5 0 5077 4021
spec 97 1 1997
subst 204 0 5 5078 5079
mp 108 1997 5080
intro 5081
mp 4741 5020 5082
intro 5083
dne 5084
intro 5085
intro 5086
gen 5087
gen 5088
gen 5089
mp 1685 4739 5090
intro 5091
= 3070 2951
imp 5093 89
all 5094
imp 5095 89
+ 2956 3068
= 17 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5096 5102
imp 5103 89
imp 5104 89
imp 2949 5105
imp 5106 89
imp 5107 89
imp 248 5108
imp 5109 89
imp 5110 89
imp 231 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
s 3429
s 1838
s 3432
= 5122 1
+ 51 3429
s 1833
= 1 5125
= 5125 1
+ 3429 51
+ 3432 51
= 5129 1
+ 51 17
+ 17 5131
+ 112 216
+ 51 113
= 5133 5134
spec 3475 51 3476
spec 5135 17 5136
+ 17 51
+ 17 5138
+ 112 51
+ 112 5140
= 5141 113
spec 3483 51 3484
refl 5139
law 5144
subst 5142 5138 5131 5143 5145
spec 3491 51 3497
subst 5130 5139 5132 5146 5147
subst 5130 5132 5124 5137 5148
= 1 5129
+ 3429 0
s 5151
+ 3432 0
s 5153
= 5154 193
add0 3429
law 5156
refl 5152
law 5158
subst 5155 5151 3429 5157 5159
addS 3429 0
law 5161
subst 5130 5152 5120 5160 5162
refl 5128
law 5164
subst 5150 5128 5120 5163 5165
= 5125 193
refl 5121
law 5168
subst 5167 1838 3429 3558 5169
subst 5127 5120 5128 5166 5170
subst 5127 5128 5124 5149 5171
subst 5126 5121 5124 5172 5169
subst 5123 5128 5124 5149 5166
subst 5123 5124 5121 5173 5174
+ 805 805
s 5176
= 251 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 306
all 5182
all 5183
all 5184
+ 262 262
s 5186
s 5187
* 5188 5
s 5189
= 1594 5190
imp 5191 89
all 5192
imp 5193 89
* 1 5190
+ 5195 1592
= 17 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
imp 5203 89
imp 5185 5204
imp 5205 89
imp 5206 89
imp 248 5207
imp 5208 89
imp 5209 89
imp 231 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
s 5177
= 251 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 306
all 5224
all 5225
all 5226
s 5188
* 5228 5
s 5229
= 1641 5230
imp 5231 89
all 5232
imp 5233 89
* 1 5230
+ 5235 1639
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5234 5241
imp 5242 89
imp 5243 89
imp 5227 5244
imp 5245 89
imp 5246 89
imp 248 5247
imp 5248 89
imp 5249 89
imp 231 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5218 5259
+ 838 838
s 5261
= 251 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 306
all 5267
all 5268
all 5269
+ 1872 1637
s 5271
+ 5272 1
+ 627 627
s 5274
s 5275
* 5276 5
s 5277
= 5273 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 5271
= 17 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
imp 5291 89
imp 5270 5292
imp 5293 89
imp 5294 89
imp 248 5295
imp 5296 89
imp 5297 89
imp 231 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
s 5262
= 251 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 306
all 5312
all 5313
all 5314
+ 262 112
* 127 5316
+ 1964 5317
s 5318
+ 5319 1
s 5276
* 5321 5
s 5322
= 5320 5323
imp 5324 89
all 5325
imp 5326 89
* 1 5323
+ 5328 5318
= 17 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5327 5334
imp 5335 89
imp 5336 89
imp 5315 5337
imp 5338 89
imp 5339 89
imp 248 5340
imp 5341 89
imp 5342 89
imp 231 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5306 5352
imp 5353 89
imp 1213 5354
imp 1397 5355
= 677 2124
imp 5357 89
all 5358
imp 5359 89
+ 2129 127
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5360 5366
imp 5367 89
imp 5368 89
imp 2122 5369
imp 5370 89
imp 5371 89
imp 248 5372
imp 5373 89
imp 5374 89
imp 231 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
+ 1998 1998
s 5384
= 251 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 306
all 5390
all 5391
all 5392
+ 2043 1964
s 5394
+ 5395 1
+ 634 634
s 5397
s 5398
* 5399 5
s 5400
= 5396 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 5394
= 17 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
imp 5414 89
imp 5393 5415
imp 5416 89
imp 5417 89
imp 248 5418
imp 5419 89
imp 5420 89
imp 231 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
s 5385
= 251 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 306
all 5435
all 5436
all 5437
* 262 1335
+ 1485 5439
s 5440
+ 5441 1
s 5399
* 5443 5
s 5444
= 5442 5445
imp 5446 89
all 5447
imp 5448 89
* 1 5445
+ 5450 5440
= 17 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 5449 5456
imp 5457 89
imp 5458 89
imp 5438 5459
imp 5460 89
imp 5461 89
imp 248 5462
imp 5463 89
imp 5464 89
imp 231 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5429 5474
imp 5475 89
imp 3170 5476
imp 5383 5477
all 5478
+ 2298 805
s 5480
= 251 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 306
all 5486
all 5487
all 5488
* 805 127
+ 5490 1485
s 5491
+ 5492 1
+ 838 262
s 5494
s 5495
* 5496 5
s 5497
= 5493 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 5491
= 17 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
imp 5511 89
imp 5489 5512
imp 5513 89
imp 5514 89
imp 248 5515
imp 5516 89
imp 5517 89
imp 231 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
s 5481
= 251 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 306
all 5532
all 5533
all 5534
* 805 112
+ 5536 1532
s 5537
+ 5538 1
s 5496
* 5540 5
s 5541
= 5539 5542
imp 5543 89
all 5544
imp 5545 89
* 1 5542
+ 5547 5537
= 17 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5546 5553
imp 5554 89
imp 5555 89
imp 5535 5556
imp 5557 89
imp 5558 89
imp 248 5559
imp 5560 89
imp 5561 89
imp 231 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5526 5571
imp 5572 89
imp 1325 5573
imp 1256 5574
all 5575
all 5576
all 5577
imp 1213 5578
imp 1397 5579
+ 2468 805
s 5581
= 251 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 306
all 5587
all 5588
all 5589
+ 1998 262
s 5591
s 5592
* 5593 5
s 5594
= 1488 5595
imp 5596 89
all 5597
imp 5598 89
* 1 5595
+ 5600 1486
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
imp 5608 89
imp 5590 5609
imp 5610 89
imp 5611 89
imp 248 5612
imp 5613 89
imp 5614 89
imp 231 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
s 5582
= 251 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 306
all 5629
all 5630
all 5631
s 5593
* 5633 5
s 5634
= 1535 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 1533
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
imp 5648 89
imp 5632 5649
imp 5650 89
imp 5651 89
imp 248 5652
imp 5653 89
imp 5654 89
imp 231 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5623 5664
imp 5665 89
imp 1325 5666
imp 1256 5667
all 5668
all 5669
all 5670
imp 3170 5671
imp 5383 5672
all 5673
spec 1578 17 1997
spec 5674 5 5675
spec 5580 1 5676
mp 1256 5677 1997
mp 1325 5678 1997
spec 1573 17 5679
spec 5479 5 5680
spec 5356 1 5681
mp 1256 5682 1997
mp 1325 5683 1997
mp 5218 1997 1997
intro 5685
intro 5686
mp 5260 5684 5687
intro 5688
dne 5689
subst 5119 5120 5121 5175 5690
mp 1627 1997 5691
= 3103 2951
imp 5693 89
all 5694
imp 5695 89
+ 2956 3101
= 17 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5696 5702
imp 5703 89
imp 5704 89
imp 2949 5705
imp 5706 89
imp 5707 89
imp 248 5708
imp 5709 89
imp 5710 89
imp 231 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
s 5120
s 5121
s 5122
= 5722 1
+ 51 5124
s 5125
= 1 5725
= 5725 1
+ 5124 51
+ 51 3432
+ 5729 51
= 5730 1
+ 51 5128
+ 51 5129
= 5733 216
refl 5732
law 5735
subst 5734 5128 5124 5149 5736
+ 5729 1
+ 51 3489
= 5738 5739
+ 3528 1
+ 51 8
= 5741 5742
all 5743
spec 23 51 1997
spec 5744 3429 5745
spec 5740 51 5746
subst 5731 5732 5724 5737 5747
s 5124
= 1 5730
+ 5124 0
s 5751
+ 5729 0
s 5753
= 5754 193
add0 5124
law 5756
refl 5752
law 5758
subst 5755 5751 5124 5757 5759
addS 5124 0
law 5761
subst 5731 5752 5749 5760 5762
refl 5728
law 5764
subst 5750 5728 5749 5763 5765
= 5725 193
refl 5721
law 5768
subst 5767 5121 5124 5172 5769
subst 5727 5749 5728 5766 5770
subst 5727 5728 5724 5748 5771
subst 5726 5721 5724 5772 5769
= 5722 193
refl 5720
law 5775
subst 5774 5120 5124 5174 5776
subst 5723 5749 5728 5766 5777
subst 5723 5728 5724 5748 5778
subst 5723 5724 5721 5773 5779
mp 5258 1997 1997
intro 5781
intro 5782
mp 5260 5684 5783
intro 5784
dne 5785
subst 5719 5720 5721 5780 5786
mp 1672 5692 5787
intro 5788
intro 5789
intro 5790
gen 5791
gen 5792
gen 5793
mp 1680 5092 5794
intro 5795
+ 1473 951
s 5797
= 251 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 306
all 5803
all 5804
all 5805
+ 805 678
s 5807
s 5808
* 5809 5
s 5810
= 1488 5811
imp 5812 89
all 5813
imp 5814 89
* 1 5811
+ 5816 1486
= 17 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5815 5822
imp 5823 89
imp 5824 89
imp 5806 5825
imp 5826 89
imp 5827 89
imp 248 5828
imp 5829 89
imp 5830 89
imp 231 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
s 5798
= 251 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 306
all 5845
all 5846
all 5847
s 5809
* 5849 5
s 5850
= 1535 5851
imp 5852 89
all 5853
imp 5854 89
* 1 5851
+ 5856 1533
= 17 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5855 5862
imp 5863 89
imp 5864 89
imp 5848 5865
imp 5866 89
imp 5867 89
imp 248 5868
imp 5869 89
imp 5870 89
imp 231 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 5839 5880
imp 5881 89
imp 4857 5882
imp 1298 5883
all 5884
all 5885
imp 1573 5886
all 5887
+ 1998 0
s 5889
= 251 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 306
all 5895
all 5896
all 5897
+ 634 0
s 5899
s 5900
* 5901 5
s 5902
= 5396 5903
imp 5904 89
all 5905
imp 5906 89
* 1 5903
+ 5908 5394
= 17 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5907 5914
imp 5915 89
imp 5916 89
imp 5898 5917
imp 5918 89
imp 5919 89
imp 248 5920
imp 5921 89
imp 5922 89
imp 231 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
s 5890
= 251 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 306
all 5937
all 5938
all 5939
s 5901
* 5941 5
s 5942
= 5442 5943
imp 5944 89
all 5945
imp 5946 89
* 1 5943
+ 5948 5440
= 17 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5947 5954
imp 5955 89
imp 5956 89
imp 5940 5957
imp 5958 89
imp 5959 89
imp 248 5960
imp 5961 89
imp 5962 89
imp 231 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5931 5972
imp 5973 89
imp 1091 5974
imp 5047 5975
all 5976
all 5977
ind 1573
+ 1473 0
s 5980
= 251 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 306
all 5986
all 5987
all 5988
+ 805 0
s 5990
s 5991
* 5992 5
s 5993
= 780 5994
imp 5995 89
all 5996
imp 5997 89
* 1 5994
+ 5999 112
= 17 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5998 6005
imp 6006 89
imp 6007 89
imp 5989 6008
imp 6009 89
imp 6010 89
imp 248 6011
imp 6012 89
imp 6013 89
imp 231 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
+ 148 70
+ 146 148
= 1 6024
+ 2291 148
= 6026 112
mp 5047 5048 1997
subst 3954 5 0 6028 4021
* 127 0
+ 6030 423
= 6031 112
= 1 5
spec 1093 1 1997
mp 1091 6034 1997
refl 1
law 6036
subst 6033 1 51 6035 6037
* 112 51
+ 6030 6039
= 6040 1
+ 0 17
spec 3 17 1997
* 17 51
+ 0 6044
+ 0 6039
= 6046 2
spec 53 17 1997
refl 6045
law 6049
subst 6047 6044 17 6048 6050
+ 1 6039
= 6040 6052
* 112 0
mul0 112
law 6055
+ 6054 6044
refl 6057
law 6058
subst 6053 6054 0 6056 6059
subst 6041 6045 6042 6051 6060
subst 6041 6042 17 6043 6061
subst 6032 51 1 6038 6062
subst 6027 0 5 6029 6063
refl 6023
law 6065
subst 6025 6023 17 6064 6066
= 1 2996
= 2996 1
subst 6069 676 2980 3006 3002
subst 6069 2980 2982 2988 6070
subst 6068 2994 2982 6071 3001
subst 2981 2982 2994 6072 3007
subst 2979 676 2994 6073 1997
subst 6022 17 6023 6067 6074
mp 5931 1997 6075
s 5981
= 251 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 306
all 6082
all 6083
all 6084
s 5992
* 6086 5
s 6087
= 780 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 112
= 17 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
imp 6101 89
imp 6085 6102
imp 6103 89
imp 6104 89
imp 248 6105
imp 6106 89
imp 6107 89
imp 231 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
+ 423 68
* 112 18
+ 3631 6118
= 1 6119
* 112 13
+ 3631 6121
= 6122 1335
* 112 2
+ 2291 6124
= 6125 1335
* 127 51
+ 0 51
* 112 6128
+ 6127 6129
= 6130 1
= 1 1335
refl 3418
law 6133
subst 6132 3418 4118 4127 6134
* 17 6128
+ 112 6136
+ 127 6129
= 6138 128
= 6129 1
= 6129 423
spec 3 51 1997
refl 6136
law 6143
subst 6141 6128 51 6142 6144
subst 6140 6044 17 6048 6145
refl 6137
law 6147
subst 6139 6136 17 6146 6148
+ 1 6129
= 6130 6150
spec 53 112 1997
+ 6039 6136
refl 6153
law 6154
subst 6151 6039 112 6152 6155
subst 6131 6137 3418 6149 6156
subst 6131 3418 4118 4127 6157
subst 6131 4118 3418 6135 6158
subst 6126 51 1 6038 6159
subst 6123 0 5 6029 6160
refl 6117
law 6162
subst 6120 6117 3418 6161 6163
+ 634 627
s 6165
+ 6166 1
= 6167 2951
imp 6168 89
all 6169
imp 6170 89
+ 2956 6165
= 17 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6171 6177
imp 6178 89
imp 6179 89
imp 2949 6180
imp 6181 89
imp 6182 89
imp 248 6183
imp 6184 89
imp 6185 89
imp 231 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
s 2994
= 964 1
+ 51 2982
s 2996
= 1 6198
= 6198 1
+ 2982 51
+ 3915 51
= 6202 1
+ 51 2980
+ 51 2983
= 6205 216
refl 6204
law 6207
subst 6206 2980 2982 2988 6208
+ 3915 1
+ 51 2275
= 6210 6211
spec 5744 127 5745
spec 6212 51 6213
subst 6203 6204 6197 6209 6214
s 2982
= 1 6202
+ 2982 0
s 6218
+ 3915 0
s 6220
= 6221 193
add0 2982
law 6223
refl 6219
law 6225
subst 6222 6218 2982 6224 6226
addS 2982 0
law 6228
subst 6203 6219 6216 6227 6229
refl 6201
law 6231
subst 6217 6201 6216 6230 6232
= 6198 193
refl 6195
law 6235
subst 6234 2994 2982 6071 6236
subst 6200 6216 6201 6233 6237
subst 6200 6201 6197 6215 6238
subst 6199 6195 6197 6239 6236
= 964 193
refl 882
law 6242
subst 6241 676 2982 3007 6243
subst 6196 6216 6201 6233 6244
subst 6196 6201 6197 6215 6245
subst 6196 6197 6195 6240 6246
= 1370 3142
imp 6248 89
all 6249
imp 6250 89
+ 3147 262
= 17 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6251 6257
imp 6258 89
imp 6259 89
imp 3140 6260
imp 6261 89
imp 6262 89
imp 248 6263
imp 6264 89
imp 6265 89
imp 231 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
s 2674
= 251 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 306
all 6280
all 6281
all 6282
s 4608
+ 6284 1
s 952
* 6286 5
s 6287
= 6285 6288
imp 6289 89
all 6290
imp 6291 89
* 1 6288
+ 6293 4608
= 17 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6292 6299
imp 6300 89
imp 6301 89
imp 6283 6302
imp 6303 89
imp 6304 89
imp 248 6305
imp 6306 89
imp 6307 89
imp 231 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 3289 6316
imp 2247 6317
s 2828
= 251 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 306
all 6324
all 6325
all 6326
s 1425
* 6328 5
s 6329
= 1337 6330
imp 6331 89
all 6332
imp 6333 89
* 1 6330
+ 6335 1335
= 17 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
imp 6343 89
imp 6327 6344
imp 6345 89
imp 6346 89
imp 248 6347
imp 6348 89
imp 6349 89
imp 231 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 3863 6358
imp 2444 6359
all 6360
spec 1368 127 1997
spec 6361 112 6362
spec 6318 17 6363
mp 2152 6364 1997
mp 6274 6365 1997
subst 6194 882 6195 6247 6366
subst 6116 3418 6117 6164 6367
mp 5971 6076 6368
intro 6369
intro 6370
intro 6371
gen 6372
gen 6373
mp 5978 5979 6374
= 780 1145
imp 6376 89
all 6377
imp 6378 89
+ 1150 112
= 17 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
imp 6387 89
imp 1142 6388
imp 6389 89
imp 6390 89
imp 248 6391
imp 6392 89
imp 6393 89
imp 231 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
spec 1034 17 1997
+ 2298 1174
s 6406
= 251 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 306
all 6412
all 6413
all 6414
* 805 262
+ 6416 1484
s 6417
+ 6418 1
+ 838 1143
s 6420
s 6421
* 6422 5
s 6423
= 6419 6424
imp 6425 89
all 6426
imp 6427 89
* 1 6424
+ 6429 6417
= 17 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
imp 6437 89
imp 6415 6438
imp 6439 89
imp 6440 89
imp 248 6441
imp 6442 89
imp 6443 89
imp 231 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
s 6407
= 251 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 306
all 6458
all 6459
all 6460
* 634 3099
+ 5490 6462
s 6463
+ 6464 1
s 6422
* 6466 5
s 6467
= 6465 6468
imp 6469 89
all 6470
imp 6471 89
* 1 6468
+ 6473 6463
= 17 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
imp 6481 89
imp 6461 6482
imp 6483 89
imp 6484 89
imp 248 6485
imp 6486 89
imp 6487 89
imp 231 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6452 6497
imp 6498 89
+ 2298 838
s 6500
= 251 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 306
all 6506
all 6507
all 6508
* 634 262
+ 5536 6510
s 6511
+ 6512 1
+ 838 627
s 6514
s 6515
* 6516 5
s 6517
= 6513 6518
imp 6519 89
all 6520
imp 6521 89
* 1 6518
+ 6523 6511
= 17 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6522 6529
imp 6530 89
imp 6531 89
imp 6509 6532
imp 6533 89
imp 6534 89
imp 248 6535
imp 6536 89
imp 6537 89
imp 231 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
s 6501
= 251 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 306
all 6552
all 6553
all 6554
+ 112 262
* 634 6556
+ 6416 6557
s 6558
+ 6559 1
s 6516
* 6561 5
s 6562
= 6560 6563
imp 6564 89
all 6565
imp 6566 89
* 1 6563
+ 6568 6558
= 17 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6567 6574
imp 6575 89
imp 6576 89
imp 6555 6577
imp 6578 89
imp 6579 89
imp 248 6580
imp 6581 89
imp 6582 89
imp 231 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6546 6592
imp 6593 89
+ 2468 2518
s 6595
= 251 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 306
all 6601
all 6602
all 6603
+ 1998 873
s 6605
s 6606
* 6607 5
s 6608
= 780 6609
imp 6610 89
all 6611
imp 6612 89
* 1 6609
+ 6614 112
= 17 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6613 6620
imp 6621 89
imp 6622 89
imp 6604 6623
imp 6624 89
imp 6625 89
imp 248 6626
imp 6627 89
imp 6628 89
imp 231 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
* 262 17
* 127 42
+ 6638 6639
+ 6638 3631
+ 1485 6638
= 1 6642
+ 1485 2460
+ 5 112
* 262 6645
+ 1485 6646
= 6644 6647
= 677 1436
imp 6649 89
all 6650
imp 6651 89
+ 1441 127
= 17 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 6660 89
imp 1433 6661
imp 6662 89
imp 6663 89
imp 248 6664
imp 6665 89
imp 6666 89
imp 231 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
= 1370 1185
imp 6676 89
all 6677
imp 6678 89
+ 1190 262
= 17 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6679 6685
imp 6686 89
imp 6687 89
imp 1182 6688
imp 6689 89
imp 6690 89
imp 248 6691
imp 6692 89
imp 6693 89
imp 231 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
= 1734 3142
imp 6703 89
all 6704
imp 6705 89
+ 3147 627
= 17 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 89
imp 3140 6715
imp 6716 89
imp 6717 89
imp 248 6718
imp 6719 89
imp 6720 89
imp 231 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
= 1 6645
imp 4954 6730
imp 6729 6731
imp 5383 6732
= 1370 1736
imp 6734 89
all 6735
imp 6736 89
+ 1741 262
= 17 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6737 6743
imp 6744 89
imp 6745 89
imp 1733 6746
imp 6747 89
imp 6748 89
imp 248 6749
imp 6750 89
imp 6751 89
imp 231 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
= 677 3261
imp 6761 89
all 6762
imp 6763 89
+ 3266 127
= 17 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6764 6770
imp 6771 89
imp 6772 89
imp 3259 6773
imp 6774 89
imp 6775 89
imp 248 6776
imp 6777 89
imp 6778 89
imp 231 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
= 780 6288
imp 6788 89
all 6789
imp 6790 89
+ 6293 112
= 17 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6791 6797
imp 6798 89
imp 6799 89
imp 6283 6800
imp 6801 89
imp 6802 89
imp 248 6803
imp 6804 89
imp 6805 89
imp 231 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 1465
imp 6787 6815
imp 6760 6816
all 6817
= 677 3835
imp 6819 89
all 6820
imp 6821 89
+ 3840 127
= 17 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 89
imp 3833 6831
imp 6832 89
imp 6833 89
imp 248 6834
imp 6835 89
imp 6836 89
imp 231 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
= 780 6330
imp 6846 89
all 6847
imp 6848 89
+ 6335 112
= 17 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6849 6855
imp 6856 89
imp 6857 89
imp 6327 6858
imp 6859 89
imp 6860 89
imp 248 6861
imp 6862 89
imp 6863 89
imp 231 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 1465
imp 6845 6873
imp 3825 6874
all 6875
all 6876
spec 1471 112 1997
spec 6877 1 6878
spec 6818 17 6879
spec 6733 5 6880
mp 6402 6881 1997
mp 6702 6882 1997
mp 6675 6883 1997
subst 3954 5 42 6884 4021
refl 6640
law 6886
subst 6648 42 5 6885 6887
refl 6641
law 6889
subst 6643 6641 6640 6888 6890
* 838 627
+ 127 627
* 805 6893
+ 6892 6894
s 6895
+ 6896 1
= 6897 2951
imp 6898 89
all 6899
imp 6900 89
+ 2956 6895
= 17 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6901 6907
imp 6908 89
imp 6909 89
imp 2949 6910
imp 6911 89
imp 6912 89
imp 248 6913
imp 6914 89
imp 6915 89
imp 231 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
s 3211
s 6925
+ 627 249
s 6927
+ 634 127
s 6929
s 6930
= 6931 1
+ 112 627
+ 51 6933
+ 51 6934
+ 634 676
s 6936
= 1 6937
= 6937 1
+ 6934 51
+ 127 634
+ 51 6941
+ 6942 51
= 6943 1
+ 6933 51
+ 51 6945
+ 6941 51
+ 51 6947
= 6948 216
= 6947 1
+ 51 627
+ 112 6951
+ 127 216
+ 51 128
= 6953 6954
+ 262 8
+ 5 2275
= 6956 6957
all 6958
spec 34 112 1997
spec 6959 51 6960
spec 6955 627 6961
+ 112 3913
+ 127 2162
= 6964 128
+ 634 1
+ 1 634
= 6966 6967
spec 15 627 1997
spec 6968 51 6969
refl 6963
law 6971
subst 6965 3913 6951 6970 6972
+ 6941 1
+ 127 6966
= 6974 6975
+ 590 1
= 6977 6956
all 6978
spec 23 112 1997
spec 6979 627 6980
spec 6976 51 6981
subst 6950 6963 6952 6973 6982
subst 6950 6952 6934 6962 6983
refl 6946
law 6985
subst 6949 6945 6934 6984 6986
+ 6942 1
+ 51 6974
= 6988 6989
spec 5744 6933 5745
spec 6990 51 6991
subst 6944 6946 6935 6987 6992
s 6934
= 1 6943
+ 6934 0
s 6996
+ 6942 0
s 6998
= 6999 193
add0 6934
law 7001
refl 6997
law 7003
subst 7000 6996 6934 7002 7004
addS 6934 0
law 7006
subst 6944 6997 6994 7005 7007
refl 6940
law 7009
subst 6995 6940 6994 7008 7010
= 6937 193
= 6936 1
+ 51 112
+ 627 7014
+ 634 2982
= 7016 1
+ 51 3211
+ 51 6929
= 7019 216
spec 6968 112 6969
refl 7018
law 7022
subst 7020 3211 6933 7021 7023
+ 634 216
+ 51 6966
= 7025 7026
+ 805 8
+ 805 1
+ 5 7029
= 7028 7030
all 7031
spec 34 627 1997
spec 7032 51 7033
spec 7027 112 7034
subst 7017 7018 6934 7024 7035
= 6936 6966
= 676 1
spec 3730 51 3731
= 1 2980
= 2980 1
+ 112 0
s 7042
= 2994 193
add0 112
law 7045
refl 7043
law 7047
subst 7044 7042 112 7046 7048
addS 112 0
law 7050
subst 7041 7043 249 7049 7051
refl 5140
law 7053
subst 7040 5140 249 7052 7054
subst 7038 5140 7014 7039 7055
refl 6927
law 7057
subst 7037 249 7014 7056 7058
subst 7013 7015 6934 7036 7059
refl 6928
law 7061
subst 7012 6927 6934 7060 7062
subst 6939 6994 6940 7011 7063
subst 6939 6940 6935 6993 7064
subst 6938 6928 6935 7065 7062
= 6931 193
= 6930 1
s 6933
= 1 6947
+ 6933 0
s 7071
+ 6941 0
s 7073
= 7074 193
add0 6933
law 7076
refl 7072
law 7078
subst 7075 7071 6933 7077 7079
addS 6933 0
law 7081
subst 6950 7072 7069 7080 7082
refl 6945
law 7084
subst 7070 6945 7069 7083 7085
= 6930 193
refl 6925
law 7088
subst 7087 3211 6933 7021 7089
subst 7068 7069 6945 7086 7090
subst 7068 6945 6934 6984 7091
refl 6926
law 7093
subst 7067 6925 6934 7092 7094
subst 6932 6994 6940 7011 7095
subst 6932 6940 6935 6993 7096
subst 6932 6935 6928 7066 7097
mp 6591 1997 1997
intro 7099
intro 7100
mp 6593 1997 7101
intro 7102
dne 7103
subst 6924 6926 6928 7098 7104
subst 6637 6640 6641 6891 7105
mp 6452 1997 7106
s 6596
= 251 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 306
all 7113
all 7114
all 7115
s 6607
* 7117 5
s 7118
= 780 7119
imp 7120 89
all 7121
imp 7122 89
* 1 7119
+ 7124 112
= 17 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7123 7130
imp 7131 89
imp 7132 89
imp 7116 7133
imp 7134 89
imp 7135 89
imp 248 7136
imp 7137 89
imp 7138 89
imp 231 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
+ 2460 146
+ 7148 6640
* 127 18
+ 3720 7150
* 627 17
* 262 3418
+ 7152 7153
= 1 7154
* 262 113
+ 2616 7156
* 627 5
+ 7158 1964
+ 7159 6647
= 7157 7160
* 627 6645
+ 112 6645
* 262 7163
+ 7162 7164
= 7165 1
* 1 262
* 17 127
+ 7168 3694
+ 7168 7169
+ 7167 7170
+ 3677 7171
= 1 7160
= 7160 1
+ 7167 7168
+ 3677 7169
+ 7175 7176
* 5 627
* 112 262
+ 7178 7179
* 5 262
* 112 627
+ 7179 7182
+ 7181 7183
+ 7180 7184
= 7185 1
+ 3677 7170
+ 7167 7187
+ 7181 1
+ 7178 7189
+ 7178 1
+ 7181 7191
= 7190 7192
* 17 634
+ 7194 8
+ 7194 1
+ 5 7196
= 7195 7197
all 7198
spec 34 7167 1997
spec 7199 3677 7200
spec 7193 7170 7201
+ 7168 7176
+ 7167 7203
+ 7179 7184
+ 7178 7205
= 7206 7191
+ 7179 7189
+ 7179 1
+ 7181 7209
= 7208 7210
* 127 627
+ 7212 8
+ 7212 1
+ 5 7214
= 7213 7215
all 7216
spec 34 7168 1997
spec 7217 3677 7218
spec 7211 7169 7219
refl 7204
law 7221
subst 7207 7203 7187 7220 7222
+ 7180 1
+ 7178 7209
= 7224 7225
+ 7194 5
+ 7227 1
= 7228 7195
all 7229
spec 23 7167 1997
spec 7230 7168 7231
spec 7226 7176 7232
subst 7186 7204 7188 7223 7233
subst 7186 7188 7172 7202 7234
+ 7175 6640
+ 7180 6647
= 7237 7224
= 6647 1
+ 3677 7168
+ 3694 7240
+ 7181 7179
+ 7182 7242
= 7243 1
+ 3694 7168
+ 3677 7245
+ 7182 7179
+ 7181 7247
= 7248 7189
+ 7182 1
+ 1 7182
= 7250 7251
spec 15 3694 1997
spec 7252 7168 7253
refl 7246
law 7255
subst 7249 7245 7169 7254 7256
+ 7182 7189
+ 7181 7250
= 7258 7259
* 127 634
+ 7261 8
+ 7261 1
+ 5 7263
= 7262 7264
all 7265
spec 34 3694 1997
spec 7266 3677 7267
spec 7260 7168 7268
subst 7244 7246 7176 7257 7269
+ 3694 6639
+ 7182 6646
= 7272 7250
= 6646 1
+ 2291 146
+ 3720 1964
= 7276 1
+ 3677 146
+ 7181 1964
= 7279 7189
= 2460 7167
spec 66 127 1997
spec 7281 17 7282
refl 7278
law 7284
subst 7280 146 7168 7283 7285
+ 1 1964
= 7276 7287
spec 7281 1 7282
refl 7275
law 7290
subst 7288 2291 3677 7289 7291
subst 7277 7278 7240 7286 7292
* 627 8
+ 7158 2616
= 7294 7295
all 7296
spec 74 127 1997
spec 7297 1 7298
spec 3722 17 7299
subst 7274 7275 7240 7293 7300
refl 7271
law 7302
subst 7273 6639 7240 7301 7303
+ 1 6646
= 6647 7305
* 1 627
= 2616 7307
spec 66 262 1997
spec 7308 17 7309
subst 7306 6638 3694 7310 6887
subst 7239 7271 7241 7304 7311
subst 7239 7241 7176 7270 7312
refl 7236
law 7314
subst 7238 6640 7176 7313 7315
+ 1 6647
= 7160 7317
= 7159 1
+ 7167 146
+ 7178 1964
= 7321 7191
refl 7320
law 7323
subst 7322 146 7168 7283 7324
= 7159 7287
spec 7308 1 7309
refl 7148
law 7328
subst 7326 2460 7167 7327 7329
subst 7319 7320 7175 7325 7330
refl 7149
law 7332
subst 7318 7148 7175 7331 7333
subst 7174 7236 7177 7316 7334
subst 7174 7177 7172 7235 7335
subst 7173 7149 7172 7336 7333
+ 7167 3694
+ 7168 7168
+ 3677 7339
+ 7338 7340
+ 7178 7182
+ 7179 7179
+ 7181 7343
+ 7342 7344
= 7345 1
+ 3694 7340
+ 7167 7347
+ 7182 7344
+ 7178 7349
= 7350 7191
= 7349 1
+ 3694 7339
+ 3677 7353
+ 7182 7343
+ 7181 7355
= 7356 7189
= 7355 1
+ 7168 7245
+ 7179 7247
= 7360 7209
refl 7359
law 7362
subst 7361 7245 7169 7254 7363
+ 7182 7209
+ 7179 7250
= 7365 7366
spec 7266 7168 7267
spec 7367 7168 7368
subst 7358 7359 7170 7364 7369
refl 7354
law 7371
subst 7357 7353 7170 7370 7372
spec 7260 7339 7268
subst 7352 7354 7187 7373 7374
refl 7348
law 7376
subst 7351 7347 7187 7375 7377
+ 7342 1
+ 7178 7250
= 7379 7380
spec 7230 3694 7231
spec 7381 7340 7382
subst 7346 7348 7188 7378 7383
subst 7346 7188 7172 7202 7384
+ 17 42
* 127 7386
+ 7338 7387
+ 7342 7164
= 7389 7379
= 7164 1
+ 1 3429
* 127 7392
+ 5 3432
* 262 7394
= 7395 1
* 127 3429
+ 2291 7397
* 262 3432
+ 3720 7399
= 7400 1
+ 3677 7397
+ 7181 7399
= 7403 7189
= 7399 1
+ 146 146
+ 1964 1964
= 7407 1
+ 7168 146
+ 7179 1964
= 7410 7209
refl 7409
law 7412
subst 7411 146 7168 7283 7413
= 7407 7287
refl 7406
law 7416
subst 7415 146 7168 7283 7417
subst 7408 7409 7339 7414 7418
+ 1964 2460
= 7156 7420
spec 7297 17 7298
spec 7421 17 7422
subst 7405 7406 7339 7419 7423
refl 7402
law 7425
subst 7404 7397 7339 7424 7426
+ 1 7399
= 7400 7428
refl 7398
law 7430
subst 7429 2291 3677 7289 7431
subst 7401 7402 7340 7427 7432
spec 3722 3429 7299
subst 7396 7398 7340 7433 7434
= 7164 2460
+ 112 8
+ 5 113
= 7437 7438
spec 3475 1 3476
spec 7439 17 7440
refl 7387
law 7442
subst 7436 7386 7392 7441 7443
subst 7391 7393 7340 7435 7444
refl 7388
law 7446
subst 7390 7387 7340 7445 7447
+ 1 7164
= 7165 7449
* 262 42
= 7162 1
+ 2460 6638
+ 7158 1485
= 7454 1
+ 7167 6638
+ 7178 1485
= 7457 7191
refl 7456
law 7459
subst 7458 6638 3694 7310 7460
+ 1 1485
= 7454 7462
refl 7453
law 7464
subst 7463 2460 7167 7327 7465
subst 7455 7456 7338 7461 7466
* 634 8
* 634 5
* 634 1
+ 7469 7470
= 7468 7471
all 7472
spec 74 262 1997
spec 7473 1 7474
spec 7296 17 7475
subst 7452 7453 7338 7467 7476
+ 7451 7387
refl 7478
law 7479
subst 7450 7451 7338 7477 7480
subst 7166 7388 7341 7448 7481
subst 7166 7341 7172 7385 7482
subst 7166 7172 7149 7337 7483
subst 7161 42 5 6885 7484
refl 7151
law 7486
subst 7155 7151 7149 7485 7487
* 838 127
* 805 627
+ 7489 7490
+ 7491 6895
s 7492
+ 7493 1
= 7494 2951
imp 7495 89
all 7496
imp 7497 89
+ 2956 7492
= 17 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7498 7504
imp 7505 89
imp 7506 89
imp 2949 7507
imp 7508 89
imp 7509 89
imp 248 7510
imp 7511 89
imp 7512 89
imp 231 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
s 6926
s 6928
s 6931
= 7524 1
+ 51 6935
s 6937
= 1 7527
= 7527 1
+ 6935 51
+ 51 6942
+ 7531 51
= 7532 1
+ 51 6940
+ 51 6943
= 7535 216
refl 7534
law 7537
subst 7536 6940 6935 6993 7538
+ 7531 1
+ 51 6988
= 7540 7541
spec 5744 6934 5745
spec 7542 51 7543
subst 7533 7534 7526 7539 7544
s 6935
= 1 7532
+ 6935 0
s 7548
+ 7531 0
s 7550
= 7551 193
add0 6935
law 7553
refl 7549
law 7555
subst 7552 7548 6935 7554 7556
addS 6935 0
law 7558
subst 7533 7549 7546 7557 7559
refl 7530
law 7561
subst 7547 7530 7546 7560 7562
= 7527 193
refl 7523
law 7565
subst 7564 6928 6935 7065 7566
subst 7529 7546 7530 7563 7567
subst 7529 7530 7526 7545 7568
subst 7528 7523 7526 7569 7566
= 7524 193
refl 7522
law 7572
subst 7571 6926 6935 7097 7573
subst 7525 7546 7530 7563 7574
subst 7525 7530 7526 7545 7575
subst 7525 7526 7523 7570 7576
+ 2468 1998
s 7578
= 251 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 306
all 7584
all 7585
all 7586
s 7491
+ 7588 1
+ 1998 634
s 7590
s 7591
* 7592 5
s 7593
= 7589 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 7491
= 17 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
imp 7607 89
imp 7587 7608
imp 7609 89
imp 7610 89
imp 248 7611
imp 7612 89
imp 7613 89
imp 231 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
s 7579
= 251 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 306
all 7628
all 7629
all 7630
s 7592
* 7632 5
s 7633
= 780 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 112
= 17 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
imp 7647 89
imp 7631 7648
imp 7649 89
imp 7650 89
imp 248 7651
imp 7652 89
imp 7653 89
imp 231 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
s 7623
= 251 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 306
all 7668
all 7669
all 7670
+ 7491 112
s 7672
+ 7673 1
s 7632
* 7675 5
s 7676
= 7674 7677
imp 7678 89
all 7679
imp 7680 89
* 1 7677
+ 7682 7672
= 17 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7681 7688
imp 7689 89
imp 7690 89
imp 7671 7691
imp 7692 89
imp 7693 89
imp 248 7694
imp 7695 89
imp 7696 89
imp 231 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7662 7705
imp 7622 7706
+ 2625 1473
s 7708
= 251 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 306
all 7714
all 7715
all 7716
* 1522 5
s 7718
= 677 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 127
= 17 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
imp 7732 89
imp 7717 7733
imp 7734 89
imp 7735 89
imp 248 7736
imp 7737 89
imp 7738 89
imp 231 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
s 7709
= 251 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 306
all 7753
all 7754
all 7755
s 1522
* 7757 5
s 7758
= 780 7759
imp 7760 89
all 7761
imp 7762 89
* 1 7759
+ 7764 112
= 17 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7763 7770
imp 7771 89
imp 7772 89
imp 7756 7773
imp 7774 89
imp 7775 89
imp 248 7776
imp 7777 89
imp 7778 89
imp 231 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
s 7748
= 251 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 306
all 7793
all 7794
all 7795
s 7757
* 7797 5
s 7798
= 1337 7799
imp 7800 89
all 7801
imp 7802 89
* 1 7799
+ 7804 1335
= 17 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7803 7810
imp 7811 89
imp 7812 89
imp 7796 7813
imp 7814 89
imp 7815 89
imp 248 7816
imp 7817 89
imp 7818 89
imp 231 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7787 7827
imp 7747 7828
all 7829
spec 1368 6925 1997
spec 7830 7148 7831
spec 7707 6640 7832
mp 6546 1997 1997
intro 7834
intro 7835
mp 6593 1997 7836
intro 7837
dne 7838
mp 6546 7833 7839
mp 6591 7840 7104
subst 7521 7522 7523 7577 7841
subst 7147 7149 7151 7488 7842
mp 6496 7107 7843
intro 7844
intro 7845
+ 7489 5536
s 7847
+ 7848 1
= 7849 7594
imp 7850 89
all 7851
imp 7852 89
+ 7599 7847
= 17 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
imp 7861 89
imp 7587 7862
imp 7863 89
imp 7864 89
imp 248 7865
imp 7866 89
imp 7867 89
imp 231 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
* 838 112
* 805 1335
+ 7877 7878
s 7879
+ 7880 1
= 7881 7634
imp 7882 89
all 7883
imp 7884 89
+ 7639 7879
= 17 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7885 7891
imp 7892 89
imp 7893 89
imp 7631 7894
imp 7895 89
imp 7896 89
imp 248 7897
imp 7898 89
imp 7899 89
imp 231 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7876 7909
imp 7910 89
imp 3170 7911
imp 5383 7912
* 1998 127
+ 7914 7877
s 7915
+ 7916 1
= 7917 7719
imp 7918 89
all 7919
imp 7920 89
+ 7724 7915
= 17 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7921 7927
imp 7928 89
imp 7929 89
imp 7717 7930
imp 7931 89
imp 7932 89
imp 248 7933
imp 7934 89
imp 7935 89
imp 231 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
* 1998 112
* 838 1335
+ 7945 7946
s 7947
+ 7948 1
= 7949 7759
imp 7950 89
all 7951
imp 7952 89
+ 7764 7947
= 17 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7953 7959
imp 7960 89
imp 7961 89
imp 7756 7962
imp 7963 89
imp 7964 89
imp 248 7965
imp 7966 89
imp 7967 89
imp 231 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7944 7977
imp 7978 89
imp 3289 7979
imp 1832 7980
all 7981
spec 7982 1 1997
spec 7913 17 7983
mp 6402 7984 1997
mp 6702 7985 1997
mp 6594 7846 7986
mp 6499 1997 7987
intro 7988
gen 7989
mp 6404 6405 7990
intro 7991
dne 7992
intro 7993
intro 7994
gen 7995
gen 7996
intro 7997
gen 7998
mp 5888 6375 7999
intro 8000
intro 8001
gen 8002
gen 8003
gen 8004
mp 1579 5796 8005
intro 8006
s 3099
+ 8008 1
= 8009 1436
imp 8010 89
all 8011
imp 8012 89
+ 1441 3099
= 17 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
imp 8021 89
imp 1433 8022
imp 8023 89
imp 8024 89
imp 248 8025
imp 8026 89
imp 8027 89
imp 231 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
= 677 4926
imp 8037 89
all 8038
imp 8039 89
+ 4931 127
= 17 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8040 8046
imp 8047 89
imp 8048 89
imp 4923 8049
imp 8050 89
imp 8051 89
imp 248 8052
imp 8053 89
imp 8054 89
imp 231 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 4954 104
imp 8063 8064
= 677 6288
imp 8066 89
all 8067
imp 8068 89
+ 6293 127
= 17 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8069 8075
imp 8076 89
imp 8077 89
imp 6283 8078
imp 8079 89
imp 8080 89
imp 248 8081
imp 8082 89
imp 8083 89
imp 231 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 6814 104
imp 8092 8093
all 8094
spec 1260 250 1997
spec 8095 1 8096
spec 8065 18 8097
mp 1464 8098 1997
+ 6925 1
= 8100 4926
imp 8101 89
all 8102
imp 8103 89
+ 4931 3211
= 17 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8104 8110
imp 8111 89
imp 8112 89
imp 4923 8113
imp 8114 89
imp 8115 89
imp 248 8116
imp 8117 89
imp 8118 89
imp 231 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 3170 8127
imp 2152 8128
= 1337 6288
imp 8130 89
all 8131
imp 8132 89
+ 6293 1335
= 17 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 8133 8139
imp 8140 89
imp 8141 89
imp 6283 8142
imp 8143 89
imp 8144 89
imp 248 8145
imp 8146 89
imp 8147 89
imp 231 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 3289 8156
imp 1832 8157
all 8158
spec 1368 112 1997
spec 8159 17 8160
spec 8129 5 8161
mp 1397 8162 1997
mp 1424 8163 1997
mp 8036 8099 8164
intro 8165
intro 8166
intro 8167
gen 8168
gen 8169
gen 8170
gen 8171
mp 1472 8007 8172
intro 8173
= 963 1436
imp 8175 89
all 8176
imp 8177 89
+ 1441 961
= 17 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8178 8184
imp 8185 89
imp 8186 89
imp 1433 8187
imp 8188 89
imp 8189 89
imp 248 8190
imp 8191 89
imp 8192 89
imp 231 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 6402 8202
imp 8203 89
imp 8204 89
all 8205
= 780 2124
imp 8207 89
all 8208
imp 8209 89
+ 2129 112
= 17 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8210 8216
imp 8217 89
imp 8218 89
imp 2122 8219
imp 8220 89
imp 8221 89
imp 248 8222
imp 8223 89
imp 8224 89
imp 231 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
= 963 4926
imp 8234 89
all 8235
imp 8236 89
+ 4931 961
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8237 8243
imp 8244 89
imp 8245 89
imp 4923 8246
imp 8247 89
imp 8248 89
imp 248 8249
imp 8250 89
imp 8251 89
imp 231 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8233 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 1213 8266
spec 1003 17 1997
spec 8267 1 8268
mp 1325 8269 1997
s 6556
+ 8271 1
= 8272 4926
imp 8273 89
all 8274
imp 8275 89
+ 4931 6556
= 17 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8276 8282
imp 8283 89
imp 8284 89
imp 4923 8285
imp 8286 89
imp 8287 89
imp 248 8288
imp 8289 89
imp 8290 89
imp 231 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8233 104
imp 5383 8300
= 780 1736
imp 8302 89
all 8303
imp 8304 89
+ 1741 112
= 17 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8305 8311
imp 8312 89
imp 8313 89
imp 1733 8314
imp 8315 89
imp 8316 89
imp 248 8317
imp 8318 89
imp 8319 89
imp 231 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 104
imp 1832 8329
all 8330
spec 1260 112 1997
spec 8331 1 8332
spec 8301 17 8333
mp 6402 1997 1997
intro 8335
intro 8336
mp 8203 1997 8337
intro 8338
dne 8339
mp 6402 8334 8340
mp 1397 8341 1997
mp 8201 1997 1997
intro 8343
intro 8344
mp 8203 1997 8345
intro 8346
dne 8347
subst 8299 1 17 8342 8348
mp 8036 1997 8349
intro 8350
gen 8351
mp 8206 8270 8352
intro 8353
dne 8354
intro 8355
intro 8356
gen 8357
gen 8358
gen 8359
mp 1369 8174 8360
intro 8361
spec 1332 1 1997
mp 1260 1997 1997
intro 8364
intro 8365
mp 1331 8363 8366
intro 8367
dne 8368
gen 8369
mp 1334 8362 8370
intro 8371
= 677 967
imp 8373 89
all 8374
imp 8375 89
+ 972 127
= 17 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
imp 8384 89
imp 960 8385
imp 8386 89
imp 8387 89
imp 248 8388
imp 8389 89
imp 8390 89
imp 231 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 4857 104
imp 8399 8400
all 8401
all 8402
imp 8403 89
imp 1329 8404
imp 8405 89
imp 1332 8406
all 8407
imp 1062 104
imp 5047 8409
all 8410
all 8411
= 677 235
imp 8413 89
all 8414
imp 8415 89
+ 240 127
= 17 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8416 8422
imp 8423 89
imp 8424 89
imp 338 8425
imp 8426 89
imp 8427 89
imp 248 8428
imp 8429 89
imp 8430 89
imp 231 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 1091 104
imp 8439 8440
all 8441
all 8442
imp 8443 89
imp 8412 8444
imp 8445 89
ind 1332
spec 1063 1 1997
mp 1062 8448 1997
subst 6033 1 0 8449 6037
subst 3982 0 1 8450 6028
intro 8451
intro 8452
gen 8453
gen 8454
mp 8412 1997 8455
spec 1093 5 1997
mp 8439 8457 1997
subst 3982 51 1 6038 8458
intro 8459
intro 8460
gen 8461
gen 8462
mp 8443 8456 8463
intro 8464
mp 8446 8447 8465
mp 1329 1997 1997
intro 8467
intro 8468
mp 1331 1997 8469
intro 8470
dne 8471
mp 1329 1997 8472
= 112 8
imp 8474 89
imp 3170 8475
imp 8476 89
imp 8477 89
imp 5383 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 3289 1215
imp 8486 89
imp 8487 89
imp 1832 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 1464 8496
spec 1228 17 1997
spec 8497 5 8498
mp 8399 8499 1997
= 112 17
= 127 8
imp 8502 89
imp 3863 8503
imp 8504 89
imp 8505 89
imp 2444 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
= 1370 4926
imp 8514 89
all 8515
imp 8516 89
+ 4931 262
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
imp 8525 89
imp 4923 8526
imp 8527 89
imp 8528 89
imp 248 8529
imp 8530 89
imp 8531 89
imp 231 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 3905 1215
imp 8541 89
imp 8542 89
imp 2615 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 6814 8551
spec 1228 127 1997
spec 8552 17 8553
mp 8540 8554 1997
= 127 112
= 262 127
= 627 1
= 1335 1
= 1 262
refl 127
law 8561
subst 8560 127 8 1997 8562
= 3482 18
= 1 127
= 1734 2348
imp 8566 89
all 8567
imp 8568 89
+ 2353 627
= 17 8570
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 8569 8575
imp 8576 89
imp 8577 89
imp 2345 8578
imp 8579 89
imp 8580 89
imp 248 8581
imp 8582 89
imp 8583 89
imp 231 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
= 1695 2520
imp 8593 89
all 8594
imp 8595 89
+ 2525 634
= 17 8597
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 8596 8602
imp 8603 89
imp 8604 89
imp 2516 8605
imp 8606 89
imp 8607 89
imp 248 8608
imp 8609 89
imp 8610 89
imp 231 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
= 127 1
imp 4011 8620
imp 8619 8621
= 780 2676
imp 8623 89
all 8624
imp 8625 89
+ 2681 112
= 17 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8626 8632
imp 8633 89
imp 8634 89
imp 2673 8635
imp 8636 89
imp 8637 89
imp 248 8638
imp 8639 89
imp 8640 89
imp 231 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 104
imp 2771 8650
all 8651
all 8652
s 2625
= 251 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 306
all 8659
all 8660
all 8661
* 6275 5
s 8663
= 677 8664
imp 8665 89
all 8666
imp 8667 89
* 1 8664
+ 8669 127
= 17 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8668 8675
imp 8676 89
imp 8677 89
imp 8662 8678
imp 8679 89
imp 8680 89
imp 248 8681
imp 8682 89
imp 8683 89
imp 231 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
= 780 8664
imp 8693 89
all 8694
imp 8695 89
+ 8669 112
= 17 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8696 8702
imp 8703 89
imp 8704 89
imp 8662 8705
imp 8706 89
imp 8707 89
imp 248 8708
imp 8709 89
imp 8710 89
imp 231 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 104
imp 8692 8720
all 8721
all 8722
imp 8723 89
imp 8653 8724
mp 8653 1997 1997
intro 8726
intro 8727
mp 8725 1997 8728
intro 8729
dne 8730
spec 8652 112 8731
spec 8622 5 8732
mp 8592 8733 1997
mp 2444 8734 1997
refl 112
law 8736
subst 8565 112 5 8735 8737
= 25 18
= 1370 3835
imp 8740 89
all 8741
imp 8742 89
+ 3840 262
= 17 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8743 8749
imp 8750 89
imp 8751 89
imp 3833 8752
imp 8753 89
imp 8754 89
imp 248 8755
imp 8756 89
imp 8757 89
imp 231 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
= 1734 3877
imp 8767 89
all 8768
imp 8769 89
+ 3882 627
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8770 8776
imp 8777 89
imp 8778 89
imp 3874 8779
imp 8780 89
imp 8781 89
imp 248 8782
imp 8783 89
imp 8784 89
imp 231 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
= 112 1
imp 3905 8794
imp 8793 8795
mp 8723 1997 1997
intro 8797
intro 8798
mp 8725 1997 8799
intro 8800
dne 8801
spec 8722 17 8802
spec 8796 1 8803
mp 8766 8804 1997
mp 3863 8805 1997
subst 4749 17 1 8806 5002
subst 8739 1 17 8807 4027
subst 8564 5 112 8738 8808
subst 8559 8 127 8563 8809
subst 8558 3418 127 8810 1997
intro 8811
mp 8502 1997 1997
intro 8813
intro 8814
mp 8504 1997 8815
intro 8816
dne 8817
mp 8502 8812 8818
intro 8819
mp 3863 1997 1997
intro 8821
intro 8822
mp 8504 1997 8823
intro 8824
dne 8825
mp 3863 8820 8826
intro 8827
mp 8505 1997 1997
intro 8829
intro 8830
mp 8507 1997 8831
intro 8832
dne 8833
mp 8505 8828 8834
intro 8835
mp 2444 1997 1997
intro 8837
intro 8838
mp 8507 1997 8839
intro 8840
dne 8841
mp 2444 8836 8842
intro 8843
mp 8508 8844 1997
mp 8557 1997 8845
intro 8846
gen 8847
mp 8510 1997 8848
intro 8849
dne 8850
mp 8556 1997 8851
intro 8852
gen 8853
mp 8513 8555 8854
intro 8855
dne 8856
intro 8857
mp 8474 1997 1997
intro 8859
intro 8860
mp 8476 1997 8861
intro 8862
dne 8863
mp 8474 8858 8864
intro 8865
mp 3170 1997 1997
intro 8867
intro 8868
mp 8476 1997 8869
intro 8870
dne 8871
mp 3170 8866 8872
intro 8873
mp 8477 1997 1997
intro 8875
intro 8876
mp 8479 1997 8877
intro 8878
dne 8879
mp 8477 8874 8880
intro 8881
mp 5383 1997 1997
intro 8883
intro 8884
mp 8479 1997 8885
intro 8886
dne 8887
mp 5383 8882 8888
intro 8889
mp 8480 8890 1997
mp 8501 1997 8891
intro 8892
gen 8893
mp 8482 1997 8894
intro 8895
dne 8896
mp 37 1997 8897
intro 8898
gen 8899
mp 8485 8500 8900
intro 8901
dne 8902
intro 8903
intro 8904
gen 8905
gen 8906
mp 8403 8473 8907
intro 8908
intro 8909
gen 8910
mp 8408 8466 8911
mp 1333 8372 8912
intro 8913
imp 8485 89
imp 3289 8503
imp 8916 89
imp 8917 89
imp 1832 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
* 678 17
s 8927
= 7 8928
imp 8929 89
all 8930
imp 8931 89
* 1 8928
+ 8933 5
= 112 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
imp 8941 89
all 8942
= 262 388
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 377 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
all 8953
spec 405 5 1997
spec 8954 1 8955
spec 403 112 8956
= 262 8
imp 8958 89
imp 3863 8959
imp 8960 89
imp 8961 89
imp 2444 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
* 1183 112
s 8971
= 7 8972
imp 8973 89
all 8974
imp 8975 89
* 1 8972
+ 8977 5
= 127 8978
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
imp 8976 8983
imp 8984 89
imp 8985 89
all 8986
imp 862 89
all 8988
imp 8989 89
= 627 388
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 377 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
all 9000
spec 405 17 1997
spec 9001 5 9002
spec 8990 676 9003
= 627 8
imp 9005 89
imp 3905 9006
imp 9007 89
imp 9008 89
imp 2615 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
= 262 25
imp 9018 89
imp 3863 9019
imp 9020 89
imp 9021 89
imp 3825 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
spec 9015 5 1997
spec 9025 1 1997
= 262 224
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 222 9034
imp 9035 89
= 262 241
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 239 9041
imp 9042 89
= 805 264
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 261 9048
imp 9049 89
= 805 279
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 277 9055
imp 9056 89
= 805 297
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 295 9062
imp 9063 89
imp 9057 9064
imp 9050 9065
imp 2118 9066
all 9067
all 9068
all 9069
= 262 8211
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 8210 9075
imp 9076 89
imp 9077 89
imp 9070 9078
imp 9079 89
imp 9080 89
imp 9043 9081
imp 9082 89
imp 9083 89
imp 9036 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
spec 1830 112 1997
s 3509
= 216 9091
imp 9092 89
all 9093
imp 9094 89
* 1 9091
+ 9096 0
= 127 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9095 9102
imp 9103 89
= 233 5125
imp 9105 89
all 9106
imp 9107 89
* 1 5125
+ 9109 51
= 127 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9108 9115
imp 9116 89
* 249 627
s 9118
= 169 9119
imp 9120 89
all 9121
imp 9122 89
* 1 9119
+ 9124 17
= 634 9125
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 9123 9130
imp 9131 89
* 250 627
s 9133
= 7 9134
imp 9135 89
all 9136
imp 9137 89
* 1 9134
+ 9139 5
= 634 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9138 9145
imp 9146 89
* 289 627
s 9148
= 288 9149
imp 9150 89
all 9151
imp 9152 89
* 1 9149
+ 9154 18
= 634 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9153 9160
imp 9161 89
imp 9147 9162
imp 9132 9163
imp 1138 9164
all 9165
all 9166
all 9167
* 1143 112
s 9169
= 169 9170
imp 9171 89
all 9172
imp 9173 89
* 1 9170
+ 9175 17
= 127 9176
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9174 9181
imp 9182 89
imp 9183 89
imp 9168 9184
imp 9185 89
imp 9186 89
imp 9117 9187
imp 9188 89
imp 9189 89
imp 9104 9190
imp 9191 89
spec 9087 17 1997
mp 9104 1997 1997
mp 9117 1997 1997
+ 882 1
= 9196 3875
imp 9197 89
all 9198
imp 9199 89
* 676 634
s 9201
= 780 9202
imp 9203 89
all 9204
imp 9205 89
* 1 9202
+ 9207 112
= 805 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 9206 9213
imp 9214 89
* 882 634
s 9216
= 7 9217
imp 9218 89
all 9219
imp 9220 89
* 1 9217
+ 9222 5
= 805 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 9221 9228
imp 9229 89
s 135
+ 9231 1
* 1104 634
s 9233
= 9232 9234
imp 9235 89
all 9236
imp 9237 89
* 1 9234
+ 9239 135
= 805 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9238 9245
imp 9246 89
imp 9230 9247
imp 9215 9248
imp 9200 9249
+ 964 1
= 9251 6275
imp 9252 89
all 9253
imp 9254 89
* 678 805
s 9256
= 169 9257
imp 9258 89
all 9259
imp 9260 89
* 1 9257
+ 9262 17
= 838 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9261 9268
imp 9269 89
* 964 805
s 9271
= 7 9272
imp 9273 89
all 9274
imp 9275 89
* 1 9272
+ 9277 5
= 838 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 9276 9283
imp 9284 89
* 965 805
s 9286
= 288 9287
imp 9288 89
all 9289
imp 9290 89
* 1 9287
+ 9292 18
= 838 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9291 9298
imp 9299 89
imp 9285 9300
imp 9270 9301
imp 9255 9302
all 9303
* 249 838
s 9305
= 169 9306
imp 9307 89
all 9308
imp 9309 89
* 1 9306
+ 9311 17
= 1998 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 9310 9317
imp 9318 89
* 250 838
s 9320
= 7 9321
imp 9322 89
all 9323
imp 9324 89
* 1 9321
+ 9326 5
= 1998 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9325 9332
imp 9333 89
* 289 838
s 9335
= 288 9336
imp 9337 89
all 9338
imp 9339 89
* 1 9336
+ 9341 18
= 1998 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
imp 9334 9349
imp 9319 9350
imp 6323 9351
all 9352
all 9353
spec 9354 17 1997
spec 9304 5 9355
spec 9250 1 9356
+ 838 1
= 9358 1425
imp 9359 89
all 9360
imp 9361 89
= 9196 1998
imp 9363 89
all 9364
imp 9365 89
+ 1998 1
= 9367 5
imp 9368 89
all 9369
imp 9370 89
= 9196 5
imp 9372 89
all 9373
imp 9374 89
imp 9371 9375
imp 9366 9376
= 9251 17
imp 9378 89
all 9379
imp 9380 89
= 9251 5
imp 9382 89
all 9383
imp 9384 89
imp 108 9385
imp 9381 9386
all 9387
s 168
spec 125 9389 1997
spec 9388 805 9390
spec 9377 952 9391
mp 1138 9392 1997
= 2517 1425
imp 9394 89
all 9395
imp 9396 89
= 9358 1174
imp 9398 89
all 9399
imp 9400 89
= 9367 2518
imp 9402 89
all 9403
imp 9404 89
+ 2518 1
= 9406 5
imp 9407 89
all 9408
imp 9409 89
imp 9410 9371
imp 9405 9411
+ 1473 1
= 9413 17
imp 9414 89
all 9415
imp 9416 89
= 9413 5
imp 9418 89
all 9419
imp 9420 89
imp 108 9421
imp 9417 9422
all 9423
spec 125 805 1997
spec 9424 951 9425
spec 9412 952 9426
spec 102 805 1997
mp 9401 9427 9428
= 2517 1174
imp 9430 89
all 9431
imp 9432 89
= 9406 2518
imp 9434 89
all 9435
imp 9436 89
imp 9410 9410
imp 9437 9438
+ 2674 1
= 9440 17
imp 9441 89
all 9442
imp 9443 89
= 9440 5
imp 9445 89
all 9446
imp 9447 89
imp 108 9448
imp 9444 9449
all 9450
spec 125 951 1997
spec 9451 951 9452
spec 9439 952 9453
spec 92 951 1997
mp 9433 9454 9455
spec 102 951 1997
mp 9397 9456 9457
mp 9397 9429 9458
mp 9362 9393 9459
mp 1429 9357 9460
mp 9132 9461 1997
mp 9147 9462 1997
intro 9463
intro 9464
intro 9465
gen 9466
gen 9467
gen 9468
mp 9168 1997 9469
mp 9183 9470 1997
intro 9471
mp 9186 9195 9472
intro 9473
mp 9189 9194 9474
intro 9475
mp 9192 9193 9476
intro 9477
mp 9089 9090 9478
intro 9479
mp 1832 1997 9480
imp 3136 9066
all 9482
all 9483
all 9484
= 169 3142
imp 9486 89
all 9487
imp 9488 89
+ 3147 17
= 262 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9489 9495
imp 9496 89
imp 9497 89
imp 9485 9498
imp 9499 89
imp 9500 89
imp 9043 9501
imp 9502 89
imp 9503 89
imp 9036 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
spec 3287 112 1997
imp 1178 9164
all 9511
all 9512
all 9513
imp 9514 8986
imp 9515 89
imp 9516 89
imp 9117 9517
imp 9518 89
imp 9519 89
imp 9104 9520
imp 9521 89
spec 9507 17 1997
= 9196 2518
imp 9524 89
all 9525
imp 9526 89
imp 9410 9375
imp 9527 9528
spec 9388 951 9390
spec 9529 952 9530
mp 1178 9531 1997
mp 9397 9532 9457
mp 1429 9357 9533
mp 9132 9534 1997
mp 9147 9535 1997
intro 9536
intro 9537
intro 9538
gen 9539
gen 9540
gen 9541
mp 9514 1997 9542
mp 8985 9543 1997
intro 9544
mp 9516 9195 9545
intro 9546
mp 9519 9194 9547
intro 9548
mp 9522 9523 9549
intro 9550
mp 9509 9510 9551
intro 9552
mp 3289 1997 9553
* 1434 112
s 9555
= 288 9556
imp 9557 89
all 9558
imp 9559 89
* 1 9556
+ 9561 18
= 127 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9560 9567
imp 9568 89
= 1370 9556
imp 9570 89
all 9571
imp 9572 89
+ 9561 262
= 127 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9573 9579
imp 9580 89
* 4924 127
s 9582
= 1734 9583
imp 9584 89
all 9585
imp 9586 89
* 1 9583
+ 9588 627
= 262 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 9587 9594
imp 9595 89
= 7 9583
imp 9597 89
all 9598
imp 9599 89
+ 9588 5
= 262 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
= 262 1
imp 9608 9609
imp 9596 9610
* 6286 262
s 9612
= 169 9613
imp 9614 89
all 9615
imp 9616 89
* 1 9613
+ 9618 17
= 627 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9617 9624
imp 9625 89
= 7 9613
imp 9627 89
all 9628
imp 9629 89
+ 9618 5
= 627 9631
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 9630 9636
imp 9637 89
imp 9638 104
imp 9626 9639
all 9640
= 7 9119
imp 9642 89
all 9643
imp 9644 89
+ 9124 5
= 634 9646
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 9645 9651
imp 9652 89
imp 9653 104
imp 9132 9654
all 9655
all 9656
= 805 732
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 731 9662
imp 9663 89
imp 9664 104
imp 9050 9665
all 9666
all 9667
all 9668
spec 745 112 1997
spec 9669 17 9670
spec 9657 964 9671
spec 9641 127 9672
spec 9611 8 9673
mp 9581 9674 1997
+ 1183 1
= 9676 1183
imp 9677 89
all 9678
imp 9679 89
+ 1095 1
= 9681 1095
imp 9682 89
all 9683
imp 9684 89
* 873 127
s 9686
= 780 9687
imp 9688 89
all 9689
imp 9690 89
* 1 9687
+ 9692 112
= 262 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9691 9698
imp 9699 89
* 1095 127
s 9701
= 7 9702
imp 9703 89
all 9704
imp 9705 89
* 1 9702
+ 9707 5
= 262 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
= 9232 9583
imp 9716 89
all 9717
imp 9718 89
+ 9588 135
= 262 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9719 9725
imp 9726 89
imp 9715 9727
imp 9700 9728
imp 9685 9729
+ 952 1
= 9731 952
imp 9732 89
all 9733
imp 9734 89
* 951 262
s 9736
= 169 9737
imp 9738 89
all 9739
imp 9740 89
* 1 9737
+ 9742 17
= 627 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9741 9748
imp 9749 89
* 952 262
s 9751
= 7 9752
imp 9753 89
all 9754
imp 9755 89
* 1 9752
+ 9757 5
= 627 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9756 9763
imp 9764 89
= 288 9613
imp 9766 89
all 9767
imp 9768 89
+ 9618 18
= 627 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9769 9775
imp 9776 89
imp 9765 9777
imp 9750 9778
imp 9735 9779
all 9780
imp 1429 9164
all 9782
all 9783
spec 9784 262 1997
spec 9781 5 9785
spec 9730 1 9786
spec 92 964 1997
mp 9680 9787 9788
mp 9183 9789 1997
mp 8985 9790 1997
mp 9569 9675 9791
mp 8502 9554 9792
intro 9793
mp 8917 9481 9794
intro 9795
mp 8920 9029 9796
intro 9797
mp 9027 9028 9798
intro 9799
mp 9017 1997 9800
intro 9801
gen 9802
mp 8987 9004 9803
intro 9804
dne 9805
mp 8970 1997 9806
intro 9807
gen 9808
mp 8943 8957 9809
intro 9810
dne 9811
intro 9812
mp 1119 1997 1997
intro 9814
intro 9815
mp 1121 1997 9816
intro 9817
dne 9818
mp 1119 9813 9819
intro 9820
mp 1103 1997 1997
intro 9822
intro 9823
mp 1121 1997 9824
intro 9825
dne 9826
mp 1103 9821 9827
intro 9828
mp 1122 1997 1997
intro 9830
intro 9831
mp 1124 1997 9832
intro 9833
dne 9834
mp 1122 9829 9835
intro 9836
mp 248 1997 1997
intro 9838
intro 9839
mp 1124 1997 9840
intro 9841
dne 9842
mp 248 9837 9843
intro 9844
mp 1125 1997 1997
intro 9846
intro 9847
mp 1127 1997 9848
intro 9849
dne 9850
mp 1125 9845 9851
intro 9852
mp 231 1997 1997
intro 9854
intro 9855
mp 1127 1997 9856
intro 9857
dne 9858
mp 231 9853 9859
intro 9860
mp 1128 9861 1997
mp 8926 1997 9862
intro 9863
gen 9864
mp 1130 1997 9865
intro 9866
dne 9867
mp 8915 1997 9868
intro 9869
gen 9870
mp 1133 1997 9871
intro 9872
dne 9873
intro 9874
gen 9875
gen 9876
mp 1229 8914 9877
intro 9878
= 5 51
= 17 51
= 677 5121
imp 9882 89
all 9883
imp 9884 89
* 1 5121
+ 9886 127
= 112 9887
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
imp 9885 9892
imp 9893 89
= 7 5121
imp 9895 89
all 9896
imp 9897 89
+ 9886 5
= 112 9899
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9898 9904
imp 9905 89
imp 9906 8794
imp 9894 9907
= 169 5125
imp 9909 89
all 9910
imp 9911 89
+ 9109 17
= 127 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 9912 9918
imp 9919 89
= 7 5125
imp 9921 89
all 9922
imp 9923 89
+ 9109 5
= 127 9925
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 9924 9930
imp 9931 89
imp 9932 104
imp 9920 9933
all 9934
= 627 264
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 261 9940
imp 9941 89
= 627 732
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 731 9947
imp 9948 89
imp 9949 104
imp 9942 9950
all 9951
all 9952
all 9953
spec 745 5 1997
spec 9954 1 9955
spec 743 51 9956
spec 9935 17 9957
spec 9908 51 9958
mp 1076 9959 1997
mp 248 9960 1997
intro 9961
mp 1076 1997 1997
intro 9963
intro 9964
mp 1078 1997 9965
intro 9966
dne 9967
mp 1076 9962 9968
intro 9969
mp 338 1997 1997
intro 9971
intro 9972
mp 1078 1997 9973
intro 9974
dne 9975
mp 338 9970 9976
intro 9977
mp 1079 1997 1997
intro 9979
intro 9980
mp 1081 1997 9981
intro 9982
dne 9983
mp 1079 9978 9984
intro 9985
mp 1081 1997 9840
intro 9987
dne 9988
mp 248 9986 9989
intro 9990
mp 1082 1997 1997
intro 9992
intro 9993
mp 1084 1997 9994
intro 9995
dne 9996
mp 1082 9991 9997
intro 9998
mp 1084 1997 9856
intro 10000
dne 10001
mp 231 9999 10002
intro 10003
mp 1085 10004 1997
mp 9881 1997 10005
intro 10006
gen 10007
mp 1087 1997 10008
intro 10009
dne 10010
mp 9880 1997 10011
intro 10012
gen 10013
mp 1090 1997 10014
intro 10015
dne 10016
intro 10017
gen 10018
mp 1094 9879 10019
intro 10020
s 3507
= 677 10022
imp 10023 89
all 10024
imp 10025 89
* 1 10022
+ 10027 127
= 112 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10026 10033
imp 10034 89
= 7 10022
imp 10036 89
all 10037
imp 10038 89
+ 10027 5
= 112 10040
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 10039 10045
imp 10046 89
imp 10047 8794
imp 10035 10048
= 169 9091
imp 10050 89
all 10051
imp 10052 89
+ 9096 17
= 127 10054
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 10053 10059
imp 10060 89
= 7 9091
imp 10062 89
all 10063
imp 10064 89
+ 9096 5
= 127 10066
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 10065 10071
imp 10072 89
imp 10073 104
imp 10061 10074
all 10075
spec 743 0 9956
spec 10076 17 10077
spec 10049 0 10078
mp 1047 10079 1997
mp 231 10080 1997
intro 10081
mp 1047 1997 1997
intro 10083
intro 10084
mp 1049 1997 10085
intro 10086
dne 10087
mp 1047 10082 10088
intro 10089
mp 310 1997 1997
intro 10091
intro 10092
mp 1049 1997 10093
intro 10094
dne 10095
mp 310 10090 10096
intro 10097
mp 1050 1997 1997
intro 10099
intro 10100
mp 1052 1997 10101
intro 10102
dne 10103
mp 1050 10098 10104
intro 10105
mp 1052 1997 9840
intro 10107
dne 10108
mp 248 10106 10109
intro 10110
mp 1053 1997 1997
intro 10112
intro 10113
mp 1055 1997 10114
intro 10115
dne 10116
mp 1053 10111 10117
intro 10118
mp 1055 1997 9856
intro 10120
dne 10121
mp 231 10119 10122
intro 10123
mp 1056 10124 1997
mp 4740 1997 10125
intro 10126
gen 10127
mp 1058 1997 10128
intro 10129
dne 10130
mp 2110 1997 10131
intro 10132
gen 10133
mp 1061 1997 10134
intro 10135
dne 10136
intro 10137
gen 10138
mp 1064 10021 10139
intro 10140
imp 1034 1007
all 10142
imp 1062 89
all 10144
imp 10145 89
ind 1034
spec 10144 0 1997
mp 325 10148 1997
intro 10149
mp 10146 10147 10150
spec 1007 1 1997
intro 10152
gen 10153
mp 10143 10151 10154
mp 1035 10141 10155
intro 10156
imp 1134 89
all 10158
imp 10159 89
imp 1007 10160
all 10161
imp 1091 89
all 10163
imp 10164 89
ind 1007
spec 10163 51 1997
mp 353 10167 1997
intro 10168
mp 10165 10166 10169
imp 4857 89
all 10171
imp 10172 89
imp 8206 89
imp 1325 10174
spec 1003 5 1997
spec 10175 1 10176
mp 912 10177 1997
imp 1464 89
all 10179
imp 10180 89
spec 10179 13 1997
mp 995 1997 1997
intro 10183
intro 10184
mp 997 1997 10185
intro 10186
dne 10187
mp 995 10182 10188
intro 10189
mp 10181 1997 10190
intro 10191
gen 10192
mp 1000 10178 10193
intro 10194
dne 10195
mp 10173 1997 10196
intro 10197
gen 10198
mp 1006 1997 10199
intro 10200
dne 10201
intro 10202
gen 10203
mp 10162 10170 10204
mp 1008 10157 10205
intro 10206
= 8272 1436
imp 10208 89
all 10209
imp 10210 89
+ 1441 6556
= 17 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 10211 10217
imp 10218 89
imp 10219 89
imp 1433 10220
imp 10221 89
imp 10222 89
imp 248 10223
imp 10224 89
imp 10225 89
imp 231 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 6402 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
+ 7069 1
= 10241 4926
imp 10242 89
all 10243
imp 10244 89
+ 4931 6933
= 17 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10245 10251
imp 10252 89
imp 10253 89
imp 4923 10254
imp 10255 89
imp 10256 89
imp 248 10257
imp 10258 89
imp 10259 89
imp 231 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 8233 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
+ 112 634
s 10275
+ 10276 1
= 10277 6288
imp 10278 89
all 10279
imp 10280 89
+ 6293 10275
= 17 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 10281 10287
imp 10288 89
imp 10289 89
imp 6283 10290
imp 10291 89
imp 10292 89
imp 248 10293
imp 10294 89
imp 10295 89
imp 231 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 8328 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
spec 10308 1 1997
= 127 224
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 222 10316
imp 10317 89
= 127 241
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 239 10323
imp 10324 89
= 634 264
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 261 10330
imp 10331 89
= 634 279
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
imp 277 10337
imp 10338 89
= 634 297
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 295 10344
imp 10345 89
imp 10339 10346
imp 10332 10347
imp 1138 10348
all 10349
all 10350
all 10351
= 169 1145
imp 10353 89
all 10354
imp 10355 89
+ 1150 17
= 127 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10356 10362
imp 10363 89
imp 10364 89
imp 10352 10365
imp 10366 89
imp 10367 89
imp 10325 10368
imp 10369 89
imp 10370 89
imp 10318 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
spec 8231 17 1997
= 216 10022
imp 10378 89
all 10379
imp 10380 89
+ 10027 0
= 112 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10381 10387
imp 10388 89
= 233 5121
imp 10390 89
all 10391
imp 10392 89
+ 9886 51
= 112 10394
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 10393 10399
imp 10400 89
= 169 514
imp 10402 89
all 10403
imp 10404 89
* 1 514
+ 10406 17
= 627 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10405 10412
imp 10413 89
* 250 262
s 10415
= 7 10416
imp 10417 89
all 10418
imp 10419 89
* 1 10416
+ 10421 5
= 627 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10420 10427
imp 10428 89
* 289 262
s 10430
= 288 10431
imp 10432 89
all 10433
imp 10434 89
* 1 10431
+ 10436 18
= 627 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10435 10442
imp 10443 89
imp 10429 10444
imp 10414 10445
imp 916 10446
all 10447
all 10448
all 10449
imp 10450 8942
imp 10451 89
imp 10452 89
imp 10401 10453
imp 10454 89
imp 10455 89
imp 10389 10456
imp 10457 89
spec 10374 5 1997
mp 10389 1997 1997
mp 10401 1997 1997
= 9196 1174
imp 10462 89
all 10463
imp 10464 89
* 676 627
s 10466
= 780 10467
imp 10468 89
all 10469
imp 10470 89
* 1 10467
+ 10472 112
= 634 10473
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 10471 10478
imp 10479 89
* 882 627
s 10481
= 7 10482
imp 10483 89
all 10484
imp 10485 89
* 1 10482
+ 10487 5
= 634 10488
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 10486 10493
imp 10494 89
* 1104 627
s 10496
= 9232 10497
imp 10498 89
all 10499
imp 10500 89
* 1 10497
+ 10502 135
= 634 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10501 10508
imp 10509 89
imp 10495 10510
imp 10480 10511
imp 10465 10512
= 9251 2518
imp 10514 89
all 10515
imp 10516 89
* 678 634
s 10518
= 169 10519
imp 10520 89
all 10521
imp 10522 89
* 1 10519
+ 10524 17
= 805 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10523 10530
imp 10531 89
* 964 634
s 10533
= 7 10534
imp 10535 89
all 10536
imp 10537 89
* 1 10534
+ 10539 5
= 805 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10538 10545
imp 10546 89
* 965 634
s 10548
= 288 10549
imp 10550 89
all 10551
imp 10552 89
* 1 10549
+ 10554 18
= 805 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10553 10560
imp 10561 89
imp 10547 10562
imp 10532 10563
imp 10517 10564
all 10565
* 249 805
s 10567
= 169 10568
imp 10569 89
all 10570
imp 10571 89
* 1 10568
+ 10573 17
= 838 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10572 10579
imp 10580 89
* 250 805
s 10582
= 7 10583
imp 10584 89
all 10585
imp 10586 89
* 1 10583
+ 10588 5
= 838 10589
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 10587 10594
imp 10595 89
* 289 805
s 10597
= 288 10598
imp 10599 89
all 10600
imp 10601 89
* 1 10598
+ 10603 18
= 838 10604
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 10602 10609
imp 10610 89
imp 10596 10611
imp 10581 10612
imp 3255 10613
all 10614
all 10615
spec 10616 17 1997
spec 10566 5 10617
spec 10513 1 10618
= 7029 951
imp 10620 89
all 10621
imp 10622 89
= 9196 838
imp 10624 89
all 10625
imp 10626 89
= 9358 5
imp 10628 89
all 10629
imp 10630 89
imp 10631 9375
imp 10627 10632
spec 9388 634 9390
spec 10633 873 10634
mp 916 10635 1997
spec 102 634 1997
mp 10623 10636 10637
mp 1264 10619 10638
mp 10414 10639 1997
mp 10429 10640 1997
intro 10641
intro 10642
intro 10643
gen 10644
gen 10645
gen 10646
mp 10450 1997 10647
mp 8941 10648 1997
intro 10649
mp 10452 10461 10650
intro 10651
mp 10455 10460 10652
intro 10653
mp 10458 10459 10654
intro 10655
mp 10376 10377 10656
intro 10657
mp 8233 1997 10658
= 169 1425
imp 10660 89
all 10661
imp 10662 89
imp 643 395
imp 10663 10664
all 10665
all 10666
imp 10667 89
imp 10253 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
= 169 3875
imp 10676 89
all 10677
imp 10678 89
imp 10679 815
all 10680
all 10681
imp 10682 89
imp 6799 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 847 395
imp 798 10692
all 10693
all 10694
imp 10695 89
imp 794 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
all 10704
= 1998 807
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 804 10710
imp 10711 89
imp 10712 395
imp 798 10713
all 10714
all 10715
imp 10716 89
imp 794 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
all 10725
all 10726
spec 830 17 1997
spec 10727 5 10728
spec 10705 882 10729
spec 10691 3482 10730
s 6941
+ 10732 1
= 10733 6288
imp 10734 89
all 10735
imp 10736 89
+ 6293 6941
= 17 10738
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
imp 10737 10743
imp 10744 89
imp 10745 89
imp 6283 10746
imp 10747 89
imp 10748 89
imp 248 10749
imp 10750 89
imp 10751 89
imp 231 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
+ 262 805
s 10761
+ 10762 1
= 10763 6330
imp 10764 89
all 10765
imp 10766 89
+ 6335 10761
= 17 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 10767 10773
imp 10774 89
imp 10775 89
imp 6327 10776
imp 10777 89
imp 10778 89
imp 248 10779
imp 10780 89
imp 10781 89
imp 231 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
= 112 224
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 222 10795
imp 10796 89
= 112 241
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 239 10802
imp 10803 89
= 627 279
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 277 10809
imp 10810 89
= 627 297
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 295 10816
imp 10817 89
imp 10811 10818
imp 9942 10819
imp 6279 10820
all 10821
all 10822
all 10823
= 112 10738
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 10737 10829
imp 10830 89
imp 10831 89
imp 10824 10832
imp 10833 89
imp 10834 89
imp 10804 10835
imp 10836 89
imp 10837 89
imp 10797 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
spec 10788 5 1997
spec 10841 1 1997
* 51 127
s 10846
= 216 10847
imp 10848 89
all 10849
imp 10850 89
* 1 10847
+ 10852 0
= 262 10853
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10851 10858
imp 10859 89
= 216 1095
imp 10861 89
all 10862
imp 10863 89
= 216 952
imp 10865 89
all 10866
imp 10867 89
* 51 262
s 10869
= 7 10870
imp 10871 89
all 10872
imp 10873 89
* 1 10870
+ 10875 5
= 627 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10874 10881
imp 10882 89
imp 10883 10047
imp 10868 10884
spec 10666 0 1997
spec 10885 0 10886
spec 329 1143 1997
mp 10864 10887 10888
mp 10860 10889 1997
mp 231 1997 10890
s 2276
= 233 10892
imp 10893 89
all 10894
imp 10895 89
* 1 10892
+ 10897 51
= 262 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10896 10903
imp 10904 89
= 233 1095
imp 10906 89
all 10907
imp 10908 89
= 233 952
imp 10910 89
all 10911
imp 10912 89
= 7 1596
imp 10914 89
all 10915
imp 10916 89
* 1 1596
+ 10918 5
= 627 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10917 10924
imp 10925 89
imp 10926 9906
imp 10913 10927
spec 10666 51 1997
spec 10928 51 10929
= 216 873
imp 10931 89
all 10932
imp 10933 89
= 233 6
imp 10935 89
all 10936
imp 10937 89
imp 414 10938
spec 175 51 1997
spec 10939 1143 10940
spec 329 627 1997
mp 10934 10941 10942
mp 10909 10930 10943
mp 10905 10944 1997
mp 248 1997 10945
= 17 838
imp 10947 89
* 289 634
s 10949
= 288 10950
imp 10951 89
all 10952
imp 10953 89
* 1 10950
+ 10955 18
= 805 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 10954 10961
imp 10962 89
+ 289 1
= 10964 3875
imp 10965 89
all 10966
imp 10967 89
+ 1104 1
= 10969 6275
imp 10970 89
all 10971
imp 10972 89
* 1104 805
s 10974
= 7 10975
imp 10976 89
all 10977
imp 10978 89
* 1 10975
+ 10980 5
= 838 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10979 10986
imp 10987 89
* 1104 262
s 10989
= 7 10990
imp 10991 89
all 10992
imp 10993 89
* 1 10990
+ 10995 5
= 627 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10994 11001
imp 11002 89
imp 10988 11003
imp 10973 11004
= 169 6319
imp 11006 89
all 11007
imp 11008 89
* 168 838
s 11010
= 7 11011
imp 11012 89
all 11013
imp 11014 89
* 1 11011
+ 11016 5
= 1998 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11015 11022
imp 11023 89
imp 11024 643
imp 11009 11025
all 11026
spec 11027 9389 1997
spec 11005 8 11028
= 10969 6
imp 11030 89
all 11031
imp 11032 89
imp 9375 11033
spec 175 9389 1997
spec 11034 1174 11035
mp 3136 11036 1997
mp 10968 11029 11037
* 250 634
s 11039
= 7 11040
imp 11041 89
all 11042
imp 11043 89
* 1 11040
+ 11045 5
= 805 11046
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 11044 11051
imp 11052 89
* 249 634
s 11054
= 169 11055
imp 11056 89
all 11057
imp 11058 89
* 1 11055
+ 11060 17
= 805 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11059 11066
imp 11067 89
= 9196 2674
imp 11069 89
all 11070
imp 11071 89
* 676 805
s 11073
= 780 11074
imp 11075 89
all 11076
imp 11077 89
* 1 11074
+ 11079 112
= 838 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 11078 11085
imp 11086 89
* 882 805
s 11088
= 7 11089
imp 11090 89
all 11091
imp 11092 89
* 1 11089
+ 11094 5
= 838 11095
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 11093 11100
imp 11101 89
= 9232 10975
imp 11103 89
all 11104
imp 11105 89
+ 10980 135
= 838 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 11106 11112
imp 11113 89
imp 11102 11114
imp 11087 11115
imp 11072 11116
= 9251 2828
imp 11118 89
all 11119
imp 11120 89
* 678 838
s 11122
= 169 11123
imp 11124 89
all 11125
imp 11126 89
* 1 11123
+ 11128 17
= 1998 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 11127 11134
imp 11135 89
* 964 838
s 11137
= 7 11138
imp 11139 89
all 11140
imp 11141 89
* 1 11138
+ 11143 5
= 1998 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 11142 11149
imp 11150 89
* 965 838
s 11152
= 288 11153
imp 11154 89
all 11155
imp 11156 89
* 1 11153
+ 11158 18
= 1998 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11157 11164
imp 11165 89
imp 11151 11166
imp 11136 11167
imp 11121 11168
all 11169
* 249 1998
s 11171
= 169 11172
imp 11173 89
all 11174
imp 11175 89
* 1 11172
+ 11177 17
= 1473 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11176 11183
imp 11184 89
* 250 1998
s 11186
= 7 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 5
= 1473 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
* 289 1998
s 11201
= 288 11202
imp 11203 89
all 11204
imp 11205 89
* 1 11202
+ 11207 18
= 1473 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 11206 11213
imp 11214 89
imp 11200 11215
imp 11185 11216
imp 3870 11217
all 11218
all 11219
spec 11220 17 1997
spec 11170 5 11221
spec 11117 1 11222
mp 3136 11223 1997
= 780 3875
imp 11225 89
all 11226
imp 11227 89
all 11027
s 3866
= 169 11230
imp 11231 89
all 11232
imp 11233 89
* 168 1998
s 11235
= 7 11236
imp 11237 89
all 11238
imp 11239 89
* 1 11236
+ 11241 5
= 1473 11242
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 11240 11247
imp 11248 89
imp 11249 814
imp 11234 11250
all 11251
all 11252
= 677 6275
imp 11254 89
all 11255
imp 11256 89
* 676 262
s 11258
= 7 11259
imp 11260 89
all 11261
imp 11262 89
* 1 11259
+ 11264 5
= 627 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 11263 11270
imp 11271 89
= 7 11074
imp 11273 89
all 11274
imp 11275 89
+ 11079 5
= 838 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 11276 11282
imp 11283 89
imp 11272 11284
imp 11257 11285
imp 11253 11286
s 8654
= 169 11288
imp 11289 89
all 11290
imp 11291 89
* 168 1473
s 11293
= 7 11294
imp 11295 89
all 11296
imp 11297 89
* 1 11294
+ 11299 5
= 2298 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11298 11305
imp 11306 89
imp 11307 847
imp 11292 11308
all 11309
all 11310
imp 643 11024
imp 11009 11312
imp 11311 11313
all 11314
* 168 2298
s 11316
= 7 11317
imp 11318 89
all 11319
imp 11320 89
* 1 11317
+ 11322 5
= 2468 11323
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 11321 11328
imp 11329 89
imp 11330 11024
imp 626 11331
all 11332
all 11333
imp 814 11249
imp 855 11335
imp 11334 11336
all 11337
all 11338
* 168 2468
s 11340
= 7 11341
imp 11342 89
all 11343
imp 11344 89
* 1 11341
+ 11346 5
= 2625 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11345 11352
imp 11353 89
= 1473 636
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 633 11359
imp 11360 89
imp 11354 11361
imp 626 11362
all 11363
all 11364
= 838 758
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 756 11370
imp 11371 89
imp 11372 11307
imp 855 11373
imp 11365 11374
all 11375
all 11376
all 11377
* 168 2625
s 11379
= 7 11380
imp 11381 89
all 11382
imp 11383 89
* 1 11380
+ 11385 5
= 2779 11386
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 11384 11391
imp 11392 89
imp 11393 643
imp 626 11394
all 11395
all 11396
imp 862 11330
imp 855 11398
imp 11397 11399
all 11400
all 11401
all 11402
all 11403
v n16
= 11405 840
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 837 11410
imp 11411 89
imp 11412 643
imp 626 11413
all 11414
all 11415
= 2625 636
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 633 11421
imp 11422 89
imp 862 11423
imp 855 11424
imp 11416 11425
all 11426
all 11427
all 11428
all 11429
all 11430
spec 871 634 1997
spec 11431 627 11432
spec 11404 127 11433
spec 11378 112 11434
spec 11339 1425 11435
spec 11315 17 11436
spec 11287 5 11437
mp 11229 11438 1997
= 780 250
imp 11440 89
all 11441
imp 11442 89
= 677 882
imp 11444 89
all 11445
imp 11446 89
= 677 5
imp 11448 89
all 11449
imp 11450 89
imp 9375 11451
imp 11447 11452
= 1370 17
imp 11454 89
all 11455
imp 11456 89
= 1370 5
imp 11458 89
all 11459
imp 11460 89
imp 108 11461
imp 11457 11462
all 11463
spec 125 168 1997
spec 11464 9389 11465
spec 11453 1425 11466
spec 102 168 1997
mp 11443 11467 11468
mp 4919 11469 1997
mp 11228 11439 11470
mp 271 11471 1997
mp 11068 11224 11472
= 9196 6275
imp 11474 89
all 11475
imp 11476 89
* 882 262
s 11478
= 7 11479
imp 11480 89
all 11481
imp 11482 89
* 1 11479
+ 11484 5
= 627 11485
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
imp 11483 11490
imp 11491 89
imp 11492 11102
imp 11477 11493
imp 11253 11494
spec 11315 168 11436
spec 11495 1 11496
mp 11229 11497 1997
mp 4919 11498 1997
mp 286 11499 1997
mp 11053 11473 11500
mp 10963 11038 11501
intro 11502
= 780 1998
imp 11504 89
all 11505
imp 11506 89
= 9196 6
imp 11508 89
all 11509
imp 11510 89
imp 11451 11511
spec 175 168 1997
spec 11512 838 11513
= 113 1998
imp 11515 89
all 11516
imp 11517 89
imp 8794 89
imp 11519 11451
imp 750 11520
spec 210 17 1997
spec 11521 838 11522
= 780 2518
imp 11524 89
all 11525
imp 11526 89
= 677 6
imp 11528 89
all 11529
imp 11530 89
imp 11531 750
spec 437 17 1997
spec 11532 838 11533
imp 11511 11451
spec 437 168 1997
spec 11535 1174 11536
mp 4919 11537 1997
mp 11527 11534 11538
mp 11518 11523 11539
mp 10948 11540 1997
mp 11507 11514 11541
mp 3136 11503 11542
mp 304 1997 11543
intro 11544
s 3418
+ 11546 1
s 4994
* 11548 262
s 11549
= 11547 11550
imp 11551 89
all 11552
imp 11553 89
* 1 11550
+ 11555 3418
= 627 11556
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 11554 11561
imp 11562 89
subst 4749 17 838 1997 5002
s 3467
+ 11565 1
s 6275
* 11567 262
s 11568
= 11566 11569
imp 11570 89
all 11571
imp 11572 89
* 1 11569
+ 11574 3467
= 627 11575
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 11573 11580
imp 11581 89
* 2518 127
s 11583
= 169 11584
imp 11585 89
all 11586
imp 11587 89
* 1 11584
+ 11589 17
= 262 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11588 11595
imp 11596 89
= 1734 11584
imp 11598 89
all 11599
imp 11600 89
+ 11589 627
= 262 11602
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 11601 11607
imp 11608 89
* 2674 262
s 11610
= 1695 11611
imp 11612 89
all 11613
imp 11614 89
* 1 11611
+ 11616 634
= 627 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11615 11622
imp 11623 89
= 7 11611
imp 11625 89
all 11626
imp 11627 89
+ 11616 5
= 627 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11628 11634
imp 11635 89
imp 11636 8558
imp 11624 11637
* 2828 627
s 11639
= 169 11640
imp 11641 89
all 11642
imp 11643 89
* 1 11640
+ 11645 17
= 634 11646
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11644 11651
imp 11652 89
= 7 11640
imp 11654 89
all 11655
imp 11656 89
+ 11645 5
= 634 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11657 11663
imp 11664 89
imp 11665 104
imp 11653 11666
all 11667
= 7 11055
imp 11669 89
all 11670
imp 11671 89
+ 11060 5
= 805 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 11672 11678
imp 11679 89
imp 11680 104
imp 11068 11681
all 11682
all 11683
= 838 264
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 261 11689
imp 11690 89
= 838 732
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 731 11696
imp 11697 89
imp 11698 104
imp 11691 11699
all 11700
all 11701
all 11702
spec 745 127 1997
spec 11703 112 11704
spec 11684 838 11705
spec 11668 262 11706
spec 11638 5 11707
* 2518 634
s 11709
= 1734 11710
imp 11711 89
all 11712
imp 11713 89
* 1 11710
+ 11715 627
= 805 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11714 11721
imp 11722 89
= 9406 3875
imp 11724 89
all 11725
imp 11726 89
= 9440 6275
imp 11728 89
all 11729
imp 11730 89
* 2674 805
s 11732
= 7 11733
imp 11734 89
all 11735
imp 11736 89
* 1 11733
+ 11738 5
= 838 11739
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
imp 11737 11744
imp 11745 89
imp 11746 11636
imp 11731 11747
spec 11027 838 1997
spec 11748 262 11749
= 9440 2674
imp 11751 89
all 11752
imp 11753 89
imp 9448 9448
imp 11754 11755
+ 2828 1
= 11757 17
imp 11758 89
all 11759
imp 11760 89
= 11757 5
imp 11762 89
all 11763
imp 11764 89
imp 108 11765
imp 11761 11766
all 11767
spec 125 1174 1997
spec 11768 1174 11769
spec 11756 1425 11770
spec 92 1174 1997
mp 9437 11771 11772
spec 102 1174 1997
mp 11727 11773 11774
mp 11727 11750 11775
mp 11723 11776 1997
mp 11609 11708 11777
* 6 262
s 11779
= 780 11780
imp 11781 89
all 11782
imp 11783 89
* 1 11780
+ 11785 112
= 627 11786
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 11784 11791
imp 11792 89
subst 11793 17 838 1997 1997
mp 11597 11778 11794
+ 634 5
s 11796
+ 11797 1
= 11798 11569
imp 11799 89
all 11800
imp 11801 89
+ 11574 11796
= 627 11803
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
imp 11802 11808
imp 11809 89
* 3875 127
s 11811
= 7 11812
imp 11813 89
all 11814
imp 11815 89
* 1 11812
+ 11817 5
= 262 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11816 11823
imp 11824 89
= 2517 11812
imp 11826 89
all 11827
imp 11828 89
+ 11817 838
= 262 11830
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
imp 11829 11835
imp 11836 89
* 6275 262
s 11838
= 9406 11839
imp 11840 89
all 11841
imp 11842 89
* 1 11839
+ 11844 1998
= 627 11845
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 11843 11850
imp 11851 89
= 7 11839
imp 11853 89
all 11854
imp 11855 89
+ 11844 5
= 627 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11856 11862
imp 11863 89
= 838 1
imp 11864 11865
imp 11852 11866
* 6319 627
s 11868
= 169 11869
imp 11870 89
all 11871
imp 11872 89
* 1 11869
+ 11874 17
= 634 11875
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 11873 11880
imp 11881 89
= 7 11869
imp 11883 89
all 11884
imp 11885 89
+ 11874 5
= 634 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11886 11892
imp 11893 89
imp 11894 104
imp 11882 11895
all 11896
spec 11684 1174 11705
spec 11897 805 11898
spec 11867 1 11899
* 3875 634
s 11901
= 2517 11902
imp 11903 89
all 11904
imp 11905 89
* 1 11902
+ 11907 838
= 805 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 11906 11913
imp 11914 89
+ 3875 1
= 11916 3875
imp 11917 89
all 11918
imp 11919 89
+ 6275 1
= 11921 6275
imp 11922 89
all 11923
imp 11924 89
* 6275 805
s 11926
= 7 11927
imp 11928 89
all 11929
imp 11930 89
* 1 11927
+ 11932 5
= 838 11933
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 11931 11938
imp 11939 89
imp 11940 11864
imp 11925 11941
spec 11027 1174 1997
spec 11942 805 11943
spec 92 1425 1997
mp 11920 11944 11945
mp 11915 11946 1997
mp 11837 11900 11947
* 4994 262
s 11949
= 169 11950
imp 11951 89
all 11952
imp 11953 89
* 1 11950
+ 11955 17
= 627 11956
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 11954 11961
imp 11962 89
subst 11963 17 838 1997 1997
mp 11825 11948 11964
subst 11810 805 1 11965 1997
subst 11582 262 5 11795 11966
subst 11563 838 17 11564 11967
mp 304 1997 11968
intro 11969
mp 10948 11545 11970
intro 11971
dne 11972
intro 11973
intro 11974
intro 11975
gen 11976
gen 11977
gen 11978
mp 4923 1997 11979
mp 10253 11980 1997
intro 11981
mp 10256 10946 11982
intro 11983
mp 10259 10891 11984
intro 11985
mp 10262 10845 11986
intro 11987
mp 10843 10844 11988
intro 11989
intro 11990
mp 10667 1997 1997
intro 11992
intro 11993
mp 10669 1997 11994
intro 11995
dne 11996
mp 10667 11991 11997
intro 11998
mp 10253 1997 1997
intro 12000
intro 12001
mp 10669 1997 12002
intro 12003
dne 12004
mp 10253 11999 12005
intro 12006
mp 10670 12007 1997
mp 10790 1997 12008
intro 12009
gen 12010
mp 10672 1997 12011
intro 12012
dne 12013
mp 10760 1997 12014
intro 12015
gen 12016
mp 10675 10731 12017
intro 12018
dne 12019
mp 10268 10659 12020
intro 12021
mp 10271 10311 12022
intro 12023
mp 10310 1997 12024
intro 12025
gen 12026
mp 8943 8957 12027
intro 12028
dne 12029
intro 12030
mp 897 1997 1997
intro 12032
intro 12033
mp 899 1997 12034
intro 12035
dne 12036
mp 897 12031 12037
intro 12038
mp 881 1997 1997
intro 12040
intro 12041
mp 899 1997 12042
intro 12043
dne 12044
mp 881 12039 12045
intro 12046
mp 900 1997 1997
intro 12048
intro 12049
mp 902 1997 12050
intro 12051
dne 12052
mp 900 12047 12053
intro 12054
mp 902 1997 9840
intro 12056
dne 12057
mp 248 12055 12058
intro 12059
mp 903 1997 1997
intro 12061
intro 12062
mp 905 1997 12063
intro 12064
dne 12065
mp 903 12060 12066
intro 12067
mp 905 1997 9856
intro 12069
dne 12070
mp 231 12068 12071
intro 12072
mp 906 12073 1997
mp 10274 1997 12074
intro 12075
gen 12076
mp 908 1997 12077
intro 12078
dne 12079
mp 10240 1997 12080
intro 12081
gen 12082
mp 911 1997 12083
intro 12084
dne 12085
intro 12086
gen 12087
gen 12088
mp 1004 10207 12089
intro 12090
imp 11680 89
all 12092
imp 847 89
all 12094
imp 12095 89
= 1998 388
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 377 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
all 12106
spec 405 627 1997
spec 12107 262 12108
spec 12096 5 12109
= 7 514
imp 12111 89
all 12112
imp 12113 89
+ 10406 5
= 627 12115
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
imp 12114 12120
imp 12121 89
= 169 10467
imp 12123 89
all 12124
imp 12125 89
+ 10472 17
= 634 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12126 12132
imp 12133 89
= 7 10467
imp 12135 89
all 12136
imp 12137 89
+ 10472 5
= 634 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12138 12144
imp 12145 89
imp 12146 104
imp 12134 12147
= 7 10519
imp 12149 89
all 12150
imp 12151 89
+ 10524 5
= 805 12153
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
imp 12152 12158
imp 12159 89
imp 12160 104
imp 10532 12161
all 12162
= 7 10568
imp 12164 89
all 12165
imp 12166 89
+ 10573 5
= 838 12168
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12167 12173
imp 12174 89
imp 12175 104
imp 10581 12176
all 12177
all 12178
= 1998 264
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 261 12184
imp 12185 89
= 1998 732
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 731 12191
imp 12192 89
imp 12193 104
imp 12186 12194
all 12195
all 12196
all 12197
spec 745 262 1997
spec 12198 127 12199
spec 12179 17 12200
spec 12163 1 12201
spec 12148 5 12202
= 780 127
imp 12204 89
all 12205
imp 12206 89
= 677 262
imp 12208 89
all 12209
imp 12210 89
imp 11284 12146
imp 12211 12212
imp 11024 814
imp 798 12214
all 12215
spec 12216 17 1997
spec 12213 1 12217
mp 12207 12218 1997
mp 11680 12219 1997
mp 12122 12203 12220
mp 10414 12221 1997
subst 11284 1 5 12222 1997
mp 11068 1997 12223
intro 12224
gen 12225
mp 12093 12110 12226
intro 12227
dne 12228
intro 12229
intro 12230
intro 12231
gen 12232
gen 12233
gen 12234
gen 12235
gen 12236
gen 12237
gen 12238
mp 872 12091 12239
intro 12240
imp 494 453
imp 414 12242
all 12243
+ 262 17
+ 12245 1
= 12246 5
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 12244 12251
imp 12252 89
imp 12253 89
imp 414 12254
imp 12255 89
imp 12256 89
all 12257
+ 3211 1
= 12259 5
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 456 12264
imp 12265 89
imp 12266 89
imp 414 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
spec 466 113 1997
spec 12272 5 12273
= 169 634
imp 12275 89
all 12276
imp 12277 89
imp 12278 10692
all 12279
all 12280
imp 12281 89
imp 1241 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 814 765
imp 798 12291
all 12292
all 12293
imp 12294 89
all 12295
= 2275 5
imp 12297 89
all 12298
imp 12299 89
= 8 262
imp 12301 89
all 12302
imp 12303 89
imp 12304 453
imp 414 12305
all 12306
= 3636 5
imp 12308 89
all 12309
imp 12310 89
imp 847 765
imp 12278 12312
all 12313
all 12314
imp 12315 89
all 12316
imp 12317 89
imp 12311 12318
imp 12307 12319
imp 414 12320
= 6966 5
imp 12322 89
all 12323
imp 12324 89
imp 11024 765
imp 626 12326
all 12327
all 12328
imp 12329 89
all 12330
imp 12331 89
imp 12325 12332
imp 456 12333
imp 414 12334
all 12335
= 7029 5
imp 12337 89
all 12338
imp 12339 89
imp 11361 765
imp 626 12341
all 12342
all 12343
imp 12344 89
all 12345
imp 12346 89
imp 12340 12347
imp 456 12348
imp 414 12349
all 12350
all 12351
spec 778 127 1997
spec 12352 112 12353
spec 12336 17 12354
spec 12321 1 12355
mp 414 12356 1997
mp 12244 12357 1997
= 2275 12245
imp 12359 89
all 12360
imp 12361 89
= 3636 3211
imp 12363 89
all 12364
imp 12365 89
imp 12263 12311
imp 12366 12367
= 6966 17
imp 12369 89
all 12370
imp 12371 89
imp 108 12325
imp 12372 12373
all 12374
spec 125 127 1997
spec 12375 3492 12376
spec 12368 1 12377
= 3492 3492
spec 12360 5 1997
refl 3492
law 12381
mp 12379 12380 12382
intro 12383
mp 12362 12378 12384
mp 12250 12385 1997
mp 12300 12358 12386
= 169 805
imp 12388 89
all 12389
imp 12390 89
imp 11024 395
imp 12391 12392
all 12393
all 12394
imp 12395 89
imp 1382 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
* 678 112
s 12405
= 677 12406
imp 12407 89
all 12408
imp 12409 89
* 1 12406
+ 12411 127
= 5 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12410 12417
imp 12418 89
= 7 511
imp 12420 89
all 12421
imp 12422 89
* 1 511
+ 12424 5
= 127 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12423 12430
imp 12431 89
= 112 12425
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12423 12437
imp 12438 89
imp 12432 12439
imp 12278 12440
all 12441
all 12442
imp 12443 89
imp 12419 12444
imp 12445 89
imp 12446 89
all 12447
imp 12304 546
imp 414 12449
all 12450
= 8 627
imp 12452 89
all 12453
imp 12454 89
imp 12455 612
imp 414 12456
all 12457
* 1143 127
s 12459
= 169 12460
imp 12461 89
all 12462
imp 12463 89
* 1 12460
+ 12465 17
= 5 12466
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 12464 12471
imp 12472 89
= 262 636
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 633 12478
imp 12479 89
imp 12480 650
imp 12391 12481
all 12482
all 12483
imp 12484 89
imp 12473 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 449 12490
imp 12458 12491
imp 608 12492
imp 449 498
imp 414 12494
all 12495
= 5 10407
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
imp 10405 12501
imp 12502 89
= 627 807
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 804 12508
imp 12509 89
= 112 807
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 804 12515
imp 12516 89
imp 12510 12517
imp 626 12518
all 12519
all 12520
imp 12521 89
imp 12503 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 494 12527
imp 12496 12528
imp 490 12529
all 12530
spec 666 1 1997
spec 665 5 12532
spec 12531 112 12533
spec 12493 17 12534
mp 410 12535 1997
mp 12451 12536 1997
= 12259 17
imp 12538 89
all 12539
imp 12540 89
= 113 3211
imp 12542 89
all 12543
imp 12544 89
= 128 6929
imp 12546 89
all 12547
imp 12548 89
+ 6929 1
= 12550 5
imp 12551 89
all 12552
imp 12553 89
imp 12554 750
imp 12549 12555
= 2275 17
imp 12557 89
all 12558
imp 12559 89
imp 108 12300
imp 12560 12561
all 12562
spec 125 17 1997
spec 12563 12245 12564
spec 12556 5 12565
+ 17 262
= 12567 12245
spec 12543 262 1997
spec 3483 262 3484
mp 12568 12569 12570
intro 12571
mp 12545 12566 12572
mp 12541 12573 1997
mp 117 12537 12574
= 169 838
imp 12576 89
all 12577
imp 12578 89
imp 11249 395
imp 12579 12580
all 12581
all 12582
imp 12583 89
imp 2137 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
spec 12590 1 1997
imp 847 12439
imp 12278 12594
all 12595
all 12596
imp 12597 89
imp 12419 12598
imp 12599 89
spec 12399 17 1997
mp 12419 1997 1997
= 780 805
imp 12603 89
all 12604
imp 12605 89
= 262 9646
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 9645 12611
imp 12612 89
= 127 9646
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 9645 12618
imp 12619 89
imp 12613 12620
imp 12606 12621
= 262 807
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 804 12627
imp 12628 89
imp 12510 12629
imp 12579 12630
all 12631
spec 12632 5 1997
spec 12622 1 12633
mp 12278 12634 1997
= 7 9306
imp 12636 89
all 12637
imp 12638 89
+ 9311 5
= 1998 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12639 12645
imp 12646 89
imp 12647 12613
imp 12606 12648
imp 11249 12510
imp 12579 12650
all 12651
spec 12652 5 1997
spec 12649 1 12653
mp 12278 12654 1997
mp 847 12655 1997
mp 12432 12635 12656
intro 12657
intro 12658
gen 12659
gen 12660
mp 12597 12602 12661
intro 12662
mp 12600 12601 12663
intro 12664
mp 12401 12593 12665
intro 12666
intro 12667
mp 12443 1997 1997
intro 12669
intro 12670
mp 12445 1997 12671
intro 12672
dne 12673
mp 12443 12668 12674
intro 12675
intro 12602
intro 12677
mp 12445 1997 12678
intro 12679
dne 12680
mp 12419 12676 12681
intro 12682
mp 12446 12683 1997
mp 12592 1997 12684
intro 12685
gen 12686
mp 12448 12575 12687
intro 12688
dne 12689
mp 12404 1997 12690
intro 12691
gen 12692
mp 12296 12387 12693
intro 12694
dne 12695
intro 12696
mp 12250 1997 1997
intro 12698
intro 12699
mp 12252 1997 12700
intro 12701
dne 12702
mp 12250 12697 12703
intro 12704
mp 12244 1997 1997
intro 12706
intro 12707
mp 12252 1997 12708
intro 12709
dne 12710
mp 12244 12705 12711
intro 12712
mp 12253 1997 1997
intro 12714
intro 12715
mp 12255 1997 12716
intro 12717
dne 12718
mp 12253 12713 12719
intro 12720
mp 414 1997 1997
intro 12722
intro 12723
mp 12255 1997 12724
intro 12725
dne 12726
mp 414 12721 12727
intro 12728
mp 12256 12729 1997
mp 12290 1997 12730
intro 12731
gen 12732
mp 12258 12274 12733
intro 12734
dne 12735
gen 12736
gen 12737
gen 12738
gen 12739
mp 831 12241 12740
intro 12741
= 169 127
imp 12743 89
all 12744
imp 12745 89
imp 814 12439
imp 12746 12747
all 12748
all 12749
imp 12750 89
all 12751
imp 12752 89
imp 449 12753
all 12754
= 25 17
imp 12756 89
all 12757
imp 12758 89
spec 12754 5 1997
spec 92 5 1997
mp 12759 12760 12761
intro 12762
= 169 676
imp 12764 89
all 12765
imp 12766 89
imp 12767 12747
all 12768
all 12769
imp 12770 89
all 12771
imp 12772 89
imp 553 12773
imp 12754 12774
all 12775
= 2 17
imp 12777 89
all 12778
imp 12779 89
= 169 0
imp 12781 89
all 12782
imp 12783 89
imp 12784 766
all 12785
all 12786
imp 12787 89
all 12788
imp 12789 89
imp 12780 12790
ind 12754
= 627 12425
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 12423 12797
imp 12798 89
= 0 388
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 377 12804
imp 12805 89
imp 12799 12806
imp 12784 12807
all 12808
all 12809
spec 12788 0 1997
= 169 17
imp 12812 89
all 12813
imp 12814 89
spec 181 5 1997
= 780 0
imp 12817 89
all 12818
imp 12819 89
= 780 5
imp 12821 89
all 12822
imp 12823 89
imp 97 12824
imp 12820 12825
= 677 17
imp 12827 89
all 12828
imp 12829 89
imp 108 11451
imp 12830 12831
all 12832
spec 125 6 1997
spec 12833 0 12834
spec 12826 5 12835
mp 12784 12836 1997
spec 97 5 1997
mp 12780 12837 12838
mp 12815 12816 12839
intro 12840
dne 12841
intro 12842
intro 12843
gen 12844
gen 12845
mp 12810 12811 12846
intro 12847
intro 12848
mp 12791 12792 12849
mp 449 1997 1997
= 169 678
imp 12852 89
all 12853
imp 12854 89
imp 847 650
imp 12855 12856
all 12857
all 12858
imp 12859 89
all 12860
imp 12861 89
imp 9653 89
all 12863
imp 814 89
all 12865
imp 12866 89
= 838 388
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 377 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
all 12877
spec 405 262 1997
spec 12878 127 12879
spec 12867 5 12880
= 169 1143
imp 12882 89
all 12883
imp 12884 89
imp 11024 12517
imp 12885 12886
all 12887
all 12888
imp 12889 89
all 12890
imp 12891 89
= 169 11259
imp 12893 89
all 12894
imp 12895 89
+ 11264 17
= 5 12897
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 12896 12902
imp 12903 89
imp 12629 12517
imp 798 12905
all 12906
all 12907
imp 12908 89
imp 12904 12909
imp 12910 89
imp 12911 89
all 12912
= 216 262
imp 12914 89
all 12915
imp 12916 89
= 59 627
imp 12918 89
all 12919
imp 12920 89
imp 12304 12921
imp 414 12922
all 12923
* 678 627
s 12925
= 169 12926
imp 12927 89
all 12928
imp 12929 89
* 1 12926
+ 12931 17
= 5 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 12930 12937
imp 12938 89
= 627 840
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
imp 837 12944
imp 12945 89
= 112 840
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 837 12951
imp 12952 89
imp 12946 12953
imp 12278 12954
all 12955
all 12956
imp 12957 89
imp 12939 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12304 12963
imp 12924 12964
imp 12917 12965
= 216 627
imp 12967 89
all 12968
imp 12969 89
= 59 634
imp 12971 89
all 12972
imp 12973 89
imp 449 12974
imp 414 12975
all 12976
= 5 11061
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
imp 11059 12982
imp 12983 89
= 634 11017
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 11015 12989
imp 12990 89
= 112 11017
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 11015 12996
imp 12997 89
imp 12991 12998
imp 626 12999
all 13000
all 13001
imp 13002 89
imp 12984 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 12455 13008
imp 12977 13009
imp 12970 13010
all 13011
= 805 636
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 633 13017
imp 13018 89
imp 13019 650
imp 626 13020
all 13021
all 13022
imp 13023 89
imp 622 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 449 13029
imp 615 13030
imp 608 13031
all 13032
all 13033
spec 666 5 1997
spec 13034 112 13035
spec 13012 17 13036
spec 12966 1 13037
mp 490 13038 1997
= 8 634
imp 13040 89
all 13041
imp 13042 89
imp 13043 12921
imp 414 13044
spec 13045 1 1997
mp 414 13046 1997
= 128 627
imp 13048 89
all 13049
imp 13050 89
= 25 262
imp 13052 89
all 13053
imp 13054 89
imp 12300 108
imp 13055 13056
spec 125 1 1997
spec 124 112 13058
spec 13057 262 13059
mp 494 13060 1997
mp 13051 13061 1997
mp 12455 13047 13062
intro 13063
intro 13064
gen 13065
mp 501 13039 13066
= 6966 127
imp 13068 89
all 13069
imp 13070 89
= 25 805
imp 13072 89
all 13073
imp 13074 89
imp 12340 108
imp 13075 13076
spec 124 627 13058
spec 13077 112 13078
= 7 9202
imp 13080 89
all 13081
imp 13082 89
+ 9207 5
= 805 13084
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 13083 13089
imp 13090 89
= 8 805
imp 13092 89
all 13093
imp 13094 89
imp 13091 13095
= 8 838
imp 13097 89
all 13098
imp 13099 89
imp 847 13100
all 13101
= 8 1998
imp 13103 89
all 13104
imp 13105 89
imp 12103 13106
all 13107
all 13108
spec 671 627 1997
spec 13109 262 13110
spec 13102 17 13111
spec 13096 1 13112
mp 9653 13113 1997
mp 13043 13079 13114
mp 13071 13115 1997
mp 494 13067 13116
= 169 873
imp 13118 89
all 13119
imp 13120 89
imp 11249 12953
imp 13121 13122
all 13123
all 13124
imp 13125 89
all 13126
imp 13127 89
spec 13126 1 1997
= 5 262
imp 13130 89
= 780 634
imp 13132 89
all 13133
imp 13134 89
= 627 12168
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
imp 12167 13140
imp 13141 89
= 127 12168
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 12167 13147
imp 13148 89
imp 13142 13149
imp 13135 13150
= 262 11017
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 11015 13156
imp 13157 89
imp 12991 13158
imp 12391 13159
all 13160
spec 13161 5 1997
spec 13151 1 13162
mp 798 13163 1997
= 7 11172
imp 13165 89
all 13166
imp 13167 89
+ 11177 5
= 1473 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 13168 13174
imp 13175 89
imp 13176 13142
imp 13135 13177
imp 11307 12991
imp 12391 13179
all 13180
spec 13181 5 1997
spec 13178 1 13182
mp 798 13183 1997
mp 11024 13184 1997
mp 12629 13164 13185
intro 13186
= 25 627
imp 13188 89
all 13189
imp 13190 89
imp 3982 89
imp 13192 12824
imp 121 13193
spec 210 5 1997
spec 13194 262 13195
= 780 6
imp 13197 89
all 13198
imp 13199 89
imp 13200 121
spec 437 5 1997
spec 13201 262 13202
mp 12885 13203 1997
mp 13191 13196 13204
mp 13131 13205 1997
mp 798 13187 13206
mp 12517 1997 13207
intro 13208
* 6 805
s 13210
= 169 13211
imp 13212 89
all 13213
imp 13214 89
* 1 13211
+ 13216 17
= 127 13217
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 13215 13222
imp 13223 89
subst 3954 5 262 1997 4021
* 1143 838
s 13226
= 7 13227
imp 13228 89
all 13229
imp 13230 89
* 1 13227
+ 13232 5
= 1998 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13231 13238
imp 13239 89
* 873 805
s 13241
= 7 13242
imp 13243 89
all 13244
imp 13245 89
* 1 13242
+ 13247 5
= 127 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13246 13253
imp 13254 89
= 677 13227
imp 13256 89
all 13257
imp 13258 89
+ 13232 127
= 1998 13260
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 13259 13265
imp 13266 89
* 873 1998
s 13268
= 1370 13269
imp 13270 89
all 13271
imp 13272 89
* 1 13269
+ 13274 262
= 1473 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13273 13280
imp 13281 89
= 7 13269
imp 13283 89
all 13284
imp 13285 89
+ 13274 5
= 1473 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13286 13292
imp 13293 89
imp 13294 8620
imp 13282 13295
* 951 1473
s 13297
= 169 13298
imp 13299 89
all 13300
imp 13301 89
* 1 13298
+ 13303 17
= 2298 13304
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
imp 13302 13309
imp 13310 89
= 7 13298
imp 13312 89
all 13313
imp 13314 89
+ 13303 5
= 2298 13316
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 13315 13321
imp 13322 89
imp 13323 104
imp 13311 13324
all 13325
* 249 2298
s 13327
= 169 13328
imp 13329 89
all 13330
imp 13331 89
* 1 13328
+ 13333 17
= 2468 13334
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 13332 13339
imp 13340 89
= 7 13328
imp 13342 89
all 13343
imp 13344 89
+ 13333 5
= 2468 13346
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 13345 13351
imp 13352 89
imp 13353 104
imp 13341 13354
all 13355
all 13356
= 2625 264
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 261 13362
imp 13363 89
= 2625 732
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 731 13369
imp 13370 89
imp 13371 104
imp 13364 13372
all 13373
all 13374
all 13375
spec 745 838 1997
spec 13376 805 13377
spec 13357 262 13378
spec 13326 112 13379
spec 13296 1 13380
mp 13267 13381 1997
mp 13240 13382 1997
subst 13255 112 1 13383 1997
intro 13384
* 6 1998
s 13386
= 169 13387
imp 13388 89
all 13389
imp 13390 89
* 1 13387
+ 13392 17
= 1473 13393
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 13391 13398
imp 13399 89
= 1 627
refl 262
law 13402
subst 13401 262 5 13225 13403
subst 13400 5 262 13404 1997
mp 13240 13385 13405
subst 13224 262 5 13225 13406
mp 12517 1997 13407
intro 13408
mp 13131 13209 13409
intro 13410
dne 13411
intro 13412
intro 13413
gen 13414
gen 13415
mp 12889 13129 13416
intro 13417
intro 13418
mp 12908 1997 1997
intro 13420
intro 13421
mp 12910 1997 13422
intro 13423
dne 13424
mp 12908 13419 13425
intro 13426
mp 12904 1997 1997
intro 13428
intro 13429
mp 12910 1997 13430
intro 13431
dne 13432
mp 12904 13427 13433
intro 13434
mp 12911 13435 1997
mp 13128 1997 13436
intro 13437
gen 13438
mp 12913 13117 13439
intro 13440
dne 13441
mp 12892 1997 13442
intro 13443
gen 13444
mp 12864 12881 13445
intro 13446
dne 13447
mp 12862 1997 13448
intro 13449
gen 13450
mp 12752 12851 13451
intro 13452
dne 13453
intro 13454
= 25 168
imp 13456 89
all 13457
imp 13458 89
imp 186 108
imp 13459 13460
spec 124 193 13058
spec 13461 17 13462
spec 102 1 1997
mp 102 13463 13464
mp 553 13465 1997
mp 449 13455 13466
intro 13467
intro 13468
gen 13469
mp 12776 12850 13470
mp 12755 12763 13471
intro 13472
intro 13473
intro 13474
gen 13475
gen 13476
gen 13477
gen 13478
mp 779 12742 13479
intro 13480
+ 585 5
= 13482 262
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
imp 731 13487
imp 13488 89
+ 585 17
= 13490 262
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 261 13495
imp 13496 89
= 780 11259
imp 13498 89
all 13499
imp 13500 89
* 11259 1
+ 13502 112
= 13503 627
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 13501 13508
imp 13509 89
+ 13502 5
= 13511 627
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 11263 13516
imp 13517 89
imp 13518 3982
imp 13510 13519
* 12926 1
+ 13521 17
= 13522 634
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 12930 13527
imp 13528 89
= 7 12926
imp 13530 89
all 13531
imp 13532 89
+ 13521 5
= 13534 634
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 13533 13539
imp 13540 89
imp 13541 104
imp 13529 13542
all 13543
= 702 805
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 701 13549
imp 13550 89
= 359 805
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 357 13556
imp 13557 89
imp 13558 104
imp 13551 13559
all 13560
all 13561
spec 721 127 1997
spec 13562 372 13563
spec 13544 5 13564
spec 13520 1 13565
imp 11272 13518
* 629 1
+ 13568 5
= 13569 634
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
imp 633 13574
imp 13575 89
imp 643 13576
all 13577
= 805 388
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
imp 377 13583
imp 13584 89
= 379 805
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 377 13590
imp 13591 89
imp 13585 13592
all 13593
all 13594
spec 726 127 1997
spec 13595 112 13596
spec 13578 17 13597
spec 13567 5 13598
mp 271 13599 1997
mp 13497 13566 13600
spec 13567 1 13598
mp 739 13602 1997
mp 13489 13601 13603
intro 13604
intro 13605
gen 13606
gen 13607
gen 13608
gen 13609
gen 13610
mp 746 13481 13611
intro 13612
mp 377 1997 1997
intro 13614
intro 13615
mp 394 1997 13616
intro 13617
dne 13618
mp 377 1997 13619
mp 392 1997 1997
intro 13621
intro 13622
mp 394 1997 13623
intro 13624
dne 13625
spec 13492 1 1997
* 257 5
+ 13628 17
= 13629 1
subst 8560 127 388 1997 8562
= 13629 42
= 585 263
spec 66 373 1997
spec 13633 1 13634
refl 379
law 13636
subst 13632 378 387 13635 13637
subst 13630 388 127 13631 13638
mp 380 13627 13639
intro 13640
mp 13494 1997 13641
intro 13642
gen 13643
mp 391 13626 13644
intro 13645
dne 13646
mp 383 13620 13647
intro 13648
intro 13649
gen 13650
gen 13651
gen 13652
gen 13653
mp 727 13613 13654
intro 13655
imp 688 89
all 13657
+ 683 17
= 684 13659
= 3729 3482
imp 13661 8556
= 2985 13
= 262 5
imp 13663 13664
all 13665
spec 46 112 1997
spec 13666 17 13667
spec 13662 683 13668
+ 8927 127
= 13670 1
* 678 1
+ 13672 112
+ 8927 112
= 13673 13674
imp 449 3982
imp 121 13676
spec 214 5 1997
spec 13677 1 13678
= 780 678
imp 13680 89
all 13681
imp 13682 89
= 677 1143
imp 13684 89
all 13685
imp 13686 89
+ 921 112
= 13688 627
+ 13672 127
= 13690 627
imp 13691 204
imp 13689 13692
imp 13687 13693
= 1370 873
imp 13695 89
all 13696
imp 13697 89
+ 1144 127
= 13699 634
* 1143 1
+ 13701 262
= 13702 634
imp 13703 204
imp 13700 13704
imp 13698 13705
all 13706
= 1734 951
imp 13708 89
all 13709
imp 13710 89
+ 2123 262
= 13712 805
* 873 1
+ 13714 17
= 13715 805
imp 13716 204
imp 13713 13717
imp 13711 13718
all 13719
all 13720
= 677 1174
imp 13722 89
all 13723
imp 13724 89
+ 1735 112
= 13726 838
* 951 1
+ 13728 17
= 13729 838
imp 13730 204
imp 13727 13731
imp 13725 13732
all 13733
all 13734
all 13735
= 684 1998
= 687 1998
imp 13738 204
imp 13737 13739
imp 682 13740
all 13741
all 13742
all 13743
all 13744
spec 696 262 1997
spec 13745 127 13746
spec 13736 17 13747
spec 13721 112 13748
spec 13707 1 13749
spec 13694 5 13750
mp 13683 13751 1997
mp 688 13752 1997
mp 685 13753 1997
mp 108 13679 13754
= 1370 1143
imp 13756 89
all 13757
imp 13758 89
= 13670 627
= 13673 627
imp 13761 449
imp 13760 13762
imp 13759 13763
= 1734 873
imp 13765 89
all 13766
imp 13767 89
+ 1144 262
= 13769 634
+ 13701 127
= 13771 634
imp 13772 204
imp 13770 13773
imp 13768 13774
all 13775
= 1695 951
imp 13777 89
all 13778
imp 13779 89
+ 2123 627
= 13781 805
imp 13782 13717
imp 13780 13783
all 13784
all 13785
spec 13736 112 13747
spec 13786 17 13787
spec 13776 5 13788
spec 13764 1 13789
mp 682 13790 1997
mp 685 13791 1997
mp 688 13792 1997
mp 204 13755 13793
subst 3954 5 1 13794 4021
subst 6033 1 5 13795 6037
refl 13659
law 13797
subst 13675 5 1 13796 13798
= 1 13688
refl 687
law 13801
subst 13800 687 262 1997 13802
subst 8558 687 13659 13799 13803
subst 13671 262 13659 13804 1997
mp 13660 13669 13805
mp 8501 1997 13806
intro 13807
gen 13808
mp 13658 1997 13809
intro 13810
dne 13811
mp 37 1997 13812
intro 13813
gen 13814
mp 705 1997 13815
intro 13816
dne 13817
intro 13818
mp 713 1997 1997
intro 13820
intro 13821
mp 715 1997 13822
intro 13823
dne 13824
mp 713 13819 13825
intro 13826
mp 357 1997 1997
intro 13828
intro 13829
mp 715 1997 13830
intro 13831
dne 13832
mp 357 13827 13833
intro 13834
mp 716 13835 1997
intro 13836
mp 706 1997 1997
intro 13838
intro 13839
mp 708 1997 13840
intro 13841
dne 13842
mp 706 13837 13843
intro 13844
mp 701 1997 1997
intro 13846
intro 13847
mp 708 1997 13848
intro 13849
dne 13850
mp 701 13845 13851
intro 13852
mp 709 13853 1997
intro 13854
intro 13855
gen 13856
gen 13857
gen 13858
gen 13859
mp 722 13656 13860
intro 13861
s 13670
+ 13863 1
= 13864 13670
imp 13865 89
all 13866
imp 13867 89
spec 181 684 1997
+ 13688 1
= 13870 13670
imp 13871 89
all 13872
imp 13873 89
= 13864 13688
imp 13875 89
all 13876
imp 13877 89
+ 9169 262
s 13879
+ 13880 1
* 1143 17
+ 13882 127
= 13881 13883
imp 13884 89
all 13885
imp 13886 89
+ 13883 1
= 13888 5
imp 13889 89
all 13890
imp 13891 89
= 13881 5
imp 13893 89
all 13894
imp 13895 89
imp 13892 13896
imp 13887 13897
+ 9686 627
s 13899
+ 13900 1
= 13901 17
imp 13902 89
all 13903
imp 13904 89
= 13901 5
imp 13906 89
all 13907
imp 13908 89
imp 108 13909
imp 13905 13910
all 13911
s 684
spec 125 13913 1997
spec 13912 687 13914
spec 13898 684 13915
+ 8927 678
+ 13917 1
= 13918 13688
imp 13919 89
all 13920
imp 13921 89
= 13864 13917
imp 13923 89
all 13924
imp 13925 89
+ 9169 1143
= 13881 13927
imp 13928 89
all 13929
imp 13930 89
+ 13927 1
= 13932 5
imp 13933 89
all 13934
imp 13935 89
imp 13936 13896
imp 13931 13937
+ 683 676
spec 13912 13939 13914
spec 13938 687 13940
+ 8927 676
+ 13942 1
= 13943 13917
imp 13944 89
all 13945
imp 13946 89
= 13864 13942
imp 13948 89
all 13949
imp 13950 89
+ 9169 678
= 13881 13952
imp 13953 89
all 13954
imp 13955 89
+ 13952 1
= 13957 5
imp 13958 89
all 13959
imp 13960 89
imp 13961 13896
imp 13956 13962
+ 683 249
spec 13912 13964 13914
spec 13963 13939 13965
= 13913 13964
= 13863 1
imp 13968 13896
spec 110 13913 1997
spec 13969 13964 13970
= 1 13942
addS 683 112
law 13973
refl 13964
law 13975
subst 13972 13964 13913 13974 13976
mp 13967 13971 13977
mp 13951 13966 13978
+ 8927 1
= 13980 8927
imp 13981 89
all 13982
imp 13983 89
+ 9169 1
= 13985 9169
imp 13986 89
all 13987
imp 13988 89
+ 9169 5
= 13957 13990
imp 13991 89
all 13992
imp 13993 89
imp 11461 13994
imp 13989 13995
+ 9686 1
= 13997 9686
imp 13998 89
all 13999
imp 14000 89
+ 9686 17
+ 14002 1
+ 9686 5
= 14003 14004
imp 14005 89
all 14006
imp 14007 89
imp 108 14008
imp 14001 14009
all 14010
+ 9736 1
= 14012 112
imp 14013 89
all 14014
imp 14015 89
+ 9736 17
+ 14017 1
= 14018 135
imp 14019 89
all 14020
imp 14021 89
imp 108 14022
imp 14016 14023
all 14024
all 14025
spec 144 683 1997
spec 14026 683 14027
spec 14011 249 14028
spec 13996 676 14029
spec 92 683 1997
mp 13984 14030 14031
mp 682 14032 1997
mp 13947 13979 14033
mp 13926 13941 14034
+ 921 1
= 14036 13688
imp 14037 89
all 14038
imp 14039 89
= 13918 921
imp 14041 89
all 14042
imp 14043 89
= 13932 13882
imp 14045 89
all 14046
imp 14047 89
+ 13882 1
= 14049 5
imp 14050 89
all 14051
imp 14052 89
imp 14053 13936
imp 14048 14054
+ 9686 873
+ 14056 1
= 14057 17
imp 14058 89
all 14059
imp 14060 89
= 14057 5
imp 14062 89
all 14063
imp 14064 89
imp 108 14065
imp 14061 14066
all 14067
spec 125 13939 1997
spec 14068 686 14069
spec 14055 687 14070
* 678 168
+ 14072 1
= 14073 921
imp 14074 89
all 14075
imp 14076 89
= 13918 14072
imp 14078 89
all 14079
imp 14080 89
* 1143 249
= 13932 14082
imp 14083 89
all 14084
imp 14085 89
+ 14082 1
= 14087 5
imp 14088 89
all 14089
imp 14090 89
imp 14091 13936
imp 14086 14092
* 676 6
spec 14068 14094 14069
spec 14093 686 14095
= 13939 14094
= 13917 1
imp 14098 13936
spec 110 13939 1997
spec 14099 14094 14100
= 1 14072
mulS 676 5
law 14103
refl 14094
law 14105
subst 14102 14094 13939 14104 14106
mp 14097 14101 14107
mp 14081 14096 14108
= 1370 678
imp 14110 89
all 14111
imp 14112 89
= 1734 1143
imp 14114 89
all 14115
imp 14116 89
= 14087 1144
imp 14118 89
all 14119
imp 14120 89
imp 12824 14121
imp 14117 14122
= 1695 873
imp 14124 89
all 14125
imp 14126 89
* 873 17
+ 14128 1
= 14129 2123
imp 14130 89
all 14131
imp 14132 89
imp 108 14133
imp 14127 14134
all 14135
= 2346 112
imp 14137 89
all 14138
imp 14139 89
* 951 17
+ 14141 1
= 14142 148
imp 14143 89
all 14144
imp 14145 89
imp 108 14146
imp 14140 14147
all 14148
all 14149
spec 157 676 1997
spec 14150 676 14151
spec 14136 6 14152
spec 14123 1 14153
spec 92 676 1997
mp 14113 14154 14155
mp 186 14156 1997
mp 14077 14109 14157
mp 14044 14071 14158
= 687 687
spec 14038 17 1997
mp 14160 14161 13802
intro 14162
mp 14040 14159 14163
mp 13922 14035 14164
mp 13878 13916 14165
= 687 684
= 13688 1
imp 14168 13892
spec 110 687 1997
spec 14169 684 14170
= 1 13670
refl 684
law 14173
subst 14172 684 262 1997 14174
subst 14168 262 684 14175 1997
mp 14167 14171 14176
mp 13874 14166 14177
mp 13868 13869 14178
intro 14179
imp 204 89
spec 674 1 1997
spec 673 5 14182
mp 14181 14183 1997
mp 186 14180 14184
intro 14185
dne 14186
intro 14187
intro 14188
intro 14189
gen 14190
gen 14191
gen 14192
gen 14193
gen 14194
gen 14195
mp 697 13862 14196
intro 14197
imp 6033 89
spec 210 1 1997
spec 209 5 14200
imp 457 449
spec 206 5 1997
spec 14202 1 14203
mp 200 14204 1997
mp 204 14201 14205
imp 3982 121
spec 110 5 1997
spec 14207 1 14208
subst 6033 1 5 1997 6037
mp 104 14209 14210
mp 108 1997 14211
intro 14212
mp 14199 14206 14213
intro 14214
gen 14215
gen 14216
mp 675 14198 14217
intro 14218
+ 5 387
= 14220 127
spec 13053 387 1997
* 5 257
+ 17 14223
= 14224 1
= 25 42
spec 15 5 1997
spec 14226 387 14227
subst 14225 388 127 13631 14228
mp 14221 14222 14229
intro 14230
mp 13055 1997 14231
intro 14232
gen 14233
mp 391 13626 14234
intro 14235
dne 14236
intro 14237
gen 14238
gen 14239
gen 14240
gen 14241
mp 672 14219 14242
intro 14243
= 7 127
imp 14245 89
all 14246
imp 14247 89
* 11780 1
* 11259 17
s 14250
= 14249 14251
imp 14252 89
all 14253
imp 14254 89
imp 14248 14255
all 14256
imp 14257 89
all 14258
imp 204 498
imp 414 14260
all 14261
* 6 627
s 14263
* 14264 1
* 9119 17
s 14266
= 14265 14267
imp 14268 89
all 14269
imp 14270 89
imp 553 14271
all 14272
imp 14273 89
all 14274
imp 14275 89
imp 14262 14276
imp 490 14277
spec 570 17 1997
spec 14278 5 14279
mp 608 14280 1997
mp 615 14281 1997
+ 11264 112
= 5 14283
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
imp 13501 14288
imp 14289 89
imp 814 12517
imp 798 14291
all 14292
all 14293
imp 14294 89
imp 14290 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
s 13628
* 256 262
+ 14302 17
* 14301 14303
+ 262 14304
= 14305 264
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
imp 261 14310
imp 14311 89
* 12926 112
s 14313
* 12925 634
+ 14315 127
* 14314 14316
+ 634 14317
= 14318 636
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 633 14323
imp 14324 89
imp 643 14325
imp 626 14326
all 14327
all 14328
imp 14329 89
imp 14312 14330
imp 14331 89
s 378
* 372 127
+ 14334 5
* 14333 14335
+ 127 14336
spec 14298 14337 1997
= 25 256
imp 14339 89
all 14340
imp 14341 89
imp 121 13200
spec 175 5 1997
spec 14343 372 14344
= 128 256
imp 14346 89
all 14347
imp 14348 89
= 25 127
imp 14350 89
all 14351
imp 14352 89
= 113 262
imp 14354 89
all 14355
imp 14356 89
imp 12300 121
imp 14357 14358
spec 3768 112 3769
spec 14359 372 14360
mp 14353 14361 1997
+ 10846 1
= 14363 256
imp 14364 89
all 14365
imp 14366 89
= 128 10846
imp 14368 89
all 14369
imp 14370 89
= 2275 10869
imp 14372 89
all 14373
imp 14374 89
+ 10869 1
= 14376 5
imp 14377 89
all 14378
imp 14379 89
imp 14380 12300
imp 14375 14381
= 3636 17
imp 14383 89
all 14384
imp 14385 89
imp 108 12311
imp 14386 14387
all 14388
spec 125 112 1997
spec 14389 3509 14390
spec 14382 372 14391
= 112 3509
imp 8620 12300
spec 110 112 1997
spec 14394 3509 14395
= 1 10846
spec 56 112 1997
refl 3509
law 14399
subst 14397 3509 112 14398 14400
mp 14393 14396 14401
mp 14371 14392 14402
= 128 127
imp 14404 89
all 14405
imp 14406 89
= 216 249
imp 14408 89
all 14409
imp 14410 89
= 216 676
imp 14412 89
all 14413
imp 14414 89
= 14376 683
imp 14416 89
all 14417
imp 14418 89
imp 12300 14419
imp 14415 14420
= 216 678
imp 14422 89
all 14423
imp 14424 89
+ 3507 1
= 14426 921
imp 14427 89
all 14428
imp 14429 89
imp 108 14430
imp 14425 14431
all 14432
= 14426 148
imp 14434 89
all 14435
imp 14436 89
imp 108 14437
imp 608 14438
all 14439
all 14440
spec 157 51 1997
spec 14441 168 14442
spec 14433 112 14443
spec 14421 112 14444
spec 329 17 1997
mp 14411 14445 14446
spec 92 112 1997
mp 14407 14447 14448
mp 14367 14403 14449
mp 14349 14362 14450
mp 14342 14345 14451
mp 261 1997 14452
* 1 14335
+ 14454 127
* 14455 373
+ 14456 5
= 14337 14457
spec 14307 14455 1997
s 585
* 14460 14303
+ 262 14461
* 1 14303
+ 14463 262
* 14464 257
+ 14465 17
= 14462 14466
s 13502
* 11258 627
+ 14469 5
* 14468 14470
+ 627 14471
* 1 14470
+ 14473 627
* 14474 11259
+ 14475 5
= 14472 14476
all 14477
s 13521
* 12925 17
+ 14480 5
* 14479 14481
+ 17 14482
* 1 14481
+ 14484 17
* 14485 12926
+ 14486 5
= 14483 14487
all 14488
all 14489
spec 583 372 1997
spec 14490 127 14491
spec 14478 5 14492
spec 14467 1 14493
mp 14458 14459 14494
intro 14495
mp 14309 14453 14496
intro 14497
mp 14312 1997 14498
= 13568 14317
imp 14500 89
all 14501
imp 14502 89
* 11055 1
= 14504 5
imp 14505 89
all 14506
imp 14507 89
+ 805 5
= 14509 11061
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 11059 14514
imp 14515 89
imp 14508 14516
imp 11068 14517
+ 14469 112
* 14251 14519
= 169 11074
imp 14521 89
all 14522
imp 14523 89
+ 11079 17
= 838 14525
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 14524 14530
imp 14531 89
* 11074 1
= 14533 5
imp 14534 89
all 14535
imp 14536 89
+ 838 5
= 14538 14525
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 14524 14543
imp 14544 89
imp 14537 14545
imp 14532 14546
all 14547
* 9306 1
= 14549 5
imp 14550 89
all 14551
imp 14552 89
+ 1998 5
= 14554 9312
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 9310 14559
imp 14560 89
imp 14553 14561
imp 9319 14562
all 14563
all 14564
= 1473 264
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 261 14570
imp 14571 89
+ 1473 5
= 14573 264
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 261 14578
imp 14579 89
imp 589 14580
imp 14572 14581
all 14582
all 14583
all 14584
spec 603 627 1997
spec 14585 262 14586
spec 14565 5 14587
spec 14548 1 14588
spec 14518 14520 14589
mp 643 14590 1997
= 13568 14314
imp 14592 89
all 14593
imp 14594 89
* 1143 634
s 14596
* 14597 127
s 14598
= 14504 14599
imp 14600 89
all 14601
imp 14602 89
* 14599 5
= 14504 14604
imp 14605 89
all 14606
imp 14607 89
imp 14603 14608
= 14533 17
imp 14610 89
all 14611
imp 14612 89
= 14533 69
imp 14614 89
all 14615
imp 14616 89
imp 14613 14617
all 14618
spec 434 11780 1997
spec 14619 14251 14620
spec 14609 14519 14621
= 7 627
imp 14623 89
all 14624
imp 14625 89
* 6 634
s 14627
* 14628 1
= 14629 14599
imp 14630 89
all 14631
imp 14632 89
imp 14626 14633
spec 14634 5 1997
mp 626 14635 1997
mp 14595 14622 14636
mp 14503 14591 14637
intro 14638
intro 14639
gen 14640
gen 14641
mp 14329 14499 14642
intro 14643
mp 14332 14338 14644
intro 14645
mp 14300 1997 14646
intro 14647
gen 14648
mp 14259 14282 14649
intro 14650
dne 14651
intro 14652
intro 14653
intro 14654
gen 14655
gen 14656
gen 14657
gen 14658
mp 667 14244 14659
intro 14660
mp 261 1997 1997
intro 14662
intro 14663
mp 270 1997 14664
intro 14665
dne 14666
mp 261 1997 14667
mp 268 1997 1997
intro 14669
intro 14670
mp 270 1997 14671
intro 14672
dne 14673
+ 627 17
= 14675 14283
imp 14676 89
all 14677
imp 14678 89
= 13502 17
imp 14680 89
all 14681
+ 12931 127
= 4608 14683
imp 14684 89
all 14685
imp 14686 89
* 8 11259
+ 14688 112
= 14675 14689
spec 14685 8 1997
* 18 12926
+ 14692 127
= 3482 14693
* 5 11259
+ 14695 112
= 1 634
refl 627
law 14698
subst 14697 627 14696 1997 14699
* 17 12926
+ 14701 127
+ 14702 1
= 14703 14693
* 12926 5
= 1 14705
refl 13502
law 14707
subst 14706 13502 17 1997 14708
subst 4749 17 13502 14709 5002
+ 14702 14705
= 14711 1
* 1 4047
* 5 4047
+ 7181 112
+ 14714 14715
+ 5 14716
+ 7167 14717
+ 14713 14718
+ 1 14719
= 1 14693
= 14693 1
+ 14714 7181
+ 5 14723
+ 7167 14724
+ 14713 14725
+ 1 14726
+ 14727 112
* 262 627
* 5 14729
* 17 14729
* 17 627
+ 14731 14732
+ 17 14733
+ 7178 14734
+ 14730 14735
+ 5 14736
+ 14737 127
= 14738 1
+ 14726 112
+ 1 14740
+ 14736 127
+ 5 14742
= 14743 8
= 14742 1
+ 14725 112
+ 14713 14746
+ 14735 127
+ 14730 14748
+ 14730 1
= 14749 14750
= 14748 1
+ 14724 112
+ 7167 14753
+ 14734 127
+ 7178 14755
= 14756 7191
= 14755 1
+ 14723 112
+ 5 14759
+ 14733 127
+ 17 14761
= 14762 25
+ 14733 1
+ 14732 1
+ 14731 14765
= 14764 14766
* 627 634
* 112 14768
+ 14769 5
+ 14770 1
+ 14769 8
= 14771 14772
all 14773
spec 23 14714 1997
spec 14774 7181 14775
spec 14767 112 14776
refl 14760
law 14778
subst 14763 14759 14716 14777 14779
+ 14734 1
+ 17 14764
= 14781 14782
= 159 7437
all 14784
spec 23 5 1997
spec 14785 14723 14786
spec 14783 112 14787
subst 14758 14760 14717 14780 14788
refl 14754
law 14790
subst 14757 14753 14717 14789 14791
+ 14735 1
+ 7178 14781
= 14793 14794
spec 7230 14724 7231
spec 14795 112 14796
subst 14752 14754 14718 14792 14797
refl 14747
law 14799
subst 14751 14746 14718 14798 14800
+ 14736 1
+ 14730 14793
= 14802 14803
* 17 14768
+ 14805 5
+ 14806 1
+ 14805 8
= 14807 14808
all 14809
spec 23 14713 1997
spec 14810 14725 14811
spec 14804 112 14812
subst 14745 14747 14719 14801 14813
refl 14741
law 14815
subst 14744 14740 14719 14814 14816
+ 14737 1
+ 5 14802
= 14818 14819
spec 23 1 1997
spec 22 14726 14821
spec 14820 112 14822
subst 14739 14741 14720 14817 14823
= 14693 3729
= 14692 1
+ 4047 262
+ 51 14827
* 13 14828
+ 14729 627
+ 51 14830
* 3467 14831
= 14832 1
+ 14713 7167
+ 1 14834
+ 14835 14724
+ 14730 7178
+ 5 14837
+ 14838 14734
= 14839 1
+ 14834 14724
+ 1 14841
+ 14837 14734
+ 5 14843
= 14844 8
+ 14837 1
+ 14730 7191
= 14846 14847
spec 14810 7167 14811
spec 14848 14724 14849
refl 14842
law 14851
subst 14845 14841 14726 14850 14852
+ 14838 1
+ 5 14846
= 14854 14855
spec 22 14834 14821
spec 14856 14724 14857
subst 14840 14842 14727 14853 14858
* 1 14828
* 5 14828
+ 14860 14861
* 5 14831
* 17 14831
+ 14863 14864
= 14865 1
+ 14835 14861
+ 14838 14864
= 14868 14854
= 14864 1
* 5 51
* 5 14827
+ 14871 14872
* 17 14830
+ 6044 14874
= 14875 1
+ 5 14872
+ 17 14874
= 14878 25
+ 14729 1
* 17 14880
+ 14731 70
= 14881 14882
spec 3449 4047 3450
spec 14883 262 14884
refl 14877
law 14886
subst 14879 14872 14723 14885 14887
+ 1 14874
= 14875 14889
spec 53 5 1997
refl 14873
law 14892
subst 14890 14871 5 14891 14893
subst 14876 14877 14724 14888 14894
* 17 216
+ 6044 70
= 14896 14897
spec 3449 51 3450
spec 14898 14827 14899
subst 14870 14873 14724 14895 14900
refl 14867
law 14902
subst 14869 14861 14724 14901 14903
+ 1 14864
= 14865 14905
= 14863 1
* 1 14827
+ 52 14908
* 5 14830
+ 14871 14910
= 14911 1
+ 1 14908
+ 5 14910
= 14914 8
* 5 14880
+ 14730 59
= 14916 14917
spec 74 1 1997
spec 73 4047 14919
spec 14918 262 14920
refl 14913
law 14922
subst 14915 14908 14834 14921 14923
+ 1 14910
= 14911 14925
spec 53 1 1997
refl 14909
law 14928
subst 14926 52 1 14927 14929
subst 14912 14913 14835 14924 14930
* 5 216
+ 14871 59
= 14932 14933
spec 73 51 14919
spec 14934 14827 14935
subst 14907 14909 14835 14931 14936
refl 14862
law 14938
subst 14906 14860 14835 14937 14939
subst 14866 14867 14836 14904 14940
* 3467 1
+ 59 70
= 14942 14943
spec 80 1 1997
spec 79 5 14945
spec 14944 14828 14946
subst 14833 14862 14836 14941 14947
subst 14833 14836 14727 14859 14948
* 13 11259
* 3467 12926
= 14951 14942
= 12926 1
+ 14827 51
+ 14830 51
= 14955 1
+ 4047 3915
+ 14729 216
+ 51 14880
= 14958 14959
+ 14768 8
+ 14768 1
+ 5 14962
= 14961 14963
all 14964
spec 34 4047 1997
spec 14965 51 14966
spec 14960 262 14967
+ 4047 2983
+ 14729 3913
= 14970 14880
refl 14969
law 14972
subst 14971 2983 3915 3921 14973
+ 14830 1
+ 14729 3636
= 14975 14976
+ 14768 5
+ 14978 1
= 14979 14961
all 14980
spec 23 4047 1997
spec 14981 262 14982
spec 14977 51 14983
subst 14956 14969 14957 14974 14984
subst 14956 14957 14828 14968 14985
s 14827
= 1 14955
+ 14827 0
s 14989
+ 14830 0
s 14991
= 14992 193
add0 14827
law 14994
refl 14990
law 14996
subst 14993 14989 14827 14995 14997
addS 14827 0
law 14999
subst 14956 14990 14987 14998 15000
refl 14954
law 15002
subst 14988 14954 14987 15001 15003
= 12926 193
= 12925 1
* 2982 262
* 3915 627
= 15008 1
+ 262 4047
spec 3919 4047 3920
+ 10869 4047
* 51 627
+ 15013 14729
+ 1 14729
= 15014 15015
spec 56 262 1997
refl 15012
law 15018
subst 15016 10869 262 15017 15019
* 3915 1
+ 55 2460
= 15021 15022
spec 3532 127 3533
spec 15023 262 15024
subst 15009 15012 15010 15020 15025
subst 15009 15010 14827 15011 15026
= 12925 7307
refl 11258
law 15029
subst 15028 676 2982 3007 15030
subst 15006 15007 14827 15027 15031
refl 11259
law 15033
subst 15005 11258 14827 15032 15034
subst 14953 14987 14954 15004 15035
subst 14953 14954 14828 14986 15036
refl 14950
law 15038
subst 14952 11259 14828 15037 15039
= 14692 12931
spec 14226 1 14227
refl 14688
law 15043
subst 15041 8 13 15042 15044
subst 14826 14950 14829 15040 15045
subst 14826 14829 14727 14949 15046
refl 14689
law 15048
subst 14825 14688 14727 15047 15049
subst 14722 14728 14720 14824 15050
subst 14721 14689 14720 15051 15049
+ 14717 14835
+ 14732 127
+ 14731 15054
+ 17 15055
+ 15056 14838
= 15057 1
+ 7167 14716
+ 14713 15059
+ 1 15060
+ 5 15061
+ 7178 15055
+ 14730 15063
+ 5 15064
+ 17 15065
= 15066 1
+ 5 15060
+ 1 15068
+ 17 15064
+ 5 15070
= 15071 8
= 15070 1
+ 5 15059
+ 14713 15074
+ 17 15063
+ 14730 15076
= 15077 14750
+ 17 7191
+ 7178 25
= 15079 15080
all 7439
spec 34 5 1997
spec 15082 7167 15083
spec 15081 14716 15084
refl 15075
law 15086
subst 15078 15074 14718 15085 15087
+ 17 14750
+ 14730 25
= 15089 15090
spec 15082 14713 15083
spec 15091 15059 15092
subst 15073 15075 14719 15088 15093
refl 15069
law 15095
subst 15072 15068 14719 15094 15096
spec 15082 1 15083
spec 32 15060 15098
subst 15067 15069 14720 15097 15099
+ 14716 14835
+ 5 15101
+ 15055 14838
+ 17 15103
= 15104 25
= 15103 1
+ 7167 14715
+ 14713 15107
+ 1 15108
+ 14714 15109
+ 7178 15054
+ 14730 15111
+ 5 15112
+ 14731 15113
= 15114 1
+ 14714 15108
+ 1 15116
+ 14731 15112
+ 5 15118
= 15119 8
= 15118 1
+ 14714 15107
+ 14713 15122
+ 14731 15111
+ 14730 15124
= 15125 14750
+ 14731 7191
+ 14731 1
+ 7178 15128
= 15127 15129
+ 14769 1
+ 5 15131
= 14772 15132
all 15133
spec 34 14714 1997
spec 15134 7167 15135
spec 15130 14715 15136
refl 15123
law 15138
subst 15126 15122 15059 15137 15139
+ 14731 14750
+ 14730 15128
= 15141 15142
spec 15134 14713 15135
spec 15143 15107 15144
subst 15121 15123 15060 15140 15145
refl 15117
law 15147
subst 15120 15116 15060 15146 15148
+ 14731 8
+ 5 15128
= 15150 15151
spec 15134 1 15135
spec 15152 15108 15153
subst 15115 15117 15061 15149 15154
+ 14715 14835
+ 14714 15156
+ 15054 14838
+ 14731 15158
= 15159 15128
= 15158 1
+ 7167 112
+ 14713 15162
+ 1 15163
+ 7181 15164
+ 7178 127
+ 14730 15166
+ 5 15167
+ 14732 15168
= 15169 1
+ 7181 15163
+ 1 15171
+ 14732 15167
+ 5 15173
= 15174 8
= 15173 1
+ 7181 15162
+ 14713 15177
+ 14732 15166
+ 14730 15179
= 15180 14750
+ 14732 7191
+ 7178 14765
= 15182 15183
* 112 634
+ 15185 8
+ 15185 1
+ 5 15187
= 15186 15188
all 15189
spec 34 7181 1997
spec 15190 7167 15191
spec 15184 112 15192
refl 15178
law 15194
subst 15181 15177 15107 15193 15195
+ 14732 14750
+ 14730 14765
= 15197 15198
spec 15190 14713 15191
spec 15199 15162 15200
subst 15176 15178 15108 15196 15201
refl 15172
law 15203
subst 15175 15171 15108 15202 15204
+ 14732 8
+ 5 14765
= 15206 15207
spec 15190 1 15191
spec 15208 15163 15209
subst 15170 15172 15109 15205 15210
+ 112 14835
+ 7181 15212
+ 127 14838
+ 14732 15214
= 15215 14765
= 15214 1
+ 112 14834
+ 1 15218
+ 127 14837
+ 5 15220
= 15221 8
= 15220 1
+ 112 7167
+ 14713 15224
+ 127 7178
+ 14730 15226
= 15227 14750
spec 3730 7167 3731
refl 15225
law 15230
subst 15228 15224 15162 15229 15231
+ 127 14750
+ 14730 128
= 15233 15234
spec 6959 14713 6960
spec 15235 7167 15236
subst 15223 15225 15163 15232 15237
refl 15219
law 15239
subst 15222 15218 15163 15238 15240
spec 6959 1 6960
spec 3474 14834 15242
subst 15217 15219 15164 15241 15243
refl 15213
law 15245
subst 15216 15212 15164 15244 15246
+ 15054 1
+ 14732 128
= 15248 15249
+ 15185 5
+ 15251 1
= 15252 15186
all 15253
spec 23 7181 1997
spec 15254 112 15255
spec 15250 14835 15256
subst 15161 15213 15165 15247 15257
subst 15161 15165 15109 15211 15258
refl 15157
law 15260
subst 15160 15156 15109 15259 15261
+ 15055 1
+ 14731 15248
= 15263 15264
spec 14774 14715 14775
spec 15265 14835 15266
subst 15106 15157 15110 15262 15267
subst 15106 15110 15061 15155 15268
refl 15102
law 15270
subst 15105 15101 15061 15269 15271
+ 15056 1
+ 17 15263
= 15273 15274
spec 14785 14716 14786
spec 15275 14835 15276
subst 15058 15102 15062 15272 15277
subst 15058 15062 14720 15100 15278
+ 14717 13502
+ 15056 14705
= 15281 15273
= 14705 1
* 14828 1
* 14831 5
= 15285 1
* 14827 1
+ 55 15287
* 14830 5
+ 217 15289
= 15290 1
+ 1 15287
+ 5 15289
= 15293 8
= 15289 1
* 4047 1
+ 15296 2460
* 14729 5
+ 15298 7158
= 15299 1
+ 14713 2460
+ 14730 7158
= 15302 14750
refl 15301
law 15304
subst 15303 2460 7167 7327 15305
+ 1 7158
= 15299 15307
= 15298 1
* 127 7167
* 262 7178
= 15311 1
* 3677 262
* 7181 1
* 5 2460
= 15314 15315
spec 86 1 1997
spec 85 127 15317
spec 15316 262 15318
* 2291 262
* 3720 627
= 15321 7307
refl 15320
law 15323
subst 15322 2291 3677 7289 15324
= 1 15321
* 3720 1
* 262 59
= 15327 15328
* 7158 1
* 627 59
= 15330 15331
all 15332
spec 86 127 1997
spec 15333 1 15334
spec 15329 262 15335
subst 15326 15320 15310 15336 15324
subst 15312 15320 15313 15325 15337
subst 15312 15313 14713 15319 15338
* 127 2460
* 262 7158
= 15341 2460
refl 15340
law 15343
subst 15342 2460 7167 7327 15344
* 14729 1
* 262 2616
= 15346 15347
spec 15333 262 15334
spec 15348 1 15349
subst 15309 15340 15310 15345 15350
subst 15309 15310 14713 15339 15351
refl 15297
law 15353
subst 15308 15296 14713 15352 15354
subst 15300 15301 14834 15306 15355
* 14830 1
+ 15346 2616
= 15357 15358
* 14978 1
* 14768 1
+ 15361 59
= 15360 15362
all 15363
spec 80 4047 1997
spec 15364 262 15365
spec 15359 1 15366
subst 15295 15297 14834 15356 15367
refl 15292
law 15369
subst 15294 15287 14834 15368 15370
+ 1 15289
= 15290 15372
spec 56 1 1997
refl 15288
law 15375
subst 15373 55 1 15374 15376
subst 15291 15292 14835 15371 15377
* 14831 1
+ 55 15357
= 15379 15380
spec 3532 14827 3533
spec 15381 1 15382
subst 15286 15288 14835 15378 15383
= 14705 64
subst 15385 11259 14828 15037 14708
subst 15283 15284 14835 15384 15386
refl 15280
law 15388
subst 15282 13502 14835 15387 15389
+ 1 14705
= 14711 15391
= 14702 1
= 14702 3729
= 14701 1
= 14701 70
refl 14695
law 15397
subst 15396 11259 14828 15037 15398
subst 15395 14861 14724 14901 15399
refl 14696
law 15401
subst 15394 14695 14724 15400 15402
subst 15393 14753 14717 14789 15403
+ 14696 13502
refl 15405
law 15406
subst 15392 14696 14717 15404 15407
subst 14712 15280 15053 15390 15408
subst 14712 15053 14720 15279 15409
subst 14712 14720 14689 15052 15410
subst 14704 13502 17 14710 15411
subst 14694 14696 627 14700 15412
mp 14690 14691 15413
intro 15414
mp 14687 1997 15415
intro 15416
gen 15417
mp 14682 1997 15418
intro 15419
dne 15420
mp 14679 1997 15421
intro 15422
gen 15423
mp 267 14674 15424
intro 15425
dne 15426
mp 594 14668 15427
intro 15428
intro 15429
intro 15430
gen 15431
gen 15432
gen 15433
gen 15434
gen 15435
mp 604 14661 15436
intro 15437
+ 1637 17
* 781 15439
+ 112 15440
= 15441 1
* 5 112
* 1 15443
* 1 3443
* 17 1591
* 1 15446
+ 17 3443
+ 5 15448
+ 15447 15449
+ 15445 15450
+ 15444 15451
+ 64 15452
* 5 15439
+ 15454 112
* 15455 676
+ 15456 17
= 1 15457
= 15457 1
+ 15447 15448
+ 15445 15460
+ 15444 15461
+ 64 15462
+ 15463 5
* 5 7168
* 5 3574
* 112 1590
* 5 15467
+ 112 3574
+ 15468 15469
+ 15466 15470
+ 15465 15471
+ 3422 15472
+ 15473 17
= 15474 1
+ 15462 5
+ 64 15476
+ 15472 17
+ 3422 15478
+ 3422 1
= 15479 15480
= 15478 1
+ 15461 5
+ 15444 15483
+ 15471 17
+ 15465 15485
+ 15465 1
= 15486 15487
= 15485 1
+ 15460 5
+ 15445 15490
+ 15470 17
+ 15466 15492
+ 15466 1
= 15493 15494
= 15492 1
+ 15448 5
+ 15447 15497
+ 15469 17
+ 15468 15499
+ 15468 1
= 15500 15501
= 15499 1
+ 5 3443
+ 17 15504
spec 3471 3443 3477
+ 3443 5
+ 17 15507
+ 3574 17
+ 112 15509
= 15510 113
spec 4062 5 4063
refl 15508
law 15513
subst 15511 15507 15504 15512 15514
+ 15469 1
+ 112 3576
= 15516 15517
spec 3495 3443 3496
spec 15518 5 15519
subst 15503 15508 15505 15515 15520
subst 15503 15505 15449 15506 15521
refl 15498
law 15523
subst 15502 15497 15449 15522 15524
+ 15470 1
+ 15468 15516
= 15526 15527
* 127 1872
* 17 15529
+ 15530 5
+ 15531 1
+ 15530 8
= 15532 15533
all 15534
spec 23 15447 1997
spec 15535 15448 15536
spec 15528 5 15537
subst 15496 15498 15450 15525 15538
refl 15491
law 15540
subst 15495 15490 15450 15539 15541
+ 15471 1
+ 15466 15526
= 15543 15544
* 17 4047
+ 15546 5
+ 15547 1
+ 15546 8
= 15548 15549
all 15550
spec 23 15445 1997
spec 15551 15460 15552
spec 15545 5 15553
subst 15489 15491 15451 15542 15554
refl 15484
law 15556
subst 15488 15483 15451 15555 15557
+ 15472 1
+ 15465 15543
= 15559 15560
* 17 7179
+ 15562 5
+ 15563 1
+ 15562 8
= 15564 15565
all 15566
spec 23 15444 1997
spec 15567 15461 15568
spec 15561 5 15569
subst 15482 15484 15452 15558 15570
refl 15477
law 15572
subst 15481 15476 15452 15571 15573
+ 15473 1
+ 3422 15559
= 15575 15576
+ 15507 1
+ 3443 8
= 15578 15579
all 15580
spec 23 64 1997
spec 15581 15462 15582
spec 15577 5 15583
subst 15475 15477 15453 15574 15584
= 15457 42
= 15456 1
+ 15445 17
+ 64 15588
* 15589 7014
+ 15466 112
+ 3422 15591
* 15592 2982
= 15593 1
+ 64 15444
+ 15595 15461
+ 3422 15465
+ 15597 1
+ 3422 15487
= 15598 15599
spec 15581 15444 15582
spec 15600 15461 15601
* 64 7014
* 15588 7014
+ 15603 15604
* 3422 2982
* 15591 2982
+ 15606 15607
= 15608 1
+ 15595 15604
+ 15597 15607
= 15611 15598
= 15607 1
+ 15445 15447
+ 15614 15448
+ 15466 15468
+ 15616 1
+ 15466 15501
= 15617 15618
spec 15551 15447 15552
spec 15619 15448 15620
* 15445 7014
* 17 7014
+ 15622 15623
* 15466 2982
* 112 2982
+ 15625 15626
= 15627 1
+ 15614 15623
+ 15616 15626
= 15630 15617
= 15626 1
+ 6044 3443
+ 6039 3574
= 15634 4061
refl 15633
law 15636
subst 15635 6044 17 6048 15637
* 112 216
+ 6039 423
= 15639 15640
spec 4122 51 4123
spec 15641 112 15642
subst 15632 15633 15448 15638 15643
refl 15629
law 15645
subst 15631 15623 15448 15644 15646
+ 1 15626
= 15627 15648
= 15625 1
* 15445 51
* 15445 112
+ 15651 15652
* 15466 51
* 15466 127
+ 15654 15655
= 15656 1
+ 15445 15652
+ 15466 15655
= 15659 15494
= 15655 1
* 3443 112
* 1 15662
* 3574 127
* 5 15664
= 15665 59
* 3574 1
* 112 2291
= 15667 15668
* 3631 1
* 127 59
= 15670 15671
all 15672
spec 86 17 1997
spec 15673 112 15674
spec 15669 112 15675
refl 15663
law 15677
subst 15666 15662 15446 15676 15678
* 15466 1
* 5 15667
= 15680 15681
spec 85 3443 15317
spec 15682 112 15683
subst 15661 15663 15447 15679 15684
refl 15658
law 15686
subst 15660 15652 15447 15685 15687
+ 1 15655
= 15656 15689
spec 53 15445 1997
refl 15653
law 15692
subst 15690 15651 15445 15691 15693
subst 15657 15658 15614 15688 15694
* 15466 216
+ 15654 15680
= 15696 15697
* 15546 8
* 15546 5
* 15546 1
+ 15700 15701
= 15699 15702
all 15703
spec 74 15445 1997
spec 15704 51 15705
spec 15698 112 15706
subst 15650 15653 15614 15695 15707
refl 15624
law 15709
subst 15649 15622 15614 15708 15710
subst 15628 15629 15615 15647 15711
* 15591 1
+ 15680 423
= 15713 15714
* 15547 1
+ 15701 59
= 15716 15717
all 15718
spec 80 15445 1997
spec 15719 17 15720
spec 15715 7014 15721
subst 15613 15624 15615 15712 15722
subst 15613 15615 15461 15621 15723
refl 15610
law 15725
subst 15612 15604 15461 15724 15726
+ 1 15607
= 15608 15728
= 15606 1
* 64 51
* 64 112
+ 15731 15732
* 3422 51
* 3422 127
+ 15734 15735
= 15736 1
+ 64 15732
+ 3422 15735
= 15739 15480
* 3422 1
* 5 70
= 15741 15742
spec 85 5 15317
spec 15743 112 15744
refl 15738
law 15746
subst 15740 15732 15444 15745 15747
+ 1 15735
= 15736 15749
spec 53 64 1997
refl 15733
law 15752
subst 15750 15731 64 15751 15753
subst 15737 15738 15595 15748 15754
* 3422 216
+ 15734 15741
= 15756 15757
* 3443 8
* 3443 5
* 3443 1
+ 15760 15761
= 15759 15762
all 15763
spec 74 64 1997
spec 15764 51 15765
spec 15758 112 15766
subst 15730 15733 15595 15755 15767
refl 15605
law 15769
subst 15729 15603 15595 15768 15770
subst 15609 15610 15596 15727 15771
* 15592 1
+ 15741 15713
= 15773 15774
* 15507 1
+ 15761 59
= 15776 15777
all 15778
spec 80 64 1997
spec 15779 15588 15780
spec 15775 7014 15781
subst 15594 15605 15596 15772 15782
subst 15594 15596 15463 15602 15783
* 15589 249
* 15592 676
= 15786 15773
refl 15785
law 15788
subst 15787 249 7014 7056 15789
* 1 676
= 15456 15791
= 15455 1
+ 64 15445
+ 15794 17
+ 3422 15466
+ 15796 1
+ 3422 15494
= 15797 15798
spec 15581 15445 15582
spec 15799 17 15800
= 15455 3482
= 15454 1
* 1 15504
* 5 25
+ 3422 59
= 15805 15806
spec 73 5 14919
spec 15807 3443 15808
= 15454 59
= 15439 1
= 15439 42
refl 573
law 15813
subst 15812 479 3443 4091 15814
subst 15811 15507 15504 15512 15815
refl 576
law 15817
subst 15810 573 15504 15816 15818
subst 15803 15804 15794 15809 15819
refl 577
law 15821
subst 15802 576 15794 15820 15822
subst 15793 15795 15589 15801 15823
refl 578
law 15825
subst 15792 577 15589 15824 15826
subst 15587 15785 15590 15790 15827
subst 15587 15590 15463 15784 15828
refl 579
law 15830
subst 15586 578 15463 15829 15831
subst 15459 15464 15453 15585 15832
subst 15458 579 15453 15833 15831
+ 15447 15504
+ 15445 15835
+ 15444 15836
+ 64 15837
+ 17 15838
+ 17 3574
+ 15468 15840
+ 15466 15841
+ 15465 15842
+ 3422 15843
+ 112 15844
= 15845 1
+ 17 15837
+ 64 15847
+ 112 15843
+ 3422 15849
= 15850 15480
= 15849 1
+ 17 15836
+ 15444 15853
+ 112 15842
+ 15465 15855
= 15856 15487
= 15855 1
+ 17 15835
+ 15445 15859
+ 112 15841
+ 15466 15861
= 15862 15494
= 15861 1
+ 15447 15505
+ 112 15840
+ 15468 15866
= 15867 15501
refl 15865
law 15869
subst 15868 15505 15449 15506 15870
+ 112 15501
+ 15468 113
= 15872 15873
spec 3475 15447 3476
spec 15874 15504 15875
subst 15864 15865 15450 15871 15876
refl 15860
law 15878
subst 15863 15859 15450 15877 15879
+ 112 15494
+ 15466 113
= 15881 15882
spec 3475 15445 3476
spec 15883 15835 15884
subst 15858 15860 15451 15880 15885
refl 15854
law 15887
subst 15857 15853 15451 15886 15888
+ 112 15487
+ 15465 113
= 15890 15891
spec 3475 15444 3476
spec 15892 15836 15893
subst 15852 15854 15452 15889 15894
refl 15848
law 15896
subst 15851 15847 15452 15895 15897
+ 112 15480
+ 3422 113
= 15899 15900
spec 3475 64 3476
spec 15901 15837 15902
subst 15846 15848 15453 15898 15903
= 15441 113
= 15440 1
+ 1 3537
+ 51 15907
* 15908 15504
+ 5 3663
+ 51 15910
* 15911 15840
= 15912 1
+ 15444 15614
+ 64 15914
+ 15504 15915
+ 15465 15616
+ 3422 15917
+ 15840 15918
= 15919 1
+ 15447 3443
+ 15445 15921
+ 15444 15922
+ 64 15923
+ 5 15924
+ 15468 3574
+ 15466 15926
+ 15465 15927
+ 3422 15928
+ 17 15929
= 15930 1
+ 5 15923
+ 64 15932
+ 17 15928
+ 3422 15934
= 15935 15480
= 15934 1
+ 5 15922
+ 15444 15938
+ 17 15927
+ 15465 15940
= 15941 15487
= 15940 1
+ 5 15921
+ 15445 15944
+ 17 15926
+ 15466 15946
= 15947 15494
+ 17 15501
+ 15468 25
= 15949 15950
spec 15082 15447 15083
spec 15951 3443 15952
refl 15945
law 15954
subst 15948 15944 15835 15953 15955
+ 17 15494
+ 15466 25
= 15957 15958
spec 15082 15445 15083
spec 15959 15921 15960
subst 15943 15945 15836 15956 15961
refl 15939
law 15963
subst 15942 15938 15836 15962 15964
+ 17 15487
+ 15465 25
= 15966 15967
spec 15082 15444 15083
spec 15968 15922 15969
subst 15937 15939 15837 15965 15970
refl 15933
law 15972
subst 15936 15932 15837 15971 15973
+ 17 15480
+ 3422 25
= 15975 15976
spec 15082 64 15083
spec 15977 15923 15978
subst 15931 15933 15838 15974 15979
+ 3443 15915
+ 5 15981
+ 3574 15918
+ 17 15983
= 15984 25
= 15983 1
+ 3443 15914
+ 64 15987
+ 3574 15917
+ 3422 15989
= 15990 15480
= 15989 1
+ 3443 15614
+ 15444 15993
+ 3574 15616
+ 15465 15995
= 15996 15487
= 15995 1
+ 3443 15447
+ 15445 15999
+ 3574 15468
+ 15466 16001
= 16002 15494
spec 4062 15447 4063
refl 16000
law 16005
subst 16003 15999 15921 16004 16006
+ 3574 15494
+ 15466 3576
= 16008 16009
spec 4052 15445 4053
spec 16010 15447 16011
subst 15998 16000 15922 16007 16012
refl 15994
law 16014
subst 15997 15993 15922 16013 16015
+ 3574 15487
+ 15465 3576
= 16017 16018
spec 4052 15444 4053
spec 16019 15614 16020
subst 15992 15994 15923 16016 16021
refl 15988
law 16023
subst 15991 15987 15923 16022 16024
+ 3574 15480
+ 3422 3576
= 16026 16027
spec 4052 64 4053
spec 16028 15914 16029
subst 15986 15988 15924 16025 16030
refl 15982
law 16032
subst 15985 15981 15924 16031 16033
+ 15840 1
+ 17 3576
= 16035 16036
spec 14785 3443 14786
spec 16037 15915 16038
subst 15920 15982 15925 16034 16039
subst 15920 15925 15838 15980 16040
* 51 15504
* 15907 15504
+ 16042 16043
* 51 15840
* 15910 15840
+ 16045 16046
= 16047 1
+ 15504 16043
+ 15840 16046
= 16050 16035
= 16046 1
+ 15444 15447
+ 15794 16053
+ 15465 15468
+ 15796 16055
= 16056 1
+ 15445 16053
+ 64 16058
+ 15466 16055
+ 3422 16060
= 16061 15480
+ 15466 15487
+ 15465 15494
= 16063 16064
+ 15546 1
+ 5 16066
= 15549 16067
all 16068
spec 34 15445 1997
spec 16069 15444 16070
spec 16065 15447 16071
refl 16059
law 16073
subst 16062 16058 15914 16072 16074
spec 15799 16053 15800
subst 16057 16059 15915 16075 16076
* 3537 15504
+ 15804 16078
* 5 15840
* 3663 15840
+ 16080 16081
= 16082 1
+ 15794 16078
+ 15796 16081
= 16085 15797
= 16081 1
* 3537 5
* 3537 3443
+ 16088 16089
* 3663 17
* 3663 3574
+ 16091 16092
= 16093 1
+ 15444 16089
+ 15465 16092
= 16096 15487
= 16092 1
* 112 3443
* 1 16099
* 127 3574
* 5 16101
= 16102 59
= 16101 1
* 479 112
* 1637 127
= 16106 3677
refl 16105
law 16108
subst 16107 479 3443 4091 16109
= 1 16106
* 1637 1
* 127 423
= 16112 16113
all 15329
spec 86 112 1997
spec 16115 17 16116
spec 16114 112 16117
subst 16111 16105 16099 16118 16109
subst 16104 16105 15662 16110 16119
subst 16104 15662 15446 15676 16120
refl 16100
law 16122
subst 16103 16099 15446 16121 16123
* 3663 1
* 5 2291
= 16125 16126
spec 85 112 15317
spec 16127 3443 16128
subst 16098 16100 15447 16124 16129
refl 16095
law 16131
subst 16097 16089 15447 16130 16132
+ 1 16092
= 16093 16134
= 16091 1
* 1 148
* 5 146
= 16138 59
spec 3678 5 3679
refl 16137
law 16141
subst 16139 148 15443 16140 16142
spec 16127 5 16128
subst 16136 16137 15444 16143 16144
refl 16090
law 16146
subst 16135 16088 15444 16145 16147
subst 16094 16095 16053 16133 16148
* 3663 25
+ 16091 16125
= 16150 16151
* 3694 8
* 3694 5
* 3694 1
+ 16154 16155
= 16153 16156
all 16157
spec 74 3537 1997
spec 16158 5 16159
spec 16152 3443 16160
subst 16087 16090 16053 16149 16161
refl 16084
law 16163
subst 16086 16078 16053 16162 16164
+ 1 16081
= 16082 16166
refl 16079
law 16168
subst 16167 15804 15794 15809 16169
subst 16083 16084 16054 16165 16170
* 15910 1
+ 59 16125
= 16172 16173
spec 79 3537 14945
spec 16174 15504 16175
subst 16052 16079 16054 16171 16176
subst 16052 16054 15915 16077 16177
refl 16049
law 16179
subst 16051 16043 15915 16178 16180
+ 1 16046
= 16047 16182
= 16045 1
* 51 3443
+ 217 16185
* 51 3574
+ 3507 16187
= 16188 1
+ 5 16185
+ 17 16187
= 16191 25
spec 56 3443 1997
refl 16190
law 16194
subst 16192 16185 3443 16193 16195
+ 1 16187
= 16188 16197
spec 56 5 1997
refl 16186
law 16200
subst 16198 217 5 16199 16201
subst 16189 16190 15504 16196 16202
* 51 25
+ 3507 55
= 16204 16205
* 51 8
+ 217 55
= 16207 16208
all 16209
spec 74 51 1997
spec 16210 5 16211
spec 16206 3443 16212
subst 16184 16186 15504 16203 16213
refl 16044
law 16215
subst 16183 16042 15504 16214 16216
subst 16048 16049 15916 16181 16217
* 15911 1
+ 55 16172
= 16219 16220
spec 3532 15907 3533
spec 16221 15504 16222
subst 15913 16044 15916 16218 16223
subst 15913 15916 15838 16041 16224
* 15908 573
* 15911 15439
= 16227 16219
refl 16226
law 16229
subst 16228 573 15504 15816 16230
* 1 15439
= 15440 16232
= 781 1
+ 15907 51
+ 15910 51
= 16236 1
+ 51 3537
+ 1 16238
+ 5 216
= 16240 5742
spec 34 1 1997
spec 33 51 16242
spec 16241 3537 16243
+ 3537 51
+ 1 16245
+ 3663 51
+ 5 16247
= 16248 8
+ 1 3663
= 3665 16250
spec 15 3537 1997
spec 16251 51 16252
refl 16246
law 16254
subst 16249 16245 16238 16253 16255
+ 15910 1
+ 5 3665
= 16257 16258
spec 22 3537 14821
spec 16259 51 16260
subst 16237 16246 16239 16256 16261
subst 16237 16239 15908 16244 16262
s 15907
= 1 16236
+ 15907 0
s 16266
+ 15910 0
s 16268
= 16269 193
add0 15907
law 16271
refl 16267
law 16273
subst 16270 16266 15907 16272 16274
addS 15907 0
law 16276
subst 16237 16267 16264 16275 16277
refl 16235
law 16279
subst 16265 16235 16264 16278 16280
= 781 193
= 683 1
* 7014 1
* 2982 5
= 16285 1
+ 55 423
+ 217 3631
= 16288 1
+ 1 423
+ 5 3631
= 16291 8
refl 16290
law 16293
subst 16292 423 3537 3680 16294
+ 1 3631
= 16288 16296
refl 16287
law 16298
subst 16297 55 1 15374 16299
subst 16289 16290 15907 16295 16300
* 2982 1
+ 55 2291
= 16302 16303
spec 3532 112 3533
spec 16304 1 16305
subst 16286 16287 15907 16301 16306
= 683 64
refl 358
law 16309
subst 16308 249 7014 7056 16310
subst 16283 16284 15907 16307 16311
refl 572
law 16313
subst 16282 358 15907 16312 16314
subst 16234 16264 16235 16281 16315
subst 16234 16235 15908 16263 16316
refl 574
law 16318
subst 16233 572 15908 16317 16319
subst 15906 16226 15909 16231 16320
subst 15906 15909 15838 16225 16321
refl 575
law 16323
subst 15905 574 15838 16322 16324
subst 15442 15839 15453 15904 16325
subst 15442 15453 579 15834 16326
gen 16327
gen 16328
gen 16329
gen 16330
mp 584 15438 16331
intro 16332
imp 553 14255
all 16334
imp 16335 89
all 16336
imp 16337 89
imp 204 16338
all 16339
spec 16339 1 1997
spec 92 1 1997
mp 92 16341 16342
intro 16343
imp 357 14255
all 16345
imp 16346 89
all 16347
imp 16348 89
imp 509 16349
imp 16339 16350
all 16351
= 7 0
imp 16353 89
all 16354
imp 16355 89
imp 16356 562
all 16357
imp 16358 89
all 16359
imp 16360 89
imp 97 16361
ind 16339
* 6 112
s 16364
* 16365 1
* 373 0
s 16367
= 16366 16368
imp 16369 89
all 16370
imp 16371 89
imp 16356 16372
all 16373
spec 16359 0 1997
spec 181 1 1997
imp 97 186
imp 12784 16377
= 780 17
imp 16379 89
all 16380
imp 16381 89
imp 108 12824
imp 16382 16383
all 16384
spec 125 193 1997
spec 16385 0 16386
spec 16378 1 16387
mp 16356 16388 1997
mp 97 16389 5079
mp 180 16376 16390
intro 16391
dne 16392
intro 16393
gen 16394
mp 16374 16375 16395
intro 16396
intro 16397
mp 16362 16363 16398
spec 13461 5 13462
mp 102 16400 13464
mp 509 16401 1997
mp 204 1997 16402
= 7 676
imp 16404 89
all 16405
imp 16406 89
* 12926 17
s 16408
= 14265 16409
imp 16410 89
all 16411
imp 16412 89
imp 16407 16413
all 16414
imp 16415 89
all 16416
imp 16417 89
* 514 5
= 16419 14468
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
all 16424
= 113 112
imp 16426 89
all 16427
imp 16428 89
* 629 5
= 16430 14479
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 14248 16437
imp 14407 16438
imp 12924 16439
imp 12917 16440
imp 12455 12974
imp 414 16442
all 16443
* 800 5
s 14504
= 16445 16446
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 509 16453
imp 13055 16454
imp 16444 16455
imp 12970 16456
all 16457
= 216 634
imp 16459 89
all 16460
imp 16461 89
= 59 805
imp 16463 89
all 16464
imp 16465 89
imp 494 16466
imp 414 16467
all 16468
* 833 5
* 10568 1
s 16471
= 16470 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 509 16479
imp 505 16480
imp 16469 16481
imp 16462 16482
all 16483
all 16484
spec 530 112 1997
spec 16485 17 16486
spec 16458 17 16487
spec 16441 5 16488
mp 490 16489 1997
mp 501 16490 1997
spec 92 17 1997
mp 16429 16491 16492
mp 855 16493 1997
= 7 678
imp 16495 89
all 16496
imp 16497 89
* 14597 17
s 16499
= 14629 16500
imp 16501 89
all 16502
imp 16503 89
imp 16498 16504
all 16505
imp 16506 89
all 16507
imp 16508 89
= 7 1143
imp 16510 89
all 16511
imp 16512 89
* 13211 1
* 13242 17
s 16515
= 16514 16516
imp 16517 89
all 16518
imp 16519 89
imp 16513 16520
all 16521
imp 16522 89
all 16523
imp 16524 89
* 127 16500
+ 16526 17
* 14597 16527
s 16528
= 14629 16529
imp 16530 89
all 16531
imp 16532 89
imp 16498 16533
all 16534
* 17 14468
+ 16536 1
spec 16523 16537 1997
* 833 1
= 16539 5
imp 16540 89
all 16541
imp 16542 89
s 14705
* 14314 16544
* 112 16544
+ 16546 5
* 12926 16547
s 16548
= 1 16529
* 14597 1
s 16551
* 127 16552
+ 16553 1
* 14597 16554
s 16555
* 14599 16552
= 16556 16557
* 13242 1
s 16559
* 5 16560
+ 16561 1
* 13242 16562
s 16563
* 13242 5
s 16565
* 16566 16560
= 16564 16567
all 16568
spec 541 12926 1997
spec 16569 112 16570
spec 16558 5 16571
refl 16549
law 16573
subst 16550 16549 16545 16572 16574
imp 8565 89
* 14599 16500
= 14629 16577
imp 16578 89
all 16579
imp 16580 89
* 13242 262
s 16582
= 16539 16583
imp 16584 89
all 16585
imp 16586 89
* 16583 5
= 16539 16588
imp 16589 89
all 16590
imp 16591 89
imp 16587 16592
= 14549 17
imp 16594 89
all 16595
imp 16596 89
= 14549 69
imp 16598 89
all 16599
imp 16600 89
imp 16597 16601
all 16602
* 193 627
s 16604
spec 434 16605 1997
spec 16603 14314 16606
spec 16593 16544 16607
= 7 262
imp 16609 89
all 16610
imp 16611 89
= 16514 16583
imp 16613 89
all 16614
imp 16615 89
imp 14626 16616
spec 16617 1 1997
spec 209 127 14200
spec 437 1 1997
spec 436 127 16620
mp 16498 16621 1997
mp 12304 16619 16622
mp 16576 16623 1997
mp 16612 16618 16624
mp 14633 16608 16625
mp 16581 1997 16626
intro 16627
* 13242 112
s 16629
* 16583 16630
= 16514 16631
imp 16632 89
all 16633
imp 16634 89
subst 6033 1 127 1997 6037
* 1143 805
s 16637
* 16638 1
= 16639 5
imp 16640 89
all 16641
imp 16642 89
* 16544 14314
= 1 16577
* 14599 1
* 1 14599
= 16646 16647
spec 66 14314 1997
spec 16648 16544 16649
refl 16545
law 16651
subst 16645 16545 16644 16650 16652
* 10519 1
= 16654 16500
imp 16655 89
all 16656
imp 16657 89
= 16639 16630
imp 16659 89
all 16660
imp 16661 89
* 16630 5
= 16639 16663
imp 16664 89
all 16665
imp 16666 89
imp 16662 16667
* 873 838
s 16669
* 16670 1
= 16671 17
imp 16672 89
all 16673
imp 16674 89
= 16671 69
imp 16676 89
all 16677
imp 16678 89
imp 16675 16679
all 16680
spec 434 10467 1997
spec 16681 16544 16682
spec 16668 14314 16683
* 10467 17
= 16685 16544
spec 16656 17 1997
mp 16686 16687 1997
intro 16688
mp 16658 16684 16689
subst 16643 16644 16545 16653 16690
subst 16635 127 1 16636 16691
mp 16581 1997 16692
intro 16693
mp 16576 16628 16694
intro 16695
dne 16696
subst 16543 16545 16549 16575 16697
intro 16698
gen 16699
mp 16535 16538 16700
intro 16701
mp 16525 1997 16702
intro 16703
gen 16704
mp 16422 1997 16705
intro 16706
dne 16707
mp 16509 1997 16708
intro 16709
gen 16710
mp 16425 16494 16711
intro 16712
dne 16713
mp 16418 1997 16714
intro 16715
gen 16716
mp 16337 16403 16717
intro 16718
dne 16719
intro 16720
intro 16721
gen 16722
mp 16352 16399 16723
mp 16340 16344 16724
intro 16725
intro 16726
gen 16727
gen 16728
mp 571 16333 16729
intro 16730
s 148
* 17 16732
+ 16733 5
* 112 16734
s 16735
= 16736 1
* 5 3060
* 1 16738
* 1 17
+ 16740 3422
+ 16739 16741
+ 51 16742
s 479
* 16744 16732
= 1 16745
= 16745 1
+ 51 3422
+ 51 16740
* 16748 16749
+ 51 3443
+ 51 15443
* 16751 16752
= 16753 1
+ 16739 3422
+ 16749 16755
* 5 15446
+ 16757 3443
+ 16752 16758
= 16759 1
+ 16740 16755
+ 51 16761
+ 15443 16758
+ 51 16763
= 16764 216
+ 16757 1
+ 15443 16766
+ 15443 1
+ 16757 16768
= 16767 16769
+ 7168 8
+ 7168 1
+ 5 16772
= 16771 16773
all 16774
spec 34 16740 1997
spec 16775 16739 16776
spec 16770 3422 16777
refl 16762
law 16779
subst 16765 16761 16742 16778 16780
+ 16752 1
+ 51 16768
= 16782 16783
spec 5744 16740 5745
spec 16784 16755 16785
subst 16760 16762 16743 16781 16786
* 51 16749
* 3422 16749
+ 16788 16789
* 51 16752
* 3443 16752
+ 16791 16792
= 16793 1
+ 16749 16789
+ 16752 16792
= 16796 16782
= 16792 1
+ 3422 16739
+ 1 3443
= 3571 16800
spec 15 3422 1997
spec 16801 16739 16802
* 3422 16740
+ 15734 16804
* 3443 51
* 3443 15443
+ 16806 16807
= 16808 1
+ 3422 16804
+ 3443 16807
= 16811 3571
= 16807 1
* 1 3060
* 5 16814
* 5 1591
* 17 16816
= 16817 1
* 64 3060
spec 15743 3060 15744
* 59 3060
* 69 1591
* 1 1591
= 16822 16823
= 70 16740
spec 66 5 1997
spec 16825 1 16826
refl 16821
law 16828
subst 16824 59 64 16827 16829
= 1 16822
* 148 1
* 112 59
= 16832 16833
all 16834
spec 86 5 1997
spec 16835 1 16836
spec 84 3060 16837
subst 16831 16821 16815 16838 16829
subst 16818 16821 16819 16830 16839
subst 16818 16819 16739 16820 16840
* 17 16740
* 5 16842
* 112 15443
* 17 16844
= 16845 70
= 16844 1
* 16740 17
* 15443 1
* 5 423
= 16849 16850
spec 85 17 15317
spec 16851 17 16852
* 70 17
* 148 112
= 16855 3537
spec 3599 1 3600
refl 16854
law 16858
subst 16856 70 16740 16857 16859
= 1 16855
spec 15673 1 15674
spec 16834 17 16862
subst 16861 16854 16842 16863 16859
subst 16847 16854 16848 16860 16864
subst 16847 16848 16814 16853 16865
refl 16843
law 16867
subst 16846 16842 16814 16866 16868
* 17 423
= 15761 16870
spec 16835 17 16836
spec 16871 16740 16872
subst 16813 16843 16815 16869 16873
subst 16813 16815 16739 16841 16874
refl 16810
law 16876
subst 16812 16804 16739 16875 16877
+ 1 16807
= 16808 16879
spec 53 3422 1997
refl 16805
law 16882
subst 16880 15734 3422 16881 16883
subst 16809 16810 16799 16878 16884
* 3443 216
+ 16806 15761
= 16886 16887
* 3574 8
* 3574 5
+ 16890 15667
= 16889 16891
all 16892
spec 74 3422 1997
spec 16893 51 16894
spec 16888 16740 16895
subst 16798 16805 16799 16885 16896
subst 16798 16799 16755 16803 16897
refl 16795
law 16899
subst 16797 16789 16755 16898 16900
+ 1 16792
= 16793 16902
= 16791 1
* 51 51
* 51 16740
+ 16905 16906
* 51 15443
+ 16905 16908
= 16909 1
+ 51 16906
+ 51 16908
= 16912 216
spec 56 16740 1997
refl 16911
law 16915
subst 16913 16906 16740 16914 16916
+ 1 16908
= 16909 16918
spec 56 51 1997
refl 16907
law 16921
subst 16919 16905 51 16920 16922
subst 16910 16911 16749 16917 16923
* 51 216
+ 16905 55
= 16925 16926
spec 16210 51 16211
spec 16927 16740 16928
subst 16904 16907 16749 16924 16929
refl 16790
law 16931
subst 16903 16788 16749 16930 16932
subst 16794 16795 16756 16901 16933
* 16751 1
+ 55 15761
= 16935 16936
spec 3532 3422 3533
spec 16937 16749 16938
subst 16754 16790 16756 16934 16939
subst 16754 16756 16743 16787 16940
* 16748 532
* 16751 16732
= 16943 16935
= 16732 1
+ 16740 51
+ 1 15443
= 16768 16947
spec 15 16740 1997
spec 16948 51 16949
s 16740
+ 15443 51
= 1 16952
= 16952 1
+ 16740 0
s 16955
+ 15443 0
s 16957
= 16958 193
add0 16740
law 16960
refl 16956
law 16962
subst 16959 16955 16740 16961 16963
addS 16740 0
law 16965
subst 16954 16956 16951 16964 16966
refl 16946
law 16968
subst 16953 16946 16951 16967 16969
= 16732 193
refl 532
law 16972
subst 16971 70 16740 16857 16973
subst 16945 16951 16946 16970 16974
subst 16945 16946 16749 16950 16975
refl 16942
law 16977
subst 16944 532 16749 16976 16978
* 1 16732
= 16745 16980
= 16744 1
+ 3422 51
spec 16801 51 16802
s 3422
+ 3443 51
= 1 16986
= 16986 1
+ 3422 0
s 16989
+ 3443 0
s 16991
= 16992 193
add0 3422
law 16994
refl 16990
law 16996
subst 16993 16989 3422 16995 16997
addS 3422 0
law 16999
subst 16988 16990 16985 16998 17000
refl 16983
law 17002
subst 16987 16983 16985 17001 17003
= 16744 193
refl 537
law 17006
subst 17005 69 3422 3601 17007
subst 16982 16985 16983 17004 17008
subst 16982 16983 16748 16984 17009
refl 538
law 17011
subst 16981 537 16748 17010 17012
subst 16747 16942 16750 16979 17013
subst 16747 16750 16743 16941 17014
subst 16746 538 16743 17015 17012
+ 16742 51
+ 15443 3443
+ 16757 17018
+ 17019 51
= 17020 1
+ 51 16741
+ 16739 17022
+ 16757 216
+ 51 16766
= 17024 17025
* 17 15467
+ 17027 8
+ 17027 1
+ 5 17029
= 17028 17030
all 17031
spec 34 16739 1997
spec 17032 51 17033
spec 17026 16741 17034
+ 16741 51
+ 16739 17036
+ 17018 51
+ 16757 17038
= 17039 16766
= 17038 1
+ 16740 16748
+ 15443 216
= 17043 16783
spec 16775 51 16776
spec 17044 3422 17045
+ 16740 16983
+ 15443 16986
= 17048 16768
refl 17047
law 17050
subst 17049 16983 16748 16984 17051
+ 17018 1
+ 15443 3571
= 17053 17054
+ 7168 5
+ 17056 1
= 17057 16771
all 17058
spec 23 16740 1997
spec 17059 3422 17060
spec 17055 51 17061
subst 17041 17047 17042 17052 17062
subst 17041 17042 17022 17046 17063
refl 17037
law 17065
subst 17040 17036 17022 17064 17066
+ 17019 1
+ 16757 17053
= 17068 17069
+ 17027 5
+ 17071 1
= 17072 17028
all 17073
spec 23 16739 1997
spec 17074 16741 17075
spec 17070 51 17076
subst 17021 17037 17023 17067 17077
subst 17021 17023 16743 17035 17078
s 16742
= 1 17020
+ 16742 0
s 17082
+ 17019 0
s 17084
= 17085 193
add0 16742
law 17087
refl 17083
law 17089
subst 17086 17082 16742 17088 17090
addS 16742 0
law 17092
subst 17021 17083 17080 17091 17093
refl 17017
law 17095
subst 17081 17017 17080 17094 17096
= 16736 193
= 16735 1
* 1 3422
+ 17100 5
+ 1 17101
* 17 17102
* 5 3443
+ 17104 17
+ 5 17105
* 112 17106
= 17107 1
* 17 17101
+ 70 17109
* 112 17105
+ 148 17111
= 17112 1
+ 16740 17109
+ 15443 17111
= 17115 16768
= 17111 1
* 17 17100
+ 17118 69
* 112 17104
+ 17120 479
= 17121 1
+ 16739 69
+ 16757 479
= 17124 16766
refl 17123
law 17126
subst 17125 69 3422 3601 17127
+ 1 479
= 17121 17129
= 17120 1
* 17 3422
* 1 17132
* 5 16099
= 17134 59
= 16099 1
* 3422 17
spec 16871 17 16872
* 69 17
= 16105 3537
refl 17139
law 17141
subst 17140 69 3422 3601 17142
= 1 16105
* 479 1
* 112 70
= 17145 17146
spec 15673 5 15674
spec 17147 17 17148
subst 17144 17139 17132 17149 17142
subst 17136 17139 17137 17143 17150
subst 17136 17137 16738 17138 17151
refl 17133
law 17153
subst 17135 17132 16738 17152 17154
* 16740 3422
spec 16851 3422 16852
* 70 3422
* 148 3443
= 17159 15445
refl 17158
law 17161
subst 17160 70 16740 16857 17162
= 1 17159
spec 16834 3422 16862
subst 17164 17158 17118 17165 17162
subst 17131 17158 17156 17163 17166
subst 17131 17156 17133 17157 17167
subst 17131 17133 16739 17155 17168
refl 17119
law 17170
subst 17130 17118 16739 17169 17171
subst 17122 17123 16755 17128 17172
+ 17104 1
* 112 17174
+ 17120 423
= 17175 17176
spec 4122 17100 4123
spec 17177 5 17178
subst 17117 17119 16755 17173 17179
refl 17114
law 17181
subst 17116 17109 16755 17180 17182
+ 1 17111
= 17112 17184
refl 17110
law 17186
subst 17185 70 16740 16857 17187
subst 17113 17114 16761 17183 17188
spec 4122 1 4123
spec 3448 17101 17190
subst 17108 17110 16761 17189 17191
subst 17108 16761 16742 16778 17192
= 16735 423
= 16734 1
+ 17101 1
+ 17105 5
= 17197 1
+ 17100 13
+ 17104 8
+ 5 17174
= 17200 17201
* 17 3574
+ 17203 8
+ 17203 1
+ 5 17205
= 17204 17206
all 17207
spec 34 17100 1997
spec 17208 1 17209
spec 17202 5 17210
+ 17100 8
+ 17104 18
= 17213 17174
refl 17212
law 17215
subst 17214 8 13 15042 17216
+ 17105 1
+ 17104 25
= 17218 17219
+ 17203 5
+ 17221 1
= 17222 17204
all 17223
spec 23 17100 1997
spec 17224 5 17225
spec 17220 1 17226
subst 17198 17212 17199 17217 17227
subst 17198 17199 17102 17211 17228
= 16734 13
= 16733 1
* 5 16749
* 17 16752
= 17233 1
+ 5 17100
spec 14226 17100 14227
* 5 16740
+ 14871 17237
* 17 15443
+ 6044 17239
= 17240 1
+ 5 17237
+ 17 17239
= 17243 25
= 17239 1
* 64 17
spec 15743 17 15744
* 59 17
* 69 112
= 17249 3537
refl 17248
law 17251
subst 17250 59 64 16827 17252
= 1 17249
spec 84 17 16837
subst 17254 17248 17237 17255 17252
subst 17245 17248 17246 17253 17256
subst 17245 17246 17100 17247 17257
refl 17242
law 17259
subst 17244 17237 17100 17258 17260
+ 1 17239
= 17240 17262
refl 17238
law 17264
subst 17263 14871 5 14891 17265
subst 17241 17242 17235 17261 17266
spec 14898 16740 14899
subst 17234 17238 17235 17267 17268
subst 17234 17235 17101 17236 17269
= 16733 70
refl 533
law 17272
subst 17271 532 16749 16976 17273
subst 17231 17232 17101 17270 17274
refl 534
law 17276
subst 17230 533 17101 17275 17277
subst 17195 17196 17102 17229 17278
refl 535
law 17280
subst 17194 534 17102 17279 17281
subst 17099 17103 16742 17193 17282
refl 536
law 17284
subst 17098 535 16742 17283 17285
subst 16737 17080 17017 17097 17286
subst 16737 17017 16743 17079 17287
subst 16737 16743 538 17016 17288
gen 17289
gen 17290
gen 17291
mp 542 16731 17292
intro 17293
* 9119 5
* 10467 1
s 17296
= 17295 17297
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
= 58 262
imp 17305 89
all 17306
spec 12923 193 1997
spec 329 1 1997
mp 329 17308 17309
imp 750 186
imp 12746 17311
spec 16385 17 16386
spec 17312 112 17313
+ 193 5
= 17315 17
spec 551 5 1997
+ 6 17
= 17318 1
+ 51 13
+ 168 5
= 1 17321
= 17321 1
+ 5131 5
= 17324 1
+ 51 18
= 17326 216
refl 5742
law 17328
subst 17327 8 13 15042 17329
+ 5131 1
+ 51 25
= 17331 17332
spec 5744 5 5745
spec 17333 1 17334
subst 17325 5742 17320 17330 17335
= 17321 13
= 168 1
+ 5 51
spec 14226 51 14227
= 1 5138
= 5138 1
+ 5 0
s 17343
+ 17 0
s 17345
= 17346 193
add0 5
law 17348
refl 17344
law 17350
subst 17347 17343 5 17349 17351
addS 5 0
law 17353
subst 17342 17344 6 17352 17354
refl 17339
law 17356
subst 17341 17339 6 17355 17357
subst 17338 17339 3528 17340 17358
refl 7
law 17360
subst 17337 6 3528 17359 17361
subst 17323 5741 17320 17336 17362
subst 17322 7 17320 17363 17361
+ 216 5
spec 5744 1 5745
spec 5743 5 17366
= 17318 42
= 6 1
+ 1 51
spec 15 1 1997
spec 14 51 17371
= 1 17339
= 17339 1
+ 1 0
s 17375
= 17344 193
add0 1
law 17378
refl 17376
law 17380
subst 17377 17375 1 17379 17381
addS 1 0
law 17383
subst 17374 17376 193 17382 17384
refl 17370
law 17386
subst 17373 17370 193 17385 17387
subst 17369 17370 216 17372 17388
refl 17315
law 17390
subst 17368 193 216 17389 17391
subst 17319 17365 17320 17367 17392
subst 17319 17320 7 17364 17393
subst 17319 7 17 1997 17394
mp 17316 17317 17395
intro 17396
mp 553 17314 17397
mp 3759 17398 1997
mp 14248 17310 17399
* 9202 5
s 16654
= 17401 17402
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
* 9119 1
* 9118 9118
* 9118 17411
s 17412
= 17410 17413
imp 17414 89
all 17415
= 216 9118
imp 17417 89
all 17418
imp 17419 89
spec 477 510 1997
= 216 683
imp 17422 89
all 17423
imp 17424 89
imp 414 17425
imp 14415 17426
spec 421 168 1997
spec 17427 262 17428
mp 14411 17429 14446
mp 12970 17430 1997
mp 17420 17421 17431
* 9257 5
s 16639
= 17433 17434
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
* 676 17
* 676 9201
* 17442 17443
+ 17444 5
* 9202 17445
= 17446 17402
imp 17447 89
all 17448
imp 17449 89
* 249 9118
* 2950 17451
+ 17452 1
spec 17439 17453 1997
* 9119 17453
* 10467 17452
s 17456
= 17455 17457
spec 17448 17452 1997
= 17446 1
* 9119 17452
+ 17461 17410
* 9202 17444
+ 17463 17401
= 17464 1
+ 17461 17413
* 9201 9201
* 9201 17467
s 17468
+ 17463 17469
= 17470 1
* 628 17452
s 17472
+ 17461 17473
* 11054 17444
s 17475
+ 17463 17476
= 17477 1
+ 9119 628
* 17479 17452
s 17480
+ 9202 11054
* 17482 17444
s 17483
* 1 17444
s 17485
= 17484 17486
= 1 10519
= 10519 1
+ 249 168
* 17490 627
s 17491
+ 676 249
* 17493 634
s 17494
= 17495 1
+ 9118 628
s 17497
= 1 17482
+ 9202 1
+ 9201 1
s 17501
= 17500 17502
spec 11 9118 1997
spec 17503 628 17504
refl 17479
law 17506
subst 17499 17479 17498 17505 17507
= 17495 193
* 17493 1
+ 686 358
= 17510 17511
+ 678 5
* 17513 1
+ 13672 59
= 17514 17515
all 17516
spec 80 249 1997
spec 17517 168 17518
spec 17512 627 17519
refl 17492
law 17521
subst 17509 17491 17497 17520 17522
subst 17496 17498 17479 17508 17523
* 1 634
s 17525
= 10519 17526
+ 249 17
s 17528
= 1 17493
addS 249 17
law 17531
refl 17490
law 17533
subst 17530 17490 17529 17532 17534
+ 676 112
= 1 17536
refl 17528
law 17538
subst 17537 17528 127 1997 17539
subst 4995 127 17528 17540 4997
subst 2981 17529 17490 17535 17541
refl 10467
law 17543
subst 17527 676 17490 17542 17544
subst 17489 17492 17479 17524 17545
subst 17488 10467 17479 17546 17544
refl 17481
law 17548
subst 17487 17479 10467 17547 17549
+ 17461 17472
s 17551
+ 17463 17475
s 17553
= 17554 193
= 1 17483
* 17482 1
* 9202 1
* 11054 1
+ 17558 17559
= 17557 17560
+ 9257 5
* 17562 1
* 9257 1
+ 17564 59
= 17563 17565
all 17566
spec 80 9119 1997
spec 17567 628 17568
spec 17561 17452 17569
refl 17480
law 17571
subst 17556 17480 17551 17570 17572
refl 17552
law 17574
subst 17555 17551 17480 17573 17575
addS 17461 17472
law 17577
subst 17478 17552 17481 17576 17578
subst 17478 17481 17457 17550 17579
+ 17463 193
= 17470 17581
= 1 17475
= 17475 1
* 168 2950
* 627 17451
* 17585 17586
* 634 17443
* 1 17588
= 17589 17468
* 249 17442
= 1 17591
= 17591 1
* 168 5
* 249 17594
* 249 17
* 676 17596
= 17597 686
refl 17595
law 17599
subst 17598 17594 627 1997 17600
+ 17104 15443
+ 3422 17602
+ 5 17603
= 1 17597
= 17597 1
+ 5 3422
* 7014 17607
* 2982 15448
= 17609 1
+ 17607 17602
+ 15448 1
+ 17 3571
= 17612 17613
spec 14785 3422 14786
spec 17614 17602 17615
* 51 17607
* 112 17607
+ 17617 17618
* 51 15448
* 127 15448
+ 17620 17621
= 17622 1
+ 17607 17618
+ 15448 17621
= 17625 17612
= 17621 1
+ 15443 17104
+ 1 7168
= 16772 17629
spec 15 15443 1997
spec 17630 17104 17631
* 112 3422
+ 148 17633
* 127 3443
+ 146 17635
= 17636 1
+ 15443 17633
+ 7168 17635
= 17639 16772
= 17635 1
* 5 479
* 17 1637
= 17643 70
refl 17642
law 17645
subst 17644 479 3443 4091 17646
* 15443 17
* 7168 1
* 17 2291
= 17649 17650
spec 16835 112 16836
spec 17651 17 17652
* 148 17
* 146 112
= 17655 3537
refl 17654
law 17657
subst 17656 148 15443 16140 17658
= 1 17655
* 146 1
* 127 70
= 17661 17662
spec 16115 5 16116
spec 17663 17 17664
subst 17660 17654 17633 17665 17658
subst 17641 17654 17648 17659 17666
subst 17641 17648 17642 17653 17667
subst 17641 17642 17104 17647 17668
refl 17638
law 17670
subst 17640 17633 17104 17669 17671
+ 1 17635
= 17636 17673
refl 17634
law 17675
subst 17674 148 15443 16140 17676
subst 17637 17638 17628 17672 17677
* 127 25
+ 146 2291
= 17679 17680
spec 3723 5 3724
spec 17681 3422 17682
subst 17627 17634 17628 17678 17683
subst 17627 17628 17602 17632 17684
refl 17624
law 17686
subst 17626 17618 17602 17685 17687
+ 1 17621
= 17622 17689
= 17620 1
* 51 3422
+ 217 17692
+ 3507 16185
= 17694 1
+ 5 17692
+ 17 16185
= 17697 25
spec 56 3422 1997
refl 17696
law 17700
subst 17698 17692 3422 17699 17701
+ 1 16185
= 17694 17703
refl 17693
law 17705
subst 17704 217 5 16199 17706
subst 17695 17696 17607 17702 17707
spec 16206 3422 16212
subst 17691 17693 17607 17708 17709
refl 17619
law 17711
subst 17690 17617 17607 17710 17712
subst 17623 17624 17611 17688 17713
spec 16304 17607 16305
subst 17610 17619 17611 17714 17715
subst 17610 17611 17604 17616 17716
* 7014 17594
* 2982 17596
= 17719 16302
= 17596 1
* 5131 5
* 7014 17
= 17723 1
+ 217 69
+ 3507 479
= 17726 1
+ 5 69
+ 17 479
= 17729 25
refl 17728
law 17731
subst 17730 69 3422 3601 17732
= 17726 17129
refl 17725
law 17735
subst 17734 217 5 16199 17736
subst 17727 17728 17607 17733 17737
= 16284 16287
spec 3532 17 3533
spec 17739 5 17740
subst 17724 17725 17607 17738 17741
= 17596 16740
= 249 1
= 1 5140
= 5140 1
= 7043 193
add0 17
law 17748
refl 17346
law 17750
subst 17747 17345 17 17749 17751
addS 17 0
law 17753
subst 17746 17346 168 17752 17754
refl 5138
law 17756
subst 17745 5138 168 17755 17757
subst 17744 5138 5131 5143 17758
refl 17594
law 17760
subst 17743 168 5131 17759 17761
subst 17721 17722 17607 17742 17762
refl 17718
law 17764
subst 17720 17594 17607 17763 17765
* 1 17596
= 17597 17767
subst 17768 249 7014 7056 17600
subst 17606 17718 17608 17766 17769
subst 17606 17608 17604 17717 17770
subst 17605 17595 17604 17771 17600
+ 5 15443
* 5131 17773
+ 17 7168
* 7014 17775
= 17776 1
+ 3422 17104
+ 17773 17778
+ 3443 17203
+ 17775 17780
= 17781 1
+ 15443 17778
+ 5 17783
+ 7168 17780
+ 17 17785
= 17786 25
= 17785 1
+ 3422 17628
+ 7168 17203
+ 3443 17790
= 17791 3571
refl 17789
law 17793
subst 17792 17628 17602 17632 17794
+ 7168 3571
+ 3443 16772
= 17796 17797
+ 7179 8
+ 5 7209
= 17799 17800
all 17801
spec 34 15443 1997
spec 17802 3422 17803
spec 17798 17104 17804
subst 17788 17789 17603 17795 17805
refl 17784
law 17807
subst 17787 17783 17603 17806 17808
+ 17775 1
+ 17 16772
= 17810 17811
spec 14785 15443 14786
spec 17812 17778 17813
subst 17782 17784 17604 17809 17814
* 51 17773
* 17 17773
+ 17816 17817
* 51 17775
* 112 17775
+ 17819 17820
= 17821 1
+ 17773 17817
+ 17775 17820
= 17824 17810
= 17820 1
+ 69 17239
* 112 7168
+ 479 17828
= 17829 1
+ 3422 17239
+ 3443 17828
= 17832 3571
= 17828 1
* 3422 112
spec 16871 112 16872
* 479 127
= 17837 3677
refl 17249
law 17839
subst 17838 69 3422 3601 17840
= 1 17837
spec 17147 112 17148
subst 17842 17249 17239 17843 17840
subst 17834 17249 17835 17841 17844
subst 17834 17835 17104 17836 17845
refl 17831
law 17847
subst 17833 17239 17104 17846 17848
+ 1 17828
= 17829 17850
refl 17827
law 17852
subst 17851 69 3422 3601 17853
subst 17830 17831 17778 17849 17854
* 112 25
+ 479 423
= 17856 17857
spec 4122 5 4123
spec 17858 15443 17859
subst 17826 17827 17778 17855 17860
refl 17823
law 17862
subst 17825 17817 17778 17861 17863
+ 1 17820
= 17821 17865
= 17819 1
+ 217 16908
* 51 7168
+ 3507 17869
= 17870 1
+ 5 16908
+ 17 17869
= 17873 25
spec 56 15443 1997
refl 17872
law 17876
subst 17874 16908 15443 17875 17877
+ 1 17869
= 17870 17879
refl 17868
law 17881
subst 17880 217 5 16199 17882
subst 17871 17872 17773 17878 17883
spec 16206 15443 16212
subst 17867 17868 17773 17884 17885
refl 17818
law 17887
subst 17866 17816 17773 17886 17888
subst 17822 17823 17779 17864 17889
spec 17739 17773 17740
subst 17777 17818 17779 17890 17891
subst 17777 17779 17604 17815 17892
* 5131 2950
* 7014 17442
= 17895 16284
= 17442 1
* 7014 5
* 2982 17
= 17899 1
+ 217 148
+ 3507 146
= 17902 1
+ 5 148
+ 17 146
= 17905 25
refl 17904
law 17907
subst 17906 148 15443 16140 17908
+ 1 146
= 17902 17910
refl 17901
law 17912
subst 17911 217 5 16199 17913
subst 17903 17904 17773 17909 17914
spec 16304 5 16305
subst 17900 17901 17773 17915 17916
= 17442 16740
refl 2950
law 17919
subst 17918 249 7014 7056 17920
subst 17897 17898 17773 17917 17921
refl 17894
law 17923
subst 17896 2950 17773 17922 17924
* 1 17442
= 17591 17926
refl 17585
law 17928
subst 17927 168 5131 17759 17929
subst 17593 17894 17774 17925 17930
subst 17593 17774 17604 17893 17931
subst 17593 17604 17595 17772 17932
subst 17593 17595 9118 17601 17933
subst 17592 17585 9118 17934 17929
* 9201 1
= 17936 17468
= 1 17588
= 17588 1
* 627 249
* 17940 9118
* 634 676
* 17942 9201
* 1 9201
= 17943 17944
= 7470 17525
spec 66 627 1997
spec 17946 249 17947
refl 17941
law 17949
subst 17945 17940 9118 17948 17950
= 1 17943
* 17942 1
* 634 686
= 17953 17954
* 805 5
* 17956 1
* 805 59
= 17957 17958
all 17959
spec 86 627 1997
spec 17960 249 17961
spec 17955 9118 17962
subst 17952 17941 17586 17963 17950
subst 17939 17941 17411 17951 17964
refl 17586
law 17966
subst 17938 17586 17411 17965 17967
refl 17412
law 17969
subst 17937 17411 17586 17968 17970
subst 17590 9118 17585 17935 17971
* 17442 1
* 11054 17973
* 17591 7470
= 17974 17975
* 11073 59
* 805 1
* 683 17978
= 17977 17979
all 17980
* 8927 59
* 921 70
= 17982 17983
all 17984
all 17985
spec 485 168 1997
spec 17986 627 17987
spec 17981 2950 17988
spec 17976 17451 17989
subst 17584 17587 17412 17972 17990
refl 17472
law 17992
subst 17583 17472 17412 17991 17993
refl 17466
law 17995
subst 17582 17412 17472 17994 17996
subst 17471 17474 17457 17580 17997
+ 17463 1
= 17464 17999
refl 17462
law 18001
subst 18000 17410 17413 1997 18002
subst 17465 17466 17457 17998 18003
+ 17444 1
* 9202 18005
+ 17463 17558
= 18006 18007
* 9257 8
+ 17433 17564
= 18009 18010
all 18011
spec 74 9119 1997
spec 18012 17452 18013
spec 18008 1 18014
subst 17460 17462 17457 18004 18015
mp 17458 17459 18016
intro 18017
mp 17450 17454 18018
intro 18019
mp 17441 1997 18020
intro 18021
gen 18022
mp 17416 17432 18023
intro 18024
dne 18025
mp 17409 1997 18026
intro 18027
gen 18028
mp 17307 17400 18029
intro 18030
dne 18031
mp 17304 1997 18032
intro 18033
gen 18034
mp 508 1997 18035
intro 18036
dne 18037
intro 18038
intro 18039
intro 18040
intro 18041
gen 18042
gen 18043
gen 18044
gen 18045
mp 531 17294 18046
intro 18047
* 1637 69
= 18049 1
* 112 83
* 112 69
* 127 18052
= 18053 1
* 112 15742
* 146 148
= 1 18056
spec 17663 70 17664
refl 481
law 18059
subst 18057 481 18055 18058 18060
= 18053 2291
= 18052 1
* 17 148
= 1 18064
= 18064 1
= 18064 70
refl 15742
law 18068
subst 18067 70 16740 16857 18069
subst 18066 17237 17100 17258 18070
subst 18065 15742 17100 18071 18069
* 17 64
= 17633 1
* 1 69
= 17642 59
refl 18075
law 18077
subst 18076 69 3422 3601 18078
* 16740 5
spec 16851 5 16852
* 70 5
= 17654 16740
refl 18082
law 18084
subst 18083 70 16740 16857 18085
= 1 17654
spec 16834 5 16862
subst 18087 18082 18073 18088 18085
subst 18074 18082 18080 18086 18089
subst 18074 18080 18075 18081 18090
subst 18074 18075 17100 18079 18091
= 18052 423
refl 83
law 18094
subst 18093 59 64 16827 18095
subst 18063 18073 17100 18092 18096
subst 18063 17100 15742 18072 18097
refl 18051
law 18099
subst 18062 83 15742 18098 18100
subst 18054 18055 481 18061 18101
spec 16114 59 16117
subst 18050 18051 481 18102 18103
gen 18104
gen 18105
gen 18106
gen 18107
mp 486 18048 18108
intro 18109
spec 468 1 1997
mp 414 18111 1997
* 168 1
* 17 3060
s 18114
= 18113 18115
imp 18116 89
all 18117
imp 18118 89
s 59
* 6 18120
= 18121 472
spec 18117 18120 1997
s 64
* 193 18124
* 1 1
* 1 18126
s 18127
= 18125 18128
subst 3954 5 193 1997 4021
* 6 5
s 18131
* 4994 18132
= 18133 1
+ 18126 18127
+ 18126 18135
+ 18126 18136
+ 1 18137
+ 1 18138
+ 1 18139
+ 51 18140
+ 51 18141
* 193 193
* 193 18143
s 18144
* 6 6
* 6 18146
s 18147
= 1 18148
= 18148 1
+ 18141 51
+ 470 471
+ 470 18152
+ 470 18153
+ 5 18154
+ 5 18155
+ 5 18156
+ 51 18157
+ 18158 51
= 18159 1
+ 18140 51
+ 51 18161
+ 18157 51
+ 51 18163
= 18164 216
= 18163 1
+ 51 18139
+ 1 18167
spec 16241 18139 16243
+ 18139 51
+ 1 18170
+ 18156 51
+ 5 18172
= 18173 8
= 18172 1
+ 51 18138
+ 1 18176
spec 16241 18138 16243
+ 18138 51
+ 1 18179
+ 18155 51
+ 5 18181
= 18182 8
= 18181 1
+ 51 18137
+ 1 18185
spec 16241 18137 16243
+ 18137 51
+ 1 18188
+ 18154 51
+ 5 18190
= 18191 8
= 18190 1
+ 51 18136
+ 18126 18194
+ 470 216
+ 470 1
+ 51 18197
= 18196 18198
+ 3060 8
+ 5 3440
= 18200 18201
all 18202
spec 34 18126 1997
spec 18203 51 18204
spec 18199 18136 18205
+ 18136 51
+ 18126 18207
+ 18153 51
+ 470 18209
= 18210 18197
= 18209 1
+ 51 18135
+ 18126 18213
spec 18199 18135 18205
+ 18135 51
+ 18126 18216
+ 18152 51
+ 470 18218
= 18219 18197
= 18218 1
+ 51 18127
+ 18126 18222
spec 18199 18127 18205
+ 18127 51
+ 18126 18225
+ 471 51
+ 470 18227
= 18228 18197
+ 471 1
+ 1 471
= 18230 18231
spec 15 18127 1997
spec 18232 51 18233
refl 18226
law 18235
subst 18229 18225 18222 18234 18236
+ 18152 1
+ 470 18230
= 18238 18239
+ 3060 5
+ 18241 1
= 18242 18200
all 18243
spec 23 18126 1997
spec 18244 18127 18245
spec 18240 51 18246
subst 18221 18226 18223 18237 18247
subst 18221 18223 18213 18224 18248
refl 18217
law 18250
subst 18220 18216 18213 18249 18251
+ 18153 1
+ 470 18238
= 18253 18254
spec 18244 18135 18245
spec 18255 51 18256
subst 18212 18217 18214 18252 18257
subst 18212 18214 18194 18215 18258
refl 18208
law 18260
subst 18211 18207 18194 18259 18261
+ 18154 1
+ 470 18253
= 18263 18264
spec 18244 18136 18245
spec 18265 51 18266
subst 18193 18208 18195 18262 18267
subst 18193 18195 18185 18206 18268
refl 18189
law 18270
subst 18192 18188 18185 18269 18271
+ 18155 1
+ 5 18263
= 18273 18274
spec 22 18137 14821
spec 18275 51 18276
subst 18184 18189 18186 18272 18277
subst 18184 18186 18176 18187 18278
refl 18180
law 18280
subst 18183 18179 18176 18279 18281
+ 18156 1
+ 5 18273
= 18283 18284
spec 22 18138 14821
spec 18285 51 18286
subst 18175 18180 18177 18282 18287
subst 18175 18177 18167 18178 18288
refl 18171
law 18290
subst 18174 18170 18167 18289 18291
+ 18157 1
+ 5 18283
= 18293 18294
spec 22 18139 14821
spec 18295 51 18296
subst 18166 18171 18168 18292 18297
subst 18166 18168 18141 18169 18298
refl 18162
law 18300
subst 18165 18161 18141 18299 18301
+ 18158 1
+ 51 18293
= 18303 18304
spec 5744 18140 5745
spec 18305 51 18306
subst 18160 18162 18142 18302 18307
s 18141
= 1 18159
+ 18141 0
s 18311
+ 18158 0
s 18313
= 18314 193
add0 18141
law 18316
refl 18312
law 18318
subst 18315 18311 18141 18317 18319
addS 18141 0
law 18321
subst 18160 18312 18309 18320 18322
refl 18151
law 18324
subst 18310 18151 18309 18323 18325
= 18148 193
= 18147 1
+ 1 18126
+ 1 18329
+ 51 18330
* 216 18331
+ 5 470
+ 5 18333
+ 51 18334
* 3528 18335
= 18336 1
+ 1 18136
+ 18331 18338
+ 5 18153
+ 18335 18340
= 18341 1
+ 18330 18338
+ 51 18343
+ 18334 18340
+ 51 18345
= 18346 216
= 18345 1
+ 18329 18338
+ 1 18349
+ 18333 18340
+ 5 18351
= 18352 8
= 18351 1
+ 18126 18338
+ 1 18355
+ 470 18340
+ 5 18357
= 18358 8
+ 470 8
+ 5 18197
= 18360 18361
spec 18203 1 18204
spec 18362 18136 18363
refl 18356
law 18365
subst 18359 18355 18138 18364 18366
+ 18333 1
= 18368 18361
spec 22 18126 14821
spec 18369 18338 18370
subst 18354 18356 18139 18367 18371
refl 18350
law 18373
subst 18353 18349 18139 18372 18374
+ 18334 1
+ 5 18368
= 18376 18377
spec 22 18329 14821
spec 18378 18338 18379
subst 18348 18350 18140 18375 18380
refl 18344
law 18382
subst 18347 18343 18140 18381 18383
+ 18335 1
+ 51 18376
= 18385 18386
spec 5744 18330 5745
spec 18387 18338 18388
subst 18342 18344 18141 18384 18389
* 51 18331
* 1 18331
+ 18391 18392
* 51 18335
* 5 18335
+ 18394 18395
= 18396 1
+ 18331 18392
+ 18335 18395
= 18399 18385
= 18395 1
* 1 18330
+ 52 18402
* 5 18334
+ 14871 18404
= 18405 1
+ 1 18402
+ 5 18404
= 18408 8
= 18404 1
* 1 18329
+ 18126 18411
* 5 18333
+ 470 18413
= 18414 18197
* 5 8
+ 470 59
= 18416 18417
spec 73 1 14919
spec 18418 18126 18419
refl 18412
law 18421
subst 18415 18411 18135 18420 18422
spec 18418 18329 18419
subst 18410 18412 18136 18423 18424
refl 18407
law 18426
subst 18409 18402 18136 18425 18427
+ 1 18404
= 18405 18429
refl 18403
law 18431
subst 18430 52 1 14927 18432
subst 18406 18407 18338 18428 18433
spec 14934 18330 14935
subst 18401 18403 18338 18434 18435
refl 18398
law 18437
subst 18400 18392 18338 18436 18438
+ 1 18395
= 18396 18440
= 18394 1
* 51 18330
+ 16905 18443
* 51 18334
+ 16905 18445
= 18446 1
+ 51 18443
+ 51 18445
= 18449 216
= 18445 1
* 51 18329
+ 55 18452
* 51 18333
+ 217 18454
= 18455 1
+ 1 18452
+ 5 18454
= 18458 8
= 18454 1
* 51 18126
+ 55 18461
* 51 470
+ 217 18463
= 18464 1
+ 1 18461
+ 5 18463
= 18467 8
spec 56 18126 1997
refl 18466
law 18470
subst 18468 18461 18126 18469 18471
+ 1 18463
= 18464 18473
refl 18462
law 18475
subst 18474 55 1 15374 18476
subst 18465 18466 18329 18472 18477
spec 16210 1 16211
spec 16209 18126 18479
subst 18460 18462 18329 18478 18480
refl 18457
law 18482
subst 18459 18452 18329 18481 18483
+ 1 18454
= 18455 18485
refl 18453
law 18487
subst 18486 55 1 15374 18488
subst 18456 18457 18330 18484 18489
spec 16209 18329 18479
subst 18451 18453 18330 18490 18491
refl 18448
law 18493
subst 18450 18443 18330 18492 18494
+ 1 18445
= 18446 18496
refl 18444
law 18498
subst 18497 16905 51 16920 18499
subst 18447 18448 18331 18495 18500
spec 16927 18330 16928
subst 18442 18444 18331 18501 18502
refl 18393
law 18504
subst 18441 18391 18331 18503 18505
subst 18397 18398 18339 18439 18506
spec 3532 1 3533
spec 3531 18331 18508
subst 18337 18393 18339 18507 18509
subst 18337 18339 18141 18390 18510
* 216 18143
* 3528 18146
= 18513 3529
= 18146 1
* 216 216
* 3528 3528
= 18517 1
+ 216 18329
spec 5743 18329 17366
* 1 216
+ 16925 18521
* 51 3528
* 5 3528
+ 18523 18524
= 18525 1
+ 216 18521
+ 3528 18524
= 18528 5741
= 18524 1
+ 52 18126
+ 14871 470
+ 1 470
= 18532 18533
refl 18531
law 18535
subst 18534 52 1 14927 18536
spec 14934 1 14935
subst 18530 18531 18329 18537 18538
refl 18527
law 18540
subst 18529 18521 18329 18539 18541
+ 1 18524
= 18525 18543
= 18523 1
+ 16905 217
= 18546 1
+ 51 55
+ 51 217
= 18549 216
refl 18548
law 18551
subst 18550 55 1 15374 18552
+ 1 217
= 18546 18554
refl 16926
law 18556
subst 18555 16905 51 16920 18557
subst 18547 18548 216 18553 18558
spec 16927 1 16928
subst 18545 16926 216 18559 18560
refl 18522
law 18562
subst 18544 16925 216 18561 18563
subst 18526 18527 18519 18542 18564
spec 3531 216 18508
subst 18518 18522 18519 18565 18566
subst 18518 18519 18331 18520 18567
* 216 193
* 3528 6
= 18570 3529
refl 18569
law 18572
subst 18571 193 216 17389 18573
* 1 6
= 18146 18575
refl 18143
law 18577
subst 18576 193 216 17389 18578
subst 18515 18569 18516 18574 18579
subst 18515 18516 18331 18568 18580
refl 18512
law 18582
subst 18514 18143 18331 18581 18583
* 1 18146
= 18147 18585
refl 18144
law 18587
subst 18586 193 216 17389 18588
subst 18328 18512 18332 18584 18589
subst 18328 18332 18141 18511 18590
refl 18145
law 18592
subst 18327 18144 18141 18591 18593
subst 18150 18309 18151 18326 18594
subst 18150 18151 18142 18308 18595
subst 18149 18145 18142 18596 18593
+ 51 216
+ 51 18329
* 18598 18599
+ 51 3528
+ 51 18333
* 18601 18602
= 18603 1
+ 1 18338
+ 51 18605
+ 18599 18606
+ 5 18340
+ 51 18608
+ 18602 18609
= 18610 1
+ 18329 18606
+ 51 18612
+ 18333 18609
+ 51 18614
= 18615 216
= 18614 1
+ 18126 18606
+ 1 18618
+ 470 18609
+ 5 18620
= 18621 8
= 18620 1
+ 18126 18605
+ 51 18624
+ 470 18608
+ 51 18626
= 18627 216
= 18626 1
spec 18362 18338 18363
subst 18629 18356 18139 18367 18630
refl 18625
law 18632
subst 18628 18624 18139 18631 18633
spec 18199 18605 18205
subst 18623 18625 18167 18634 18635
refl 18619
law 18637
subst 18622 18618 18167 18636 18638
spec 18369 18606 18370
subst 18617 18619 18168 18639 18640
subst 18617 18168 18141 18169 18641
refl 18613
law 18643
subst 18616 18612 18141 18642 18644
+ 18602 1
+ 51 18368
= 18646 18647
spec 5744 18329 5745
spec 18648 18606 18649
subst 18611 18613 18142 18645 18650
* 51 18599
* 216 18599
+ 18652 18653
* 51 18602
* 3528 18602
+ 18655 18656
= 18657 1
+ 18599 18653
+ 18602 18656
= 18660 18646
= 18656 1
+ 1 18135
+ 18599 18663
+ 5 18152
+ 18602 18665
= 18666 1
+ 18329 18663
+ 51 18668
+ 18333 18665
+ 51 18670
= 18671 216
= 18670 1
+ 18126 18663
+ 1 18674
+ 470 18665
+ 5 18676
= 18677 8
spec 18362 18135 18363
refl 18675
law 18680
subst 18678 18674 18338 18679 18681
spec 18369 18663 18370
subst 18673 18675 18605 18682 18683
refl 18669
law 18685
subst 18672 18668 18605 18684 18686
spec 18648 18663 18649
subst 18667 18669 18606 18687 18688
* 1 18599
+ 18652 18690
* 5 18602
+ 18655 18692
= 18693 1
+ 18599 18690
+ 18602 18692
= 18696 18646
= 18692 1
+ 52 18411
+ 14871 18413
= 18700 1
+ 1 18411
+ 5 18413
= 18703 8
refl 18702
law 18705
subst 18704 18411 18135 18420 18706
+ 1 18413
= 18700 18708
refl 18699
law 18710
subst 18709 52 1 14927 18711
subst 18701 18702 18663 18707 18712
spec 14934 18329 14935
subst 18698 18699 18663 18713 18714
refl 18695
law 18716
subst 18697 18690 18663 18715 18717
+ 1 18692
= 18693 18719
= 18655 1
+ 16905 18452
+ 16905 18454
= 18723 1
+ 51 18452
+ 51 18454
= 18726 216
refl 18725
law 18728
subst 18727 18452 18329 18481 18729
= 18723 18485
refl 18722
law 18732
subst 18731 16905 51 16920 18733
subst 18724 18725 18599 18730 18734
spec 16927 18329 16928
subst 18721 18722 18599 18735 18736
refl 18691
law 18738
subst 18720 18652 18599 18737 18739
subst 18694 18695 18664 18718 18740
spec 3531 18599 18508
subst 18662 18691 18664 18741 18742
subst 18662 18664 18606 18689 18743
refl 18659
law 18745
subst 18661 18653 18606 18744 18746
+ 1 18656
= 18657 18748
refl 18654
law 18750
subst 18749 18652 18599 18737 18751
subst 18658 18659 18607 18747 18752
* 18601 1
+ 55 3529
= 18754 18755
spec 3532 216 3533
spec 18756 18599 18757
subst 18604 18654 18607 18753 18758
subst 18604 18607 18142 18651 18759
* 193 1
s 18761
* 18598 18762
* 18601 18132
= 18764 18754
= 18132 1
+ 18329 51
+ 18333 51
= 18768 1
+ 51 18126
+ 1 18770
spec 16241 18126 16243
+ 18126 51
+ 1 18773
+ 470 51
+ 5 18775
= 18776 8
= 18197 18533
spec 15 18126 1997
spec 18778 51 18779
refl 18774
law 18781
subst 18777 18773 18770 18780 18782
spec 18369 51 18370
subst 18769 18774 18771 18783 18784
subst 18769 18771 18599 18772 18785
s 18329
= 1 18768
+ 18329 0
s 18789
+ 18333 0
s 18791
= 18792 193
add0 18329
law 18794
refl 18790
law 18796
subst 18793 18789 18329 18795 18797
addS 18329 0
law 18799
subst 18769 18790 18787 18798 18800
refl 18767
law 18802
subst 18788 18767 18787 18801 18803
= 18132 193
= 18131 1
* 216 1
* 3528 5
= 18808 1
+ 55 18126
+ 217 470
= 18811 18533
refl 18810
law 18813
subst 18812 55 1 15374 18814
spec 3531 1 18508
subst 18809 18810 18329 18815 18816
= 18131 64
refl 18761
law 18819
subst 18818 193 216 17389 18820
subst 18806 18807 18329 18817 18821
refl 18762
law 18823
subst 18805 18761 18329 18822 18824
subst 18766 18787 18767 18804 18825
subst 18766 18767 18599 18786 18826
refl 18763
law 18828
subst 18765 18762 18599 18827 18829
* 1 18132
= 18133 18831
s 193
= 4994 1
+ 216 51
+ 3528 51
= 18836 1
+ 51 17370
+ 51 17339
= 18839 216
refl 18838
law 18841
subst 18840 17370 216 17372 18842
spec 5743 51 17366
subst 18837 18838 18598 18843 18844
s 216
= 1 18836
+ 216 0
s 18848
+ 3528 0
s 18850
= 18851 193
add0 216
law 18853
refl 18849
law 18855
subst 18852 18848 216 18854 18856
addS 216 0
law 18858
subst 18837 18849 18846 18857 18859
refl 18835
law 18861
subst 18847 18835 18846 18860 18862
= 4994 193
refl 18833
law 18865
subst 18864 193 216 17389 18866
subst 18834 18846 18835 18863 18867
subst 18834 18835 18598 18845 18868
* 18833 18762
refl 18870
law 18871
subst 18832 18833 18598 18869 18872
subst 18134 18763 18600 18830 18873
subst 18134 18600 18142 18760 18874
subst 18134 18142 18145 18597 18875
subst 18129 193 5 18130 18876
mp 18122 18123 18877
intro 18878
mp 18119 1997 18879
intro 18880
gen 18881
mp 196 18112 18882
intro 18883
dne 18884
intro 18885
gen 18886
mp 478 18110 18887
intro 18888
spec 198 1 1997
= 0 1
imp 18891 89
imp 414 18892
spec 189 0 1997
spec 18893 1 18894
mp 414 18895 1997
subst 6033 1 0 1997 6037
mp 18891 18896 18897
intro 18898
mp 192 18890 18899
intro 18900
gen 18901
mp 469 18889 18902
intro 18903
= 8 249
imp 18905 89
all 18906
imp 18907 89
imp 18908 453
imp 414 18909
all 18910
imp 18911 457
imp 18912 89
imp 18913 89
imp 414 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
imp 465 18919
all 18920
= 8 0
imp 18922 89
all 18923
imp 18924 89
imp 18925 453
imp 414 18926
all 18927
imp 18928 200
imp 18929 89
imp 18930 89
imp 414 18931
imp 18932 89
imp 18933 89
all 18934
imp 18935 89
ind 465
= 59 168
imp 18938 89
all 18939
imp 18940 89
imp 18925 18941
imp 414 18942
all 18943
imp 102 89
imp 18944 18945
imp 18946 89
imp 18947 89
imp 329 18948
imp 18949 89
spec 18934 193 1997
mp 329 1997 17309
= 216 0
imp 18953 89
all 18954
imp 18955 89
spec 181 0 1997
imp 108 414
imp 410 18958
all 18959
spec 125 51 1997
spec 18960 1 18961
spec 18959 0 18962
mp 414 18963 1997
mp 18925 18964 1997
mp 18956 18957 18965
intro 18966
dne 18967
intro 18968
intro 18969
gen 18970
mp 18944 1997 18971
mp 102 18972 13464
intro 18973
mp 18947 18952 18974
intro 18975
mp 18950 18951 18976
intro 18977
mp 18936 18937 18978
= 8 676
imp 18980 89
all 18981
imp 18982 89
imp 18983 453
imp 414 18984
all 18985
imp 750 89
imp 18986 18987
imp 18988 89
imp 18989 89
imp 414 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
* 5 168
= 216 18996
imp 18997 89
all 18998
imp 18999 89
* 17 249
= 59 19001
imp 19002 89
all 19003
imp 19004 89
imp 18908 19005
imp 414 19006
all 19007
= 113 18996
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
imp 19008 19013
imp 19014 89
imp 19015 89
imp 19000 19016
imp 19017 89
spec 18993 18575 1997
= 216 168
imp 19020 89
all 19021
imp 19022 89
spec 421 1 1997
spec 420 6 19024
mp 414 19025 1997
spec 329 5 1997
mp 19023 19026 19027
mp 19000 1997 19028
= 1 168
imp 19030 89
= 70 112
imp 19032 89
all 19033
imp 19034 89
= 70 148
imp 19036 89
all 19037
imp 19038 89
imp 19035 19039
spec 434 1 1997
spec 433 5 19041
spec 19040 168 19042
imp 494 546
imp 414 19044
spec 19045 1 1997
mp 414 19046 1997
spec 436 17 16620
spec 209 168 14200
mp 18908 19049 1997
mp 19031 19050 1997
mp 357 19048 19051
mp 449 19047 19052
mp 453 19043 19053
mp 19005 1997 19054
intro 19055
= 64 18996
spec 19003 5 1997
= 16740 19001
subst 6033 1 168 1997 6037
* 1 249
= 358 19061
spec 66 168 1997
spec 19062 5 19063
subst 19059 168 1 19060 19064
mp 19057 19058 19065
intro 19066
mp 19005 1997 19067
intro 19068
mp 19031 19056 19069
intro 19070
dne 19071
intro 19072
intro 19073
gen 19074
mp 19008 1997 19075
= 8 18996
imp 19077 89
all 19078
imp 19079 89
spec 12563 1 12564
spec 3767 18575 19081
mp 121 19082 1997
spec 444 1 1997
spec 443 6 19084
mp 19023 19085 19027
mp 19080 19083 19086
mp 19012 19076 19087
intro 19088
mp 19015 19029 19089
intro 19090
mp 19018 19019 19091
intro 19092
intro 19093
mp 121 1997 1997
intro 19095
intro 19096
mp 458 1997 19097
intro 19098
dne 19099
mp 121 19094 19100
intro 19101
mp 456 1997 1997
intro 19103
intro 19104
mp 458 1997 19105
intro 19106
dne 19107
mp 456 19102 19108
intro 19109
mp 459 1997 1997
intro 19111
intro 19112
mp 461 1997 19113
intro 19114
dne 19115
mp 459 19110 19116
intro 19117
mp 461 1997 12724
intro 19119
dne 19120
mp 414 19118 19121
intro 19122
mp 462 19123 1997
mp 18995 1997 19124
intro 19125
gen 19126
mp 464 1997 19127
intro 19128
dne 19129
intro 19130
gen 19131
mp 18921 18979 19132
gen 19133
mp 467 18904 19134
intro 19135
+ 6044 1
= 19137 69
imp 19138 89
all 19139
imp 19140 89
= 25 6044
imp 19142 89
all 19143
imp 19144 89
= 113 6039
imp 19146 89
all 19147
imp 19148 89
+ 6039 1
= 19150 5
imp 19151 89
all 19152
imp 19153 89
imp 19154 121
imp 19149 19155
spec 3768 14871 3769
spec 19156 59 19157
= 5 14871
spec 14207 14871 14208
= 1 6044
refl 14871
law 19162
subst 19161 14871 5 14891 19163
mp 19159 19160 19164
mp 19145 19158 19165
= 19150 148
imp 19167 89
all 19168
imp 19169 89
imp 414 19170
imp 16429 19171
= 147 3631
imp 19173 89
all 19174
imp 19175 89
imp 108 19176
imp 14407 19177
all 19178
= 2275 112
imp 19180 89
all 19181
imp 19182 89
+ 6638 1
= 19184 148
imp 19185 89
all 19186
imp 19187 89
imp 108 19188
imp 19183 19189
all 19190
all 19191
spec 157 5 1997
spec 19192 5 19193
spec 19179 51 19194
spec 19172 1 19195
mp 12759 19196 12761
mp 414 19197 1997
mp 19141 19166 19198
intro 19199
gen 19200
gen 19201
mp 445 19136 19202
intro 19203
+ 5138 1
= 19205 17339
imp 19206 89
all 19207
imp 19208 89
= 3493 18
imp 19210 89
all 19211
imp 19212 89
imp 19213 3765
all 19214
spec 166 5 1997
spec 19215 1 19216
spec 164 51 19217
= 169 17339
imp 19219 89
all 19220
imp 19221 89
= 19205 168
imp 19223 89
all 19224
imp 19225 89
+ 5140 1
= 19227 249
imp 19228 89
all 19229
imp 19230 89
= 19227 5
imp 19232 89
all 19233
imp 19234 89
imp 12824 19235
imp 19231 19236
+ 2980 1
= 19238 17
imp 19239 89
all 19240
imp 19241 89
= 19238 5
imp 19243 89
all 19244
imp 19245 89
imp 108 19246
imp 19242 19247
all 19248
spec 125 17339 1997
spec 19249 6 19250
spec 19237 17370 19251
= 17339 6
imp 17342 19235
spec 110 17339 1997
spec 19254 6 19255
refl 6
law 19257
subst 19030 6 3528 17359 19258
subst 17342 3528 6 19259 17340
mp 19253 19256 19260
mp 19226 19252 19261
= 7 17339
imp 19263 89
all 19264
imp 19265 89
= 780 168
imp 19267 89
all 19268
imp 19269 89
imp 186 12824
imp 19270 19271
spec 12833 193 12834
spec 19272 17370 19273
mp 173 19274 1997
= 193 17370
imp 17369 186
spec 110 193 1997
spec 19277 17370 19278
subst 17373 17370 216 17372 17387
subst 17369 216 17370 19280 17389
mp 19276 19279 19281
mp 19266 19275 19282
mp 19222 19262 19283
mp 19209 19218 19284
intro 19285
gen 19286
gen 19287
mp 438 19204 19288
intro 19289
= 2291 479
imp 19291 89
all 19292
imp 19293 89
* 112 64
= 19295 69
spec 19292 64 1997
* 127 3422
= 19298 1
* 423 5
* 3631 17
= 19301 16740
refl 19300
law 19303
subst 19302 423 17 1997 19304
= 1 19301
spec 16115 1 16116
spec 15672 5 19307
subst 19306 19300 19295 19308 19304
subst 19299 19300 69 19305 19309
mp 19296 19297 19310
intro 19311
mp 19294 1997 19312
intro 19313
gen 19314
mp 426 1997 19315
intro 19316
dne 19317
intro 19318
gen 19319
gen 19320
gen 19321
mp 435 19290 19322
intro 19323
+ 16905 1
= 19325 69
imp 19326 89
all 19327
imp 19328 89
= 216 16905
imp 19330 89
all 19331
imp 19332 89
= 19325 5
imp 19334 89
all 19335
imp 19336 89
imp 19337 414
imp 19333 19338
spec 18960 16905 18961
spec 19339 59 19340
= 51 16905
= 51 1
imp 19343 414
spec 110 51 1997
spec 19344 16905 19345
= 1 16905
refl 16905
law 19348
subst 19347 16905 51 16920 19349
mp 19342 19346 19350
mp 19333 19341 19351
= 19325 148
imp 19353 89
all 19354
imp 19355 89
imp 414 19356
imp 608 19357
= 14426 3631
imp 19359 89
all 19360
imp 19361 89
imp 108 19362
imp 490 19363
all 19364
spec 14441 5 14442
spec 19365 51 19366
spec 19358 1 19367
mp 410 19368 1997
mp 414 19369 1997
mp 19329 19352 19370
intro 19371
intro 19372
gen 19373
gen 19374
mp 422 19324 19375
intro 19376
imp 386 89
all 19378
= 13482 17
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
imp 731 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
* 193 5
spec 370 19390 1997
spec 19389 17 19391
imp 739 89
all 19393
imp 19394 89
spec 19393 1 1997
imp 13489 739
* 511 1
+ 19398 5
= 19399 627
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
imp 12423 19404
imp 19405 89
imp 19406 12799
all 19407
= 379 634
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
imp 377 19413
imp 19414 89
= 634 388
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
imp 377 19420
imp 19421 89
imp 19415 19422
all 19423
all 19424
spec 399 112 1997
spec 19425 17 19426
spec 19408 5 19427
spec 19397 1 19428
mp 386 19429 1997
mp 395 19396 19430
intro 19431
mp 19395 1997 19432
intro 19433
gen 19434
mp 19379 19392 19435
intro 19436
dne 19437
gen 19438
gen 19439
gen 19440
mp 406 19377 19441
intro 19442
mp 385 1997 13616
intro 19444
dne 19445
mp 377 1997 19446
mp 383 1997 1997
intro 19448
intro 19449
mp 385 1997 19450
intro 19451
dne 19452
spec 266 1 1997
= 1 13629
subst 19455 379 127 1997 13637
subst 9609 379 388 13638 19456
mp 389 19454 19457
intro 19458
mp 268 1997 19459
intro 19460
gen 19461
mp 382 19453 19462
intro 19463
dne 19464
mp 392 19447 19465
intro 19466
intro 19467
gen 19468
gen 19469
gen 19470
gen 19471
mp 400 19443 19472
intro 19473
= 359 168
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
imp 357 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 369 19484
all 19485
= 7 168
imp 19487 89
all 19488
imp 19489 89
+ 18113 5
= 19491 0
imp 19492 89
all 19493
imp 19494 89
imp 19495 89
imp 19490 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
ind 369
+ 58 0
= 19503 0
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
imp 329 19508
imp 19509 89
spec 19499 0 1997
* 193 0
+ 19512 0
= 19513 0
spec 19505 0 1997
* 6 0
+ 19516 0
= 19517 1
mul0 193
law 19519
add0 19512
law 19521
subst 19518 19512 0 19520 19522
mp 19514 19515 19523
intro 19524
mp 19507 18952 19525
intro 19526
mp 19510 19511 19527
intro 19528
mp 19501 19502 19529
+ 686 5
= 19531 249
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
imp 16407 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
mp 363 1997 1997
intro 19542
intro 19543
mp 365 1997 19544
intro 19545
dne 19546
+ 13672 5
= 19548 676
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
imp 16498 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
= 6 249
imp 19559 89
+ 9389 1
= 19561 676
imp 19562 89
all 19563
imp 19564 89
+ 686 168
= 19566 249
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
imp 19565 19571
imp 19572 89
spec 19556 6 1997
imp 17338 89
= 251 5
imp 19576 89
all 19577
imp 19578 89
imp 19575 19579
imp 12824 19580
spec 210 6 1997
spec 19581 249 19582
mp 12767 19583 1997
mp 19560 19584 1997
mp 19565 1997 19585
+ 358 6
= 19587 168
spec 19568 1 1997
+ 683 168
= 19590 1
s 359
s 13659
= 19593 193
refl 19592
law 19595
subst 19594 359 17 1997 19596
addS 358 5
law 19598
subst 19591 19592 168 19597 19599
mp 19588 19589 19600
intro 19601
mp 19570 19586 19602
intro 19603
mp 19573 19574 19604
intro 19605
mp 19558 1997 19606
intro 19607
+ 686 0
= 19609 249
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 14415 19614
imp 19615 89
spec 19556 0 1997
spec 329 112 1997
mp 14415 1997 19618
* 249 193
+ 19620 0
= 19621 168
spec 19611 193 1997
+ 14094 0
= 19624 1
+ 358 249
= 13939 1
+ 64 1
+ 64 168
= 19628 19629
= 1 676
subst 19030 6 249 1997 19258
refl 249
law 19633
subst 19631 249 6 19632 19634
+ 58 6
refl 19636
law 19637
subst 19630 6 249 19635 19638
subst 19627 19587 168 19600 19639
mulS 249 1
law 19641
add0 19620
law 19643
subst 19625 19620 19626 19642 19644
subst 19625 19626 168 19640 19645
mp 19622 19623 19646
intro 19647
mp 19613 19619 19648
intro 19649
mp 19616 19617 19650
intro 19651
mp 19558 1997 19652
intro 19653
mp 19560 19608 19654
intro 19655
dne 19656
mp 19558 1997 19657
intro 19658
gen 19659
mp 362 19547 19660
intro 19661
dne 19662
intro 19663
mp 365 1997 13830
intro 19665
dne 19666
mp 357 19664 19667
mp 19541 1997 19668
intro 19669
gen 19670
mp 368 1997 19671
intro 19672
dne 19673
intro 19674
gen 19675
mp 19486 19530 19676
gen 19677
mp 371 19474 19678
intro 19679
s 232
s 19681
= 19682 224
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 222 19687
imp 19688 89
= 19682 241
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
imp 239 19694
imp 19695 89
= 19682 264
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
imp 261 19701
imp 19702 89
= 19682 279
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
imp 277 19708
imp 19709 89
= 19682 297
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
imp 295 19715
imp 19716 89
imp 19710 19717
imp 19703 19718
imp 334 19719
all 19720
all 19721
all 19722
imp 19696 89
imp 19723 19724
imp 19725 89
imp 19726 89
imp 19696 19727
imp 19728 89
imp 19729 89
imp 19689 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
spec 351 19682 1997
s 16905
= 216 19737
imp 19738 89
all 19739
imp 19740 89
* 1 19737
+ 19742 0
= 19682 19743
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
imp 19741 19748
imp 19749 89
* 232 51
s 19751
= 233 19752
imp 19753 89
all 19754
imp 19755 89
* 1 19752
+ 19757 51
= 19682 19758
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 19756 19763
imp 19764 89
* 249 51
s 19766
= 169 19767
imp 19768 89
all 19769
imp 19770 89
* 1 19767
+ 19772 17
= 19682 19773
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 19771 19778
imp 19779 89
* 250 51
s 19781
= 7 19782
imp 19783 89
all 19784
imp 19785 89
* 1 19782
+ 19787 5
= 19682 19788
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
imp 19786 19793
imp 19794 89
* 289 51
s 19796
= 288 19797
imp 19798 89
all 19799
imp 19800 89
* 1 19797
+ 19802 18
= 19682 19803
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 19801 19808
imp 19809 89
imp 19795 19810
imp 19780 19811
imp 334 19812
all 19813
all 19814
all 19815
imp 19765 89
imp 19816 19817
imp 19818 89
imp 19819 89
imp 19765 19820
imp 19821 89
imp 19822 89
imp 19750 19823
imp 19824 89
spec 19733 51 1997
= 3503 19737
spec 19739 51 1997
= 1 19737
= 19737 1
= 19737 193
refl 19737
law 19832
subst 19831 16905 51 16920 19833
subst 19830 232 3503 3554 19834
subst 19829 19737 3503 19835 19833
mp 19827 19828 19836
intro 19837
mp 19741 1997 19838
* 232 19737
+ 19840 0
= 19682 19841
spec 19745 232 1997
= 19682 1
+ 51 3503
+ 51 19845
= 1 19841
= 19841 1
+ 19846 0
add0 19846
law 19850
= 19841 17375
= 19840 1
* 3503 3503
= 19854 1
+ 3503 3503
+ 3503 1
= 19857 18598
spec 5744 51 5745
spec 19858 3503 19859
* 51 3503
+ 19861 19861
= 19862 1
+ 3503 19861
= 19864 19857
= 19861 1
+ 16905 16905
= 19867 1
+ 51 16905
= 19869 216
refl 19869
law 19871
subst 19870 16905 51 16920 19872
+ 1 16905
= 19867 19874
refl 19867
law 19876
subst 19875 16905 51 16920 19877
subst 19868 19869 3503 19873 19878
spec 16927 51 16928
subst 19866 19867 3503 19879 19880
refl 19864
law 19882
subst 19865 19861 3503 19881 19883
+ 1 19861
= 19862 19885
refl 19862
law 19887
subst 19886 19861 3503 19881 19888
subst 19863 19864 19856 19884 19889
spec 3527 3503 3534
subst 19855 19862 19856 19890 19891
subst 19855 19856 19846 19860 19892
* 3503 19737
= 19894 3525
refl 19894
law 19896
subst 19895 19737 3503 19835 19897
= 19840 19742
refl 19840
law 19900
subst 19899 232 3503 3554 19901
subst 19853 19894 19854 19898 19902
subst 19853 19854 19846 19893 19903
refl 19841
law 19905
subst 19852 19840 19846 19904 19906
subst 19848 19849 19846 19851 19907
subst 19847 19841 19846 19908 19906
+ 19845 51
= 19910 1
+ 3503 51
+ 51 19912
= 19913 216
spec 19858 51 19859
refl 19913
law 19916
subst 19914 19912 19845 19915 19917
+ 19845 1
+ 51 19857
= 19919 19920
spec 5744 3503 5745
spec 19921 51 19922
subst 19911 19913 19846 19918 19923
s 19845
= 1 19910
+ 19845 0
s 19927
= 19928 193
add0 19845
law 19930
refl 19928
law 19932
subst 19929 19927 19845 19931 19933
addS 19845 0
law 19935
subst 19911 19928 19925 19934 19936
refl 19910
law 19938
subst 19926 19910 19925 19937 19939
= 19682 193
= 19681 1
s 3503
= 1 19912
= 19912 1
+ 3503 0
s 19946
= 19947 193
add0 3503
law 19949
refl 19947
law 19951
subst 19948 19946 3503 19950 19952
addS 3503 0
law 19954
subst 19945 19947 19943 19953 19955
refl 19912
law 19957
subst 19944 19912 19943 19956 19958
= 19681 193
refl 19681
law 19961
subst 19960 232 3503 3554 19962
subst 19942 19943 19912 19959 19963
subst 19942 19912 19845 19915 19964
refl 19682
law 19966
subst 19941 19681 19845 19965 19967
subst 19844 19925 19910 19940 19968
subst 19844 19910 19846 19924 19969
subst 19844 19846 19841 19909 19970
mp 19842 19843 19971
intro 19972
mp 19747 19839 19973
intro 19974
mp 19750 1997 19975
+ 232 51
= 19977 19752
spec 19754 51 1997
= 19977 1
= 1 19752
= 19752 1
= 19752 193
= 19751 1
* 3503 51
= 19985 1
spec 3527 51 3534
subst 19986 19867 3503 19879 19987
= 19751 52
refl 19751
law 19990
subst 19989 232 3503 3554 19991
subst 19984 19985 3503 19988 19992
refl 19752
law 19994
subst 19983 19751 3503 19993 19995
subst 19982 19943 19912 19959 19996
subst 19982 19912 19845 19915 19997
subst 19981 19752 19845 19998 19995
= 19977 17370
refl 19977
law 20001
subst 20000 232 3503 3554 20002
subst 19980 19912 19845 19915 20003
subst 19980 19845 19752 19999 20004
mp 19978 19979 20005
intro 20006
mp 19756 1997 20007
* 51 19752
+ 20009 51
= 19682 20010
spec 19760 51 1997
= 1 20010
= 20010 1
= 20010 17370
= 20009 1
* 51 19845
= 20017 1
+ 16905 19861
= 20019 1
+ 51 19861
= 20021 216
refl 20021
law 20023
subst 20022 19861 3503 19881 20024
= 20019 19885
refl 20019
law 20027
subst 20026 16905 51 16920 20028
subst 20020 20021 19845 20025 20029
spec 16927 3503 16928
subst 20018 20019 19845 20030 20031
= 20009 55
refl 20009
law 20034
subst 20033 19752 19845 19998 20035
subst 20016 20017 19845 20032 20036
refl 20010
law 20038
subst 20015 20009 19845 20037 20039
subst 20014 19910 19846 19924 20040
subst 20013 20010 19846 20041 20039
subst 19844 19846 20010 20042 19970
mp 20011 20012 20043
intro 20044
mp 19762 20008 20045
intro 20046
mp 19765 1997 20047
= 251 249
imp 20049 89
all 20050
imp 20051 89
spec 181 168 1997
= 9196 51
imp 20054 89
all 20055
imp 20056 89
imp 414 9375
imp 20057 20058
spec 9388 51 9390
spec 20059 168 20060
mp 334 20061 1997
mp 14411 20062 14446
mp 20052 20053 20063
intro 20064
dne 20065
intro 20066
intro 20067
intro 20068
gen 20069
gen 20070
gen 20071
mp 19816 1997 20072
mp 19765 20073 20047
intro 20074
mp 19819 20048 20075
intro 20076
mp 19822 19976 20077
intro 20078
mp 19825 19826 20079
intro 20080
mp 19735 19736 20081
intro 20082
mp 353 19680 20083
intro 20084
imp 97 329
spec 175 0 1997
spec 20086 1 20087
mp 97 20088 5079
gen 20089
mp 330 20085 20090
intro 20091
imp 255 19719
all 20093
all 20094
all 20095
imp 19689 89
imp 20096 20097
imp 20098 89
imp 20099 89
imp 19696 20100
imp 20101 89
imp 20102 89
imp 19689 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
spec 323 19682 1997
imp 255 19812
all 20110
all 20111
all 20112
imp 19750 89
imp 20113 20114
imp 20115 89
imp 20116 89
imp 19765 20117
imp 20118 89
imp 20119 89
imp 19750 20120
imp 20121 89
spec 20106 51 1997
= 2 249
imp 20124 89
all 20125
imp 20126 89
= 9196 0
imp 20128 89
all 20129
imp 20130 89
imp 97 9375
imp 20131 20132
spec 9388 0 9390
spec 20133 168 20134
mp 255 20135 1997
spec 97 168 1997
mp 20127 20136 20137
mp 20052 20053 20138
intro 20139
dne 20140
intro 20141
intro 20142
intro 20143
gen 20144
gen 20145
gen 20146
mp 20113 1997 20147
mp 19750 20148 19975
intro 20149
mp 20116 20048 20150
intro 20151
mp 20119 19976 20152
intro 20153
mp 20122 20123 20154
intro 20155
mp 20108 20109 20156
intro 20157
mp 325 20092 20158
intro 20159
spec 12833 1 12834
spec 16384 5 20161
spec 13194 1 13195
mp 108 20163 1997
mp 187 20164 1997
mp 186 20162 20165
mp 204 20166 1997
mp 12815 12816 20167
intro 20168
dne 20169
intro 20170
intro 20171
gen 20172
gen 20173
mp 215 20160 20174
intro 20175
mp 192 18890 1997
= 677 112
imp 20178 89
all 20179
imp 20180 89
spec 20179 1 1997
+ 676 5
= 20183 1
= 1 133
refl 135
law 20186
subst 20185 135 17 1997 20187
subst 4749 17 135 20188 5002
= 20183 128
+ 51 3482
+ 112 193
+ 127 6
= 1 20193
= 20193 1
+ 127 3528
= 20196 1
+ 51 3492
= 20198 216
refl 5134
law 20200
subst 20199 113 3482 3732 20201
spec 6955 1 6961
subst 20197 5134 20191 20202 20203
= 20193 128
refl 20192
law 20206
subst 20205 193 216 17389 20207
subst 20195 5133 20191 20204 20208
subst 20194 20192 20191 20209 20207
+ 7014 1
+ 2982 5
= 20212 1
+ 2982 1
= 20214 6954
spec 5744 112 5745
spec 20215 1 20216
subst 20213 5134 20191 20202 20217
= 20183 13
refl 780
law 20220
subst 20219 249 7014 7056 20221
subst 20184 20211 20191 20218 20222
subst 20184 20191 20192 20210 20223
subst 20190 193 5 18130 20224
subst 20184 135 17 20189 20225
mp 16379 20182 20226
intro 20227
mp 20181 1997 20228
intro 20229
gen 20230
mp 196 20177 20231
intro 20232
dne 20233
mp 16382 1997 20234
intro 20235
= 112 113
= 1 7042
refl 17345
law 20239
subst 20238 17345 17 17749 20240
subst 20237 0 1 18897 20241
subst 8794 25 5 1997 20242
mp 37 1997 20243
intro 20244
dne 20245
mp 16382 1997 20246
intro 20247
mp 192 20236 20248
intro 20249
dne 20250
mp 16382 1997 20251
intro 20252
gen 20253
mp 107 1997 20254
intro 20255
dne 20256
intro 20257
intro 20258
gen 20259
gen 20260
mp 211 20176 20261
intro 20262
imp 186 89
= 8 168
imp 20265 89
all 20266
imp 20267 89
imp 20264 20268
all 20269
imp 206 20270
all 20271
imp 97 89
imp 20273 18925
all 20274
ind 206
mp 97 1997 5079
intro 20277
dne 20278
intro 20279
gen 20280
mp 20275 20276 20281
= 25 249
imp 20283 89
all 20284
imp 20285 89
spec 175 1 1997
spec 174 17 20287
imp 18987 494
spec 20289 1 1997
imp 750 11531
spec 175 17 1997
spec 20291 1 20292
mp 121 20293 1997
subst 11451 193 5 18130 20294
mp 16382 1997 20295
intro 20296
mp 457 20290 20297
mp 449 20288 20298
subst 18983 193 5 18130 20299
mp 20286 1997 20300
intro 20301
gen 20302
mp 196 20177 20303
intro 20304
dne 20305
mp 20268 1997 20306
intro 20307
spec 97 6 1997
subst 18908 0 1 18897 20309
mp 20268 1997 20310
intro 20311
mp 192 20308 20312
intro 20313
dne 20314
intro 20315
gen 20316
intro 20317
gen 20318
mp 20272 20282 20319
mp 207 20263 20320
intro 20321
= 193 0
imp 20323 89
= 6 193
imp 20325 89
all 20326
imp 20327 89
imp 20324 20328
imp 198 20329
all 20330
= 0 0
imp 20332 89
= 0 193
imp 20334 89
all 20335
imp 20336 89
imp 20333 20337
ind 198
refl 0
law 20340
mp 20332 1997 20341
intro 20342
dne 20343
intro 20344
mp 20338 20339 20345
= 193 193
spec 20326 1 1997
refl 193
law 20349
mp 20347 20348 20350
intro 20351
intro 20352
intro 20353
gen 20354
mp 20331 20346 20355
mp 199 20322 20356
intro 20357
mp 186 20162 1997
spec 110 1 1997
spec 109 5 20360
subst 3954 5 1 1997 4021
mp 6033 20361 20362
mp 204 20359 20363
mp 12815 12816 20364
intro 20365
intro 20366
gen 20367
gen 20368
mp 190 20358 20369
intro 20370
nz 1
law 20372
+ 5 193
= 20374 17343
+ 1 6
= 20376 17375
= 6 0
imp 20377 20378
+ 1 168
= 20380 13
= 168 5
imp 20381 20382
all 20383
spec 46 193 1997
spec 20384 0 20385
spec 20379 5 20386
+ 17 6
= 20388 1
= 1 17345
refl 17343
law 20391
subst 20390 17343 5 17349 20392
subst 17323 5 17343 20393 1997
+ 17 3528
= 20395 1
+ 17 216
= 20397 17332
spec 15082 51 15083
spec 20398 1 20399
subst 20396 5742 17320 17330 20400
= 20388 25
refl 20374
law 20403
subst 20402 193 216 17389 20404
subst 20389 16240 17320 20401 20405
subst 20389 17320 7 17364 20406
subst 20389 7 17343 20394 20407
mp 20375 20387 20408
mp 20323 20373 20409
mp 89 1997 20410
intro 20411
gen 20412
mp 179 1997 20413
intro 20414
dne 20415
intro 20416
gen 20417
mp 182 20371 20418
intro 20419
spec 19268 1 1997
+ 249 5
= 20422 193
= 1 135
refl 25
law 20425
subst 20424 25 5 1997 20426
subst 3954 5 25 20427 4021
= 20422 1
+ 51 42
s 25
= 1 9231
= 9231 1
+ 42 51
+ 6645 51
= 20435 1
+ 1 5131
spec 16241 17 16243
+ 1 5138
+ 5 5140
= 20440 8
refl 20439
law 20442
subst 20441 5138 5131 5143 20443
+ 6645 1
= 20445 7438
spec 22 17 14821
spec 20446 51 20447
subst 20436 20439 20437 20444 20448
subst 20436 20437 20430 20438 20449
s 42
= 1 20435
+ 42 0
s 20453
+ 6645 0
s 20455
= 20456 193
add0 42
law 20458
refl 20454
law 20460
subst 20457 20453 42 20459 20461
addS 42 0
law 20463
subst 20436 20454 20451 20462 20464
refl 20434
law 20466
subst 20452 20434 20451 20465 20467
= 9231 193
spec 3483 1 3484
refl 20431
law 20471
subst 20469 25 42 20470 20472
subst 20433 20451 20434 20468 20473
subst 20433 20434 20430 20450 20474
subst 20432 20431 20430 20475 20472
+ 7014 5
= 20477 1
+ 51 135
= 20479 216
refl 17332
law 20481
subst 20480 25 42 20470 20482
= 20211 5134
spec 5744 17 5745
spec 20484 1 20485
subst 20478 17332 20430 20483 20486
= 20422 13
refl 169
law 20489
subst 20488 168 5131 17759 20490
subst 20429 17331 20430 20487 20491
subst 20429 20430 20431 20476 20492
subst 20423 25 5 20428 20493
mp 170 20421 20494
intro 20495
mp 19270 1997 20496
intro 20497
gen 20498
mp 107 1997 20499
intro 20500
dne 20501
intro 20502
gen 20503
gen 20504
mp 176 20420 20505
intro 20506
+ 113 5
= 20508 18
= 3493 113
= 3492 112
imp 20510 20511
= 12246 8
= 12245 5
imp 20513 20514
all 20515
spec 40 113 1997
spec 20516 17 20517
spec 20512 5 20518
+ 3492 17
= 20520 1
+ 1 6645
+ 133 5
= 1 20523
= 20523 1
+ 17 127
+ 20526 5
= 20527 1
+ 5 3482
spec 32 112 15098
+ 17 3492
= 20531 25
refl 7438
law 20533
subst 20532 113 3482 3732 20534
+ 20526 1
+ 17 128
= 20536 20537
spec 14785 112 14786
spec 20538 1 20539
subst 20528 7438 20529 20535 20540
subst 20528 20529 20522 20530 20541
= 20523 13
spec 3730 5 3731
refl 159
law 20545
subst 20543 135 6645 20544 20546
subst 20525 20445 20522 20542 20547
subst 20524 159 20522 20548 20546
+ 3482 5
+ 3707 17
= 20551 1
+ 1 135
+ 5 133
= 20554 8
refl 20553
law 20556
subst 20555 135 6645 20544 20557
+ 3707 1
= 20559 3473
spec 22 112 14821
spec 20560 5 20561
subst 20552 20553 20522 20558 20562
= 20520 42
refl 20508
law 20565
subst 20564 113 3482 3732 20566
subst 20521 20550 20522 20563 20567
subst 20521 20522 159 20549 20568
subst 20521 159 18 1997 20569
mp 20509 20519 20570
mp 114 4748 20571
intro 20572
mp 132 1997 20573
intro 20574
gen 20575
mp 162 1997 20576
intro 20577
dne 20578
intro 20579
gen 20580
gen 20581
gen 20582
mp 167 20507 20583
intro 20584
+ 1964 1
= 20586 146
imp 20587 89
all 20588
imp 20589 89
+ 2043 1
= 20591 1964
imp 20592 89
all 20593
imp 20594 89
+ 15443 2291
+ 1964 20596
= 20597 146
spec 20593 20596 1997
+ 7168 64
+ 2043 20600
= 20601 3537
= 1 14675
refl 590
law 20604
subst 20603 590 127 1997 20605
subst 8560 127 590 20606 8562
* 14675 5
+ 7168 20608
+ 2043 20609
* 14675 1
= 20610 20611
subst 3744 113 17 1997 4024
subst 4749 17 113 20613 5002
= 20610 1
+ 15443 7179
+ 7167 20616
+ 64 20617
* 590 113
* 14675 3492
= 1 20620
= 20620 1
+ 5 262
* 20623 3482
+ 17 627
* 20625 3707
= 20626 1
+ 64 15443
+ 7167 7179
+ 20628 20629
+ 3422 7168
+ 7178 7212
+ 20631 20632
= 20633 1
+ 15443 20629
+ 64 20635
+ 7168 20632
+ 3422 20637
= 20638 15480
+ 7168 7191
+ 7178 16772
= 20640 20641
spec 17802 7167 17803
spec 20642 7179 20643
refl 20636
law 20645
subst 20639 20635 20617 20644 20646
+ 20631 1
+ 3422 16772
= 20648 20649
spec 15581 15443 15582
spec 20650 20629 20651
subst 20634 20636 20618 20647 20652
* 5 3482
* 262 3482
+ 20654 20655
* 17 3707
* 627 3707
+ 20657 20658
= 20659 1
+ 20628 20655
+ 20631 20658
= 20662 20648
= 20658 1
+ 2460 1964
+ 7158 2043
= 20666 1
+ 7167 1964
+ 7178 2043
= 20669 7191
spec 7308 112 7309
refl 20668
law 20672
subst 20670 1964 7179 20671 20673
+ 1 2043
= 20666 20675
refl 20665
law 20677
subst 20676 2460 7167 7327 20678
subst 20667 20668 20629 20674 20679
spec 7296 112 7475
subst 20664 20665 20629 20680 20681
refl 20661
law 20683
subst 20663 20655 20629 20682 20684
+ 1 20658
= 20659 20686
= 20657 1
+ 59 15443
+ 69 7168
= 20690 17629
refl 20689
law 20692
subst 20691 59 64 16827 20693
spec 3449 1 3450
spec 72 112 20695
subst 20688 20689 20628 20694 20696
refl 20656
law 20698
subst 20687 20654 20628 20697 20699
subst 20660 20661 20630 20685 20700
* 20625 1
+ 70 2616
= 20702 20703
* 135 1
+ 423 59
= 20705 20706
all 20707
spec 80 5 1997
spec 20708 262 20709
spec 20704 3482 20710
subst 20627 20656 20630 20701 20711
subst 20627 20630 20618 20653 20712
* 20623 113
* 20625 3492
= 20715 20702
refl 20714
law 20717
subst 20716 113 3482 3732 20718
* 1 3492
= 20620 20720
spec 3919 5 3920
refl 20619
law 20723
subst 20721 590 20623 20722 20724
subst 20622 20714 20624 20719 20725
subst 20622 20624 20618 20713 20726
subst 20621 20619 20618 20727 20724
+ 7167 15443
+ 64 20729
+ 7179 20730
+ 7178 7168
+ 3422 20732
+ 7212 20733
= 20734 1
+ 7179 20729
+ 64 20736
+ 7212 20732
+ 3422 20738
= 20739 15480
= 20738 1
+ 7179 15443
+ 7167 20742
+ 7212 7168
+ 7178 20744
= 20745 7191
+ 1 7212
= 7214 20747
spec 15 7179 1997
spec 20748 15443 20749
refl 20743
law 20751
subst 20746 20742 20616 20750 20752
+ 7212 7191
+ 7178 7214
= 20754 20755
* 262 634
+ 20757 8
+ 20757 1
+ 5 20759
= 20758 20760
all 20761
spec 34 7179 1997
spec 20762 7167 20763
spec 20756 15443 20764
subst 20741 20743 20617 20753 20765
refl 20737
law 20767
subst 20740 20736 20617 20766 20768
+ 7212 15480
+ 3422 7214
= 20770 20771
spec 20762 64 20763
spec 20772 20729 20773
subst 20735 20737 20618 20769 20774
* 590 1
+ 15443 20776
+ 7179 20777
+ 7212 20609
= 20779 7214
= 20609 1
+ 64 7167
+ 15443 20782
+ 3422 7178
+ 7168 20784
= 20785 1
+ 15443 7167
+ 64 20787
+ 7168 7178
+ 3422 20789
= 20790 15480
spec 17630 7167 17631
refl 20788
law 20793
subst 20791 20787 20729 20792 20794
+ 7168 15480
= 20796 20649
spec 17802 64 17803
spec 20797 7167 20798
subst 20786 20788 20730 20795 20799
= 20609 16772
= 20608 1
* 20623 1
* 20625 5
= 20804 1
+ 59 2460
+ 69 7158
= 20807 1
+ 64 2460
+ 3422 7158
= 20810 15480
refl 20809
law 20812
subst 20811 2460 7167 7327 20813
= 20807 15307
refl 20806
law 20816
subst 20815 59 64 16827 20817
subst 20808 20809 20782 20814 20818
spec 20704 1 20710
subst 20805 20806 20782 20819 20820
= 20608 64
refl 20776
law 20823
subst 20822 590 20623 20722 20824
subst 20802 20803 20782 20821 20825
refl 20777
law 20827
subst 20801 20776 20782 20826 20828
subst 20781 20783 20730 20800 20829
refl 20778
law 20831
subst 20780 20777 20730 20830 20832
+ 1 20609
= 20610 20834
+ 1964 20777
refl 20836
law 20837
subst 20835 1964 7179 20671 20838
subst 20615 20778 20731 20833 20839
subst 20615 20731 20618 20775 20840
subst 20615 20618 20619 20728 20841
subst 20612 113 17 20614 20842
subst 20602 590 127 20607 20843
mp 20598 20599 20844
intro 20845
mp 20595 1997 20846
intro 20847
gen 20848
mp 116 1997 20849
intro 20850
dne 20851
mp 20590 1997 20852
intro 20853
gen 20854
mp 131 1997 20855
intro 20856
dne 20857
intro 20858
intro 20859
gen 20860
gen 20861
gen 20862
gen 20863
mp 158 20585 20864
intro 20865
+ 5316 1
= 20867 133
imp 20868 89
all 20869
imp 20870 89
+ 627 127
+ 20872 1
= 20873 5316
imp 20874 89
all 20875
imp 20876 89
+ 5316 8
= 20878 133
spec 20875 8 1997
+ 20872 18
= 20881 3482
+ 14675 1
= 20881 20883
= 20881 1
+ 5 6556
+ 1 20886
+ 590 113
+ 14675 3492
= 1 20889
= 20889 1
+ 20623 3482
+ 20625 3707
= 20893 1
+ 1 6556
+ 5 20895
spec 32 6556 15098
+ 262 3482
+ 5 20898
+ 627 3707
+ 17 20900
= 20901 25
= 20900 1
+ 1 5316
+ 5 20872
= 20905 8
spec 3919 112 3920
refl 20904
law 20908
subst 20906 5316 6556 20907 20909
+ 627 8
+ 5 3636
= 20911 20912
+ 634 8
+ 5 6966
= 20914 20915
all 20916
spec 34 262 1997
spec 20917 1 20918
spec 20913 112 20919
subst 20903 20904 20895 20910 20920
refl 20899
law 20922
subst 20902 20898 20895 20921 20923
+ 20625 1
+ 17 3636
= 20925 20926
spec 14785 262 14786
spec 20927 3482 20928
subst 20894 20899 20896 20924 20929
subst 20894 20896 20887 20897 20930
+ 20623 113
+ 20625 3492
= 20933 20925
refl 20932
law 20935
subst 20934 113 3482 3732 20936
+ 1 3492
= 20889 20938
refl 20888
law 20940
subst 20939 590 20623 20722 20941
subst 20891 20932 20892 20937 20942
subst 20891 20892 20887 20931 20943
subst 20890 20888 20887 20944 20941
+ 6556 13
+ 6893 3467
= 20947 1
+ 1 20623
+ 112 20949
+ 5 20625
+ 127 20951
= 20952 1
+ 112 20623
+ 1 20954
+ 127 20625
+ 5 20956
= 20957 8
+ 127 25
= 20959 20537
spec 6959 5 6960
spec 20960 262 20961
refl 20955
law 20963
subst 20958 20954 20886 20962 20964
spec 3474 20623 15242
subst 20953 20955 20887 20965 20966
+ 262 13
+ 112 20968
+ 627 3467
+ 127 20970
= 20971 128
= 20970 1
+ 1 590
+ 5 14675
= 20975 8
refl 20974
law 20977
subst 20976 590 20623 20722 20978
spec 20913 5 20919
subst 20973 20974 20949 20979 20980
refl 20969
law 20982
subst 20972 20968 20949 20981 20983
+ 6893 1
+ 127 3636
= 20985 20986
spec 6979 262 6980
spec 20987 13 20988
subst 20948 20969 20950 20984 20989
subst 20948 20950 20887 20967 20990
+ 6556 8
+ 6893 18
= 20993 20985
refl 20992
law 20995
subst 20994 8 13 15042 20996
+ 1 18
= 20881 20998
refl 20878
law 21000
subst 20999 5316 6556 20907 21001
subst 20885 20992 20946 20997 21002
subst 20885 20946 20887 20991 21003
subst 20885 20887 20888 20945 21004
subst 20884 113 17 20614 21005
subst 20882 590 127 20607 21006
mp 20879 20880 21007
intro 21008
mp 20877 1997 21009
intro 21010
gen 21011
mp 116 1997 21012
intro 21013
dne 21014
mp 20871 1997 21015
intro 21016
gen 21017
mp 131 1997 21018
intro 21019
dne 21020
intro 21021
intro 21022
gen 21023
gen 21024
gen 21025
gen 21026
mp 145 20866 21027
intro 21028
= 3472 17
spec 19181 8 1997
+ 262 18
= 21032 1
= 21032 13
= 1 12245
subst 21035 3492 112 1997 12382
subst 8565 112 3492 21036 8737
+ 1 3707
+ 12245 5
= 1 21039
= 21039 1
+ 12567 5
= 21042 1
+ 5 3729
spec 32 127 15098
+ 17 590
= 21046 25
spec 2986 1 2987
refl 3473
law 21049
subst 21047 128 3729 21048 21050
+ 12567 1
+ 17 2275
= 21052 21053
spec 14785 127 14786
spec 21054 1 21055
subst 21043 3473 21044 21051 21056
subst 21043 21044 21038 21045 21057
= 21039 13
spec 2986 5 2987
refl 3493
law 21061
subst 21059 3492 3707 21060 21062
subst 21041 20559 21038 21058 21063
subst 21040 3493 21038 21064 21062
+ 127 13
+ 262 3467
= 21067 1
+ 5 12245
= 21069 8
refl 20938
law 21071
subst 21070 3492 3707 21060 21072
all 20913
spec 34 127 1997
spec 21074 1 21075
spec 6958 5 21076
subst 21068 20938 21038 21073 21077
= 21032 2275
refl 3472
law 21080
subst 21079 8 13 15042 21081
subst 21033 21066 21038 21078 21082
subst 21033 21038 3493 21065 21083
subst 21034 3492 112 21037 21084
subst 21033 113 17 20614 21085
mp 21030 21031 21086
intro 21087
mp 19183 1997 21088
intro 21089
gen 21090
mp 116 1997 21091
intro 21092
dne 21093
mp 3765 1997 21094
intro 21095
gen 21096
mp 116 1997 21097
intro 21098
dne 21099
intro 21100
intro 21101
gen 21102
gen 21103
gen 21104
mp 126 21029 21105
intro 21106
= 17343 1
spec 106 0 1997
= 17345 1
subst 21110 5 1 1997 17349
mp 21108 21109 21111
intro 21112
intro 21113
gen 21114
gen 21115
mp 111 21107 21116
intro 21117
= 17370 193
spec 100 51 1997
= 1 6
subst 21121 193 216 17389 20350
subst 17374 216 193 21122 17372
mp 21119 21120 21123
intro 21124
gen 21125
mp 103 21118 21126
intro 21127
spec 95 1 1997
spec 3 1 1997
mp 3 21129 21130
intro 21131
gen 21132
mp 98 21128 21133
intro 21134
= 17375 1
spec 90 0 1997
mp 21136 21137 17379
intro 21138
gen 21139
mp 93 21135 21140
intro 21141
* 69 193
* 5 193
* 17 21144
= 21143 21145
imp 84 21146
all 21147
* 59 0
* 1 0
* 5 21150
= 21149 21151
ind 84
* 69 0
= 21154 1
* 5 0
* 17 0
= 21157 70
= 1 21156
mul0 1
law 21160
refl 21150
law 21162
subst 21159 21150 0 21161 21163
refl 21156
law 21165
subst 21158 0 21150 21164 21166
= 1 21157
mul0 5
law 21169
subst 21168 21156 0 21170 21166
subst 18891 21156 21151 21167 21171
mul0 59
law 21173
subst 21155 0 21151 21172 21174
mp 21152 21153 21175
* 479 6
= 21177 1
+ 82 69
* 479 5
+ 21180 479
= 21181 1
+ 83 69
+ 18052 479
= 21184 1
+ 59 5
* 17 21186
+ 69 17
* 112 21188
= 21189 423
* 17 6
= 1 21191
mulS 5 1
law 21193
refl 21144
law 21195
subst 21192 21144 21186 21194 21196
refl 21187
law 21198
subst 21190 21186 21144 21197 21199
= 1 21189
+ 69 1
* 112 21202
+ 18052 423
= 21203 21204
spec 4122 59 4123
spec 21205 5 21206
subst 21201 21187 21183 21207 21199
subst 21185 21187 21145 21200 21208
= 21181 17129
refl 21179
law 21211
subst 21210 82 83 1997 21212
subst 21182 21183 21145 21209 21213
mulS 69 1
law 21215
subst 21178 21179 21145 21214 21216
intro 21217
gen 21218
mp 21148 21176 21219
gen 21220
gen 21221
mp 87 21142 21222
intro 21223
* 3418 5
= 21225 1
* 1 18
* 5 3418
= 21228 1
+ 16740 64
+ 15443 3422
= 21231 1
+ 70 64
+ 148 3422
+ 148 1
= 21234 21235
spec 66 1 1997
spec 65 5 21237
refl 21233
law 21239
subst 21236 64 59 21238 21240
+ 1 3422
= 21231 21242
spec 65 17 21237
refl 21230
law 21245
subst 21243 16740 70 21244 21246
subst 21232 21233 77 21241 21247
* 5 113
+ 15443 59
= 21249 21250
spec 73 17 14919
spec 21251 5 21252
subst 21229 21230 77 21248 21253
* 3418 1
* 1 3418
= 21255 21256
spec 66 18 1997
spec 21257 1 21258
subst 21226 21227 77 21254 21259
gen 21260
gen 21261
gen 21262
mp 81 21224 21263
intro 21264
* 17 20374
* 17 193
+ 69 21267
= 21266 21268
imp 72 21269
all 21270
* 5 17375
+ 59 21156
= 21272 21273
ind 72
* 17 17343
= 21276 1
= 69 1
+ 59 0
+ 69 0
= 21280 21202
refl 21279
law 21282
subst 21281 0 21156 21171 21283
= 1 21280
add0 59
law 21286
subst 21285 21279 59 21287 21283
subst 21278 21279 21273 21284 21288
= 21276 70
refl 21272
law 21291
subst 21290 17375 1 17379 21292
subst 21277 59 21273 21289 21293
mp 21274 21275 21294
* 112 20388
= 21296 1
* 17 9
* 112 287
= 21299 1
+ 68 17
+ 6118 112
= 21302 1
+ 71 17
+ 479 148
+ 21305 112
= 21306 1
+ 70 17
+ 69 21308
+ 148 112
+ 479 21310
+ 479 1
= 21311 21312
* 112 6
= 1 21314
mulS 17 1
law 21316
refl 21267
law 21318
subst 21315 21267 21308 21317 21319
refl 21309
law 21321
subst 21313 21308 21267 21320 21322
+ 21305 1
+ 479 21235
= 21324 21325
+ 1637 5
+ 21327 1
+ 1637 8
= 21328 21329
all 21330
spec 23 69 1997
spec 21331 70 21332
spec 21326 17 21333
subst 21307 21309 21268 21323 21334
= 21302 3482
refl 21301
law 21337
subst 21336 68 71 1997 21338
subst 21303 21304 21268 21335 21339
mulS 17 8
law 21341
subst 21300 21301 21268 21340 21342
= 21296 423
addS 5 1
law 21345
refl 21266
law 21347
subst 21344 20374 9 21346 21348
subst 21297 21298 21268 21343 21349
intro 21350
gen 21351
mp 21271 21295 21352
gen 21353
gen 21354
mp 75 21265 21355
intro 21356
= 21144 19390
imp 65 21358
all 21359
= 21150 48
ind 65
= 21156 1
* 0 5
= 1 21364
spec 49 1 1997
refl 48
law 21367
subst 21365 48 0 21366 21368
subst 21363 0 48 21369 21161
mp 21361 21362 21370
= 21191 1
= 21188 1
+ 64 5
* 6 17
= 1 21375
spec 62 1 1997
spec 61 5 21377
refl 19390
law 21379
subst 21376 19390 21374 21378 21380
= 21188 42
refl 21186
law 21383
subst 21382 59 64 1997 21384
subst 21373 21374 19390 21381 21385
subst 21372 21186 19390 21386 21194
intro 21387
gen 21388
mp 21360 21371 21389
gen 21390
mp 67 21357 21391
intro 21392
* 6 193
+ 21144 193
= 21394 21395
imp 61 21396
all 21397
+ 21150 0
= 19512 21399
ind 61
= 19516 1
+ 21156 0
= 1 21403
add0 21150
law 21405
refl 21399
law 21407
subst 21404 21399 21150 21406 21408
subst 18891 21150 21399 21409 21164
subst 21402 0 21399 21410 19520
mp 21400 21401 21411
* 168 6
= 21413 1
+ 17594 168
= 21415 1
+ 60 6
+ 69 5
+ 21418 168
= 21419 1
+ 60 5
s 21421
+ 21418 17
s 21423
= 21424 1
+ 21186 1
s 21426
+ 21188 5
s 21428
= 21429 1
+ 21186 193
+ 21188 6
= 21432 20376
refl 21431
law 21434
subst 21433 21186 21144 21197 21435
= 1 21432
addS 21186 1
law 21438
subst 21437 21431 21427 21439 21435
subst 21430 21431 21395 21436 21440
= 21424 193
+ 21418 1
+ 21202 5
= 21443 21444
+ 573 1
+ 21312 5
= 21446 21447
all 21448
spec 29 59 1997
spec 21449 1 21450
spec 21445 5 21451
refl 21422
law 21453
subst 21442 21421 21426 21452 21454
subst 21425 21427 21395 21441 21455
addS 60 5
law 21457
subst 21420 21422 21395 21456 21458
= 21415 20380
subst 21460 58 60 1997 19638
subst 21416 21417 21395 21459 21461
mulS 6 1
law 21463
subst 21414 19636 21395 21462 21464
intro 21465
gen 21466
mp 21398 21412 21467
gen 21468
mp 63 21393 21469
intro 21470
* 51 193
= 21472 193
imp 56 21473
all 21474
* 51 0
= 21476 0
ind 56
mul0 51
law 21479
mp 21477 21478 21480
* 51 6
= 21482 1
+ 55 51
+ 217 51
= 21485 1
+ 55 0
s 21487
+ 217 0
s 21489
= 21490 1
s 55
= 218 193
refl 21492
law 21494
subst 21493 55 1 1997 21495
= 21490 193
add0 55
law 21498
refl 21488
law 21500
subst 21497 21487 55 21499 21501
subst 21491 21492 193 21496 21502
addS 55 0
law 21504
subst 21486 21488 193 21503 21505
mulS 51 1
law 21507
subst 21483 21484 193 21506 21508
intro 21509
gen 21510
mp 21475 21481 21511
mp 57 21471 21512
intro 21513
= 14871 1
+ 21150 1
+ 21156 5
= 21517 1
= 21517 13
refl 21516
law 21520
subst 21519 21150 0 21161 21521
subst 21518 2 1 21130 21522
mulS 1 0
law 21524
subst 21515 21516 1 21523 21525
gen 21526
mp 54 21514 21527
intro 21528
* 0 193
= 21530 0
imp 49 21531
all 21532
* 0 0
= 21534 0
ind 49
mul0 0
law 21537
mp 21535 21536 21538
* 0 6
= 21540 1
+ 48 0
+ 21364 0
= 21543 1
add0 48
law 21545
subst 21544 48 0 1997 21546
mulS 0 1
law 21548
subst 21541 21542 0 21547 21549
intro 21550
gen 21551
mp 21533 21539 21552
mp 50 21529 21553
intro 21554
= 113 25
imp 21556 8501
= 128 8
= 127 5
imp 21558 21559
all 21560
spec 40 17 1997
spec 21561 5 21562
spec 21557 1 21563
= 135 1
= 6645 1
spec 14 5 17371
subst 21566 13 8 21567 1997
subst 21565 42 8 21568 20470
mp 36 21564 21569
intro 21570
gen 21571
gen 21572
gen 21573
mp 47 21555 21574
intro 21575
+ 17 193
= 21577 20374
imp 21578 37
imp 38 21579
all 21580
= 17343 17375
imp 21582 104
ind 38
subst 21110 17375 1 17379 1997
subst 3982 17343 1 21585 20393
intro 21586
mp 21583 21584 21587
= 20431 9
inj 25 8
law 21590
+ 112 6
= 21592 1
subst 21593 20374 9 21346 1997
= 1 21592
addS 17 1
law 21596
refl 21577
law 21598
subst 21595 21577 20431 21597 21599
subst 20433 21577 9 21594 21600
mp 21589 21591 21601
mp 36 1997 21602
intro 21603
intro 21604
gen 21605
mp 21581 21588 21606
gen 21607
gen 21608
mp 41 21576 21609
intro 21610
+ 112 18
= 21612 1
+ 3418 5
= 21614 1
+ 3467 1
+ 4118 1
= 21617 3470
spec 14785 17 14786
spec 21618 1 21619
= 21614 13
refl 19
law 21622
subst 21621 18 3467 3485 21623
subst 21615 21616 31 21620 21624
= 1 21614
+ 3418 1
= 21627 3469
spec 3495 5 3496
spec 21628 1 21629
subst 21626 19 20 21630 21623
subst 21613 19 31 21625 21631
gen 21632
gen 21633
gen 21634
mp 35 21611 21635
intro 21636
+ 17 13
+ 135 17
= 1 21639
spec 3495 1 3496
spec 14784 5 21641
refl 26
law 21643
subst 21640 26 21638 21642 21644
= 21612 113
refl 20
law 21647
subst 21646 8 13 15042 21648
subst 21613 21638 26 21645 21649
subst 21615 20 26 21650 21630
gen 21651
gen 21652
gen 21653
mp 30 21637 21654
intro 21655
+ 18 193
+ 17 20374
= 21657 21658
imp 21 21659
all 21660
+ 8 0
+ 5 17375
= 21662 21663
ind 21
+ 18 0
= 21666 1
= 18 25
= 1 17343
refl 17375
law 21670
subst 21669 17375 1 17379 21671
subst 21668 1 17375 21672 4027
add0 8
law 21674
subst 21667 8 21663 21673 21675
mp 21664 21665 21676
+ 3418 6
= 21678 1
s 19
s 21614
= 21681 1
s 20
s 21612
= 21684 1
+ 17 9
+ 112 287
= 21687 113
= 1 20388
subst 21689 20374 9 21346 20404
refl 21686
law 21691
subst 21688 9 20374 21690 21692
= 1 21687
addS 17 8
law 21695
subst 21694 21686 21683 21696 21692
subst 21685 21686 21658 21693 21697
= 21681 193
refl 21680
law 21700
subst 21699 19 20 1997 21701
subst 21682 21683 21658 21698 21702
addS 18 1
law 21704
subst 21679 21680 21658 21703 21705
intro 21706
gen 21707
mp 21661 21677 21708
gen 21709
gen 21710
mp 24 21656 21711
intro 21712
= 20374 17315
imp 14 21714
all 21715
= 17375 2
ind 14
+ 0 5
= 1 21719
refl 2
law 21721
subst 21720 2 1 21130 21722
subst 21108 1 2 21723 17379
mp 21717 21718 21724
= 287 1
s 13
= 1 17318
spec 11 1 1997
spec 10 5 21729
subst 21728 17315 21727 21730 17391
= 287 193
refl 9
law 21733
subst 21732 8 13 1997 21734
subst 21726 21727 17315 21731 21735
subst 20389 9 17315 21736 21346
intro 21737
gen 21738
mp 21716 21725 21739
gen 21740
mp 16 21713 21741
intro 21742
+ 6 193
s 20374
= 21744 21745
imp 10 21746
all 21747
+ 193 0
= 21749 17376
ind 10
+ 6 0
= 21752 1
subst 20325 1 17375 21672 20350
add0 193
law 21755
subst 21753 193 17376 21754 21756
mp 21750 21751 21757
+ 168 6
= 21759 1
s 7
s 17321
= 21762 1
s 9
s 287
= 21765 193
refl 21764
law 21767
subst 21766 9 20374 21690 21768
= 21762 193
refl 21761
law 21771
subst 21770 7 9 1997 21772
subst 21763 21764 21745 21769 21773
addS 6 1
law 21775
subst 21760 21761 21745 21774 21776
intro 21777
gen 21778
mp 21748 21758 21779
gen 21780
mp 12 21743 21781
intro 21782
+ 0 193
= 21784 193
imp 3 21785
all 21786
+ 0 0
= 21788 0
ind 3
add0 0
law 21791
mp 21789 21790 21792
+ 0 6
= 21794 1
s 2
s 21719
= 21797 193
refl 21796
law 21799
subst 21798 2 1 1997 21800
addS 0 1
law 21802
subst 21795 21796 193 21801 21803
intro 21804
gen 21805
mp 21787 21793 21806
mp 4 21783 21807"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 3 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → ((n1 + n3) = ((Nat.succ (Nat.succ 0)) * n2))) → ((((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ (n1 * n3)) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + (n1 * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ ((n2 * n2) + (n1 * n1))) + n6) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5))) + ((n2 * n2) + (n1 * n1)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ (n2 * (((Nat.succ (Nat.succ 0)) * n1) + n2))) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n5))) + (n2 * (((Nat.succ (Nat.succ 0)) * n1) + n2)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ n0))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2))))))))) → ((((∃ n4 : Nat, ((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n2))) → ((n1 + n3) = ((Nat.succ (Nat.succ 0)) * n2))) ∧ ((∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1)) → (n3 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n1 * n3)) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + (n1 * n3)))))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ ((n2 * n2) + (n1 * n1))) + n6) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5))) + ((n2 * n2) + (n1 * n1))))))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n2 * (((Nat.succ (Nat.succ 0)) * n1) + n2))) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n5))) + (n2 * (((Nat.succ (Nat.succ 0)) * n1) + n2)))))))))))))))))))) :=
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
