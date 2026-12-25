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
  peanis_table% "v n2
v n0
+ 0 1
v n3
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 11 1
v n1
* 11 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
* 1 15
+ 20 10
= 0 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 19 26
imp 27 6
s 11
+ 29 1
* 29 13
s 31
= 30 32
imp 33 6
all 34
imp 35 6
* 1 32
+ 37 11
= 0 38
imp 39 6
all 40
imp 41 6
imp 42 6
imp 36 43
imp 44 6
s 4
+ 46 1
v n8
= 47 48
imp 49 6
all 50
imp 51 6
s 0
+ 53 1
v n4
* 4 55
s 56
= 54 57
imp 58 6
all 59
imp 60 6
v n5
* 1 57
+ 63 0
= 62 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 61 69
imp 70 6
s 13
+ 72 1
* 46 55
s 74
= 73 75
imp 76 6
all 77
imp 78 6
* 1 75
+ 80 13
= 62 81
imp 82 6
all 83
imp 84 6
imp 85 6
imp 79 86
imp 87 6
+ 0 13
s 89
+ 90 1
s 46
* 92 55
s 93
= 91 94
imp 95 6
all 96
imp 97 6
* 1 94
+ 99 89
= 62 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 98 105
imp 106 6
imp 88 107
imp 71 108
imp 52 109
all 110
all 111
all 112
+ 4 1
s 62
* 115 13
s 116
= 114 117
imp 118 6
all 119
imp 120 6
* 1 117
+ 122 3
= 0 123
imp 124 6
all 125
imp 126 6
imp 127 6
imp 121 128
imp 129 6
imp 130 6
imp 113 131
imp 132 6
imp 133 6
imp 45 134
imp 135 6
imp 136 6
imp 28 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 142 6
all 143
imp 144 6
+ 13 1
= 146 55
imp 147 6
all 148
imp 149 6
imp 145 150
all 151
v n7
= 47 153
imp 154 6
all 155
imp 156 6
imp 157 109
all 158
all 159
all 160
s 55
* 162 13
s 163
= 114 164
imp 165 6
all 166
imp 167 6
* 1 164
+ 169 3
= 0 170
imp 171 6
all 172
imp 173 6
imp 174 6
imp 168 175
imp 176 6
imp 177 6
imp 161 178
imp 179 6
imp 180 6
imp 45 181
imp 182 6
imp 183 6
imp 28 184
imp 185 6
imp 186 6
all 187
imp 188 6
imp 189 6
all 190
imp 191 6
= 2 115
imp 193 6
all 194
imp 195 6
= 146 62
imp 197 6
all 198
imp 199 6
= 2 55
imp 201 6
all 202
imp 203 6
imp 200 204
imp 196 205
imp 192 206
all 207
all 208
imp 209 6
imp 152 210
imp 211 6
imp 212 6
imp 9 213
imp 214 6
s 153
= 47 216
imp 217 6
all 218
imp 219 6
imp 220 109
all 221
all 222
all 223
s 162
* 225 13
s 226
= 114 227
imp 228 6
all 229
imp 230 6
* 1 227
+ 232 3
= 0 233
imp 234 6
all 235
imp 236 6
imp 237 6
imp 231 238
imp 239 6
imp 240 6
imp 224 241
imp 242 6
imp 243 6
imp 45 244
imp 245 6
imp 246 6
imp 28 247
imp 248 6
imp 249 6
all 250
imp 251 6
imp 252 6
all 253
imp 254 6
= 114 13
imp 256 6
all 257
imp 258 6
imp 255 259
imp 215 260
all 261
all 262
all 263"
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
+ 51 1
* 51 5
s 224
= 223 225
imp 226 89
all 227
imp 228 89
* 1 225
+ 230 0
= 17 231
imp 232 89
all 233
imp 234 89
imp 235 89
imp 229 236
imp 237 89
s 51
+ 239 1
* 239 5
s 241
= 240 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 51
= 17 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
s 112
s 256
+ 257 1
= 258 0
imp 259 89
all 260
imp 261 89
* 256 127
s 263
= 169 264
imp 265 89
all 266
imp 267 89
v n5
* 1 264
+ 270 17
= 269 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 268 276
imp 277 89
* 257 127
s 279
= 7 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 5
= 269 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
s 18
+ 294 1
s 257
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 18
= 269 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 293 311
imp 278 312
imp 262 313
all 314
all 315
all 316
imp 238 89
imp 317 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 323 89
imp 238 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 329 89
all 330
imp 331 89
= 223 6
imp 333 89
all 334
imp 335 89
all 336
= 258 51
imp 338 89
all 339
imp 340 89
imp 341 313
all 342
all 343
all 344
imp 255 89
imp 345 346
imp 347 89
imp 348 89
imp 255 349
imp 350 89
imp 351 89
imp 238 352
imp 353 89
imp 354 89
all 355
imp 356 89
imp 357 89
all 358
imp 359 89
= 7 256
imp 361 89
all 362
imp 363 89
* 256 1
+ 365 5
= 366 17
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
imp 373 89
all 374
imp 375 89
all 376
all 377
* 168 112
s 379
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 127
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
* 1 380
+ 394 5
= 127 395
imp 396 89
all 397
imp 398 89
imp 399 89
imp 384 400
imp 401 89
imp 393 402
all 403
all 404
all 405
all 406
imp 402 89
all 408
imp 409 89
all 410
all 411
all 412
= 223 17
imp 414 89
all 415
imp 416 89
= 223 5
imp 418 89
all 419
imp 420 89
= 223 69
imp 422 89
all 423
imp 424 89
imp 421 425
imp 417 426
all 427
all 428
* 112 1
= 430 17
imp 431 89
all 432
imp 433 89
= 430 69
imp 435 89
all 436
imp 437 89
imp 434 438
all 439
all 440
all 441
imp 173 108
all 443
all 444
= 25 69
imp 446 89
all 447
imp 448 89
imp 421 449
all 450
all 451
= 8 112
imp 453 89
all 454
imp 455 89
= 59 17
imp 457 89
all 458
imp 459 89
imp 456 460
imp 421 461
all 462
imp 121 89
imp 463 464
imp 465 89
imp 466 89
imp 421 467
imp 468 89
imp 469 89
all 470
imp 471 89
all 472
all 473
imp 421 197
all 475
* 5 5
* 5 477
s 478
= 58 479
imp 480 89
all 481
imp 482 89
imp 421 483
all 484
* 112 17
* 486 59
* 148 70
= 487 488
all 489
all 490
all 491
all 492
= 223 127
imp 494 89
all 495
imp 496 89
= 8 127
imp 498 89
all 499
imp 500 89
= 59 269
imp 502 89
all 503
imp 504 89
imp 501 505
imp 421 506
all 507
= 25 112
imp 509 89
all 510
imp 511 89
* 168 269
s 513
* 514 5
* 256 269
s 516
* 517 1
s 518
= 515 519
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
imp 219 526
imp 512 527
imp 508 528
imp 497 529
all 530
all 531
all 532
all 533
s 70
* 5 535
+ 536 1
* 17 537
s 538
s 69
* 540 535
= 539 541
all 542
all 543
all 544
= 59 112
imp 546 89
all 547
imp 548 89
imp 204 549
imp 421 550
all 551
= 7 112
imp 553 89
all 554
imp 555 89
* 6 127
s 557
* 558 1
* 264 17
s 560
= 559 561
imp 562 89
all 563
imp 564 89
imp 556 565
all 566
imp 567 89
all 568
imp 569 89
imp 552 570
imp 417 571
all 572
all 573
s 365
+ 486 5
* 575 576
+ 17 577
* 1 576
+ 579 17
* 580 256
+ 581 5
= 578 582
all 583
all 584
all 585
all 586
* 264 1
= 588 5
imp 589 89
all 590
imp 591 89
+ 269 5
= 593 271
imp 594 89
all 595
imp 596 89
imp 597 89
imp 268 598
imp 599 89
imp 592 600
imp 278 601
all 602
all 603
all 604
all 605
all 606
= 223 112
imp 608 89
all 609
imp 610 89
= 59 127
imp 612 89
all 613
imp 614 89
imp 456 615
imp 421 616
all 617
= 5 271
imp 619 89
all 620
imp 621 89
imp 622 89
imp 268 623
imp 624 89
= 169 269
imp 626 89
all 627
imp 628 89
v n6
* 168 630
s 631
= 7 632
imp 633 89
all 634
imp 635 89
v n7
* 1 632
+ 638 5
= 637 639
imp 640 89
all 641
imp 642 89
imp 643 89
imp 636 644
imp 645 89
= 112 639
imp 647 89
all 648
imp 649 89
imp 650 89
imp 636 651
imp 652 89
imp 646 653
imp 629 654
all 655
all 656
imp 657 89
imp 625 658
imp 659 89
imp 660 89
all 661
imp 662 89
imp 456 663
imp 618 664
imp 611 665
all 666
all 667
all 668
all 669
imp 402 501
all 671
all 672
all 673
all 674
s 127
+ 676 1
s 269
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 269
* 676 1
+ 686 17
= 687 269
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 256
imp 698 89
all 699
imp 700 89
+ 365 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 366 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 364 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 402 393
all 723
all 724
all 725
all 726
= 7 264
imp 728 89
all 729
imp 730 89
+ 270 5
= 269 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 278 740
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
imp 646 765
imp 629 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 463 773
imp 421 774
all 775
all 776
all 777
all 778
+ 256 1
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
= 169 630
imp 795 89
all 796
imp 797 89
* 168 637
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
imp 814 402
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
imp 847 646
imp 629 848
all 849
all 850
= 169 112
imp 852 89
all 853
imp 854 89
= 269 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 646
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
s 637
= 258 873
imp 874 89
all 875
imp 876 89
imp 877 313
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
imp 255 901
imp 902 89
imp 903 89
imp 238 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 258 805
imp 913 89
all 914
imp 915 89
imp 916 313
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
imp 255 939
imp 940 89
imp 941 89
imp 238 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 258 952
imp 953 89
all 954
imp 955 89
imp 956 313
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
imp 255 984
imp 985 89
imp 986 89
imp 238 987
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
= 258 637
imp 1009 89
all 1010
imp 1011 89
imp 1012 313
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 255 1020
imp 1021 89
imp 1022 89
imp 238 1023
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
= 677 112
imp 1036 89
all 1037
imp 1038 89
s 133
+ 1040 1
= 1041 135
imp 1042 89
all 1043
imp 1044 89
imp 108 1045
imp 1039 1046
all 1047
all 1048
all 1049
all 1050
= 780 242
imp 1052 89
all 1053
imp 1054 89
+ 247 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 1063 89
imp 345 1064
imp 1065 89
imp 1066 89
imp 255 1067
imp 1068 89
imp 1069 89
imp 238 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
= 1 51
imp 1078 1079
all 1080
= 780 225
imp 1082 89
all 1083
imp 1084 89
+ 230 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 1093 89
imp 317 1094
imp 1095 89
imp 1096 89
imp 255 1097
imp 1098 89
imp 1099 89
imp 238 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 191
all 1109
s 873
= 258 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 313
all 1116
all 1117
all 1118
s 882
* 1120 5
s 1121
= 780 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 112
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1119 1136
imp 1137 89
imp 1138 89
imp 255 1139
imp 1140 89
imp 1141 89
imp 238 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 258 838
imp 1151 89
all 1152
imp 1153 89
imp 1154 313
all 1155
all 1156
all 1157
s 630
* 1159 5
s 1160
= 677 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 127
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1158 1175
imp 1176 89
imp 1177 89
imp 255 1178
imp 1179 89
imp 1180 89
imp 238 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
s 838
= 258 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 313
all 1195
all 1196
all 1197
s 1159
* 1199 5
s 1200
= 780 1201
imp 1202 89
all 1203
imp 1204 89
* 1 1201
+ 1206 112
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1205 1212
imp 1213 89
imp 1214 89
imp 1198 1215
imp 1216 89
imp 1217 89
imp 255 1218
imp 1219 89
imp 1220 89
imp 238 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
= 17 8
imp 1230 89
imp 1229 1231
imp 1232 89
imp 1233 89
imp 1189 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1150 1242
all 1243
all 1244
= 677 922
imp 1246 89
all 1247
imp 1248 89
+ 927 127
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1249 1255
imp 1256 89
imp 1257 89
imp 920 1258
imp 1259 89
imp 1260 89
imp 255 1261
imp 1262 89
imp 1263 89
imp 238 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 950 104
imp 1272 1273
all 1274
all 1275
= 258 951
imp 1277 89
all 1278
imp 1279 89
imp 1280 313
all 1281
all 1282
all 1283
* 964 5
s 1285
= 677 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 127
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
imp 1284 1300
imp 1301 89
imp 1302 89
imp 255 1303
imp 1304 89
imp 1305 89
imp 238 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
= 780 1286
imp 1315 89
all 1316
imp 1317 89
+ 1291 112
= 17 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 1326 89
imp 1284 1327
imp 1328 89
imp 1329 89
imp 255 1330
imp 1331 89
imp 1332 89
imp 238 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 104
imp 1314 1342
all 1343
all 1344
imp 1345 89
imp 1276 1346
imp 1347 89
all 1348
all 1276
+ 127 112
s 1351
+ 1352 1
= 1353 967
imp 1354 89
all 1355
imp 1356 89
+ 972 1351
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
imp 1365 89
imp 960 1366
imp 1367 89
imp 1368 89
imp 255 1369
imp 1370 89
imp 1371 89
imp 238 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1341 1380
imp 1272 1381
all 1382
all 1383
all 1384
+ 678 1
= 1386 1161
imp 1387 89
all 1388
imp 1389 89
+ 1166 269
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1398 89
imp 1158 1399
imp 1400 89
imp 1401 89
imp 255 1402
imp 1403 89
imp 1404 89
imp 238 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 677 1201
imp 1414 89
all 1415
imp 1416 89
+ 1206 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1198 1426
imp 1427 89
imp 1428 89
imp 255 1429
imp 1430 89
imp 1431 89
imp 238 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
s 1190
= 258 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 313
all 1446
all 1447
all 1448
s 1199
* 1450 5
s 1451
= 780 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 112
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1449 1466
imp 1467 89
imp 1468 89
imp 255 1469
imp 1470 89
imp 1471 89
imp 238 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
= 1 18
imp 1480 1481
imp 1440 1482
imp 1413 1483
all 1484
all 1485
all 1486
all 1487
imp 1341 108
imp 1272 1489
all 1490
all 1491
all 1492
imp 912 421
all 1494
all 1495
imp 1031 421
imp 417 1497
all 1498
all 1499
= 240 112
imp 1501 89
all 1502
imp 1503 89
imp 1341 186
imp 1272 1505
imp 1504 1506
all 1507
all 1508
all 1509
+ 5 51
= 25 1511
imp 1512 89
all 1513
imp 1514 89
imp 1031 1515
all 1516
all 1517
= 8 168
imp 1519 89
all 1520
imp 1521 89
imp 1031 456
all 1523
= 25 676
imp 1525 89
all 1526
imp 1527 89
imp 501 512
imp 1528 1529
imp 1031 1530
all 1531
all 1532
imp 1533 89
imp 1524 1534
imp 1535 89
imp 1536 89
imp 1522 1537
imp 1538 89
= 780 5
imp 1540 89
all 1541
imp 1542 89
imp 912 1543
all 1544
imp 1545 89
imp 1524 1546
imp 1547 89
imp 1539 1548
all 1549
all 1550
= 677 5
imp 1552 89
all 1553
imp 1554 89
imp 1341 1555
imp 950 501
all 1557
all 1556
imp 1559 89
imp 1558 1560
= 25 256
imp 1562 89
all 1563
imp 1564 89
= 25 678
imp 1566 89
all 1567
imp 1568 89
= 8 269
imp 1570 89
all 1571
imp 1572 89
= 25 127
imp 1574 89
all 1575
imp 1576 89
imp 1573 1577
imp 1569 1578
imp 1031 1579
all 1580
all 1581
imp 1582 89
imp 1558 1583
imp 1584 89
imp 1585 89
imp 1565 1586
imp 1587 89
= 8 676
imp 1589 89
all 1590
imp 1591 89
imp 1031 1573
all 1593
= 25 1159
imp 1595 89
all 1596
imp 1597 89
= 8 630
imp 1599 89
all 1600
imp 1601 89
imp 1602 512
imp 1598 1603
imp 1031 1604
all 1605
all 1606
imp 1607 89
imp 1594 1608
imp 1609 89
imp 1610 89
imp 1592 1611
imp 1612 89
= 1386 5
imp 1614 89
all 1615
imp 1616 89
imp 912 1617
all 1618
imp 1619 89
imp 1594 1620
imp 1621 89
imp 1613 1622
hyp
spec 1550 17 1624
spec 1623 5 1625
mp 1588 1626 1624
mp 1559 1624 1624
intro 1628
intro 1629
mp 1561 1627 1630
intro 1631
dne 1632
spec 1556 1 1633
mp 912 1634 1624
intro 1635
intro 1636
gen 1637
gen 1638
gen 1639
intro 1640
mp 1536 1624 1624
intro 1642
intro 1643
mp 1538 1624 1644
intro 1645
dne 1646
mp 1524 1624 1624
intro 1648
intro 1649
mp 1535 1647 1650
intro 1651
dne 1652
mp 1524 1624 1653
imp 456 89
spec 221 1 1624
spec 220 17 1656
= 169 17
imp 1658 89
all 1659
imp 1660 89
spec 181 5 1624
= 780 676
imp 1663 89
all 1664
imp 1665 89
= 780 112
imp 1667 89
all 1668
imp 1669 89
imp 501 1670
imp 1666 1671
imp 1341 1672
mp 1585 1624 1624
intro 1674
intro 1675
mp 1587 1624 1676
intro 1677
dne 1678
mp 1582 1624 1624
intro 1680
intro 1681
mp 1584 1679 1682
intro 1683
dne 1684
spec 1581 6 1685
spec 1673 1 1686
mp 912 1687 1624
= 780 168
imp 1689 89
all 1690
imp 1691 89
imp 186 1543
imp 1692 1693
= 677 17
imp 1695 89
all 1696
imp 1697 89
imp 108 1555
imp 1698 1699
all 1700
spec 125 6 1624
spec 1701 193 1702
spec 1694 168 1703
= 169 168
imp 1705 89
all 1706
imp 1707 89
= 780 256
imp 1709 89
all 1710
imp 1711 89
imp 1543 1543
imp 1712 1713
spec 1701 6 1702
spec 1714 193 1715
= 6 6
= 168 1
imp 1718 1543
spec 110 6 1624
spec 1719 6 1720
refl 6
law 1722
mp 1717 1721 1723
mp 1708 1716 1724
+ 1511 1
= 1726 6
imp 1727 89
all 1728
imp 1729 89
= 169 1511
imp 1731 89
all 1732
imp 1733 89
+ 17 51
= 780 1735
imp 1736 89
all 1737
imp 1738 89
+ 1735 1
= 1740 5
imp 1741 89
all 1742
imp 1743 89
imp 1744 1543
imp 1739 1745
+ 1 51
spec 1701 1747 1702
spec 1746 193 1748
= 780 1511
imp 1750 89
all 1751
imp 1752 89
imp 1341 1753
spec 1517 6 1624
spec 1754 1 1755
mp 912 1756 1624
mp 1734 1749 1757
= 1747 193
= 1511 1
imp 1760 1744
spec 110 1747 1624
spec 1761 193 1762
= 1 6
= 6 1
spec 15 1 1624
spec 14 51 1766
= 1 1511
+ 1 0
s 1769
+ 5 0
s 1771
= 1772 193
add0 1
law 1774
refl 1770
law 1776
subst 1773 1769 1 1775 1777
addS 1 0
law 1779
subst 1760 1770 193 1778 1780
refl 1747
law 1782
subst 1768 1747 193 1781 1783
subst 1765 1747 223 1767 1784
refl 193
law 1786
subst 1764 193 223 1785 1787
subst 1760 223 193 1788 1767
mp 1759 1763 1789
mp 1730 1758 1790
mp 173 1725 1791
mp 173 1704 1792
spec 175 1 1624
spec 174 17 1794
mp 456 1795 1624
mp 364 1793 1796
mp 701 1688 1797
mp 456 1798 1624
mp 1661 1662 1799
intro 1800
mp 1655 1657 1801
intro 1802
gen 1803
mp 1545 1654 1804
intro 1805
intro 1806
gen 1807
gen 1808
mp 1551 1641 1809
intro 1810
imp 912 1734
all 1812
imp 1517 1813
all 1814
= 2 1511
imp 1816 89
all 1817
imp 1818 89
imp 1108 1819
all 1820
ind 1517
spec 97 1747 1624
intro 1823
gen 1824
mp 1821 1822 1825
subst 1768 1747 223 1767 1783
subst 1765 223 1747 1827 1785
= 780 6
imp 1829 89
all 1830
imp 1831 89
imp 121 1832
spec 175 5 1624
spec 1833 1 1834
= 25 51
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 950 89
all 1841
spec 1034 5 1624
= 1726 17
imp 1844 89
all 1845
imp 1846 89
= 113 1511
imp 1848 89
all 1849
imp 1850 89
= 128 1735
imp 1852 89
all 1853
imp 1854 89
imp 1744 750
imp 1855 1856
+ 269 1
= 1858 17
imp 1859 89
all 1860
imp 1861 89
= 1858 5
imp 1863 89
all 1864
imp 1865 89
imp 108 1866
imp 1862 1867
all 1868
spec 125 17 1624
spec 1869 1747 1870
spec 1857 5 1871
= 780 1161
imp 1873 89
all 1874
imp 1875 89
+ 1166 112
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1158 1885
imp 1886 89
imp 1887 89
imp 255 1888
imp 1889 89
imp 1890 89
imp 238 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
= 128 1511
imp 1900 89
all 1901
imp 1902 89
imp 1899 1903
spec 1904 1 1624
mp 950 1905 1624
mp 1851 1872 1906
= 240 127
imp 1908 89
all 1909
imp 1910 89
imp 1229 186
imp 1189 1912
imp 1911 1913
= 240 269
imp 1915 89
all 1916
imp 1917 89
v n10
= 258 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 313
all 1924
all 1925
all 1926
* 873 5
s 1928
= 677 1929
imp 1930 89
all 1931
imp 1932 89
* 1 1929
+ 1934 127
= 17 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1933 1940
imp 1941 89
imp 1942 89
imp 1927 1943
imp 1944 89
imp 1945 89
imp 255 1946
imp 1947 89
imp 1948 89
imp 238 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
s 1919
= 258 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 313
all 1963
all 1964
all 1965
* 1111 5
s 1967
= 780 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 112
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
imp 1981 89
imp 1966 1982
imp 1983 89
imp 1984 89
imp 255 1985
imp 1986 89
imp 1987 89
imp 238 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 186
imp 1957 1997
imp 1918 1998
all 1999
spec 1509 17 1624
spec 2000 1 2001
spec 1914 5 2002
= 113 51
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 750 89
= 7 127
imp 2010 89
all 2011
imp 2012 89
imp 2009 2013
spec 221 17 1624
spec 2014 51 2015
mp 2008 2016 1624
mp 1504 2003 2017
mp 950 2018 1624
mp 1314 2019 1624
subst 456 193 1747 1828 2020
mp 1847 1907 2021
mp 117 1624 2022
intro 2023
gen 2024
mp 1842 1843 2025
intro 2026
dne 2027
mp 108 1624 2028
intro 2029
imp 421 121
imp 2007 2031
= 128 17
imp 2033 89
all 2034
imp 2035 89
imp 108 750
imp 2036 2037
all 2038
spec 125 5 1624
spec 2039 51 2040
spec 2032 1 2041
mp 1839 2042 1624
= 223 168
imp 2044 89
all 2045
imp 2046 89
= 223 256
imp 2048 89
all 2049
imp 2050 89
imp 1341 421
imp 2051 2052
spec 1499 6 1624
spec 2053 1 2054
spec 336 5 1624
mp 2047 2055 2056
mp 912 2057 1624
mp 421 2043 2058
mp 108 1624 2059
intro 2060
mp 1840 2030 2061
intro 2062
dne 2063
mp 108 1835 2064
subst 1543 193 1747 1828 2065
intro 2066
gen 2067
intro 2068
gen 2069
mp 1815 1826 2070
mp 1518 1811 2071
intro 2072
= 112 193
imp 2074 89
all 2075
spec 475 17 1624
= 223 239
imp 2078 89
all 2079
imp 2080 89
= 240 5
imp 2082 89
all 2083
imp 2084 89
imp 2085 421
imp 2081 2086
imp 108 421
imp 417 2088
all 2089
spec 125 51 1624
spec 2090 239 2091
spec 2087 17 2092
spec 102 51 1624
mp 2081 2093 2094
mp 1504 2095 1624
mp 611 2077 2096
= 780 17
imp 2098 89
all 2099
imp 2100 89
spec 1034 1 1624
+ 0 127
s 2103
+ 2104 1
= 2105 112
imp 2106 89
all 2107
imp 2108 89
= 677 2104
imp 2110 89
all 2111
imp 2112 89
+ 0 269
s 2114
= 1386 2115
imp 2116 89
all 2117
imp 2118 89
+ 2115 1
= 2120 5
imp 2121 89
all 2122
imp 2123 89
imp 2124 1617
imp 2119 2125
+ 1159 1
= 2127 17
imp 2128 89
all 2129
imp 2130 89
= 2127 5
imp 2132 89
all 2133
imp 2134 89
imp 108 2135
imp 2131 2136
all 2137
+ 0 112
s 2139
spec 125 256 1624
spec 2138 2140 2141
spec 2126 17 2142
= 256 2140
= 676 1
imp 2145 1617
spec 110 256 1624
spec 2146 2140 2147
+ 51 112
= 1 2104
= 2104 1
+ 112 51
+ 1 127
= 128 2153
spec 15 112 1624
spec 2154 51 2155
+ 127 51
= 1 2157
= 2157 1
+ 112 0
s 2160
+ 127 0
s 2162
= 2163 193
add0 112
law 2165
refl 2161
law 2167
subst 2164 2160 112 2166 2168
addS 112 0
law 2170
subst 2159 2161 256 2169 2171
refl 2152
law 2173
subst 2158 2152 256 2172 2174
= 2104 193
spec 3 112 1624
refl 2140
law 2178
subst 2176 2139 112 2177 2179
subst 2151 256 2152 2175 2180
subst 2151 2152 2149 2156 2181
subst 2150 2140 2149 2182 2179
subst 2145 2152 2149 2156 2175
subst 2145 2149 2140 2183 2184
mp 2144 2148 2185
mp 2113 2143 2186
+ 5 127
+ 2188 1
= 2189 112
imp 2190 89
all 2191
imp 2192 89
= 2105 2188
imp 2194 89
all 2195
imp 2196 89
+ 17 269
= 2120 2198
imp 2199 89
all 2200
imp 2201 89
+ 2198 1
= 2203 5
imp 2204 89
all 2205
imp 2206 89
imp 2207 2124
imp 2202 2208
+ 0 630
s 2210
+ 2211 1
= 2212 17
imp 2213 89
all 2214
imp 2215 89
= 2212 5
imp 2217 89
all 2218
imp 2219 89
imp 108 2220
imp 2216 2221
all 2222
+ 1 112
spec 125 2140 1624
spec 2223 2224 2225
spec 2209 17 2226
= 128 127
imp 2228 89
all 2229
imp 2230 89
= 2120 18
imp 2232 89
all 2233
imp 2234 89
imp 1866 2235
imp 417 2236
+ 0 17
s 2238
+ 2239 1
= 2240 135
imp 2241 89
all 2242
imp 2243 89
imp 108 2244
imp 611 2245
all 2246
all 2247
spec 1050 0 1624
spec 2248 1 2249
spec 2247 112 2250
spec 2237 112 2251
imp 950 421
imp 611 2253
spec 1499 5 1624
spec 2254 1 2255
= 240 168
imp 2257 89
all 2258
imp 2259 89
= 240 6
imp 2261 89
all 2262
imp 2263 89
imp 2264 421
spec 444 51 1624
spec 2265 5 2266
subst 2085 127 6 1624 1624
mp 2260 2267 2268
mp 417 2256 2269
mp 1031 2270 1624
mp 421 2252 2271
spec 92 112 1624
mp 2231 2272 2273
mp 2197 2227 2274
= 2224 17
= 2188 1
imp 2277 2207
spec 110 2224 1624
spec 2278 17 2279
= 1 112
= 1386 1122
imp 2282 89
all 2283
imp 2284 89
+ 1127 269
= 17 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2285 2291
imp 2292 89
imp 2293 89
imp 1119 2294
imp 2295 89
imp 2296 89
imp 255 2297
imp 2298 89
imp 2299 89
imp 238 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
= 2127 884
imp 2309 89
all 2310
imp 2311 89
+ 889 630
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 2320 89
imp 881 2321
imp 2322 89
imp 2323 89
imp 255 2324
imp 2325 89
imp 2326 89
imp 238 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
+ 873 1
= 2336 1286
imp 2337 89
all 2338
imp 2339 89
+ 1291 637
= 17 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 2348 89
imp 1284 2349
imp 2350 89
imp 2351 89
imp 255 2352
imp 2353 89
imp 2354 89
imp 238 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
= 780 967
imp 2364 89
all 2365
imp 2366 89
+ 972 112
= 17 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
imp 2375 89
imp 960 2376
imp 2377 89
imp 2378 89
imp 255 2379
imp 2380 89
imp 2381 89
imp 238 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 1 2188
imp 2390 2391
imp 2363 2392
imp 1272 2393
= 1386 1929
imp 2395 89
all 2396
imp 2397 89
+ 1934 269
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2398 2404
imp 2405 89
imp 2406 89
imp 1927 2407
imp 2408 89
imp 2409 89
imp 255 2410
imp 2411 89
imp 2412 89
imp 238 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
= 677 1968
imp 2422 89
all 2423
imp 2424 89
+ 1973 127
= 17 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2425 2431
imp 2432 89
imp 2433 89
imp 1966 2434
imp 2435 89
imp 2436 89
imp 255 2437
imp 2438 89
imp 2439 89
imp 238 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
s 1958
= 258 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 313
all 2454
all 2455
all 2456
s 1111
* 2458 5
s 2459
= 780 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 112
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
imp 2473 89
imp 2457 2474
imp 2475 89
imp 2476 89
imp 255 2477
imp 2478 89
imp 2479 89
imp 238 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 1481
imp 2448 2489
imp 2421 2490
all 2491
all 2492
spec 1487 5 1624
spec 2493 1 2494
spec 1485 112 2495
spec 2394 17 2496
mp 1031 2497 1624
= 258 630
imp 2499 89
all 2500
imp 2501 89
imp 2502 313
all 2503
all 2504
all 2505
* 256 5
s 2507
= 2336 2508
imp 2509 89
all 2510
imp 2511 89
* 1 2508
+ 2513 637
= 17 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2512 2519
imp 2520 89
imp 2521 89
imp 2506 2522
imp 2523 89
imp 2524 89
imp 255 2525
imp 2526 89
imp 2527 89
imp 238 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
subst 2536 127 6 1624 1624
mp 2335 2498 2537
= 2127 2508
imp 2539 89
all 2540
imp 2541 89
+ 2513 630
= 17 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2542 2548
imp 2549 89
imp 2550 89
imp 2506 2551
imp 2552 89
imp 2553 89
imp 255 2554
imp 2555 89
imp 2556 89
imp 238 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
s 6
= 678 193
refl 676
law 2568
subst 2567 127 6 1624 2569
subst 2565 676 2566 2570 1624
mp 2308 2538 2571
refl 17
law 2573
subst 2281 17 2224 2572 2574
mp 2276 2280 2575
mp 2193 2275 2576
mp 2109 2187 2577
mp 1039 1624 2578
intro 2579
gen 2580
mp 1033 2102 2581
intro 2582
dne 2583
mp 2101 1624 2584
intro 2585
gen 2586
mp 2076 2097 2587
intro 2588
dne 2589
intro 2590
intro 2591
intro 2592
gen 2593
gen 2594
gen 2595
mp 1510 2073 2596
intro 2597
= 17 193
imp 2599 89
all 2600
spec 475 5 1624
mp 417 2602 1624
= 258 1159
imp 2604 89
all 2605
imp 2606 89
imp 2607 313
all 2608
all 2609
all 2610
* 257 5
s 2612
= 677 2613
imp 2614 89
all 2615
imp 2616 89
* 1 2613
+ 2618 127
= 17 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2617 2624
imp 2625 89
imp 2626 89
imp 2611 2627
imp 2628 89
imp 2629 89
imp 255 2630
imp 2631 89
imp 2632 89
imp 238 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
spec 1495 1 1624
spec 1494 5 2642
= 1386 2508
imp 2644 89
all 2645
imp 2646 89
+ 2513 269
= 17 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2655 89
imp 2506 2656
imp 2657 89
imp 2658 89
imp 255 2659
imp 2660 89
imp 2661 89
imp 238 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
subst 2670 17 193 1624 1624
mp 2641 2643 2671
mp 417 1624 2672
intro 2673
gen 2674
mp 2601 2603 2675
intro 2676
dne 2677
intro 2678
intro 2679
gen 2680
gen 2681
mp 1500 2598 2682
intro 2683
imp 1150 421
all 2685
imp 1495 2686
all 2687
imp 1078 421
all 2689
ind 1495
= 1 5
spec 1080 1 1624
mp 1078 2693 1624
refl 1
law 2695
subst 2692 1 51 2694 2696
spec 92 51 1624
subst 421 51 1 2697 2698
intro 2699
gen 2700
mp 2690 2691 2701
imp 1341 89
all 2703
spec 1034 6 1624
spec 2090 1 2091
spec 2089 5 2706
imp 1229 421
spec 2708 1 1624
mp 1341 2709 1624
mp 421 2707 2710
= 677 967
imp 2712 89
all 2713
imp 2714 89
+ 972 127
= 17 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2715 2721
imp 2722 89
imp 2723 89
imp 960 2724
imp 2725 89
imp 2726 89
imp 255 2727
imp 2728 89
imp 2729 89
imp 238 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 1480 108
imp 1440 2739
imp 2488 108
imp 2448 2741
all 2742
spec 1492 168 1624
spec 2743 1 2744
spec 2740 5 2745
mp 1341 2746 1624
mp 2738 2747 1624
mp 204 2711 2748
mp 417 1624 2749
intro 2750
gen 2751
mp 2704 2705 2752
intro 2753
dne 2754
intro 2755
gen 2756
intro 2757
gen 2758
mp 2688 2702 2759
mp 1496 2684 2760
intro 2761
= 17 0
imp 2763 89
spec 198 17 1624
mp 2764 2765 1624
spec 130 1 1624
+ 127 5
= 2768 1
spec 2154 1 2155
subst 2769 2224 17 2575 2770
mp 114 2767 2771
intro 2772
mp 132 1624 2773
intro 2774
gen 2775
mp 1033 2102 2776
intro 2777
dne 2778
mp 117 1624 2779
intro 2780
gen 2781
mp 2076 2766 2782
intro 2783
dne 2784
mp 108 1624 2785
intro 2786
= 1 17
= 677 225
imp 2789 89
all 2790
imp 2791 89
+ 230 127
= 17 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
imp 2800 89
imp 317 2801
imp 2802 89
imp 2803 89
imp 255 2804
imp 2805 89
imp 2806 89
imp 238 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
spec 1109 5 1624
subst 2670 17 0 1624 1624
mp 2815 2816 2817
refl 5
law 2819
subst 2788 5 0 2818 2820
spec 97 1 1624
subst 204 0 5 2821 2822
mp 108 1624 2823
intro 2824
mp 2764 2787 2825
intro 2826
dne 2827
intro 2828
intro 2829
gen 2830
gen 2831
gen 2832
mp 1493 2762 2833
intro 2834
+ 269 127
s 2836
+ 2837 1
= 2838 1452
imp 2839 89
all 2840
imp 2841 89
+ 1457 2836
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
imp 2850 89
imp 1449 2851
imp 2852 89
imp 2853 89
imp 255 2854
imp 2855 89
imp 2856 89
imp 238 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
= 677 2460
imp 2866 89
all 2867
imp 2868 89
+ 2465 127
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2869 2875
imp 2876 89
imp 2877 89
imp 2457 2878
imp 2879 89
imp 2880 89
imp 255 2881
imp 2882 89
imp 2883 89
imp 238 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2488 104
imp 2892 2893
v n11
s 2895
s 2896
= 258 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 313
all 2902
all 2903
all 2904
s 952
* 2906 5
s 2907
= 677 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 127
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2921 89
imp 2905 2922
imp 2923 89
imp 2924 89
imp 255 2925
imp 2926 89
imp 2927 89
imp 238 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
= 780 2908
imp 2937 89
all 2938
imp 2939 89
+ 2913 112
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2940 2946
imp 2947 89
imp 2948 89
imp 2905 2949
imp 2950 89
imp 2951 89
imp 255 2952
imp 2953 89
imp 2954 89
imp 238 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 104
imp 2936 2964
all 2965
spec 1276 257 1624
spec 2966 1 2967
spec 2894 18 2968
mp 1480 2969 1624
= 2127 1929
imp 2971 89
all 2972
imp 2973 89
+ 1934 630
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
imp 2982 89
imp 1927 2983
imp 2984 89
imp 2985 89
imp 255 2986
imp 2987 89
imp 2988 89
imp 238 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
+ 630 112
s 2998
+ 2999 1
= 3000 2460
imp 3001 89
all 3002
imp 3003 89
+ 2465 2998
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 89
imp 2457 3013
imp 3014 89
imp 3015 89
imp 255 3016
imp 3017 89
imp 3018 89
imp 238 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 1996 3027
imp 2997 3028
= 258 2895
imp 3030 89
all 3031
imp 3032 89
imp 3033 313
all 3034
all 3035
all 3036
* 951 5
s 3038
= 677 3039
imp 3040 89
all 3041
imp 3042 89
* 1 3039
+ 3044 127
= 17 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
imp 3052 89
imp 3037 3053
imp 3054 89
imp 3055 89
imp 255 3056
imp 3057 89
imp 3058 89
imp 238 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
= 258 2896
imp 3068 89
all 3069
imp 3070 89
imp 3071 313
all 3072
all 3073
all 3074
* 952 5
s 3076
= 780 3077
imp 3078 89
all 3079
imp 3080 89
* 1 3077
+ 3082 112
= 17 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3081 3088
imp 3089 89
imp 3090 89
imp 3075 3091
imp 3092 89
imp 3093 89
imp 255 3094
imp 3095 89
imp 3096 89
imp 238 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
= 1353 2908
imp 3106 89
all 3107
imp 3108 89
+ 2913 1351
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3109 3115
imp 3116 89
imp 3117 89
imp 2905 3118
imp 3119 89
imp 3120 89
imp 255 3121
imp 3122 89
imp 3123 89
imp 238 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3105 3132
imp 3067 3133
all 3134
spec 1384 112 1624
spec 3135 17 3136
spec 3029 5 3137
mp 1413 3138 1624
mp 1440 3139 1624
mp 2865 2970 3140
intro 3141
intro 3142
intro 3143
gen 3144
gen 3145
gen 3146
gen 3147
mp 1488 2835 3148
intro 3149
= 963 1452
imp 3151 89
all 3152
imp 3153 89
+ 1457 961
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 3162 89
imp 1449 3163
imp 3164 89
imp 3165 89
imp 255 3166
imp 3167 89
imp 3168 89
imp 238 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 1899 3178
imp 3179 89
imp 3180 89
all 3181
= 780 1929
imp 3183 89
all 3184
imp 3185 89
+ 1934 112
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 3194 89
imp 1927 3195
imp 3196 89
imp 3197 89
imp 255 3198
imp 3199 89
imp 3200 89
imp 238 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
= 963 2460
imp 3210 89
all 3211
imp 3212 89
+ 2465 961
= 17 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3213 3219
imp 3220 89
imp 3221 89
imp 2457 3222
imp 3223 89
imp 3224 89
imp 255 3225
imp 3226 89
imp 3227 89
imp 238 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3209 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 1229 3242
spec 1003 17 1624
spec 3243 1 3244
mp 1341 3245 1624
+ 112 269
s 3247
+ 3248 1
= 3249 2460
imp 3250 89
all 3251
imp 3252 89
+ 2465 3247
= 17 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3253 3259
imp 3260 89
imp 3261 89
imp 2457 3262
imp 3263 89
imp 3264 89
imp 255 3265
imp 3266 89
imp 3267 89
imp 238 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3209 104
imp 1957 3277
= 780 3039
imp 3279 89
all 3280
imp 3281 89
+ 3044 112
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 3290 89
imp 3037 3291
imp 3292 89
imp 3293 89
imp 255 3294
imp 3295 89
imp 3296 89
imp 238 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 104
imp 3067 3306
all 3307
spec 1276 112 1624
spec 3308 1 3309
spec 3278 17 3310
mp 1899 1624 1624
intro 3312
intro 3313
mp 3179 1624 3314
intro 3315
dne 3316
mp 1899 3311 3317
mp 1413 3318 1624
mp 3177 1624 1624
intro 3320
intro 3321
mp 3179 1624 3322
intro 3323
dne 3324
subst 3276 1 17 3319 3325
mp 2865 1624 3326
intro 3327
gen 3328
mp 3182 3246 3329
intro 3330
dne 3331
intro 3332
intro 3333
gen 3334
gen 3335
gen 3336
mp 1385 3150 3337
intro 3338
spec 1348 1 1624
mp 1276 1624 1624
intro 3341
intro 3342
mp 1347 3340 3343
intro 3344
dne 3345
gen 3346
mp 1350 3339 3347
intro 3348
imp 2390 104
imp 2738 3350
all 3351
all 3352
imp 3353 89
imp 1345 3354
imp 3355 89
imp 1348 3356
all 3357
imp 1108 104
imp 2815 3359
all 3360
all 3361
= 677 242
imp 3363 89
all 3364
imp 3365 89
+ 247 127
= 17 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 3374 89
imp 345 3375
imp 3376 89
imp 3377 89
imp 255 3378
imp 3379 89
imp 3380 89
imp 238 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 1078 104
imp 3389 3390
all 3391
all 3392
imp 3393 89
imp 3362 3394
imp 3395 89
ind 1348
= 17 1
spec 1109 1 1624
mp 1108 3399 1624
subst 2692 1 0 3400 2696
mp 2815 2816 1624
subst 3398 0 1 3401 3402
intro 3403
intro 3404
gen 3405
gen 3406
mp 3362 1624 3407
spec 1080 5 1624
mp 3389 3409 1624
subst 3398 51 1 2697 3410
intro 3411
intro 3412
gen 3413
gen 3414
mp 3393 3408 3415
intro 3416
mp 3396 3397 3417
mp 1345 1624 1624
intro 3419
intro 3420
mp 1347 1624 3421
intro 3422
dne 3423
mp 1345 1624 3424
= 112 8
imp 3426 89
imp 1996 3427
imp 3428 89
imp 3429 89
imp 1957 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3105 1231
imp 3438 89
imp 3439 89
imp 3067 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 1480 3448
spec 1244 17 1624
spec 3449 5 3450
mp 2738 3451 1624
= 112 17
v n12
= 258 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 313
all 3459
all 3460
all 3461
* 1190 5
s 3463
= 677 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 127
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
imp 3477 89
imp 3462 3478
imp 3479 89
imp 3480 89
imp 255 3481
imp 3482 89
imp 3483 89
imp 238 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
s 3454
= 258 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 313
all 3498
all 3499
all 3500
* 1441 5
s 3502
= 780 3503
imp 3504 89
all 3505
imp 3506 89
* 1 3503
+ 3508 112
= 17 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3507 3514
imp 3515 89
imp 3516 89
imp 3501 3517
imp 3518 89
imp 3519 89
imp 255 3520
imp 3521 89
imp 3522 89
imp 238 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
= 127 8
imp 3532 89
imp 3531 3533
imp 3534 89
imp 3535 89
imp 3492 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
= 1386 2460
imp 3544 89
all 3545
imp 3546 89
+ 2465 269
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3547 3553
imp 3554 89
imp 3555 89
imp 2457 3556
imp 3557 89
imp 3558 89
imp 255 3559
imp 3560 89
imp 3561 89
imp 238 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
v n13
= 258 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 313
all 3576
all 3577
all 3578
* 1958 5
s 3580
= 677 3581
imp 3582 89
all 3583
imp 3584 89
* 1 3581
+ 3586 127
= 17 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3585 3592
imp 3593 89
imp 3594 89
imp 3579 3595
imp 3596 89
imp 3597 89
imp 255 3598
imp 3599 89
imp 3600 89
imp 238 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
s 3571
= 258 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 313
all 3615
all 3616
all 3617
* 2449 5
s 3619
= 780 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 112
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
imp 3633 89
imp 3618 3634
imp 3635 89
imp 3636 89
imp 255 3637
imp 3638 89
imp 3639 89
imp 238 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 1231
imp 3649 89
imp 3650 89
imp 3609 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 2963 3659
spec 1244 127 1624
spec 3660 17 3661
mp 3570 3662 1624
= 127 112
= 269 127
= 630 1
+ 112 17
= 1351 1
= 1 269
refl 127
law 3670
subst 3669 127 8 1624 3671
= 2224 18
= 1 127
= 2127 3464
imp 3675 89
all 3676
imp 3677 89
+ 3469 630
= 17 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
imp 3686 89
imp 3462 3687
imp 3688 89
imp 3689 89
imp 255 3690
imp 3691 89
imp 3692 89
imp 238 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
= 2336 3581
imp 3702 89
all 3703
imp 3704 89
+ 3586 637
= 17 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3705 3711
imp 3712 89
imp 3713 89
imp 3579 3714
imp 3715 89
imp 3716 89
imp 255 3717
imp 3718 89
imp 3719 89
imp 238 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
= 780 3581
imp 3729 89
all 3730
imp 3731 89
+ 3586 112
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3732 3738
imp 3739 89
imp 3740 89
imp 3579 3741
imp 3742 89
imp 3743 89
imp 255 3744
imp 3745 89
imp 3746 89
imp 238 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
= 127 1
imp 3755 3756
imp 3728 3757
v n14
= 258 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 313
all 3764
all 3765
all 3766
* 2896 5
s 3768
= 677 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 127
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
imp 3782 89
imp 3767 3783
imp 3784 89
imp 3785 89
imp 255 3786
imp 3787 89
imp 3788 89
imp 238 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
= 780 3769
imp 3798 89
all 3799
imp 3800 89
+ 3774 112
= 17 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3801 3807
imp 3808 89
imp 3809 89
imp 3767 3810
imp 3811 89
imp 3812 89
imp 255 3813
imp 3814 89
imp 3815 89
imp 238 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 104
imp 3797 3825
all 3826
all 3827
s 3759
= 258 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 313
all 3834
all 3835
all 3836
* 2897 5
s 3838
= 677 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 127
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 89
imp 3837 3853
imp 3854 89
imp 3855 89
imp 255 3856
imp 3857 89
imp 3858 89
imp 238 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
= 780 3839
imp 3868 89
all 3869
imp 3870 89
+ 3844 112
= 17 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3871 3877
imp 3878 89
imp 3879 89
imp 3837 3880
imp 3881 89
imp 3882 89
imp 255 3883
imp 3884 89
imp 3885 89
imp 238 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 104
imp 3867 3895
all 3896
all 3897
imp 3898 89
imp 3828 3899
mp 3828 1624 1624
intro 3901
intro 3902
mp 3900 1624 3903
intro 3904
dne 3905
spec 3827 112 3906
spec 3758 5 3907
mp 3701 3908 1624
mp 3492 3909 1624
refl 112
law 3911
subst 3674 112 5 3910 3912
= 25 18
= 1386 3503
imp 3915 89
all 3916
imp 3917 89
+ 3508 269
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
imp 3501 3927
imp 3928 89
imp 3929 89
imp 255 3930
imp 3931 89
imp 3932 89
imp 238 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
= 2127 3620
imp 3942 89
all 3943
imp 3944 89
+ 3625 630
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3945 3951
imp 3952 89
imp 3953 89
imp 3618 3954
imp 3955 89
imp 3956 89
imp 255 3957
imp 3958 89
imp 3959 89
imp 238 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
= 112 1
imp 3648 3969
imp 3968 3970
mp 3898 1624 1624
intro 3972
intro 3973
mp 3900 1624 3974
intro 3975
dne 3976
spec 3897 17 3977
spec 3971 1 3978
mp 3941 3979 1624
mp 3531 3980 1624
subst 2281 17 1 3981 2574
refl 8
law 3983
subst 3914 1 17 3982 3984
subst 3673 5 112 3913 3985
subst 3668 8 127 3672 3986
subst 3666 3667 127 3987 1624
intro 3988
mp 3532 1624 1624
intro 3990
intro 3991
mp 3534 1624 3992
intro 3993
dne 3994
mp 3532 3989 3995
intro 3996
mp 3531 1624 1624
intro 3998
intro 3999
mp 3534 1624 4000
intro 4001
dne 4002
mp 3531 3997 4003
intro 4004
mp 3535 1624 1624
intro 4006
intro 4007
mp 3537 1624 4008
intro 4009
dne 4010
mp 3535 4005 4011
intro 4012
mp 3492 1624 1624
intro 4014
intro 4015
mp 3537 1624 4016
intro 4017
dne 4018
mp 3492 4013 4019
intro 4020
mp 3538 4021 1624
mp 3665 1624 4022
intro 4023
gen 4024
mp 3540 1624 4025
intro 4026
dne 4027
mp 3664 1624 4028
intro 4029
gen 4030
mp 3543 3663 4031
intro 4032
dne 4033
intro 4034
mp 3426 1624 1624
intro 4036
intro 4037
mp 3428 1624 4038
intro 4039
dne 4040
mp 3426 4035 4041
intro 4042
mp 1996 1624 1624
intro 4044
intro 4045
mp 3428 1624 4046
intro 4047
dne 4048
mp 1996 4043 4049
intro 4050
mp 3429 1624 1624
intro 4052
intro 4053
mp 3431 1624 4054
intro 4055
dne 4056
mp 3429 4051 4057
intro 4058
mp 1957 1624 1624
intro 4060
intro 4061
mp 3431 1624 4062
intro 4063
dne 4064
mp 1957 4059 4065
intro 4066
mp 3432 4067 1624
mp 3453 1624 4068
intro 4069
gen 4070
mp 3434 1624 4071
intro 4072
dne 4073
mp 37 1624 4074
intro 4075
gen 4076
mp 3437 3452 4077
intro 4078
dne 4079
intro 4080
intro 4081
gen 4082
gen 4083
mp 3353 3425 4084
intro 4085
intro 4086
gen 4087
mp 3358 3418 4088
mp 1349 3349 4089
intro 4090
imp 3437 89
imp 3105 3533
imp 4093 89
imp 4094 89
imp 3067 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
* 678 17
s 4104
= 7 4105
imp 4106 89
all 4107
imp 4108 89
* 1 4105
+ 4110 5
= 112 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4109 4116
imp 4117 89
imp 4118 89
all 4119
= 269 395
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 384 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
all 4130
spec 412 5 1624
spec 4131 1 4132
spec 410 112 4133
= 269 8
imp 4135 89
imp 3531 4136
imp 4137 89
imp 4138 89
imp 3492 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
* 1199 112
s 4148
= 7 4149
imp 4150 89
all 4151
imp 4152 89
* 1 4149
+ 4154 5
= 127 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4153 4160
imp 4161 89
imp 4162 89
all 4163
imp 862 89
all 4165
imp 4166 89
= 630 395
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 384 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
all 4177
spec 412 17 1624
spec 4178 5 4179
spec 4167 676 4180
= 630 8
imp 4182 89
imp 3648 4183
imp 4184 89
imp 4185 89
imp 3609 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
= 1386 3464
imp 4195 89
all 4196
imp 4197 89
+ 3469 269
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4198 4204
imp 4205 89
imp 4206 89
imp 3462 4207
imp 4208 89
imp 4209 89
imp 255 4210
imp 4211 89
imp 4212 89
imp 238 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
= 269 25
imp 4222 89
imp 3531 4223
imp 4224 89
imp 4225 89
imp 4221 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
spec 4192 5 1624
spec 4229 1 1624
= 269 231
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 229 4238
imp 4239 89
= 269 248
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 246 4245
imp 4246 89
= 805 271
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 268 4252
imp 4253 89
= 805 286
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 284 4259
imp 4260 89
= 805 304
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 302 4266
imp 4267 89
imp 4261 4268
imp 4254 4269
imp 1923 4270
all 4271
all 4272
all 4273
= 269 3187
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 3186 4279
imp 4280 89
imp 4281 89
imp 4274 4282
imp 4283 89
imp 4284 89
imp 4247 4285
imp 4286 89
imp 4287 89
imp 4240 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
spec 3065 112 1624
* 51 112
s 4295
= 223 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 0
= 127 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
* 239 112
s 4310
= 240 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 51
= 127 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
* 256 630
s 4325
= 169 4326
imp 4327 89
all 4328
imp 4329 89
* 1 4326
+ 4331 17
= 637 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4330 4337
imp 4338 89
* 257 630
s 4340
= 7 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 5
= 637 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
* 296 630
s 4355
= 295 4356
imp 4357 89
all 4358
imp 4359 89
* 1 4356
+ 4361 18
= 637 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4360 4367
imp 4368 89
imp 4354 4369
imp 4339 4370
imp 1154 4371
all 4372
all 4373
all 4374
* 1159 112
s 4376
= 169 4377
imp 4378 89
all 4379
imp 4380 89
* 1 4377
+ 4382 17
= 127 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4381 4388
imp 4389 89
imp 4390 89
imp 4375 4391
imp 4392 89
imp 4393 89
imp 4324 4394
imp 4395 89
imp 4396 89
imp 4309 4397
imp 4398 89
spec 4291 17 1624
mp 4309 1624 1624
mp 4324 1624 1624
+ 882 1
= 4403 2449
imp 4404 89
all 4405
imp 4406 89
* 676 637
s 4408
= 780 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 112
= 805 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
* 882 637
s 4423
= 7 4424
imp 4425 89
all 4426
imp 4427 89
* 1 4424
+ 4429 5
= 805 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4428 4435
imp 4436 89
s 135
+ 4438 1
* 1120 637
s 4440
= 4439 4441
imp 4442 89
all 4443
imp 4444 89
* 1 4441
+ 4446 135
= 805 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4445 4452
imp 4453 89
imp 4437 4454
imp 4422 4455
imp 4407 4456
+ 964 1
= 4458 2897
imp 4459 89
all 4460
imp 4461 89
* 678 805
s 4463
= 169 4464
imp 4465 89
all 4466
imp 4467 89
* 1 4464
+ 4469 17
= 838 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4468 4475
imp 4476 89
* 964 805
s 4478
= 7 4479
imp 4480 89
all 4481
imp 4482 89
* 1 4479
+ 4484 5
= 838 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
* 965 805
s 4493
= 295 4494
imp 4495 89
all 4496
imp 4497 89
* 1 4494
+ 4499 18
= 838 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4498 4505
imp 4506 89
imp 4492 4507
imp 4477 4508
imp 4462 4509
all 4510
s 3493
= 258 4512
imp 4513 89
all 4514
imp 4515 89
* 256 838
s 4517
= 169 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 17
= 1919 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
* 257 838
s 4532
= 7 4533
imp 4534 89
all 4535
imp 4536 89
* 1 4533
+ 4538 5
= 1919 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4537 4544
imp 4545 89
* 296 838
s 4547
= 295 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 18
= 1919 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 4546 4561
imp 4531 4562
imp 4516 4563
all 4564
all 4565
spec 4566 17 1624
spec 4511 5 4567
spec 4457 1 4568
+ 838 1
= 4570 1441
imp 4571 89
all 4572
imp 4573 89
= 4403 1919
imp 4575 89
all 4576
imp 4577 89
+ 1919 1
= 4579 5
imp 4580 89
all 4581
imp 4582 89
= 4403 5
imp 4584 89
all 4585
imp 4586 89
imp 4583 4587
imp 4578 4588
= 4458 17
imp 4590 89
all 4591
imp 4592 89
= 4458 5
imp 4594 89
all 4595
imp 4596 89
imp 108 4597
imp 4593 4598
all 4599
s 168
spec 125 4601 1624
spec 4600 805 4602
spec 4589 952 4603
mp 1154 4604 1624
+ 1190 1
= 4606 1441
imp 4607 89
all 4608
imp 4609 89
= 4570 1190
imp 4611 89
all 4612
imp 4613 89
= 4579 1958
imp 4615 89
all 4616
imp 4617 89
+ 1958 1
= 4619 5
imp 4620 89
all 4621
imp 4622 89
imp 4623 4583
imp 4618 4624
+ 2895 1
= 4626 17
imp 4627 89
all 4628
imp 4629 89
= 4626 5
imp 4631 89
all 4632
imp 4633 89
imp 108 4634
imp 4630 4635
all 4636
spec 125 805 1624
spec 4637 951 4638
spec 4625 952 4639
spec 102 805 1624
mp 4614 4640 4641
= 4606 1190
imp 4643 89
all 4644
imp 4645 89
= 4619 1958
imp 4647 89
all 4648
imp 4649 89
imp 4623 4623
imp 4650 4651
+ 2896 1
= 4653 17
imp 4654 89
all 4655
imp 4656 89
= 4653 5
imp 4658 89
all 4659
imp 4660 89
imp 108 4661
imp 4657 4662
all 4663
spec 125 951 1624
spec 4664 951 4665
spec 4652 952 4666
spec 92 951 1624
mp 4646 4667 4668
spec 102 951 1624
mp 4610 4669 4670
mp 4610 4642 4671
mp 4574 4605 4672
mp 1445 4569 4673
mp 4339 4674 1624
mp 4354 4675 1624
intro 4676
intro 4677
intro 4678
gen 4679
gen 4680
gen 4681
mp 4375 1624 4682
mp 4390 4683 1624
intro 4684
mp 4393 4402 4685
intro 4686
mp 4396 4401 4687
intro 4688
mp 4399 4400 4689
intro 4690
mp 4293 4294 4691
intro 4692
mp 3067 1624 4693
imp 1962 4270
all 4695
all 4696
all 4697
= 169 1968
imp 4699 89
all 4700
imp 4701 89
+ 1973 17
= 269 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4702 4708
imp 4709 89
imp 4710 89
imp 4698 4711
imp 4712 89
imp 4713 89
imp 4247 4714
imp 4715 89
imp 4716 89
imp 4240 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
spec 3103 112 1624
imp 1194 4371
all 4724
all 4725
all 4726
imp 4727 4163
imp 4728 89
imp 4729 89
imp 4324 4730
imp 4731 89
imp 4732 89
imp 4309 4733
imp 4734 89
spec 4720 17 1624
= 4403 1958
imp 4737 89
all 4738
imp 4739 89
imp 4623 4587
imp 4740 4741
spec 4600 951 4602
spec 4742 952 4743
mp 1194 4744 1624
mp 4610 4745 4670
mp 1445 4569 4746
mp 4339 4747 1624
mp 4354 4748 1624
intro 4749
intro 4750
intro 4751
gen 4752
gen 4753
gen 4754
mp 4727 1624 4755
mp 4162 4756 1624
intro 4757
mp 4729 4402 4758
intro 4759
mp 4732 4401 4760
intro 4761
mp 4735 4736 4762
intro 4763
mp 4722 4723 4764
intro 4765
mp 3105 1624 4766
* 1450 112
s 4768
= 295 4769
imp 4770 89
all 4771
imp 4772 89
* 1 4769
+ 4774 18
= 127 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4773 4780
imp 4781 89
= 1386 4769
imp 4783 89
all 4784
imp 4785 89
+ 4774 269
= 127 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4786 4792
imp 4793 89
* 2458 127
s 4795
= 2127 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 630
= 269 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
= 7 4796
imp 4810 89
all 4811
imp 4812 89
+ 4801 5
= 269 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4813 4819
imp 4820 89
= 269 1
imp 4821 4822
imp 4809 4823
* 2906 269
s 4825
= 169 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 17
= 630 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
= 7 4826
imp 4840 89
all 4841
imp 4842 89
+ 4831 5
= 630 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4843 4849
imp 4850 89
imp 4851 104
imp 4839 4852
all 4853
= 7 4326
imp 4855 89
all 4856
imp 4857 89
+ 4331 5
= 637 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4858 4864
imp 4865 89
imp 4866 104
imp 4339 4867
all 4868
all 4869
= 805 732
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 731 4875
imp 4876 89
imp 4877 104
imp 4254 4878
all 4879
all 4880
all 4881
spec 745 112 1624
spec 4882 17 4883
spec 4870 964 4884
spec 4854 127 4885
spec 4824 8 4886
mp 4794 4887 1624
+ 1199 1
= 4889 1199
imp 4890 89
all 4891
imp 4892 89
+ 1111 1
= 4894 1111
imp 4895 89
all 4896
imp 4897 89
* 873 127
s 4899
= 780 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 112
= 269 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
* 1111 127
s 4914
= 7 4915
imp 4916 89
all 4917
imp 4918 89
* 1 4915
+ 4920 5
= 269 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4919 4926
imp 4927 89
= 4439 4796
imp 4929 89
all 4930
imp 4931 89
+ 4801 135
= 269 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4932 4938
imp 4939 89
imp 4928 4940
imp 4913 4941
imp 4898 4942
+ 952 1
= 4944 952
imp 4945 89
all 4946
imp 4947 89
* 951 269
s 4949
= 169 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 17
= 630 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
* 952 269
s 4964
= 7 4965
imp 4966 89
all 4967
imp 4968 89
* 1 4965
+ 4970 5
= 630 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4969 4976
imp 4977 89
= 295 4826
imp 4979 89
all 4980
imp 4981 89
+ 4831 18
= 630 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4982 4988
imp 4989 89
imp 4978 4990
imp 4963 4991
imp 4948 4992
all 4993
imp 1445 4371
all 4995
all 4996
spec 4997 269 1624
spec 4994 5 4998
spec 4943 1 4999
spec 92 964 1624
mp 4893 5000 5001
mp 4390 5002 1624
mp 4162 5003 1624
mp 4782 4888 5004
mp 3532 4767 5005
intro 5006
mp 4094 4694 5007
intro 5008
mp 4097 4233 5009
intro 5010
mp 4231 4232 5011
intro 5012
mp 4194 1624 5013
intro 5014
gen 5015
mp 4164 4181 5016
intro 5017
dne 5018
mp 4147 1624 5019
intro 5020
gen 5021
mp 4120 4134 5022
intro 5023
dne 5024
intro 5025
mp 1135 1624 1624
intro 5027
intro 5028
mp 1137 1624 5029
intro 5030
dne 5031
mp 1135 5026 5032
intro 5033
mp 1119 1624 1624
intro 5035
intro 5036
mp 1137 1624 5037
intro 5038
dne 5039
mp 1119 5034 5040
intro 5041
mp 1138 1624 1624
intro 5043
intro 5044
mp 1140 1624 5045
intro 5046
dne 5047
mp 1138 5042 5048
intro 5049
mp 255 1624 1624
intro 5051
intro 5052
mp 1140 1624 5053
intro 5054
dne 5055
mp 255 5050 5056
intro 5057
mp 1141 1624 1624
intro 5059
intro 5060
mp 1143 1624 5061
intro 5062
dne 5063
mp 1141 5058 5064
intro 5065
mp 238 1624 1624
intro 5067
intro 5068
mp 1143 1624 5069
intro 5070
dne 5071
mp 238 5066 5072
intro 5073
mp 1144 5074 1624
mp 4103 1624 5075
intro 5076
gen 5077
mp 1146 1624 5078
intro 5079
dne 5080
mp 4092 1624 5081
intro 5082
gen 5083
mp 1149 1624 5084
intro 5085
dne 5086
intro 5087
gen 5088
gen 5089
mp 1245 4091 5090
intro 5091
= 5 0
* 51 17
s 5094
= 677 5095
imp 5096 89
all 5097
imp 5098 89
* 1 5095
+ 5100 127
= 112 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5099 5106
imp 5107 89
= 7 5095
imp 5109 89
all 5110
imp 5111 89
+ 5100 5
= 112 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5112 5118
imp 5119 89
imp 5120 3969
imp 5108 5121
= 169 4296
imp 5123 89
all 5124
imp 5125 89
+ 4301 17
= 127 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
= 7 4296
imp 5135 89
all 5136
imp 5137 89
+ 4301 5
= 127 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5138 5144
imp 5145 89
imp 5146 104
imp 5134 5147
all 5148
= 630 271
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 268 5154
imp 5155 89
= 630 732
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 731 5161
imp 5162 89
imp 5163 104
imp 5156 5164
all 5165
all 5166
all 5167
spec 745 5 1624
spec 5168 1 5169
spec 743 0 5170
spec 5149 17 5171
spec 5122 0 5172
mp 1093 5173 1624
mp 238 5174 1624
intro 5175
mp 1093 1624 1624
intro 5177
intro 5178
mp 1095 1624 5179
intro 5180
dne 5181
mp 1093 5176 5182
intro 5183
mp 317 1624 1624
intro 5185
intro 5186
mp 1095 1624 5187
intro 5188
dne 5189
mp 317 5184 5190
intro 5191
mp 1096 1624 1624
intro 5193
intro 5194
mp 1098 1624 5195
intro 5196
dne 5197
mp 1096 5192 5198
intro 5199
mp 1098 1624 5053
intro 5201
dne 5202
mp 255 5200 5203
intro 5204
mp 1099 1624 1624
intro 5206
intro 5207
mp 1101 1624 5208
intro 5209
dne 5210
mp 1099 5205 5211
intro 5212
mp 1101 1624 5069
intro 5214
dne 5215
mp 238 5213 5216
intro 5217
mp 1102 5218 1624
mp 2763 1624 5219
intro 5220
gen 5221
mp 1104 1624 5222
intro 5223
dne 5224
mp 5093 1624 5225
intro 5226
gen 5227
mp 1107 1624 5228
intro 5229
dne 5230
intro 5231
gen 5232
mp 1110 5092 5233
intro 5234
= 5 51
= 17 51
* 239 17
s 5238
= 677 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 127
= 112 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
= 7 5239
imp 5253 89
all 5254
imp 5255 89
+ 5244 5
= 112 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5256 5262
imp 5263 89
imp 5264 3969
imp 5252 5265
= 169 4311
imp 5267 89
all 5268
imp 5269 89
+ 4316 17
= 127 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5270 5276
imp 5277 89
= 7 4311
imp 5279 89
all 5280
imp 5281 89
+ 4316 5
= 127 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5282 5288
imp 5289 89
imp 5290 104
imp 5278 5291
all 5292
spec 743 51 5170
spec 5293 17 5294
spec 5266 51 5295
mp 1063 5296 1624
mp 255 5297 1624
intro 5298
mp 1063 1624 1624
intro 5300
intro 5301
mp 1065 1624 5302
intro 5303
dne 5304
mp 1063 5299 5305
intro 5306
mp 345 1624 1624
intro 5308
intro 5309
mp 1065 1624 5310
intro 5311
dne 5312
mp 345 5307 5313
intro 5314
mp 1066 1624 1624
intro 5316
intro 5317
mp 1068 1624 5318
intro 5319
dne 5320
mp 1066 5315 5321
intro 5322
mp 1068 1624 5053
intro 5324
dne 5325
mp 255 5323 5326
intro 5327
mp 1069 1624 1624
intro 5329
intro 5330
mp 1071 1624 5331
intro 5332
dne 5333
mp 1069 5328 5334
intro 5335
mp 1071 1624 5069
intro 5337
dne 5338
mp 238 5336 5339
intro 5340
mp 1072 5341 1624
mp 5237 1624 5342
intro 5343
gen 5344
mp 1074 1624 5345
intro 5346
dne 5347
mp 5236 1624 5348
intro 5349
gen 5350
mp 1077 1624 5351
intro 5352
dne 5353
intro 5354
gen 5355
mp 1081 5235 5356
intro 5357
+ 676 17
+ 5359 1
= 5360 135
imp 5361 89
all 5362
imp 5363 89
= 1041 5359
imp 5365 89
all 5366
imp 5367 89
+ 269 112
s 5369
+ 5370 1
+ 678 112
= 5371 5372
imp 5373 89
all 5374
imp 5375 89
+ 5372 1
= 5377 5
imp 5378 89
all 5379
imp 5380 89
= 5371 5
imp 5382 89
all 5383
imp 5384 89
imp 5381 5385
imp 5376 5386
+ 630 127
s 5388
+ 5389 1
= 5390 17
imp 5391 89
all 5392
imp 5393 89
= 5390 5
imp 5395 89
all 5396
imp 5397 89
imp 108 5398
imp 5394 5399
all 5400
+ 256 5
spec 125 4438 1624
spec 5401 5402 5403
spec 5387 25 5404
= 4438 5402
= 1040 1
imp 5407 5385
spec 110 4438 1624
spec 5408 5402 5409
= 1 5359
s 128
= 677 5412
spec 11 112 1624
spec 5413 5 5414
refl 5402
law 5416
subst 5411 5402 4438 5415 5417
mp 5406 5410 5418
mp 5368 5405 5419
= 1386 127
imp 5421 89
all 5422
imp 5423 89
= 5377 2768
imp 5425 89
all 5426
imp 5427 89
imp 121 5428
imp 5424 5429
= 2127 269
imp 5431 89
all 5432
imp 5433 89
+ 1159 17
+ 5435 1
= 5436 593
imp 5437 89
all 5438
imp 5439 89
imp 108 5440
imp 5434 5441
all 5442
= 2336 112
imp 5444 89
all 5445
imp 5446 89
+ 873 17
+ 5448 1
= 5449 135
imp 5450 89
all 5451
imp 5452 89
imp 108 5453
imp 5447 5454
all 5455
all 5456
spec 144 256 1624
spec 5457 17 5458
spec 5443 5 5459
spec 5430 1 5460
mp 1039 5461 1624
mp 108 5462 1624
mp 5364 5420 5463
intro 5464
intro 5465
gen 5466
gen 5467
gen 5468
gen 5469
mp 1051 5358 5470
intro 5471
imp 1034 1007
all 5473
imp 1108 89
all 5475
imp 5476 89
ind 1034
spec 5475 0 1624
mp 332 5479 1624
intro 5480
mp 5477 5478 5481
spec 1007 1 1624
intro 5483
gen 5484
mp 5474 5482 5485
mp 1035 5472 5486
intro 5487
imp 1150 89
all 5489
imp 5490 89
imp 1007 5491
all 5492
imp 1078 89
all 5494
imp 5495 89
ind 1007
spec 5494 51 1624
mp 360 5498 1624
intro 5499
mp 5496 5497 5500
imp 2390 89
all 5502
imp 5503 89
imp 3182 89
imp 1341 5505
spec 1003 5 1624
spec 5506 1 5507
mp 912 5508 1624
imp 1480 89
all 5510
imp 5511 89
spec 5510 13 1624
mp 995 1624 1624
intro 5514
intro 5515
mp 997 1624 5516
intro 5517
dne 5518
mp 995 5513 5519
intro 5520
mp 5512 1624 5521
intro 5522
gen 5523
mp 1000 5509 5524
intro 5525
dne 5526
mp 5504 1624 5527
intro 5528
gen 5529
mp 1006 1624 5530
intro 5531
dne 5532
intro 5533
gen 5534
mp 5493 5501 5535
mp 1008 5488 5536
intro 5537
= 3249 1452
imp 5539 89
all 5540
imp 5541 89
+ 1457 3247
= 17 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
imp 5550 89
imp 1449 5551
imp 5552 89
imp 5553 89
imp 255 5554
imp 5555 89
imp 5556 89
imp 238 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 1899 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
+ 112 630
s 5572
+ 5573 1
= 5574 2460
imp 5575 89
all 5576
imp 5577 89
+ 2465 5572
= 17 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5578 5584
imp 5585 89
imp 5586 89
imp 2457 5587
imp 5588 89
imp 5589 89
imp 255 5590
imp 5591 89
imp 5592 89
imp 238 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 3209 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
+ 112 637
s 5608
+ 5609 1
= 5610 2908
imp 5611 89
all 5612
imp 5613 89
+ 2913 5608
= 17 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5614 5620
imp 5621 89
imp 5622 89
imp 2905 5623
imp 5624 89
imp 5625 89
imp 255 5626
imp 5627 89
imp 5628 89
imp 238 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 3305 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
spec 5641 1 1624
= 127 231
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 229 5649
imp 5650 89
= 127 248
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 246 5656
imp 5657 89
= 637 271
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 268 5663
imp 5664 89
= 637 286
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 284 5670
imp 5671 89
= 637 304
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 302 5677
imp 5678 89
imp 5672 5679
imp 5665 5680
imp 1154 5681
all 5682
all 5683
all 5684
= 169 1161
imp 5686 89
all 5687
imp 5688 89
+ 1166 17
= 127 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5689 5695
imp 5696 89
imp 5697 89
imp 5685 5698
imp 5699 89
imp 5700 89
imp 5658 5701
imp 5702 89
imp 5703 89
imp 5651 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
spec 3207 17 1624
= 223 5095
imp 5711 89
all 5712
imp 5713 89
+ 5100 0
= 112 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
= 240 5239
imp 5723 89
all 5724
imp 5725 89
+ 5244 51
= 112 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5726 5732
imp 5733 89
= 169 517
imp 5735 89
all 5736
imp 5737 89
* 1 517
+ 5739 17
= 630 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5738 5745
imp 5746 89
* 257 269
s 5748
= 7 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 5
= 630 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
* 296 269
s 5763
= 295 5764
imp 5765 89
all 5766
imp 5767 89
* 1 5764
+ 5769 18
= 630 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5768 5775
imp 5776 89
imp 5762 5777
imp 5747 5778
imp 916 5779
all 5780
all 5781
all 5782
imp 5783 4119
imp 5784 89
imp 5785 89
imp 5734 5786
imp 5787 89
imp 5788 89
imp 5722 5789
imp 5790 89
spec 5707 5 1624
mp 5722 1624 1624
mp 5734 1624 1624
= 4403 1190
imp 5795 89
all 5796
imp 5797 89
* 676 630
s 5799
= 780 5800
imp 5801 89
all 5802
imp 5803 89
* 1 5800
+ 5805 112
= 637 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5804 5811
imp 5812 89
* 882 630
s 5814
= 7 5815
imp 5816 89
all 5817
imp 5818 89
* 1 5815
+ 5820 5
= 637 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5819 5826
imp 5827 89
* 1120 630
s 5829
= 4439 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 135
= 637 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
imp 5828 5843
imp 5813 5844
imp 5798 5845
= 4458 1958
imp 5847 89
all 5848
imp 5849 89
* 678 637
s 5851
= 169 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 17
= 805 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
* 964 637
s 5866
= 7 5867
imp 5868 89
all 5869
imp 5870 89
* 1 5867
+ 5872 5
= 805 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5871 5878
imp 5879 89
* 965 637
s 5881
= 295 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 18
= 805 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
imp 5880 5895
imp 5865 5896
imp 5850 5897
all 5898
* 256 805
s 5900
= 169 5901
imp 5902 89
all 5903
imp 5904 89
* 1 5901
+ 5906 17
= 838 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5905 5912
imp 5913 89
* 257 805
s 5915
= 7 5916
imp 5917 89
all 5918
imp 5919 89
* 1 5916
+ 5921 5
= 838 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 5920 5927
imp 5928 89
* 296 805
s 5930
= 295 5931
imp 5932 89
all 5933
imp 5934 89
* 1 5931
+ 5936 18
= 838 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5935 5942
imp 5943 89
imp 5929 5944
imp 5914 5945
imp 3071 5946
all 5947
all 5948
spec 5949 17 1624
spec 5899 5 5950
spec 5846 1 5951
+ 805 1
= 5953 951
imp 5954 89
all 5955
imp 5956 89
= 4403 838
imp 5958 89
all 5959
imp 5960 89
= 4570 5
imp 5962 89
all 5963
imp 5964 89
imp 5965 4587
imp 5961 5966
spec 4600 637 4602
spec 5967 873 5968
mp 916 5969 1624
spec 102 637 1624
mp 5957 5970 5971
mp 1280 5952 5972
mp 5747 5973 1624
mp 5762 5974 1624
intro 5975
intro 5976
intro 5977
gen 5978
gen 5979
gen 5980
mp 5783 1624 5981
mp 4118 5982 1624
intro 5983
mp 5785 5794 5984
intro 5985
mp 5788 5793 5986
intro 5987
mp 5791 5792 5988
intro 5989
mp 5709 5710 5990
intro 5991
mp 3209 1624 5992
= 169 1441
imp 5994 89
all 5995
imp 5996 89
imp 646 402
imp 5997 5998
all 5999
all 6000
imp 6001 89
imp 5586 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
= 169 2449
imp 6010 89
all 6011
imp 6012 89
imp 6013 815
all 6014
all 6015
imp 6016 89
imp 2948 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 847 402
imp 798 6026
all 6027
all 6028
imp 6029 89
imp 794 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
all 6038
= 1919 807
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 804 6044
imp 6045 89
imp 6046 402
imp 798 6047
all 6048
all 6049
imp 6050 89
imp 794 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
all 6059
all 6060
spec 830 17 1624
spec 6061 5 6062
spec 6039 882 6063
spec 6025 2224 6064
+ 127 637
s 6066
+ 6067 1
= 6068 2908
imp 6069 89
all 6070
imp 6071 89
+ 2913 6066
= 17 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
imp 6080 89
imp 2905 6081
imp 6082 89
imp 6083 89
imp 255 6084
imp 6085 89
imp 6086 89
imp 238 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 4516 313
all 6096
all 6097
all 6098
+ 269 805
s 6100
+ 6101 1
s 1441
* 6103 5
s 6104
= 6102 6105
imp 6106 89
all 6107
imp 6108 89
* 1 6105
+ 6110 6100
= 17 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6109 6116
imp 6117 89
imp 6118 89
imp 6099 6119
imp 6120 89
imp 6121 89
imp 255 6122
imp 6123 89
imp 6124 89
imp 238 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
= 112 231
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 229 6138
imp 6139 89
= 112 248
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 246 6145
imp 6146 89
= 630 286
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 284 6152
imp 6153 89
= 630 304
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 302 6159
imp 6160 89
imp 6154 6161
imp 5156 6162
imp 2901 6163
all 6164
all 6165
all 6166
= 112 6073
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6072 6172
imp 6173 89
imp 6174 89
imp 6167 6175
imp 6176 89
imp 6177 89
imp 6147 6178
imp 6179 89
imp 6180 89
imp 6140 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
spec 6131 5 1624
spec 6184 1 1624
* 51 127
s 6189
= 223 6190
imp 6191 89
all 6192
imp 6193 89
* 1 6190
+ 6195 0
= 269 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6194 6201
imp 6202 89
= 223 1111
imp 6204 89
all 6205
imp 6206 89
= 223 952
imp 6208 89
all 6209
imp 6210 89
* 51 269
s 6212
= 7 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 5
= 630 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
imp 6226 5120
imp 6211 6227
spec 6000 0 1624
spec 6228 0 6229
spec 336 1159 1624
mp 6207 6230 6231
mp 6203 6232 1624
mp 238 1624 6233
* 239 127
s 6235
= 240 6236
imp 6237 89
all 6238
imp 6239 89
* 1 6236
+ 6241 51
= 269 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6240 6247
imp 6248 89
= 240 1111
imp 6250 89
all 6251
imp 6252 89
= 240 952
imp 6254 89
all 6255
imp 6256 89
* 239 269
s 6258
= 7 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 5
= 630 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
imp 6272 5264
imp 6257 6273
spec 6000 51 1624
spec 6274 51 6275
= 223 873
imp 6277 89
all 6278
imp 6279 89
imp 421 2264
spec 175 51 1624
spec 6281 1159 6282
spec 336 630 1624
mp 6280 6283 6284
mp 6253 6276 6285
mp 6249 6286 1624
mp 255 1624 6287
= 17 838
imp 6289 89
* 296 637
s 6291
= 295 6292
imp 6293 89
all 6294
imp 6295 89
* 1 6292
+ 6297 18
= 805 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6296 6303
imp 6304 89
+ 296 1
= 6306 2449
imp 6307 89
all 6308
imp 6309 89
+ 1120 1
= 6311 2897
imp 6312 89
all 6313
imp 6314 89
* 1120 805
s 6316
= 7 6317
imp 6318 89
all 6319
imp 6320 89
* 1 6317
+ 6322 5
= 838 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6321 6328
imp 6329 89
* 1120 269
s 6331
= 7 6332
imp 6333 89
all 6334
imp 6335 89
* 1 6332
+ 6337 5
= 630 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6336 6343
imp 6344 89
imp 6330 6345
imp 6315 6346
= 169 4512
imp 6348 89
all 6349
imp 6350 89
* 168 838
s 6352
= 7 6353
imp 6354 89
all 6355
imp 6356 89
* 1 6353
+ 6358 5
= 1919 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6357 6364
imp 6365 89
imp 6366 646
imp 6351 6367
all 6368
spec 6369 4601 1624
spec 6347 8 6370
= 6311 6
imp 6372 89
all 6373
imp 6374 89
imp 4587 6375
spec 175 4601 1624
spec 6376 1190 6377
mp 1962 6378 1624
mp 6310 6371 6379
* 257 637
s 6381
= 7 6382
imp 6383 89
all 6384
imp 6385 89
* 1 6382
+ 6387 5
= 805 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6386 6393
imp 6394 89
* 256 637
s 6396
= 169 6397
imp 6398 89
all 6399
imp 6400 89
* 1 6397
+ 6402 17
= 805 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6401 6408
imp 6409 89
= 4403 2896
imp 6411 89
all 6412
imp 6413 89
* 676 805
s 6415
= 780 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 112
= 838 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
* 882 805
s 6430
= 7 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 5
= 838 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
= 4439 6317
imp 6445 89
all 6446
imp 6447 89
+ 6322 135
= 838 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6448 6454
imp 6455 89
imp 6444 6456
imp 6429 6457
imp 6414 6458
= 4458 3493
imp 6460 89
all 6461
imp 6462 89
* 678 838
s 6464
= 169 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 17
= 1919 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
* 964 838
s 6479
= 7 6480
imp 6481 89
all 6482
imp 6483 89
* 1 6480
+ 6485 5
= 1919 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6484 6491
imp 6492 89
* 965 838
s 6494
= 295 6495
imp 6496 89
all 6497
imp 6498 89
* 1 6495
+ 6500 18
= 1919 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6499 6506
imp 6507 89
imp 6493 6508
imp 6478 6509
imp 6463 6510
all 6511
* 256 1919
s 6513
= 169 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 17
= 2895 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6518 6525
imp 6526 89
* 257 1919
s 6528
= 7 6529
imp 6530 89
all 6531
imp 6532 89
* 1 6529
+ 6534 5
= 2895 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6533 6540
imp 6541 89
* 296 1919
s 6543
= 295 6544
imp 6545 89
all 6546
imp 6547 89
* 1 6544
+ 6549 18
= 2895 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6548 6555
imp 6556 89
imp 6542 6557
imp 6527 6558
imp 3614 6559
all 6560
all 6561
spec 6562 17 1624
spec 6512 5 6563
spec 6459 1 6564
mp 1962 6565 1624
= 780 2449
imp 6567 89
all 6568
imp 6569 89
all 6369
s 3610
= 169 6572
imp 6573 89
all 6574
imp 6575 89
* 168 1919
s 6577
= 7 6578
imp 6579 89
all 6580
imp 6581 89
* 1 6578
+ 6583 5
= 2895 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6582 6589
imp 6590 89
imp 6591 814
imp 6576 6592
all 6593
all 6594
= 677 2897
imp 6596 89
all 6597
imp 6598 89
* 676 269
s 6600
= 7 6601
imp 6602 89
all 6603
imp 6604 89
* 1 6601
+ 6606 5
= 630 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6605 6612
imp 6613 89
= 7 6416
imp 6615 89
all 6616
imp 6617 89
+ 6421 5
= 838 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6618 6624
imp 6625 89
imp 6614 6626
imp 6599 6627
imp 6595 6628
s 3829
= 169 6630
imp 6631 89
all 6632
imp 6633 89
* 168 2895
s 6635
= 7 6636
imp 6637 89
all 6638
imp 6639 89
* 1 6636
+ 6641 5
= 3454 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6640 6647
imp 6648 89
imp 6649 847
imp 6634 6650
all 6651
all 6652
imp 646 6366
imp 6351 6654
imp 6653 6655
all 6656
* 168 3454
s 6658
= 7 6659
imp 6660 89
all 6661
imp 6662 89
* 1 6659
+ 6664 5
= 3571 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6663 6670
imp 6671 89
imp 6672 6366
imp 629 6673
all 6674
all 6675
imp 814 6591
imp 855 6677
imp 6676 6678
all 6679
all 6680
* 168 3571
s 6682
= 7 6683
imp 6684 89
all 6685
imp 6686 89
* 1 6683
+ 6688 5
= 3759 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6687 6694
imp 6695 89
= 2895 639
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 636 6701
imp 6702 89
imp 6696 6703
imp 629 6704
all 6705
all 6706
= 838 758
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 756 6712
imp 6713 89
imp 6714 6649
imp 855 6715
imp 6707 6716
all 6717
all 6718
all 6719
* 168 3759
s 6721
= 7 6722
imp 6723 89
all 6724
imp 6725 89
v n15
* 1 6722
+ 6728 5
= 6727 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6726 6734
imp 6735 89
imp 6736 646
imp 629 6737
all 6738
all 6739
imp 862 6672
imp 855 6741
imp 6740 6742
all 6743
all 6744
all 6745
all 6746
v n16
= 6748 840
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 837 6753
imp 6754 89
imp 6755 646
imp 629 6756
all 6757
all 6758
= 3759 639
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 636 6764
imp 6765 89
imp 862 6766
imp 855 6767
imp 6759 6768
all 6769
all 6770
all 6771
all 6772
all 6773
spec 871 637 1624
spec 6774 630 6775
spec 6747 127 6776
spec 6720 112 6777
spec 6681 1441 6778
spec 6657 17 6779
spec 6629 5 6780
mp 6571 6781 1624
= 780 257
imp 6783 89
all 6784
imp 6785 89
= 677 882
imp 6787 89
all 6788
imp 6789 89
imp 4587 1555
imp 6790 6791
= 1386 17
imp 6793 89
all 6794
imp 6795 89
imp 108 1617
imp 6796 6797
all 6798
spec 125 168 1624
spec 6799 4601 6800
spec 6792 1441 6801
spec 102 168 1624
mp 6786 6802 6803
mp 2453 6804 1624
mp 6570 6782 6805
mp 278 6806 1624
mp 6410 6566 6807
= 4403 2897
imp 6809 89
all 6810
imp 6811 89
* 882 269
s 6813
= 7 6814
imp 6815 89
all 6816
imp 6817 89
* 1 6814
+ 6819 5
= 630 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6818 6825
imp 6826 89
imp 6827 6444
imp 6812 6828
imp 6595 6829
spec 6657 168 6779
spec 6830 1 6831
mp 6571 6832 1624
mp 2453 6833 1624
mp 293 6834 1624
mp 6395 6808 6835
mp 6305 6380 6836
intro 6837
= 780 1919
imp 6839 89
all 6840
imp 6841 89
= 4403 6
imp 6843 89
all 6844
imp 6845 89
imp 1555 6846
spec 175 168 1624
spec 6847 838 6848
= 113 1919
imp 6850 89
all 6851
imp 6852 89
imp 3969 89
imp 6854 1555
imp 750 6855
spec 210 17 1624
spec 6856 838 6857
= 780 1958
imp 6859 89
all 6860
imp 6861 89
= 677 6
imp 6863 89
all 6864
imp 6865 89
imp 6866 750
spec 444 17 1624
spec 6867 838 6868
imp 6846 1555
spec 444 168 1624
spec 6870 1190 6871
mp 2453 6872 1624
mp 6862 6869 6873
mp 6853 6858 6874
mp 6290 6875 1624
mp 6842 6849 6876
mp 1962 6838 6877
mp 311 1624 6878
intro 6879
s 3667
+ 6881 1
s 2566
* 6883 269
s 6884
= 6882 6885
imp 6886 89
all 6887
imp 6888 89
* 1 6885
+ 6890 3667
= 630 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6889 6896
imp 6897 89
subst 2281 17 838 1624 2574
+ 5 17
s 6900
+ 6901 1
s 2897
* 6903 269
s 6904
= 6902 6905
imp 6906 89
all 6907
imp 6908 89
* 1 6905
+ 6910 6900
= 630 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6909 6916
imp 6917 89
* 1958 127
s 6919
= 169 6920
imp 6921 89
all 6922
imp 6923 89
* 1 6920
+ 6925 17
= 269 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6924 6931
imp 6932 89
= 2127 6920
imp 6934 89
all 6935
imp 6936 89
+ 6925 630
= 269 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6937 6943
imp 6944 89
* 2896 269
s 6946
= 2336 6947
imp 6948 89
all 6949
imp 6950 89
* 1 6947
+ 6952 637
= 630 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6951 6958
imp 6959 89
= 7 6947
imp 6961 89
all 6962
imp 6963 89
+ 6952 5
= 630 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6972 3666
imp 6960 6973
* 3493 630
s 6975
= 169 6976
imp 6977 89
all 6978
imp 6979 89
* 1 6976
+ 6981 17
= 637 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6980 6987
imp 6988 89
= 7 6976
imp 6990 89
all 6991
imp 6992 89
+ 6981 5
= 637 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6993 6999
imp 7000 89
imp 7001 104
imp 6989 7002
all 7003
= 7 6397
imp 7005 89
all 7006
imp 7007 89
+ 6402 5
= 805 7009
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 7008 7014
imp 7015 89
imp 7016 104
imp 6410 7017
all 7018
all 7019
= 838 271
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 268 7025
imp 7026 89
= 838 732
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 731 7032
imp 7033 89
imp 7034 104
imp 7027 7035
all 7036
all 7037
all 7038
spec 745 127 1624
spec 7039 112 7040
spec 7020 838 7041
spec 7004 269 7042
spec 6974 5 7043
* 1958 637
s 7045
= 2127 7046
imp 7047 89
all 7048
imp 7049 89
* 1 7046
+ 7051 630
= 805 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7050 7057
imp 7058 89
= 4619 2449
imp 7060 89
all 7061
imp 7062 89
= 4653 2897
imp 7064 89
all 7065
imp 7066 89
* 2896 805
s 7068
= 7 7069
imp 7070 89
all 7071
imp 7072 89
* 1 7069
+ 7074 5
= 838 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7073 7080
imp 7081 89
imp 7082 6972
imp 7067 7083
spec 6369 838 1624
spec 7084 269 7085
= 4653 2896
imp 7087 89
all 7088
imp 7089 89
imp 4661 4661
imp 7090 7091
+ 3493 1
= 7093 17
imp 7094 89
all 7095
imp 7096 89
= 7093 5
imp 7098 89
all 7099
imp 7100 89
imp 108 7101
imp 7097 7102
all 7103
spec 125 1190 1624
spec 7104 1190 7105
spec 7092 1441 7106
spec 92 1190 1624
mp 4650 7107 7108
spec 102 1190 1624
mp 7063 7109 7110
mp 7063 7086 7111
mp 7059 7112 1624
mp 6945 7044 7113
* 6 269
s 7115
= 780 7116
imp 7117 89
all 7118
imp 7119 89
* 1 7116
+ 7121 112
= 630 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7120 7127
imp 7128 89
subst 7129 17 838 1624 1624
mp 6933 7114 7130
+ 637 5
s 7132
+ 7133 1
= 7134 6905
imp 7135 89
all 7136
imp 7137 89
+ 6910 7132
= 630 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
* 2449 127
s 7147
= 7 7148
imp 7149 89
all 7150
imp 7151 89
* 1 7148
+ 7153 5
= 269 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 7152 7159
imp 7160 89
= 4606 7148
imp 7162 89
all 7163
imp 7164 89
+ 7153 838
= 269 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7165 7171
imp 7172 89
* 2897 269
s 7174
= 4619 7175
imp 7176 89
all 7177
imp 7178 89
* 1 7175
+ 7180 1919
= 630 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7179 7186
imp 7187 89
= 7 7175
imp 7189 89
all 7190
imp 7191 89
+ 7180 5
= 630 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7192 7198
imp 7199 89
= 838 1
imp 7200 7201
imp 7188 7202
* 4512 630
s 7204
= 169 7205
imp 7206 89
all 7207
imp 7208 89
* 1 7205
+ 7210 17
= 637 7211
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
= 637 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7222 7228
imp 7229 89
imp 7230 104
imp 7218 7231
all 7232
spec 7020 1190 7041
spec 7233 805 7234
spec 7203 1 7235
* 2449 637
s 7237
= 4606 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 838
= 805 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
+ 2449 1
= 7252 2449
imp 7253 89
all 7254
imp 7255 89
+ 2897 1
= 7257 2897
imp 7258 89
all 7259
imp 7260 89
* 2897 805
s 7262
= 7 7263
imp 7264 89
all 7265
imp 7266 89
* 1 7263
+ 7268 5
= 838 7269
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 7267 7274
imp 7275 89
imp 7276 7200
imp 7261 7277
spec 6369 1190 1624
spec 7278 805 7279
spec 92 1441 1624
mp 7256 7280 7281
mp 7251 7282 1624
mp 7173 7236 7283
* 2566 269
s 7285
= 169 7286
imp 7287 89
all 7288
imp 7289 89
* 1 7286
+ 7291 17
= 630 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7290 7297
imp 7298 89
subst 7299 17 838 1624 1624
mp 7161 7284 7300
subst 7146 805 1 7301 1624
subst 6918 269 5 7131 7302
subst 6898 838 17 6899 7303
mp 311 1624 7304
intro 7305
mp 6290 6880 7306
intro 7307
dne 7308
intro 7309
intro 7310
intro 7311
gen 7312
gen 7313
gen 7314
mp 2457 1624 7315
mp 5586 7316 1624
intro 7317
mp 5589 6288 7318
intro 7319
mp 5592 6234 7320
intro 7321
mp 5595 6188 7322
intro 7323
mp 6186 6187 7324
intro 7325
intro 7326
mp 6001 1624 1624
intro 7328
intro 7329
mp 6003 1624 7330
intro 7331
dne 7332
mp 6001 7327 7333
intro 7334
mp 5586 1624 1624
intro 7336
intro 7337
mp 6003 1624 7338
intro 7339
dne 7340
mp 5586 7335 7341
intro 7342
mp 6004 7343 1624
mp 6133 1624 7344
intro 7345
gen 7346
mp 6006 1624 7347
intro 7348
dne 7349
mp 6095 1624 7350
intro 7351
gen 7352
mp 6009 6065 7353
intro 7354
dne 7355
mp 5601 5993 7356
intro 7357
mp 5604 5644 7358
intro 7359
mp 5643 1624 7360
intro 7361
gen 7362
mp 4120 4134 7363
intro 7364
dne 7365
intro 7366
mp 897 1624 1624
intro 7368
intro 7369
mp 899 1624 7370
intro 7371
dne 7372
mp 897 7367 7373
intro 7374
mp 881 1624 1624
intro 7376
intro 7377
mp 899 1624 7378
intro 7379
dne 7380
mp 881 7375 7381
intro 7382
mp 900 1624 1624
intro 7384
intro 7385
mp 902 1624 7386
intro 7387
dne 7388
mp 900 7383 7389
intro 7390
mp 902 1624 5053
intro 7392
dne 7393
mp 255 7391 7394
intro 7395
mp 903 1624 1624
intro 7397
intro 7398
mp 905 1624 7399
intro 7400
dne 7401
mp 903 7396 7402
intro 7403
mp 905 1624 5069
intro 7405
dne 7406
mp 238 7404 7407
intro 7408
mp 906 7409 1624
mp 5607 1624 7410
intro 7411
gen 7412
mp 908 1624 7413
intro 7414
dne 7415
mp 5571 1624 7416
intro 7417
gen 7418
mp 911 1624 7419
intro 7420
dne 7421
intro 7422
gen 7423
gen 7424
mp 1004 5538 7425
intro 7426
imp 7016 89
all 7428
imp 847 89
all 7430
imp 7431 89
= 1919 395
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 384 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
all 7442
spec 412 630 1624
spec 7443 269 7444
spec 7432 5 7445
= 7 517
imp 7447 89
all 7448
imp 7449 89
+ 5739 5
= 630 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7450 7456
imp 7457 89
= 169 5800
imp 7459 89
all 7460
imp 7461 89
+ 5805 17
= 637 7463
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 7462 7468
imp 7469 89
= 7 5800
imp 7471 89
all 7472
imp 7473 89
+ 5805 5
= 637 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7474 7480
imp 7481 89
imp 7482 104
imp 7470 7483
= 7 5852
imp 7485 89
all 7486
imp 7487 89
+ 5857 5
= 805 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7488 7494
imp 7495 89
imp 7496 104
imp 5865 7497
all 7498
= 7 5901
imp 7500 89
all 7501
imp 7502 89
+ 5906 5
= 838 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 7511 104
imp 5914 7512
all 7513
all 7514
= 1919 271
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 268 7520
imp 7521 89
= 1919 732
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 731 7527
imp 7528 89
imp 7529 104
imp 7522 7530
all 7531
all 7532
all 7533
spec 745 269 1624
spec 7534 127 7535
spec 7515 17 7536
spec 7499 1 7537
spec 7484 5 7538
= 780 127
imp 7540 89
all 7541
imp 7542 89
= 677 269
imp 7544 89
all 7545
imp 7546 89
imp 6626 7482
imp 7547 7548
imp 6366 814
imp 798 7550
all 7551
spec 7552 17 1624
spec 7549 1 7553
mp 7543 7554 1624
mp 7016 7555 1624
mp 7458 7539 7556
mp 5747 7557 1624
subst 6626 1 5 7558 1624
mp 6410 1624 7559
intro 7560
gen 7561
mp 7429 7446 7562
intro 7563
dne 7564
intro 7565
intro 7566
intro 7567
gen 7568
gen 7569
gen 7570
gen 7571
gen 7572
gen 7573
gen 7574
mp 872 7427 7575
intro 7576
imp 501 460
imp 421 7578
all 7579
+ 269 17
+ 7581 1
= 7582 5
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
imp 7589 89
imp 421 7590
imp 7591 89
imp 7592 89
all 7593
+ 2998 1
= 7595 5
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 463 7600
imp 7601 89
imp 7602 89
imp 421 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
spec 473 113 1624
spec 7608 5 7609
= 169 637
imp 7611 89
all 7612
imp 7613 89
imp 7614 6026
all 7615
all 7616
imp 7617 89
imp 1257 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 814 765
imp 798 7627
all 7628
all 7629
imp 7630 89
all 7631
imp 1573 460
imp 421 7633
all 7634
+ 630 1
= 7636 5
imp 7637 89
all 7638
imp 7639 89
imp 847 765
imp 7614 7641
all 7642
all 7643
imp 7644 89
all 7645
imp 7646 89
imp 7640 7647
imp 7635 7648
imp 421 7649
+ 637 1
= 7651 5
imp 7652 89
all 7653
imp 7654 89
imp 6366 765
imp 629 7656
all 7657
all 7658
imp 7659 89
all 7660
imp 7661 89
imp 7655 7662
imp 463 7663
imp 421 7664
all 7665
= 5953 5
imp 7667 89
all 7668
imp 7669 89
imp 6703 765
imp 629 7671
all 7672
all 7673
imp 7674 89
all 7675
imp 7676 89
imp 7670 7677
imp 463 7678
imp 421 7679
all 7680
all 7681
spec 778 127 1624
spec 7682 112 7683
spec 7666 17 7684
spec 7650 1 7685
mp 421 7686 1624
mp 7580 7687 1624
= 1858 7581
imp 7689 89
all 7690
imp 7691 89
= 7636 2998
imp 7693 89
all 7694
imp 7695 89
imp 7599 7640
imp 7696 7697
= 7651 17
imp 7699 89
all 7700
imp 7701 89
imp 108 7655
imp 7702 7703
all 7704
spec 125 127 1624
spec 7705 2768 7706
spec 7698 1 7707
= 2768 2768
spec 7690 5 1624
refl 2768
law 7711
mp 7709 7710 7712
intro 7713
mp 7692 7708 7714
mp 7586 7715 1624
mp 1866 7688 7716
= 169 805
imp 7718 89
all 7719
imp 7720 89
imp 6366 402
imp 7721 7722
all 7723
all 7724
imp 7725 89
imp 1398 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
* 678 112
s 7735
= 677 7736
imp 7737 89
all 7738
imp 7739 89
* 1 7736
+ 7741 127
= 5 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7740 7747
imp 7748 89
= 7 514
imp 7750 89
all 7751
imp 7752 89
* 1 514
+ 7754 5
= 127 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7753 7760
imp 7761 89
= 112 7755
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7753 7767
imp 7768 89
imp 7762 7769
imp 7614 7770
all 7771
all 7772
imp 7773 89
imp 7749 7774
imp 7775 89
imp 7776 89
all 7777
imp 1573 549
imp 421 7779
all 7780
imp 1602 615
imp 421 7782
all 7783
* 1159 127
s 7785
= 169 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 17
= 5 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
= 269 639
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 636 7804
imp 7805 89
imp 7806 653
imp 7721 7807
all 7808
all 7809
imp 7810 89
imp 7799 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 456 7816
imp 7784 7817
imp 611 7818
imp 456 505
imp 421 7820
all 7821
= 5 5740
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 5738 7827
imp 7828 89
= 630 807
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 804 7834
imp 7835 89
= 112 807
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 804 7841
imp 7842 89
imp 7836 7843
imp 629 7844
all 7845
all 7846
imp 7847 89
imp 7829 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 501 7853
imp 7822 7854
imp 497 7855
all 7856
spec 669 1 1624
spec 668 5 7858
spec 7857 112 7859
spec 7819 17 7860
mp 417 7861 1624
mp 7781 7862 1624
= 7595 17
imp 7864 89
all 7865
imp 7866 89
= 113 2998
imp 7868 89
all 7869
imp 7870 89
+ 637 127
= 128 7872
imp 7873 89
all 7874
imp 7875 89
+ 7872 1
= 7877 5
imp 7878 89
all 7879
imp 7880 89
imp 7881 750
imp 7876 7882
spec 1869 7581 1870
spec 7883 5 7884
= 2198 7581
spec 7869 269 1624
= 113 2224
spec 15 17 1624
spec 7888 269 7889
mp 7886 7887 7890
intro 7891
mp 7871 7885 7892
mp 7867 7893 1624
mp 117 7863 7894
= 169 838
imp 7896 89
all 7897
imp 7898 89
imp 6591 402
imp 7899 7900
all 7901
all 7902
imp 7903 89
imp 2982 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
spec 7910 1 1624
imp 847 7769
imp 7614 7914
all 7915
all 7916
imp 7917 89
imp 7749 7918
imp 7919 89
spec 7729 17 1624
mp 7749 1624 1624
= 780 805
imp 7923 89
all 7924
imp 7925 89
= 269 4859
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 4858 7931
imp 7932 89
= 127 4859
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 4858 7938
imp 7939 89
imp 7933 7940
imp 7926 7941
= 269 807
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 804 7947
imp 7948 89
imp 7836 7949
imp 7899 7950
all 7951
spec 7952 5 1624
spec 7942 1 7953
mp 7614 7954 1624
= 7 4518
imp 7956 89
all 7957
imp 7958 89
+ 4523 5
= 1919 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7959 7965
imp 7966 89
imp 7967 7933
imp 7926 7968
imp 6591 7836
imp 7899 7970
all 7971
spec 7972 5 1624
spec 7969 1 7973
mp 7614 7974 1624
mp 847 7975 1624
mp 7762 7955 7976
intro 7977
intro 7978
gen 7979
gen 7980
mp 7917 7922 7981
intro 7982
mp 7920 7921 7983
intro 7984
mp 7731 7913 7985
intro 7986
intro 7987
mp 7773 1624 1624
intro 7989
intro 7990
mp 7775 1624 7991
intro 7992
dne 7993
mp 7773 7988 7994
intro 7995
intro 7922
intro 7997
mp 7775 1624 7998
intro 7999
dne 8000
mp 7749 7996 8001
intro 8002
mp 7776 8003 1624
mp 7912 1624 8004
intro 8005
gen 8006
mp 7778 7895 8007
intro 8008
dne 8009
mp 7734 1624 8010
intro 8011
gen 8012
mp 7632 7717 8013
intro 8014
dne 8015
intro 8016
mp 7586 1624 1624
intro 8018
intro 8019
mp 7588 1624 8020
intro 8021
dne 8022
mp 7586 8017 8023
intro 8024
mp 7580 1624 1624
intro 8026
intro 8027
mp 7588 1624 8028
intro 8029
dne 8030
mp 7580 8025 8031
intro 8032
mp 7589 1624 1624
intro 8034
intro 8035
mp 7591 1624 8036
intro 8037
dne 8038
mp 7589 8033 8039
intro 8040
mp 421 1624 1624
intro 8042
intro 8043
mp 7591 1624 8044
intro 8045
dne 8046
mp 421 8041 8047
intro 8048
mp 7592 8049 1624
mp 7626 1624 8050
intro 8051
gen 8052
mp 7594 7610 8053
intro 8054
dne 8055
gen 8056
gen 8057
gen 8058
gen 8059
mp 831 7577 8060
intro 8061
= 169 127
imp 8063 89
all 8064
imp 8065 89
imp 814 7769
imp 8066 8067
all 8068
all 8069
imp 8070 89
all 8071
imp 8072 89
imp 456 8073
all 8074
= 25 17
imp 8076 89
all 8077
imp 8078 89
spec 8074 5 1624
spec 92 5 1624
mp 8079 8080 8081
intro 8082
= 169 676
imp 8084 89
all 8085
imp 8086 89
imp 8087 8067
all 8088
all 8089
imp 8090 89
all 8091
imp 8092 89
imp 556 8093
imp 8074 8094
all 8095
= 2 17
imp 8097 89
all 8098
imp 8099 89
= 169 0
imp 8101 89
all 8102
imp 8103 89
imp 8104 766
all 8105
all 8106
imp 8107 89
all 8108
imp 8109 89
imp 8100 8110
ind 8074
= 630 7755
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 7753 8117
imp 8118 89
= 0 395
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 384 8124
imp 8125 89
imp 8119 8126
imp 8104 8127
all 8128
all 8129
spec 8108 0 1624
= 780 0
imp 8132 89
all 8133
imp 8134 89
imp 97 1543
imp 8135 8136
spec 1701 0 1702
spec 8137 5 8138
mp 8104 8139 1624
spec 97 5 1624
mp 8100 8140 8141
mp 1661 1662 8142
intro 8143
dne 8144
intro 8145
intro 8146
gen 8147
gen 8148
mp 8130 8131 8149
intro 8150
intro 8151
mp 8111 8112 8152
mp 456 1624 1624
= 169 678
imp 8155 89
all 8156
imp 8157 89
imp 847 653
imp 8158 8159
all 8160
all 8161
imp 8162 89
all 8163
imp 8164 89
imp 4866 89
all 8166
imp 814 89
all 8168
imp 8169 89
= 838 395
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 384 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
all 8180
spec 412 269 1624
spec 8181 127 8182
spec 8170 5 8183
= 169 1159
imp 8185 89
all 8186
imp 8187 89
imp 6366 7843
imp 8188 8189
all 8190
all 8191
imp 8192 89
all 8193
imp 8194 89
= 169 6601
imp 8196 89
all 8197
imp 8198 89
+ 6606 17
= 5 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8199 8205
imp 8206 89
imp 7949 7843
imp 798 8208
all 8209
all 8210
imp 8211 89
imp 8207 8212
imp 8213 89
imp 8214 89
all 8215
= 223 269
imp 8217 89
all 8218
imp 8219 89
= 59 630
imp 8221 89
all 8222
imp 8223 89
imp 1573 8224
imp 421 8225
all 8226
* 678 630
s 8228
= 169 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 17
= 5 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
= 630 840
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 837 8247
imp 8248 89
= 112 840
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 837 8254
imp 8255 89
imp 8249 8256
imp 7614 8257
all 8258
all 8259
imp 8260 89
imp 8242 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 1573 8266
imp 8227 8267
imp 8220 8268
= 223 630
imp 8270 89
all 8271
imp 8272 89
= 59 637
imp 8274 89
all 8275
imp 8276 89
imp 456 8277
imp 421 8278
all 8279
= 5 6403
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 6401 8285
imp 8286 89
= 637 6359
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 6357 8292
imp 8293 89
= 112 6359
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 6357 8299
imp 8300 89
imp 8294 8301
imp 629 8302
all 8303
all 8304
imp 8305 89
imp 8287 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 1602 8311
imp 8280 8312
imp 8273 8313
all 8314
= 805 639
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 636 8320
imp 8321 89
imp 8322 653
imp 629 8323
all 8324
all 8325
imp 8326 89
imp 625 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 456 8332
imp 618 8333
imp 611 8334
all 8335
all 8336
spec 669 5 1624
spec 8337 112 8338
spec 8315 17 8339
spec 8269 1 8340
mp 497 8341 1624
= 8 637
imp 8343 89
all 8344
imp 8345 89
imp 8346 8224
imp 421 8347
spec 8348 1 1624
mp 421 8349 1624
= 128 630
imp 8351 89
all 8352
imp 8353 89
= 25 269
imp 8355 89
all 8356
imp 8357 89
imp 1866 108
imp 8358 8359
spec 125 1 1624
spec 124 112 8361
spec 8360 269 8362
mp 501 8363 1624
mp 8354 8364 1624
mp 1602 8350 8365
intro 8366
intro 8367
gen 8368
mp 508 8342 8369
= 7651 127
imp 8371 89
all 8372
imp 8373 89
= 25 805
imp 8375 89
all 8376
imp 8377 89
imp 7670 108
imp 8378 8379
spec 124 630 8361
spec 8380 112 8381
= 7 4409
imp 8383 89
all 8384
imp 8385 89
+ 4414 5
= 805 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
= 8 805
imp 8395 89
all 8396
imp 8397 89
imp 8394 8398
= 8 838
imp 8400 89
all 8401
imp 8402 89
imp 847 8403
all 8404
= 8 1919
imp 8406 89
all 8407
imp 8408 89
imp 7439 8409
all 8410
all 8411
spec 674 630 1624
spec 8412 269 8413
spec 8405 17 8414
spec 8399 1 8415
mp 4866 8416 1624
mp 8346 8382 8417
mp 8374 8418 1624
mp 501 8370 8419
= 169 873
imp 8421 89
all 8422
imp 8423 89
imp 6591 8256
imp 8424 8425
all 8426
all 8427
imp 8428 89
all 8429
imp 8430 89
spec 8429 1 1624
= 5 269
imp 8433 89
= 780 637
imp 8435 89
all 8436
imp 8437 89
= 630 7504
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 7503 8443
imp 8444 89
= 127 7504
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 7503 8450
imp 8451 89
imp 8445 8452
imp 8438 8453
= 269 6359
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 6357 8459
imp 8460 89
imp 8294 8461
imp 7721 8462
all 8463
spec 8464 5 1624
spec 8454 1 8465
mp 798 8466 1624
= 7 6514
imp 8468 89
all 8469
imp 8470 89
+ 6519 5
= 2895 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8471 8477
imp 8478 89
imp 8479 8445
imp 8438 8480
imp 6649 8294
imp 7721 8482
all 8483
spec 8484 5 1624
spec 8481 1 8485
mp 798 8486 1624
mp 6366 8487 1624
mp 7949 8467 8488
intro 8489
= 25 630
imp 8491 89
all 8492
imp 8493 89
imp 3398 89
imp 8495 1543
imp 121 8496
spec 210 5 1624
spec 8497 269 8498
imp 1832 121
spec 444 5 1624
spec 8500 269 8501
mp 8188 8502 1624
mp 8494 8499 8503
mp 8434 8504 1624
mp 798 8490 8505
mp 7843 1624 8506
intro 8507
* 6 805
s 8509
= 169 8510
imp 8511 89
all 8512
imp 8513 89
* 1 8510
+ 8515 17
= 127 8516
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 8514 8521
imp 8522 89
subst 2788 5 269 1624 2820
* 1159 838
s 8525
= 7 8526
imp 8527 89
all 8528
imp 8529 89
* 1 8526
+ 8531 5
= 1919 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 8530 8537
imp 8538 89
* 873 805
s 8540
= 7 8541
imp 8542 89
all 8543
imp 8544 89
* 1 8541
+ 8546 5
= 127 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 8545 8552
imp 8553 89
= 677 8526
imp 8555 89
all 8556
imp 8557 89
+ 8531 127
= 1919 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
* 873 1919
s 8567
= 1386 8568
imp 8569 89
all 8570
imp 8571 89
* 1 8568
+ 8573 269
= 2895 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8572 8579
imp 8580 89
= 7 8568
imp 8582 89
all 8583
imp 8584 89
+ 8573 5
= 2895 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8585 8591
imp 8592 89
imp 8593 3756
imp 8581 8594
* 951 2895
s 8596
= 169 8597
imp 8598 89
all 8599
imp 8600 89
* 1 8597
+ 8602 17
= 3454 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8601 8608
imp 8609 89
= 7 8597
imp 8611 89
all 8612
imp 8613 89
+ 8602 5
= 3454 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8614 8620
imp 8621 89
imp 8622 104
imp 8610 8623
all 8624
* 256 3454
s 8626
= 169 8627
imp 8628 89
all 8629
imp 8630 89
* 1 8627
+ 8632 17
= 3571 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8631 8638
imp 8639 89
= 7 8627
imp 8641 89
all 8642
imp 8643 89
+ 8632 5
= 3571 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8644 8650
imp 8651 89
imp 8652 104
imp 8640 8653
all 8654
all 8655
= 3759 271
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 268 8661
imp 8662 89
= 3759 732
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 731 8668
imp 8669 89
imp 8670 104
imp 8663 8671
all 8672
all 8673
all 8674
spec 745 838 1624
spec 8675 805 8676
spec 8656 269 8677
spec 8625 112 8678
spec 8595 1 8679
mp 8566 8680 1624
mp 8539 8681 1624
subst 8554 112 1 8682 1624
intro 8683
* 6 1919
s 8685
= 169 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 17
= 2895 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
= 1 630
refl 269
law 8701
subst 8700 269 5 8524 8702
subst 8699 5 269 8703 1624
mp 8539 8684 8704
subst 8523 269 5 8524 8705
mp 7843 1624 8706
intro 8707
mp 8434 8508 8708
intro 8709
dne 8710
intro 8711
intro 8712
gen 8713
gen 8714
mp 8192 8432 8715
intro 8716
intro 8717
mp 8211 1624 1624
intro 8719
intro 8720
mp 8213 1624 8721
intro 8722
dne 8723
mp 8211 8718 8724
intro 8725
mp 8207 1624 1624
intro 8727
intro 8728
mp 8213 1624 8729
intro 8730
dne 8731
mp 8207 8726 8732
intro 8733
mp 8214 8734 1624
mp 8431 1624 8735
intro 8736
gen 8737
mp 8216 8420 8738
intro 8739
dne 8740
mp 8195 1624 8741
intro 8742
gen 8743
mp 8167 8184 8744
intro 8745
dne 8746
mp 8165 1624 8747
intro 8748
gen 8749
mp 8072 8154 8750
intro 8751
dne 8752
intro 8753
= 25 168
imp 8755 89
all 8756
imp 8757 89
imp 186 108
imp 8758 8759
spec 124 193 8361
spec 8760 17 8761
spec 102 1 1624
mp 102 8762 8763
mp 556 8764 1624
mp 456 8754 8765
intro 8766
intro 8767
gen 8768
mp 8096 8153 8769
mp 8075 8083 8770
intro 8771
intro 8772
intro 8773
gen 8774
gen 8775
gen 8776
gen 8777
mp 779 8062 8778
intro 8779
+ 588 5
= 8781 269
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 731 8786
imp 8787 89
+ 588 17
= 8789 269
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 268 8794
imp 8795 89
= 780 6601
imp 8797 89
all 8798
imp 8799 89
* 6601 1
+ 8801 112
= 8802 630
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8800 8807
imp 8808 89
+ 8801 5
= 8810 630
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 6605 8815
imp 8816 89
imp 8817 3398
imp 8809 8818
* 8229 1
+ 8820 17
= 8821 637
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 8233 8826
imp 8827 89
= 7 8229
imp 8829 89
all 8830
imp 8831 89
+ 8820 5
= 8833 637
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8832 8838
imp 8839 89
imp 8840 104
imp 8828 8841
all 8842
= 702 805
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 701 8848
imp 8849 89
= 366 805
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 364 8855
imp 8856 89
imp 8857 104
imp 8850 8858
all 8859
all 8860
spec 721 127 1624
spec 8861 379 8862
spec 8843 5 8863
spec 8819 1 8864
imp 6614 8817
* 632 1
+ 8867 5
= 8868 637
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 636 8873
imp 8874 89
imp 646 8875
all 8876
= 805 395
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 384 8882
imp 8883 89
= 386 805
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 384 8889
imp 8890 89
imp 8884 8891
all 8892
all 8893
spec 726 127 1624
spec 8894 112 8895
spec 8877 17 8896
spec 8866 5 8897
mp 278 8898 1624
mp 8796 8865 8899
spec 8866 1 8897
mp 739 8901 1624
mp 8788 8900 8902
intro 8903
intro 8904
gen 8905
gen 8906
gen 8907
gen 8908
gen 8909
mp 746 8780 8910
intro 8911
mp 384 1624 1624
intro 8913
intro 8914
mp 401 1624 8915
intro 8916
dne 8917
mp 384 1624 8918
mp 399 1624 1624
intro 8920
intro 8921
mp 401 1624 8922
intro 8923
dne 8924
spec 8791 1 1624
* 264 5
+ 8927 17
= 8928 1
subst 3669 127 395 1624 3671
= 8928 42
= 588 270
spec 66 380 1624
spec 8932 1 8933
refl 386
law 8935
subst 8931 385 394 8934 8936
subst 8929 395 127 8930 8937
mp 387 8926 8938
intro 8939
mp 8793 1624 8940
intro 8941
gen 8942
mp 398 8925 8943
intro 8944
dne 8945
mp 390 8919 8946
intro 8947
intro 8948
gen 8949
gen 8950
gen 8951
gen 8952
mp 727 8912 8953
intro 8954
imp 688 89
all 8956
+ 683 17
= 684 8958
= 2153 2224
imp 8960 3664
+ 1 269
= 8962 13
= 269 5
imp 8963 8964
all 8965
spec 46 112 1624
spec 8966 17 8967
spec 8961 683 8968
+ 4104 127
= 8970 1
* 678 1
+ 8972 112
+ 4104 112
= 8973 8974
imp 456 3398
imp 121 8976
spec 214 5 1624
spec 8977 1 8978
= 780 678
imp 8980 89
all 8981
imp 8982 89
= 677 1159
imp 8984 89
all 8985
imp 8986 89
+ 921 112
= 8988 630
+ 8972 127
= 8990 630
imp 8991 204
imp 8989 8992
imp 8987 8993
= 1386 873
imp 8995 89
all 8996
imp 8997 89
+ 1160 127
= 8999 637
* 1159 1
+ 9001 269
= 9002 637
imp 9003 204
imp 9000 9004
imp 8998 9005
all 9006
= 2127 951
imp 9008 89
all 9009
imp 9010 89
+ 1928 269
= 9012 805
* 873 1
+ 9014 17
= 9015 805
imp 9016 204
imp 9013 9017
imp 9011 9018
all 9019
all 9020
= 677 1190
imp 9022 89
all 9023
imp 9024 89
+ 3038 112
= 9026 838
* 951 1
+ 9028 17
= 9029 838
imp 9030 204
imp 9027 9031
imp 9025 9032
all 9033
all 9034
all 9035
= 684 1919
= 687 1919
imp 9038 204
imp 9037 9039
imp 682 9040
all 9041
all 9042
all 9043
all 9044
spec 696 269 1624
spec 9045 127 9046
spec 9036 17 9047
spec 9021 112 9048
spec 9007 1 9049
spec 8994 5 9050
mp 8983 9051 1624
mp 688 9052 1624
mp 685 9053 1624
mp 108 8979 9054
= 1386 1159
imp 9056 89
all 9057
imp 9058 89
= 8970 630
= 8973 630
imp 9061 456
imp 9060 9062
imp 9059 9063
= 2127 873
imp 9065 89
all 9066
imp 9067 89
+ 1160 269
= 9069 637
+ 9001 127
= 9071 637
imp 9072 204
imp 9070 9073
imp 9068 9074
all 9075
= 2336 951
imp 9077 89
all 9078
imp 9079 89
+ 1928 630
= 9081 805
imp 9082 9017
imp 9080 9083
all 9084
all 9085
spec 9036 112 9047
spec 9086 17 9087
spec 9076 5 9088
spec 9064 1 9089
mp 682 9090 1624
mp 685 9091 1624
mp 688 9092 1624
mp 204 9055 9093
subst 2788 5 1 9094 2820
subst 2692 1 5 9095 2696
refl 8958
law 9097
subst 8975 5 1 9096 9098
= 1 8988
refl 687
law 9101
subst 9100 687 269 1624 9102
subst 3666 687 8958 9099 9103
subst 8971 269 8958 9104 1624
mp 8959 8969 9105
mp 3453 1624 9106
intro 9107
gen 9108
mp 8957 1624 9109
intro 9110
dne 9111
mp 37 1624 9112
intro 9113
gen 9114
mp 705 1624 9115
intro 9116
dne 9117
intro 9118
mp 713 1624 1624
intro 9120
intro 9121
mp 715 1624 9122
intro 9123
dne 9124
mp 713 9119 9125
intro 9126
mp 364 1624 1624
intro 9128
intro 9129
mp 715 1624 9130
intro 9131
dne 9132
mp 364 9127 9133
intro 9134
mp 716 9135 1624
intro 9136
mp 706 1624 1624
intro 9138
intro 9139
mp 708 1624 9140
intro 9141
dne 9142
mp 706 9137 9143
intro 9144
mp 701 1624 1624
intro 9146
intro 9147
mp 708 1624 9148
intro 9149
dne 9150
mp 701 9145 9151
intro 9152
mp 709 9153 1624
intro 9154
intro 9155
gen 9156
gen 9157
gen 9158
gen 9159
mp 722 8955 9160
intro 9161
s 8970
+ 9163 1
= 9164 8970
imp 9165 89
all 9166
imp 9167 89
spec 181 684 1624
+ 8988 1
= 9170 8970
imp 9171 89
all 9172
imp 9173 89
= 9164 8988
imp 9175 89
all 9176
imp 9177 89
+ 4376 269
s 9179
+ 9180 1
* 1159 17
+ 9182 127
= 9181 9183
imp 9184 89
all 9185
imp 9186 89
+ 9183 1
= 9188 5
imp 9189 89
all 9190
imp 9191 89
= 9181 5
imp 9193 89
all 9194
imp 9195 89
imp 9192 9196
imp 9187 9197
+ 4899 630
s 9199
+ 9200 1
= 9201 17
imp 9202 89
all 9203
imp 9204 89
= 9201 5
imp 9206 89
all 9207
imp 9208 89
imp 108 9209
imp 9205 9210
all 9211
s 684
spec 125 9213 1624
spec 9212 687 9214
spec 9198 684 9215
+ 4104 678
+ 9217 1
= 9218 8988
imp 9219 89
all 9220
imp 9221 89
= 9164 9217
imp 9223 89
all 9224
imp 9225 89
+ 4376 1159
= 9181 9227
imp 9228 89
all 9229
imp 9230 89
+ 9227 1
= 9232 5
imp 9233 89
all 9234
imp 9235 89
imp 9236 9196
imp 9231 9237
+ 683 676
spec 9212 9239 9214
spec 9238 687 9240
+ 4104 676
+ 9242 1
= 9243 9217
imp 9244 89
all 9245
imp 9246 89
= 9164 9242
imp 9248 89
all 9249
imp 9250 89
+ 4376 678
= 9181 9252
imp 9253 89
all 9254
imp 9255 89
+ 9252 1
= 9257 5
imp 9258 89
all 9259
imp 9260 89
imp 9261 9196
imp 9256 9262
+ 683 256
spec 9212 9264 9214
spec 9263 9239 9265
= 9213 9264
= 9163 1
imp 9268 9196
spec 110 9213 1624
spec 9269 9264 9270
= 1 9242
addS 683 112
law 9273
refl 9264
law 9275
subst 9272 9264 9213 9274 9276
mp 9267 9271 9277
mp 9251 9266 9278
+ 4104 1
= 9280 4104
imp 9281 89
all 9282
imp 9283 89
+ 4376 1
= 9285 4376
imp 9286 89
all 9287
imp 9288 89
+ 4376 5
= 9257 9290
imp 9291 89
all 9292
imp 9293 89
imp 1617 9294
imp 9289 9295
+ 4899 1
= 9297 4899
imp 9298 89
all 9299
imp 9300 89
+ 4899 17
+ 9302 1
+ 4899 5
= 9303 9304
imp 9305 89
all 9306
imp 9307 89
imp 108 9308
imp 9301 9309
all 9310
+ 4949 1
= 9312 112
imp 9313 89
all 9314
imp 9315 89
+ 4949 17
+ 9317 1
= 9318 135
imp 9319 89
all 9320
imp 9321 89
imp 108 9322
imp 9316 9323
all 9324
all 9325
spec 144 683 1624
spec 9326 683 9327
spec 9311 256 9328
spec 9296 676 9329
spec 92 683 1624
mp 9284 9330 9331
mp 682 9332 1624
mp 9247 9279 9333
mp 9226 9241 9334
+ 921 1
= 9336 8988
imp 9337 89
all 9338
imp 9339 89
= 9218 921
imp 9341 89
all 9342
imp 9343 89
= 9232 9182
imp 9345 89
all 9346
imp 9347 89
+ 9182 1
= 9349 5
imp 9350 89
all 9351
imp 9352 89
imp 9353 9236
imp 9348 9354
+ 4899 873
+ 9356 1
= 9357 17
imp 9358 89
all 9359
imp 9360 89
= 9357 5
imp 9362 89
all 9363
imp 9364 89
imp 108 9365
imp 9361 9366
all 9367
spec 125 9239 1624
spec 9368 686 9369
spec 9355 687 9370
* 678 168
+ 9372 1
= 9373 921
imp 9374 89
all 9375
imp 9376 89
= 9218 9372
imp 9378 89
all 9379
imp 9380 89
* 1159 256
= 9232 9382
imp 9383 89
all 9384
imp 9385 89
+ 9382 1
= 9387 5
imp 9388 89
all 9389
imp 9390 89
imp 9391 9236
imp 9386 9392
* 676 6
spec 9368 9394 9369
spec 9393 686 9395
= 9239 9394
= 9217 1
imp 9398 9236
spec 110 9239 1624
spec 9399 9394 9400
= 1 9372
mulS 676 5
law 9403
refl 9394
law 9405
subst 9402 9394 9239 9404 9406
mp 9397 9401 9407
mp 9381 9396 9408
= 1386 678
imp 9410 89
all 9411
imp 9412 89
= 2127 1159
imp 9414 89
all 9415
imp 9416 89
= 9387 1160
imp 9418 89
all 9419
imp 9420 89
imp 1543 9421
imp 9417 9422
= 2336 873
imp 9424 89
all 9425
imp 9426 89
* 873 17
+ 9428 1
= 9429 1928
imp 9430 89
all 9431
imp 9432 89
imp 108 9433
imp 9427 9434
all 9435
+ 951 1
= 9437 112
imp 9438 89
all 9439
imp 9440 89
* 951 17
+ 9442 1
= 9443 148
imp 9444 89
all 9445
imp 9446 89
imp 108 9447
imp 9441 9448
all 9449
all 9450
spec 157 676 1624
spec 9451 676 9452
spec 9436 6 9453
spec 9423 1 9454
spec 92 676 1624
mp 9413 9455 9456
mp 186 9457 1624
mp 9377 9409 9458
mp 9344 9371 9459
= 687 687
spec 9338 17 1624
mp 9461 9462 9102
intro 9463
mp 9340 9460 9464
mp 9222 9335 9465
mp 9178 9216 9466
= 687 684
= 8988 1
imp 9469 9192
spec 110 687 1624
spec 9470 684 9471
= 1 8970
refl 684
law 9474
subst 9473 684 269 1624 9475
subst 9469 269 684 9476 1624
mp 9468 9472 9477
mp 9174 9467 9478
mp 9168 9169 9479
intro 9480
imp 204 89
spec 220 5 1656
mp 9482 9483 1624
mp 186 9481 9484
intro 9485
dne 9486
intro 9487
intro 9488
intro 9489
gen 9490
gen 9491
gen 9492
gen 9493
gen 9494
gen 9495
mp 697 9162 9496
intro 9497
+ 5 394
= 9499 127
spec 8356 394 1624
* 5 264
+ 17 9502
= 9503 1
= 25 42
spec 15 5 1624
spec 9505 394 9506
subst 9504 395 127 8930 9507
mp 9500 9501 9508
intro 9509
mp 8358 1624 9510
intro 9511
gen 9512
mp 398 8925 9513
intro 9514
dne 9515
intro 9516
gen 9517
gen 9518
gen 9519
gen 9520
mp 675 9498 9521
intro 9522
* 7116 1
* 6601 17
s 9525
= 9524 9526
imp 9527 89
all 9528
imp 9529 89
imp 2013 9530
all 9531
imp 9532 89
all 9533
imp 204 505
imp 421 9535
all 9536
* 6 630
s 9538
* 9539 1
* 4326 17
s 9541
= 9540 9542
imp 9543 89
all 9544
imp 9545 89
imp 556 9546
all 9547
imp 9548 89
all 9549
imp 9550 89
imp 9537 9551
imp 497 9552
spec 573 17 1624
spec 9553 5 9554
mp 611 9555 1624
mp 618 9556 1624
+ 6606 112
= 5 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 8800 9563
imp 9564 89
imp 814 7843
imp 798 9566
all 9567
all 9568
imp 9569 89
imp 9565 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
s 8927
* 263 269
+ 9577 17
* 9576 9578
+ 269 9579
= 9580 271
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 268 9585
imp 9586 89
* 8229 112
s 9588
* 8228 637
+ 9590 127
* 9589 9591
+ 637 9592
= 9593 639
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 636 9598
imp 9599 89
imp 646 9600
imp 629 9601
all 9602
all 9603
imp 9604 89
imp 9587 9605
imp 9606 89
s 385
* 379 127
+ 9609 5
* 9608 9610
+ 127 9611
spec 9573 9612 1624
= 25 263
imp 9614 89
all 9615
imp 9616 89
spec 1833 379 1834
= 128 263
imp 9619 89
all 9620
imp 9621 89
= 113 269
imp 9623 89
all 9624
imp 9625 89
imp 1866 121
imp 9626 9627
spec 2039 112 2040
spec 9628 379 9629
mp 1577 9630 1624
+ 6189 1
= 9632 263
imp 9633 89
all 9634
imp 9635 89
= 128 6189
imp 9637 89
all 9638
imp 9639 89
= 1858 6212
imp 9641 89
all 9642
imp 9643 89
+ 6212 1
= 9645 5
imp 9646 89
all 9647
imp 9648 89
imp 9649 1866
imp 9644 9650
= 7636 17
imp 9652 89
all 9653
imp 9654 89
imp 108 7640
imp 9655 9656
all 9657
spec 125 112 1624
spec 9658 4295 9659
spec 9651 379 9660
= 112 4295
imp 3756 1866
spec 110 112 1624
spec 9663 4295 9664
= 1 6189
spec 56 112 1624
refl 4295
law 9668
subst 9666 4295 112 9667 9669
mp 9662 9665 9670
mp 9640 9661 9671
= 223 676
imp 9673 89
all 9674
imp 9675 89
= 9645 683
imp 9677 89
all 9678
imp 9679 89
imp 1866 9680
imp 9676 9681
= 223 678
imp 9683 89
all 9684
imp 9685 89
+ 5094 1
= 9687 921
imp 9688 89
all 9689
imp 9690 89
imp 108 9691
imp 9686 9692
all 9693
= 9687 148
imp 9695 89
all 9696
imp 9697 89
imp 108 9698
imp 611 9699
all 9700
all 9701
spec 157 51 1624
spec 9702 168 9703
spec 9694 112 9704
spec 9682 112 9705
spec 336 17 1624
mp 2051 9706 9707
mp 2231 9708 2273
mp 9636 9672 9709
mp 9622 9631 9710
mp 9617 9618 9711
mp 268 1624 9712
* 1 9610
+ 9714 127
* 9715 380
+ 9716 5
= 9612 9717
spec 9582 9715 1624
s 588
* 9720 9578
+ 269 9721
* 1 9578
+ 9723 269
* 9724 264
+ 9725 17
= 9722 9726
s 8801
* 6600 630
+ 9729 5
* 9728 9730
+ 630 9731
* 1 9730
+ 9733 630
* 9734 6601
+ 9735 5
= 9732 9736
all 9737
s 8820
* 8228 17
+ 9740 5
* 9739 9741
+ 17 9742
* 1 9741
+ 9744 17
* 9745 8229
+ 9746 5
= 9743 9747
all 9748
all 9749
spec 586 379 1624
spec 9750 127 9751
spec 9738 5 9752
spec 9727 1 9753
mp 9718 9719 9754
intro 9755
mp 9584 9713 9756
intro 9757
mp 9587 1624 9758
= 8867 9592
imp 9760 89
all 9761
imp 9762 89
* 6397 1
= 9764 5
imp 9765 89
all 9766
imp 9767 89
+ 805 5
= 9769 6403
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
imp 6401 9774
imp 9775 89
imp 9768 9776
imp 6410 9777
+ 9729 112
* 9526 9779
= 169 6416
imp 9781 89
all 9782
imp 9783 89
+ 6421 17
= 838 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9784 9790
imp 9791 89
* 6416 1
= 9793 5
imp 9794 89
all 9795
imp 9796 89
+ 838 5
= 9798 9785
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 9784 9803
imp 9804 89
imp 9797 9805
imp 9792 9806
all 9807
* 4518 1
= 9809 5
imp 9810 89
all 9811
imp 9812 89
+ 1919 5
= 9814 4524
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 4522 9819
imp 9820 89
imp 9813 9821
imp 4531 9822
all 9823
all 9824
= 2895 271
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
imp 268 9830
imp 9831 89
+ 2895 5
= 9833 271
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 268 9838
imp 9839 89
imp 592 9840
imp 9832 9841
all 9842
all 9843
all 9844
spec 606 630 1624
spec 9845 269 9846
spec 9825 5 9847
spec 9808 1 9848
spec 9778 9780 9849
mp 646 9850 1624
= 8867 9589
imp 9852 89
all 9853
imp 9854 89
* 1159 637
s 9856
* 9857 127
s 9858
= 9764 9859
imp 9860 89
all 9861
imp 9862 89
* 9859 5
= 9764 9864
imp 9865 89
all 9866
imp 9867 89
imp 9863 9868
= 9793 17
imp 9870 89
all 9871
imp 9872 89
= 9793 69
imp 9874 89
all 9875
imp 9876 89
imp 9873 9877
all 9878
spec 441 7116 1624
spec 9879 9526 9880
spec 9869 9779 9881
= 7 630
imp 9883 89
all 9884
imp 9885 89
* 6 637
s 9887
* 9888 1
= 9889 9859
imp 9890 89
all 9891
imp 9892 89
imp 9886 9893
spec 9894 5 1624
mp 629 9895 1624
mp 9855 9882 9896
mp 9763 9851 9897
intro 9898
intro 9899
gen 9900
gen 9901
mp 9604 9759 9902
intro 9903
mp 9607 9613 9904
intro 9905
mp 9575 1624 9906
intro 9907
gen 9908
mp 9534 9557 9909
intro 9910
dne 9911
intro 9912
intro 9913
intro 9914
gen 9915
gen 9916
gen 9917
gen 9918
mp 670 9523 9919
intro 9920
mp 268 1624 1624
intro 9922
intro 9923
mp 277 1624 9924
intro 9925
dne 9926
mp 268 1624 9927
mp 275 1624 1624
intro 9929
intro 9930
mp 277 1624 9931
intro 9932
dne 9933
+ 630 17
= 9935 9558
imp 9936 89
all 9937
imp 9938 89
= 8801 17
imp 9940 89
all 9941
+ 637 112
+ 8234 127
= 9943 9944
imp 9945 89
all 9946
imp 9947 89
* 8 6601
+ 9949 112
= 9935 9950
spec 9946 8 1624
* 18 8229
+ 9953 127
= 2224 9954
* 5 6601
+ 9956 112
= 1 637
refl 630
law 9959
subst 9958 630 9957 1624 9960
* 17 8229
+ 9962 127
+ 9963 1
= 9964 9954
* 8229 5
= 1 9966
refl 8801
law 9968
subst 9967 8801 17 1624 9969
subst 2281 17 8801 9970 2574
+ 9963 9966
= 9972 1
* 127 269
* 1 9974
* 1 269
* 5 9974
* 5 269
+ 9978 112
+ 9977 9979
+ 5 9980
+ 9976 9981
+ 9975 9982
+ 1 9983
= 1 9954
= 9954 1
+ 9977 9978
+ 5 9987
+ 9976 9988
+ 9975 9989
+ 1 9990
+ 9991 112
* 269 630
* 5 9993
* 5 630
* 17 9993
* 17 630
+ 9996 9997
+ 17 9998
+ 9995 9999
+ 9994 10000
+ 5 10001
+ 10002 127
= 10003 1
+ 9990 112
+ 1 10005
+ 10001 127
+ 5 10007
= 10008 8
= 10007 1
+ 9989 112
+ 9975 10011
+ 10000 127
+ 9994 10013
+ 9994 1
= 10014 10015
= 10013 1
+ 9988 112
+ 9976 10018
+ 9999 127
+ 9995 10020
+ 9995 1
= 10021 10022
= 10020 1
+ 9987 112
+ 5 10025
+ 9998 127
+ 17 10027
= 10028 25
+ 9998 1
+ 9997 1
+ 9996 10031
= 10030 10032
* 630 637
* 112 10034
+ 10035 5
+ 10036 1
+ 10035 8
= 10037 10038
all 10039
spec 23 9977 1624
spec 10040 9978 10041
spec 10033 112 10042
refl 10026
law 10044
subst 10029 10025 9980 10043 10045
+ 9999 1
+ 17 10030
= 10047 10048
+ 112 8
= 159 10050
all 10051
spec 23 5 1624
spec 10052 9987 10053
spec 10049 112 10054
subst 10024 10026 9981 10046 10055
refl 10019
law 10057
subst 10023 10018 9981 10056 10058
+ 10000 1
+ 9995 10047
= 10060 10061
* 17 637
+ 10063 5
+ 10064 1
+ 10063 8
= 10065 10066
all 10067
spec 23 9976 1624
spec 10068 9988 10069
spec 10062 112 10070
subst 10017 10019 9982 10059 10071
refl 10012
law 10073
subst 10016 10011 9982 10072 10074
+ 10001 1
+ 9994 10060
= 10076 10077
* 17 10034
+ 10079 5
+ 10080 1
+ 10079 8
= 10081 10082
all 10083
spec 23 9975 1624
spec 10084 9989 10085
spec 10078 112 10086
subst 10010 10012 9983 10075 10087
refl 10006
law 10089
subst 10009 10005 9983 10088 10090
+ 10002 1
+ 5 10076
= 10092 10093
spec 23 1 1624
spec 22 9990 10095
spec 10094 112 10096
subst 10004 10006 9984 10091 10097
= 9954 2153
= 9953 1
+ 9974 269
+ 51 10101
* 13 10102
+ 9993 630
+ 51 10104
* 6900 10105
= 10106 1
+ 9975 9976
+ 1 10108
+ 10109 9988
+ 9994 9995
+ 5 10111
+ 10112 9999
= 10113 1
+ 10108 9988
+ 1 10115
+ 10111 9999
+ 5 10117
= 10118 8
+ 10111 1
+ 9994 10022
= 10120 10121
spec 10084 9976 10085
spec 10122 9988 10123
refl 10116
law 10125
subst 10119 10115 9990 10124 10126
+ 10112 1
+ 5 10120
= 10128 10129
spec 22 10108 10095
spec 10130 9988 10131
subst 10114 10116 9991 10127 10132
* 1 10102
* 5 10102
+ 10134 10135
* 5 10105
* 17 10105
+ 10137 10138
= 10139 1
+ 10109 10135
+ 10112 10138
= 10142 10128
= 10138 1
* 5 51
* 5 10101
+ 10145 10146
* 17 51
* 17 10104
+ 10148 10149
= 10150 1
+ 5 10146
+ 17 10149
= 10153 25
+ 9993 1
* 17 10155
+ 9996 70
= 10156 10157
* 112 8
+ 148 430
= 10159 10160
all 10161
spec 74 5 1624
spec 10162 9974 10163
spec 10158 269 10164
refl 10152
law 10166
subst 10154 10146 9987 10165 10167
+ 1 10149
= 10150 10169
spec 53 5 1624
refl 10147
law 10172
subst 10170 10145 5 10171 10173
subst 10151 10152 9988 10168 10174
* 17 223
+ 10148 70
= 10176 10177
spec 10162 51 10163
spec 10178 10101 10179
subst 10144 10147 9988 10175 10180
refl 10141
law 10182
subst 10143 10135 9988 10181 10183
+ 1 10138
= 10139 10185
= 10137 1
* 1 10101
+ 52 10188
* 5 10104
+ 10145 10190
= 10191 1
+ 1 10188
+ 5 10190
= 10194 8
* 5 10155
+ 9994 59
= 10196 10197
spec 74 1 1624
spec 73 9974 10199
spec 10198 269 10200
refl 10193
law 10202
subst 10195 10188 10108 10201 10203
+ 1 10190
= 10191 10205
spec 53 1 1624
refl 10189
law 10208
subst 10206 52 1 10207 10209
subst 10192 10193 10109 10204 10210
* 5 223
+ 10145 59
= 10212 10213
spec 73 51 10199
spec 10214 10101 10215
subst 10187 10189 10109 10211 10216
refl 10136
law 10218
subst 10186 10134 10109 10217 10219
subst 10140 10141 10110 10184 10220
* 6900 1
+ 59 70
= 10222 10223
spec 80 1 1624
spec 79 5 10225
spec 10224 10102 10226
subst 10107 10136 10110 10221 10227
subst 10107 10110 9991 10133 10228
* 13 6601
* 6900 8229
= 10231 10222
= 8229 1
+ 10101 51
+ 10104 51
= 10235 1
+ 51 269
+ 9974 10237
+ 9993 223
+ 51 10155
= 10239 10240
+ 10034 8
+ 10034 1
+ 5 10243
= 10242 10244
all 10245
spec 34 9974 1624
spec 10246 51 10247
spec 10241 269 10248
+ 269 51
+ 9974 10250
+ 630 51
+ 9993 10252
= 10253 10155
+ 1 630
= 7636 10255
spec 15 269 1624
spec 10256 51 10257
refl 10251
law 10259
subst 10254 10250 10237 10258 10260
+ 10104 1
+ 9993 7636
= 10262 10263
+ 10034 5
+ 10265 1
= 10266 10242
all 10267
spec 23 9974 1624
spec 10268 269 10269
spec 10264 51 10270
subst 10236 10251 10238 10261 10271
subst 10236 10238 10102 10249 10272
s 10101
= 1 10235
+ 10101 0
s 10276
+ 10104 0
s 10278
= 10279 193
add0 10101
law 10281
refl 10277
law 10283
subst 10280 10276 10101 10282 10284
addS 10101 0
law 10286
subst 10236 10277 10274 10285 10287
refl 10234
law 10289
subst 10275 10234 10274 10288 10290
= 8229 193
= 8228 1
+ 51 127
* 10294 269
* 10237 630
= 10296 1
+ 269 9974
spec 10256 9974 10257
+ 6212 9974
* 51 630
+ 10301 9993
+ 1 9993
= 10302 10303
spec 56 269 1624
refl 10300
law 10306
subst 10304 6212 269 10305 10307
* 10237 1
* 269 1
+ 55 10310
= 10309 10311
+ 51 5
* 10313 1
+ 55 59
= 10314 10315
all 10316
spec 80 51 1624
spec 10317 127 10318
spec 10312 269 10319
subst 10297 10300 10298 10308 10320
subst 10297 10298 10101 10299 10321
* 1 630
= 8228 10323
= 678 1
= 1858 8962
spec 15 127 1624
spec 10326 51 10327
= 1 10250
= 10250 1
+ 269 0
s 10331
= 10332 193
add0 127
law 10334
refl 2163
law 10336
subst 10333 2162 127 10335 10337
addS 127 0
law 10339
subst 10330 2163 676 10338 10340
refl 2157
law 10342
subst 10329 2157 676 10341 10343
subst 10325 2157 10294 10328 10344
refl 6600
law 10346
subst 10324 676 10294 10345 10347
subst 10293 10295 10101 10322 10348
refl 6601
law 10350
subst 10292 6600 10101 10349 10351
subst 10233 10274 10234 10291 10352
subst 10233 10234 10102 10273 10353
refl 10230
law 10355
subst 10232 6601 10102 10354 10356
= 9953 8234
spec 9505 1 9506
refl 9949
law 10360
subst 10358 8 13 10359 10361
subst 10100 10230 10103 10357 10362
subst 10100 10103 9991 10229 10363
refl 9950
law 10365
subst 10099 9949 9991 10364 10366
subst 9986 9992 9984 10098 10367
subst 9985 9950 9984 10368 10366
+ 9981 10109
+ 9997 127
+ 9996 10371
+ 17 10372
+ 10373 10112
= 10374 1
+ 9976 9980
+ 9975 10376
+ 1 10377
+ 5 10378
+ 9995 10372
+ 9994 10380
+ 5 10381
+ 17 10382
= 10383 1
+ 5 10377
+ 1 10385
+ 17 10381
+ 5 10387
= 10388 8
= 10387 1
+ 5 10376
+ 9975 10391
+ 17 10380
+ 9994 10393
= 10394 10015
+ 17 10022
+ 9995 25
= 10396 10397
+ 5 113
= 10050 10399
all 10400
spec 34 5 1624
spec 10401 9976 10402
spec 10398 9980 10403
refl 10392
law 10405
subst 10395 10391 9982 10404 10406
+ 17 10015
+ 9994 25
= 10408 10409
spec 10401 9975 10402
spec 10410 10376 10411
subst 10390 10392 9983 10407 10412
refl 10386
law 10414
subst 10389 10385 9983 10413 10415
spec 10401 1 10402
spec 32 10377 10417
subst 10384 10386 9984 10416 10418
+ 9980 10109
+ 5 10420
+ 10372 10112
+ 17 10422
= 10423 25
= 10422 1
+ 9976 9979
+ 9975 10426
+ 1 10427
+ 9977 10428
+ 9995 10371
+ 9994 10430
+ 5 10431
+ 9996 10432
= 10433 1
+ 9977 10427
+ 1 10435
+ 9996 10431
+ 5 10437
= 10438 8
= 10437 1
+ 9977 10426
+ 9975 10441
+ 9996 10430
+ 9994 10443
= 10444 10015
+ 9996 10022
+ 9996 1
+ 9995 10447
= 10446 10448
+ 10035 1
+ 5 10450
= 10038 10451
all 10452
spec 34 9977 1624
spec 10453 9976 10454
spec 10449 9979 10455
refl 10442
law 10457
subst 10445 10441 10376 10456 10458
+ 9996 10015
+ 9994 10447
= 10460 10461
spec 10453 9975 10454
spec 10462 10426 10463
subst 10440 10442 10377 10459 10464
refl 10436
law 10466
subst 10439 10435 10377 10465 10467
+ 9996 8
+ 5 10447
= 10469 10470
spec 10453 1 10454
spec 10471 10427 10472
subst 10434 10436 10378 10468 10473
+ 9979 10109
+ 9977 10475
+ 10371 10112
+ 9996 10477
= 10478 10447
= 10477 1
+ 9976 112
+ 9975 10481
+ 1 10482
+ 9978 10483
+ 9995 127
+ 9994 10485
+ 5 10486
+ 9997 10487
= 10488 1
+ 9978 10482
+ 1 10490
+ 9997 10486
+ 5 10492
= 10493 8
= 10492 1
+ 9978 10481
+ 9975 10496
+ 9997 10485
+ 9994 10498
= 10499 10015
+ 9997 10022
+ 9995 10031
= 10501 10502
* 112 637
+ 10504 8
+ 10504 1
+ 5 10506
= 10505 10507
all 10508
spec 34 9978 1624
spec 10509 9976 10510
spec 10503 112 10511
refl 10497
law 10513
subst 10500 10496 10426 10512 10514
+ 9997 10015
+ 9994 10031
= 10516 10517
spec 10509 9975 10510
spec 10518 10481 10519
subst 10495 10497 10427 10515 10520
refl 10491
law 10522
subst 10494 10490 10427 10521 10523
+ 9997 8
+ 5 10031
= 10525 10526
spec 10509 1 10510
spec 10527 10482 10528
subst 10489 10491 10428 10524 10529
+ 112 10109
+ 9978 10531
+ 127 10112
+ 9997 10533
= 10534 10031
= 10533 1
+ 112 10108
+ 1 10537
+ 127 10111
+ 5 10539
= 10540 8
= 10539 1
+ 112 9976
+ 9975 10543
+ 127 9995
+ 9994 10545
= 10546 10015
spec 2154 9976 2155
refl 10544
law 10549
subst 10547 10543 10481 10548 10550
+ 127 10015
+ 9994 128
= 10552 10553
+ 269 8
+ 5 1858
= 10555 10556
all 10557
spec 34 112 1624
spec 10558 9975 10559
spec 10554 9976 10560
subst 10542 10544 10482 10551 10561
refl 10538
law 10563
subst 10541 10537 10482 10562 10564
+ 127 8
+ 5 128
= 10566 10567
spec 10558 1 10559
spec 10568 10108 10569
subst 10536 10538 10483 10565 10570
refl 10532
law 10572
subst 10535 10531 10483 10571 10573
+ 10371 1
+ 9997 128
= 10575 10576
+ 10504 5
+ 10578 1
= 10579 10505
all 10580
spec 23 9978 1624
spec 10581 112 10582
spec 10577 10109 10583
subst 10480 10532 10484 10574 10584
subst 10480 10484 10428 10530 10585
refl 10476
law 10587
subst 10479 10475 10428 10586 10588
+ 10372 1
+ 9996 10575
= 10590 10591
spec 10040 9979 10041
spec 10592 10109 10593
subst 10425 10476 10429 10589 10594
subst 10425 10429 10378 10474 10595
refl 10421
law 10597
subst 10424 10420 10378 10596 10598
+ 10373 1
+ 17 10590
= 10600 10601
spec 10052 9980 10053
spec 10602 10109 10603
subst 10375 10421 10379 10599 10604
subst 10375 10379 9984 10419 10605
+ 9981 8801
+ 10373 9966
= 10608 10600
= 9966 1
* 10102 1
* 10105 5
= 10612 1
* 10101 1
+ 55 10614
* 10104 5
+ 224 10616
= 10617 1
+ 1 10614
+ 5 10616
= 10620 8
= 10616 1
* 9974 1
+ 10623 10310
* 9993 5
* 630 5
+ 10625 10626
= 10627 1
+ 9975 10310
+ 9994 10626
= 10630 10015
* 630 1
= 10632 10323
spec 66 269 1624
spec 10633 1 10634
refl 10629
law 10636
subst 10631 10310 9976 10635 10637
+ 1 10626
= 10627 10639
= 10625 1
* 127 9976
* 269 9995
= 10643 1
* 1 127
* 10645 269
* 9978 1
* 5 10310
= 10647 10648
spec 86 1 1624
spec 85 127 10650
spec 10649 269 10651
* 127 1
* 10653 269
* 269 5
* 10655 630
= 10656 10323
= 10310 9976
spec 66 127 1624
spec 10658 1 10659
refl 10654
law 10661
subst 10657 10653 10645 10660 10662
= 1 10656
* 10655 1
* 269 59
= 10665 10666
* 10626 1
* 630 59
= 10668 10669
all 10670
spec 86 127 1624
spec 10671 1 10672
spec 10667 269 10673
subst 10664 10654 10642 10674 10662
subst 10644 10654 10646 10663 10675
subst 10644 10646 9975 10652 10676
* 127 10310
* 269 10626
= 10679 10310
refl 10678
law 10681
subst 10680 10310 9976 10635 10682
* 9993 1
* 269 10632
= 10684 10685
spec 10671 269 10672
spec 10686 1 10687
subst 10641 10678 10642 10683 10688
subst 10641 10642 9975 10677 10689
refl 10624
law 10691
subst 10640 10623 9975 10690 10692
subst 10628 10629 10108 10638 10693
* 10104 1
+ 10684 10632
= 10695 10696
* 10265 1
* 10034 1
+ 10699 59
= 10698 10700
all 10701
spec 80 9974 1624
spec 10702 269 10703
spec 10697 1 10704
subst 10622 10624 10108 10694 10705
refl 10619
law 10707
subst 10621 10614 10108 10706 10708
+ 1 10616
= 10617 10710
spec 56 1 1624
refl 10615
law 10713
subst 10711 55 1 10712 10714
subst 10618 10619 10109 10709 10715
* 10105 1
+ 55 10695
= 10717 10718
spec 10317 10101 10318
spec 10719 1 10720
subst 10613 10615 10109 10716 10721
= 9966 64
subst 10723 6601 10102 10354 9969
subst 10610 10611 10109 10722 10724
refl 10607
law 10726
subst 10609 8801 10109 10725 10727
+ 1 9966
= 9972 10729
= 9963 1
= 9963 2153
= 9962 1
= 9962 70
refl 9956
law 10735
subst 10734 6601 10102 10354 10736
subst 10733 10135 9988 10181 10737
refl 9957
law 10739
subst 10732 9956 9988 10738 10740
subst 10731 10018 9981 10056 10741
+ 9957 8801
refl 10743
law 10744
subst 10730 9957 9981 10742 10745
subst 9973 10607 10370 10728 10746
subst 9973 10370 9984 10606 10747
subst 9973 9984 9950 10369 10748
subst 9965 8801 17 9971 10749
subst 9955 9957 630 9961 10750
mp 9951 9952 10751
intro 10752
mp 9948 1624 10753
intro 10754
gen 10755
mp 9942 1624 10756
intro 10757
dne 10758
mp 9939 1624 10759
intro 10760
gen 10761
mp 274 9934 10762
intro 10763
dne 10764
mp 597 9928 10765
intro 10766
intro 10767
intro 10768
gen 10769
gen 10770
gen 10771
gen 10772
gen 10773
mp 607 9921 10774
intro 10775
* 127 112
+ 10777 17
* 781 10778
+ 112 10779
= 10780 1
* 5 112
* 1 10782
* 17 112
* 1 10784
* 112 112
* 17 10786
* 1 10787
+ 17 10784
+ 5 10789
+ 10788 10790
+ 10785 10791
+ 10783 10792
+ 64 10793
* 5 10778
+ 10795 112
* 10796 676
+ 10797 17
= 1 10798
= 10798 1
+ 10788 10789
+ 10785 10801
+ 10783 10802
+ 64 10803
+ 10804 5
* 5 17
* 17 127
* 5 10807
* 112 127
* 5 10809
* 127 127
* 112 10811
* 5 10812
+ 112 10809
+ 10813 10814
+ 10810 10815
+ 10808 10816
+ 10806 10817
+ 10818 17
= 10819 1
+ 10803 5
+ 64 10821
+ 10817 17
+ 10806 10823
+ 10806 1
= 10824 10825
= 10823 1
+ 10802 5
+ 10783 10828
+ 10816 17
+ 10808 10830
+ 10808 1
= 10831 10832
= 10830 1
+ 10801 5
+ 10785 10835
+ 10815 17
+ 10810 10837
+ 10810 1
= 10838 10839
= 10837 1
+ 10789 5
+ 10788 10842
+ 10814 17
+ 10813 10844
+ 10813 1
= 10845 10846
= 10844 1
+ 5 10784
+ 17 10849
+ 112 25
+ 17 113
= 10851 10852
all 10568
spec 34 17 1624
spec 10854 5 10855
spec 10853 10784 10856
+ 10784 5
+ 17 10858
+ 10809 17
+ 112 10860
= 10861 113
+ 10809 1
+ 1 10809
= 10863 10864
spec 15 10784 1624
spec 10865 5 10866
refl 10859
law 10868
subst 10862 10858 10849 10867 10869
+ 10814 1
+ 112 10863
= 10871 10872
+ 2768 1
= 10874 10566
all 10875
spec 23 17 1624
spec 10876 10784 10877
spec 10873 5 10878
subst 10848 10859 10850 10870 10879
subst 10848 10850 10790 10857 10880
refl 10843
law 10882
subst 10847 10842 10790 10881 10883
+ 10815 1
+ 10813 10871
= 10885 10886
* 269 269
* 127 10888
* 17 10889
+ 10890 5
+ 10891 1
+ 10890 8
= 10892 10893
all 10894
spec 23 10788 1624
spec 10895 10789 10896
spec 10887 5 10897
subst 10841 10843 10791 10884 10898
refl 10836
law 10900
subst 10840 10835 10791 10899 10901
+ 10816 1
+ 10810 10885
= 10903 10904
* 17 9974
+ 10906 5
+ 10907 1
+ 10906 8
= 10908 10909
all 10910
spec 23 10785 1624
spec 10911 10801 10912
spec 10905 5 10913
subst 10834 10836 10792 10902 10914
refl 10829
law 10916
subst 10833 10828 10792 10915 10917
+ 10817 1
+ 10808 10903
= 10919 10920
* 112 269
* 17 10922
+ 10923 5
+ 10924 1
+ 10923 8
= 10925 10926
all 10927
spec 23 10783 1624
spec 10928 10802 10929
spec 10921 5 10930
subst 10827 10829 10793 10918 10931
refl 10822
law 10933
subst 10826 10821 10793 10932 10934
+ 10818 1
+ 10806 10919
= 10936 10937
+ 10858 1
+ 10784 8
= 10939 10940
all 10941
spec 23 64 1624
spec 10942 10803 10943
spec 10938 5 10944
subst 10820 10822 10794 10935 10945
= 10798 42
= 10797 1
+ 10785 17
+ 64 10949
* 10950 2149
+ 10810 112
+ 10806 10952
* 10953 10294
= 10954 1
+ 64 10783
+ 10956 10802
+ 10806 10808
+ 10958 1
+ 10806 10832
= 10959 10960
spec 10942 10783 10943
spec 10961 10802 10962
* 64 2149
* 10949 2149
+ 10964 10965
* 10806 10294
* 10952 10294
+ 10967 10968
= 10969 1
+ 10956 10965
+ 10958 10968
= 10972 10959
= 10968 1
+ 10785 10788
+ 10975 10789
+ 10810 10813
+ 10977 1
+ 10810 10846
= 10978 10979
spec 10911 10788 10912
spec 10980 10789 10981
* 10785 2149
* 17 2149
+ 10983 10984
* 10810 10294
* 112 10294
+ 10986 10987
= 10988 1
+ 10975 10984
+ 10977 10987
= 10991 10978
= 10987 1
+ 10148 10784
* 112 51
+ 10995 10809
= 10996 10864
spec 53 17 1624
refl 10994
law 10999
subst 10997 10148 17 10998 11000
* 112 223
+ 10995 430
= 11002 11003
* 127 8
* 127 5
+ 11006 10653
= 11005 11007
all 11008
spec 74 17 1624
spec 11009 51 11010
spec 11004 112 11011
subst 10993 10994 10789 11001 11012
refl 10990
law 11014
subst 10992 10984 10789 11013 11015
+ 1 10987
= 10988 11017
= 10986 1
* 10785 51
* 10785 112
+ 11020 11021
* 10810 51
* 10810 127
+ 11023 11024
= 11025 1
+ 10785 11021
+ 10810 11024
= 11028 10839
= 11024 1
* 10784 112
* 1 11031
* 10809 127
* 5 11033
= 11034 59
* 10809 1
* 112 10653
= 11036 11037
* 11006 1
* 127 59
= 11039 11040
all 11041
spec 86 17 1624
spec 11042 112 11043
spec 11038 112 11044
refl 11032
law 11046
subst 11035 11031 10787 11045 11047
* 10810 1
* 5 11036
= 11049 11050
spec 85 10784 10650
spec 11051 112 11052
subst 11030 11032 10788 11048 11053
refl 11027
law 11055
subst 11029 11021 10788 11054 11056
+ 1 11024
= 11025 11058
spec 53 10785 1624
refl 11022
law 11061
subst 11059 11020 10785 11060 11062
subst 11026 11027 10975 11057 11063
* 10810 223
+ 11023 11049
= 11065 11066
* 10906 8
* 10906 5
* 10906 1
+ 11069 11070
= 11068 11071
all 11072
spec 74 10785 1624
spec 11073 51 11074
spec 11067 112 11075
subst 11019 11022 10975 11064 11076
refl 10985
law 11078
subst 11018 10983 10975 11077 11079
subst 10989 10990 10976 11016 11080
* 10952 1
+ 11049 430
= 11082 11083
* 10907 1
+ 11070 59
= 11085 11086
all 11087
spec 80 10785 1624
spec 11088 17 11089
spec 11084 2149 11090
subst 10974 10985 10976 11081 11091
subst 10974 10976 10802 10982 11092
refl 10971
law 11094
subst 10973 10965 10802 11093 11095
+ 1 10968
= 10969 11097
= 10967 1
* 64 51
* 64 112
+ 11100 11101
* 10806 51
* 10806 127
+ 11103 11104
= 11105 1
+ 64 11101
+ 10806 11104
= 11108 10825
* 10806 1
* 5 70
= 11110 11111
spec 85 5 10650
spec 11112 112 11113
refl 11107
law 11115
subst 11109 11101 10783 11114 11116
+ 1 11104
= 11105 11118
spec 53 64 1624
refl 11102
law 11121
subst 11119 11100 64 11120 11122
subst 11106 11107 10956 11117 11123
* 10806 223
+ 11103 11110
= 11125 11126
* 10784 8
* 10784 5
* 10784 1
+ 11129 11130
= 11128 11131
all 11132
spec 74 64 1624
spec 11133 51 11134
spec 11127 112 11135
subst 11099 11102 10956 11124 11136
refl 10966
law 11138
subst 11098 10964 10956 11137 11139
subst 10970 10971 10957 11096 11140
* 10953 1
+ 11110 11082
= 11142 11143
* 10858 1
+ 11130 59
= 11145 11146
all 11147
spec 80 64 1624
spec 11148 10949 11149
spec 11144 2149 11150
subst 10955 10966 10957 11141 11151
subst 10955 10957 10804 10963 11152
* 10950 256
* 10953 676
= 11155 11142
refl 11154
law 11157
subst 11156 256 2149 2184 11158
* 1 676
= 10797 11160
= 10796 1
+ 64 10785
+ 11163 17
+ 10806 10810
+ 11165 1
+ 10806 10839
= 11166 11167
spec 10942 10785 10943
spec 11168 17 11169
= 10796 2224
= 10795 1
* 1 10849
* 5 25
+ 10806 59
= 11174 11175
spec 73 5 10199
spec 11176 10784 11177
= 10795 59
= 10778 1
= 10778 42
= 10653 10645
spec 66 112 1624
spec 11182 17 11183
refl 576
law 11185
subst 11181 486 10784 11184 11186
subst 11180 10858 10849 10867 11187
refl 579
law 11189
subst 11179 576 10849 11188 11190
subst 11172 11173 11163 11178 11191
refl 580
law 11193
subst 11171 579 11163 11192 11194
subst 11162 11164 10950 11170 11195
refl 581
law 11197
subst 11161 580 10950 11196 11198
subst 10948 11154 10951 11159 11199
subst 10948 10951 10804 11153 11200
refl 582
law 11202
subst 10947 581 10804 11201 11203
subst 10800 10805 10794 10946 11204
subst 10799 582 10794 11205 11203
+ 10788 10849
+ 10785 11207
+ 10783 11208
+ 64 11209
+ 17 11210
+ 17 10809
+ 10813 11212
+ 10810 11213
+ 10808 11214
+ 10806 11215
+ 112 11216
= 11217 1
+ 17 11209
+ 64 11219
+ 112 11215
+ 10806 11221
= 11222 10825
= 11221 1
+ 17 11208
+ 10783 11225
+ 112 11214
+ 10808 11227
= 11228 10832
= 11227 1
+ 17 11207
+ 10785 11231
+ 112 11213
+ 10810 11233
= 11234 10839
= 11233 1
+ 10788 10850
+ 112 11212
+ 10813 11238
= 11239 10846
refl 11237
law 11241
subst 11240 10850 10790 10857 11242
+ 112 10846
+ 10813 113
= 11244 11245
spec 10854 10788 10855
spec 11246 10849 11247
subst 11236 11237 10791 11243 11248
refl 11232
law 11250
subst 11235 11231 10791 11249 11251
+ 112 10839
+ 10810 113
= 11253 11254
spec 10854 10785 10855
spec 11255 11207 11256
subst 11230 11232 10792 11252 11257
refl 11226
law 11259
subst 11229 11225 10792 11258 11260
+ 112 10832
+ 10808 113
= 11262 11263
spec 10854 10783 10855
spec 11264 11208 11265
subst 11224 11226 10793 11261 11266
refl 11220
law 11268
subst 11223 11219 10793 11267 11269
+ 112 10825
+ 10806 113
= 11271 11272
spec 10854 64 10855
spec 11273 11209 11274
subst 11218 11220 10794 11270 11275
= 10780 113
= 10779 1
* 1 112
+ 1 11279
+ 51 11280
* 11281 10849
* 5 127
+ 5 11283
+ 51 11284
* 11285 11212
= 11286 1
+ 10783 10975
+ 64 11288
+ 10849 11289
+ 10808 10977
+ 10806 11291
+ 11212 11292
= 11293 1
+ 10788 10784
+ 10785 11295
+ 10783 11296
+ 64 11297
+ 5 11298
+ 10813 10809
+ 10810 11300
+ 10808 11301
+ 10806 11302
+ 17 11303
= 11304 1
+ 5 11297
+ 64 11306
+ 17 11302
+ 10806 11308
= 11309 10825
= 11308 1
+ 5 11296
+ 10783 11312
+ 17 11301
+ 10808 11314
= 11315 10832
= 11314 1
+ 5 11295
+ 10785 11318
+ 17 11300
+ 10810 11320
= 11321 10839
+ 17 10846
+ 10813 25
= 11323 11324
spec 10401 10788 10402
spec 11325 10784 11326
refl 11319
law 11328
subst 11322 11318 11207 11327 11329
+ 17 10839
+ 10810 25
= 11331 11332
spec 10401 10785 10402
spec 11333 11295 11334
subst 11317 11319 11208 11330 11335
refl 11313
law 11337
subst 11316 11312 11208 11336 11338
+ 17 10832
+ 10808 25
= 11340 11341
spec 10401 10783 10402
spec 11342 11296 11343
subst 11311 11313 11209 11339 11344
refl 11307
law 11346
subst 11310 11306 11209 11345 11347
+ 17 10825
+ 10806 25
= 11349 11350
spec 10401 64 10402
spec 11351 11297 11352
subst 11305 11307 11210 11348 11353
+ 10784 11289
+ 5 11355
+ 10809 11292
+ 17 11357
= 11358 25
= 11357 1
+ 10784 11288
+ 64 11361
+ 10809 11291
+ 10806 11363
= 11364 10825
= 11363 1
+ 10784 10975
+ 10783 11367
+ 10809 10977
+ 10808 11369
= 11370 10832
= 11369 1
+ 10784 10788
+ 10785 11373
+ 10809 10813
+ 10810 11375
= 11376 10839
spec 10865 10788 10866
refl 11374
law 11379
subst 11377 11373 11295 11378 11380
+ 10809 10839
+ 10810 10863
= 11382 11383
+ 9974 8
+ 9974 1
+ 5 11386
= 11385 11387
all 11388
spec 34 10784 1624
spec 11389 10785 11390
spec 11384 10788 11391
subst 11372 11374 11296 11381 11392
refl 11368
law 11394
subst 11371 11367 11296 11393 11395
+ 10809 10832
+ 10808 10863
= 11397 11398
spec 11389 10783 11390
spec 11399 10975 11400
subst 11366 11368 11297 11396 11401
refl 11362
law 11403
subst 11365 11361 11297 11402 11404
+ 10809 10825
+ 10806 10863
= 11406 11407
spec 11389 64 11390
spec 11408 11288 11409
subst 11360 11362 11298 11405 11410
refl 11356
law 11412
subst 11359 11355 11298 11411 11413
+ 11212 1
+ 17 10863
= 11415 11416
spec 10052 10784 10053
spec 11417 11289 11418
subst 11294 11356 11299 11414 11419
subst 11294 11299 11210 11354 11420
* 51 10849
* 11280 10849
+ 11422 11423
* 51 11212
* 11284 11212
+ 11425 11426
= 11427 1
+ 10849 11423
+ 11212 11426
= 11430 11415
= 11426 1
+ 10783 10788
+ 11163 11433
+ 10808 10813
+ 11165 11435
= 11436 1
+ 10785 11433
+ 64 11438
+ 10810 11435
+ 10806 11440
= 11441 10825
+ 10810 10832
+ 10808 10839
= 11443 11444
+ 10906 1
+ 5 11446
= 10909 11447
all 11448
spec 34 10785 1624
spec 11449 10783 11450
spec 11445 10788 11451
refl 11439
law 11453
subst 11442 11438 11288 11452 11454
spec 11168 11433 11169
subst 11437 11439 11289 11455 11456
* 11279 10849
+ 11173 11458
* 5 11212
* 11283 11212
+ 11460 11461
= 11462 1
+ 11163 11458
+ 11165 11461
= 11465 11166
= 11461 1
* 11279 5
* 11279 10784
+ 11468 11469
* 11283 17
* 11283 10809
+ 11471 11472
= 11473 1
+ 10783 11469
+ 10808 11472
= 11476 10832
= 11472 1
* 112 10784
* 1 11479
* 127 10809
* 5 11481
= 11482 59
= 11481 1
* 486 112
* 10777 127
= 11486 10645
refl 11485
law 11488
subst 11487 486 10784 11184 11489
= 1 11486
* 10777 1
* 127 430
= 11492 11493
all 10667
spec 86 112 1624
spec 11495 17 11496
spec 11494 112 11497
subst 11491 11485 11479 11498 11489
subst 11484 11485 11031 11490 11499
subst 11484 11031 10787 11045 11500
refl 11480
law 11502
subst 11483 11479 10787 11501 11503
* 11283 1
* 5 10653
= 11505 11506
spec 85 112 10650
spec 11507 10784 11508
subst 11478 11480 10788 11504 11509
refl 11475
law 11511
subst 11477 11469 10788 11510 11512
+ 1 11472
= 11473 11514
= 11471 1
* 1 148
* 5 146
= 11518 59
spec 11182 5 11183
refl 11517
law 11521
subst 11519 148 10782 11520 11522
spec 11507 5 11508
subst 11516 11517 10783 11523 11524
refl 11470
law 11526
subst 11515 11468 10783 11525 11527
subst 11474 11475 11433 11513 11528
* 11283 25
+ 11471 11505
= 11530 11531
* 17 269
* 11533 8
* 11533 5
* 11533 1
+ 11535 11536
= 11534 11537
all 11538
spec 74 11279 1624
spec 11539 5 11540
spec 11532 10784 11541
subst 11467 11470 11433 11529 11542
refl 11464
law 11544
subst 11466 11458 11433 11543 11545
+ 1 11461
= 11462 11547
refl 11459
law 11549
subst 11548 11173 11163 11178 11550
subst 11463 11464 11434 11546 11551
* 11284 1
+ 59 11505
= 11553 11554
spec 79 11279 10225
spec 11555 10849 11556
subst 11432 11459 11434 11552 11557
subst 11432 11434 11289 11457 11558
refl 11429
law 11560
subst 11431 11423 11289 11559 11561
+ 1 11426
= 11427 11563
= 11425 1
* 51 10784
+ 224 11566
* 51 10809
+ 5094 11568
= 11569 1
+ 5 11566
+ 17 11568
= 11572 25
spec 56 10784 1624
refl 11571
law 11575
subst 11573 11566 10784 11574 11576
+ 1 11568
= 11569 11578
spec 56 5 1624
refl 11567
law 11581
subst 11579 224 5 11580 11582
subst 11570 11571 10849 11577 11583
* 51 25
+ 5094 55
= 11585 11586
* 51 8
+ 224 55
= 11588 11589
all 11590
spec 74 51 1624
spec 11591 5 11592
spec 11587 10784 11593
subst 11565 11567 10849 11584 11594
refl 11424
law 11596
subst 11564 11422 10849 11595 11597
subst 11428 11429 11290 11562 11598
* 11285 1
+ 55 11553
= 11600 11601
spec 10317 11280 10318
spec 11602 10849 11603
subst 11287 11424 11290 11599 11604
subst 11287 11290 11210 11421 11605
* 11281 576
* 11285 10778
= 11608 11600
refl 11607
law 11610
subst 11609 576 10849 11188 11611
* 1 10778
= 10779 11613
= 781 1
+ 11280 51
+ 11284 51
= 11617 1
+ 51 11279
+ 1 11619
+ 5 223
+ 51 8
= 11621 11622
spec 34 1 1624
spec 33 51 11624
spec 11623 11279 11625
+ 11279 51
+ 1 11627
+ 11283 51
+ 5 11629
= 11630 8
+ 11283 1
+ 1 11283
= 11632 11633
spec 15 11279 1624
spec 11634 51 11635
refl 11628
law 11637
subst 11631 11627 11619 11636 11638
+ 11284 1
+ 5 11632
= 11640 11641
spec 22 11279 10095
spec 11642 51 11643
subst 11618 11628 11620 11639 11644
subst 11618 11620 11281 11626 11645
s 11280
= 1 11617
+ 11280 0
s 11649
+ 11284 0
s 11651
= 11652 193
add0 11280
law 11654
refl 11650
law 11656
subst 11653 11649 11280 11655 11657
addS 11280 0
law 11659
subst 11618 11650 11647 11658 11660
refl 11616
law 11662
subst 11648 11616 11647 11661 11663
= 781 193
= 683 1
* 2149 1
* 10294 5
= 11668 1
+ 55 430
+ 224 11006
= 11671 1
+ 1 430
+ 5 11006
= 11674 8
spec 11182 1 11183
refl 11673
law 11677
subst 11675 430 11279 11676 11678
+ 1 11006
= 11671 11680
refl 11670
law 11682
subst 11681 55 1 10712 11683
subst 11672 11673 11280 11679 11684
* 10294 1
+ 55 10653
= 11686 11687
spec 10317 112 10318
spec 11688 1 11689
subst 11669 11670 11280 11685 11690
= 683 64
refl 365
law 11693
subst 11692 256 2149 2184 11694
subst 11666 11667 11280 11691 11695
refl 575
law 11697
subst 11665 365 11280 11696 11698
subst 11615 11647 11616 11664 11699
subst 11615 11616 11281 11646 11700
refl 577
law 11702
subst 11614 575 11281 11701 11703
subst 11278 11607 11282 11612 11704
subst 11278 11282 11210 11606 11705
refl 578
law 11707
subst 11277 577 11210 11706 11708
subst 10781 11211 10794 11276 11709
subst 10781 10794 582 11206 11710
gen 11711
gen 11712
gen 11713
gen 11714
mp 587 10776 11715
intro 11716
imp 556 9530
all 11718
imp 11719 89
all 11720
imp 11721 89
imp 204 11722
all 11723
spec 11723 1 1624
spec 92 1 1624
mp 92 11725 11726
intro 11727
imp 364 9530
all 11729
imp 11730 89
all 11731
imp 11732 89
imp 219 11733
imp 11723 11734
all 11735
= 7 0
imp 11737 89
all 11738
imp 11739 89
imp 11740 565
all 11741
imp 11742 89
all 11743
imp 11744 89
imp 97 11745
ind 11723
* 6 112
s 11748
* 11749 1
* 380 0
s 11751
= 11750 11752
imp 11753 89
all 11754
imp 11755 89
imp 11740 11756
all 11757
spec 11743 0 1624
spec 181 1 1624
imp 97 186
imp 8104 11761
imp 108 1543
imp 2101 11763
all 11764
spec 125 193 1624
spec 11765 0 11766
spec 11762 1 11767
mp 11740 11768 1624
mp 97 11769 2822
mp 180 11760 11770
intro 11771
dne 11772
intro 11773
gen 11774
mp 11758 11759 11775
intro 11776
intro 11777
mp 11746 11747 11778
spec 8760 5 8761
mp 102 11780 8763
mp 219 11781 1624
mp 204 1624 11782
= 7 676
imp 11784 89
all 11785
imp 11786 89
* 8229 17
s 11788
= 9540 11789
imp 11790 89
all 11791
imp 11792 89
imp 11787 11793
all 11794
imp 11795 89
all 11796
imp 11797 89
* 517 5
= 11799 9728
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
all 11804
= 113 112
imp 11806 89
all 11807
imp 11808 89
* 632 5
= 11810 9739
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 2013 11817
imp 2231 11818
imp 8227 11819
imp 8220 11820
imp 1602 8277
imp 421 11822
all 11823
* 800 5
s 9764
= 11825 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 219 11833
imp 8358 11834
imp 11824 11835
imp 8273 11836
all 11837
= 223 637
imp 11839 89
all 11840
imp 11841 89
= 59 805
imp 11843 89
all 11844
imp 11845 89
imp 501 11846
imp 421 11847
all 11848
* 833 5
* 5901 1
s 11851
= 11850 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 219 11859
imp 512 11860
imp 11849 11861
imp 11842 11862
all 11863
all 11864
spec 533 112 1624
spec 11865 17 11866
spec 11838 17 11867
spec 11821 5 11868
mp 497 11869 1624
mp 508 11870 1624
spec 92 17 1624
mp 11809 11871 11872
mp 855 11873 1624
= 7 678
imp 11875 89
all 11876
imp 11877 89
* 9857 17
s 11879
= 9889 11880
imp 11881 89
all 11882
imp 11883 89
imp 11878 11884
all 11885
imp 11886 89
all 11887
imp 11888 89
= 7 1159
imp 11890 89
all 11891
imp 11892 89
* 8510 1
* 8541 17
s 11895
= 11894 11896
imp 11897 89
all 11898
imp 11899 89
imp 11893 11900
all 11901
imp 11902 89
all 11903
imp 11904 89
* 127 11880
+ 11906 17
* 9857 11907
s 11908
= 9889 11909
imp 11910 89
all 11911
imp 11912 89
imp 11878 11913
all 11914
* 17 9728
+ 11916 1
spec 11903 11917 1624
* 833 1
= 11919 5
imp 11920 89
all 11921
imp 11922 89
s 9966
* 9589 11924
* 112 11924
+ 11926 5
* 8229 11927
s 11928
= 1 11909
* 9857 1
s 11931
* 127 11932
+ 11933 1
* 9857 11934
s 11935
* 9859 11932
= 11936 11937
* 8541 1
s 11939
* 5 11940
+ 11941 1
* 8541 11942
s 11943
* 8541 5
s 11945
* 11946 11940
= 11944 11947
all 11948
spec 544 8229 1624
spec 11949 112 11950
spec 11938 5 11951
refl 11929
law 11953
subst 11930 11929 11925 11952 11954
imp 3674 89
* 9859 11880
= 9889 11957
imp 11958 89
all 11959
imp 11960 89
* 8541 269
s 11962
= 11919 11963
imp 11964 89
all 11965
imp 11966 89
* 11963 5
= 11919 11968
imp 11969 89
all 11970
imp 11971 89
imp 11967 11972
= 9809 17
imp 11974 89
all 11975
imp 11976 89
= 9809 69
imp 11978 89
all 11979
imp 11980 89
imp 11977 11981
all 11982
* 193 630
s 11984
spec 441 11985 1624
spec 11983 9589 11986
spec 11973 11924 11987
= 7 269
imp 11989 89
all 11990
imp 11991 89
= 11894 11963
imp 11993 89
all 11994
imp 11995 89
imp 9886 11996
spec 11997 1 1624
spec 210 1 1624
spec 209 127 11999
spec 444 1 1624
spec 443 127 12001
mp 11878 12002 1624
mp 1573 12000 12003
mp 11956 12004 1624
mp 11992 11998 12005
mp 9893 11988 12006
mp 11961 1624 12007
intro 12008
* 8541 112
s 12010
* 11963 12011
= 11894 12012
imp 12013 89
all 12014
imp 12015 89
subst 2692 1 127 1624 2696
* 1159 805
s 12018
* 12019 1
= 12020 5
imp 12021 89
all 12022
imp 12023 89
* 11924 9589
= 1 11957
* 9859 1
* 1 9859
= 12027 12028
spec 66 9589 1624
spec 12029 11924 12030
refl 11925
law 12032
subst 12026 11925 12025 12031 12033
* 5852 1
= 12035 11880
imp 12036 89
all 12037
imp 12038 89
= 12020 12011
imp 12040 89
all 12041
imp 12042 89
* 12011 5
= 12020 12044
imp 12045 89
all 12046
imp 12047 89
imp 12043 12048
* 873 838
s 12050
* 12051 1
= 12052 17
imp 12053 89
all 12054
imp 12055 89
= 12052 69
imp 12057 89
all 12058
imp 12059 89
imp 12056 12060
all 12061
spec 441 5800 1624
spec 12062 11924 12063
spec 12049 9589 12064
* 5800 17
= 12066 11924
spec 12037 17 1624
mp 12067 12068 1624
intro 12069
mp 12039 12065 12070
subst 12024 12025 11925 12034 12071
subst 12016 127 1 12017 12072
mp 11961 1624 12073
intro 12074
mp 11956 12009 12075
intro 12076
dne 12077
subst 11923 11925 11929 11955 12078
intro 12079
gen 12080
mp 11915 11918 12081
intro 12082
mp 11905 1624 12083
intro 12084
gen 12085
mp 11802 1624 12086
intro 12087
dne 12088
mp 11889 1624 12089
intro 12090
gen 12091
mp 11805 11874 12092
intro 12093
dne 12094
mp 11798 1624 12095
intro 12096
gen 12097
mp 11721 11783 12098
intro 12099
dne 12100
intro 12101
intro 12102
gen 12103
mp 11736 11779 12104
mp 11724 11728 12105
intro 12106
intro 12107
gen 12108
gen 12109
mp 574 11717 12110
intro 12111
s 148
* 17 12113
+ 12114 5
* 112 12115
s 12116
= 12117 1
* 17 17
* 5 12119
* 1 12120
* 1 17
+ 12122 10806
+ 12121 12123
+ 51 12124
s 486
* 12126 12113
= 1 12127
= 12127 1
+ 51 10806
+ 51 12122
* 12130 12131
+ 51 10784
+ 51 10782
* 12133 12134
= 12135 1
+ 12121 10806
+ 12131 12137
* 5 10787
+ 12139 10784
+ 12134 12140
= 12141 1
+ 12122 12137
+ 51 12143
+ 10782 12140
+ 51 12145
= 12146 223
+ 12139 1
+ 10782 12148
+ 10782 1
+ 12139 12150
= 12149 12151
+ 10807 8
+ 10807 1
+ 5 12154
= 12153 12155
all 12156
spec 34 12122 1624
spec 12157 12121 12158
spec 12152 10806 12159
refl 12144
law 12161
subst 12147 12143 12124 12160 12162
+ 12134 1
+ 51 12150
= 12164 12165
+ 10313 1
= 12167 11622
all 12168
spec 23 51 1624
spec 12169 12122 12170
spec 12166 12137 12171
subst 12142 12144 12125 12163 12172
* 51 12131
* 10806 12131
+ 12174 12175
* 51 12134
* 10784 12134
+ 12177 12178
= 12179 1
+ 12131 12175
+ 12134 12178
= 12182 12164
= 12178 1
+ 10806 12121
+ 10784 1
+ 1 10784
= 12186 12187
spec 15 10806 1624
spec 12188 12121 12189
* 10806 12122
+ 11103 12191
* 10784 51
* 10784 10782
+ 12193 12194
= 12195 1
+ 10806 12191
+ 10784 12194
= 12198 12186
= 12194 1
* 1 12119
* 5 12201
* 5 10786
* 17 12203
= 12204 1
* 64 12119
spec 11112 12119 11113
* 59 12119
* 69 10786
* 1 10786
= 12209 12210
= 70 12122
spec 66 5 1624
spec 12212 1 12213
refl 12208
law 12215
subst 12211 59 64 12214 12216
= 1 12209
* 148 1
* 112 59
= 12219 12220
all 12221
spec 86 5 1624
spec 12222 1 12223
spec 84 12119 12224
subst 12218 12208 12202 12225 12216
subst 12205 12208 12206 12217 12226
subst 12205 12206 12121 12207 12227
* 17 12122
* 5 12229
* 112 10782
* 17 12231
= 12232 70
= 12231 1
* 12122 17
* 10782 1
* 5 430
= 12236 12237
spec 85 17 10650
spec 12238 17 12239
* 70 17
* 148 112
= 12242 11279
= 430 11279
spec 66 17 1624
spec 12244 1 12245
refl 12241
law 12247
subst 12243 70 12122 12246 12248
= 1 12242
spec 11042 1 11043
spec 12221 17 12251
subst 12250 12241 12229 12252 12248
subst 12234 12241 12235 12249 12253
subst 12234 12235 12201 12240 12254
refl 12230
law 12256
subst 12233 12229 12201 12255 12257
* 17 430
= 11130 12259
spec 12222 17 12223
spec 12260 12122 12261
subst 12200 12230 12202 12258 12262
subst 12200 12202 12121 12228 12263
refl 12197
law 12265
subst 12199 12191 12121 12264 12266
+ 1 12194
= 12195 12268
spec 53 10806 1624
refl 12192
law 12271
subst 12269 11103 10806 12270 12272
subst 12196 12197 12185 12267 12273
* 10784 223
+ 12193 11130
= 12275 12276
* 10809 8
* 10809 5
+ 12279 11036
= 12278 12280
all 12281
spec 74 10806 1624
spec 12282 51 12283
spec 12277 12122 12284
subst 12184 12192 12185 12274 12285
subst 12184 12185 12137 12190 12286
refl 12181
law 12288
subst 12183 12175 12137 12287 12289
+ 1 12178
= 12179 12291
= 12177 1
* 51 51
* 51 12122
+ 12294 12295
* 51 10782
+ 12294 12297
= 12298 1
+ 51 12295
+ 51 12297
= 12301 223
spec 56 12122 1624
refl 12300
law 12304
subst 12302 12295 12122 12303 12305
+ 1 12297
= 12298 12307
spec 56 51 1624
refl 12296
law 12310
subst 12308 12294 51 12309 12311
subst 12299 12300 12131 12306 12312
* 51 223
+ 12294 55
= 12314 12315
spec 11591 51 11592
spec 12316 12122 12317
subst 12293 12296 12131 12313 12318
refl 12176
law 12320
subst 12292 12174 12131 12319 12321
subst 12180 12181 12138 12290 12322
* 12133 1
+ 55 11130
= 12324 12325
spec 10317 10806 10318
spec 12326 12131 12327
subst 12136 12176 12138 12323 12328
subst 12136 12138 12125 12173 12329
* 12130 535
* 12133 12113
= 12332 12324
= 12113 1
+ 12122 51
+ 1 10782
= 12150 12336
spec 15 12122 1624
spec 12337 51 12338
s 12122
+ 10782 51
= 1 12341
= 12341 1
+ 12122 0
s 12344
+ 10782 0
s 12346
= 12347 193
add0 12122
law 12349
refl 12345
law 12351
subst 12348 12344 12122 12350 12352
addS 12122 0
law 12354
subst 12343 12345 12340 12353 12355
refl 12335
law 12357
subst 12342 12335 12340 12356 12358
= 12113 193
refl 535
law 12361
subst 12360 70 12122 12246 12362
subst 12334 12340 12335 12359 12363
subst 12334 12335 12131 12339 12364
refl 12331
law 12366
subst 12333 535 12131 12365 12367
* 1 12113
= 12127 12369
= 12126 1
+ 10806 51
spec 12188 51 12189
s 10806
+ 10784 51
= 1 12375
= 12375 1
+ 10806 0
s 12378
+ 10784 0
s 12380
= 12381 193
add0 10806
law 12383
refl 12379
law 12385
subst 12382 12378 10806 12384 12386
addS 10806 0
law 12388
subst 12377 12379 12374 12387 12389
refl 12372
law 12391
subst 12376 12372 12374 12390 12392
= 12126 193
spec 12244 5 12245
refl 540
law 12396
subst 12394 69 10806 12395 12397
subst 12371 12374 12372 12393 12398
subst 12371 12372 12130 12373 12399
refl 541
law 12401
subst 12370 540 12130 12400 12402
subst 12129 12331 12132 12368 12403
subst 12129 12132 12125 12330 12404
subst 12128 541 12125 12405 12402
+ 12124 51
+ 10782 10784
+ 12139 12408
+ 12409 51
= 12410 1
+ 51 12123
+ 12121 12412
+ 12139 223
+ 51 12148
= 12414 12415
* 17 10812
+ 12417 8
+ 12417 1
+ 5 12419
= 12418 12420
all 12421
spec 34 12121 1624
spec 12422 51 12423
spec 12416 12123 12424
+ 12123 51
+ 12121 12426
+ 12408 51
+ 12139 12428
= 12429 12148
= 12428 1
+ 12122 12130
+ 10782 223
= 12433 12165
spec 12157 51 12158
spec 12434 10806 12435
+ 12122 12372
+ 10782 12375
= 12438 12150
refl 12437
law 12440
subst 12439 12372 12130 12373 12441
+ 12408 1
+ 10782 12186
= 12443 12444
+ 10807 5
+ 12446 1
= 12447 12153
all 12448
spec 23 12122 1624
spec 12449 10806 12450
spec 12445 51 12451
subst 12431 12437 12432 12442 12452
subst 12431 12432 12412 12436 12453
refl 12427
law 12455
subst 12430 12426 12412 12454 12456
+ 12409 1
+ 12139 12443
= 12458 12459
+ 12417 5
+ 12461 1
= 12462 12418
all 12463
spec 23 12121 1624
spec 12464 12123 12465
spec 12460 51 12466
subst 12411 12427 12413 12457 12467
subst 12411 12413 12125 12425 12468
s 12124
= 1 12410
+ 12124 0
s 12472
+ 12409 0
s 12474
= 12475 193
add0 12124
law 12477
refl 12473
law 12479
subst 12476 12472 12124 12478 12480
addS 12124 0
law 12482
subst 12411 12473 12470 12481 12483
refl 12407
law 12485
subst 12471 12407 12470 12484 12486
= 12117 193
= 12116 1
* 1 10806
+ 12490 5
+ 1 12491
* 17 12492
* 5 10784
+ 12494 17
+ 5 12495
* 112 12496
= 12497 1
* 17 12491
+ 70 12499
* 112 12495
+ 148 12501
= 12502 1
+ 12122 12499
+ 10782 12501
= 12505 12150
= 12501 1
* 17 12490
+ 12508 69
* 112 12494
+ 12510 486
= 12511 1
+ 12121 69
+ 12139 486
= 12514 12148
refl 12513
law 12516
subst 12515 69 10806 12395 12517
+ 1 486
= 12511 12519
= 12510 1
* 17 10806
* 1 12522
* 5 11479
= 12524 59
= 11479 1
* 10806 17
spec 12260 17 12261
* 69 17
= 11485 11279
refl 12529
law 12531
subst 12530 69 10806 12395 12532
= 1 11485
* 486 1
* 112 70
= 12535 12536
spec 11042 5 11043
spec 12537 17 12538
subst 12534 12529 12522 12539 12532
subst 12526 12529 12527 12533 12540
subst 12526 12527 12120 12528 12541
refl 12523
law 12543
subst 12525 12522 12120 12542 12544
* 12122 10806
spec 12238 10806 12239
* 70 10806
* 148 10784
= 12549 10785
refl 12548
law 12551
subst 12550 70 12122 12246 12552
= 1 12549
spec 12221 10806 12251
subst 12554 12548 12508 12555 12552
subst 12521 12548 12546 12553 12556
subst 12521 12546 12523 12547 12557
subst 12521 12523 12121 12545 12558
refl 12509
law 12560
subst 12520 12508 12121 12559 12561
subst 12512 12513 12137 12518 12562
+ 12494 1
* 112 12564
+ 12510 430
= 12565 12566
spec 11009 12490 11010
spec 12567 5 12568
subst 12507 12509 12137 12563 12569
refl 12504
law 12571
subst 12506 12499 12137 12570 12572
+ 1 12501
= 12502 12574
refl 12500
law 12576
subst 12575 70 12122 12246 12577
subst 12503 12504 12143 12573 12578
spec 11009 1 11010
spec 10161 12491 12580
subst 12498 12500 12143 12579 12581
subst 12498 12143 12124 12160 12582
= 12116 430
= 12115 1
+ 12491 1
+ 12495 5
= 12587 1
+ 12490 13
+ 12494 8
+ 5 12564
= 12590 12591
* 17 10809
+ 12593 8
+ 12593 1
+ 5 12595
= 12594 12596
all 12597
spec 34 12490 1624
spec 12598 1 12599
spec 12592 5 12600
+ 12490 8
+ 12494 18
= 12603 12564
refl 12602
law 12605
subst 12604 8 13 10359 12606
+ 12495 1
+ 12494 25
= 12608 12609
+ 12593 5
+ 12611 1
= 12612 12594
all 12613
spec 23 12490 1624
spec 12614 5 12615
spec 12610 1 12616
subst 12588 12602 12589 12607 12617
subst 12588 12589 12492 12601 12618
= 12115 13
= 12114 1
* 5 12131
* 17 12134
= 12623 1
+ 5 12490
spec 9505 12490 9506
* 5 12122
+ 10145 12627
* 17 10782
+ 10148 12629
= 12630 1
+ 5 12627
+ 17 12629
= 12633 25
= 12629 1
* 64 17
spec 11112 17 11113
* 59 17
* 69 112
= 12639 11279
refl 12638
law 12641
subst 12640 59 64 12214 12642
= 1 12639
spec 84 17 12224
subst 12644 12638 12627 12645 12642
subst 12635 12638 12636 12643 12646
subst 12635 12636 12490 12637 12647
refl 12632
law 12649
subst 12634 12627 12490 12648 12650
+ 1 12629
= 12630 12652
refl 12628
law 12654
subst 12653 10145 5 10171 12655
subst 12631 12632 12625 12651 12656
spec 10178 12122 10179
subst 12624 12628 12625 12657 12658
subst 12624 12625 12491 12626 12659
= 12114 70
refl 536
law 12662
subst 12661 535 12131 12365 12663
subst 12621 12622 12491 12660 12664
refl 537
law 12666
subst 12620 536 12491 12665 12667
subst 12585 12586 12492 12619 12668
refl 538
law 12670
subst 12584 537 12492 12669 12671
subst 12489 12493 12124 12583 12672
refl 539
law 12674
subst 12488 538 12124 12673 12675
subst 12118 12470 12407 12487 12676
subst 12118 12407 12125 12469 12677
subst 12118 12125 541 12406 12678
gen 12679
gen 12680
gen 12681
mp 545 12112 12682
intro 12683
* 4326 5
* 5800 1
s 12686
= 12685 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
= 58 269
imp 12695 89
all 12696
spec 8226 193 1624
spec 336 1 1624
mp 336 12698 12699
= 113 127
imp 12701 89
all 12702
imp 12703 89
imp 750 186
imp 8066 12705
spec 11765 17 11766
spec 12706 112 12707
+ 193 5
= 12709 17
spec 554 5 1624
+ 6 17
= 12712 1
+ 51 13
+ 168 5
= 1 12715
= 12715 1
+ 51 17
+ 12718 5
= 12719 1
+ 51 18
= 12721 223
refl 11622
law 12723
subst 12722 8 13 10359 12724
+ 12718 1
+ 51 25
= 12726 12727
spec 12169 5 12170
spec 12728 1 12729
subst 12720 11622 12714 12725 12730
= 12715 13
spec 9505 51 9506
= 1 1735
= 1735 1
+ 17 0
s 12736
= 12737 193
add0 5
law 12739
refl 1772
law 12741
subst 12738 1771 5 12740 12742
addS 5 0
law 12744
subst 12735 1772 6 12743 12745
refl 1511
law 12747
subst 12734 1511 6 12746 12748
subst 1718 1511 10313 12733 12749
refl 7
law 12751
subst 12732 6 10313 12750 12752
subst 12717 12167 12714 12731 12753
subst 12716 7 12714 12754 12752
+ 223 5
spec 12169 1 12170
spec 12168 5 12757
= 12712 42
refl 12709
law 12760
subst 12759 193 223 1785 12761
subst 12713 12756 12714 12758 12762
subst 12713 12714 7 12755 12763
subst 12713 7 17 1624 12764
mp 12710 12711 12765
intro 12766
mp 556 12708 12767
mp 12704 12768 1624
mp 2013 12700 12769
* 4409 5
s 12035
= 12771 12772
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
* 4326 1
* 4325 4325
* 4325 12781
s 12782
= 12780 12783
imp 12784 89
all 12785
= 223 4325
imp 12787 89
all 12788
imp 12789 89
spec 484 513 1624
= 223 683
imp 12792 89
all 12793
imp 12794 89
imp 421 12795
imp 9676 12796
spec 428 168 1624
spec 12797 269 12798
mp 2051 12799 9707
mp 8273 12800 1624
mp 12790 12791 12801
* 4464 5
s 12020
= 12803 12804
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
* 676 17
* 676 4408
* 12812 12813
+ 12814 5
* 4409 12815
= 12816 12772
imp 12817 89
all 12818
imp 12819 89
* 256 4325
* 2507 12821
+ 12822 1
spec 12809 12823 1624
* 4326 12823
* 5800 12822
s 12826
= 12825 12827
spec 12818 12822 1624
= 12816 1
* 4326 12822
+ 12831 12780
* 4409 12814
+ 12833 12771
= 12834 1
+ 12831 12783
* 4408 4408
* 4408 12837
s 12838
+ 12833 12839
= 12840 1
* 631 12822
s 12842
+ 12831 12843
* 6396 12814
s 12845
+ 12833 12846
= 12847 1
+ 4326 631
* 12849 12822
s 12850
+ 4409 6396
* 12852 12814
s 12853
* 1 12814
s 12855
= 12854 12856
= 1 5852
= 5852 1
+ 256 168
* 12860 630
s 12861
+ 676 256
* 12863 637
s 12864
= 12865 1
+ 4325 631
s 12867
= 1 12852
+ 4409 1
+ 4408 1
s 12871
= 12870 12872
spec 11 4325 1624
spec 12873 631 12874
refl 12849
law 12876
subst 12869 12849 12868 12875 12877
= 12865 193
* 12863 1
+ 686 365
= 12880 12881
+ 678 5
* 12883 1
+ 8972 59
= 12884 12885
all 12886
spec 80 256 1624
spec 12887 168 12888
spec 12882 630 12889
refl 12862
law 12891
subst 12879 12861 12867 12890 12892
subst 12866 12868 12849 12878 12893
* 1 637
s 12895
= 5852 12896
+ 256 17
s 12898
= 1 12863
addS 256 17
law 12901
refl 12860
law 12903
subst 12900 12860 12899 12902 12904
+ 676 112
= 1 12906
refl 12898
law 12908
subst 12907 12898 127 1624 12909
subst 2567 127 12898 12910 2569
subst 10325 12899 12860 12905 12911
refl 5800
law 12913
subst 12897 676 12860 12912 12914
subst 12859 12862 12849 12894 12915
subst 12858 5800 12849 12916 12914
refl 12851
law 12918
subst 12857 12849 5800 12917 12919
+ 12831 12842
s 12921
+ 12833 12845
s 12923
= 12924 193
= 1 12853
* 12852 1
* 4409 1
* 6396 1
+ 12928 12929
= 12927 12930
+ 4464 5
* 12932 1
* 4464 1
+ 12934 59
= 12933 12935
all 12936
spec 80 4326 1624
spec 12937 631 12938
spec 12931 12822 12939
refl 12850
law 12941
subst 12926 12850 12921 12940 12942
refl 12922
law 12944
subst 12925 12921 12850 12943 12945
addS 12831 12842
law 12947
subst 12848 12922 12851 12946 12948
subst 12848 12851 12827 12920 12949
+ 12833 193
= 12840 12951
= 1 12845
= 12845 1
* 168 2507
* 630 12821
* 12955 12956
* 637 12813
* 1 12958
= 12959 12838
* 256 12812
= 1 12961
= 12961 1
* 168 5
* 256 12964
* 256 17
* 676 12966
= 12967 686
refl 12965
law 12969
subst 12968 12964 630 1624 12970
+ 12494 10782
+ 10806 12972
+ 5 12973
= 1 12967
= 12967 1
+ 5 10806
* 2149 12977
* 10294 10789
= 12979 1
+ 12977 12972
+ 10789 1
+ 17 12186
= 12982 12983
spec 10052 10806 10053
spec 12984 12972 12985
* 51 12977
* 112 12977
+ 12987 12988
* 51 10789
* 127 10789
+ 12990 12991
= 12992 1
+ 12977 12988
+ 10789 12991
= 12995 12982
= 12991 1
+ 10782 12494
+ 1 10807
= 12154 12999
spec 15 10782 1624
spec 13000 12494 13001
* 112 10806
+ 148 13003
* 127 10784
+ 146 13005
= 13006 1
+ 10782 13003
+ 10807 13005
= 13009 12154
= 13005 1
* 5 486
* 17 10777
= 13013 70
refl 13012
law 13015
subst 13014 486 10784 11184 13016
* 10782 17
* 10807 1
* 17 10653
= 13019 13020
spec 12222 112 12223
spec 13021 17 13022
* 148 17
* 146 112
= 13025 11279
refl 13024
law 13027
subst 13026 148 10782 11520 13028
= 1 13025
* 146 1
* 127 70
= 13031 13032
spec 11495 5 11496
spec 13033 17 13034
subst 13030 13024 13003 13035 13028
subst 13011 13024 13018 13029 13036
subst 13011 13018 13012 13023 13037
subst 13011 13012 12494 13017 13038
refl 13008
law 13040
subst 13010 13003 12494 13039 13041
+ 1 13005
= 13006 13043
refl 13004
law 13045
subst 13044 148 10782 11520 13046
subst 13007 13008 12998 13042 13047
* 127 25
+ 146 10653
= 13049 13050
* 269 8
+ 10655 10310
= 13052 13053
all 13054
spec 74 112 1624
spec 13055 5 13056
spec 13051 10806 13057
subst 12997 13004 12998 13048 13058
subst 12997 12998 12972 13002 13059
refl 12994
law 13061
subst 12996 12988 12972 13060 13062
+ 1 12991
= 12992 13064
= 12990 1
* 51 10806
+ 224 13067
+ 5094 11566
= 13069 1
+ 5 13067
+ 17 11566
= 13072 25
spec 56 10806 1624
refl 13071
law 13075
subst 13073 13067 10806 13074 13076
+ 1 11566
= 13069 13078
refl 13068
law 13080
subst 13079 224 5 11580 13081
subst 13070 13071 12977 13077 13082
spec 11587 10806 11593
subst 13066 13068 12977 13083 13084
refl 12989
law 13086
subst 13065 12987 12977 13085 13087
subst 12993 12994 12981 13063 13088
spec 11688 12977 11689
subst 12980 12989 12981 13089 13090
subst 12980 12981 12974 12986 13091
* 2149 12964
* 10294 12966
= 13094 11686
= 12966 1
* 12718 5
* 2149 17
= 13098 1
+ 224 69
+ 5094 486
= 13101 1
+ 5 69
+ 17 486
= 13104 25
refl 13103
law 13106
subst 13105 69 10806 12395 13107
= 13101 12519
refl 13100
law 13110
subst 13109 224 5 11580 13111
subst 13102 13103 12977 13108 13112
= 11667 11670
spec 10317 17 10318
spec 13114 5 13115
subst 13099 13100 12977 13113 13116
= 12966 12122
= 256 1
spec 7888 51 7889
= 1 2152
= 2152 1
= 2161 193
add0 17
law 13124
refl 12737
law 13126
subst 13123 12736 17 13125 13127
addS 17 0
law 13129
subst 13122 12737 168 13128 13130
refl 1735
law 13132
subst 13121 1735 168 13131 13133
subst 13119 1735 12718 13120 13134
refl 12964
law 13136
subst 13118 168 12718 13135 13137
subst 13096 13097 12977 13117 13138
refl 13093
law 13140
subst 13095 12964 12977 13139 13141
* 1 12966
= 12967 13143
subst 13144 256 2149 2184 12970
subst 12976 13093 12978 13142 13145
subst 12976 12978 12974 13092 13146
subst 12975 12965 12974 13147 12970
+ 5 10782
* 12718 13149
+ 17 10807
* 2149 13151
= 13152 1
+ 10806 12494
+ 13149 13154
+ 10784 12593
+ 13151 13156
= 13157 1
+ 10782 13154
+ 5 13159
+ 10807 13156
+ 17 13161
= 13162 25
= 13161 1
+ 10806 12998
+ 10807 12593
+ 10784 13166
= 13167 12186
refl 13165
law 13169
subst 13168 12998 12972 13002 13170
+ 10807 12186
+ 10784 12154
= 13172 13173
+ 10922 8
+ 10922 1
+ 5 13176
= 13175 13177
all 13178
spec 34 10782 1624
spec 13179 10806 13180
spec 13174 12494 13181
subst 13164 13165 12973 13171 13182
refl 13160
law 13184
subst 13163 13159 12973 13183 13185
+ 13151 1
+ 17 12154
= 13187 13188
spec 10052 10782 10053
spec 13189 13154 13190
subst 13158 13160 12974 13186 13191
* 51 13149
* 17 13149
+ 13193 13194
* 51 13151
* 112 13151
+ 13196 13197
= 13198 1
+ 13149 13194
+ 13151 13197
= 13201 13187
= 13197 1
+ 69 12629
* 112 10807
+ 486 13205
= 13206 1
+ 10806 12629
+ 10784 13205
= 13209 12186
= 13205 1
* 10806 112
spec 12260 112 12261
* 486 127
= 13214 10645
refl 12639
law 13216
subst 13215 69 10806 12395 13217
= 1 13214
spec 12537 112 12538
subst 13219 12639 12629 13220 13217
subst 13211 12639 13212 13218 13221
subst 13211 13212 12494 13213 13222
refl 13208
law 13224
subst 13210 12629 12494 13223 13225
+ 1 13205
= 13206 13227
refl 13204
law 13229
subst 13228 69 10806 12395 13230
subst 13207 13208 13154 13226 13231
* 112 25
+ 486 430
= 13233 13234
spec 11009 5 11010
spec 13235 10782 13236
subst 13203 13204 13154 13232 13237
refl 13200
law 13239
subst 13202 13194 13154 13238 13240
+ 1 13197
= 13198 13242
= 13196 1
+ 224 12297
* 51 10807
+ 5094 13246
= 13247 1
+ 5 12297
+ 17 13246
= 13250 25
spec 56 10782 1624
refl 13249
law 13253
subst 13251 12297 10782 13252 13254
+ 1 13246
= 13247 13256
refl 13245
law 13258
subst 13257 224 5 11580 13259
subst 13248 13249 13149 13255 13260
spec 11587 10782 11593
subst 13244 13245 13149 13261 13262
refl 13195
law 13264
subst 13243 13193 13149 13263 13265
subst 13199 13200 13155 13241 13266
spec 13114 13149 13115
subst 13153 13195 13155 13267 13268
subst 13153 13155 12974 13192 13269
* 12718 2507
* 2149 12812
= 13272 11667
= 12812 1
* 2149 5
* 10294 17
= 13276 1
+ 224 148
+ 5094 146
= 13279 1
+ 5 148
+ 17 146
= 13282 25
refl 13281
law 13284
subst 13283 148 10782 11520 13285
+ 1 146
= 13279 13287
refl 13278
law 13289
subst 13288 224 5 11580 13290
subst 13280 13281 13149 13286 13291
spec 11688 5 11689
subst 13277 13278 13149 13292 13293
= 12812 12122
refl 2507
law 13296
subst 13295 256 2149 2184 13297
subst 13274 13275 13149 13294 13298
refl 13271
law 13300
subst 13273 2507 13149 13299 13301
* 1 12812
= 12961 13303
refl 12955
law 13305
subst 13304 168 12718 13135 13306
subst 12963 13271 13150 13302 13307
subst 12963 13150 12974 13270 13308
subst 12963 12974 12965 13148 13309
subst 12963 12965 4325 12971 13310
subst 12962 12955 4325 13311 13306
* 4408 1
= 13313 12838
= 1 12958
= 12958 1
* 630 256
* 13317 4325
* 637 676
* 13319 4408
* 1 4408
= 13320 13321
* 637 1
= 13323 12895
spec 66 630 1624
spec 13324 256 13325
refl 13318
law 13327
subst 13322 13317 4325 13326 13328
= 1 13320
* 13319 1
* 637 686
= 13331 13332
* 805 5
* 13334 1
* 805 59
= 13335 13336
all 13337
spec 86 630 1624
spec 13338 256 13339
spec 13333 4325 13340
subst 13330 13318 12956 13341 13328
subst 13316 13318 12781 13329 13342
refl 12956
law 13344
subst 13315 12956 12781 13343 13345
refl 12782
law 13347
subst 13314 12781 12956 13346 13348
subst 12960 4325 12955 13312 13349
* 12812 1
* 6396 13351
* 12961 13323
= 13352 13353
* 6415 59
* 805 1
* 683 13356
= 13355 13357
all 13358
* 4104 59
* 921 70
= 13360 13361
all 13362
all 13363
spec 492 168 1624
spec 13364 630 13365
spec 13359 2507 13366
spec 13354 12821 13367
subst 12954 12957 12782 13350 13368
refl 12842
law 13370
subst 12953 12842 12782 13369 13371
refl 12836
law 13373
subst 12952 12782 12842 13372 13374
subst 12841 12844 12827 12950 13375
+ 12833 1
= 12834 13377
refl 12832
law 13379
subst 13378 12780 12783 1624 13380
subst 12835 12836 12827 13376 13381
+ 12814 1
* 4409 13383
+ 12833 12928
= 13384 13385
* 4464 8
+ 12803 12934
= 13387 13388
all 13389
spec 74 4326 1624
spec 13390 12822 13391
spec 13386 1 13392
subst 12830 12832 12827 13382 13393
mp 12828 12829 13394
intro 13395
mp 12820 12824 13396
intro 13397
mp 12811 1624 13398
intro 13399
gen 13400
mp 12786 12802 13401
intro 13402
dne 13403
mp 12779 1624 13404
intro 13405
gen 13406
mp 12697 12770 13407
intro 13408
dne 13409
mp 12694 1624 13410
intro 13411
gen 13412
mp 218 1624 13413
intro 13414
dne 13415
intro 13416
intro 13417
intro 13418
intro 13419
gen 13420
gen 13421
gen 13422
gen 13423
mp 534 12684 13424
intro 13425
* 10777 69
= 13427 1
* 112 83
* 112 69
* 127 13430
= 13431 1
* 112 11111
* 146 148
= 1 13434
spec 13033 70 13034
refl 488
law 13437
subst 13435 488 13433 13436 13438
= 13431 10653
= 13430 1
* 17 148
= 1 13442
= 13442 1
= 13442 70
refl 11111
law 13446
subst 13445 70 12122 12246 13447
subst 13444 12627 12490 12648 13448
subst 13443 11111 12490 13449 13447
* 17 64
= 13003 1
* 1 69
= 13012 59
refl 13453
law 13455
subst 13454 69 10806 12395 13456
* 12122 5
spec 12238 5 12239
* 70 5
= 13024 12122
refl 13460
law 13462
subst 13461 70 12122 12246 13463
= 1 13024
spec 12221 5 12251
subst 13465 13460 13451 13466 13463
subst 13452 13460 13458 13464 13467
subst 13452 13458 13453 13459 13468
subst 13452 13453 12490 13457 13469
= 13430 430
refl 83
law 13472
subst 13471 59 64 12214 13473
subst 13441 13451 12490 13470 13474
subst 13441 12490 11111 13450 13475
refl 13429
law 13477
subst 13440 83 11111 13476 13478
subst 13432 13433 488 13439 13479
spec 11494 59 11497
subst 13428 13429 488 13480 13481
gen 13482
gen 13483
gen 13484
gen 13485
mp 493 13426 13486
intro 13487
spec 475 1 1624
mp 421 13489 1624
* 168 1
* 17 12119
s 13492
= 13491 13493
imp 13494 89
all 13495
imp 13496 89
s 59
* 6 13498
= 13499 479
spec 13495 13498 1624
s 64
* 193 13502
* 1 1
* 1 13504
s 13505
= 13503 13506
subst 2788 5 193 1624 2820
* 6 5
s 13509
* 2566 13510
= 13511 1
+ 13504 13505
+ 13504 13513
+ 13504 13514
+ 1 13515
+ 1 13516
+ 1 13517
+ 51 13518
+ 51 13519
* 193 193
* 193 13521
s 13522
* 6 6
* 6 13524
s 13525
= 1 13526
= 13526 1
+ 13519 51
+ 477 478
+ 477 13530
+ 477 13531
+ 5 13532
+ 5 13533
+ 5 13534
+ 51 13535
+ 13536 51
= 13537 1
+ 13518 51
+ 51 13539
+ 13535 51
+ 51 13541
= 13542 223
= 13541 1
+ 51 13517
+ 1 13545
spec 11623 13517 11625
+ 13517 51
+ 1 13548
+ 13534 51
+ 5 13550
= 13551 8
= 13550 1
+ 51 13516
+ 1 13554
spec 11623 13516 11625
+ 13516 51
+ 1 13557
+ 13533 51
+ 5 13559
= 13560 8
= 13559 1
+ 51 13515
+ 1 13563
spec 11623 13515 11625
+ 13515 51
+ 1 13566
+ 13532 51
+ 5 13568
= 13569 8
= 13568 1
+ 51 13514
+ 13504 13572
+ 477 223
+ 477 1
+ 51 13575
= 13574 13576
+ 12119 8
+ 12119 1
+ 5 13579
= 13578 13580
all 13581
spec 34 13504 1624
spec 13582 51 13583
spec 13577 13514 13584
+ 13514 51
+ 13504 13586
+ 13531 51
+ 477 13588
= 13589 13575
= 13588 1
+ 51 13513
+ 13504 13592
spec 13577 13513 13584
+ 13513 51
+ 13504 13595
+ 13530 51
+ 477 13597
= 13598 13575
= 13597 1
+ 51 13505
+ 13504 13601
spec 13577 13505 13584
+ 13505 51
+ 13504 13604
+ 478 51
+ 477 13606
= 13607 13575
+ 478 1
+ 1 478
= 13609 13610
spec 15 13505 1624
spec 13611 51 13612
refl 13605
law 13614
subst 13608 13604 13601 13613 13615
+ 13530 1
+ 477 13609
= 13617 13618
+ 12119 5
+ 13620 1
= 13621 13578
all 13622
spec 23 13504 1624
spec 13623 13505 13624
spec 13619 51 13625
subst 13600 13605 13602 13616 13626
subst 13600 13602 13592 13603 13627
refl 13596
law 13629
subst 13599 13595 13592 13628 13630
+ 13531 1
+ 477 13617
= 13632 13633
spec 13623 13513 13624
spec 13634 51 13635
subst 13591 13596 13593 13631 13636
subst 13591 13593 13572 13594 13637
refl 13587
law 13639
subst 13590 13586 13572 13638 13640
+ 13532 1
+ 477 13632
= 13642 13643
spec 13623 13514 13624
spec 13644 51 13645
subst 13571 13587 13573 13641 13646
subst 13571 13573 13563 13585 13647
refl 13567
law 13649
subst 13570 13566 13563 13648 13650
+ 13533 1
+ 5 13642
= 13652 13653
spec 22 13515 10095
spec 13654 51 13655
subst 13562 13567 13564 13651 13656
subst 13562 13564 13554 13565 13657
refl 13558
law 13659
subst 13561 13557 13554 13658 13660
+ 13534 1
+ 5 13652
= 13662 13663
spec 22 13516 10095
spec 13664 51 13665
subst 13553 13558 13555 13661 13666
subst 13553 13555 13545 13556 13667
refl 13549
law 13669
subst 13552 13548 13545 13668 13670
+ 13535 1
+ 5 13662
= 13672 13673
spec 22 13517 10095
spec 13674 51 13675
subst 13544 13549 13546 13671 13676
subst 13544 13546 13519 13547 13677
refl 13540
law 13679
subst 13543 13539 13519 13678 13680
+ 13536 1
+ 51 13672
= 13682 13683
spec 12169 13518 12170
spec 13684 51 13685
subst 13538 13540 13520 13681 13686
s 13519
= 1 13537
+ 13519 0
s 13690
+ 13536 0
s 13692
= 13693 193
add0 13519
law 13695
refl 13691
law 13697
subst 13694 13690 13519 13696 13698
addS 13519 0
law 13700
subst 13538 13691 13688 13699 13701
refl 13529
law 13703
subst 13689 13529 13688 13702 13704
= 13526 193
= 13525 1
+ 1 13504
+ 1 13708
+ 51 13709
* 223 13710
+ 5 477
+ 5 13712
+ 51 13713
* 10313 13714
= 13715 1
+ 1 13514
+ 13710 13717
+ 5 13531
+ 13714 13719
= 13720 1
+ 13709 13717
+ 51 13722
+ 13713 13719
+ 51 13724
= 13725 223
= 13724 1
+ 13708 13717
+ 1 13728
+ 13712 13719
+ 5 13730
= 13731 8
= 13730 1
+ 13504 13717
+ 1 13734
+ 477 13719
+ 5 13736
= 13737 8
+ 477 8
+ 5 13575
= 13739 13740
spec 13582 1 13583
spec 13741 13514 13742
refl 13735
law 13744
subst 13738 13734 13516 13743 13745
+ 13712 1
= 13747 13740
spec 22 13504 10095
spec 13748 13717 13749
subst 13733 13735 13517 13746 13750
refl 13729
law 13752
subst 13732 13728 13517 13751 13753
+ 13713 1
+ 5 13747
= 13755 13756
spec 22 13708 10095
spec 13757 13717 13758
subst 13727 13729 13518 13754 13759
refl 13723
law 13761
subst 13726 13722 13518 13760 13762
+ 13714 1
+ 51 13755
= 13764 13765
spec 12169 13709 12170
spec 13766 13717 13767
subst 13721 13723 13519 13763 13768
* 51 13710
* 1 13710
+ 13770 13771
* 51 13714
* 5 13714
+ 13773 13774
= 13775 1
+ 13710 13771
+ 13714 13774
= 13778 13764
= 13774 1
* 1 13709
+ 52 13781
* 5 13713
+ 10145 13783
= 13784 1
+ 1 13781
+ 5 13783
= 13787 8
= 13783 1
* 1 13708
+ 13504 13790
* 5 13712
+ 477 13792
= 13793 13575
* 5 8
+ 477 59
= 13795 13796
spec 73 1 10199
spec 13797 13504 13798
refl 13791
law 13800
subst 13794 13790 13513 13799 13801
spec 13797 13708 13798
subst 13789 13791 13514 13802 13803
refl 13786
law 13805
subst 13788 13781 13514 13804 13806
+ 1 13783
= 13784 13808
refl 13782
law 13810
subst 13809 52 1 10207 13811
subst 13785 13786 13717 13807 13812
spec 10214 13709 10215
subst 13780 13782 13717 13813 13814
refl 13777
law 13816
subst 13779 13771 13717 13815 13817
+ 1 13774
= 13775 13819
= 13773 1
* 51 13709
+ 12294 13822
* 51 13713
+ 12294 13824
= 13825 1
+ 51 13822
+ 51 13824
= 13828 223
= 13824 1
* 51 13708
+ 55 13831
* 51 13712
+ 224 13833
= 13834 1
+ 1 13831
+ 5 13833
= 13837 8
= 13833 1
* 51 13504
+ 55 13840
* 51 477
+ 224 13842
= 13843 1
+ 1 13840
+ 5 13842
= 13846 8
spec 56 13504 1624
refl 13845
law 13849
subst 13847 13840 13504 13848 13850
+ 1 13842
= 13843 13852
refl 13841
law 13854
subst 13853 55 1 10712 13855
subst 13844 13845 13708 13851 13856
spec 11591 1 11592
spec 11590 13504 13858
subst 13839 13841 13708 13857 13859
refl 13836
law 13861
subst 13838 13831 13708 13860 13862
+ 1 13833
= 13834 13864
refl 13832
law 13866
subst 13865 55 1 10712 13867
subst 13835 13836 13709 13863 13868
spec 11590 13708 13858
subst 13830 13832 13709 13869 13870
refl 13827
law 13872
subst 13829 13822 13709 13871 13873
+ 1 13824
= 13825 13875
refl 13823
law 13877
subst 13876 12294 51 12309 13878
subst 13826 13827 13710 13874 13879
spec 12316 13709 12317
subst 13821 13823 13710 13880 13881
refl 13772
law 13883
subst 13820 13770 13710 13882 13884
subst 13776 13777 13718 13818 13885
spec 10317 1 10318
spec 10316 13710 13887
subst 13716 13772 13718 13886 13888
subst 13716 13718 13519 13769 13889
* 223 13521
* 10313 13524
= 13892 10314
= 13524 1
* 223 223
* 10313 10313
= 13896 1
+ 223 13708
spec 12168 13708 12757
* 1 223
+ 12314 13900
* 51 10313
* 5 10313
+ 13902 13903
= 13904 1
+ 223 13900
+ 10313 13903
= 13907 12167
= 13903 1
+ 52 13504
+ 10145 477
+ 1 477
= 13911 13912
refl 13910
law 13914
subst 13913 52 1 10207 13915
spec 10214 1 10215
subst 13909 13910 13708 13916 13917
refl 13906
law 13919
subst 13908 13900 13708 13918 13920
+ 1 13903
= 13904 13922
= 13902 1
+ 12294 224
= 13925 1
+ 51 55
+ 51 224
= 13928 223
refl 13927
law 13930
subst 13929 55 1 10712 13931
+ 1 224
= 13925 13933
refl 12315
law 13935
subst 13934 12294 51 12309 13936
subst 13926 13927 223 13932 13937
spec 12316 1 12317
subst 13924 12315 223 13938 13939
refl 13901
law 13941
subst 13923 12314 223 13940 13942
subst 13905 13906 13898 13921 13943
spec 10316 223 13887
subst 13897 13901 13898 13944 13945
subst 13897 13898 13710 13899 13946
* 223 193
* 10313 6
= 13949 10314
refl 13948
law 13951
subst 13950 193 223 1785 13952
* 1 6
= 13524 13954
refl 13521
law 13956
subst 13955 193 223 1785 13957
subst 13894 13948 13895 13953 13958
subst 13894 13895 13710 13947 13959
refl 13891
law 13961
subst 13893 13521 13710 13960 13962
* 1 13524
= 13525 13964
refl 13522
law 13966
subst 13965 193 223 1785 13967
subst 13707 13891 13711 13963 13968
subst 13707 13711 13519 13890 13969
refl 13523
law 13971
subst 13706 13522 13519 13970 13972
subst 13528 13688 13529 13705 13973
subst 13528 13529 13520 13687 13974
subst 13527 13523 13520 13975 13972
+ 51 223
+ 51 13708
* 13977 13978
+ 51 10313
+ 51 13712
* 13980 13981
= 13982 1
+ 1 13717
+ 51 13984
+ 13978 13985
+ 5 13719
+ 51 13987
+ 13981 13988
= 13989 1
+ 13708 13985
+ 51 13991
+ 13712 13988
+ 51 13993
= 13994 223
= 13993 1
+ 13504 13985
+ 1 13997
+ 477 13988
+ 5 13999
= 14000 8
= 13999 1
+ 13504 13984
+ 51 14003
+ 477 13987
+ 51 14005
= 14006 223
= 14005 1
spec 13741 13717 13742
subst 14008 13735 13517 13746 14009
refl 14004
law 14011
subst 14007 14003 13517 14010 14012
spec 13577 13984 13584
subst 14002 14004 13545 14013 14014
refl 13998
law 14016
subst 14001 13997 13545 14015 14017
spec 13748 13985 13749
subst 13996 13998 13546 14018 14019
subst 13996 13546 13519 13547 14020
refl 13992
law 14022
subst 13995 13991 13519 14021 14023
+ 13981 1
+ 51 13747
= 14025 14026
spec 12169 13708 12170
spec 14027 13985 14028
subst 13990 13992 13520 14024 14029
* 51 13978
* 223 13978
+ 14031 14032
* 51 13981
* 10313 13981
+ 14034 14035
= 14036 1
+ 13978 14032
+ 13981 14035
= 14039 14025
= 14035 1
+ 1 13513
+ 13978 14042
+ 5 13530
+ 13981 14044
= 14045 1
+ 13708 14042
+ 51 14047
+ 13712 14044
+ 51 14049
= 14050 223
= 14049 1
+ 13504 14042
+ 1 14053
+ 477 14044
+ 5 14055
= 14056 8
spec 13741 13513 13742
refl 14054
law 14059
subst 14057 14053 13717 14058 14060
spec 13748 14042 13749
subst 14052 14054 13984 14061 14062
refl 14048
law 14064
subst 14051 14047 13984 14063 14065
spec 14027 14042 14028
subst 14046 14048 13985 14066 14067
* 1 13978
+ 14031 14069
* 5 13981
+ 14034 14071
= 14072 1
+ 13978 14069
+ 13981 14071
= 14075 14025
= 14071 1
+ 52 13790
+ 10145 13792
= 14079 1
+ 1 13790
+ 5 13792
= 14082 8
refl 14081
law 14084
subst 14083 13790 13513 13799 14085
+ 1 13792
= 14079 14087
refl 14078
law 14089
subst 14088 52 1 10207 14090
subst 14080 14081 14042 14086 14091
spec 10214 13708 10215
subst 14077 14078 14042 14092 14093
refl 14074
law 14095
subst 14076 14069 14042 14094 14096
+ 1 14071
= 14072 14098
= 14034 1
+ 12294 13831
+ 12294 13833
= 14102 1
+ 51 13831
+ 51 13833
= 14105 223
refl 14104
law 14107
subst 14106 13831 13708 13860 14108
= 14102 13864
refl 14101
law 14111
subst 14110 12294 51 12309 14112
subst 14103 14104 13978 14109 14113
spec 12316 13708 12317
subst 14100 14101 13978 14114 14115
refl 14070
law 14117
subst 14099 14031 13978 14116 14118
subst 14073 14074 14043 14097 14119
spec 10316 13978 13887
subst 14041 14070 14043 14120 14121
subst 14041 14043 13985 14068 14122
refl 14038
law 14124
subst 14040 14032 13985 14123 14125
+ 1 14035
= 14036 14127
refl 14033
law 14129
subst 14128 14031 13978 14116 14130
subst 14037 14038 13986 14126 14131
* 13980 1
+ 55 10314
= 14133 14134
spec 10317 223 10318
spec 14135 13978 14136
subst 13983 14033 13986 14132 14137
subst 13983 13986 13520 14030 14138
* 193 1
s 14140
* 13977 14141
* 13980 13510
= 14143 14133
= 13510 1
+ 13708 51
+ 13712 51
= 14147 1
+ 51 13504
+ 1 14149
spec 11623 13504 11625
+ 13504 51
+ 1 14152
+ 477 51
+ 5 14154
= 14155 8
= 13575 13912
spec 15 13504 1624
spec 14157 51 14158
refl 14153
law 14160
subst 14156 14152 14149 14159 14161
spec 13748 51 13749
subst 14148 14153 14150 14162 14163
subst 14148 14150 13978 14151 14164
s 13708
= 1 14147
+ 13708 0
s 14168
+ 13712 0
s 14170
= 14171 193
add0 13708
law 14173
refl 14169
law 14175
subst 14172 14168 13708 14174 14176
addS 13708 0
law 14178
subst 14148 14169 14166 14177 14179
refl 14146
law 14181
subst 14167 14146 14166 14180 14182
= 13510 193
= 13509 1
* 223 1
* 10313 5
= 14187 1
+ 55 13504
+ 224 477
= 14190 13912
refl 14189
law 14192
subst 14191 55 1 10712 14193
spec 10316 1 13887
subst 14188 14189 13708 14194 14195
= 13509 64
refl 14140
law 14198
subst 14197 193 223 1785 14199
subst 14185 14186 13708 14196 14200
refl 14141
law 14202
subst 14184 14140 13708 14201 14203
subst 14145 14166 14146 14183 14204
subst 14145 14146 13978 14165 14205
refl 14142
law 14207
subst 14144 14141 13978 14206 14208
* 1 13510
= 13511 14210
s 193
= 2566 1
+ 223 51
+ 10313 51
= 14215 1
+ 51 1747
+ 51 1511
= 14218 223
refl 14217
law 14220
subst 14219 1747 223 1767 14221
spec 12168 51 12757
subst 14216 14217 13977 14222 14223
s 223
= 1 14215
+ 223 0
s 14227
+ 10313 0
s 14229
= 14230 193
add0 223
law 14232
refl 14228
law 14234
subst 14231 14227 223 14233 14235
addS 223 0
law 14237
subst 14216 14228 14225 14236 14238
refl 14214
law 14240
subst 14226 14214 14225 14239 14241
= 2566 193
refl 14212
law 14244
subst 14243 193 223 1785 14245
subst 14213 14225 14214 14242 14246
subst 14213 14214 13977 14224 14247
* 14212 14141
refl 14249
law 14250
subst 14211 14212 13977 14248 14251
subst 13512 14142 13979 14209 14252
subst 13512 13979 13520 14139 14253
subst 13512 13520 13523 13976 14254
subst 13507 193 5 13508 14255
mp 13500 13501 14256
intro 14257
mp 13497 1624 14258
intro 14259
gen 14260
mp 196 13490 14261
intro 14262
dne 14263
intro 14264
gen 14265
mp 485 13488 14266
intro 14267
spec 198 1 1624
= 0 1
imp 14270 89
imp 421 14271
spec 189 0 1624
spec 14272 1 14273
mp 421 14274 1624
subst 2692 1 0 1624 2696
mp 14270 14275 14276
intro 14277
mp 192 14269 14278
intro 14279
gen 14280
mp 476 14268 14281
intro 14282
= 8 256
imp 14284 89
all 14285
imp 14286 89
imp 14287 460
imp 421 14288
all 14289
imp 14290 464
imp 14291 89
imp 14292 89
imp 421 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 472 14298
all 14299
= 8 0
imp 14301 89
all 14302
imp 14303 89
imp 14304 460
imp 421 14305
all 14306
imp 14307 200
imp 14308 89
imp 14309 89
imp 421 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
ind 472
= 59 168
imp 14317 89
all 14318
imp 14319 89
imp 14304 14320
imp 421 14321
all 14322
imp 102 89
imp 14323 14324
imp 14325 89
imp 14326 89
imp 336 14327
imp 14328 89
spec 14313 193 1624
mp 336 1624 12699
= 223 0
imp 14332 89
all 14333
imp 14334 89
spec 181 0 1624
spec 2089 0 2706
mp 421 14337 1624
mp 14304 14338 1624
mp 14335 14336 14339
intro 14340
dne 14341
intro 14342
intro 14343
gen 14344
mp 14323 1624 14345
mp 102 14346 8763
intro 14347
mp 14326 14331 14348
intro 14349
mp 14329 14330 14350
intro 14351
mp 14315 14316 14352
imp 1592 460
imp 421 14354
all 14355
imp 14356 2009
imp 14357 89
imp 14358 89
imp 421 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
* 5 168
= 223 14365
imp 14366 89
all 14367
imp 14368 89
* 17 256
= 59 14370
imp 14371 89
all 14372
imp 14373 89
imp 14287 14374
imp 421 14375
all 14376
= 113 14365
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14377 14382
imp 14383 89
imp 14384 89
imp 14369 14385
imp 14386 89
spec 14362 13954 1624
spec 428 1 1624
spec 427 6 14389
mp 421 14390 1624
mp 2047 14391 2056
mp 14369 1624 14392
= 1 168
imp 14394 89
= 70 112
imp 14396 89
all 14397
imp 14398 89
= 70 148
imp 14400 89
all 14401
imp 14402 89
imp 14399 14403
spec 441 1 1624
spec 440 5 14405
spec 14404 168 14406
imp 501 549
imp 421 14408
spec 14409 1 1624
mp 421 14410 1624
spec 443 17 12001
spec 209 168 11999
mp 14287 14413 1624
mp 14395 14414 1624
mp 364 14412 14415
mp 456 14411 14416
mp 460 14407 14417
mp 14374 1624 14418
intro 14419
= 64 14365
spec 14372 5 1624
= 12122 14370
subst 2692 1 168 1624 2696
* 1 256
= 365 14425
spec 66 168 1624
spec 14426 5 14427
subst 14423 168 1 14424 14428
mp 14421 14422 14429
intro 14430
mp 14374 1624 14431
intro 14432
mp 14395 14420 14433
intro 14434
dne 14435
intro 14436
intro 14437
gen 14438
mp 14377 1624 14439
= 8 14365
imp 14441 89
all 14442
imp 14443 89
spec 1869 1 1870
spec 2038 13954 14445
mp 121 14446 1624
spec 451 1 1624
spec 450 6 14448
mp 2047 14449 2056
mp 14444 14447 14450
mp 14381 14440 14451
intro 14452
mp 14384 14393 14453
intro 14454
mp 14387 14388 14455
intro 14456
intro 14457
mp 121 1624 1624
intro 14459
intro 14460
mp 465 1624 14461
intro 14462
dne 14463
mp 121 14458 14464
intro 14465
mp 463 1624 1624
intro 14467
intro 14468
mp 465 1624 14469
intro 14470
dne 14471
mp 463 14466 14472
intro 14473
mp 466 1624 1624
intro 14475
intro 14476
mp 468 1624 14477
intro 14478
dne 14479
mp 466 14474 14480
intro 14481
mp 468 1624 8044
intro 14483
dne 14484
mp 421 14482 14485
intro 14486
mp 469 14487 1624
mp 14364 1624 14488
intro 14489
gen 14490
mp 471 1624 14491
intro 14492
dne 14493
intro 14494
gen 14495
mp 14300 14353 14496
gen 14497
mp 474 14283 14498
intro 14499
+ 10148 1
= 14501 69
imp 14502 89
all 14503
imp 14504 89
= 25 10148
imp 14506 89
all 14507
imp 14508 89
= 113 10995
imp 14510 89
all 14511
imp 14512 89
+ 10995 1
= 14514 5
imp 14515 89
all 14516
imp 14517 89
imp 14518 121
imp 14513 14519
spec 2039 10145 2040
spec 14520 59 14521
= 5 10145
imp 3398 121
spec 110 5 1624
spec 14524 10145 14525
= 1 10148
refl 10145
law 14528
subst 14527 10145 5 10171 14529
mp 14523 14526 14530
mp 14509 14522 14531
= 14514 148
imp 14533 89
all 14534
imp 14535 89
imp 421 14536
imp 11809 14537
= 147 11006
imp 14539 89
all 14540
imp 14541 89
imp 108 14542
imp 2231 14543
all 14544
= 1858 112
imp 14546 89
all 14547
imp 14548 89
* 269 17
+ 14550 1
= 14551 148
imp 14552 89
all 14553
imp 14554 89
imp 108 14555
imp 14549 14556
all 14557
all 14558
spec 157 5 1624
spec 14559 5 14560
spec 14545 51 14561
spec 14538 1 14562
mp 8079 14563 8081
mp 421 14564 1624
mp 14505 14532 14565
intro 14566
gen 14567
gen 14568
mp 452 14500 14569
intro 14570
= 1740 1511
imp 14572 89
all 14573
imp 14574 89
= 10874 18
imp 14576 89
all 14577
imp 14578 89
imp 14579 2036
all 14580
spec 166 5 1624
spec 14581 1 14582
spec 164 51 14583
= 1740 168
imp 14585 89
all 14586
imp 14587 89
+ 2152 1
= 14589 256
imp 14590 89
all 14591
imp 14592 89
= 14589 5
imp 14594 89
all 14595
imp 14596 89
imp 1543 14597
imp 14593 14598
+ 2157 1
= 14600 17
imp 14601 89
all 14602
imp 14603 89
= 14600 5
imp 14605 89
all 14606
imp 14607 89
imp 108 14608
imp 14604 14609
all 14610
spec 125 1511 1624
spec 14611 6 14612
spec 14599 1747 14613
= 1511 6
imp 12735 14597
spec 110 1511 1624
spec 14616 6 14617
subst 14394 6 10313 12750 1723
subst 12735 10313 6 14619 12733
mp 14615 14618 14620
mp 14588 14614 14621
= 7 1511
imp 14623 89
all 14624
imp 14625 89
spec 1694 1747 1703
mp 173 14627 1624
= 193 1747
imp 1765 186
spec 110 193 1624
spec 14630 1747 14631
mp 14629 14632 1828
mp 14626 14628 14633
mp 1734 14622 14634
mp 14575 14584 14635
intro 14636
gen 14637
gen 14638
mp 445 14571 14639
intro 14640
= 10653 486
imp 14642 89
all 14643
imp 14644 89
* 112 64
= 14646 69
spec 14643 64 1624
* 127 10806
= 14649 1
* 430 5
* 11006 17
= 14652 12122
refl 14651
law 14654
subst 14653 430 17 1624 14655
= 1 14652
spec 11495 1 11496
spec 11041 5 14658
subst 14657 14651 14646 14659 14655
subst 14650 14651 69 14656 14660
mp 14647 14648 14661
intro 14662
mp 14645 1624 14663
intro 14664
gen 14665
mp 433 1624 14666
intro 14667
dne 14668
intro 14669
gen 14670
gen 14671
gen 14672
mp 442 14641 14673
intro 14674
+ 12294 1
= 14676 69
imp 14677 89
all 14678
imp 14679 89
= 223 12294
imp 14681 89
all 14682
imp 14683 89
= 14676 5
imp 14685 89
all 14686
imp 14687 89
imp 14688 421
imp 14684 14689
spec 2090 12294 2091
spec 14690 59 14691
= 51 12294
= 51 1
imp 14694 421
spec 110 51 1624
spec 14695 12294 14696
= 1 12294
refl 12294
law 14699
subst 14698 12294 51 12309 14700
mp 14693 14697 14701
mp 14684 14692 14702
= 14676 148
imp 14704 89
all 14705
imp 14706 89
imp 421 14707
imp 611 14708
= 9687 11006
imp 14710 89
all 14711
imp 14712 89
imp 108 14713
imp 497 14714
all 14715
spec 9702 5 9703
spec 14716 51 14717
spec 14709 1 14718
mp 417 14719 1624
mp 421 14720 1624
mp 14680 14703 14721
intro 14722
intro 14723
gen 14724
gen 14725
mp 429 14675 14726
intro 14727
imp 393 89
all 14729
= 8781 17
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
imp 731 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
* 193 5
spec 377 14741 1624
spec 14740 17 14742
imp 739 89
all 14744
imp 14745 89
spec 14744 1 1624
imp 8788 739
* 514 1
+ 14749 5
= 14750 630
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
imp 7753 14755
imp 14756 89
imp 14757 8119
all 14758
= 386 637
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 384 14764
imp 14765 89
= 637 395
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 384 14771
imp 14772 89
imp 14766 14773
all 14774
all 14775
spec 406 112 1624
spec 14776 17 14777
spec 14759 5 14778
spec 14748 1 14779
mp 393 14780 1624
mp 402 14747 14781
intro 14782
mp 14746 1624 14783
intro 14784
gen 14785
mp 14730 14743 14786
intro 14787
dne 14788
gen 14789
gen 14790
gen 14791
mp 413 14728 14792
intro 14793
mp 392 1624 8915
intro 14795
dne 14796
mp 384 1624 14797
mp 390 1624 1624
intro 14799
intro 14800
mp 392 1624 14801
intro 14802
dne 14803
spec 273 1 1624
= 1 8928
subst 14806 386 127 1624 8936
subst 4822 386 395 8937 14807
mp 396 14805 14808
intro 14809
mp 275 1624 14810
intro 14811
gen 14812
mp 389 14804 14813
intro 14814
dne 14815
mp 399 14798 14816
intro 14817
intro 14818
gen 14819
gen 14820
gen 14821
gen 14822
mp 407 14794 14823
intro 14824
= 366 168
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 364 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 376 14835
all 14836
= 7 168
imp 14838 89
all 14839
imp 14840 89
+ 13491 5
= 14842 0
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 14841 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
ind 376
+ 58 0
= 14854 0
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 336 14859
imp 14860 89
spec 14850 0 1624
* 193 0
+ 14863 0
= 14864 0
spec 14856 0 1624
* 6 0
+ 14867 0
= 14868 1
mul0 193
law 14870
add0 14863
law 14872
subst 14869 14863 0 14871 14873
mp 14865 14866 14874
intro 14875
mp 14858 14331 14876
intro 14877
mp 14861 14862 14878
intro 14879
mp 14852 14853 14880
+ 686 5
= 14882 256
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 11787 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
mp 370 1624 1624
intro 14893
intro 14894
mp 372 1624 14895
intro 14896
dne 14897
+ 8972 5
= 14899 676
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 11878 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
= 6 256
imp 14910 89
+ 4601 1
= 14912 676
imp 14913 89
all 14914
imp 14915 89
+ 686 168
= 14917 256
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 14916 14922
imp 14923 89
spec 14907 6 1624
imp 1718 89
= 258 5
imp 14927 89
all 14928
imp 14929 89
imp 14926 14930
imp 1543 14931
spec 210 6 1624
spec 14932 256 14933
mp 8087 14934 1624
mp 14911 14935 1624
mp 14916 1624 14936
+ 365 6
= 14938 168
spec 14919 1 1624
+ 683 168
= 14941 1
s 366
s 8958
= 14944 193
refl 14943
law 14946
subst 14945 366 17 1624 14947
addS 365 5
law 14949
subst 14942 14943 168 14948 14950
mp 14939 14940 14951
intro 14952
mp 14921 14937 14953
intro 14954
mp 14924 14925 14955
intro 14956
mp 14909 1624 14957
intro 14958
+ 686 0
= 14960 256
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 9676 14965
imp 14966 89
spec 14907 0 1624
spec 336 112 1624
mp 9676 1624 14969
* 256 193
+ 14971 0
= 14972 168
spec 14962 193 1624
+ 9394 0
= 14975 1
+ 365 256
= 9239 1
+ 64 1
+ 64 168
= 14979 14980
= 1 676
subst 14394 6 256 1624 1723
refl 256
law 14984
subst 14982 256 6 14983 14985
+ 58 6
refl 14987
law 14988
subst 14981 6 256 14986 14989
subst 14978 14938 168 14951 14990
mulS 256 1
law 14992
add0 14971
law 14994
subst 14976 14971 14977 14993 14995
subst 14976 14977 168 14991 14996
mp 14973 14974 14997
intro 14998
mp 14964 14970 14999
intro 15000
mp 14967 14968 15001
intro 15002
mp 14909 1624 15003
intro 15004
mp 14911 14959 15005
intro 15006
dne 15007
mp 14909 1624 15008
intro 15009
gen 15010
mp 369 14898 15011
intro 15012
dne 15013
intro 15014
mp 372 1624 9130
intro 15016
dne 15017
mp 364 15015 15018
mp 14892 1624 15019
intro 15020
gen 15021
mp 375 1624 15022
intro 15023
dne 15024
intro 15025
gen 15026
mp 14837 14881 15027
gen 15028
mp 378 14825 15029
intro 15030
s 239
s 15032
= 15033 231
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 229 15038
imp 15039 89
= 15033 248
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 246 15045
imp 15046 89
= 15033 271
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 268 15052
imp 15053 89
= 15033 286
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 284 15059
imp 15060 89
= 15033 304
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 302 15066
imp 15067 89
imp 15061 15068
imp 15054 15069
imp 341 15070
all 15071
all 15072
all 15073
imp 15047 89
imp 15074 15075
imp 15076 89
imp 15077 89
imp 15047 15078
imp 15079 89
imp 15080 89
imp 15040 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
spec 358 15033 1624
s 12294
= 223 15088
imp 15089 89
all 15090
imp 15091 89
* 1 15088
+ 15093 0
= 15033 15094
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
imp 15092 15099
imp 15100 89
* 239 51
s 15102
= 240 15103
imp 15104 89
all 15105
imp 15106 89
* 1 15103
+ 15108 51
= 15033 15109
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 15107 15114
imp 15115 89
* 256 51
s 15117
= 169 15118
imp 15119 89
all 15120
imp 15121 89
* 1 15118
+ 15123 17
= 15033 15124
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 15122 15129
imp 15130 89
* 257 51
s 15132
= 7 15133
imp 15134 89
all 15135
imp 15136 89
* 1 15133
+ 15138 5
= 15033 15139
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 15137 15144
imp 15145 89
* 296 51
s 15147
= 295 15148
imp 15149 89
all 15150
imp 15151 89
* 1 15148
+ 15153 18
= 15033 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15152 15159
imp 15160 89
imp 15146 15161
imp 15131 15162
imp 341 15163
all 15164
all 15165
all 15166
imp 15116 89
imp 15167 15168
imp 15169 89
imp 15170 89
imp 15116 15171
imp 15172 89
imp 15173 89
imp 15101 15174
imp 15175 89
spec 15084 51 1624
+ 51 51
= 15178 15088
spec 15090 51 1624
= 1 15088
= 15088 1
= 1 15178
= 15178 1
+ 51 0
s 15185
= 15186 193
add0 51
law 15188
refl 15186
law 15190
subst 15187 15185 51 15189 15191
addS 51 0
law 15193
subst 15184 15186 239 15192 15194
refl 15178
law 15196
subst 15183 15178 239 15195 15197
= 15088 193
refl 15088
law 15200
subst 15199 12294 51 12309 15201
subst 15182 239 15178 15198 15202
subst 15181 15088 15178 15203 15201
mp 15179 15180 15204
intro 15205
mp 15092 1624 15206
* 239 15088
+ 15208 0
= 15033 15209
spec 15096 239 1624
= 15033 1
+ 51 15178
+ 51 15213
= 1 15209
= 15209 1
+ 15214 0
add0 15214
law 15218
= 15209 1769
= 15208 1
* 15178 15178
= 15222 1
+ 15178 15178
+ 15178 1
= 15225 13977
spec 12169 51 12170
spec 15226 15178 15227
* 51 15178
+ 15229 15229
= 15230 1
+ 15178 15229
= 15232 15225
= 15229 1
+ 12294 12294
= 15235 1
+ 51 12294
= 15237 223
refl 15237
law 15239
subst 15238 12294 51 12309 15240
+ 1 12294
= 15235 15242
refl 15235
law 15244
subst 15243 12294 51 12309 15245
subst 15236 15237 15178 15241 15246
spec 12316 51 12317
subst 15234 15235 15178 15247 15248
refl 15232
law 15250
subst 15233 15229 15178 15249 15251
+ 1 15229
= 15230 15253
refl 15230
law 15255
subst 15254 15229 15178 15249 15256
subst 15231 15232 15224 15252 15257
* 15178 1
+ 55 55
= 15259 15260
spec 10317 51 10318
spec 15261 15178 15262
subst 15223 15230 15224 15258 15263
subst 15223 15224 15214 15228 15264
* 15178 15088
= 15266 15259
refl 15266
law 15268
subst 15267 15088 15178 15203 15269
= 15208 15093
refl 15208
law 15272
subst 15271 239 15178 15198 15273
subst 15221 15266 15222 15270 15274
subst 15221 15222 15214 15265 15275
refl 15209
law 15277
subst 15220 15208 15214 15276 15278
subst 15216 15217 15214 15219 15279
subst 15215 15209 15214 15280 15278
+ 15213 51
= 15282 1
+ 15178 51
+ 51 15284
= 15285 223
spec 15226 51 15227
refl 15285
law 15288
subst 15286 15284 15213 15287 15289
+ 15213 1
+ 51 15225
= 15291 15292
spec 12169 15178 12170
spec 15293 51 15294
subst 15283 15285 15214 15290 15295
s 15213
= 1 15282
+ 15213 0
s 15299
= 15300 193
add0 15213
law 15302
refl 15300
law 15304
subst 15301 15299 15213 15303 15305
addS 15213 0
law 15307
subst 15283 15300 15297 15306 15308
refl 15282
law 15310
subst 15298 15282 15297 15309 15311
= 15033 193
= 15032 1
s 15178
= 1 15284
= 15284 1
+ 15178 0
s 15318
= 15319 193
add0 15178
law 15321
refl 15319
law 15323
subst 15320 15318 15178 15322 15324
addS 15178 0
law 15326
subst 15317 15319 15315 15325 15327
refl 15284
law 15329
subst 15316 15284 15315 15328 15330
= 15032 193
refl 15032
law 15333
subst 15332 239 15178 15198 15334
subst 15314 15315 15284 15331 15335
subst 15314 15284 15213 15287 15336
refl 15033
law 15338
subst 15313 15032 15213 15337 15339
subst 15212 15297 15282 15312 15340
subst 15212 15282 15214 15296 15341
subst 15212 15214 15209 15281 15342
mp 15210 15211 15343
intro 15344
mp 15098 15207 15345
intro 15346
mp 15101 1624 15347
+ 239 51
= 15349 15103
spec 15105 51 1624
= 15349 1
= 1 15103
= 15103 1
= 15103 193
= 15102 1
* 15178 51
= 15357 1
spec 15261 51 15262
subst 15358 15235 15178 15247 15359
= 15102 52
refl 15102
law 15362
subst 15361 239 15178 15198 15363
subst 15356 15357 15178 15360 15364
refl 15103
law 15366
subst 15355 15102 15178 15365 15367
subst 15354 15315 15284 15331 15368
subst 15354 15284 15213 15287 15369
subst 15353 15103 15213 15370 15367
= 15349 1747
refl 15349
law 15373
subst 15372 239 15178 15198 15374
subst 15352 15284 15213 15287 15375
subst 15352 15213 15103 15371 15376
mp 15350 15351 15377
intro 15378
mp 15107 1624 15379
* 51 15103
+ 15381 51
= 15033 15382
spec 15111 51 1624
= 1 15382
= 15382 1
= 15382 1747
= 15381 1
* 51 15213
= 15389 1
+ 12294 15229
= 15391 1
+ 51 15229
= 15393 223
refl 15393
law 15395
subst 15394 15229 15178 15249 15396
= 15391 15253
refl 15391
law 15399
subst 15398 12294 51 12309 15400
subst 15392 15393 15213 15397 15401
spec 12316 15178 12317
subst 15390 15391 15213 15402 15403
= 15381 55
refl 15381
law 15406
subst 15405 15103 15213 15370 15407
subst 15388 15389 15213 15404 15408
refl 15382
law 15410
subst 15387 15381 15213 15409 15411
subst 15386 15282 15214 15296 15412
subst 15385 15382 15214 15413 15411
subst 15212 15214 15382 15414 15342
mp 15383 15384 15415
intro 15416
mp 15113 15380 15417
intro 15418
mp 15116 1624 15419
= 258 256
imp 15421 89
all 15422
imp 15423 89
spec 181 168 1624
= 4403 51
imp 15426 89
all 15427
imp 15428 89
imp 421 4587
imp 15429 15430
spec 4600 51 4602
spec 15431 168 15432
mp 341 15433 1624
mp 2051 15434 9707
mp 15424 15425 15435
intro 15436
dne 15437
intro 15438
intro 15439
intro 15440
gen 15441
gen 15442
gen 15443
mp 15167 1624 15444
mp 15116 15445 15419
intro 15446
mp 15170 15420 15447
intro 15448
mp 15173 15348 15449
intro 15450
mp 15176 15177 15451
intro 15452
mp 15086 15087 15453
intro 15454
mp 360 15031 15455
intro 15456
imp 97 336
spec 175 0 1624
spec 15458 1 15459
mp 97 15460 2822
gen 15461
mp 337 15457 15462
intro 15463
imp 262 15070
all 15465
all 15466
all 15467
imp 15040 89
imp 15468 15469
imp 15470 89
imp 15471 89
imp 15047 15472
imp 15473 89
imp 15474 89
imp 15040 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
spec 330 15033 1624
imp 262 15163
all 15482
all 15483
all 15484
imp 15101 89
imp 15485 15486
imp 15487 89
imp 15488 89
imp 15116 15489
imp 15490 89
imp 15491 89
imp 15101 15492
imp 15493 89
spec 15478 51 1624
= 2 256
imp 15496 89
all 15497
imp 15498 89
= 4403 0
imp 15500 89
all 15501
imp 15502 89
imp 97 4587
imp 15503 15504
spec 4600 0 4602
spec 15505 168 15506
mp 262 15507 1624
spec 97 168 1624
mp 15499 15508 15509
mp 15424 15425 15510
intro 15511
dne 15512
intro 15513
intro 15514
intro 15515
gen 15516
gen 15517
gen 15518
mp 15485 1624 15519
mp 15101 15520 15347
intro 15521
mp 15488 15420 15522
intro 15523
mp 15491 15348 15524
intro 15525
mp 15494 15495 15526
intro 15527
mp 15480 15481 15528
intro 15529
mp 332 15464 15530
intro 15531
imp 2692 89
spec 209 5 11999
imp 464 456
spec 206 5 1624
spec 15535 1 15536
mp 200 15537 1624
mp 204 15534 15538
spec 14524 1 14525
subst 2692 1 5 1624 2696
mp 104 15540 15541
mp 108 1624 15542
intro 15543
mp 15533 15539 15544
intro 15545
gen 15546
gen 15547
mp 222 15532 15548
intro 15549
spec 1701 1 1702
spec 11764 5 15551
spec 8497 1 8498
mp 108 15553 1624
mp 187 15554 1624
mp 186 15552 15555
mp 204 15556 1624
mp 1661 1662 15557
intro 15558
dne 15559
intro 15560
intro 15561
gen 15562
gen 15563
mp 215 15550 15564
intro 15565
mp 192 14269 1624
spec 1037 1 1624
+ 676 5
= 15569 1
= 1 133
refl 135
law 15572
subst 15571 135 17 1624 15573
subst 2281 17 135 15574 2574
= 15569 128
+ 51 2224
+ 112 193
+ 127 6
= 1 15579
= 15579 1
+ 112 223
+ 127 10313
= 15583 1
+ 51 113
+ 51 2768
= 15586 223
refl 15585
law 15588
subst 15587 113 2224 2770 15589
+ 127 223
+ 51 128
= 15591 15592
spec 10558 51 10559
spec 15593 1 15594
subst 15584 15585 15577 15590 15595
= 15579 128
refl 15578
law 15598
subst 15597 193 223 1785 15599
subst 15581 15582 15577 15596 15600
subst 15580 15578 15577 15601 15599
+ 2149 1
+ 10294 5
= 15604 1
+ 10294 1
= 15606 15592
spec 12169 112 12170
spec 15607 1 15608
subst 15605 15585 15577 15590 15609
= 15569 13
refl 780
law 15612
subst 15611 256 2149 2184 15613
subst 15570 15603 15577 15610 15614
subst 15570 15577 15578 15602 15615
subst 15576 193 5 13508 15616
subst 15570 135 17 15575 15617
mp 2098 15568 15618
intro 15619
mp 1039 1624 15620
intro 15621
gen 15622
mp 196 15567 15623
intro 15624
dne 15625
mp 2101 1624 15626
intro 15627
= 112 113
= 1 2160
refl 12736
law 15631
subst 15630 12736 17 13125 15632
subst 15629 0 1 14276 15633
subst 3969 25 5 1624 15634
mp 37 1624 15635
intro 15636
dne 15637
mp 2101 1624 15638
intro 15639
mp 192 15628 15640
intro 15641
dne 15642
mp 2101 1624 15643
intro 15644
gen 15645
mp 107 1624 15646
intro 15647
dne 15648
intro 15649
intro 15650
gen 15651
gen 15652
mp 211 15566 15653
intro 15654
imp 186 89
imp 15656 1522
all 15657
imp 206 15658
all 15659
imp 97 89
imp 15661 14304
all 15662
ind 206
mp 97 1624 2822
intro 15665
dne 15666
intro 15667
gen 15668
mp 15663 15664 15669
imp 2009 501
spec 15671 1 1624
imp 750 6866
spec 175 17 1624
spec 15673 1 15674
mp 121 15675 1624
subst 1555 193 5 13508 15676
mp 2101 1624 15677
intro 15678
mp 464 15672 15679
mp 456 1795 15680
subst 1592 193 5 13508 15681
mp 1565 1624 15682
intro 15683
gen 15684
mp 196 15567 15685
intro 15686
dne 15687
mp 1522 1624 15688
intro 15689
spec 97 6 1624
subst 14287 0 1 14276 15691
mp 1522 1624 15692
intro 15693
mp 192 15690 15694
intro 15695
dne 15696
intro 15697
gen 15698
intro 15699
gen 15700
mp 15660 15670 15701
mp 207 15655 15702
intro 15703
= 193 0
imp 15705 89
= 6 193
imp 15707 89
all 15708
imp 15709 89
imp 15706 15710
imp 198 15711
all 15712
= 0 0
imp 15714 89
= 0 193
imp 15716 89
all 15717
imp 15718 89
imp 15715 15719
ind 198
refl 0
law 15722
mp 15714 1624 15723
intro 15724
dne 15725
intro 15726
mp 15720 15721 15727
= 193 193
spec 15708 1 1624
mp 15729 15730 1787
intro 15731
intro 15732
intro 15733
gen 15734
mp 15713 15728 15735
mp 199 15704 15736
intro 15737
mp 186 15552 1624
spec 110 1 1624
spec 109 5 15740
subst 2788 5 1 1624 2820
mp 2692 15741 15742
mp 204 15739 15743
mp 1661 1662 15744
intro 15745
intro 15746
gen 15747
gen 15748
mp 190 15738 15749
intro 15750
nz 1
law 15752
+ 5 193
= 15754 1771
+ 1 6
= 15756 1769
= 6 0
imp 15757 15758
+ 1 168
= 15760 13
= 168 5
imp 15761 15762
all 15763
spec 46 193 1624
spec 15764 0 15765
spec 15759 5 15766
+ 17 6
= 15768 1
= 1 12736
refl 1771
law 15771
subst 15770 1771 5 12740 15772
subst 12717 5 1771 15773 1624
+ 17 10313
= 15775 1
+ 17 223
= 15777 12727
spec 10401 51 10402
spec 15778 1 15779
subst 15776 11622 12714 12725 15780
= 15768 25
refl 15754
law 15783
subst 15782 193 223 1785 15784
subst 15769 11621 12714 15781 15785
subst 15769 12714 7 12755 15786
subst 15769 7 1771 15774 15787
mp 15755 15767 15788
mp 15705 15753 15789
mp 89 1624 15790
intro 15791
gen 15792
mp 179 1624 15793
intro 15794
dne 15795
intro 15796
gen 15797
mp 182 15751 15798
intro 15799
spec 1690 1 1624
= 5402 193
= 1 135
refl 25
law 15804
subst 15803 25 5 1624 15805
subst 2788 5 25 15806 2820
= 5402 1
+ 51 42
s 25
= 1 4438
= 4438 1
+ 42 51
+ 5 112
+ 15814 51
= 15815 1
+ 1 12718
spec 11623 17 11625
+ 1 1735
+ 5 2152
= 15820 8
refl 15819
law 15822
subst 15821 1735 12718 13120 15823
+ 15814 1
= 15825 10399
spec 22 17 10095
spec 15826 51 15827
subst 15816 15819 15817 15824 15828
subst 15816 15817 15809 15818 15829
s 42
= 1 15815
+ 42 0
s 15833
+ 15814 0
s 15835
= 15836 193
add0 42
law 15838
refl 15834
law 15840
subst 15837 15833 42 15839 15841
addS 42 0
law 15843
subst 15816 15834 15831 15842 15844
refl 15813
law 15846
subst 15832 15813 15831 15845 15847
= 4438 193
spec 7888 1 7889
refl 15810
law 15851
subst 15849 25 42 15850 15852
subst 15812 15831 15813 15848 15853
subst 15812 15813 15809 15830 15854
subst 15811 15810 15809 15855 15852
+ 2149 5
= 15857 1
+ 51 135
= 15859 223
refl 12727
law 15861
subst 15860 25 42 15850 15862
= 15603 15585
spec 12169 17 12170
spec 15864 1 15865
subst 15858 12727 15809 15863 15866
= 5402 13
refl 169
law 15869
subst 15868 168 12718 13135 15870
subst 15808 12726 15809 15867 15871
subst 15808 15809 15810 15856 15872
subst 15802 25 5 15807 15873
mp 170 15801 15874
intro 15875
mp 1692 1624 15876
intro 15877
gen 15878
mp 107 1624 15879
intro 15880
dne 15881
intro 15882
gen 15883
gen 15884
mp 176 15800 15885
intro 15886
+ 113 5
= 15888 18
= 10874 113
= 2768 112
imp 15890 15891
= 7582 8
= 7581 5
imp 15893 15894
all 15895
spec 40 113 1624
spec 15896 17 15897
spec 15892 5 15898
+ 2768 17
= 15900 1
+ 1 15814
+ 133 5
= 1 15903
= 15903 1
+ 17 127
+ 15906 5
= 15907 1
+ 5 2224
spec 32 112 10417
+ 17 2768
= 15911 25
refl 10399
law 15913
subst 15912 113 2224 2770 15914
+ 15906 1
+ 17 128
= 15916 15917
spec 10052 112 10053
spec 15918 1 15919
subst 15908 10399 15909 15915 15920
subst 15908 15909 15902 15910 15921
= 15903 13
spec 2154 5 2155
refl 159
law 15925
subst 15923 135 15814 15924 15926
subst 15905 15825 15902 15922 15927
subst 15904 159 15902 15928 15926
+ 2224 5
+ 2188 17
= 15931 1
+ 1 135
+ 5 133
= 15934 8
refl 15933
law 15936
subst 15935 135 15814 15924 15937
= 2189 10567
spec 22 112 10095
spec 15939 5 15940
subst 15932 15933 15902 15938 15941
= 15900 42
refl 15888
law 15944
subst 15943 113 2224 2770 15945
subst 15901 15930 15902 15942 15946
subst 15901 15902 159 15929 15947
subst 15901 159 18 1624 15948
mp 15889 15899 15949
mp 114 2767 15950
intro 15951
mp 132 1624 15952
intro 15953
gen 15954
mp 162 1624 15955
intro 15956
dne 15957
intro 15958
gen 15959
gen 15960
gen 15961
mp 167 15887 15962
intro 15963
* 269 112
+ 15965 1
= 15966 146
imp 15967 89
all 15968
imp 15969 89
* 630 127
+ 15971 1
= 15972 15965
imp 15973 89
all 15974
imp 15975 89
+ 10782 10653
+ 15965 15977
= 15978 146
spec 15974 15977 1624
+ 10807 64
+ 15971 15981
= 15982 11279
= 1 9935
refl 593
law 15985
subst 15984 593 127 1624 15986
subst 3669 127 593 15987 3671
* 9935 5
+ 10807 15989
+ 15971 15990
* 9935 1
= 15991 15992
= 1 2768
refl 113
law 15995
subst 15994 113 17 1624 15996
subst 2281 17 113 15997 2574
= 15991 1
+ 10782 10922
+ 9976 16000
+ 64 16001
* 593 113
* 9935 2768
= 1 16004
= 16004 1
+ 5 269
* 16007 2224
+ 17 630
* 16009 2188
= 16010 1
+ 64 10782
+ 9976 10922
+ 16012 16013
+ 10806 10807
* 127 630
+ 9995 16016
+ 16015 16017
= 16018 1
+ 10782 16013
+ 64 16020
+ 10807 16017
+ 10806 16022
= 16023 10825
+ 10807 10022
+ 9995 12154
= 16025 16026
spec 13179 9976 13180
spec 16027 10922 16028
refl 16021
law 16030
subst 16024 16020 16001 16029 16031
+ 16015 1
+ 10806 12154
= 16033 16034
spec 10942 10782 10943
spec 16035 16013 16036
subst 16019 16021 16002 16032 16037
* 5 2224
* 269 2224
+ 16039 16040
* 17 2188
* 630 2188
+ 16042 16043
= 16044 1
+ 16012 16040
+ 16015 16043
= 16047 16033
= 16043 1
+ 10310 15965
+ 10626 15971
= 16051 1
+ 9976 15965
+ 9995 15971
= 16054 10022
spec 10633 112 10634
refl 16053
law 16057
subst 16055 15965 10922 16056 16058
+ 1 15971
= 16051 16060
refl 16050
law 16062
subst 16061 10310 9976 10635 16063
subst 16052 16053 16013 16059 16064
* 630 8
+ 10626 10632
= 16066 16067
* 637 8
* 637 5
+ 16070 13323
= 16069 16071
all 16072
spec 74 269 1624
spec 16073 1 16074
spec 16068 112 16075
subst 16049 16050 16013 16065 16076
refl 16046
law 16078
subst 16048 16040 16013 16077 16079
+ 1 16043
= 16044 16081
= 16042 1
+ 59 10782
+ 69 10807
= 16085 12999
refl 16084
law 16087
subst 16086 59 64 12214 16088
spec 10162 1 10163
spec 72 112 16090
subst 16083 16084 16012 16089 16091
refl 16041
law 16093
subst 16082 16039 16012 16092 16094
subst 16045 16046 16014 16080 16095
* 16009 1
+ 70 10632
= 16097 16098
* 135 1
+ 430 59
= 16100 16101
all 16102
spec 80 5 1624
spec 16103 269 16104
spec 16099 2224 16105
subst 16011 16041 16014 16096 16106
subst 16011 16014 16002 16038 16107
* 16007 113
* 16009 2768
= 16110 16097
refl 16109
law 16112
subst 16111 113 2224 2770 16113
* 1 2768
= 16004 16115
spec 10256 5 10257
refl 16003
law 16118
subst 16116 593 16007 16117 16119
subst 16006 16109 16008 16114 16120
subst 16006 16008 16002 16108 16121
subst 16005 16003 16002 16122 16119
+ 9976 10782
+ 64 16124
+ 10922 16125
+ 9995 10807
+ 10806 16127
+ 16016 16128
= 16129 1
+ 10922 16124
+ 64 16131
+ 16016 16127
+ 10806 16133
= 16134 10825
= 16133 1
+ 10922 10782
+ 9976 16137
+ 16016 10807
+ 9995 16139
= 16140 10022
+ 16016 1
+ 1 16016
= 16142 16143
spec 15 10922 1624
spec 16144 10782 16145
refl 16138
law 16147
subst 16141 16137 16000 16146 16148
+ 16016 10022
+ 9995 16142
= 16150 16151
* 269 637
+ 16153 8
+ 16153 1
+ 5 16155
= 16154 16156
all 16157
spec 34 10922 1624
spec 16158 9976 16159
spec 16152 10782 16160
subst 16136 16138 16001 16149 16161
refl 16132
law 16163
subst 16135 16131 16001 16162 16164
+ 16016 10825
+ 10806 16142
= 16166 16167
spec 16158 64 16159
spec 16168 16124 16169
subst 16130 16132 16002 16165 16170
* 593 1
+ 10782 16172
+ 10922 16173
+ 16016 15990
= 16175 16142
= 15990 1
+ 64 9976
+ 10782 16178
+ 10806 9995
+ 10807 16180
= 16181 1
+ 10782 9976
+ 64 16183
+ 10807 9995
+ 10806 16185
= 16186 10825
spec 13000 9976 13001
refl 16184
law 16189
subst 16187 16183 16124 16188 16190
+ 10807 10825
= 16192 16034
spec 13179 64 13180
spec 16193 9976 16194
subst 16182 16184 16125 16191 16195
= 15990 12154
= 15989 1
* 16007 1
* 16009 5
= 16200 1
+ 59 10310
+ 69 10626
= 16203 1
+ 64 10310
+ 10806 10626
= 16206 10825
refl 16205
law 16208
subst 16207 10310 9976 10635 16209
= 16203 10639
refl 16202
law 16212
subst 16211 59 64 12214 16213
subst 16204 16205 16178 16210 16214
spec 16099 1 16105
subst 16201 16202 16178 16215 16216
= 15989 64
refl 16172
law 16219
subst 16218 593 16007 16117 16220
subst 16198 16199 16178 16217 16221
refl 16173
law 16223
subst 16197 16172 16178 16222 16224
subst 16177 16179 16125 16196 16225
refl 16174
law 16227
subst 16176 16173 16125 16226 16228
+ 1 15990
= 15991 16230
+ 15965 16173
refl 16232
law 16233
subst 16231 15965 10922 16056 16234
subst 15999 16174 16126 16229 16235
subst 15999 16126 16002 16171 16236
subst 15999 16002 16003 16123 16237
subst 15993 113 17 15998 16238
subst 15983 593 127 15988 16239
mp 15979 15980 16240
intro 16241
mp 15976 1624 16242
intro 16243
gen 16244
mp 116 1624 16245
intro 16246
dne 16247
mp 15970 1624 16248
intro 16249
gen 16250
mp 131 1624 16251
intro 16252
dne 16253
intro 16254
intro 16255
gen 16256
gen 16257
gen 16258
gen 16259
mp 158 15964 16260
intro 16261
+ 5369 1
= 16263 133
imp 16264 89
all 16265
imp 16266 89
+ 5388 1
= 16268 5369
imp 16269 89
all 16270
imp 16271 89
+ 5369 8
= 16273 133
spec 16270 8 1624
+ 5388 18
= 16276 2224
+ 9935 1
= 16276 16278
= 16276 1
+ 5 3247
+ 1 16281
+ 593 113
+ 9935 2768
= 1 16284
= 16284 1
+ 16007 2224
+ 16009 2188
= 16288 1
+ 1 3247
+ 5 16290
spec 32 3247 10417
+ 269 2224
+ 5 16293
+ 630 2188
+ 17 16295
= 16296 25
= 16295 1
+ 1 5369
+ 5 5388
= 16300 8
spec 10256 112 10257
refl 16299
law 16303
subst 16301 5369 3247 16302 16304
+ 630 8
+ 5 7636
= 16306 16307
+ 637 8
+ 5 7651
= 16309 16310
all 16311
spec 34 269 1624
spec 16312 1 16313
spec 16308 112 16314
subst 16298 16299 16290 16305 16315
refl 16294
law 16317
subst 16297 16293 16290 16316 16318
+ 16009 1
+ 17 7636
= 16320 16321
spec 10052 269 10053
spec 16322 2224 16323
subst 16289 16294 16291 16319 16324
subst 16289 16291 16282 16292 16325
+ 16007 113
+ 16009 2768
= 16328 16320
refl 16327
law 16330
subst 16329 113 2224 2770 16331
+ 1 2768
= 16284 16333
refl 16283
law 16335
subst 16334 593 16007 16117 16336
subst 16286 16327 16287 16332 16337
subst 16286 16287 16282 16326 16338
subst 16285 16283 16282 16339 16336
+ 3247 13
+ 127 630
+ 16342 6900
= 16343 1
+ 1 16007
+ 112 16345
+ 5 16009
+ 127 16347
= 16348 1
+ 112 16007
+ 1 16350
+ 127 16009
+ 5 16352
= 16353 8
+ 127 25
= 16355 15917
spec 10558 5 10559
spec 16356 269 16357
refl 16351
law 16359
subst 16354 16350 16281 16358 16360
spec 10568 16007 10569
subst 16349 16351 16282 16361 16362
+ 269 13
+ 112 16364
+ 630 6900
+ 127 16366
= 16367 128
= 16366 1
+ 1 593
+ 5 9935
= 16371 8
refl 16370
law 16373
subst 16372 593 16007 16117 16374
spec 16308 5 16314
subst 16369 16370 16345 16375 16376
refl 16365
law 16378
subst 16368 16364 16345 16377 16379
+ 16342 1
+ 127 7636
= 16381 16382
+ 593 1
= 16384 10555
all 16385
spec 23 112 1624
spec 16386 269 16387
spec 16383 13 16388
subst 16344 16365 16346 16380 16389
subst 16344 16346 16282 16363 16390
+ 3247 8
+ 16342 18
= 16393 16381
refl 16392
law 16395
subst 16394 8 13 10359 16396
+ 1 18
= 16276 16398
refl 16273
law 16400
subst 16399 5369 3247 16302 16401
subst 16280 16392 16341 16397 16402
subst 16280 16341 16282 16391 16403
subst 16280 16282 16283 16340 16404
subst 16279 113 17 15998 16405
subst 16277 593 127 15988 16406
mp 16274 16275 16407
intro 16408
mp 16272 1624 16409
intro 16410
gen 16411
mp 116 1624 16412
intro 16413
dne 16414
mp 16267 1624 16415
intro 16416
gen 16417
mp 131 1624 16418
intro 16419
dne 16420
intro 16421
intro 16422
gen 16423
gen 16424
gen 16425
gen 16426
mp 145 16262 16427
intro 16428
= 10566 17
spec 14547 8 1624
+ 269 18
= 16432 1
= 16432 13
= 1 7581
subst 16435 2768 112 1624 7712
subst 3674 112 2768 16436 3912
+ 1 2188
+ 7581 5
= 1 16439
= 16439 1
+ 2198 5
= 16442 1
+ 5 2153
spec 32 127 10417
+ 17 593
= 16446 25
spec 10326 1 10327
refl 10567
law 16449
subst 16447 128 2153 16448 16450
+ 17 1858
= 2203 16452
spec 10052 127 10053
spec 16453 1 16454
subst 16443 10567 16444 16451 16455
subst 16443 16444 16438 16445 16456
= 16439 13
spec 10326 5 10327
refl 10874
law 16460
subst 16458 2768 2188 16459 16461
subst 16441 2189 16438 16457 16462
subst 16440 10874 16438 16463 16461
+ 127 13
+ 269 6900
= 16466 1
+ 5 7581
= 16468 8
refl 16333
law 16470
subst 16469 2768 2188 16459 16471
all 16308
spec 34 127 1624
spec 16473 1 16474
spec 10557 5 16475
subst 16467 16333 16438 16472 16476
= 16432 1858
refl 10566
law 16479
subst 16478 8 13 10359 16480
subst 16433 16465 16438 16477 16481
subst 16433 16438 10874 16464 16482
subst 16434 2768 112 16437 16483
subst 16433 113 17 15998 16484
mp 16430 16431 16485
intro 16486
mp 14549 1624 16487
intro 16488
gen 16489
mp 116 1624 16490
intro 16491
dne 16492
mp 2036 1624 16493
intro 16494
gen 16495
mp 116 1624 16496
intro 16497
dne 16498
intro 16499
intro 16500
gen 16501
gen 16502
gen 16503
mp 126 16429 16504
intro 16505
= 1771 1
spec 106 0 1624
= 12736 1
subst 16509 5 1 1624 12740
mp 16507 16508 16510
intro 16511
intro 16512
gen 16513
gen 16514
mp 111 16506 16515
intro 16516
spec 100 51 1624
mp 1759 16518 1789
intro 16519
gen 16520
mp 103 16517 16521
intro 16522
spec 95 1 1624
spec 3 1 1624
mp 3 16524 16525
intro 16526
gen 16527
mp 98 16523 16528
intro 16529
= 1769 1
spec 90 0 1624
mp 16531 16532 1775
intro 16533
gen 16534
mp 93 16530 16535
intro 16536
* 69 193
* 5 193
* 17 16539
= 16538 16540
imp 84 16541
all 16542
* 59 0
* 1 0
* 5 16545
= 16544 16546
ind 84
* 69 0
= 16549 1
* 5 0
* 17 0
= 16552 70
= 1 16551
mul0 1
law 16555
refl 16545
law 16557
subst 16554 16545 0 16556 16558
refl 16551
law 16560
subst 16553 0 16545 16559 16561
= 1 16552
mul0 5
law 16564
subst 16563 16551 0 16565 16561
subst 14270 16551 16546 16562 16566
mul0 59
law 16568
subst 16550 0 16546 16567 16569
mp 16547 16548 16570
* 486 6
= 16572 1
+ 82 69
* 486 5
+ 16575 486
= 16576 1
+ 83 69
+ 13430 486
= 16579 1
+ 59 5
* 17 16581
+ 69 17
* 112 16583
= 16584 430
* 17 6
= 1 16586
mulS 5 1
law 16588
refl 16539
law 16590
subst 16587 16539 16581 16589 16591
refl 16582
law 16593
subst 16585 16581 16539 16592 16594
= 1 16584
+ 69 1
* 112 16597
+ 13430 430
= 16598 16599
spec 11009 59 11010
spec 16600 5 16601
subst 16596 16582 16578 16602 16594
subst 16580 16582 16540 16595 16603
= 16576 12519
refl 16574
law 16606
subst 16605 82 83 1624 16607
subst 16577 16578 16540 16604 16608
mulS 69 1
law 16610
subst 16573 16574 16540 16609 16611
intro 16612
gen 16613
mp 16543 16571 16614
gen 16615
gen 16616
mp 87 16537 16617
intro 16618
* 3667 5
= 16620 1
* 1 18
* 5 3667
= 16623 1
+ 12122 64
+ 10782 10806
= 16626 1
+ 70 64
+ 148 10806
+ 148 1
= 16629 16630
spec 66 1 1624
spec 65 5 16632
refl 16628
law 16634
subst 16631 64 59 16633 16635
+ 1 10806
= 16626 16637
spec 65 17 16632
refl 16625
law 16640
subst 16638 12122 70 16639 16641
subst 16627 16628 77 16636 16642
* 5 113
+ 10782 59
= 16644 16645
spec 73 17 10199
spec 16646 5 16647
subst 16624 16625 77 16643 16648
* 3667 1
* 1 3667
= 16650 16651
spec 66 18 1624
spec 16652 1 16653
subst 16621 16622 77 16649 16654
gen 16655
gen 16656
gen 16657
mp 81 16619 16658
intro 16659
* 17 15754
* 17 193
+ 69 16662
= 16661 16663
imp 72 16664
all 16665
* 5 1769
+ 59 16551
= 16667 16668
ind 72
* 17 1771
= 16671 1
= 69 1
+ 59 0
+ 69 0
= 16675 16597
refl 16674
law 16677
subst 16676 0 16551 16566 16678
= 1 16675
add0 59
law 16681
subst 16680 16674 59 16682 16678
subst 16673 16674 16668 16679 16683
= 16671 70
refl 16667
law 16686
subst 16685 1769 1 1775 16687
subst 16672 59 16668 16684 16688
mp 16669 16670 16689
* 112 15768
= 16691 1
* 17 9
* 112 294
= 16694 1
+ 68 17
* 112 18
+ 16697 112
= 16698 1
+ 71 17
+ 486 148
+ 16701 112
= 16702 1
+ 70 17
+ 69 16704
+ 148 112
+ 486 16706
+ 486 1
= 16707 16708
* 112 6
= 1 16710
mulS 17 1
law 16712
refl 16662
law 16714
subst 16711 16662 16704 16713 16715
refl 16705
law 16717
subst 16709 16704 16662 16716 16718
+ 16701 1
+ 486 16630
= 16720 16721
+ 10777 5
+ 16723 1
+ 10777 8
= 16724 16725
all 16726
spec 23 69 1624
spec 16727 70 16728
spec 16722 17 16729
subst 16703 16705 16663 16719 16730
= 16698 2224
refl 16696
law 16733
subst 16732 68 71 1624 16734
subst 16699 16700 16663 16731 16735
mulS 17 8
law 16737
subst 16695 16696 16663 16736 16738
= 16691 430
addS 5 1
law 16741
refl 16661
law 16743
subst 16740 15754 9 16742 16744
subst 16692 16693 16663 16739 16745
intro 16746
gen 16747
mp 16666 16690 16748
gen 16749
gen 16750
mp 75 16660 16751
intro 16752
= 16539 14741
imp 65 16754
all 16755
= 16545 48
ind 65
= 16551 1
* 0 5
= 1 16760
spec 49 1 1624
refl 48
law 16763
subst 16761 48 0 16762 16764
subst 16759 0 48 16765 16556
mp 16757 16758 16766
= 16586 1
= 16583 1
+ 64 5
* 6 17
= 1 16771
spec 62 1 1624
spec 61 5 16773
refl 14741
law 16775
subst 16772 14741 16770 16774 16776
= 16583 42
refl 16581
law 16779
subst 16778 59 64 1624 16780
subst 16769 16770 14741 16777 16781
subst 16768 16581 14741 16782 16589
intro 16783
gen 16784
mp 16756 16767 16785
gen 16786
mp 67 16753 16787
intro 16788
* 6 193
+ 16539 193
= 16790 16791
imp 61 16792
all 16793
+ 16545 0
= 14863 16795
ind 61
= 14867 1
+ 16551 0
= 1 16799
add0 16545
law 16801
refl 16795
law 16803
subst 16800 16795 16545 16802 16804
subst 14270 16545 16795 16805 16559
subst 16798 0 16795 16806 14871
mp 16796 16797 16807
* 168 6
= 16809 1
+ 12964 168
= 16811 1
+ 60 6
+ 69 5
+ 16814 168
= 16815 1
+ 60 5
s 16817
+ 16814 17
s 16819
= 16820 1
+ 16581 1
s 16822
+ 16583 5
s 16824
= 16825 1
+ 16581 193
+ 16583 6
= 16828 15756
refl 16827
law 16830
subst 16829 16581 16539 16592 16831
= 1 16828
addS 16581 1
law 16834
subst 16833 16827 16823 16835 16831
subst 16826 16827 16791 16832 16836
= 16820 193
+ 16814 1
+ 16597 5
= 16839 16840
+ 576 1
+ 16708 5
= 16842 16843
all 16844
spec 29 59 1624
spec 16845 1 16846
spec 16841 5 16847
refl 16818
law 16849
subst 16838 16817 16822 16848 16850
subst 16821 16823 16791 16837 16851
addS 60 5
law 16853
subst 16816 16818 16791 16852 16854
= 16811 15760
subst 16856 58 60 1624 14989
subst 16812 16813 16791 16855 16857
mulS 6 1
law 16859
subst 16810 14987 16791 16858 16860
intro 16861
gen 16862
mp 16794 16808 16863
gen 16864
mp 63 16789 16865
intro 16866
* 51 193
= 16868 193
imp 56 16869
all 16870
* 51 0
= 16872 0
ind 56
mul0 51
law 16875
mp 16873 16874 16876
* 51 6
= 16878 1
+ 55 51
+ 224 51
= 16881 1
+ 55 0
s 16883
+ 224 0
s 16885
= 16886 1
s 55
= 225 193
refl 16888
law 16890
subst 16889 55 1 1624 16891
= 16886 193
add0 55
law 16894
refl 16884
law 16896
subst 16893 16883 55 16895 16897
subst 16887 16888 193 16892 16898
addS 55 0
law 16900
subst 16882 16884 193 16899 16901
mulS 51 1
law 16903
subst 16879 16880 193 16902 16904
intro 16905
gen 16906
mp 16871 16877 16907
mp 57 16867 16908
intro 16909
= 10145 1
+ 16545 1
+ 16551 5
= 16913 1
= 16913 13
refl 16912
law 16916
subst 16915 16545 0 16556 16917
subst 16914 2 1 16525 16918
mulS 1 0
law 16920
subst 16911 16912 1 16919 16921
gen 16922
mp 54 16910 16923
intro 16924
* 0 193
= 16926 0
imp 49 16927
all 16928
* 0 0
= 16930 0
ind 49
mul0 0
law 16933
mp 16931 16932 16934
* 0 6
= 16936 1
+ 48 0
+ 16760 0
= 16939 1
add0 48
law 16941
subst 16940 48 0 1624 16942
mulS 0 1
law 16944
subst 16937 16938 0 16943 16945
intro 16946
gen 16947
mp 16929 16935 16948
mp 50 16925 16949
intro 16950
= 113 25
imp 16952 3453
= 128 8
= 127 5
imp 16954 16955
all 16956
spec 40 17 1624
spec 16957 5 16958
spec 16953 1 16959
= 135 1
= 15814 1
spec 14 5 1766
subst 16962 13 8 16963 1624
subst 16961 42 8 16964 15850
mp 36 16960 16965
intro 16966
gen 16967
gen 16968
gen 16969
mp 47 16951 16970
intro 16971
+ 17 193
= 16973 15754
imp 16974 37
imp 38 16975
all 16976
= 1771 1769
imp 16978 104
ind 38
subst 16509 1769 1 1775 1624
subst 3398 1771 1 16981 15773
intro 16982
mp 16979 16980 16983
= 15810 9
inj 25 8
law 16986
+ 112 6
= 16988 1
subst 16989 15754 9 16742 1624
= 1 16988
addS 17 1
law 16992
refl 16973
law 16994
subst 16991 16973 15810 16993 16995
subst 15812 16973 9 16990 16996
mp 16985 16987 16997
mp 36 1624 16998
intro 16999
intro 17000
gen 17001
mp 16977 16984 17002
gen 17003
gen 17004
mp 41 16972 17005
intro 17006
+ 112 18
= 17008 1
+ 3667 5
= 17010 1
+ 6900 1
+ 17 112
+ 17013 1
= 17014 10852
spec 10052 17 10053
spec 17015 1 17016
= 17010 13
spec 7888 5 7889
refl 19
law 17020
subst 17018 18 6900 17019 17021
subst 17011 17012 31 17017 17022
= 1 17010
+ 3667 1
= 17025 10851
spec 10876 5 10877
spec 17026 1 17027
subst 17024 19 20 17028 17021
subst 17009 19 31 17023 17029
gen 17030
gen 17031
gen 17032
mp 35 17007 17033
intro 17034
+ 17 13
+ 135 17
= 1 17037
spec 10876 1 10877
spec 10051 5 17039
refl 26
law 17041
subst 17038 26 17036 17040 17042
= 17008 113
refl 20
law 17045
subst 17044 8 13 10359 17046
subst 17009 17036 26 17043 17047
subst 17011 20 26 17048 17028
gen 17049
gen 17050
gen 17051
mp 30 17035 17052
intro 17053
+ 18 193
+ 17 15754
= 17055 17056
imp 21 17057
all 17058
+ 8 0
+ 5 1769
= 17060 17061
ind 21
+ 18 0
= 17064 1
= 18 25
= 1 1771
refl 1769
law 17068
subst 17067 1769 1 1775 17069
subst 17066 1 1769 17070 3984
add0 8
law 17072
subst 17065 8 17061 17071 17073
mp 17062 17063 17074
+ 3667 6
= 17076 1
s 19
s 17010
= 17079 1
s 20
s 17008
= 17082 1
+ 17 9
+ 112 294
= 17085 113
= 1 15768
subst 17087 15754 9 16742 15784
refl 17084
law 17089
subst 17086 9 15754 17088 17090
= 1 17085
addS 17 8
law 17093
subst 17092 17084 17081 17094 17090
subst 17083 17084 17056 17091 17095
= 17079 193
refl 17078
law 17098
subst 17097 19 20 1624 17099
subst 17080 17081 17056 17096 17100
addS 18 1
law 17102
subst 17077 17078 17056 17101 17103
intro 17104
gen 17105
mp 17059 17075 17106
gen 17107
gen 17108
mp 24 17054 17109
intro 17110
= 15754 12709
imp 14 17112
all 17113
= 1769 2
ind 14
+ 0 5
= 1 17117
refl 2
law 17119
subst 17118 2 1 16525 17120
subst 16507 1 2 17121 1775
mp 17115 17116 17122
= 294 1
s 13
= 1 12712
spec 11 1 1624
spec 10 5 17127
subst 17126 12709 17125 17128 12761
= 294 193
refl 9
law 17131
subst 17130 8 13 1624 17132
subst 17124 17125 12709 17129 17133
subst 15769 9 12709 17134 16742
intro 17135
gen 17136
mp 17114 17123 17137
gen 17138
mp 16 17111 17139
intro 17140
+ 6 193
s 15754
= 17142 17143
imp 10 17144
all 17145
+ 193 0
= 17147 1770
ind 10
+ 6 0
= 17150 1
subst 15707 1 1769 17070 1787
add0 193
law 17153
subst 17151 193 1770 17152 17154
mp 17148 17149 17155
+ 168 6
= 17157 1
s 7
s 12715
= 17160 1
s 9
s 294
= 17163 193
refl 17162
law 17165
subst 17164 9 15754 17088 17166
= 17160 193
refl 17159
law 17169
subst 17168 7 9 1624 17170
subst 17161 17162 17143 17167 17171
addS 6 1
law 17173
subst 17158 17159 17143 17172 17174
intro 17175
gen 17176
mp 17146 17156 17177
gen 17178
mp 12 17141 17179
intro 17180
+ 0 193
= 17182 193
imp 3 17183
all 17184
+ 0 0
= 17186 0
ind 3
add0 0
law 17189
mp 17187 17188 17190
+ 0 6
= 17192 1
s 2
s 17117
= 17195 193
refl 17194
law 17197
subst 17196 2 1 1624 17198
addS 0 1
law 17200
subst 17193 17194 193 17199 17201
intro 17202
gen 17203
mp 17185 17191 17204
mp 4 17181 17205"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 3 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False))) → ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = (Nat.succ n0)) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n1 + n3) = (Nat.succ n0))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3))))))))) → (∃ n4 : Nat, ((n3 + n4) = n0)))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4))))))))) → ((∃ n5 : Nat, ((n3 + n5) = (Nat.succ n0))) → ((∃ n5 : Nat, ((n4 + n5) = n0)) → (∃ n5 : Nat, ((n3 + n5) = n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2))))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) :=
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
