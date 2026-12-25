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
z
s 1
= 0 2
bot
imp 3 4
v n0
+ 2 6
v n1
* 2 8
s 9
= 7 10
imp 11 4
all 12
imp 13 4
* 6 10
+ 15 1
= 0 16
imp 17 4
all 18
imp 19 4
imp 20 4
imp 14 21
imp 22 4
s 2
+ 24 6
* 24 8
s 26
= 25 27
imp 28 4
all 29
imp 30 4
* 6 27
+ 32 2
= 0 33
imp 34 4
all 35
imp 36 4
imp 37 4
imp 31 38
imp 39 4
v n3
s 41
s 42
+ 43 6
v n8
= 44 45
imp 46 4
all 47
imp 48 4
s 0
+ 50 6
v n4
* 42 52
s 53
= 51 54
imp 55 4
all 56
imp 57 4
v n5
* 6 54
+ 60 0
= 59 61
imp 62 4
all 63
imp 64 4
imp 65 4
imp 58 66
imp 67 4
s 8
+ 69 6
* 43 52
s 71
= 70 72
imp 73 4
all 74
imp 75 4
* 6 72
+ 77 8
= 59 78
imp 79 4
all 80
imp 81 4
imp 82 4
imp 76 83
imp 84 4
+ 0 8
s 86
+ 87 6
s 43
* 89 52
s 90
= 88 91
imp 92 4
all 93
imp 94 4
* 6 91
+ 96 86
= 59 97
imp 98 4
all 99
imp 100 4
imp 101 4
imp 95 102
imp 103 4
imp 85 104
imp 68 105
imp 49 106
all 107
all 108
all 109
s 52
+ 111 6
s 59
* 113 8
s 114
= 112 115
imp 116 4
all 117
imp 118 4
* 6 115
+ 120 52
= 0 121
imp 122 4
all 123
imp 124 4
imp 125 4
imp 119 126
imp 127 4
imp 128 4
imp 110 129
imp 130 4
imp 131 4
imp 40 132
imp 133 4
imp 134 4
imp 23 135
imp 136 4
imp 137 4
all 138
imp 139 4
imp 140 4
all 141
imp 142 4
+ 8 6
= 144 50
imp 145 4
all 146
imp 147 4
v n7
= 44 149
imp 150 4
all 151
imp 152 4
imp 153 106
all 154
all 155
all 156
+ 42 6
* 111 8
s 159
= 158 160
imp 161 4
all 162
imp 163 4
* 6 160
+ 165 41
= 0 166
imp 167 4
all 168
imp 169 4
imp 170 4
imp 164 171
imp 172 4
imp 173 4
imp 157 174
imp 175 4
imp 176 4
imp 40 177
imp 178 4
imp 179 4
imp 23 180
imp 181 4
imp 182 4
all 183
imp 184 4
imp 185 4
all 186
imp 187 4
= 144 41
imp 189 4
all 190
imp 191 4
imp 188 192
all 193
+ 0 6
= 195 111
imp 196 4
all 197
imp 198 4
= 144 52
imp 200 4
all 201
imp 202 4
= 195 41
imp 204 4
all 205
imp 206 4
imp 203 207
imp 199 208
imp 188 209
all 210
all 211
imp 212 4
imp 194 213
imp 214 4
imp 215 4
imp 148 216
imp 217 4
= 6 0
imp 218 219
imp 143 220
imp 5 221
all 222
all 223
all 224"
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
+ 51 1
* 51 5
s 228
= 227 229
imp 230 89
all 231
imp 232 89
* 1 229
+ 234 0
= 17 235
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
s 51
+ 243 1
* 243 5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
s 112
s 260
+ 261 1
= 262 0
imp 263 89
all 264
imp 265 89
* 260 127
s 267
= 169 268
imp 269 89
all 270
imp 271 89
v n5
* 1 268
+ 274 17
= 273 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 272 280
imp 281 89
* 261 127
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 273 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
s 18
+ 298 1
s 261
* 300 127
s 301
= 299 302
imp 303 89
all 304
imp 305 89
* 1 302
+ 307 18
= 273 308
imp 309 89
all 310
imp 311 89
imp 312 89
imp 306 313
imp 314 89
imp 297 315
imp 282 316
imp 266 317
all 318
all 319
all 320
imp 242 89
imp 321 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
imp 242 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
= 227 6
imp 337 89
all 338
imp 339 89
all 340
= 262 51
imp 342 89
all 343
imp 344 89
imp 345 317
all 346
all 347
all 348
imp 259 89
imp 349 350
imp 351 89
imp 352 89
imp 259 353
imp 354 89
imp 355 89
imp 242 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 361 89
all 362
imp 363 89
= 7 260
imp 365 89
all 366
imp 367 89
* 260 1
+ 369 5
= 370 17
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
imp 377 89
all 378
imp 379 89
all 380
all 381
* 168 112
s 383
= 7 384
imp 385 89
all 386
imp 387 89
* 384 1
+ 389 5
= 390 127
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
* 1 384
+ 398 5
= 127 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 388 404
imp 405 89
imp 397 406
all 407
all 408
all 409
all 410
imp 406 89
all 412
imp 413 89
all 414
all 415
all 416
= 227 17
imp 418 89
all 419
imp 420 89
= 227 5
imp 422 89
all 423
imp 424 89
= 227 69
imp 426 89
all 427
imp 428 89
imp 425 429
imp 421 430
all 431
all 432
* 112 1
= 434 17
imp 435 89
all 436
imp 437 89
= 434 69
imp 439 89
all 440
imp 441 89
imp 438 442
all 443
all 444
all 445
imp 173 108
all 447
all 448
= 25 69
imp 450 89
all 451
imp 452 89
imp 425 453
all 454
all 455
= 8 112
imp 457 89
all 458
imp 459 89
= 59 17
imp 461 89
all 462
imp 463 89
imp 460 464
imp 425 465
all 466
imp 121 89
imp 467 468
imp 469 89
imp 470 89
imp 425 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
imp 425 197
all 479
* 5 5
* 5 481
s 482
= 58 483
imp 484 89
all 485
imp 486 89
imp 425 487
all 488
* 112 17
* 490 59
* 148 70
= 491 492
all 493
all 494
all 495
all 496
= 227 127
imp 498 89
all 499
imp 500 89
= 8 127
imp 502 89
all 503
imp 504 89
= 59 273
imp 506 89
all 507
imp 508 89
imp 505 509
imp 425 510
all 511
= 25 112
imp 513 89
all 514
imp 515 89
* 168 273
s 517
* 518 5
* 260 273
s 520
* 521 1
s 522
= 519 523
imp 524 89
all 525
imp 526 89
imp 527 89
all 528
imp 529 89
imp 219 530
imp 516 531
imp 512 532
imp 501 533
all 534
all 535
all 536
all 537
s 70
* 5 539
+ 540 1
* 17 541
s 542
s 69
* 544 539
= 543 545
all 546
all 547
all 548
= 59 112
imp 550 89
all 551
imp 552 89
imp 204 553
imp 425 554
all 555
= 7 112
imp 557 89
all 558
imp 559 89
* 6 127
s 561
* 562 1
* 268 17
s 564
= 563 565
imp 566 89
all 567
imp 568 89
imp 560 569
all 570
imp 571 89
all 572
imp 573 89
imp 556 574
imp 421 575
all 576
all 577
s 369
+ 490 5
* 579 580
+ 17 581
* 1 580
+ 583 17
* 584 260
+ 585 5
= 582 586
all 587
all 588
all 589
all 590
* 268 1
= 592 5
imp 593 89
all 594
imp 595 89
+ 273 5
= 597 275
imp 598 89
all 599
imp 600 89
imp 601 89
imp 272 602
imp 603 89
imp 596 604
imp 282 605
all 606
all 607
all 608
all 609
all 610
= 227 112
imp 612 89
all 613
imp 614 89
= 59 127
imp 616 89
all 617
imp 618 89
imp 460 619
imp 425 620
all 621
= 5 275
imp 623 89
all 624
imp 625 89
imp 626 89
imp 272 627
imp 628 89
= 169 273
imp 630 89
all 631
imp 632 89
v n6
* 168 634
s 635
= 7 636
imp 637 89
all 638
imp 639 89
v n7
* 1 636
+ 642 5
= 641 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 640 648
imp 649 89
= 112 643
imp 651 89
all 652
imp 653 89
imp 654 89
imp 640 655
imp 656 89
imp 650 657
imp 633 658
all 659
all 660
imp 661 89
imp 629 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 460 667
imp 622 668
imp 615 669
all 670
all 671
all 672
all 673
imp 406 505
all 675
all 676
all 677
all 678
s 127
+ 680 1
s 273
= 681 682
imp 683 89
all 684
imp 685 89
* 680 5
+ 687 112
= 688 273
* 680 1
+ 690 17
= 691 273
imp 692 204
imp 689 693
imp 686 694
all 695
all 696
all 697
all 698
all 699
all 700
= 169 260
imp 702 89
all 703
imp 704 89
+ 369 17
= 706 127
imp 707 89
all 708
imp 709 89
imp 710 89
imp 705 711
imp 712 89
= 370 127
imp 714 89
all 715
imp 716 89
imp 717 89
imp 368 718
imp 719 89
imp 720 104
imp 713 721
all 722
all 723
all 724
all 725
imp 406 397
all 727
all 728
all 729
all 730
= 7 268
imp 732 89
all 733
imp 734 89
+ 274 5
= 273 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 735 741
imp 742 89
imp 743 104
imp 282 744
all 745
all 746
all 747
all 748
all 749
= 128 5
imp 751 89
all 752
imp 753 89
* 168 127
s 755
= 7 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 5
= 112 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
imp 650 769
imp 633 770
all 771
all 772
imp 773 89
all 774
imp 775 89
imp 754 776
imp 467 777
imp 425 778
all 779
all 780
all 781
all 782
+ 260 1
s 687
= 784 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 112
= 17 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
= 169 634
imp 799 89
all 800
imp 801 89
* 168 641
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n8
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 406
imp 802 819
all 820
all 821
imp 822 89
imp 798 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
all 831
all 832
all 833
all 834
* 168 809
s 836
= 7 837
imp 838 89
all 839
imp 840 89
v n9
* 1 837
+ 843 5
= 842 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 841 849
imp 850 89
imp 851 650
imp 633 852
all 853
all 854
= 169 112
imp 856 89
all 857
imp 858 89
= 273 762
imp 860 89
all 861
imp 862 89
imp 863 89
imp 760 864
imp 865 89
imp 866 650
imp 859 867
imp 855 868
all 869
all 870
all 871
all 872
all 873
all 874
all 875
s 641
= 262 877
imp 878 89
all 879
imp 880 89
imp 881 317
all 882
all 883
all 884
s 680
* 886 5
s 887
= 784 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
imp 901 89
imp 885 902
imp 903 89
imp 904 89
imp 259 905
imp 906 89
imp 907 89
imp 242 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
= 262 809
imp 917 89
all 918
imp 919 89
imp 920 317
all 921
all 922
all 923
* 682 5
s 925
= 784 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 112
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
imp 939 89
imp 924 940
imp 941 89
imp 942 89
imp 259 943
imp 944 89
imp 945 89
imp 242 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 951 89
all 952
imp 953 89
s 809
s 955
= 262 956
imp 957 89
all 958
imp 959 89
imp 960 317
all 961
all 962
all 963
+ 112 127
s 965
+ 966 1
s 682
s 968
* 969 5
s 970
= 967 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 965
= 17 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 984 89
imp 964 985
imp 986 89
imp 987 89
imp 259 988
imp 989 89
imp 990 89
imp 242 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 999 89
imp 954 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 916 1005
all 1006
all 1007
imp 916 89
all 1009
imp 1010 89
all 1011
= 262 641
imp 1013 89
all 1014
imp 1015 89
imp 1016 317
all 1017
all 1018
all 1019
imp 798 89
imp 1020 1021
imp 1022 89
imp 1023 89
imp 259 1024
imp 1025 89
imp 1026 89
imp 242 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
all 1038
= 784 229
imp 1040 89
all 1041
imp 1042 89
+ 234 112
= 17 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1043 1049
imp 1050 89
imp 1051 89
imp 321 1052
imp 1053 89
imp 1054 89
imp 259 1055
imp 1056 89
imp 1057 89
imp 242 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 191
all 1067
= 784 246
imp 1069 89
all 1070
imp 1071 89
+ 251 112
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 349 1081
imp 1082 89
imp 1083 89
imp 259 1084
imp 1085 89
imp 1086 89
imp 242 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
= 1 51
imp 1095 1096
all 1097
s 877
= 262 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 317
all 1104
all 1105
all 1106
s 886
* 1108 5
s 1109
= 784 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 112
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1107 1124
imp 1125 89
imp 1126 89
imp 259 1127
imp 1128 89
imp 1129 89
imp 242 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
= 262 842
imp 1139 89
all 1140
imp 1141 89
imp 1142 317
all 1143
all 1144
all 1145
s 634
* 1147 5
s 1148
= 681 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 127
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1162 89
imp 1146 1163
imp 1164 89
imp 1165 89
imp 259 1166
imp 1167 89
imp 1168 89
imp 242 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
s 842
= 262 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 317
all 1183
all 1184
all 1185
s 1147
* 1187 5
s 1188
= 784 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 112
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 259 1206
imp 1207 89
imp 1208 89
imp 242 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
= 17 8
imp 1218 89
imp 1217 1219
imp 1220 89
imp 1221 89
imp 1177 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1138 1230
all 1231
all 1232
= 681 926
imp 1234 89
all 1235
imp 1236 89
+ 931 127
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 1245 89
imp 924 1246
imp 1247 89
imp 1248 89
imp 259 1249
imp 1250 89
imp 1251 89
imp 242 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 954 104
imp 1260 1261
all 1262
all 1263
= 262 955
imp 1265 89
all 1266
imp 1267 89
imp 1268 317
all 1269
all 1270
all 1271
* 968 5
s 1273
= 681 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 127
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 89
imp 1272 1288
imp 1289 89
imp 1290 89
imp 259 1291
imp 1292 89
imp 1293 89
imp 242 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 784 1274
imp 1303 89
all 1304
imp 1305 89
+ 1279 112
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 1272 1315
imp 1316 89
imp 1317 89
imp 259 1318
imp 1319 89
imp 1320 89
imp 242 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 104
imp 1302 1330
all 1331
all 1332
imp 1333 89
imp 1264 1334
imp 1335 89
all 1336
all 1264
+ 127 112
s 1339
+ 1340 1
= 1341 971
imp 1342 89
all 1343
imp 1344 89
+ 976 1339
= 17 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1345 1351
imp 1352 89
imp 1353 89
imp 964 1354
imp 1355 89
imp 1356 89
imp 259 1357
imp 1358 89
imp 1359 89
imp 242 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1329 1368
imp 1260 1369
all 1370
all 1371
all 1372
+ 682 1
= 1374 1149
imp 1375 89
all 1376
imp 1377 89
+ 1154 273
= 17 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1378 1384
imp 1385 89
imp 1386 89
imp 1146 1387
imp 1388 89
imp 1389 89
imp 259 1390
imp 1391 89
imp 1392 89
imp 242 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
= 681 1189
imp 1402 89
all 1403
imp 1404 89
+ 1194 127
= 17 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 1413 89
imp 1186 1414
imp 1415 89
imp 1416 89
imp 259 1417
imp 1418 89
imp 1419 89
imp 242 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
s 1178
= 262 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 317
all 1434
all 1435
all 1436
s 1187
* 1438 5
s 1439
= 784 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 112
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
imp 1453 89
imp 1437 1454
imp 1455 89
imp 1456 89
imp 259 1457
imp 1458 89
imp 1459 89
imp 242 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 1 18
imp 1468 1469
imp 1428 1470
imp 1401 1471
all 1472
all 1473
all 1474
all 1475
imp 1329 108
imp 1260 1477
all 1478
all 1479
all 1480
+ 842 641
= 262 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 317
all 1487
all 1488
all 1489
+ 634 127
s 1491
* 1492 5
s 1493
= 784 1494
imp 1495 89
all 1496
imp 1497 89
* 1 1494
+ 1499 112
= 17 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
imp 1507 89
imp 1490 1508
imp 1509 89
imp 1510 89
imp 259 1511
imp 1512 89
imp 1513 89
imp 242 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 121
all 1523
all 1524
imp 1035 1525
all 1526
all 1527
imp 954 108
imp 1177 1529
imp 132 1530
all 1531
all 1532
all 1533
all 1534
= 8 273
imp 1536 89
all 1537
imp 1538 89
imp 954 1539
all 1540
= 1374 5
imp 1542 89
all 1543
imp 1544 89
imp 1329 1545
all 1546
imp 1547 89
imp 1541 1548
imp 1549 89
imp 1035 505
all 1551
= 681 5
imp 1553 89
all 1554
imp 1555 89
imp 916 1556
all 1557
imp 1558 89
imp 1552 1559
imp 1560 89
imp 1561 108
imp 1550 1562
imp 132 1563
all 1564
all 1565
all 1566
all 1567
imp 954 505
all 1569
imp 1329 1556
all 1571
imp 1572 89
imp 1570 1573
imp 1574 89
imp 1561 104
imp 1575 1576
all 1577
all 1578
all 1579
= 681 112
imp 1581 89
all 1582
imp 1583 89
s 133
+ 1585 1
= 1586 135
imp 1587 89
all 1588
imp 1589 89
imp 108 1590
imp 1584 1591
all 1592
all 1593
all 1594
all 1595
imp 916 425
all 1597
all 1598
imp 1035 425
imp 421 1600
all 1601
all 1602
= 244 112
imp 1604 89
all 1605
imp 1606 89
imp 1329 186
imp 1260 1608
imp 1607 1609
all 1610
all 1611
all 1612
+ 5 51
= 25 1614
imp 1615 89
all 1616
imp 1617 89
imp 1035 1618
all 1619
all 1620
= 8 168
imp 1622 89
all 1623
imp 1624 89
imp 1035 460
all 1626
= 25 680
imp 1628 89
all 1629
imp 1630 89
imp 505 516
imp 1631 1632
imp 1035 1633
all 1634
all 1635
imp 1636 89
imp 1627 1637
imp 1638 89
imp 1639 89
imp 1625 1640
imp 1641 89
= 784 5
imp 1643 89
all 1644
imp 1645 89
imp 916 1646
all 1647
imp 1648 89
imp 1627 1649
imp 1650 89
imp 1642 1651
all 1652
all 1653
= 5 51
imp 1655 89
imp 954 204
all 1657
all 1608
imp 1659 89
imp 1658 1660
imp 1661 89
imp 1035 1662
imp 1656 1663
all 1664
all 1665
= 784 1149
imp 1667 89
all 1668
imp 1669 89
+ 1154 112
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1670 1676
imp 1677 89
imp 1678 89
imp 1146 1679
imp 1680 89
imp 1681 89
imp 259 1682
imp 1683 89
imp 1684 89
imp 242 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 460
all 1694
imp 1217 1646
all 1696
imp 1697 89
imp 1695 1698
imp 1699 89
imp 1035 1539
all 1701
imp 916 1545
all 1703
imp 1704 89
imp 1702 1705
imp 1706 89
imp 1707 104
imp 1550 1708
all 1709
hyp
spec 1579 5 1711
spec 1710 1 1712
spec 1577 17 1713
= 8 260
imp 1715 89
all 1716
imp 1717 89
= 25 682
imp 1719 89
all 1720
imp 1721 89
imp 1539 516
imp 1722 1723
imp 1035 1724
all 1725
all 1726
imp 1727 89
imp 1552 1728
imp 1729 89
imp 1730 89
imp 1718 1731
imp 1732 89
imp 1733 1561
spec 1653 5 1711
spec 1734 1 1735
mp 1642 1736 1711
mp 1651 1714 1737
= 17 51
imp 1739 89
= 112 51
imp 1741 89
v n10
= 262 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 317
all 1748
all 1749
all 1750
* 877 5
s 1752
= 784 1753
imp 1754 89
all 1755
imp 1756 89
* 1 1753
+ 1758 112
= 17 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1757 1764
imp 1765 89
imp 1766 89
imp 1751 1767
imp 1768 89
imp 1769 89
imp 259 1770
imp 1771 89
imp 1772 89
imp 242 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 204
all 1782
s 1743
= 262 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 317
all 1789
all 1790
all 1791
* 1099 5
s 1793
= 784 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 112
= 17 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
imp 1807 89
imp 1792 1808
imp 1809 89
imp 1810 89
imp 259 1811
imp 1812 89
imp 1813 89
imp 242 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 186
all 1823
imp 1824 89
imp 1783 1825
imp 1826 89
imp 1693 1827
imp 1742 1828
spec 1665 17 1711
spec 1829 5 1830
mp 1740 1831 1711
mp 1260 1832 1711
mp 1700 1738 1833
intro 1834
intro 1835
intro 1836
gen 1837
gen 1838
gen 1839
intro 1840
= 1 5
spec 110 1 1711
spec 109 5 1843
imp 1693 104
imp 1177 1845
= 681 1753
imp 1847 89
all 1848
imp 1849 89
+ 1758 127
= 17 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1850 1856
imp 1857 89
imp 1858 89
imp 1751 1859
imp 1860 89
imp 1861 89
imp 259 1862
imp 1863 89
imp 1864 89
imp 242 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1781 104
imp 1873 1874
all 1875
spec 1264 17 1711
spec 1876 1 1877
spec 1846 5 1878
mp 954 1879 1711
mp 1260 1880 1711
mp 1842 1844 1881
intro 1882
gen 1883
mp 1658 1711 1884
= 17 0
imp 1886 89
= 244 127
imp 1888 89
all 1889
imp 1890 89
imp 1401 1696
imp 1891 1892
= 244 273
imp 1894 89
all 1895
imp 1896 89
imp 1873 1823
imp 1897 1898
all 1899
spec 1612 17 1711
spec 1900 5 1901
spec 1893 1 1902
= 51 17
imp 1904 89
= 51 1
imp 1906 89
= 244 5
imp 1908 89
all 1909
imp 1910 89
imp 1907 1911
imp 425 1912
spec 210 51 1711
spec 1913 17 1914
= 0 17
imp 1916 89
= 2 112
imp 1918 89
all 1919
imp 1920 89
= 0 1
imp 1922 89
imp 1923 425
imp 97 1924
spec 210 0 1711
spec 1925 17 1926
spec 97 17 1711
mp 1921 1927 1928
refl 0
law 1930
subst 191 0 17 1711 1931
mp 1886 1711 1932
intro 1933
mp 1917 1929 1934
mp 615 1915 1935
refl 51
law 1937
subst 1096 51 17 1711 1938
mp 1739 1711 1939
intro 1940
mp 1905 1936 1941
mp 1607 1903 1942
mp 1260 1943 1711
mp 1329 1944 1711
mp 186 1711 1945
intro 1946
= 1 17
= 681 229
imp 1949 89
all 1950
imp 1951 89
+ 234 127
= 17 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1952 1958
imp 1959 89
imp 1960 89
imp 321 1961
imp 1962 89
imp 1963 89
imp 259 1964
imp 1965 89
imp 1966 89
imp 242 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
spec 1067 5 1711
= 262 634
imp 1977 89
all 1978
imp 1979 89
imp 1980 317
all 1981
all 1982
all 1983
* 260 5
s 1985
= 1374 1986
imp 1987 89
all 1988
imp 1989 89
* 1 1986
+ 1991 273
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1990 1997
imp 1998 89
imp 1999 89
imp 1984 2000
imp 2001 89
imp 2002 89
imp 259 2003
imp 2004 89
imp 2005 89
imp 242 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
subst 2014 17 0 1711 1711
mp 1975 1976 2015
refl 5
law 2017
subst 1948 5 0 2016 2018
spec 1097 1 1711
= 681 1986
imp 2021 89
all 2022
imp 2023 89
+ 1991 127
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 2032 89
imp 1984 2033
imp 2034 89
imp 2035 89
imp 259 2036
imp 2037 89
imp 2038 89
imp 242 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
= 260 193
refl 168
law 2049
subst 2048 17 0 1711 2050
subst 2047 168 51 2051 1711
mp 1095 2020 2052
refl 1
law 2054
subst 1842 1 51 2053 2055
spec 340 0 1711
subst 425 51 1 2056 2057
subst 219 0 5 2019 2058
mp 186 1711 2059
intro 2060
mp 1887 1947 2061
intro 2062
dne 2063
intro 2064
gen 2065
mp 1659 1885 2066
intro 2067
intro 2068
intro 2069
gen 2070
gen 2071
mp 1666 1841 2072
intro 2073
mp 1639 1711 1711
intro 2075
intro 2076
mp 1641 1711 2077
intro 2078
dne 2079
mp 1627 1711 1711
intro 2081
intro 2082
mp 1638 2080 2083
intro 2084
dne 2085
mp 1627 1711 2086
imp 460 89
spec 221 1 1711
spec 220 17 2089
= 169 17
imp 2091 89
all 2092
imp 2093 89
spec 181 5 1711
= 784 680
imp 2096 89
all 2097
imp 2098 89
= 784 112
imp 2100 89
all 2101
imp 2102 89
imp 505 2103
imp 2099 2104
imp 1329 2105
= 25 127
imp 2107 89
all 2108
imp 2109 89
imp 1539 2110
imp 1722 2111
imp 1035 2112
all 2113
all 2114
imp 2115 89
imp 1570 2116
= 25 260
imp 2118 89
all 2119
imp 2120 89
imp 2117 89
imp 2122 89
imp 2121 2123
mp 2122 1711 1711
intro 2125
intro 2126
mp 2124 1711 2127
intro 2128
dne 2129
mp 2115 1711 1711
intro 2131
intro 2132
mp 2117 2130 2133
intro 2134
dne 2135
spec 2114 6 2136
spec 2106 1 2137
mp 916 2138 1711
= 784 168
imp 2140 89
all 2141
imp 2142 89
imp 186 1646
imp 2143 2144
= 681 17
imp 2146 89
all 2147
imp 2148 89
imp 108 1556
imp 2149 2150
all 2151
spec 125 6 1711
spec 2152 193 2153
spec 2145 168 2154
= 169 168
imp 2156 89
all 2157
imp 2158 89
= 784 260
imp 2160 89
all 2161
imp 2162 89
imp 1646 1646
imp 2163 2164
spec 2152 6 2153
spec 2165 193 2166
= 6 6
= 168 1
imp 2169 1646
spec 110 6 1711
spec 2170 6 2171
refl 6
law 2173
mp 2168 2172 2174
mp 2159 2167 2175
+ 1614 1
= 2177 6
imp 2178 89
all 2179
imp 2180 89
= 169 1614
imp 2182 89
all 2183
imp 2184 89
+ 17 51
= 784 2186
imp 2187 89
all 2188
imp 2189 89
+ 2186 1
= 2191 5
imp 2192 89
all 2193
imp 2194 89
imp 2195 1646
imp 2190 2196
+ 1 51
spec 2152 2198 2153
spec 2197 193 2199
= 784 1614
imp 2201 89
all 2202
imp 2203 89
imp 1329 2204
spec 1620 6 1711
spec 2205 1 2206
mp 916 2207 1711
mp 2185 2200 2208
= 2198 193
= 1614 1
imp 2211 2195
spec 110 2198 1711
spec 2212 193 2213
= 1 6
= 6 1
spec 15 1 1711
spec 14 51 2217
= 1 1614
+ 1 0
s 2220
+ 5 0
s 2222
= 2223 193
add0 1
law 2225
refl 2221
law 2227
subst 2224 2220 1 2226 2228
addS 1 0
law 2230
subst 2211 2221 193 2229 2231
refl 2198
law 2233
subst 2219 2198 193 2232 2234
subst 2216 2198 227 2218 2235
refl 193
law 2237
subst 2215 193 227 2236 2238
subst 2211 227 193 2239 2218
mp 2210 2214 2240
mp 2181 2209 2241
mp 173 2176 2242
mp 173 2155 2243
spec 175 1 1711
spec 174 17 2245
mp 460 2246 1711
mp 368 2244 2247
mp 705 2139 2248
mp 460 2249 1711
mp 2094 2095 2250
intro 2251
mp 2088 2090 2252
intro 2253
gen 2254
mp 1648 2087 2255
intro 2256
intro 2257
gen 2258
gen 2259
mp 1654 2074 2260
intro 2261
imp 916 2185
all 2263
imp 1620 2264
all 2265
= 2 1614
imp 2267 89
all 2268
imp 2269 89
imp 1066 2270
all 2271
ind 1620
spec 97 2198 1711
intro 2274
gen 2275
mp 2272 2273 2276
subst 2219 2198 227 2218 2234
subst 2216 227 2198 2278 2236
= 784 6
imp 2280 89
all 2281
imp 2282 89
imp 121 2283
spec 175 5 1711
spec 2284 1 2285
= 25 51
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 954 89
all 2292
spec 1038 5 1711
= 2177 17
imp 2295 89
all 2296
imp 2297 89
= 113 1614
imp 2299 89
all 2300
imp 2301 89
= 128 2186
imp 2303 89
all 2304
imp 2305 89
imp 2195 754
imp 2306 2307
+ 273 1
= 2309 17
imp 2310 89
all 2311
imp 2312 89
= 2309 5
imp 2314 89
all 2315
imp 2316 89
imp 108 2317
imp 2313 2318
all 2319
spec 125 17 1711
spec 2320 2198 2321
spec 2308 5 2322
= 128 1614
imp 2324 89
all 2325
imp 2326 89
imp 1693 2327
spec 2328 1 1711
mp 954 2329 1711
mp 2302 2323 2330
imp 1217 186
imp 1177 2332
imp 1891 2333
spec 1900 1 1901
spec 2334 5 2335
= 113 51
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 754 89
= 7 127
imp 2343 89
all 2344
imp 2345 89
imp 2342 2346
spec 221 17 1711
spec 2347 51 2348
mp 2341 2349 1711
mp 1607 2336 2350
mp 954 2351 1711
mp 1302 2352 1711
subst 460 193 2198 2279 2353
mp 2298 2331 2354
mp 117 1711 2355
intro 2356
gen 2357
mp 2293 2294 2358
intro 2359
dne 2360
mp 108 1711 2361
intro 2362
imp 425 121
imp 2340 2364
= 128 17
imp 2366 89
all 2367
imp 2368 89
imp 108 754
imp 2369 2370
all 2371
spec 125 5 1711
spec 2372 51 2373
spec 2365 1 2374
mp 2290 2375 1711
= 227 168
imp 2377 89
all 2378
imp 2379 89
= 227 260
imp 2381 89
all 2382
imp 2383 89
imp 1329 425
imp 2384 2385
spec 1602 6 1711
spec 2386 1 2387
spec 340 5 1711
mp 2380 2388 2389
mp 916 2390 1711
mp 425 2376 2391
mp 108 1711 2392
intro 2393
mp 2291 2363 2394
intro 2395
dne 2396
mp 108 2286 2397
subst 1646 193 2198 2279 2398
intro 2399
gen 2400
intro 2401
gen 2402
mp 2266 2277 2403
mp 1621 2262 2404
intro 2405
= 112 193
imp 2407 89
all 2408
spec 479 17 1711
= 227 243
imp 2411 89
all 2412
imp 2413 89
imp 1911 425
imp 2414 2415
imp 108 425
imp 421 2417
all 2418
spec 125 51 1711
spec 2419 243 2420
spec 2416 17 2421
spec 102 51 1711
mp 2414 2422 2423
mp 1607 2424 1711
mp 615 2410 2425
= 784 17
imp 2427 89
all 2428
imp 2429 89
spec 1038 1 1711
+ 0 127
s 2432
+ 2433 1
= 2434 112
imp 2435 89
all 2436
imp 2437 89
= 681 2433
imp 2439 89
all 2440
imp 2441 89
+ 0 273
s 2443
= 1374 2444
imp 2445 89
all 2446
imp 2447 89
+ 2444 1
= 2449 5
imp 2450 89
all 2451
imp 2452 89
imp 2453 1545
imp 2448 2454
+ 1147 1
= 2456 17
imp 2457 89
all 2458
imp 2459 89
= 2456 5
imp 2461 89
all 2462
imp 2463 89
imp 108 2464
imp 2460 2465
all 2466
+ 0 112
s 2468
spec 125 260 1711
spec 2467 2469 2470
spec 2455 17 2471
= 260 2469
= 680 1
imp 2474 1545
spec 110 260 1711
spec 2475 2469 2476
+ 51 112
= 1 2433
= 2433 1
+ 112 51
+ 1 127
= 128 2482
spec 15 112 1711
spec 2483 51 2484
+ 127 51
= 1 2486
= 2486 1
+ 112 0
s 2489
+ 127 0
s 2491
= 2492 193
add0 112
law 2494
refl 2490
law 2496
subst 2493 2489 112 2495 2497
addS 112 0
law 2499
subst 2488 2490 260 2498 2500
refl 2481
law 2502
subst 2487 2481 260 2501 2503
= 2433 193
spec 3 112 1711
refl 2469
law 2507
subst 2505 2468 112 2506 2508
subst 2480 260 2481 2504 2509
subst 2480 2481 2478 2485 2510
subst 2479 2469 2478 2511 2508
subst 2474 2481 2478 2485 2504
subst 2474 2478 2469 2512 2513
mp 2473 2477 2514
mp 2442 2472 2515
+ 5 127
+ 2517 1
= 2518 112
imp 2519 89
all 2520
imp 2521 89
= 2434 2517
imp 2523 89
all 2524
imp 2525 89
+ 17 273
= 2449 2527
imp 2528 89
all 2529
imp 2530 89
+ 2527 1
= 2532 5
imp 2533 89
all 2534
imp 2535 89
imp 2536 2453
imp 2531 2537
+ 0 634
s 2539
+ 2540 1
= 2541 17
imp 2542 89
all 2543
imp 2544 89
= 2541 5
imp 2546 89
all 2547
imp 2548 89
imp 108 2549
imp 2545 2550
all 2551
+ 1 112
spec 125 2469 1711
spec 2552 2553 2554
spec 2538 17 2555
= 128 127
imp 2557 89
all 2558
imp 2559 89
= 2449 18
imp 2561 89
all 2562
imp 2563 89
imp 2317 2564
imp 421 2565
+ 0 17
s 2567
+ 2568 1
= 2569 135
imp 2570 89
all 2571
imp 2572 89
imp 108 2573
imp 615 2574
all 2575
all 2576
spec 1595 0 1711
spec 2577 1 2578
spec 2576 112 2579
spec 2566 112 2580
imp 954 425
imp 615 2582
spec 1602 5 1711
spec 2583 1 2584
= 244 168
imp 2586 89
all 2587
imp 2588 89
= 244 6
imp 2590 89
all 2591
imp 2592 89
imp 2593 425
spec 448 51 1711
spec 2594 5 2595
subst 1911 127 6 1711 1711
mp 2589 2596 2597
mp 421 2585 2598
mp 1035 2599 1711
mp 425 2581 2600
spec 92 112 1711
mp 2560 2601 2602
mp 2526 2556 2603
= 2553 17
= 2517 1
imp 2606 2536
spec 110 2553 1711
spec 2607 17 2608
= 1 112
= 1374 1110
imp 2611 89
all 2612
imp 2613 89
+ 1115 273
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2622 89
imp 1107 2623
imp 2624 89
imp 2625 89
imp 259 2626
imp 2627 89
imp 2628 89
imp 242 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 2456 888
imp 2638 89
all 2639
imp 2640 89
+ 893 634
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
imp 2649 89
imp 885 2650
imp 2651 89
imp 2652 89
imp 259 2653
imp 2654 89
imp 2655 89
imp 242 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
+ 877 1
= 2665 1274
imp 2666 89
all 2667
imp 2668 89
+ 1279 641
= 17 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 2677 89
imp 1272 2678
imp 2679 89
imp 2680 89
imp 259 2681
imp 2682 89
imp 2683 89
imp 242 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
= 784 971
imp 2693 89
all 2694
imp 2695 89
+ 976 112
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 2704 89
imp 964 2705
imp 2706 89
imp 2707 89
imp 259 2708
imp 2709 89
imp 2710 89
imp 242 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
= 1 2517
imp 2719 2720
imp 2692 2721
imp 1260 2722
= 1374 1753
imp 2724 89
all 2725
imp 2726 89
+ 1758 273
= 17 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2727 2733
imp 2734 89
imp 2735 89
imp 1751 2736
imp 2737 89
imp 2738 89
imp 259 2739
imp 2740 89
imp 2741 89
imp 242 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
= 681 1794
imp 2751 89
all 2752
imp 2753 89
+ 1799 127
= 17 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2754 2760
imp 2761 89
imp 2762 89
imp 1792 2763
imp 2764 89
imp 2765 89
imp 259 2766
imp 2767 89
imp 2768 89
imp 242 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
s 1784
= 262 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 317
all 2783
all 2784
all 2785
s 1099
* 2787 5
s 2788
= 784 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 112
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 89
imp 2786 2803
imp 2804 89
imp 2805 89
imp 259 2806
imp 2807 89
imp 2808 89
imp 242 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 1469
imp 2777 2818
imp 2750 2819
all 2820
all 2821
spec 1475 5 1711
spec 2822 1 2823
spec 1473 112 2824
spec 2723 17 2825
mp 1035 2826 1711
= 2665 1986
imp 2828 89
all 2829
imp 2830 89
+ 1991 641
= 17 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
imp 2839 89
imp 1984 2840
imp 2841 89
imp 2842 89
imp 259 2843
imp 2844 89
imp 2845 89
imp 242 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
subst 2854 127 6 1711 1711
mp 2664 2827 2855
= 2456 1986
imp 2857 89
all 2858
imp 2859 89
+ 1991 634
= 17 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2860 2866
imp 2867 89
imp 2868 89
imp 1984 2869
imp 2870 89
imp 2871 89
imp 259 2872
imp 2873 89
imp 2874 89
imp 242 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
s 6
= 682 193
refl 680
law 2886
subst 2885 127 6 1711 2887
subst 2883 680 2884 2888 1711
mp 2637 2856 2889
refl 17
law 2891
subst 2610 17 2553 2890 2892
mp 2605 2609 2893
mp 2522 2604 2894
mp 2438 2516 2895
mp 1584 1711 2896
intro 2897
gen 2898
mp 1037 2431 2899
intro 2900
dne 2901
mp 2430 1711 2902
intro 2903
gen 2904
mp 2409 2426 2905
intro 2906
dne 2907
intro 2908
intro 2909
intro 2910
gen 2911
gen 2912
gen 2913
mp 1613 2406 2914
intro 2915
= 17 193
imp 2917 89
all 2918
spec 479 5 1711
mp 421 2920 1711
= 262 1147
imp 2922 89
all 2923
imp 2924 89
imp 2925 317
all 2926
all 2927
all 2928
* 261 5
s 2930
= 681 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 127
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2929 2945
imp 2946 89
imp 2947 89
imp 259 2948
imp 2949 89
imp 2950 89
imp 242 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
spec 1598 1 1711
spec 1597 5 2960
subst 2014 17 193 1711 1711
mp 2959 2961 2962
mp 421 1711 2963
intro 2964
gen 2965
mp 2919 2921 2966
intro 2967
dne 2968
intro 2969
intro 2970
gen 2971
gen 2972
mp 1603 2916 2973
intro 2974
imp 1138 425
all 2976
imp 1598 2977
all 2978
imp 1095 425
all 2980
ind 1598
mp 1095 2020 1711
subst 1842 1 51 2983 2055
spec 92 51 1711
subst 425 51 1 2984 2985
intro 2986
gen 2987
mp 2981 2982 2988
imp 1329 89
all 2990
spec 1038 6 1711
spec 2419 1 2420
spec 2418 5 2993
imp 1217 425
spec 2995 1 1711
mp 1329 2996 1711
mp 425 2994 2997
= 681 971
imp 2999 89
all 3000
imp 3001 89
+ 976 127
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 89
imp 964 3011
imp 3012 89
imp 3013 89
imp 259 3014
imp 3015 89
imp 3016 89
imp 242 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 1468 108
imp 1428 3026
imp 2817 108
imp 2777 3028
all 3029
spec 1480 168 1711
spec 3030 1 3031
spec 3027 5 3032
mp 1329 3033 1711
mp 3025 3034 1711
mp 204 2998 3035
mp 421 1711 3036
intro 3037
gen 3038
mp 2991 2992 3039
intro 3040
dne 3041
intro 3042
gen 3043
intro 3044
gen 3045
mp 2979 2989 3046
mp 1599 2975 3047
intro 3048
+ 680 17
+ 3050 1
= 3051 135
imp 3052 89
all 3053
imp 3054 89
= 1586 3050
imp 3056 89
all 3057
imp 3058 89
+ 273 112
s 3060
+ 3061 1
+ 682 112
= 3062 3063
imp 3064 89
all 3065
imp 3066 89
+ 3063 1
= 3068 5
imp 3069 89
all 3070
imp 3071 89
= 3062 5
imp 3073 89
all 3074
imp 3075 89
imp 3072 3076
imp 3067 3077
+ 1492 1
= 3079 17
imp 3080 89
all 3081
imp 3082 89
= 3079 5
imp 3084 89
all 3085
imp 3086 89
imp 108 3087
imp 3083 3088
all 3089
+ 260 5
s 135
spec 125 3092 1711
spec 3090 3091 3093
spec 3078 25 3094
= 3092 3091
= 1585 1
imp 3097 3076
spec 110 3092 1711
spec 3098 3091 3099
= 1 3050
s 128
= 681 3102
spec 11 112 1711
spec 3103 5 3104
refl 3091
law 3106
subst 3101 3091 3092 3105 3107
mp 3096 3100 3108
mp 3059 3095 3109
= 1374 127
imp 3111 89
all 3112
imp 3113 89
+ 127 5
= 3068 3115
imp 3116 89
all 3117
imp 3118 89
imp 121 3119
imp 3114 3120
= 2456 273
imp 3122 89
all 3123
imp 3124 89
+ 1147 17
+ 3126 1
= 3127 597
imp 3128 89
all 3129
imp 3130 89
imp 108 3131
imp 3125 3132
all 3133
= 2665 112
imp 3135 89
all 3136
imp 3137 89
+ 877 17
+ 3139 1
= 3140 135
imp 3141 89
all 3142
imp 3143 89
imp 108 3144
imp 3138 3145
all 3146
all 3147
spec 144 260 1711
spec 3148 17 3149
spec 3134 5 3150
spec 3121 1 3151
mp 1584 3152 1711
mp 108 3153 1711
mp 3055 3110 3154
intro 3155
intro 3156
gen 3157
gen 3158
gen 3159
gen 3160
mp 1596 3049 3161
intro 3162
= 17 1
imp 460 3164
imp 121 3165
spec 214 5 1711
spec 3166 1 3167
= 113 112
imp 3169 89
all 3170
imp 3171 89
imp 1693 1539
all 3173
imp 1217 1545
all 3175
imp 3176 89
imp 3174 3177
imp 3178 89
imp 1707 121
imp 3179 3180
imp 2560 3181
= 2309 273
imp 3183 89
all 3184
imp 3185 89
= 8 634
imp 3187 89
all 3188
imp 3189 89
imp 954 3190
all 3191
imp 1329 2464
all 3193
imp 3194 89
imp 3192 3195
imp 3196 89
imp 1035 3190
all 3198
imp 916 2464
all 3200
imp 3201 89
imp 3199 3202
imp 3203 89
imp 3204 108
imp 3197 3205
imp 3186 3206
all 3207
+ 634 1
= 3209 112
imp 3210 89
all 3211
imp 3212 89
= 8 641
imp 3214 89
all 3215
imp 3216 89
imp 954 3217
all 3218
= 2665 5
imp 3220 89
all 3221
imp 3222 89
imp 1329 3223
all 3224
imp 3225 89
imp 3219 3226
imp 3227 89
imp 3228 1562
imp 3213 3229
all 3230
all 3231
spec 1567 17 1711
spec 3232 17 3233
spec 3208 5 3234
spec 3182 1 3235
spec 92 17 1711
mp 3172 3236 3237
mp 1575 3238 1711
mp 1561 3239 1711
mp 108 3168 3240
imp 1707 108
imp 1550 3242
imp 2560 3243
spec 3208 1 3234
spec 3244 5 3245
mp 3172 3246 3237
mp 1561 3247 1711
mp 1575 3248 1711
mp 204 3241 3249
intro 3250
intro 3251
gen 3252
gen 3253
gen 3254
mp 1580 3163 3255
intro 3256
imp 219 89
spec 225 1 1711
spec 224 5 3259
= 1374 273
imp 3261 89
all 3262
imp 3263 89
spec 181 127 1711
= 2665 17
imp 3266 89
all 3267
imp 3268 89
imp 108 3223
imp 3269 3270
all 3271
spec 125 680 1711
spec 3272 1 3273
spec 2466 127 3274
imp 1217 2464
imp 1693 3190
all 3277
all 3276
imp 3279 89
imp 3278 3280
mp 3279 1711 1711
intro 3282
intro 3283
mp 3281 1711 3284
intro 3285
dne 3286
spec 3276 1 3287
mp 1329 3288 1711
mp 1545 3275 3289
= 25 273
imp 3291 89
all 3292
imp 3293 89
imp 121 108
imp 516 3295
spec 125 1 1711
spec 124 5 3297
spec 3296 127 3298
= 784 127
imp 3300 89
all 3301
imp 3302 89
= 681 273
imp 3304 89
all 3305
imp 3306 89
imp 1781 108
imp 1428 3308
imp 3307 3309
= 1374 634
imp 3311 89
all 3312
imp 3313 89
v n11
= 262 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 317
all 3320
all 3321
all 3322
* 955 5
s 3324
= 784 3325
imp 3326 89
all 3327
imp 3328 89
* 1 3325
+ 3330 112
= 17 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3329 3336
imp 3337 89
imp 3338 89
imp 3323 3339
imp 3340 89
imp 3341 89
imp 259 3342
imp 3343 89
imp 3344 89
imp 242 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 108
imp 2777 3354
imp 3314 3355
all 3356
= 2456 112
imp 3358 89
all 3359
imp 3360 89
s 3315
= 262 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 317
all 3367
all 3368
all 3369
* 956 5
s 3371
= 681 3372
imp 3373 89
all 3374
imp 3375 89
* 1 3372
+ 3377 127
= 17 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3376 3383
imp 3384 89
imp 3385 89
imp 3370 3386
imp 3387 89
imp 3388 89
imp 259 3389
imp 3390 89
imp 3391 89
imp 242 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 1529
imp 3361 3401
all 3402
all 3403
spec 1534 168 1711
spec 3404 112 3405
spec 3357 1 3406
spec 3310 5 3407
mp 3303 3408 1711
mp 1329 3409 1711
mp 1177 3410 1711
mp 204 3299 3411
= 3209 273
imp 3413 89
all 3414
imp 3415 89
= 25 634
imp 3417 89
all 3418
imp 3419 89
= 113 641
imp 3421 89
all 3422
imp 3423 89
+ 641 1
= 3425 5
imp 3426 89
all 3427
imp 3428 89
imp 3429 121
imp 3424 3430
spec 2372 273 2373
spec 3431 127 3432
imp 1781 3217
all 3434
imp 1822 3223
all 3436
imp 3437 89
imp 3435 3438
mp 3435 1711 1711
intro 3440
intro 3441
mp 3439 1711 3442
intro 3443
dne 3444
spec 3434 5 3445
mp 1177 3446 1711
mp 3420 3433 3447
mp 3416 3448 1711
mp 3294 3412 3449
mp 1539 3290 3450
mp 3264 3265 3451
mp 89 1711 3452
intro 3453
gen 3454
mp 2991 2992 3455
intro 3456
dne 3457
mp 89 1711 3458
intro 3459
gen 3460
mp 2293 2294 3461
intro 3462
dne 3463
intro 3464
mp 3258 3260 3465
intro 3466
intro 3467
intro 3468
gen 3469
gen 3470
gen 3471
gen 3472
mp 1568 3257 3473
intro 3474
+ 1743 634
= 262 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 317
all 3481
all 3482
all 3483
+ 641 112
s 3485
* 3486 5
s 3487
= 681 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 127
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
imp 3501 89
imp 3484 3502
imp 3503 89
imp 3504 89
imp 259 3505
imp 3506 89
imp 3507 89
imp 242 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
+ 3315 641
= 262 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 317
all 3522
all 3523
all 3524
+ 809 127
s 3526
* 3527 5
s 3528
= 784 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 112
= 17 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
imp 3542 89
imp 3525 3543
imp 3544 89
imp 3545 89
imp 259 3546
imp 3547 89
imp 3548 89
imp 242 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 754
v n12
+ 3559 641
= 262 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 317
all 3565
all 3566
all 3567
+ 842 127
s 3569
* 3570 5
s 3571
= 784 3572
imp 3573 89
all 3574
imp 3575 89
* 1 3572
+ 3577 112
= 17 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3576 3583
imp 3584 89
imp 3585 89
imp 3568 3586
imp 3587 89
imp 3588 89
imp 259 3589
imp 3590 89
imp 3591 89
imp 242 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 2317
all 3601
v n13
+ 3603 641
= 262 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 317
all 3609
all 3610
all 3611
+ 1743 127
s 3613
* 3614 5
s 3615
= 784 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 112
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 89
imp 3612 3630
imp 3631 89
imp 3632 89
imp 259 3633
imp 3634 89
imp 3635 89
imp 242 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 121
all 3645
all 3646
imp 3353 3647
spec 1527 127 1711
spec 3648 17 3649
mp 2750 3650 1711
spec 3602 1 3651
spec 3558 5 3652
= 1 597
refl 128
law 3655
subst 3654 128 112 1711 3656
subst 2014 112 128 3657 1711
mp 3516 3653 3658
mp 117 1711 3659
intro 3660
gen 3661
mp 131 1711 3662
intro 3663
dne 3664
intro 3665
intro 3666
intro 3667
gen 3668
gen 3669
gen 3670
gen 3671
mp 1535 3475 3672
intro 3673
+ 842 877
= 262 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 317
all 3680
all 3681
all 3682
+ 634 680
s 3684
* 3685 5
s 3686
= 784 3687
imp 3688 89
all 3689
imp 3690 89
* 1 3687
+ 3692 112
= 17 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3691 3698
imp 3699 89
imp 3700 89
imp 3683 3701
imp 3702 89
imp 3703 89
imp 259 3704
imp 3705 89
imp 3706 89
imp 242 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 121
all 3716
imp 1524 3717
all 3718
+ 809 0
= 262 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 317
all 3725
all 3726
all 3727
+ 273 0
s 3729
* 3730 5
s 3731
= 784 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 112
= 17 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
imp 3745 89
imp 3728 3746
imp 3747 89
imp 3748 89
imp 259 3749
imp 3750 89
imp 3751 89
imp 242 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 108
all 3761
ind 1524
imp 3164 121
spec 110 5 1711
spec 3764 1 3765
imp 1693 3164
imp 1401 3767
spec 1876 5 1877
spec 3768 1 3769
mp 1260 3770 1711
+ 17 0
add0 17
law 3773
subst 2047 3772 17 3774 1711
mp 954 3771 3775
mp 104 3766 3776
intro 3777
gen 3778
mp 3762 3763 3779
+ 1743 809
= 262 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 317
all 3786
all 3787
all 3788
+ 641 273
s 3790
* 3791 5
s 3792
= 784 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 112
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
imp 3806 89
imp 3789 3807
imp 3808 89
imp 3809 89
imp 259 3810
imp 3811 89
imp 3812 89
imp 242 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
spec 1038 135 1711
= 3209 17
imp 3825 89
all 3826
imp 3827 89
= 3209 5
imp 3829 89
all 3830
imp 3831 89
imp 108 3832
imp 3828 3833
all 3834
spec 125 112 1711
spec 3835 1 3836
spec 2319 5 3837
+ 3315 842
= 262 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 317
all 3844
all 3845
all 3846
+ 809 634
s 3848
* 3849 5
s 3850
= 784 3851
imp 3852 89
all 3853
imp 3854 89
* 1 3851
+ 3856 112
= 17 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3855 3862
imp 3863 89
imp 3864 89
imp 3847 3865
imp 3866 89
imp 3867 89
imp 259 3868
imp 3869 89
imp 3870 89
imp 242 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 2317
spec 3880 1 1711
mp 3821 3881 1711
mp 754 3838 3882
s 3781
= 262 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 317
all 3889
all 3890
all 3891
s 3791
* 3893 5
s 3894
= 681 3895
imp 3896 89
all 3897
imp 3898 89
* 1 3895
+ 3900 127
= 17 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3899 3906
imp 3907 89
imp 3908 89
imp 3892 3909
imp 3910 89
imp 3911 89
imp 259 3912
imp 3913 89
imp 3914 89
imp 242 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
= 681 3851
imp 3924 89
all 3925
imp 3926 89
+ 3856 127
= 17 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3927 3933
imp 3934 89
imp 3935 89
imp 3847 3936
imp 3937 89
imp 3938 89
imp 259 3939
imp 3940 89
imp 3941 89
imp 242 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
s 3839
= 262 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 317
all 3956
all 3957
all 3958
s 3849
* 3960 5
s 3961
= 784 3962
imp 3963 89
all 3964
imp 3965 89
* 1 3962
+ 3967 112
= 17 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3966 3973
imp 3974 89
imp 3975 89
imp 3959 3976
imp 3977 89
imp 3978 89
imp 259 3979
imp 3980 89
imp 3981 89
imp 242 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 108
imp 3950 3991
+ 3559 1743
= 262 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 317
all 3998
all 3999
all 4000
s 1482
* 4002 5
s 4003
= 681 4004
imp 4005 89
all 4006
imp 4007 89
* 1 4004
+ 4009 127
= 17 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4008 4015
imp 4016 89
imp 4017 89
imp 4001 4018
imp 4019 89
imp 4020 89
imp 259 4021
imp 4022 89
imp 4023 89
imp 242 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
s 3993
= 262 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 317
all 4038
all 4039
all 4040
s 4002
* 4042 5
s 4043
= 784 4044
imp 4045 89
all 4046
imp 4047 89
* 1 4044
+ 4049 112
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4048 4055
imp 4056 89
imp 4057 89
imp 4041 4058
imp 4059 89
imp 4060 89
imp 259 4061
imp 4062 89
imp 4063 89
imp 242 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 108
imp 4032 4073
all 4074
spec 1480 133 1711
spec 4075 1 4076
spec 3992 5 4077
mp 3821 4078 1711
+ 127 168
+ 273 260
= 4081 1
+ 17 127
+ 51 4083
= 1 3061
= 3061 1
+ 4083 51
+ 112 273
+ 4088 51
= 4089 1
+ 51 127
+ 17 4091
+ 112 227
+ 51 113
= 4093 4094
+ 127 8
+ 5 128
= 4096 4097
all 4098
spec 34 17 1711
spec 4099 51 4100
spec 4095 127 4101
+ 17 2486
+ 273 51
+ 112 4104
= 4105 113
+ 1 273
= 2309 4107
spec 15 127 1711
spec 4108 51 4109
refl 4103
law 4111
subst 4106 2486 4091 4110 4112
+ 4088 1
+ 112 2309
= 4114 4115
+ 3115 1
= 4117 4096
all 4118
spec 23 17 1711
spec 4119 127 4120
spec 4116 51 4121
subst 4090 4103 4092 4113 4122
subst 4090 4092 4084 4102 4123
s 4083
= 1 4089
+ 4083 0
s 4127
+ 4088 0
s 4129
= 4130 193
add0 4083
law 4132
refl 4128
law 4134
subst 4131 4127 4083 4133 4135
addS 4083 0
law 4137
subst 4090 4128 4125 4136 4138
refl 4087
law 4140
subst 4126 4087 4125 4139 4141
= 3061 193
spec 4108 17 4109
refl 1585
law 4145
subst 4143 133 4083 4144 4146
subst 4086 4125 4087 4142 4147
subst 4086 4087 4084 4124 4148
subst 4085 1585 4084 4149 4146
+ 51 17
+ 127 4151
+ 273 2478
= 4153 1
+ 51 133
+ 51 3060
= 4156 227
refl 4155
law 4158
subst 4157 133 4083 4144 4159
+ 273 227
+ 51 2309
= 4161 4162
+ 634 8
+ 5 3209
= 4164 4165
all 4166
spec 34 127 1711
spec 4167 51 4168
spec 4163 17 4169
subst 4154 4155 4084 4160 4170
= 4081 2309
= 260 1
= 113 2553
spec 15 17 1711
spec 4174 51 4175
= 1 2481
= 2481 1
s 3772
= 2490 193
refl 4179
law 4181
subst 4180 3772 17 3774 4182
addS 17 0
law 4184
subst 4178 4179 168 4183 4185
refl 2186
law 4187
subst 4177 2186 168 4186 4188
subst 4173 2186 4151 4176 4189
refl 4080
law 4191
subst 4172 168 4151 4190 4192
subst 4082 4152 4084 4171 4193
subst 4082 4084 1585 4150 4194
subst 2014 4080 1585 4195 1711
mp 3923 4079 4196
mp 204 3883 4197
mp 2369 1711 4198
intro 4199
gen 4200
mp 3823 3824 4201
intro 4202
dne 4203
intro 4204
gen 4205
intro 4206
gen 4207
mp 3719 3780 4208
intro 4209
gen 4210
gen 4211
mp 1528 3674 4212
intro 4213
spec 198 17 1711
mp 1887 4215 1711
spec 130 1 1711
= 3115 1
spec 2483 1 2484
subst 4218 2553 17 2893 4219
mp 114 4217 4220
intro 4221
mp 132 1711 4222
intro 4223
gen 4224
mp 1037 2431 4225
intro 4226
dne 4227
mp 117 1711 4228
intro 4229
gen 4230
mp 2409 4216 4231
intro 4232
dne 4233
mp 108 1711 4234
intro 4235
spec 97 1 1711
subst 204 0 5 2019 4237
mp 108 1711 4238
intro 4239
mp 1887 4236 4240
intro 4241
dne 4242
intro 4243
intro 4244
gen 4245
gen 4246
gen 4247
mp 1481 4214 4248
intro 4249
+ 273 127
s 4251
+ 4252 1
= 4253 1440
imp 4254 89
all 4255
imp 4256 89
+ 1445 4251
= 17 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4257 4263
imp 4264 89
imp 4265 89
imp 1437 4266
imp 4267 89
imp 4268 89
imp 259 4269
imp 4270 89
imp 4271 89
imp 242 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 681 2789
imp 4281 89
all 4282
imp 4283 89
+ 2794 127
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
imp 4292 89
imp 2786 4293
imp 4294 89
imp 4295 89
imp 259 4296
imp 4297 89
imp 4298 89
imp 242 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 2817 104
imp 4307 4308
s 3362
= 262 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 317
all 4315
all 4316
all 4317
s 956
* 4319 5
s 4320
= 681 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 127
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
imp 4334 89
imp 4318 4335
imp 4336 89
imp 4337 89
imp 259 4338
imp 4339 89
imp 4340 89
imp 242 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
= 784 4321
imp 4350 89
all 4351
imp 4352 89
+ 4326 112
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
imp 4361 89
imp 4318 4362
imp 4363 89
imp 4364 89
imp 259 4365
imp 4366 89
imp 4367 89
imp 242 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 104
imp 4349 4377
all 4378
spec 1264 261 1711
spec 4379 1 4380
spec 4309 18 4381
mp 1468 4382 1711
= 2456 1753
imp 4384 89
all 4385
imp 4386 89
+ 1758 634
= 17 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4387 4393
imp 4394 89
imp 4395 89
imp 1751 4396
imp 4397 89
imp 4398 89
imp 259 4399
imp 4400 89
imp 4401 89
imp 242 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
+ 634 112
s 4411
+ 4412 1
= 4413 2789
imp 4414 89
all 4415
imp 4416 89
+ 2794 4411
= 17 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4417 4423
imp 4424 89
imp 4425 89
imp 2786 4426
imp 4427 89
imp 4428 89
imp 259 4429
imp 4430 89
imp 4431 89
imp 242 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 1822 4440
imp 4410 4441
= 681 3325
imp 4443 89
all 4444
imp 4445 89
+ 3330 127
= 17 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4446 4452
imp 4453 89
imp 4454 89
imp 3323 4455
imp 4456 89
imp 4457 89
imp 259 4458
imp 4459 89
imp 4460 89
imp 242 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
= 784 3372
imp 4470 89
all 4471
imp 4472 89
+ 3377 112
= 17 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 4481 89
imp 3370 4482
imp 4483 89
imp 4484 89
imp 259 4485
imp 4486 89
imp 4487 89
imp 242 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
= 1341 4321
imp 4497 89
all 4498
imp 4499 89
+ 4326 1339
= 17 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
imp 4508 89
imp 4318 4509
imp 4510 89
imp 4511 89
imp 259 4512
imp 4513 89
imp 4514 89
imp 242 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4496 4523
imp 4469 4524
all 4525
spec 1372 112 1711
spec 4526 17 4527
spec 4442 5 4528
mp 1401 4529 1711
mp 1428 4530 1711
mp 4280 4383 4531
intro 4532
intro 4533
intro 4534
gen 4535
gen 4536
gen 4537
gen 4538
mp 1476 4250 4539
intro 4540
= 967 1440
imp 4542 89
all 4543
imp 4544 89
+ 1445 965
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
imp 4553 89
imp 1437 4554
imp 4555 89
imp 4556 89
imp 259 4557
imp 4558 89
imp 4559 89
imp 242 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 1693 4569
imp 4570 89
imp 4571 89
all 4572
= 967 2789
imp 4574 89
all 4575
imp 4576 89
+ 2794 965
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4577 4583
imp 4584 89
imp 4585 89
imp 2786 4586
imp 4587 89
imp 4588 89
imp 259 4589
imp 4590 89
imp 4591 89
imp 242 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 1781 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 1217 4606
spec 1007 17 1711
spec 4607 1 4608
mp 1329 4609 1711
s 4088
+ 4611 1
= 4612 2789
imp 4613 89
all 4614
imp 4615 89
+ 2794 4088
= 17 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4616 4622
imp 4623 89
imp 4624 89
imp 2786 4625
imp 4626 89
imp 4627 89
imp 259 4628
imp 4629 89
imp 4630 89
imp 242 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 3353 104
imp 4469 4640
all 4641
spec 1264 112 1711
spec 4642 1 4643
spec 1875 17 4644
mp 1693 1711 1711
intro 4646
intro 4647
mp 4570 1711 4648
intro 4649
dne 4650
mp 1693 4645 4651
mp 1401 4652 1711
mp 4568 1711 1711
intro 4654
intro 4655
mp 4570 1711 4656
intro 4657
dne 4658
subst 4639 1 17 4653 4659
mp 4280 1711 4660
intro 4661
gen 4662
mp 4573 4610 4663
intro 4664
dne 4665
intro 4666
intro 4667
gen 4668
gen 4669
gen 4670
mp 1373 4541 4671
intro 4672
spec 1336 1 1711
mp 1264 1711 1711
intro 4675
intro 4676
mp 1335 4674 4677
intro 4678
dne 4679
gen 4680
mp 1338 4673 4681
intro 4682
imp 2719 104
imp 3025 4684
all 4685
all 4686
imp 4687 89
imp 1333 4688
imp 4689 89
imp 1336 4690
all 4691
imp 1066 104
imp 1975 4693
all 4694
all 4695
= 681 246
imp 4697 89
all 4698
imp 4699 89
+ 251 127
= 17 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4700 4706
imp 4707 89
imp 4708 89
imp 349 4709
imp 4710 89
imp 4711 89
imp 259 4712
imp 4713 89
imp 4714 89
imp 242 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 1095 104
imp 4723 4724
all 4725
all 4726
imp 4727 89
imp 4696 4728
imp 4729 89
ind 1336
spec 1067 1 1711
mp 1066 4732 1711
subst 1842 1 0 4733 2055
mp 1975 1976 1711
subst 3164 0 1 4734 4735
intro 4736
intro 4737
gen 4738
gen 4739
mp 4696 1711 4740
spec 1097 5 1711
mp 4723 4742 1711
subst 3164 51 1 2984 4743
intro 4744
intro 4745
gen 4746
gen 4747
mp 4727 4741 4748
intro 4749
mp 4730 4731 4750
mp 1333 1711 1711
intro 4752
intro 4753
mp 1335 1711 4754
intro 4755
dne 4756
mp 1333 1711 4757
= 112 8
imp 4759 89
imp 1822 4760
imp 4761 89
imp 4762 89
imp 1873 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4496 1219
imp 4771 89
imp 4772 89
imp 4469 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 1468 4781
spec 1232 17 1711
spec 4782 5 4783
mp 3025 4784 1711
= 112 17
= 262 3559
imp 4787 89
all 4788
imp 4789 89
imp 4790 317
all 4791
all 4792
all 4793
* 1178 5
s 4795
= 681 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 127
= 17 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
imp 4809 89
imp 4794 4810
imp 4811 89
imp 4812 89
imp 259 4813
imp 4814 89
imp 4815 89
imp 242 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
s 3559
= 262 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 317
all 4830
all 4831
all 4832
* 1429 5
s 4834
= 784 4835
imp 4836 89
all 4837
imp 4838 89
* 1 4835
+ 4840 112
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4839 4846
imp 4847 89
imp 4848 89
imp 4833 4849
imp 4850 89
imp 4851 89
imp 259 4852
imp 4853 89
imp 4854 89
imp 242 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
= 127 8
imp 4864 89
imp 4863 4865
imp 4866 89
imp 4867 89
imp 4824 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
= 1374 2789
imp 4876 89
all 4877
imp 4878 89
+ 2794 273
= 17 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
imp 4887 89
imp 2786 4888
imp 4889 89
imp 4890 89
imp 259 4891
imp 4892 89
imp 4893 89
imp 242 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
= 262 3603
imp 4903 89
all 4904
imp 4905 89
imp 4906 317
all 4907
all 4908
all 4909
* 1784 5
s 4911
= 681 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 127
= 17 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
imp 4925 89
imp 4910 4926
imp 4927 89
imp 4928 89
imp 259 4929
imp 4930 89
imp 4931 89
imp 242 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
s 3603
= 262 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 317
all 4946
all 4947
all 4948
* 2778 5
s 4950
= 784 4951
imp 4952 89
all 4953
imp 4954 89
* 1 4951
+ 4956 112
= 17 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4955 4962
imp 4963 89
imp 4964 89
imp 4949 4965
imp 4966 89
imp 4967 89
imp 259 4968
imp 4969 89
imp 4970 89
imp 242 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 1219
imp 4980 89
imp 4981 89
imp 4940 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4376 4990
spec 1232 127 1711
spec 4991 17 4992
mp 4902 4993 1711
= 127 112
= 273 127
= 634 1
+ 112 17
= 1339 1
= 1 273
refl 127
law 5001
subst 5000 127 8 1711 5002
= 2553 18
= 1 127
= 2456 4796
imp 5006 89
all 5007
imp 5008 89
+ 4801 634
= 17 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5009 5015
imp 5016 89
imp 5017 89
imp 4794 5018
imp 5019 89
imp 5020 89
imp 259 5021
imp 5022 89
imp 5023 89
imp 242 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
= 2665 4912
imp 5033 89
all 5034
imp 5035 89
+ 4917 641
= 17 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5036 5042
imp 5043 89
imp 5044 89
imp 4910 5045
imp 5046 89
imp 5047 89
imp 259 5048
imp 5049 89
imp 5050 89
imp 242 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
= 784 4912
imp 5060 89
all 5061
imp 5062 89
+ 4917 112
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 5071 89
imp 4910 5072
imp 5073 89
imp 5074 89
imp 259 5075
imp 5076 89
imp 5077 89
imp 242 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
= 127 1
imp 5086 5087
imp 5059 5088
v n14
= 262 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 317
all 5095
all 5096
all 5097
* 3362 5
s 5099
= 681 5100
imp 5101 89
all 5102
imp 5103 89
* 1 5100
+ 5105 127
= 17 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5104 5111
imp 5112 89
imp 5113 89
imp 5098 5114
imp 5115 89
imp 5116 89
imp 259 5117
imp 5118 89
imp 5119 89
imp 242 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
= 784 5100
imp 5129 89
all 5130
imp 5131 89
+ 5105 112
= 17 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
imp 5140 89
imp 5098 5141
imp 5142 89
imp 5143 89
imp 259 5144
imp 5145 89
imp 5146 89
imp 242 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 104
imp 5128 5156
all 5157
all 5158
s 5090
= 262 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 317
all 5165
all 5166
all 5167
* 4310 5
s 5169
= 681 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 127
= 17 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
imp 5183 89
imp 5168 5184
imp 5185 89
imp 5186 89
imp 259 5187
imp 5188 89
imp 5189 89
imp 242 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
= 784 5170
imp 5199 89
all 5200
imp 5201 89
+ 5175 112
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 5210 89
imp 5168 5211
imp 5212 89
imp 5213 89
imp 259 5214
imp 5215 89
imp 5216 89
imp 242 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 104
imp 5198 5226
all 5227
all 5228
imp 5229 89
imp 5159 5230
mp 5159 1711 1711
intro 5232
intro 5233
mp 5231 1711 5234
intro 5235
dne 5236
spec 5158 112 5237
spec 5089 5 5238
mp 5032 5239 1711
mp 4824 5240 1711
refl 112
law 5242
subst 5005 112 5 5241 5243
= 25 18
= 1374 4835
imp 5246 89
all 5247
imp 5248 89
+ 4840 273
= 17 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 5249 5255
imp 5256 89
imp 5257 89
imp 4833 5258
imp 5259 89
imp 5260 89
imp 259 5261
imp 5262 89
imp 5263 89
imp 242 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
= 2456 4951
imp 5273 89
all 5274
imp 5275 89
+ 4956 634
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
imp 5284 89
imp 4949 5285
imp 5286 89
imp 5287 89
imp 259 5288
imp 5289 89
imp 5290 89
imp 242 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
= 112 1
imp 4979 5300
imp 5299 5301
mp 5229 1711 1711
intro 5303
intro 5304
mp 5231 1711 5305
intro 5306
dne 5307
spec 5228 17 5308
spec 5302 1 5309
mp 5272 5310 1711
mp 4863 5311 1711
subst 2610 17 1 5312 2892
refl 8
law 5314
subst 5245 1 17 5313 5315
subst 5004 5 112 5244 5316
subst 4999 8 127 5003 5317
subst 4997 4998 127 5318 1711
intro 5319
mp 4864 1711 1711
intro 5321
intro 5322
mp 4866 1711 5323
intro 5324
dne 5325
mp 4864 5320 5326
intro 5327
mp 4863 1711 1711
intro 5329
intro 5330
mp 4866 1711 5331
intro 5332
dne 5333
mp 4863 5328 5334
intro 5335
mp 4867 1711 1711
intro 5337
intro 5338
mp 4869 1711 5339
intro 5340
dne 5341
mp 4867 5336 5342
intro 5343
mp 4824 1711 1711
intro 5345
intro 5346
mp 4869 1711 5347
intro 5348
dne 5349
mp 4824 5344 5350
intro 5351
mp 4870 5352 1711
mp 4996 1711 5353
intro 5354
gen 5355
mp 4872 1711 5356
intro 5357
dne 5358
mp 4995 1711 5359
intro 5360
gen 5361
mp 4875 4994 5362
intro 5363
dne 5364
intro 5365
mp 4759 1711 1711
intro 5367
intro 5368
mp 4761 1711 5369
intro 5370
dne 5371
mp 4759 5366 5372
intro 5373
mp 1822 1711 1711
intro 5375
intro 5376
mp 4761 1711 5377
intro 5378
dne 5379
mp 1822 5374 5380
intro 5381
mp 4762 1711 1711
intro 5383
intro 5384
mp 4764 1711 5385
intro 5386
dne 5387
mp 4762 5382 5388
intro 5389
mp 1873 1711 1711
intro 5391
intro 5392
mp 4764 1711 5393
intro 5394
dne 5395
mp 1873 5390 5396
intro 5397
mp 4765 5398 1711
mp 4786 1711 5399
intro 5400
gen 5401
mp 4767 1711 5402
intro 5403
dne 5404
mp 37 1711 5405
intro 5406
gen 5407
mp 4770 4785 5408
intro 5409
dne 5410
intro 5411
intro 5412
gen 5413
gen 5414
mp 4687 4758 5415
intro 5416
intro 5417
gen 5418
mp 4692 4751 5419
mp 1337 4683 5420
intro 5421
imp 4770 89
imp 4496 4865
imp 5424 89
imp 5425 89
imp 4469 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
* 682 17
s 5435
= 7 5436
imp 5437 89
all 5438
imp 5439 89
* 1 5436
+ 5441 5
= 112 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5440 5447
imp 5448 89
imp 5449 89
all 5450
= 273 399
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 388 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
all 5461
spec 416 5 1711
spec 5462 1 5463
spec 414 112 5464
= 273 8
imp 5466 89
imp 4863 5467
imp 5468 89
imp 5469 89
imp 4824 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
* 1187 112
s 5479
= 7 5480
imp 5481 89
all 5482
imp 5483 89
* 1 5480
+ 5485 5
= 127 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5484 5491
imp 5492 89
imp 5493 89
all 5494
imp 866 89
all 5496
imp 5497 89
= 634 399
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 388 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
all 5508
spec 416 17 1711
spec 5509 5 5510
spec 5498 680 5511
= 634 8
imp 5513 89
imp 4979 5514
imp 5515 89
imp 5516 89
imp 4940 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
= 1374 4796
imp 5526 89
all 5527
imp 5528 89
+ 4801 273
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5537 89
imp 4794 5538
imp 5539 89
imp 5540 89
imp 259 5541
imp 5542 89
imp 5543 89
imp 242 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
= 273 25
imp 5553 89
imp 4863 5554
imp 5555 89
imp 5556 89
imp 5552 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
spec 5523 5 1711
spec 5560 1 1711
= 273 235
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 233 5569
imp 5570 89
= 273 252
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 250 5576
imp 5577 89
= 809 275
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 272 5583
imp 5584 89
= 809 290
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 288 5590
imp 5591 89
= 809 308
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 306 5597
imp 5598 89
imp 5592 5599
imp 5585 5600
imp 1747 5601
all 5602
all 5603
all 5604
= 273 1759
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 1757 5610
imp 5611 89
imp 5612 89
imp 5605 5613
imp 5614 89
imp 5615 89
imp 5578 5616
imp 5617 89
imp 5618 89
imp 5571 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
spec 4467 112 1711
* 51 112
s 5626
= 227 5627
imp 5628 89
all 5629
imp 5630 89
* 1 5627
+ 5632 0
= 127 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5631 5638
imp 5639 89
* 243 112
s 5641
= 244 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 51
= 127 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
* 260 634
s 5656
= 169 5657
imp 5658 89
all 5659
imp 5660 89
* 1 5657
+ 5662 17
= 641 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5661 5668
imp 5669 89
* 261 634
s 5671
= 7 5672
imp 5673 89
all 5674
imp 5675 89
* 1 5672
+ 5677 5
= 641 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5676 5683
imp 5684 89
* 300 634
s 5686
= 299 5687
imp 5688 89
all 5689
imp 5690 89
* 1 5687
+ 5692 18
= 641 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 5691 5698
imp 5699 89
imp 5685 5700
imp 5670 5701
imp 1142 5702
all 5703
all 5704
all 5705
* 1147 112
s 5707
= 169 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 17
= 127 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 89
imp 5706 5722
imp 5723 89
imp 5724 89
imp 5655 5725
imp 5726 89
imp 5727 89
imp 5640 5728
imp 5729 89
spec 5622 17 1711
mp 5640 1711 1711
mp 5655 1711 1711
+ 886 1
= 5734 2778
imp 5735 89
all 5736
imp 5737 89
* 680 641
s 5739
= 784 5740
imp 5741 89
all 5742
imp 5743 89
* 1 5740
+ 5745 112
= 809 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 5744 5751
imp 5752 89
* 886 641
s 5754
= 7 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 5
= 809 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
+ 3092 1
* 1108 641
s 5770
= 5769 5771
imp 5772 89
all 5773
imp 5774 89
* 1 5771
+ 5776 135
= 809 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5775 5782
imp 5783 89
imp 5768 5784
imp 5753 5785
imp 5738 5786
+ 968 1
= 5788 4310
imp 5789 89
all 5790
imp 5791 89
* 682 809
s 5793
= 169 5794
imp 5795 89
all 5796
imp 5797 89
* 1 5794
+ 5799 17
= 842 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
* 968 809
s 5808
= 7 5809
imp 5810 89
all 5811
imp 5812 89
* 1 5809
+ 5814 5
= 842 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
* 969 809
s 5823
= 299 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 18
= 842 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 5822 5837
imp 5807 5838
imp 5792 5839
all 5840
s 4825
= 262 5842
imp 5843 89
all 5844
imp 5845 89
* 260 842
s 5847
= 169 5848
imp 5849 89
all 5850
imp 5851 89
* 1 5848
+ 5853 17
= 1743 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5852 5859
imp 5860 89
* 261 842
s 5862
= 7 5863
imp 5864 89
all 5865
imp 5866 89
* 1 5863
+ 5868 5
= 1743 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5867 5874
imp 5875 89
* 300 842
s 5877
= 299 5878
imp 5879 89
all 5880
imp 5881 89
* 1 5878
+ 5883 18
= 1743 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5882 5889
imp 5890 89
imp 5876 5891
imp 5861 5892
imp 5846 5893
all 5894
all 5895
spec 5896 17 1711
spec 5841 5 5897
spec 5787 1 5898
+ 842 1
= 5900 1429
imp 5901 89
all 5902
imp 5903 89
= 5734 1743
imp 5905 89
all 5906
imp 5907 89
+ 1743 1
= 5909 5
imp 5910 89
all 5911
imp 5912 89
= 5734 5
imp 5914 89
all 5915
imp 5916 89
imp 5913 5917
imp 5908 5918
= 5788 17
imp 5920 89
all 5921
imp 5922 89
= 5788 5
imp 5924 89
all 5925
imp 5926 89
imp 108 5927
imp 5923 5928
all 5929
s 168
spec 125 5931 1711
spec 5930 809 5932
spec 5919 956 5933
mp 1142 5934 1711
+ 1178 1
= 5936 1429
imp 5937 89
all 5938
imp 5939 89
= 5900 1178
imp 5941 89
all 5942
imp 5943 89
= 5909 1784
imp 5945 89
all 5946
imp 5947 89
+ 1784 1
= 5949 5
imp 5950 89
all 5951
imp 5952 89
imp 5953 5913
imp 5948 5954
+ 3315 1
= 5956 17
imp 5957 89
all 5958
imp 5959 89
= 5956 5
imp 5961 89
all 5962
imp 5963 89
imp 108 5964
imp 5960 5965
all 5966
spec 125 809 1711
spec 5967 955 5968
spec 5955 956 5969
spec 102 809 1711
mp 5944 5970 5971
= 5936 1178
imp 5973 89
all 5974
imp 5975 89
= 5949 1784
imp 5977 89
all 5978
imp 5979 89
imp 5953 5953
imp 5980 5981
+ 3362 1
= 5983 17
imp 5984 89
all 5985
imp 5986 89
= 5983 5
imp 5988 89
all 5989
imp 5990 89
imp 108 5991
imp 5987 5992
all 5993
spec 125 955 1711
spec 5994 955 5995
spec 5982 956 5996
spec 92 955 1711
mp 5976 5997 5998
spec 102 955 1711
mp 5940 5999 6000
mp 5940 5972 6001
mp 5904 5935 6002
mp 1433 5899 6003
mp 5670 6004 1711
mp 5685 6005 1711
intro 6006
intro 6007
intro 6008
gen 6009
gen 6010
gen 6011
mp 5706 1711 6012
mp 5721 6013 1711
intro 6014
mp 5724 5733 6015
intro 6016
mp 5727 5732 6017
intro 6018
mp 5730 5731 6019
intro 6020
mp 5624 5625 6021
intro 6022
mp 4469 1711 6023
imp 1788 5601
all 6025
all 6026
all 6027
= 169 1794
imp 6029 89
all 6030
imp 6031 89
+ 1799 17
= 273 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6032 6038
imp 6039 89
imp 6040 89
imp 6028 6041
imp 6042 89
imp 6043 89
imp 5578 6044
imp 6045 89
imp 6046 89
imp 5571 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
spec 4494 112 1711
imp 1182 5702
all 6054
all 6055
all 6056
imp 6057 5494
imp 6058 89
imp 6059 89
imp 5655 6060
imp 6061 89
imp 6062 89
imp 5640 6063
imp 6064 89
spec 6050 17 1711
= 5734 1784
imp 6067 89
all 6068
imp 6069 89
imp 5953 5917
imp 6070 6071
spec 5930 955 5932
spec 6072 956 6073
mp 1182 6074 1711
mp 5940 6075 6000
mp 1433 5899 6076
mp 5670 6077 1711
mp 5685 6078 1711
intro 6079
intro 6080
intro 6081
gen 6082
gen 6083
gen 6084
mp 6057 1711 6085
mp 5493 6086 1711
intro 6087
mp 6059 5733 6088
intro 6089
mp 6062 5732 6090
intro 6091
mp 6065 6066 6092
intro 6093
mp 6052 6053 6094
intro 6095
mp 4496 1711 6096
* 1438 112
s 6098
= 299 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 18
= 127 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
= 1374 6099
imp 6113 89
all 6114
imp 6115 89
+ 6104 273
= 127 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6116 6122
imp 6123 89
* 2787 127
s 6125
= 2456 6126
imp 6127 89
all 6128
imp 6129 89
* 1 6126
+ 6131 634
= 273 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6130 6137
imp 6138 89
= 7 6126
imp 6140 89
all 6141
imp 6142 89
+ 6131 5
= 273 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6143 6149
imp 6150 89
= 273 1
imp 6151 6152
imp 6139 6153
* 4319 273
s 6155
= 169 6156
imp 6157 89
all 6158
imp 6159 89
* 1 6156
+ 6161 17
= 634 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6160 6167
imp 6168 89
= 7 6156
imp 6170 89
all 6171
imp 6172 89
+ 6161 5
= 634 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6173 6179
imp 6180 89
imp 6181 104
imp 6169 6182
all 6183
= 7 5657
imp 6185 89
all 6186
imp 6187 89
+ 5662 5
= 641 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6188 6194
imp 6195 89
imp 6196 104
imp 5670 6197
all 6198
all 6199
= 809 736
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 735 6205
imp 6206 89
imp 6207 104
imp 5585 6208
all 6209
all 6210
all 6211
spec 749 112 1711
spec 6212 17 6213
spec 6200 968 6214
spec 6184 127 6215
spec 6154 8 6216
mp 6124 6217 1711
+ 1187 1
= 6219 1187
imp 6220 89
all 6221
imp 6222 89
+ 1099 1
= 6224 1099
imp 6225 89
all 6226
imp 6227 89
* 877 127
s 6229
= 784 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 112
= 273 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
* 1099 127
s 6244
= 7 6245
imp 6246 89
all 6247
imp 6248 89
* 1 6245
+ 6250 5
= 273 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
= 5769 6126
imp 6259 89
all 6260
imp 6261 89
+ 6131 135
= 273 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
imp 6258 6270
imp 6243 6271
imp 6228 6272
+ 956 1
= 6274 956
imp 6275 89
all 6276
imp 6277 89
* 955 273
s 6279
= 169 6280
imp 6281 89
all 6282
imp 6283 89
* 1 6280
+ 6285 17
= 634 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6284 6291
imp 6292 89
* 956 273
s 6294
= 7 6295
imp 6296 89
all 6297
imp 6298 89
* 1 6295
+ 6300 5
= 634 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6299 6306
imp 6307 89
= 299 6156
imp 6309 89
all 6310
imp 6311 89
+ 6161 18
= 634 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6312 6318
imp 6319 89
imp 6308 6320
imp 6293 6321
imp 6278 6322
all 6323
imp 1433 5702
all 6325
all 6326
spec 6327 273 1711
spec 6324 5 6328
spec 6273 1 6329
spec 92 968 1711
mp 6223 6330 6331
mp 5721 6332 1711
mp 5493 6333 1711
mp 6112 6218 6334
mp 4864 6097 6335
intro 6336
mp 5425 6024 6337
intro 6338
mp 5428 5564 6339
intro 6340
mp 5562 5563 6341
intro 6342
mp 5525 1711 6343
intro 6344
gen 6345
mp 5495 5512 6346
intro 6347
dne 6348
mp 5478 1711 6349
intro 6350
gen 6351
mp 5451 5465 6352
intro 6353
dne 6354
intro 6355
mp 1123 1711 1711
intro 6357
intro 6358
mp 1125 1711 6359
intro 6360
dne 6361
mp 1123 6356 6362
intro 6363
mp 1107 1711 1711
intro 6365
intro 6366
mp 1125 1711 6367
intro 6368
dne 6369
mp 1107 6364 6370
intro 6371
mp 1126 1711 1711
intro 6373
intro 6374
mp 1128 1711 6375
intro 6376
dne 6377
mp 1126 6372 6378
intro 6379
mp 259 1711 1711
intro 6381
intro 6382
mp 1128 1711 6383
intro 6384
dne 6385
mp 259 6380 6386
intro 6387
mp 1129 1711 1711
intro 6389
intro 6390
mp 1131 1711 6391
intro 6392
dne 6393
mp 1129 6388 6394
intro 6395
mp 242 1711 1711
intro 6397
intro 6398
mp 1131 1711 6399
intro 6400
dne 6401
mp 242 6396 6402
intro 6403
mp 1132 6404 1711
mp 5434 1711 6405
intro 6406
gen 6407
mp 1134 1711 6408
intro 6409
dne 6410
mp 5423 1711 6411
intro 6412
gen 6413
mp 1137 1711 6414
intro 6415
dne 6416
intro 6417
gen 6418
gen 6419
mp 1233 5422 6420
intro 6421
* 243 17
s 6423
= 681 6424
imp 6425 89
all 6426
imp 6427 89
* 1 6424
+ 6429 127
= 112 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
= 7 6424
imp 6438 89
all 6439
imp 6440 89
+ 6429 5
= 112 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6441 6447
imp 6448 89
imp 6449 5300
imp 6437 6450
= 169 5642
imp 6452 89
all 6453
imp 6454 89
+ 5647 17
= 127 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6455 6461
imp 6462 89
= 7 5642
imp 6464 89
all 6465
imp 6466 89
+ 5647 5
= 127 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 6475 104
imp 6463 6476
all 6477
= 634 275
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 272 6483
imp 6484 89
= 634 736
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 735 6490
imp 6491 89
imp 6492 104
imp 6485 6493
all 6494
all 6495
all 6496
spec 749 5 1711
spec 6497 1 6498
spec 747 51 6499
spec 6478 17 6500
spec 6451 51 6501
mp 1080 6502 1711
mp 259 6503 1711
intro 6504
mp 1080 1711 1711
intro 6506
intro 6507
mp 1082 1711 6508
intro 6509
dne 6510
mp 1080 6505 6511
intro 6512
mp 349 1711 1711
intro 6514
intro 6515
mp 1082 1711 6516
intro 6517
dne 6518
mp 349 6513 6519
intro 6520
mp 1083 1711 1711
intro 6522
intro 6523
mp 1085 1711 6524
intro 6525
dne 6526
mp 1083 6521 6527
intro 6528
mp 1085 1711 6383
intro 6530
dne 6531
mp 259 6529 6532
intro 6533
mp 1086 1711 1711
intro 6535
intro 6536
mp 1088 1711 6537
intro 6538
dne 6539
mp 1086 6534 6540
intro 6541
mp 1088 1711 6399
intro 6543
dne 6544
mp 242 6542 6545
intro 6546
mp 1089 6547 1711
mp 1739 1711 6548
intro 6549
gen 6550
mp 1091 1711 6551
intro 6552
dne 6553
mp 1655 1711 6554
intro 6555
gen 6556
mp 1094 1711 6557
intro 6558
dne 6559
intro 6560
gen 6561
mp 1098 6422 6562
intro 6563
= 5 0
* 51 17
s 6566
= 681 6567
imp 6568 89
all 6569
imp 6570 89
* 1 6567
+ 6572 127
= 112 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6571 6578
imp 6579 89
= 7 6567
imp 6581 89
all 6582
imp 6583 89
+ 6572 5
= 112 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6584 6590
imp 6591 89
imp 6592 5300
imp 6580 6593
= 169 5627
imp 6595 89
all 6596
imp 6597 89
+ 5632 17
= 127 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
= 7 5627
imp 6607 89
all 6608
imp 6609 89
+ 5632 5
= 127 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 6618 104
imp 6606 6619
all 6620
spec 747 0 6499
spec 6621 17 6622
spec 6594 0 6623
mp 1051 6624 1711
mp 242 6625 1711
intro 6626
mp 1051 1711 1711
intro 6628
intro 6629
mp 1053 1711 6630
intro 6631
dne 6632
mp 1051 6627 6633
intro 6634
mp 321 1711 1711
intro 6636
intro 6637
mp 1053 1711 6638
intro 6639
dne 6640
mp 321 6635 6641
intro 6642
mp 1054 1711 1711
intro 6644
intro 6645
mp 1056 1711 6646
intro 6647
dne 6648
mp 1054 6643 6649
intro 6650
mp 1056 1711 6383
intro 6652
dne 6653
mp 259 6651 6654
intro 6655
mp 1057 1711 1711
intro 6657
intro 6658
mp 1059 1711 6659
intro 6660
dne 6661
mp 1057 6656 6662
intro 6663
mp 1059 1711 6399
intro 6665
dne 6666
mp 242 6664 6667
intro 6668
mp 1060 6669 1711
mp 1886 1711 6670
intro 6671
gen 6672
mp 1062 1711 6673
intro 6674
dne 6675
mp 6565 1711 6676
intro 6677
gen 6678
mp 1065 1711 6679
intro 6680
dne 6681
intro 6682
gen 6683
mp 1068 6564 6684
intro 6685
imp 1038 1011
all 6687
imp 1066 89
all 6689
imp 6690 89
ind 1038
spec 6689 0 1711
mp 336 6693 1711
intro 6694
mp 6691 6692 6695
spec 1011 1 1711
intro 6697
gen 6698
mp 6688 6696 6699
mp 1039 6686 6700
intro 6701
imp 1138 89
all 6703
imp 6704 89
imp 1011 6705
all 6706
imp 1095 89
all 6708
imp 6709 89
ind 1011
spec 6708 51 1711
mp 364 6712 1711
intro 6713
mp 6710 6711 6714
imp 2719 89
all 6716
imp 6717 89
imp 4573 89
imp 1329 6719
spec 1007 5 1711
spec 6720 1 6721
mp 916 6722 1711
imp 1468 89
all 6724
imp 6725 89
spec 6724 13 1711
mp 999 1711 1711
intro 6728
intro 6729
mp 1001 1711 6730
intro 6731
dne 6732
mp 999 6727 6733
intro 6734
mp 6726 1711 6735
intro 6736
gen 6737
mp 1004 6723 6738
intro 6739
dne 6740
mp 6718 1711 6741
intro 6742
gen 6743
mp 1010 1711 6744
intro 6745
dne 6746
intro 6747
gen 6748
mp 6707 6715 6749
mp 1012 6702 6750
intro 6751
= 4612 1440
imp 6753 89
all 6754
imp 6755 89
+ 1445 4088
= 17 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6756 6762
imp 6763 89
imp 6764 89
imp 1437 6765
imp 6766 89
imp 6767 89
imp 259 6768
imp 6769 89
imp 6770 89
imp 242 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 1693 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
+ 112 634
s 6786
+ 6787 1
= 6788 2789
imp 6789 89
all 6790
imp 6791 89
+ 2794 6786
= 17 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6792 6798
imp 6799 89
imp 6800 89
imp 2786 6801
imp 6802 89
imp 6803 89
imp 259 6804
imp 6805 89
imp 6806 89
imp 242 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 1781 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
+ 112 641
s 6822
+ 6823 1
= 6824 4321
imp 6825 89
all 6826
imp 6827 89
+ 4326 6822
= 17 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6828 6834
imp 6835 89
imp 6836 89
imp 4318 6837
imp 6838 89
imp 6839 89
imp 259 6840
imp 6841 89
imp 6842 89
imp 242 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 3353 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
spec 6855 1 1711
= 127 235
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 233 6863
imp 6864 89
= 127 252
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 250 6870
imp 6871 89
= 641 275
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 272 6877
imp 6878 89
= 641 290
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 288 6884
imp 6885 89
= 641 308
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 306 6891
imp 6892 89
imp 6886 6893
imp 6879 6894
imp 1142 6895
all 6896
all 6897
all 6898
= 169 1149
imp 6900 89
all 6901
imp 6902 89
+ 1154 17
= 127 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
imp 6911 89
imp 6899 6912
imp 6913 89
imp 6914 89
imp 6872 6915
imp 6916 89
imp 6917 89
imp 6865 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
spec 1779 17 1711
= 227 6567
imp 6925 89
all 6926
imp 6927 89
+ 6572 0
= 112 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6928 6934
imp 6935 89
= 244 6424
imp 6937 89
all 6938
imp 6939 89
+ 6429 51
= 112 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
= 169 521
imp 6949 89
all 6950
imp 6951 89
* 1 521
+ 6953 17
= 634 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
* 261 273
s 6962
= 7 6963
imp 6964 89
all 6965
imp 6966 89
* 1 6963
+ 6968 5
= 634 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6967 6974
imp 6975 89
* 300 273
s 6977
= 299 6978
imp 6979 89
all 6980
imp 6981 89
* 1 6978
+ 6983 18
= 634 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
imp 6976 6991
imp 6961 6992
imp 920 6993
all 6994
all 6995
all 6996
imp 6997 5450
imp 6998 89
imp 6999 89
imp 6948 7000
imp 7001 89
imp 7002 89
imp 6936 7003
imp 7004 89
spec 6921 5 1711
mp 6936 1711 1711
mp 6948 1711 1711
= 5734 1178
imp 7009 89
all 7010
imp 7011 89
* 680 634
s 7013
= 784 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 112
= 641 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
* 886 634
s 7028
= 7 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 5
= 641 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
* 1108 634
s 7043
= 5769 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 135
= 641 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
imp 7042 7057
imp 7027 7058
imp 7012 7059
= 5788 1784
imp 7061 89
all 7062
imp 7063 89
* 682 641
s 7065
= 169 7066
imp 7067 89
all 7068
imp 7069 89
* 1 7066
+ 7071 17
= 809 7072
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 7070 7077
imp 7078 89
* 968 641
s 7080
= 7 7081
imp 7082 89
all 7083
imp 7084 89
* 1 7081
+ 7086 5
= 809 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7085 7092
imp 7093 89
* 969 641
s 7095
= 299 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 18
= 809 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
imp 7094 7109
imp 7079 7110
imp 7064 7111
all 7112
* 260 809
s 7114
= 169 7115
imp 7116 89
all 7117
imp 7118 89
* 1 7115
+ 7120 17
= 842 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7119 7126
imp 7127 89
* 261 809
s 7129
= 7 7130
imp 7131 89
all 7132
imp 7133 89
* 1 7130
+ 7135 5
= 842 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7134 7141
imp 7142 89
* 300 809
s 7144
= 299 7145
imp 7146 89
all 7147
imp 7148 89
* 1 7145
+ 7150 18
= 842 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
imp 7143 7158
imp 7128 7159
imp 3366 7160
all 7161
all 7162
spec 7163 17 1711
spec 7113 5 7164
spec 7060 1 7165
+ 809 1
= 7167 955
imp 7168 89
all 7169
imp 7170 89
= 5734 842
imp 7172 89
all 7173
imp 7174 89
= 5900 5
imp 7176 89
all 7177
imp 7178 89
imp 7179 5917
imp 7175 7180
spec 5930 641 5932
spec 7181 877 7182
mp 920 7183 1711
spec 102 641 1711
mp 7171 7184 7185
mp 1268 7166 7186
mp 6961 7187 1711
mp 6976 7188 1711
intro 7189
intro 7190
intro 7191
gen 7192
gen 7193
gen 7194
mp 6997 1711 7195
mp 5449 7196 1711
intro 7197
mp 6999 7008 7198
intro 7199
mp 7002 7007 7200
intro 7201
mp 7005 7006 7202
intro 7203
mp 6923 6924 7204
intro 7205
mp 1781 1711 7206
= 169 1429
imp 7208 89
all 7209
imp 7210 89
imp 650 406
imp 7211 7212
all 7213
all 7214
imp 7215 89
imp 6800 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
= 169 2778
imp 7224 89
all 7225
imp 7226 89
imp 7227 819
all 7228
all 7229
imp 7230 89
imp 4361 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 851 406
imp 802 7240
all 7241
all 7242
imp 7243 89
imp 798 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
all 7252
= 1743 811
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 808 7258
imp 7259 89
imp 7260 406
imp 802 7261
all 7262
all 7263
imp 7264 89
imp 798 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
all 7273
all 7274
spec 834 17 1711
spec 7275 5 7276
spec 7253 886 7277
spec 7239 2553 7278
+ 127 641
s 7280
+ 7281 1
= 7282 4321
imp 7283 89
all 7284
imp 7285 89
+ 4326 7280
= 17 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 7294 89
imp 4318 7295
imp 7296 89
imp 7297 89
imp 259 7298
imp 7299 89
imp 7300 89
imp 242 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 5846 317
all 7310
all 7311
all 7312
+ 273 809
s 7314
+ 7315 1
s 1429
* 7317 5
s 7318
= 7316 7319
imp 7320 89
all 7321
imp 7322 89
* 1 7319
+ 7324 7314
= 17 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7323 7330
imp 7331 89
imp 7332 89
imp 7313 7333
imp 7334 89
imp 7335 89
imp 259 7336
imp 7337 89
imp 7338 89
imp 242 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
= 112 235
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 233 7352
imp 7353 89
= 112 252
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 250 7359
imp 7360 89
= 634 290
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 288 7366
imp 7367 89
= 634 308
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 306 7373
imp 7374 89
imp 7368 7375
imp 6485 7376
imp 4314 7377
all 7378
all 7379
all 7380
= 112 7287
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7286 7386
imp 7387 89
imp 7388 89
imp 7381 7389
imp 7390 89
imp 7391 89
imp 7361 7392
imp 7393 89
imp 7394 89
imp 7354 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
spec 7345 5 1711
spec 7398 1 1711
* 51 127
s 7403
= 227 7404
imp 7405 89
all 7406
imp 7407 89
* 1 7404
+ 7409 0
= 273 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7408 7415
imp 7416 89
= 227 1099
imp 7418 89
all 7419
imp 7420 89
= 227 956
imp 7422 89
all 7423
imp 7424 89
* 51 273
s 7426
= 7 7427
imp 7428 89
all 7429
imp 7430 89
* 1 7427
+ 7432 5
= 634 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7431 7438
imp 7439 89
imp 7440 6592
imp 7425 7441
spec 7214 0 1711
spec 7442 0 7443
spec 340 1147 1711
mp 7421 7444 7445
mp 7417 7446 1711
mp 242 1711 7447
* 243 127
s 7449
= 244 7450
imp 7451 89
all 7452
imp 7453 89
* 1 7450
+ 7455 51
= 273 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7454 7461
imp 7462 89
= 244 1099
imp 7464 89
all 7465
imp 7466 89
= 244 956
imp 7468 89
all 7469
imp 7470 89
* 243 273
s 7472
= 7 7473
imp 7474 89
all 7475
imp 7476 89
* 1 7473
+ 7478 5
= 634 7479
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 7477 7484
imp 7485 89
imp 7486 6449
imp 7471 7487
spec 7214 51 1711
spec 7488 51 7489
= 227 877
imp 7491 89
all 7492
imp 7493 89
imp 425 2593
spec 175 51 1711
spec 7495 1147 7496
spec 340 634 1711
mp 7494 7497 7498
mp 7467 7490 7499
mp 7463 7500 1711
mp 259 1711 7501
= 17 842
imp 7503 89
* 300 641
s 7505
= 299 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 18
= 809 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
+ 300 1
= 7520 2778
imp 7521 89
all 7522
imp 7523 89
+ 1108 1
= 7525 4310
imp 7526 89
all 7527
imp 7528 89
* 1108 809
s 7530
= 7 7531
imp 7532 89
all 7533
imp 7534 89
* 1 7531
+ 7536 5
= 842 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7535 7542
imp 7543 89
* 1108 273
s 7545
= 7 7546
imp 7547 89
all 7548
imp 7549 89
* 1 7546
+ 7551 5
= 634 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7550 7557
imp 7558 89
imp 7544 7559
imp 7529 7560
= 169 5842
imp 7562 89
all 7563
imp 7564 89
* 168 842
s 7566
= 7 7567
imp 7568 89
all 7569
imp 7570 89
* 1 7567
+ 7572 5
= 1743 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7571 7578
imp 7579 89
imp 7580 650
imp 7565 7581
all 7582
spec 7583 5931 1711
spec 7561 8 7584
= 7525 6
imp 7586 89
all 7587
imp 7588 89
imp 5917 7589
spec 175 5931 1711
spec 7590 1178 7591
mp 1788 7592 1711
mp 7524 7585 7593
* 261 641
s 7595
= 7 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 5
= 809 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
* 260 641
s 7610
= 169 7611
imp 7612 89
all 7613
imp 7614 89
* 1 7611
+ 7616 17
= 809 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
= 5734 3362
imp 7625 89
all 7626
imp 7627 89
* 680 809
s 7629
= 784 7630
imp 7631 89
all 7632
imp 7633 89
* 1 7630
+ 7635 112
= 842 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
* 886 809
s 7644
= 7 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 5
= 842 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
= 5769 7531
imp 7659 89
all 7660
imp 7661 89
+ 7536 135
= 842 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7662 7668
imp 7669 89
imp 7658 7670
imp 7643 7671
imp 7628 7672
= 5788 4825
imp 7674 89
all 7675
imp 7676 89
* 682 842
s 7678
= 169 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 17
= 1743 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
* 968 842
s 7693
= 7 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 5
= 1743 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
* 969 842
s 7708
= 299 7709
imp 7710 89
all 7711
imp 7712 89
* 1 7709
+ 7714 18
= 1743 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7713 7720
imp 7721 89
imp 7707 7722
imp 7692 7723
imp 7677 7724
all 7725
* 260 1743
s 7727
= 169 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 17
= 3315 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7732 7739
imp 7740 89
* 261 1743
s 7742
= 7 7743
imp 7744 89
all 7745
imp 7746 89
* 1 7743
+ 7748 5
= 3315 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7747 7754
imp 7755 89
* 300 1743
s 7757
= 299 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 18
= 3315 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
imp 7756 7771
imp 7741 7772
imp 4945 7773
all 7774
all 7775
spec 7776 17 1711
spec 7726 5 7777
spec 7673 1 7778
mp 1788 7779 1711
= 784 2778
imp 7781 89
all 7782
imp 7783 89
all 7583
s 4941
= 169 7786
imp 7787 89
all 7788
imp 7789 89
* 168 1743
s 7791
= 7 7792
imp 7793 89
all 7794
imp 7795 89
* 1 7792
+ 7797 5
= 3315 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7796 7803
imp 7804 89
imp 7805 818
imp 7790 7806
all 7807
all 7808
= 681 4310
imp 7810 89
all 7811
imp 7812 89
* 680 273
s 7814
= 7 7815
imp 7816 89
all 7817
imp 7818 89
* 1 7815
+ 7820 5
= 634 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7819 7826
imp 7827 89
= 7 7630
imp 7829 89
all 7830
imp 7831 89
+ 7635 5
= 842 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7832 7838
imp 7839 89
imp 7828 7840
imp 7813 7841
imp 7809 7842
s 5160
= 169 7844
imp 7845 89
all 7846
imp 7847 89
* 168 3315
s 7849
= 7 7850
imp 7851 89
all 7852
imp 7853 89
* 1 7850
+ 7855 5
= 3559 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7854 7861
imp 7862 89
imp 7863 851
imp 7848 7864
all 7865
all 7866
imp 650 7580
imp 7565 7868
imp 7867 7869
all 7870
* 168 3559
s 7872
= 7 7873
imp 7874 89
all 7875
imp 7876 89
* 1 7873
+ 7878 5
= 3603 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7877 7884
imp 7885 89
imp 7886 7580
imp 633 7887
all 7888
all 7889
imp 818 7805
imp 859 7891
imp 7890 7892
all 7893
all 7894
* 168 3603
s 7896
= 7 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 5
= 5090 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
= 3315 643
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 640 7915
imp 7916 89
imp 7910 7917
imp 633 7918
all 7919
all 7920
= 842 762
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 760 7926
imp 7927 89
imp 7928 7863
imp 859 7929
imp 7921 7930
all 7931
all 7932
all 7933
* 168 5090
s 7935
= 7 7936
imp 7937 89
all 7938
imp 7939 89
v n15
* 1 7936
+ 7942 5
= 7941 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7940 7948
imp 7949 89
imp 7950 650
imp 633 7951
all 7952
all 7953
imp 866 7886
imp 859 7955
imp 7954 7956
all 7957
all 7958
all 7959
all 7960
v n16
= 7962 844
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 841 7967
imp 7968 89
imp 7969 650
imp 633 7970
all 7971
all 7972
= 5090 643
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 640 7978
imp 7979 89
imp 866 7980
imp 859 7981
imp 7973 7982
all 7983
all 7984
all 7985
all 7986
all 7987
spec 875 641 1711
spec 7988 634 7989
spec 7961 127 7990
spec 7934 112 7991
spec 7895 1429 7992
spec 7871 17 7993
spec 7843 5 7994
mp 7785 7995 1711
= 784 261
imp 7997 89
all 7998
imp 7999 89
= 681 886
imp 8001 89
all 8002
imp 8003 89
imp 5917 1556
imp 8004 8005
= 1374 17
imp 8007 89
all 8008
imp 8009 89
imp 108 1545
imp 8010 8011
all 8012
spec 125 168 1711
spec 8013 5931 8014
spec 8006 1429 8015
spec 102 168 1711
mp 8000 8016 8017
mp 2782 8018 1711
mp 7784 7996 8019
mp 282 8020 1711
mp 7624 7780 8021
= 5734 4310
imp 8023 89
all 8024
imp 8025 89
* 886 273
s 8027
= 7 8028
imp 8029 89
all 8030
imp 8031 89
* 1 8028
+ 8033 5
= 634 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
imp 8041 7658
imp 8026 8042
imp 7809 8043
spec 7871 168 7993
spec 8044 1 8045
mp 7785 8046 1711
mp 2782 8047 1711
mp 297 8048 1711
mp 7609 8022 8049
mp 7519 7594 8050
intro 8051
= 784 1743
imp 8053 89
all 8054
imp 8055 89
= 5734 6
imp 8057 89
all 8058
imp 8059 89
imp 1556 8060
spec 175 168 1711
spec 8061 842 8062
= 113 1743
imp 8064 89
all 8065
imp 8066 89
imp 5300 89
imp 8068 1556
imp 754 8069
spec 210 17 1711
spec 8070 842 8071
= 784 1784
imp 8073 89
all 8074
imp 8075 89
= 681 6
imp 8077 89
all 8078
imp 8079 89
imp 8080 754
spec 448 17 1711
spec 8081 842 8082
imp 8060 1556
spec 448 168 1711
spec 8084 1178 8085
mp 2782 8086 1711
mp 8076 8083 8087
mp 8067 8072 8088
mp 7504 8089 1711
mp 8056 8063 8090
mp 1788 8052 8091
mp 315 1711 8092
intro 8093
s 4998
+ 8095 1
s 2884
* 8097 273
s 8098
= 8096 8099
imp 8100 89
all 8101
imp 8102 89
* 1 8099
+ 8104 4998
= 634 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8103 8110
imp 8111 89
subst 2610 17 842 1711 2892
+ 5 17
s 8114
+ 8115 1
s 4310
* 8117 273
s 8118
= 8116 8119
imp 8120 89
all 8121
imp 8122 89
* 1 8119
+ 8124 8114
= 634 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8123 8130
imp 8131 89
* 1784 127
s 8133
= 169 8134
imp 8135 89
all 8136
imp 8137 89
* 1 8134
+ 8139 17
= 273 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8138 8145
imp 8146 89
= 2456 8134
imp 8148 89
all 8149
imp 8150 89
+ 8139 634
= 273 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8151 8157
imp 8158 89
* 3362 273
s 8160
= 2665 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 641
= 634 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
= 7 8161
imp 8175 89
all 8176
imp 8177 89
+ 8166 5
= 634 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8178 8184
imp 8185 89
imp 8186 4997
imp 8174 8187
* 4825 634
s 8189
= 169 8190
imp 8191 89
all 8192
imp 8193 89
* 1 8190
+ 8195 17
= 641 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8194 8201
imp 8202 89
= 7 8190
imp 8204 89
all 8205
imp 8206 89
+ 8195 5
= 641 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8207 8213
imp 8214 89
imp 8215 104
imp 8203 8216
all 8217
= 7 7611
imp 8219 89
all 8220
imp 8221 89
+ 7616 5
= 809 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8222 8228
imp 8229 89
imp 8230 104
imp 7624 8231
all 8232
all 8233
= 842 275
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 272 8239
imp 8240 89
= 842 736
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 735 8246
imp 8247 89
imp 8248 104
imp 8241 8249
all 8250
all 8251
all 8252
spec 749 127 1711
spec 8253 112 8254
spec 8234 842 8255
spec 8218 273 8256
spec 8188 5 8257
* 1784 641
s 8259
= 2456 8260
imp 8261 89
all 8262
imp 8263 89
* 1 8260
+ 8265 634
= 809 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8264 8271
imp 8272 89
= 5949 2778
imp 8274 89
all 8275
imp 8276 89
= 5983 4310
imp 8278 89
all 8279
imp 8280 89
* 3362 809
s 8282
= 7 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 5
= 842 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
imp 8296 8186
imp 8281 8297
spec 7583 842 1711
spec 8298 273 8299
= 5983 3362
imp 8301 89
all 8302
imp 8303 89
imp 5991 5991
imp 8304 8305
+ 4825 1
= 8307 17
imp 8308 89
all 8309
imp 8310 89
= 8307 5
imp 8312 89
all 8313
imp 8314 89
imp 108 8315
imp 8311 8316
all 8317
spec 125 1178 1711
spec 8318 1178 8319
spec 8306 1429 8320
spec 92 1178 1711
mp 5980 8321 8322
spec 102 1178 1711
mp 8277 8323 8324
mp 8277 8300 8325
mp 8273 8326 1711
mp 8159 8258 8327
* 6 273
s 8329
= 784 8330
imp 8331 89
all 8332
imp 8333 89
* 1 8330
+ 8335 112
= 634 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8334 8341
imp 8342 89
subst 8343 17 842 1711 1711
mp 8147 8328 8344
+ 641 5
s 8346
+ 8347 1
= 8348 8119
imp 8349 89
all 8350
imp 8351 89
+ 8124 8346
= 634 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8352 8358
imp 8359 89
* 2778 127
s 8361
= 7 8362
imp 8363 89
all 8364
imp 8365 89
* 1 8362
+ 8367 5
= 273 8368
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 8366 8373
imp 8374 89
= 5936 8362
imp 8376 89
all 8377
imp 8378 89
+ 8367 842
= 273 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8379 8385
imp 8386 89
* 4310 273
s 8388
= 5949 8389
imp 8390 89
all 8391
imp 8392 89
* 1 8389
+ 8394 1743
= 634 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8393 8400
imp 8401 89
= 7 8389
imp 8403 89
all 8404
imp 8405 89
+ 8394 5
= 634 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8406 8412
imp 8413 89
= 842 1
imp 8414 8415
imp 8402 8416
* 5842 634
s 8418
= 169 8419
imp 8420 89
all 8421
imp 8422 89
* 1 8419
+ 8424 17
= 641 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8423 8430
imp 8431 89
= 7 8419
imp 8433 89
all 8434
imp 8435 89
+ 8424 5
= 641 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
imp 8444 104
imp 8432 8445
all 8446
spec 8234 1178 8255
spec 8447 809 8448
spec 8417 1 8449
* 2778 641
s 8451
= 5936 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 842
= 809 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
+ 2778 1
= 8466 2778
imp 8467 89
all 8468
imp 8469 89
+ 4310 1
= 8471 4310
imp 8472 89
all 8473
imp 8474 89
* 4310 809
s 8476
= 7 8477
imp 8478 89
all 8479
imp 8480 89
* 1 8477
+ 8482 5
= 842 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8481 8488
imp 8489 89
imp 8490 8414
imp 8475 8491
spec 7583 1178 1711
spec 8492 809 8493
spec 92 1429 1711
mp 8470 8494 8495
mp 8465 8496 1711
mp 8387 8450 8497
* 2884 273
s 8499
= 169 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 17
= 634 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
subst 8513 17 842 1711 1711
mp 8375 8498 8514
subst 8360 809 1 8515 1711
subst 8132 273 5 8345 8516
subst 8112 842 17 8113 8517
mp 315 1711 8518
intro 8519
mp 7504 8094 8520
intro 8521
dne 8522
intro 8523
intro 8524
intro 8525
gen 8526
gen 8527
gen 8528
mp 2786 1711 8529
mp 6800 8530 1711
intro 8531
mp 6803 7502 8532
intro 8533
mp 6806 7448 8534
intro 8535
mp 6809 7402 8536
intro 8537
mp 7400 7401 8538
intro 8539
intro 8540
mp 7215 1711 1711
intro 8542
intro 8543
mp 7217 1711 8544
intro 8545
dne 8546
mp 7215 8541 8547
intro 8548
mp 6800 1711 1711
intro 8550
intro 8551
mp 7217 1711 8552
intro 8553
dne 8554
mp 6800 8549 8555
intro 8556
mp 7218 8557 1711
mp 7347 1711 8558
intro 8559
gen 8560
mp 7220 1711 8561
intro 8562
dne 8563
mp 7309 1711 8564
intro 8565
gen 8566
mp 7223 7279 8567
intro 8568
dne 8569
mp 6815 7207 8570
intro 8571
mp 6818 6858 8572
intro 8573
mp 6857 1711 8574
intro 8575
gen 8576
mp 5451 5465 8577
intro 8578
dne 8579
intro 8580
mp 901 1711 1711
intro 8582
intro 8583
mp 903 1711 8584
intro 8585
dne 8586
mp 901 8581 8587
intro 8588
mp 885 1711 1711
intro 8590
intro 8591
mp 903 1711 8592
intro 8593
dne 8594
mp 885 8589 8595
intro 8596
mp 904 1711 1711
intro 8598
intro 8599
mp 906 1711 8600
intro 8601
dne 8602
mp 904 8597 8603
intro 8604
mp 906 1711 6383
intro 8606
dne 8607
mp 259 8605 8608
intro 8609
mp 907 1711 1711
intro 8611
intro 8612
mp 909 1711 8613
intro 8614
dne 8615
mp 907 8610 8616
intro 8617
mp 909 1711 6399
intro 8619
dne 8620
mp 242 8618 8621
intro 8622
mp 910 8623 1711
mp 6821 1711 8624
intro 8625
gen 8626
mp 912 1711 8627
intro 8628
dne 8629
mp 6785 1711 8630
intro 8631
gen 8632
mp 915 1711 8633
intro 8634
dne 8635
intro 8636
gen 8637
gen 8638
mp 1008 6752 8639
intro 8640
imp 8230 89
all 8642
imp 851 89
all 8644
imp 8645 89
= 1743 399
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 388 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
all 8656
spec 416 634 1711
spec 8657 273 8658
spec 8646 5 8659
= 7 521
imp 8661 89
all 8662
imp 8663 89
+ 6953 5
= 634 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 8664 8670
imp 8671 89
= 169 7014
imp 8673 89
all 8674
imp 8675 89
+ 7019 17
= 641 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8676 8682
imp 8683 89
= 7 7014
imp 8685 89
all 8686
imp 8687 89
+ 7019 5
= 641 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8688 8694
imp 8695 89
imp 8696 104
imp 8684 8697
= 7 7066
imp 8699 89
all 8700
imp 8701 89
+ 7071 5
= 809 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8702 8708
imp 8709 89
imp 8710 104
imp 7079 8711
all 8712
= 7 7115
imp 8714 89
all 8715
imp 8716 89
+ 7120 5
= 842 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8717 8723
imp 8724 89
imp 8725 104
imp 7128 8726
all 8727
all 8728
= 1743 275
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 272 8734
imp 8735 89
= 1743 736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 735 8741
imp 8742 89
imp 8743 104
imp 8736 8744
all 8745
all 8746
all 8747
spec 749 273 1711
spec 8748 127 8749
spec 8729 17 8750
spec 8713 1 8751
spec 8698 5 8752
imp 7840 8696
imp 3307 8754
imp 7580 818
imp 802 8756
all 8757
spec 8758 17 1711
spec 8755 1 8759
mp 3303 8760 1711
mp 8230 8761 1711
mp 8672 8753 8762
mp 6961 8763 1711
subst 7840 1 5 8764 1711
mp 7624 1711 8765
intro 8766
gen 8767
mp 8643 8660 8768
intro 8769
dne 8770
intro 8771
intro 8772
intro 8773
gen 8774
gen 8775
gen 8776
gen 8777
gen 8778
gen 8779
gen 8780
mp 876 8641 8781
intro 8782
imp 505 464
imp 425 8784
all 8785
+ 273 17
+ 8787 1
= 8788 5
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8786 8793
imp 8794 89
imp 8795 89
imp 425 8796
imp 8797 89
imp 8798 89
all 8799
+ 4411 1
= 8801 5
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 467 8806
imp 8807 89
imp 8808 89
imp 425 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
spec 477 113 1711
spec 8814 5 8815
= 169 641
imp 8817 89
all 8818
imp 8819 89
imp 8820 7240
all 8821
all 8822
imp 8823 89
imp 1245 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 818 769
imp 802 8833
all 8834
all 8835
imp 8836 89
all 8837
imp 1539 464
imp 425 8839
all 8840
imp 851 769
imp 8820 8842
all 8843
all 8844
imp 8845 89
all 8846
imp 8847 89
imp 3832 8848
imp 8841 8849
imp 425 8850
imp 7580 769
imp 633 8852
all 8853
all 8854
imp 8855 89
all 8856
imp 8857 89
imp 3429 8858
imp 467 8859
imp 425 8860
all 8861
= 7167 5
imp 8863 89
all 8864
imp 8865 89
imp 7917 769
imp 633 8867
all 8868
all 8869
imp 8870 89
all 8871
imp 8872 89
imp 8866 8873
imp 467 8874
imp 425 8875
all 8876
all 8877
spec 782 127 1711
spec 8878 112 8879
spec 8862 17 8880
spec 8851 1 8881
mp 425 8882 1711
mp 8786 8883 1711
= 2309 8787
imp 8885 89
all 8886
imp 8887 89
= 3209 4411
imp 8889 89
all 8890
imp 8891 89
imp 8805 3832
imp 8892 8893
= 3425 17
imp 8895 89
all 8896
imp 8897 89
imp 108 3429
imp 8898 8899
all 8900
spec 125 127 1711
spec 8901 3115 8902
spec 8894 1 8903
= 3115 3115
spec 8886 5 1711
refl 3115
law 8907
mp 8905 8906 8908
intro 8909
mp 8888 8904 8910
mp 8792 8911 1711
mp 2317 8884 8912
= 169 809
imp 8914 89
all 8915
imp 8916 89
imp 7580 406
imp 8917 8918
all 8919
all 8920
imp 8921 89
imp 1386 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
* 682 112
s 8931
= 681 8932
imp 8933 89
all 8934
imp 8935 89
* 1 8932
+ 8937 127
= 5 8938
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
imp 8936 8943
imp 8944 89
= 7 518
imp 8946 89
all 8947
imp 8948 89
* 1 518
+ 8950 5
= 127 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8949 8956
imp 8957 89
= 112 8951
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8949 8963
imp 8964 89
imp 8958 8965
imp 8820 8966
all 8967
all 8968
imp 8969 89
imp 8945 8970
imp 8971 89
imp 8972 89
all 8973
imp 1539 553
imp 425 8975
all 8976
imp 3190 619
imp 425 8978
all 8979
* 1147 127
s 8981
= 169 8982
imp 8983 89
all 8984
imp 8985 89
* 1 8982
+ 8987 17
= 5 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8986 8993
imp 8994 89
= 273 643
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 640 9000
imp 9001 89
imp 9002 657
imp 8917 9003
all 9004
all 9005
imp 9006 89
imp 8995 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 460 9012
imp 8980 9013
imp 615 9014
imp 460 509
imp 425 9016
all 9017
= 5 6954
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 6952 9023
imp 9024 89
= 634 811
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 808 9030
imp 9031 89
= 112 811
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 808 9037
imp 9038 89
imp 9032 9039
imp 633 9040
all 9041
all 9042
imp 9043 89
imp 9025 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 505 9049
imp 9018 9050
imp 501 9051
all 9052
spec 673 1 1711
spec 672 5 9054
spec 9053 112 9055
spec 9015 17 9056
mp 421 9057 1711
mp 8977 9058 1711
= 8801 17
imp 9060 89
all 9061
imp 9062 89
= 113 4411
imp 9064 89
all 9065
imp 9066 89
+ 641 127
= 128 9068
imp 9069 89
all 9070
imp 9071 89
+ 9068 1
= 9073 5
imp 9074 89
all 9075
imp 9076 89
imp 9077 754
imp 9072 9078
spec 2320 8787 2321
spec 9079 5 9080
= 2527 8787
spec 9065 273 1711
spec 4174 273 4175
mp 9082 9083 9084
intro 9085
mp 9067 9081 9086
mp 9063 9087 1711
mp 117 9059 9088
= 169 842
imp 9090 89
all 9091
imp 9092 89
imp 7805 406
imp 9093 9094
all 9095
all 9096
imp 9097 89
imp 4395 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
spec 9104 1 1711
imp 851 8965
imp 8820 9108
all 9109
all 9110
imp 9111 89
imp 8945 9112
imp 9113 89
spec 8925 17 1711
mp 8945 1711 1711
= 784 809
imp 9117 89
all 9118
imp 9119 89
= 273 6189
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 6188 9125
imp 9126 89
= 127 6189
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 6188 9132
imp 9133 89
imp 9127 9134
imp 9120 9135
= 273 811
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
imp 808 9141
imp 9142 89
imp 9032 9143
imp 9093 9144
all 9145
spec 9146 5 1711
spec 9136 1 9147
mp 8820 9148 1711
= 7 5848
imp 9150 89
all 9151
imp 9152 89
+ 5853 5
= 1743 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9153 9159
imp 9160 89
imp 9161 9127
imp 9120 9162
imp 7805 9032
imp 9093 9164
all 9165
spec 9166 5 1711
spec 9163 1 9167
mp 8820 9168 1711
mp 851 9169 1711
mp 8958 9149 9170
intro 9171
intro 9172
gen 9173
gen 9174
mp 9111 9116 9175
intro 9176
mp 9114 9115 9177
intro 9178
mp 8927 9107 9179
intro 9180
intro 9181
mp 8969 1711 1711
intro 9183
intro 9184
mp 8971 1711 9185
intro 9186
dne 9187
mp 8969 9182 9188
intro 9189
intro 9116
intro 9191
mp 8971 1711 9192
intro 9193
dne 9194
mp 8945 9190 9195
intro 9196
mp 8972 9197 1711
mp 9106 1711 9198
intro 9199
gen 9200
mp 8974 9089 9201
intro 9202
dne 9203
mp 8930 1711 9204
intro 9205
gen 9206
mp 8838 8913 9207
intro 9208
dne 9209
intro 9210
mp 8792 1711 1711
intro 9212
intro 9213
mp 8794 1711 9214
intro 9215
dne 9216
mp 8792 9211 9217
intro 9218
mp 8786 1711 1711
intro 9220
intro 9221
mp 8794 1711 9222
intro 9223
dne 9224
mp 8786 9219 9225
intro 9226
mp 8795 1711 1711
intro 9228
intro 9229
mp 8797 1711 9230
intro 9231
dne 9232
mp 8795 9227 9233
intro 9234
mp 425 1711 1711
intro 9236
intro 9237
mp 8797 1711 9238
intro 9239
dne 9240
mp 425 9235 9241
intro 9242
mp 8798 9243 1711
mp 8832 1711 9244
intro 9245
gen 9246
mp 8800 8816 9247
intro 9248
dne 9249
gen 9250
gen 9251
gen 9252
gen 9253
mp 835 8783 9254
intro 9255
= 169 127
imp 9257 89
all 9258
imp 9259 89
imp 818 8965
imp 9260 9261
all 9262
all 9263
imp 9264 89
all 9265
imp 9266 89
imp 460 9267
all 9268
= 25 17
imp 9270 89
all 9271
imp 9272 89
spec 9268 5 1711
spec 92 5 1711
mp 9273 9274 9275
intro 9276
= 169 680
imp 9278 89
all 9279
imp 9280 89
imp 9281 9261
all 9282
all 9283
imp 9284 89
all 9285
imp 9286 89
imp 560 9287
imp 9268 9288
all 9289
= 2 17
imp 9291 89
all 9292
imp 9293 89
= 169 0
imp 9295 89
all 9296
imp 9297 89
imp 9298 770
all 9299
all 9300
imp 9301 89
all 9302
imp 9303 89
imp 9294 9304
ind 9268
= 634 8951
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 8949 9311
imp 9312 89
= 0 399
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 388 9318
imp 9319 89
imp 9313 9320
imp 9298 9321
all 9322
all 9323
spec 9302 0 1711
= 784 0
imp 9326 89
all 9327
imp 9328 89
imp 97 1646
imp 9329 9330
spec 2152 0 2153
spec 9331 5 9332
mp 9298 9333 1711
spec 97 5 1711
mp 9294 9334 9335
mp 2094 2095 9336
intro 9337
dne 9338
intro 9339
intro 9340
gen 9341
gen 9342
mp 9324 9325 9343
intro 9344
intro 9345
mp 9305 9306 9346
mp 460 1711 1711
= 169 682
imp 9349 89
all 9350
imp 9351 89
imp 851 657
imp 9352 9353
all 9354
all 9355
imp 9356 89
all 9357
imp 9358 89
imp 6196 89
all 9360
imp 818 89
all 9362
imp 9363 89
= 842 399
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 388 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
all 9374
spec 416 273 1711
spec 9375 127 9376
spec 9364 5 9377
= 169 1147
imp 9379 89
all 9380
imp 9381 89
imp 7580 9039
imp 9382 9383
all 9384
all 9385
imp 9386 89
all 9387
imp 9388 89
= 169 7815
imp 9390 89
all 9391
imp 9392 89
+ 7820 17
= 5 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 9393 9399
imp 9400 89
imp 9143 9039
imp 802 9402
all 9403
all 9404
imp 9405 89
imp 9401 9406
imp 9407 89
imp 9408 89
all 9409
= 227 273
imp 9411 89
all 9412
imp 9413 89
= 59 634
imp 9415 89
all 9416
imp 9417 89
imp 1539 9418
imp 425 9419
all 9420
* 682 634
s 9422
= 169 9423
imp 9424 89
all 9425
imp 9426 89
* 1 9423
+ 9428 17
= 5 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9427 9434
imp 9435 89
= 634 844
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 841 9441
imp 9442 89
= 112 844
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 841 9448
imp 9449 89
imp 9443 9450
imp 8820 9451
all 9452
all 9453
imp 9454 89
imp 9436 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 1539 9460
imp 9421 9461
imp 9414 9462
= 227 634
imp 9464 89
all 9465
imp 9466 89
= 59 641
imp 9468 89
all 9469
imp 9470 89
imp 460 9471
imp 425 9472
all 9473
= 5 7617
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 7615 9479
imp 9480 89
= 641 7573
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 7571 9486
imp 9487 89
= 112 7573
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 7571 9493
imp 9494 89
imp 9488 9495
imp 633 9496
all 9497
all 9498
imp 9499 89
imp 9481 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 3190 9505
imp 9474 9506
imp 9467 9507
all 9508
= 809 643
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 640 9514
imp 9515 89
imp 9516 657
imp 633 9517
all 9518
all 9519
imp 9520 89
imp 629 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 460 9526
imp 622 9527
imp 615 9528
all 9529
all 9530
spec 673 5 1711
spec 9531 112 9532
spec 9509 17 9533
spec 9463 1 9534
mp 501 9535 1711
imp 3217 9418
imp 425 9537
spec 9538 1 1711
mp 425 9539 1711
= 128 634
imp 9541 89
all 9542
imp 9543 89
imp 2317 108
imp 3294 9545
spec 124 112 3297
spec 9546 273 9547
mp 505 9548 1711
mp 9544 9549 1711
mp 3190 9540 9550
intro 9551
intro 9552
gen 9553
mp 512 9536 9554
= 3425 127
imp 9556 89
all 9557
imp 9558 89
= 25 809
imp 9560 89
all 9561
imp 9562 89
imp 8866 108
imp 9563 9564
spec 124 634 3297
spec 9565 112 9566
= 7 5740
imp 9568 89
all 9569
imp 9570 89
+ 5745 5
= 809 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
= 8 809
imp 9580 89
all 9581
imp 9582 89
imp 9579 9583
= 8 842
imp 9585 89
all 9586
imp 9587 89
imp 851 9588
all 9589
= 8 1743
imp 9591 89
all 9592
imp 9593 89
imp 8653 9594
all 9595
all 9596
spec 678 634 1711
spec 9597 273 9598
spec 9590 17 9599
spec 9584 1 9600
mp 6196 9601 1711
mp 3217 9567 9602
mp 9559 9603 1711
mp 505 9555 9604
= 169 877
imp 9606 89
all 9607
imp 9608 89
imp 7805 9450
imp 9609 9610
all 9611
all 9612
imp 9613 89
all 9614
imp 9615 89
spec 9614 1 1711
= 5 273
imp 9618 89
= 784 641
imp 9620 89
all 9621
imp 9622 89
= 634 8718
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 8717 9628
imp 9629 89
= 127 8718
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 8717 9635
imp 9636 89
imp 9630 9637
imp 9623 9638
= 273 7573
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 7571 9644
imp 9645 89
imp 9488 9646
imp 8917 9647
all 9648
spec 9649 5 1711
spec 9639 1 9650
mp 802 9651 1711
= 7 7728
imp 9653 89
all 9654
imp 9655 89
+ 7733 5
= 3315 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9656 9662
imp 9663 89
imp 9664 9630
imp 9623 9665
imp 7863 9488
imp 8917 9667
all 9668
spec 9669 5 1711
spec 9666 1 9670
mp 802 9671 1711
mp 7580 9672 1711
mp 9143 9652 9673
intro 9674
imp 3164 89
imp 9676 1646
imp 121 9677
spec 210 5 1711
spec 9678 273 9679
imp 2283 121
spec 448 5 1711
spec 9681 273 9682
mp 9382 9683 1711
mp 3420 9680 9684
mp 9619 9685 1711
mp 802 9675 9686
mp 9039 1711 9687
intro 9688
* 6 809
s 9690
= 169 9691
imp 9692 89
all 9693
imp 9694 89
* 1 9691
+ 9696 17
= 127 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 9695 9702
imp 9703 89
subst 1948 5 273 1711 2018
* 1147 842
s 9706
= 7 9707
imp 9708 89
all 9709
imp 9710 89
* 1 9707
+ 9712 5
= 1743 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9711 9718
imp 9719 89
* 877 809
s 9721
= 7 9722
imp 9723 89
all 9724
imp 9725 89
* 1 9722
+ 9727 5
= 127 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9726 9733
imp 9734 89
= 681 9707
imp 9736 89
all 9737
imp 9738 89
+ 9712 127
= 1743 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9739 9745
imp 9746 89
* 877 1743
s 9748
= 1374 9749
imp 9750 89
all 9751
imp 9752 89
* 1 9749
+ 9754 273
= 3315 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
= 7 9749
imp 9763 89
all 9764
imp 9765 89
+ 9754 5
= 3315 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9766 9772
imp 9773 89
imp 9774 5087
imp 9762 9775
* 955 3315
s 9777
= 169 9778
imp 9779 89
all 9780
imp 9781 89
* 1 9778
+ 9783 17
= 3559 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9782 9789
imp 9790 89
= 7 9778
imp 9792 89
all 9793
imp 9794 89
+ 9783 5
= 3559 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9795 9801
imp 9802 89
imp 9803 104
imp 9791 9804
all 9805
* 260 3559
s 9807
= 169 9808
imp 9809 89
all 9810
imp 9811 89
* 1 9808
+ 9813 17
= 3603 9814
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 9812 9819
imp 9820 89
= 7 9808
imp 9822 89
all 9823
imp 9824 89
+ 9813 5
= 3603 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9825 9831
imp 9832 89
imp 9833 104
imp 9821 9834
all 9835
all 9836
= 5090 275
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 272 9842
imp 9843 89
= 5090 736
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 735 9849
imp 9850 89
imp 9851 104
imp 9844 9852
all 9853
all 9854
all 9855
spec 749 842 1711
spec 9856 809 9857
spec 9837 273 9858
spec 9806 112 9859
spec 9776 1 9860
mp 9747 9861 1711
mp 9720 9862 1711
subst 9735 112 1 9863 1711
intro 9864
* 6 1743
s 9866
= 169 9867
imp 9868 89
all 9869
imp 9870 89
* 1 9867
+ 9872 17
= 3315 9873
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 9871 9878
imp 9879 89
= 1 634
refl 273
law 9882
subst 9881 273 5 9705 9883
subst 9880 5 273 9884 1711
mp 9720 9865 9885
subst 9704 273 5 9705 9886
mp 9039 1711 9887
intro 9888
mp 9619 9689 9889
intro 9890
dne 9891
intro 9892
intro 9893
gen 9894
gen 9895
mp 9386 9617 9896
intro 9897
intro 9898
mp 9405 1711 1711
intro 9900
intro 9901
mp 9407 1711 9902
intro 9903
dne 9904
mp 9405 9899 9905
intro 9906
mp 9401 1711 1711
intro 9908
intro 9909
mp 9407 1711 9910
intro 9911
dne 9912
mp 9401 9907 9913
intro 9914
mp 9408 9915 1711
mp 9616 1711 9916
intro 9917
gen 9918
mp 9410 9605 9919
intro 9920
dne 9921
mp 9389 1711 9922
intro 9923
gen 9924
mp 9361 9378 9925
intro 9926
dne 9927
mp 9359 1711 9928
intro 9929
gen 9930
mp 9266 9348 9931
intro 9932
dne 9933
intro 9934
= 25 168
imp 9936 89
all 9937
imp 9938 89
imp 186 108
imp 9939 9940
spec 124 193 3297
spec 9941 17 9942
spec 102 1 1711
mp 102 9943 9944
mp 560 9945 1711
mp 460 9935 9946
intro 9947
intro 9948
gen 9949
mp 9290 9347 9950
mp 9269 9277 9951
intro 9952
intro 9953
intro 9954
gen 9955
gen 9956
gen 9957
gen 9958
mp 783 9256 9959
intro 9960
+ 592 5
= 9962 273
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 735 9967
imp 9968 89
+ 592 17
= 9970 273
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 272 9975
imp 9976 89
= 784 7815
imp 9978 89
all 9979
imp 9980 89
* 7815 1
+ 9982 112
= 9983 634
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 9981 9988
imp 9989 89
+ 9982 5
= 9991 634
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 7819 9996
imp 9997 89
imp 9998 3164
imp 9990 9999
* 9423 1
+ 10001 17
= 10002 641
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 9427 10007
imp 10008 89
= 7 9423
imp 10010 89
all 10011
imp 10012 89
+ 10001 5
= 10014 641
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10013 10019
imp 10020 89
imp 10021 104
imp 10009 10022
all 10023
= 706 809
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 705 10029
imp 10030 89
= 370 809
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 368 10036
imp 10037 89
imp 10038 104
imp 10031 10039
all 10040
all 10041
spec 725 127 1711
spec 10042 383 10043
spec 10024 5 10044
spec 10000 1 10045
imp 7828 9998
* 636 1
+ 10048 5
= 10049 641
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 640 10054
imp 10055 89
imp 650 10056
all 10057
= 809 399
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 388 10063
imp 10064 89
= 390 809
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 388 10070
imp 10071 89
imp 10065 10072
all 10073
all 10074
spec 730 127 1711
spec 10075 112 10076
spec 10058 17 10077
spec 10047 5 10078
mp 282 10079 1711
mp 9977 10046 10080
spec 10047 1 10078
mp 743 10082 1711
mp 9969 10081 10083
intro 10084
intro 10085
gen 10086
gen 10087
gen 10088
gen 10089
gen 10090
mp 750 9961 10091
intro 10092
mp 388 1711 1711
intro 10094
intro 10095
mp 405 1711 10096
intro 10097
dne 10098
mp 388 1711 10099
mp 403 1711 1711
intro 10101
intro 10102
mp 405 1711 10103
intro 10104
dne 10105
spec 9972 1 1711
* 268 5
+ 10108 17
= 10109 1
subst 5000 127 399 1711 5002
= 10109 42
= 592 274
spec 66 384 1711
spec 10113 1 10114
refl 390
law 10116
subst 10112 389 398 10115 10117
subst 10110 399 127 10111 10118
mp 391 10107 10119
intro 10120
mp 9974 1711 10121
intro 10122
gen 10123
mp 402 10106 10124
intro 10125
dne 10126
mp 394 10100 10127
intro 10128
intro 10129
gen 10130
gen 10131
gen 10132
gen 10133
mp 731 10093 10134
intro 10135
imp 692 89
all 10137
+ 687 17
= 688 10139
= 2482 2553
imp 10141 4995
= 4107 13
= 273 5
imp 10143 10144
all 10145
spec 46 112 1711
spec 10146 17 10147
spec 10142 687 10148
+ 5435 127
= 10150 1
* 682 1
+ 10152 112
+ 5435 112
= 10153 10154
= 784 682
imp 10156 89
all 10157
imp 10158 89
= 681 1147
imp 10160 89
all 10161
imp 10162 89
+ 925 112
= 10164 634
+ 10152 127
= 10166 634
imp 10167 204
imp 10165 10168
imp 10163 10169
= 1374 877
imp 10171 89
all 10172
imp 10173 89
+ 1148 127
= 10175 641
* 1147 1
+ 10177 273
= 10178 641
imp 10179 204
imp 10176 10180
imp 10174 10181
all 10182
= 2456 955
imp 10184 89
all 10185
imp 10186 89
+ 1752 273
= 10188 809
* 877 1
+ 10190 17
= 10191 809
imp 10192 204
imp 10189 10193
imp 10187 10194
all 10195
all 10196
= 681 1178
imp 10198 89
all 10199
imp 10200 89
+ 3324 112
= 10202 842
* 955 1
+ 10204 17
= 10205 842
imp 10206 204
imp 10203 10207
imp 10201 10208
all 10209
all 10210
all 10211
= 688 1743
= 691 1743
imp 10214 204
imp 10213 10215
imp 686 10216
all 10217
all 10218
all 10219
all 10220
spec 700 273 1711
spec 10221 127 10222
spec 10212 17 10223
spec 10197 112 10224
spec 10183 1 10225
spec 10170 5 10226
mp 10159 10227 1711
mp 692 10228 1711
mp 689 10229 1711
mp 108 3168 10230
= 1374 1147
imp 10232 89
all 10233
imp 10234 89
= 10150 634
= 10153 634
imp 10237 460
imp 10236 10238
imp 10235 10239
= 2456 877
imp 10241 89
all 10242
imp 10243 89
+ 1148 273
= 10245 641
+ 10177 127
= 10247 641
imp 10248 204
imp 10246 10249
imp 10244 10250
all 10251
= 2665 955
imp 10253 89
all 10254
imp 10255 89
+ 1752 634
= 10257 809
imp 10258 10193
imp 10256 10259
all 10260
all 10261
spec 10212 112 10223
spec 10262 17 10263
spec 10252 5 10264
spec 10240 1 10265
mp 686 10266 1711
mp 689 10267 1711
mp 692 10268 1711
mp 204 10231 10269
subst 1948 5 1 10270 2018
subst 1842 1 5 10271 2055
refl 10139
law 10273
subst 10155 5 1 10272 10274
= 1 10164
refl 691
law 10277
subst 10276 691 273 1711 10278
subst 4997 691 10139 10275 10279
subst 10151 273 10139 10280 1711
mp 10140 10149 10281
mp 4786 1711 10282
intro 10283
gen 10284
mp 10138 1711 10285
intro 10286
dne 10287
mp 37 1711 10288
intro 10289
gen 10290
mp 709 1711 10291
intro 10292
dne 10293
intro 10294
mp 717 1711 1711
intro 10296
intro 10297
mp 719 1711 10298
intro 10299
dne 10300
mp 717 10295 10301
intro 10302
mp 368 1711 1711
intro 10304
intro 10305
mp 719 1711 10306
intro 10307
dne 10308
mp 368 10303 10309
intro 10310
mp 720 10311 1711
intro 10312
mp 710 1711 1711
intro 10314
intro 10315
mp 712 1711 10316
intro 10317
dne 10318
mp 710 10313 10319
intro 10320
mp 705 1711 1711
intro 10322
intro 10323
mp 712 1711 10324
intro 10325
dne 10326
mp 705 10321 10327
intro 10328
mp 713 10329 1711
intro 10330
intro 10331
gen 10332
gen 10333
gen 10334
gen 10335
mp 726 10136 10336
intro 10337
s 10150
+ 10339 1
= 10340 10150
imp 10341 89
all 10342
imp 10343 89
spec 181 688 1711
+ 10164 1
= 10346 10150
imp 10347 89
all 10348
imp 10349 89
= 10340 10164
imp 10351 89
all 10352
imp 10353 89
+ 5707 273
s 10355
+ 10356 1
* 1147 17
+ 10358 127
= 10357 10359
imp 10360 89
all 10361
imp 10362 89
+ 10359 1
= 10364 5
imp 10365 89
all 10366
imp 10367 89
= 10357 5
imp 10369 89
all 10370
imp 10371 89
imp 10368 10372
imp 10363 10373
+ 6229 634
s 10375
+ 10376 1
= 10377 17
imp 10378 89
all 10379
imp 10380 89
= 10377 5
imp 10382 89
all 10383
imp 10384 89
imp 108 10385
imp 10381 10386
all 10387
s 688
spec 125 10389 1711
spec 10388 691 10390
spec 10374 688 10391
+ 5435 682
+ 10393 1
= 10394 10164
imp 10395 89
all 10396
imp 10397 89
= 10340 10393
imp 10399 89
all 10400
imp 10401 89
+ 5707 1147
= 10357 10403
imp 10404 89
all 10405
imp 10406 89
+ 10403 1
= 10408 5
imp 10409 89
all 10410
imp 10411 89
imp 10412 10372
imp 10407 10413
+ 687 680
spec 10388 10415 10390
spec 10414 691 10416
+ 5435 680
+ 10418 1
= 10419 10393
imp 10420 89
all 10421
imp 10422 89
= 10340 10418
imp 10424 89
all 10425
imp 10426 89
+ 5707 682
= 10357 10428
imp 10429 89
all 10430
imp 10431 89
+ 10428 1
= 10433 5
imp 10434 89
all 10435
imp 10436 89
imp 10437 10372
imp 10432 10438
+ 687 260
spec 10388 10440 10390
spec 10439 10415 10441
= 10389 10440
= 10339 1
imp 10444 10372
spec 110 10389 1711
spec 10445 10440 10446
= 1 10418
addS 687 112
law 10449
refl 10440
law 10451
subst 10448 10440 10389 10450 10452
mp 10443 10447 10453
mp 10427 10442 10454
+ 5435 1
= 10456 5435
imp 10457 89
all 10458
imp 10459 89
+ 5707 1
= 10461 5707
imp 10462 89
all 10463
imp 10464 89
+ 5707 5
= 10433 10466
imp 10467 89
all 10468
imp 10469 89
imp 1545 10470
imp 10465 10471
+ 6229 1
= 10473 6229
imp 10474 89
all 10475
imp 10476 89
+ 6229 17
+ 10478 1
+ 6229 5
= 10479 10480
imp 10481 89
all 10482
imp 10483 89
imp 108 10484
imp 10477 10485
all 10486
+ 6279 1
= 10488 112
imp 10489 89
all 10490
imp 10491 89
+ 6279 17
+ 10493 1
= 10494 135
imp 10495 89
all 10496
imp 10497 89
imp 108 10498
imp 10492 10499
all 10500
all 10501
spec 144 687 1711
spec 10502 687 10503
spec 10487 260 10504
spec 10472 680 10505
spec 92 687 1711
mp 10460 10506 10507
mp 686 10508 1711
mp 10423 10455 10509
mp 10402 10417 10510
+ 925 1
= 10512 10164
imp 10513 89
all 10514
imp 10515 89
= 10394 925
imp 10517 89
all 10518
imp 10519 89
= 10408 10358
imp 10521 89
all 10522
imp 10523 89
+ 10358 1
= 10525 5
imp 10526 89
all 10527
imp 10528 89
imp 10529 10412
imp 10524 10530
+ 6229 877
+ 10532 1
= 10533 17
imp 10534 89
all 10535
imp 10536 89
= 10533 5
imp 10538 89
all 10539
imp 10540 89
imp 108 10541
imp 10537 10542
all 10543
spec 125 10415 1711
spec 10544 690 10545
spec 10531 691 10546
* 682 168
+ 10548 1
= 10549 925
imp 10550 89
all 10551
imp 10552 89
= 10394 10548
imp 10554 89
all 10555
imp 10556 89
* 1147 260
= 10408 10558
imp 10559 89
all 10560
imp 10561 89
+ 10558 1
= 10563 5
imp 10564 89
all 10565
imp 10566 89
imp 10567 10412
imp 10562 10568
* 680 6
spec 10544 10570 10545
spec 10569 690 10571
= 10415 10570
= 10393 1
imp 10574 10412
spec 110 10415 1711
spec 10575 10570 10576
= 1 10548
mulS 680 5
law 10579
refl 10570
law 10581
subst 10578 10570 10415 10580 10582
mp 10573 10577 10583
mp 10557 10572 10584
= 1374 682
imp 10586 89
all 10587
imp 10588 89
= 2456 1147
imp 10590 89
all 10591
imp 10592 89
= 10563 1148
imp 10594 89
all 10595
imp 10596 89
imp 1646 10597
imp 10593 10598
= 2665 877
imp 10600 89
all 10601
imp 10602 89
* 877 17
+ 10604 1
= 10605 1752
imp 10606 89
all 10607
imp 10608 89
imp 108 10609
imp 10603 10610
all 10611
+ 955 1
= 10613 112
imp 10614 89
all 10615
imp 10616 89
* 955 17
+ 10618 1
= 10619 148
imp 10620 89
all 10621
imp 10622 89
imp 108 10623
imp 10617 10624
all 10625
all 10626
spec 157 680 1711
spec 10627 680 10628
spec 10612 6 10629
spec 10599 1 10630
spec 92 680 1711
mp 10589 10631 10632
mp 186 10633 1711
mp 10553 10585 10634
mp 10520 10547 10635
= 691 691
spec 10514 17 1711
mp 10637 10638 10278
intro 10639
mp 10516 10636 10640
mp 10398 10511 10641
mp 10354 10392 10642
= 691 688
= 10164 1
imp 10645 10368
spec 110 691 1711
spec 10646 688 10647
= 1 10150
refl 688
law 10650
subst 10649 688 273 1711 10651
subst 10645 273 688 10652 1711
mp 10644 10648 10653
mp 10350 10643 10654
mp 10344 10345 10655
intro 10656
imp 204 89
spec 220 5 2089
mp 10658 10659 1711
mp 186 10657 10660
intro 10661
dne 10662
intro 10663
intro 10664
intro 10665
gen 10666
gen 10667
gen 10668
gen 10669
gen 10670
gen 10671
mp 701 10338 10672
intro 10673
+ 5 398
= 10675 127
spec 3292 398 1711
* 5 268
+ 17 10678
= 10679 1
= 25 42
spec 15 5 1711
spec 10681 398 10682
subst 10680 399 127 10111 10683
mp 10676 10677 10684
intro 10685
mp 3294 1711 10686
intro 10687
gen 10688
mp 402 10106 10689
intro 10690
dne 10691
intro 10692
gen 10693
gen 10694
gen 10695
gen 10696
mp 679 10674 10697
intro 10698
* 8330 1
* 7815 17
s 10701
= 10700 10702
imp 10703 89
all 10704
imp 10705 89
imp 2346 10706
all 10707
imp 10708 89
all 10709
imp 204 509
imp 425 10711
all 10712
* 6 634
s 10714
* 10715 1
* 5657 17
s 10717
= 10716 10718
imp 10719 89
all 10720
imp 10721 89
imp 560 10722
all 10723
imp 10724 89
all 10725
imp 10726 89
imp 10713 10727
imp 501 10728
spec 577 17 1711
spec 10729 5 10730
mp 615 10731 1711
mp 622 10732 1711
+ 7820 112
= 5 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 9981 10739
imp 10740 89
imp 818 9039
imp 802 10742
all 10743
all 10744
imp 10745 89
imp 10741 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
s 10108
* 267 273
+ 10753 17
* 10752 10754
+ 273 10755
= 10756 275
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 272 10761
imp 10762 89
* 9423 112
s 10764
* 9422 641
+ 10766 127
* 10765 10767
+ 641 10768
= 10769 643
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 640 10774
imp 10775 89
imp 650 10776
imp 633 10777
all 10778
all 10779
imp 10780 89
imp 10763 10781
imp 10782 89
s 389
* 383 127
+ 10785 5
* 10784 10786
+ 127 10787
spec 10749 10788 1711
= 25 267
imp 10790 89
all 10791
imp 10792 89
spec 2284 383 2285
= 128 267
imp 10795 89
all 10796
imp 10797 89
= 113 273
imp 10799 89
all 10800
imp 10801 89
imp 2317 121
imp 10802 10803
spec 2372 112 2373
spec 10804 383 10805
mp 2110 10806 1711
+ 7403 1
= 10808 267
imp 10809 89
all 10810
imp 10811 89
= 128 7403
imp 10813 89
all 10814
imp 10815 89
= 2309 7426
imp 10817 89
all 10818
imp 10819 89
+ 7426 1
= 10821 5
imp 10822 89
all 10823
imp 10824 89
imp 10825 2317
imp 10820 10826
spec 3835 5626 3836
spec 10827 383 10828
= 112 5626
imp 5087 2317
spec 110 112 1711
spec 10831 5626 10832
= 1 7403
spec 56 112 1711
refl 5626
law 10836
subst 10834 5626 112 10835 10837
mp 10830 10833 10838
mp 10816 10829 10839
= 227 680
imp 10841 89
all 10842
imp 10843 89
= 10821 687
imp 10845 89
all 10846
imp 10847 89
imp 2317 10848
imp 10844 10849
= 227 682
imp 10851 89
all 10852
imp 10853 89
+ 6566 1
= 10855 925
imp 10856 89
all 10857
imp 10858 89
imp 108 10859
imp 10854 10860
all 10861
= 10855 148
imp 10863 89
all 10864
imp 10865 89
imp 108 10866
imp 615 10867
all 10868
all 10869
spec 157 51 1711
spec 10870 168 10871
spec 10862 112 10872
spec 10850 112 10873
spec 340 17 1711
mp 2384 10874 10875
mp 2560 10876 2602
mp 10812 10840 10877
mp 10798 10807 10878
mp 10793 10794 10879
mp 272 1711 10880
* 1 10786
+ 10882 127
* 10883 384
+ 10884 5
= 10788 10885
spec 10758 10883 1711
s 592
* 10888 10754
+ 273 10889
* 1 10754
+ 10891 273
* 10892 268
+ 10893 17
= 10890 10894
s 9982
* 7814 634
+ 10897 5
* 10896 10898
+ 634 10899
* 1 10898
+ 10901 634
* 10902 7815
+ 10903 5
= 10900 10904
all 10905
s 10001
* 9422 17
+ 10908 5
* 10907 10909
+ 17 10910
* 1 10909
+ 10912 17
* 10913 9423
+ 10914 5
= 10911 10915
all 10916
all 10917
spec 590 383 1711
spec 10918 127 10919
spec 10906 5 10920
spec 10895 1 10921
mp 10886 10887 10922
intro 10923
mp 10760 10881 10924
intro 10925
mp 10763 1711 10926
= 10048 10768
imp 10928 89
all 10929
imp 10930 89
* 7611 1
= 10932 5
imp 10933 89
all 10934
imp 10935 89
+ 809 5
= 10937 7617
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 7615 10942
imp 10943 89
imp 10936 10944
imp 7624 10945
+ 10897 112
* 10702 10947
= 169 7630
imp 10949 89
all 10950
imp 10951 89
+ 7635 17
= 842 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10952 10958
imp 10959 89
* 7630 1
= 10961 5
imp 10962 89
all 10963
imp 10964 89
+ 842 5
= 10966 10953
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 10952 10971
imp 10972 89
imp 10965 10973
imp 10960 10974
all 10975
* 5848 1
= 10977 5
imp 10978 89
all 10979
imp 10980 89
+ 1743 5
= 10982 5854
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 5852 10987
imp 10988 89
imp 10981 10989
imp 5861 10990
all 10991
all 10992
= 3315 275
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 272 10998
imp 10999 89
+ 3315 5
= 11001 275
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 272 11006
imp 11007 89
imp 596 11008
imp 11000 11009
all 11010
all 11011
all 11012
spec 610 634 1711
spec 11013 273 11014
spec 10993 5 11015
spec 10976 1 11016
spec 10946 10948 11017
mp 650 11018 1711
= 10048 10765
imp 11020 89
all 11021
imp 11022 89
* 1147 641
s 11024
* 11025 127
s 11026
= 10932 11027
imp 11028 89
all 11029
imp 11030 89
* 11027 5
= 10932 11032
imp 11033 89
all 11034
imp 11035 89
imp 11031 11036
= 10961 17
imp 11038 89
all 11039
imp 11040 89
= 10961 69
imp 11042 89
all 11043
imp 11044 89
imp 11041 11045
all 11046
spec 445 8330 1711
spec 11047 10702 11048
spec 11037 10947 11049
= 7 634
imp 11051 89
all 11052
imp 11053 89
* 6 641
s 11055
* 11056 1
= 11057 11027
imp 11058 89
all 11059
imp 11060 89
imp 11054 11061
spec 11062 5 1711
mp 633 11063 1711
mp 11023 11050 11064
mp 10931 11019 11065
intro 11066
intro 11067
gen 11068
gen 11069
mp 10780 10927 11070
intro 11071
mp 10783 10789 11072
intro 11073
mp 10751 1711 11074
intro 11075
gen 11076
mp 10710 10733 11077
intro 11078
dne 11079
intro 11080
intro 11081
intro 11082
gen 11083
gen 11084
gen 11085
gen 11086
mp 674 10699 11087
intro 11088
mp 272 1711 1711
intro 11090
intro 11091
mp 281 1711 11092
intro 11093
dne 11094
mp 272 1711 11095
mp 279 1711 1711
intro 11097
intro 11098
mp 281 1711 11099
intro 11100
dne 11101
+ 634 17
= 11103 10734
imp 11104 89
all 11105
imp 11106 89
= 9982 17
imp 11108 89
all 11109
+ 9428 127
= 3485 11111
imp 11112 89
all 11113
imp 11114 89
* 8 7815
+ 11116 112
= 11103 11117
spec 11113 8 1711
* 18 9423
+ 11120 127
= 2553 11121
* 5 7815
+ 11123 112
= 1 641
refl 634
law 11126
subst 11125 634 11124 1711 11127
* 17 9423
+ 11129 127
+ 11130 1
= 11131 11121
* 9423 5
= 1 11133
refl 9982
law 11135
subst 11134 9982 17 1711 11136
subst 2610 17 9982 11137 2892
+ 11130 11133
= 11139 1
* 127 273
* 1 11141
* 1 273
* 5 11141
* 5 273
+ 11145 112
+ 11144 11146
+ 5 11147
+ 11143 11148
+ 11142 11149
+ 1 11150
= 1 11121
= 11121 1
+ 11144 11145
+ 5 11154
+ 11143 11155
+ 11142 11156
+ 1 11157
+ 11158 112
* 273 634
* 5 11160
* 5 634
* 17 11160
* 17 634
+ 11163 11164
+ 17 11165
+ 11162 11166
+ 11161 11167
+ 5 11168
+ 11169 127
= 11170 1
+ 11157 112
+ 1 11172
+ 11168 127
+ 5 11174
= 11175 8
= 11174 1
+ 11156 112
+ 11142 11178
+ 11167 127
+ 11161 11180
+ 11161 1
= 11181 11182
= 11180 1
+ 11155 112
+ 11143 11185
+ 11166 127
+ 11162 11187
+ 11162 1
= 11188 11189
= 11187 1
+ 11154 112
+ 5 11192
+ 11165 127
+ 17 11194
= 11195 25
+ 11165 1
+ 11164 1
+ 11163 11198
= 11197 11199
* 634 641
* 112 11201
+ 11202 5
+ 11203 1
+ 11202 8
= 11204 11205
all 11206
spec 23 11144 1711
spec 11207 11145 11208
spec 11200 112 11209
refl 11193
law 11211
subst 11196 11192 11147 11210 11212
+ 11166 1
+ 17 11197
= 11214 11215
+ 112 8
= 159 11217
all 11218
spec 23 5 1711
spec 11219 11154 11220
spec 11216 112 11221
subst 11191 11193 11148 11213 11222
refl 11186
law 11224
subst 11190 11185 11148 11223 11225
+ 11167 1
+ 11162 11214
= 11227 11228
* 17 641
+ 11230 5
+ 11231 1
+ 11230 8
= 11232 11233
all 11234
spec 23 11143 1711
spec 11235 11155 11236
spec 11229 112 11237
subst 11184 11186 11149 11226 11238
refl 11179
law 11240
subst 11183 11178 11149 11239 11241
+ 11168 1
+ 11161 11227
= 11243 11244
* 17 11201
+ 11246 5
+ 11247 1
+ 11246 8
= 11248 11249
all 11250
spec 23 11142 1711
spec 11251 11156 11252
spec 11245 112 11253
subst 11177 11179 11150 11242 11254
refl 11173
law 11256
subst 11176 11172 11150 11255 11257
+ 11169 1
+ 5 11243
= 11259 11260
spec 23 1 1711
spec 22 11157 11262
spec 11261 112 11263
subst 11171 11173 11151 11258 11264
= 11121 2482
= 11120 1
+ 11141 273
+ 51 11268
* 13 11269
+ 11160 634
+ 51 11271
* 8114 11272
= 11273 1
+ 11142 11143
+ 1 11275
+ 11276 11155
+ 11161 11162
+ 5 11278
+ 11279 11166
= 11280 1
+ 11275 11155
+ 1 11282
+ 11278 11166
+ 5 11284
= 11285 8
+ 11278 1
+ 11161 11189
= 11287 11288
spec 11251 11143 11252
spec 11289 11155 11290
refl 11283
law 11292
subst 11286 11282 11157 11291 11293
+ 11279 1
+ 5 11287
= 11295 11296
spec 22 11275 11262
spec 11297 11155 11298
subst 11281 11283 11158 11294 11299
* 1 11269
* 5 11269
+ 11301 11302
* 5 11272
* 17 11272
+ 11304 11305
= 11306 1
+ 11276 11302
+ 11279 11305
= 11309 11295
= 11305 1
* 5 51
* 5 11268
+ 11312 11313
* 17 51
* 17 11271
+ 11315 11316
= 11317 1
+ 5 11313
+ 17 11316
= 11320 25
+ 11160 1
* 17 11322
+ 11163 70
= 11323 11324
* 112 8
+ 148 434
= 11326 11327
all 11328
spec 74 5 1711
spec 11329 11141 11330
spec 11325 273 11331
refl 11319
law 11333
subst 11321 11313 11154 11332 11334
+ 1 11316
= 11317 11336
spec 53 5 1711
refl 11314
law 11339
subst 11337 11312 5 11338 11340
subst 11318 11319 11155 11335 11341
* 17 227
+ 11315 70
= 11343 11344
spec 11329 51 11330
spec 11345 11268 11346
subst 11311 11314 11155 11342 11347
refl 11308
law 11349
subst 11310 11302 11155 11348 11350
+ 1 11305
= 11306 11352
= 11304 1
* 1 11268
+ 52 11355
* 5 11271
+ 11312 11357
= 11358 1
+ 1 11355
+ 5 11357
= 11361 8
* 5 11322
+ 11161 59
= 11363 11364
spec 74 1 1711
spec 73 11141 11366
spec 11365 273 11367
refl 11360
law 11369
subst 11362 11355 11275 11368 11370
+ 1 11357
= 11358 11372
spec 53 1 1711
refl 11356
law 11375
subst 11373 52 1 11374 11376
subst 11359 11360 11276 11371 11377
* 5 227
+ 11312 59
= 11379 11380
spec 73 51 11366
spec 11381 11268 11382
subst 11354 11356 11276 11378 11383
refl 11303
law 11385
subst 11353 11301 11276 11384 11386
subst 11307 11308 11277 11351 11387
* 8114 1
+ 59 70
= 11389 11390
spec 80 1 1711
spec 79 5 11392
spec 11391 11269 11393
subst 11274 11303 11277 11388 11394
subst 11274 11277 11158 11300 11395
* 13 7815
* 8114 9423
= 11398 11389
= 9423 1
+ 11268 51
+ 11271 51
= 11402 1
+ 51 273
+ 11141 11404
+ 11160 227
+ 51 11322
= 11406 11407
+ 11201 8
+ 11201 1
+ 5 11410
= 11409 11411
all 11412
spec 34 11141 1711
spec 11413 51 11414
spec 11408 273 11415
+ 11141 4104
+ 634 51
+ 11160 11418
= 11419 11322
+ 1 634
= 3209 11421
spec 15 273 1711
spec 11422 51 11423
refl 11417
law 11425
subst 11420 4104 11404 11424 11426
+ 11271 1
+ 11160 3209
= 11428 11429
+ 11201 5
+ 11431 1
= 11432 11409
all 11433
spec 23 11141 1711
spec 11434 273 11435
spec 11430 51 11436
subst 11403 11417 11405 11427 11437
subst 11403 11405 11269 11416 11438
s 11268
= 1 11402
+ 11268 0
s 11442
+ 11271 0
s 11444
= 11445 193
add0 11268
law 11447
refl 11443
law 11449
subst 11446 11442 11268 11448 11450
addS 11268 0
law 11452
subst 11403 11443 11440 11451 11453
refl 11401
law 11455
subst 11441 11401 11440 11454 11456
= 9423 193
= 9422 1
* 4091 273
* 11404 634
= 11461 1
+ 273 11141
spec 11422 11141 11423
+ 7426 11141
* 51 634
+ 11466 11160
+ 1 11160
= 11467 11468
spec 56 273 1711
refl 11465
law 11471
subst 11469 7426 273 11470 11472
* 11404 1
* 273 1
+ 55 11475
= 11474 11476
+ 51 5
* 11478 1
+ 55 59
= 11479 11480
all 11481
spec 80 51 1711
spec 11482 127 11483
spec 11477 273 11484
subst 11462 11465 11463 11473 11485
subst 11462 11463 11268 11464 11486
* 1 634
= 9422 11488
= 682 1
= 1 4104
= 4104 1
= 3730 193
add0 127
law 11494
refl 2492
law 11496
subst 11493 2491 127 11495 11497
addS 127 0
law 11499
subst 11492 2492 680 11498 11500
refl 2486
law 11502
subst 11491 2486 680 11501 11503
subst 11490 2486 4091 4110 11504
refl 7814
law 11506
subst 11489 680 4091 11505 11507
subst 11459 11460 11268 11487 11508
refl 7815
law 11510
subst 11458 7814 11268 11509 11511
subst 11400 11440 11401 11457 11512
subst 11400 11401 11269 11439 11513
refl 11397
law 11515
subst 11399 7815 11269 11514 11516
= 11120 9428
spec 10681 1 10682
refl 11116
law 11520
subst 11518 8 13 11519 11521
subst 11267 11397 11270 11517 11522
subst 11267 11270 11158 11396 11523
refl 11117
law 11525
subst 11266 11116 11158 11524 11526
subst 11153 11159 11151 11265 11527
subst 11152 11117 11151 11528 11526
+ 11148 11276
+ 11164 127
+ 11163 11531
+ 17 11532
+ 11533 11279
= 11534 1
+ 11143 11147
+ 11142 11536
+ 1 11537
+ 5 11538
+ 11162 11532
+ 11161 11540
+ 5 11541
+ 17 11542
= 11543 1
+ 5 11537
+ 1 11545
+ 17 11541
+ 5 11547
= 11548 8
= 11547 1
+ 5 11536
+ 11142 11551
+ 17 11540
+ 11161 11553
= 11554 11182
+ 17 11189
+ 11162 25
= 11556 11557
+ 5 113
= 11217 11559
all 11560
spec 34 5 1711
spec 11561 11143 11562
spec 11558 11147 11563
refl 11552
law 11565
subst 11555 11551 11149 11564 11566
+ 17 11182
+ 11161 25
= 11568 11569
spec 11561 11142 11562
spec 11570 11536 11571
subst 11550 11552 11150 11567 11572
refl 11546
law 11574
subst 11549 11545 11150 11573 11575
spec 11561 1 11562
spec 32 11537 11577
subst 11544 11546 11151 11576 11578
+ 11147 11276
+ 5 11580
+ 11532 11279
+ 17 11582
= 11583 25
= 11582 1
+ 11143 11146
+ 11142 11586
+ 1 11587
+ 11144 11588
+ 11162 11531
+ 11161 11590
+ 5 11591
+ 11163 11592
= 11593 1
+ 11144 11587
+ 1 11595
+ 11163 11591
+ 5 11597
= 11598 8
= 11597 1
+ 11144 11586
+ 11142 11601
+ 11163 11590
+ 11161 11603
= 11604 11182
+ 11163 11189
+ 11163 1
+ 11162 11607
= 11606 11608
+ 11202 1
+ 5 11610
= 11205 11611
all 11612
spec 34 11144 1711
spec 11613 11143 11614
spec 11609 11146 11615
refl 11602
law 11617
subst 11605 11601 11536 11616 11618
+ 11163 11182
+ 11161 11607
= 11620 11621
spec 11613 11142 11614
spec 11622 11586 11623
subst 11600 11602 11537 11619 11624
refl 11596
law 11626
subst 11599 11595 11537 11625 11627
+ 11163 8
+ 5 11607
= 11629 11630
spec 11613 1 11614
spec 11631 11587 11632
subst 11594 11596 11538 11628 11633
+ 11146 11276
+ 11144 11635
+ 11531 11279
+ 11163 11637
= 11638 11607
= 11637 1
+ 11143 112
+ 11142 11641
+ 1 11642
+ 11145 11643
+ 11162 127
+ 11161 11645
+ 5 11646
+ 11164 11647
= 11648 1
+ 11145 11642
+ 1 11650
+ 11164 11646
+ 5 11652
= 11653 8
= 11652 1
+ 11145 11641
+ 11142 11656
+ 11164 11645
+ 11161 11658
= 11659 11182
+ 11164 11189
+ 11162 11198
= 11661 11662
* 112 641
+ 11664 8
+ 11664 1
+ 5 11666
= 11665 11667
all 11668
spec 34 11145 1711
spec 11669 11143 11670
spec 11663 112 11671
refl 11657
law 11673
subst 11660 11656 11586 11672 11674
+ 11164 11182
+ 11161 11198
= 11676 11677
spec 11669 11142 11670
spec 11678 11641 11679
subst 11655 11657 11587 11675 11680
refl 11651
law 11682
subst 11654 11650 11587 11681 11683
+ 11164 8
+ 5 11198
= 11685 11686
spec 11669 1 11670
spec 11687 11642 11688
subst 11649 11651 11588 11684 11689
+ 112 11276
+ 11145 11691
+ 127 11279
+ 11164 11693
= 11694 11198
= 11693 1
+ 112 11275
+ 1 11697
+ 127 11278
+ 5 11699
= 11700 8
= 11699 1
+ 112 11143
+ 11142 11703
+ 127 11162
+ 11161 11705
= 11706 11182
spec 2483 11143 2484
refl 11704
law 11709
subst 11707 11703 11641 11708 11710
+ 127 11182
+ 11161 128
= 11712 11713
+ 273 8
+ 5 2309
= 11715 11716
all 11717
spec 34 112 1711
spec 11718 11142 11719
spec 11714 11143 11720
subst 11702 11704 11642 11711 11721
refl 11698
law 11723
subst 11701 11697 11642 11722 11724
spec 11718 1 11719
spec 4098 11275 11726
subst 11696 11698 11643 11725 11727
refl 11692
law 11729
subst 11695 11691 11643 11728 11730
+ 11531 1
+ 11164 128
= 11732 11733
+ 11664 5
+ 11735 1
= 11736 11665
all 11737
spec 23 11145 1711
spec 11738 112 11739
spec 11734 11276 11740
subst 11640 11692 11644 11731 11741
subst 11640 11644 11588 11690 11742
refl 11636
law 11744
subst 11639 11635 11588 11743 11745
+ 11532 1
+ 11163 11732
= 11747 11748
spec 11207 11146 11208
spec 11749 11276 11750
subst 11585 11636 11589 11746 11751
subst 11585 11589 11538 11634 11752
refl 11581
law 11754
subst 11584 11580 11538 11753 11755
+ 11533 1
+ 17 11747
= 11757 11758
spec 11219 11147 11220
spec 11759 11276 11760
subst 11535 11581 11539 11756 11761
subst 11535 11539 11151 11579 11762
+ 11148 9982
+ 11533 11133
= 11765 11757
= 11133 1
* 11269 1
* 11272 5
= 11769 1
* 11268 1
+ 55 11771
* 11271 5
+ 228 11773
= 11774 1
+ 1 11771
+ 5 11773
= 11777 8
= 11773 1
* 11141 1
+ 11780 11475
* 11160 5
* 634 5
+ 11782 11783
= 11784 1
+ 11142 11475
+ 11161 11783
= 11787 11182
* 634 1
= 11789 11488
spec 66 273 1711
spec 11790 1 11791
refl 11786
law 11793
subst 11788 11475 11143 11792 11794
+ 1 11783
= 11784 11796
= 11782 1
* 127 11143
* 273 11162
= 11800 1
* 1 127
* 11802 273
* 11145 1
* 5 11475
= 11804 11805
spec 86 1 1711
spec 85 127 11807
spec 11806 273 11808
* 127 1
* 11810 273
* 273 5
* 11812 634
= 11813 11488
= 11475 11143
spec 66 127 1711
spec 11815 1 11816
refl 11811
law 11818
subst 11814 11810 11802 11817 11819
= 1 11813
* 11812 1
* 273 59
= 11822 11823
* 11783 1
* 634 59
= 11825 11826
all 11827
spec 86 127 1711
spec 11828 1 11829
spec 11824 273 11830
subst 11821 11811 11799 11831 11819
subst 11801 11811 11803 11820 11832
subst 11801 11803 11142 11809 11833
* 127 11475
* 273 11783
= 11836 11475
refl 11835
law 11838
subst 11837 11475 11143 11792 11839
* 11160 1
* 273 11789
= 11841 11842
spec 11828 273 11829
spec 11843 1 11844
subst 11798 11835 11799 11840 11845
subst 11798 11799 11142 11834 11846
refl 11781
law 11848
subst 11797 11780 11142 11847 11849
subst 11785 11786 11275 11795 11850
* 11271 1
+ 11841 11789
= 11852 11853
* 11431 1
* 11201 1
+ 11856 59
= 11855 11857
all 11858
spec 80 11141 1711
spec 11859 273 11860
spec 11854 1 11861
subst 11779 11781 11275 11851 11862
refl 11776
law 11864
subst 11778 11771 11275 11863 11865
+ 1 11773
= 11774 11867
spec 56 1 1711
refl 11772
law 11870
subst 11868 55 1 11869 11871
subst 11775 11776 11276 11866 11872
* 11272 1
+ 55 11852
= 11874 11875
spec 11482 11268 11483
spec 11876 1 11877
subst 11770 11772 11276 11873 11878
= 11133 64
subst 11880 7815 11269 11514 11136
subst 11767 11768 11276 11879 11881
refl 11764
law 11883
subst 11766 9982 11276 11882 11884
+ 1 11133
= 11139 11886
= 11130 1
= 11130 2482
= 11129 1
= 11129 70
refl 11123
law 11892
subst 11891 7815 11269 11514 11893
subst 11890 11302 11155 11348 11894
refl 11124
law 11896
subst 11889 11123 11155 11895 11897
subst 11888 11185 11148 11223 11898
+ 11124 9982
refl 11900
law 11901
subst 11887 11124 11148 11899 11902
subst 11140 11764 11530 11885 11903
subst 11140 11530 11151 11763 11904
subst 11140 11151 11117 11529 11905
subst 11132 9982 17 11138 11906
subst 11122 11124 634 11128 11907
mp 11118 11119 11908
intro 11909
mp 11115 1711 11910
intro 11911
gen 11912
mp 11110 1711 11913
intro 11914
dne 11915
mp 11107 1711 11916
intro 11917
gen 11918
mp 278 11102 11919
intro 11920
dne 11921
mp 601 11096 11922
intro 11923
intro 11924
intro 11925
gen 11926
gen 11927
gen 11928
gen 11929
gen 11930
mp 611 11089 11931
intro 11932
* 127 112
+ 11934 17
* 785 11935
+ 112 11936
= 11937 1
* 5 112
* 1 11939
* 17 112
* 1 11941
* 112 112
* 17 11943
* 1 11944
+ 17 11941
+ 5 11946
+ 11945 11947
+ 11942 11948
+ 11940 11949
+ 64 11950
* 5 11935
+ 11952 112
* 11953 680
+ 11954 17
= 1 11955
= 11955 1
+ 11945 11946
+ 11942 11958
+ 11940 11959
+ 64 11960
+ 11961 5
* 5 17
* 17 127
* 5 11964
* 112 127
* 5 11966
* 127 127
* 112 11968
* 5 11969
+ 112 11966
+ 11970 11971
+ 11967 11972
+ 11965 11973
+ 11963 11974
+ 11975 17
= 11976 1
+ 11960 5
+ 64 11978
+ 11974 17
+ 11963 11980
+ 11963 1
= 11981 11982
= 11980 1
+ 11959 5
+ 11940 11985
+ 11973 17
+ 11965 11987
+ 11965 1
= 11988 11989
= 11987 1
+ 11958 5
+ 11942 11992
+ 11972 17
+ 11967 11994
+ 11967 1
= 11995 11996
= 11994 1
+ 11946 5
+ 11945 11999
+ 11971 17
+ 11970 12001
+ 11970 1
= 12002 12003
= 12001 1
+ 5 11941
+ 17 12006
+ 112 25
+ 17 113
= 12008 12009
spec 4099 5 4100
spec 12010 11941 12011
+ 11941 5
+ 17 12013
+ 11966 17
+ 112 12015
= 12016 113
+ 11966 1
+ 1 11966
= 12018 12019
spec 15 11941 1711
spec 12020 5 12021
refl 12014
law 12023
subst 12017 12013 12006 12022 12024
+ 11971 1
+ 112 12018
= 12026 12027
spec 4119 11941 4120
spec 12028 5 12029
subst 12005 12014 12007 12025 12030
subst 12005 12007 11947 12012 12031
refl 12000
law 12033
subst 12004 11999 11947 12032 12034
+ 11972 1
+ 11970 12026
= 12036 12037
* 273 273
* 127 12039
* 17 12040
+ 12041 5
+ 12042 1
+ 12041 8
= 12043 12044
all 12045
spec 23 11945 1711
spec 12046 11946 12047
spec 12038 5 12048
subst 11998 12000 11948 12035 12049
refl 11993
law 12051
subst 11997 11992 11948 12050 12052
+ 11973 1
+ 11967 12036
= 12054 12055
* 17 11141
+ 12057 5
+ 12058 1
+ 12057 8
= 12059 12060
all 12061
spec 23 11942 1711
spec 12062 11958 12063
spec 12056 5 12064
subst 11991 11993 11949 12053 12065
refl 11986
law 12067
subst 11990 11985 11949 12066 12068
+ 11974 1
+ 11965 12054
= 12070 12071
* 112 273
* 17 12073
+ 12074 5
+ 12075 1
+ 12074 8
= 12076 12077
all 12078
spec 23 11940 1711
spec 12079 11959 12080
spec 12072 5 12081
subst 11984 11986 11950 12069 12082
refl 11979
law 12084
subst 11983 11978 11950 12083 12085
+ 11975 1
+ 11963 12070
= 12087 12088
+ 12013 1
+ 11941 8
= 12090 12091
all 12092
spec 23 64 1711
spec 12093 11960 12094
spec 12089 5 12095
subst 11977 11979 11951 12086 12096
= 11955 42
= 11954 1
+ 11942 17
+ 64 12100
* 12101 2478
+ 11967 112
+ 11963 12103
* 12104 4091
= 12105 1
+ 64 11940
+ 12107 11959
+ 11963 11965
+ 12109 1
+ 11963 11989
= 12110 12111
spec 12093 11940 12094
spec 12112 11959 12113
* 64 2478
* 12100 2478
+ 12115 12116
* 11963 4091
* 12103 4091
+ 12118 12119
= 12120 1
+ 12107 12116
+ 12109 12119
= 12123 12110
= 12119 1
+ 11942 11945
+ 12126 11946
+ 11967 11970
+ 12128 1
+ 11967 12003
= 12129 12130
spec 12062 11945 12063
spec 12131 11946 12132
* 11942 2478
* 17 2478
+ 12134 12135
* 11967 4091
* 112 4091
+ 12137 12138
= 12139 1
+ 12126 12135
+ 12128 12138
= 12142 12129
= 12138 1
+ 11315 11941
* 112 51
+ 12146 11966
= 12147 12019
spec 53 17 1711
refl 12145
law 12150
subst 12148 11315 17 12149 12151
* 112 227
+ 12146 434
= 12153 12154
* 127 8
* 127 5
+ 12157 11810
= 12156 12158
all 12159
spec 74 17 1711
spec 12160 51 12161
spec 12155 112 12162
subst 12144 12145 11946 12152 12163
refl 12141
law 12165
subst 12143 12135 11946 12164 12166
+ 1 12138
= 12139 12168
= 12137 1
* 11942 51
* 11942 112
+ 12171 12172
* 11967 51
* 11967 127
+ 12174 12175
= 12176 1
+ 11942 12172
+ 11967 12175
= 12179 11996
= 12175 1
* 11941 112
* 1 12182
* 11966 127
* 5 12184
= 12185 59
* 11966 1
* 112 11810
= 12187 12188
* 12157 1
* 127 59
= 12190 12191
all 12192
spec 86 17 1711
spec 12193 112 12194
spec 12189 112 12195
refl 12183
law 12197
subst 12186 12182 11944 12196 12198
* 11967 1
* 5 12187
= 12200 12201
spec 85 11941 11807
spec 12202 112 12203
subst 12181 12183 11945 12199 12204
refl 12178
law 12206
subst 12180 12172 11945 12205 12207
+ 1 12175
= 12176 12209
spec 53 11942 1711
refl 12173
law 12212
subst 12210 12171 11942 12211 12213
subst 12177 12178 12126 12208 12214
* 11967 227
+ 12174 12200
= 12216 12217
* 12057 8
* 12057 5
* 12057 1
+ 12220 12221
= 12219 12222
all 12223
spec 74 11942 1711
spec 12224 51 12225
spec 12218 112 12226
subst 12170 12173 12126 12215 12227
refl 12136
law 12229
subst 12169 12134 12126 12228 12230
subst 12140 12141 12127 12167 12231
* 12103 1
+ 12200 434
= 12233 12234
* 12058 1
+ 12221 59
= 12236 12237
all 12238
spec 80 11942 1711
spec 12239 17 12240
spec 12235 2478 12241
subst 12125 12136 12127 12232 12242
subst 12125 12127 11959 12133 12243
refl 12122
law 12245
subst 12124 12116 11959 12244 12246
+ 1 12119
= 12120 12248
= 12118 1
* 64 51
* 64 112
+ 12251 12252
* 11963 51
* 11963 127
+ 12254 12255
= 12256 1
+ 64 12252
+ 11963 12255
= 12259 11982
* 11963 1
* 5 70
= 12261 12262
spec 85 5 11807
spec 12263 112 12264
refl 12258
law 12266
subst 12260 12252 11940 12265 12267
+ 1 12255
= 12256 12269
spec 53 64 1711
refl 12253
law 12272
subst 12270 12251 64 12271 12273
subst 12257 12258 12107 12268 12274
* 11963 227
+ 12254 12261
= 12276 12277
* 11941 8
* 11941 5
* 11941 1
+ 12280 12281
= 12279 12282
all 12283
spec 74 64 1711
spec 12284 51 12285
spec 12278 112 12286
subst 12250 12253 12107 12275 12287
refl 12117
law 12289
subst 12249 12115 12107 12288 12290
subst 12121 12122 12108 12247 12291
* 12104 1
+ 12261 12233
= 12293 12294
* 12013 1
+ 12281 59
= 12296 12297
all 12298
spec 80 64 1711
spec 12299 12100 12300
spec 12295 2478 12301
subst 12106 12117 12108 12292 12302
subst 12106 12108 11961 12114 12303
* 12101 260
* 12104 680
= 12306 12293
refl 12305
law 12308
subst 12307 260 2478 2513 12309
* 1 680
= 11954 12311
= 11953 1
+ 64 11942
+ 12314 17
+ 11963 11967
+ 12316 1
+ 11963 11996
= 12317 12318
spec 12093 11942 12094
spec 12319 17 12320
= 11953 2553
= 11952 1
* 1 12006
* 5 25
+ 11963 59
= 12325 12326
spec 73 5 11366
spec 12327 11941 12328
= 11952 59
= 11935 1
= 11935 42
= 11810 11802
spec 66 112 1711
spec 12333 17 12334
refl 580
law 12336
subst 12332 490 11941 12335 12337
subst 12331 12013 12006 12022 12338
refl 583
law 12340
subst 12330 580 12006 12339 12341
subst 12323 12324 12314 12329 12342
refl 584
law 12344
subst 12322 583 12314 12343 12345
subst 12313 12315 12101 12321 12346
refl 585
law 12348
subst 12312 584 12101 12347 12349
subst 12099 12305 12102 12310 12350
subst 12099 12102 11961 12304 12351
refl 586
law 12353
subst 12098 585 11961 12352 12354
subst 11957 11962 11951 12097 12355
subst 11956 586 11951 12356 12354
+ 11945 12006
+ 11942 12358
+ 11940 12359
+ 64 12360
+ 17 12361
+ 17 11966
+ 11970 12363
+ 11967 12364
+ 11965 12365
+ 11963 12366
+ 112 12367
= 12368 1
+ 17 12360
+ 64 12370
+ 112 12366
+ 11963 12372
= 12373 11982
= 12372 1
+ 17 12359
+ 11940 12376
+ 112 12365
+ 11965 12378
= 12379 11989
= 12378 1
+ 17 12358
+ 11942 12382
+ 112 12364
+ 11967 12384
= 12385 11996
= 12384 1
+ 11945 12007
+ 112 12363
+ 11970 12389
= 12390 12003
refl 12388
law 12392
subst 12391 12007 11947 12012 12393
+ 112 12003
+ 11970 113
= 12395 12396
spec 4099 11945 4100
spec 12397 12006 12398
subst 12387 12388 11948 12394 12399
refl 12383
law 12401
subst 12386 12382 11948 12400 12402
+ 112 11996
+ 11967 113
= 12404 12405
spec 4099 11942 4100
spec 12406 12358 12407
subst 12381 12383 11949 12403 12408
refl 12377
law 12410
subst 12380 12376 11949 12409 12411
+ 112 11989
+ 11965 113
= 12413 12414
spec 4099 11940 4100
spec 12415 12359 12416
subst 12375 12377 11950 12412 12417
refl 12371
law 12419
subst 12374 12370 11950 12418 12420
+ 112 11982
+ 11963 113
= 12422 12423
spec 4099 64 4100
spec 12424 12360 12425
subst 12369 12371 11951 12421 12426
= 11937 113
= 11936 1
* 1 112
+ 1 12430
+ 51 12431
* 12432 12006
* 5 127
+ 5 12434
+ 51 12435
* 12436 12363
= 12437 1
+ 11940 12126
+ 64 12439
+ 12006 12440
+ 11965 12128
+ 11963 12442
+ 12363 12443
= 12444 1
+ 11945 11941
+ 11942 12446
+ 11940 12447
+ 64 12448
+ 5 12449
+ 11970 11966
+ 11967 12451
+ 11965 12452
+ 11963 12453
+ 17 12454
= 12455 1
+ 5 12448
+ 64 12457
+ 17 12453
+ 11963 12459
= 12460 11982
= 12459 1
+ 5 12447
+ 11940 12463
+ 17 12452
+ 11965 12465
= 12466 11989
= 12465 1
+ 5 12446
+ 11942 12469
+ 17 12451
+ 11967 12471
= 12472 11996
+ 17 12003
+ 11970 25
= 12474 12475
spec 11561 11945 11562
spec 12476 11941 12477
refl 12470
law 12479
subst 12473 12469 12358 12478 12480
+ 17 11996
+ 11967 25
= 12482 12483
spec 11561 11942 11562
spec 12484 12446 12485
subst 12468 12470 12359 12481 12486
refl 12464
law 12488
subst 12467 12463 12359 12487 12489
+ 17 11989
+ 11965 25
= 12491 12492
spec 11561 11940 11562
spec 12493 12447 12494
subst 12462 12464 12360 12490 12495
refl 12458
law 12497
subst 12461 12457 12360 12496 12498
+ 17 11982
+ 11963 25
= 12500 12501
spec 11561 64 11562
spec 12502 12448 12503
subst 12456 12458 12361 12499 12504
+ 11941 12440
+ 5 12506
+ 11966 12443
+ 17 12508
= 12509 25
= 12508 1
+ 11941 12439
+ 64 12512
+ 11966 12442
+ 11963 12514
= 12515 11982
= 12514 1
+ 11941 12126
+ 11940 12518
+ 11966 12128
+ 11965 12520
= 12521 11989
= 12520 1
+ 11941 11945
+ 11942 12524
+ 11966 11970
+ 11967 12526
= 12527 11996
spec 12020 11945 12021
refl 12525
law 12530
subst 12528 12524 12446 12529 12531
+ 11966 11996
+ 11967 12018
= 12533 12534
+ 11141 8
+ 11141 1
+ 5 12537
= 12536 12538
all 12539
spec 34 11941 1711
spec 12540 11942 12541
spec 12535 11945 12542
subst 12523 12525 12447 12532 12543
refl 12519
law 12545
subst 12522 12518 12447 12544 12546
+ 11966 11989
+ 11965 12018
= 12548 12549
spec 12540 11940 12541
spec 12550 12126 12551
subst 12517 12519 12448 12547 12552
refl 12513
law 12554
subst 12516 12512 12448 12553 12555
+ 11966 11982
+ 11963 12018
= 12557 12558
spec 12540 64 12541
spec 12559 12439 12560
subst 12511 12513 12449 12556 12561
refl 12507
law 12563
subst 12510 12506 12449 12562 12564
+ 12363 1
+ 17 12018
= 12566 12567
spec 11219 11941 11220
spec 12568 12440 12569
subst 12445 12507 12450 12565 12570
subst 12445 12450 12361 12505 12571
* 51 12006
* 12431 12006
+ 12573 12574
* 51 12363
* 12435 12363
+ 12576 12577
= 12578 1
+ 12006 12574
+ 12363 12577
= 12581 12566
= 12577 1
+ 11940 11945
+ 12314 12584
+ 11965 11970
+ 12316 12586
= 12587 1
+ 11942 12584
+ 64 12589
+ 11967 12586
+ 11963 12591
= 12592 11982
+ 11967 11989
+ 11965 11996
= 12594 12595
+ 12057 1
+ 5 12597
= 12060 12598
all 12599
spec 34 11942 1711
spec 12600 11940 12601
spec 12596 11945 12602
refl 12590
law 12604
subst 12593 12589 12439 12603 12605
spec 12319 12584 12320
subst 12588 12590 12440 12606 12607
* 12430 12006
+ 12324 12609
* 5 12363
* 12434 12363
+ 12611 12612
= 12613 1
+ 12314 12609
+ 12316 12612
= 12616 12317
= 12612 1
* 12430 5
* 12430 11941
+ 12619 12620
* 12434 17
* 12434 11966
+ 12622 12623
= 12624 1
+ 11940 12620
+ 11965 12623
= 12627 11989
= 12623 1
* 112 11941
* 1 12630
* 127 11966
* 5 12632
= 12633 59
= 12632 1
* 490 112
* 11934 127
= 12637 11802
refl 12636
law 12639
subst 12638 490 11941 12335 12640
= 1 12637
* 11934 1
* 127 434
= 12643 12644
all 11824
spec 86 112 1711
spec 12646 17 12647
spec 12645 112 12648
subst 12642 12636 12630 12649 12640
subst 12635 12636 12182 12641 12650
subst 12635 12182 11944 12196 12651
refl 12631
law 12653
subst 12634 12630 11944 12652 12654
* 12434 1
* 5 11810
= 12656 12657
spec 85 112 11807
spec 12658 11941 12659
subst 12629 12631 11945 12655 12660
refl 12626
law 12662
subst 12628 12620 11945 12661 12663
+ 1 12623
= 12624 12665
= 12622 1
* 1 148
* 5 146
= 12669 59
spec 12333 5 12334
refl 12668
law 12672
subst 12670 148 11939 12671 12673
spec 12658 5 12659
subst 12667 12668 11940 12674 12675
refl 12621
law 12677
subst 12666 12619 11940 12676 12678
subst 12625 12626 12584 12664 12679
* 12434 25
+ 12622 12656
= 12681 12682
* 17 273
* 12684 8
* 12684 5
* 12684 1
+ 12686 12687
= 12685 12688
all 12689
spec 74 12430 1711
spec 12690 5 12691
spec 12683 11941 12692
subst 12618 12621 12584 12680 12693
refl 12615
law 12695
subst 12617 12609 12584 12694 12696
+ 1 12612
= 12613 12698
refl 12610
law 12700
subst 12699 12324 12314 12329 12701
subst 12614 12615 12585 12697 12702
* 12435 1
+ 59 12656
= 12704 12705
spec 79 12430 11392
spec 12706 12006 12707
subst 12583 12610 12585 12703 12708
subst 12583 12585 12440 12608 12709
refl 12580
law 12711
subst 12582 12574 12440 12710 12712
+ 1 12577
= 12578 12714
= 12576 1
* 51 11941
+ 228 12717
* 51 11966
+ 6566 12719
= 12720 1
+ 5 12717
+ 17 12719
= 12723 25
spec 56 11941 1711
refl 12722
law 12726
subst 12724 12717 11941 12725 12727
+ 1 12719
= 12720 12729
spec 56 5 1711
refl 12718
law 12732
subst 12730 228 5 12731 12733
subst 12721 12722 12006 12728 12734
* 51 25
+ 6566 55
= 12736 12737
* 51 8
+ 228 55
= 12739 12740
all 12741
spec 74 51 1711
spec 12742 5 12743
spec 12738 11941 12744
subst 12716 12718 12006 12735 12745
refl 12575
law 12747
subst 12715 12573 12006 12746 12748
subst 12579 12580 12441 12713 12749
* 12436 1
+ 55 12704
= 12751 12752
spec 11482 12431 11483
spec 12753 12006 12754
subst 12438 12575 12441 12750 12755
subst 12438 12441 12361 12572 12756
* 12432 580
* 12436 11935
= 12759 12751
refl 12758
law 12761
subst 12760 580 12006 12339 12762
* 1 11935
= 11936 12764
= 785 1
+ 12431 51
+ 12435 51
= 12768 1
+ 51 12430
+ 1 12770
+ 5 227
+ 51 8
= 12772 12773
spec 34 1 1711
spec 33 51 12775
spec 12774 12430 12776
+ 12430 51
+ 1 12778
+ 12434 51
+ 5 12780
= 12781 8
+ 12434 1
+ 1 12434
= 12783 12784
spec 15 12430 1711
spec 12785 51 12786
refl 12779
law 12788
subst 12782 12778 12770 12787 12789
+ 12435 1
+ 5 12783
= 12791 12792
spec 22 12430 11262
spec 12793 51 12794
subst 12769 12779 12771 12790 12795
subst 12769 12771 12432 12777 12796
s 12431
= 1 12768
+ 12431 0
s 12800
+ 12435 0
s 12802
= 12803 193
add0 12431
law 12805
refl 12801
law 12807
subst 12804 12800 12431 12806 12808
addS 12431 0
law 12810
subst 12769 12801 12798 12809 12811
refl 12767
law 12813
subst 12799 12767 12798 12812 12814
= 785 193
= 687 1
* 2478 1
* 4091 5
= 12819 1
+ 55 434
+ 228 12157
= 12822 1
+ 1 434
+ 5 12157
= 12825 8
spec 12333 1 12334
refl 12824
law 12828
subst 12826 434 12430 12827 12829
+ 1 12157
= 12822 12831
refl 12821
law 12833
subst 12832 55 1 11869 12834
subst 12823 12824 12431 12830 12835
* 4091 1
+ 55 11810
= 12837 12838
spec 11482 112 11483
spec 12839 1 12840
subst 12820 12821 12431 12836 12841
= 687 64
refl 369
law 12844
subst 12843 260 2478 2513 12845
subst 12817 12818 12431 12842 12846
refl 579
law 12848
subst 12816 369 12431 12847 12849
subst 12766 12798 12767 12815 12850
subst 12766 12767 12432 12797 12851
refl 581
law 12853
subst 12765 579 12432 12852 12854
subst 12429 12758 12433 12763 12855
subst 12429 12433 12361 12757 12856
refl 582
law 12858
subst 12428 581 12361 12857 12859
subst 11938 12362 11951 12427 12860
subst 11938 11951 586 12357 12861
gen 12862
gen 12863
gen 12864
gen 12865
mp 591 11933 12866
intro 12867
imp 560 10706
all 12869
imp 12870 89
all 12871
imp 12872 89
imp 204 12873
all 12874
spec 12874 1 1711
spec 92 1 1711
mp 92 12876 12877
intro 12878
imp 368 10706
all 12880
imp 12881 89
all 12882
imp 12883 89
imp 219 12884
imp 12874 12885
all 12886
= 7 0
imp 12888 89
all 12889
imp 12890 89
imp 12891 569
all 12892
imp 12893 89
all 12894
imp 12895 89
imp 97 12896
ind 12874
* 6 112
s 12899
* 12900 1
* 384 0
s 12902
= 12901 12903
imp 12904 89
all 12905
imp 12906 89
imp 12891 12907
all 12908
spec 12894 0 1711
spec 181 1 1711
imp 97 186
imp 9298 12912
imp 108 1646
imp 2430 12914
all 12915
spec 125 193 1711
spec 12916 0 12917
spec 12913 1 12918
mp 12891 12919 1711
mp 97 12920 4237
mp 180 12911 12921
intro 12922
dne 12923
intro 12924
gen 12925
mp 12909 12910 12926
intro 12927
intro 12928
mp 12897 12898 12929
spec 9941 5 9942
mp 102 12931 9944
mp 219 12932 1711
mp 204 1711 12933
= 7 680
imp 12935 89
all 12936
imp 12937 89
* 9423 17
s 12939
= 10716 12940
imp 12941 89
all 12942
imp 12943 89
imp 12938 12944
all 12945
imp 12946 89
all 12947
imp 12948 89
* 521 5
= 12950 10896
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
* 636 5
= 12957 10907
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 2346 12964
imp 2560 12965
imp 9421 12966
imp 9414 12967
imp 3190 9471
imp 425 12969
all 12970
* 804 5
s 10932
= 12972 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 219 12980
imp 3294 12981
imp 12971 12982
imp 9467 12983
all 12984
= 227 641
imp 12986 89
all 12987
imp 12988 89
= 59 809
imp 12990 89
all 12991
imp 12992 89
imp 505 12993
imp 425 12994
all 12995
* 837 5
* 7115 1
s 12998
= 12997 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 219 13006
imp 516 13007
imp 12996 13008
imp 12989 13009
all 13010
all 13011
spec 537 112 1711
spec 13012 17 13013
spec 12985 17 13014
spec 12968 5 13015
mp 501 13016 1711
mp 512 13017 1711
mp 3172 13018 3237
mp 859 13019 1711
= 7 682
imp 13021 89
all 13022
imp 13023 89
* 11025 17
s 13025
= 11057 13026
imp 13027 89
all 13028
imp 13029 89
imp 13024 13030
all 13031
imp 13032 89
all 13033
imp 13034 89
= 7 1147
imp 13036 89
all 13037
imp 13038 89
* 9691 1
* 9722 17
s 13041
= 13040 13042
imp 13043 89
all 13044
imp 13045 89
imp 13039 13046
all 13047
imp 13048 89
all 13049
imp 13050 89
* 127 13026
+ 13052 17
* 11025 13053
s 13054
= 11057 13055
imp 13056 89
all 13057
imp 13058 89
imp 13024 13059
all 13060
* 17 10896
+ 13062 1
spec 13049 13063 1711
* 837 1
= 13065 5
imp 13066 89
all 13067
imp 13068 89
s 11133
* 10765 13070
* 112 13070
+ 13072 5
* 9423 13073
s 13074
= 1 13055
* 11025 1
s 13077
* 127 13078
+ 13079 1
* 11025 13080
s 13081
* 11027 13078
= 13082 13083
* 9722 1
s 13085
* 5 13086
+ 13087 1
* 9722 13088
s 13089
* 9722 5
s 13091
* 13092 13086
= 13090 13093
all 13094
spec 548 9423 1711
spec 13095 112 13096
spec 13084 5 13097
refl 13075
law 13099
subst 13076 13075 13071 13098 13100
imp 5005 89
* 11027 13026
= 11057 13103
imp 13104 89
all 13105
imp 13106 89
* 9722 273
s 13108
= 13065 13109
imp 13110 89
all 13111
imp 13112 89
* 13109 5
= 13065 13114
imp 13115 89
all 13116
imp 13117 89
imp 13113 13118
= 10977 17
imp 13120 89
all 13121
imp 13122 89
= 10977 69
imp 13124 89
all 13125
imp 13126 89
imp 13123 13127
all 13128
* 193 634
s 13130
spec 445 13131 1711
spec 13129 10765 13132
spec 13119 13070 13133
= 7 273
imp 13135 89
all 13136
imp 13137 89
= 13040 13109
imp 13139 89
all 13140
imp 13141 89
imp 11054 13142
spec 13143 1 1711
spec 210 1 1711
spec 209 127 13145
spec 448 1 1711
spec 447 127 13147
mp 13024 13148 1711
mp 1539 13146 13149
mp 13102 13150 1711
mp 13138 13144 13151
mp 11061 13134 13152
mp 13107 1711 13153
intro 13154
* 9722 112
s 13156
* 13109 13157
= 13040 13158
imp 13159 89
all 13160
imp 13161 89
subst 1842 1 127 1711 2055
* 1147 809
s 13164
* 13165 1
= 13166 5
imp 13167 89
all 13168
imp 13169 89
* 13070 10765
= 1 13103
* 11027 1
* 1 11027
= 13173 13174
spec 66 10765 1711
spec 13175 13070 13176
refl 13071
law 13178
subst 13172 13071 13171 13177 13179
* 7066 1
= 13181 13026
imp 13182 89
all 13183
imp 13184 89
= 13166 13157
imp 13186 89
all 13187
imp 13188 89
* 13157 5
= 13166 13190
imp 13191 89
all 13192
imp 13193 89
imp 13189 13194
* 877 842
s 13196
* 13197 1
= 13198 17
imp 13199 89
all 13200
imp 13201 89
= 13198 69
imp 13203 89
all 13204
imp 13205 89
imp 13202 13206
all 13207
spec 445 7014 1711
spec 13208 13070 13209
spec 13195 10765 13210
* 7014 17
= 13212 13070
spec 13183 17 1711
mp 13213 13214 1711
intro 13215
mp 13185 13211 13216
subst 13170 13171 13071 13180 13217
subst 13162 127 1 13163 13218
mp 13107 1711 13219
intro 13220
mp 13102 13155 13221
intro 13222
dne 13223
subst 13069 13071 13075 13101 13224
intro 13225
gen 13226
mp 13061 13064 13227
intro 13228
mp 13051 1711 13229
intro 13230
gen 13231
mp 12953 1711 13232
intro 13233
dne 13234
mp 13035 1711 13235
intro 13236
gen 13237
mp 12956 13020 13238
intro 13239
dne 13240
mp 12949 1711 13241
intro 13242
gen 13243
mp 12872 12934 13244
intro 13245
dne 13246
intro 13247
intro 13248
gen 13249
mp 12887 12930 13250
mp 12875 12879 13251
intro 13252
intro 13253
gen 13254
gen 13255
mp 578 12868 13256
intro 13257
s 148
* 17 13259
+ 13260 5
* 112 13261
s 13262
= 13263 1
* 17 17
* 5 13265
* 1 13266
* 1 17
+ 13268 11963
+ 13267 13269
+ 51 13270
s 490
* 13272 13259
= 1 13273
= 13273 1
+ 51 11963
+ 51 13268
* 13276 13277
+ 51 11941
+ 51 11939
* 13279 13280
= 13281 1
+ 13267 11963
+ 13277 13283
* 5 11944
+ 13285 11941
+ 13280 13286
= 13287 1
+ 13268 13283
+ 51 13289
+ 11939 13286
+ 51 13291
= 13292 227
+ 13285 1
+ 11939 13294
+ 11939 1
+ 13285 13296
= 13295 13297
+ 11964 8
+ 11964 1
+ 5 13300
= 13299 13301
all 13302
spec 34 13268 1711
spec 13303 13267 13304
spec 13298 11963 13305
refl 13290
law 13307
subst 13293 13289 13270 13306 13308
+ 13280 1
+ 51 13296
= 13310 13311
+ 11478 1
= 13313 12773
all 13314
spec 23 51 1711
spec 13315 13268 13316
spec 13312 13283 13317
subst 13288 13290 13271 13309 13318
* 51 13277
* 11963 13277
+ 13320 13321
* 51 13280
* 11941 13280
+ 13323 13324
= 13325 1
+ 13277 13321
+ 13280 13324
= 13328 13310
= 13324 1
+ 11963 13267
+ 11941 1
+ 1 11941
= 13332 13333
spec 15 11963 1711
spec 13334 13267 13335
* 11963 13268
+ 12254 13337
* 11941 51
* 11941 11939
+ 13339 13340
= 13341 1
+ 11963 13337
+ 11941 13340
= 13344 13332
= 13340 1
* 1 13265
* 5 13347
* 5 11943
* 17 13349
= 13350 1
* 64 13265
spec 12263 13265 12264
* 59 13265
* 69 11943
* 1 11943
= 13355 13356
= 70 13268
spec 66 5 1711
spec 13358 1 13359
refl 13354
law 13361
subst 13357 59 64 13360 13362
= 1 13355
* 148 1
* 112 59
= 13365 13366
all 13367
spec 86 5 1711
spec 13368 1 13369
spec 84 13265 13370
subst 13364 13354 13348 13371 13362
subst 13351 13354 13352 13363 13372
subst 13351 13352 13267 13353 13373
* 17 13268
* 5 13375
* 112 11939
* 17 13377
= 13378 70
= 13377 1
* 13268 17
* 11939 1
* 5 434
= 13382 13383
spec 85 17 11807
spec 13384 17 13385
* 70 17
* 148 112
= 13388 12430
= 434 12430
spec 66 17 1711
spec 13390 1 13391
refl 13387
law 13393
subst 13389 70 13268 13392 13394
= 1 13388
spec 12193 1 12194
spec 13367 17 13397
subst 13396 13387 13375 13398 13394
subst 13380 13387 13381 13395 13399
subst 13380 13381 13347 13386 13400
refl 13376
law 13402
subst 13379 13375 13347 13401 13403
* 17 434
= 12281 13405
spec 13368 17 13369
spec 13406 13268 13407
subst 13346 13376 13348 13404 13408
subst 13346 13348 13267 13374 13409
refl 13343
law 13411
subst 13345 13337 13267 13410 13412
+ 1 13340
= 13341 13414
spec 53 11963 1711
refl 13338
law 13417
subst 13415 12254 11963 13416 13418
subst 13342 13343 13331 13413 13419
* 11941 227
+ 13339 12281
= 13421 13422
* 11966 8
* 11966 5
+ 13425 12187
= 13424 13426
all 13427
spec 74 11963 1711
spec 13428 51 13429
spec 13423 13268 13430
subst 13330 13338 13331 13420 13431
subst 13330 13331 13283 13336 13432
refl 13327
law 13434
subst 13329 13321 13283 13433 13435
+ 1 13324
= 13325 13437
= 13323 1
* 51 51
* 51 13268
+ 13440 13441
* 51 11939
+ 13440 13443
= 13444 1
+ 51 13441
+ 51 13443
= 13447 227
spec 56 13268 1711
refl 13446
law 13450
subst 13448 13441 13268 13449 13451
+ 1 13443
= 13444 13453
spec 56 51 1711
refl 13442
law 13456
subst 13454 13440 51 13455 13457
subst 13445 13446 13277 13452 13458
* 51 227
+ 13440 55
= 13460 13461
spec 12742 51 12743
spec 13462 13268 13463
subst 13439 13442 13277 13459 13464
refl 13322
law 13466
subst 13438 13320 13277 13465 13467
subst 13326 13327 13284 13436 13468
* 13279 1
+ 55 12281
= 13470 13471
spec 11482 11963 11483
spec 13472 13277 13473
subst 13282 13322 13284 13469 13474
subst 13282 13284 13271 13319 13475
* 13276 539
* 13279 13259
= 13478 13470
= 13259 1
+ 13268 51
+ 1 11939
= 13296 13482
spec 15 13268 1711
spec 13483 51 13484
s 13268
+ 11939 51
= 1 13487
= 13487 1
+ 13268 0
s 13490
+ 11939 0
s 13492
= 13493 193
add0 13268
law 13495
refl 13491
law 13497
subst 13494 13490 13268 13496 13498
addS 13268 0
law 13500
subst 13489 13491 13486 13499 13501
refl 13481
law 13503
subst 13488 13481 13486 13502 13504
= 13259 193
refl 539
law 13507
subst 13506 70 13268 13392 13508
subst 13480 13486 13481 13505 13509
subst 13480 13481 13277 13485 13510
refl 13477
law 13512
subst 13479 539 13277 13511 13513
* 1 13259
= 13273 13515
= 13272 1
+ 11963 51
spec 13334 51 13335
s 11963
+ 11941 51
= 1 13521
= 13521 1
+ 11963 0
s 13524
+ 11941 0
s 13526
= 13527 193
add0 11963
law 13529
refl 13525
law 13531
subst 13528 13524 11963 13530 13532
addS 11963 0
law 13534
subst 13523 13525 13520 13533 13535
refl 13518
law 13537
subst 13522 13518 13520 13536 13538
= 13272 193
spec 13390 5 13391
refl 544
law 13542
subst 13540 69 11963 13541 13543
subst 13517 13520 13518 13539 13544
subst 13517 13518 13276 13519 13545
refl 545
law 13547
subst 13516 544 13276 13546 13548
subst 13275 13477 13278 13514 13549
subst 13275 13278 13271 13476 13550
subst 13274 545 13271 13551 13548
+ 13270 51
+ 11939 11941
+ 13285 13554
+ 13555 51
= 13556 1
+ 51 13269
+ 13267 13558
+ 13285 227
+ 51 13294
= 13560 13561
* 17 11969
+ 13563 8
+ 13563 1
+ 5 13565
= 13564 13566
all 13567
spec 34 13267 1711
spec 13568 51 13569
spec 13562 13269 13570
+ 13269 51
+ 13267 13572
+ 13554 51
+ 13285 13574
= 13575 13294
= 13574 1
+ 13268 13276
+ 11939 227
= 13579 13311
spec 13303 51 13304
spec 13580 11963 13581
+ 13268 13518
+ 11939 13521
= 13584 13296
refl 13583
law 13586
subst 13585 13518 13276 13519 13587
+ 13554 1
+ 11939 13332
= 13589 13590
+ 11964 5
+ 13592 1
= 13593 13299
all 13594
spec 23 13268 1711
spec 13595 11963 13596
spec 13591 51 13597
subst 13577 13583 13578 13588 13598
subst 13577 13578 13558 13582 13599
refl 13573
law 13601
subst 13576 13572 13558 13600 13602
+ 13555 1
+ 13285 13589
= 13604 13605
+ 13563 5
+ 13607 1
= 13608 13564
all 13609
spec 23 13267 1711
spec 13610 13269 13611
spec 13606 51 13612
subst 13557 13573 13559 13603 13613
subst 13557 13559 13271 13571 13614
s 13270
= 1 13556
+ 13270 0
s 13618
+ 13555 0
s 13620
= 13621 193
add0 13270
law 13623
refl 13619
law 13625
subst 13622 13618 13270 13624 13626
addS 13270 0
law 13628
subst 13557 13619 13616 13627 13629
refl 13553
law 13631
subst 13617 13553 13616 13630 13632
= 13263 193
= 13262 1
* 1 11963
+ 13636 5
+ 1 13637
* 17 13638
* 5 11941
+ 13640 17
+ 5 13641
* 112 13642
= 13643 1
* 17 13637
+ 70 13645
* 112 13641
+ 148 13647
= 13648 1
+ 13268 13645
+ 11939 13647
= 13651 13296
= 13647 1
* 17 13636
+ 13654 69
* 112 13640
+ 13656 490
= 13657 1
+ 13267 69
+ 13285 490
= 13660 13294
refl 13659
law 13662
subst 13661 69 11963 13541 13663
+ 1 490
= 13657 13665
= 13656 1
* 17 11963
* 1 13668
* 5 12630
= 13670 59
= 12630 1
* 11963 17
spec 13406 17 13407
* 69 17
= 12636 12430
refl 13675
law 13677
subst 13676 69 11963 13541 13678
= 1 12636
* 490 1
* 112 70
= 13681 13682
spec 12193 5 12194
spec 13683 17 13684
subst 13680 13675 13668 13685 13678
subst 13672 13675 13673 13679 13686
subst 13672 13673 13266 13674 13687
refl 13669
law 13689
subst 13671 13668 13266 13688 13690
* 13268 11963
spec 13384 11963 13385
* 70 11963
* 148 11941
= 13695 11942
refl 13694
law 13697
subst 13696 70 13268 13392 13698
= 1 13695
spec 13367 11963 13397
subst 13700 13694 13654 13701 13698
subst 13667 13694 13692 13699 13702
subst 13667 13692 13669 13693 13703
subst 13667 13669 13267 13691 13704
refl 13655
law 13706
subst 13666 13654 13267 13705 13707
subst 13658 13659 13283 13664 13708
+ 13640 1
* 112 13710
+ 13656 434
= 13711 13712
spec 12160 13636 12161
spec 13713 5 13714
subst 13653 13655 13283 13709 13715
refl 13650
law 13717
subst 13652 13645 13283 13716 13718
+ 1 13647
= 13648 13720
refl 13646
law 13722
subst 13721 70 13268 13392 13723
subst 13649 13650 13289 13719 13724
spec 12160 1 12161
spec 11328 13637 13726
subst 13644 13646 13289 13725 13727
subst 13644 13289 13270 13306 13728
= 13262 434
= 13261 1
+ 13637 1
+ 13641 5
= 13733 1
+ 13636 13
+ 13640 8
+ 5 13710
= 13736 13737
* 17 11966
+ 13739 8
+ 13739 1
+ 5 13741
= 13740 13742
all 13743
spec 34 13636 1711
spec 13744 1 13745
spec 13738 5 13746
+ 13636 8
+ 13640 18
= 13749 13710
refl 13748
law 13751
subst 13750 8 13 11519 13752
+ 13641 1
+ 13640 25
= 13754 13755
+ 13739 5
+ 13757 1
= 13758 13740
all 13759
spec 23 13636 1711
spec 13760 5 13761
spec 13756 1 13762
subst 13734 13748 13735 13753 13763
subst 13734 13735 13638 13747 13764
= 13261 13
= 13260 1
* 5 13277
* 17 13280
= 13769 1
+ 5 13636
spec 10681 13636 10682
* 5 13268
+ 11312 13773
* 17 11939
+ 11315 13775
= 13776 1
+ 5 13773
+ 17 13775
= 13779 25
= 13775 1
* 64 17
spec 12263 17 12264
* 59 17
* 69 112
= 13785 12430
refl 13784
law 13787
subst 13786 59 64 13360 13788
= 1 13785
spec 84 17 13370
subst 13790 13784 13773 13791 13788
subst 13781 13784 13782 13789 13792
subst 13781 13782 13636 13783 13793
refl 13778
law 13795
subst 13780 13773 13636 13794 13796
+ 1 13775
= 13776 13798
refl 13774
law 13800
subst 13799 11312 5 11338 13801
subst 13777 13778 13771 13797 13802
spec 11345 13268 11346
subst 13770 13774 13771 13803 13804
subst 13770 13771 13637 13772 13805
= 13260 70
refl 540
law 13808
subst 13807 539 13277 13511 13809
subst 13767 13768 13637 13806 13810
refl 541
law 13812
subst 13766 540 13637 13811 13813
subst 13731 13732 13638 13765 13814
refl 542
law 13816
subst 13730 541 13638 13815 13817
subst 13635 13639 13270 13729 13818
refl 543
law 13820
subst 13634 542 13270 13819 13821
subst 13264 13616 13553 13633 13822
subst 13264 13553 13271 13615 13823
subst 13264 13271 545 13552 13824
gen 13825
gen 13826
gen 13827
mp 549 13258 13828
intro 13829
* 5657 5
* 7014 1
s 13832
= 13831 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
= 58 273
imp 13841 89
all 13842
spec 9420 193 1711
spec 340 1 1711
mp 340 13844 13845
= 113 127
imp 13847 89
all 13848
imp 13849 89
imp 754 186
imp 9260 13851
spec 12916 17 12917
spec 13852 112 13853
+ 193 5
= 13855 17
spec 558 5 1711
+ 6 17
= 13858 1
+ 51 13
+ 168 5
= 1 13861
= 13861 1
+ 4151 5
= 13864 1
+ 51 18
= 13866 227
refl 12773
law 13868
subst 13867 8 13 11519 13869
+ 4151 1
+ 51 25
= 13871 13872
spec 13315 5 13316
spec 13873 1 13874
subst 13865 12773 13860 13870 13875
= 13861 13
spec 10681 51 10682
= 1 2186
= 2186 1
= 4179 193
add0 5
law 13882
refl 2223
law 13884
subst 13881 2222 5 13883 13885
addS 5 0
law 13887
subst 13880 2223 6 13886 13888
refl 1614
law 13890
subst 13879 1614 6 13889 13891
subst 2169 1614 11478 13878 13892
refl 7
law 13894
subst 13877 6 11478 13893 13895
subst 13863 13313 13860 13876 13896
subst 13862 7 13860 13897 13895
+ 227 5
spec 13315 1 13316
spec 13314 5 13900
= 13858 42
refl 13855
law 13903
subst 13902 193 227 2236 13904
subst 13859 13899 13860 13901 13905
subst 13859 13860 7 13898 13906
subst 13859 7 17 1711 13907
mp 13856 13857 13908
intro 13909
mp 560 13854 13910
mp 13850 13911 1711
mp 2346 13846 13912
* 5740 5
s 13181
= 13914 13915
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
* 5657 1
* 5656 5656
* 5656 13924
s 13925
= 13923 13926
imp 13927 89
all 13928
= 227 5656
imp 13930 89
all 13931
imp 13932 89
spec 488 517 1711
= 227 687
imp 13935 89
all 13936
imp 13937 89
imp 425 13938
imp 10844 13939
spec 432 168 1711
spec 13940 273 13941
mp 2384 13942 10875
mp 9467 13943 1711
mp 13933 13934 13944
* 5794 5
s 13166
= 13946 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
* 680 17
* 680 5739
* 13955 13956
+ 13957 5
* 5740 13958
= 13959 13915
imp 13960 89
all 13961
imp 13962 89
* 260 5656
* 1985 13964
+ 13965 1
spec 13952 13966 1711
* 5657 13966
* 7014 13965
s 13969
= 13968 13970
spec 13961 13965 1711
= 13959 1
* 5657 13965
+ 13974 13923
* 5740 13957
+ 13976 13914
= 13977 1
+ 13974 13926
* 5739 5739
* 5739 13980
s 13981
+ 13976 13982
= 13983 1
* 635 13965
s 13985
+ 13974 13986
* 7610 13957
s 13988
+ 13976 13989
= 13990 1
+ 5657 635
* 13992 13965
s 13993
+ 5740 7610
* 13995 13957
s 13996
* 1 13957
s 13998
= 13997 13999
= 1 7066
= 7066 1
+ 260 168
* 14003 634
s 14004
+ 680 260
* 14006 641
s 14007
= 14008 1
+ 5656 635
s 14010
= 1 13995
+ 5740 1
+ 5739 1
s 14014
= 14013 14015
spec 11 5656 1711
spec 14016 635 14017
refl 13992
law 14019
subst 14012 13992 14011 14018 14020
= 14008 193
* 14006 1
+ 690 369
= 14023 14024
+ 682 5
* 14026 1
+ 10152 59
= 14027 14028
all 14029
spec 80 260 1711
spec 14030 168 14031
spec 14025 634 14032
refl 14005
law 14034
subst 14022 14004 14010 14033 14035
subst 14009 14011 13992 14021 14036
* 1 641
s 14038
= 7066 14039
+ 260 17
s 14041
= 1 14006
addS 260 17
law 14044
refl 14003
law 14046
subst 14043 14003 14042 14045 14047
+ 680 112
= 1 14049
refl 14041
law 14051
subst 14050 14041 127 1711 14052
subst 2885 127 14041 14053 2887
subst 11490 14042 14003 14048 14054
refl 7014
law 14056
subst 14040 680 14003 14055 14057
subst 14002 14005 13992 14037 14058
subst 14001 7014 13992 14059 14057
refl 13994
law 14061
subst 14000 13992 7014 14060 14062
+ 13974 13985
s 14064
+ 13976 13988
s 14066
= 14067 193
= 1 13996
* 13995 1
* 5740 1
* 7610 1
+ 14071 14072
= 14070 14073
+ 5794 5
* 14075 1
* 5794 1
+ 14077 59
= 14076 14078
all 14079
spec 80 5657 1711
spec 14080 635 14081
spec 14074 13965 14082
refl 13993
law 14084
subst 14069 13993 14064 14083 14085
refl 14065
law 14087
subst 14068 14064 13993 14086 14088
addS 13974 13985
law 14090
subst 13991 14065 13994 14089 14091
subst 13991 13994 13970 14063 14092
+ 13976 193
= 13983 14094
= 1 13988
= 13988 1
* 168 1985
* 634 13964
* 14098 14099
* 641 13956
* 1 14101
= 14102 13981
* 260 13955
= 1 14104
= 14104 1
* 168 5
* 260 14107
* 260 17
* 680 14109
= 14110 690
refl 14108
law 14112
subst 14111 14107 634 1711 14113
+ 13640 11939
+ 11963 14115
+ 5 14116
= 1 14110
= 14110 1
+ 5 11963
* 2478 14120
* 4091 11946
= 14122 1
+ 14120 14115
+ 11946 1
+ 17 13332
= 14125 14126
spec 11219 11963 11220
spec 14127 14115 14128
* 51 14120
* 112 14120
+ 14130 14131
* 51 11946
* 127 11946
+ 14133 14134
= 14135 1
+ 14120 14131
+ 11946 14134
= 14138 14125
= 14134 1
+ 11939 13640
+ 1 11964
= 13300 14142
spec 15 11939 1711
spec 14143 13640 14144
* 112 11963
+ 148 14146
* 127 11941
+ 146 14148
= 14149 1
+ 11939 14146
+ 11964 14148
= 14152 13300
= 14148 1
* 5 490
* 17 11934
= 14156 70
refl 14155
law 14158
subst 14157 490 11941 12335 14159
* 11939 17
* 11964 1
* 17 11810
= 14162 14163
spec 13368 112 13369
spec 14164 17 14165
* 148 17
* 146 112
= 14168 12430
refl 14167
law 14170
subst 14169 148 11939 12671 14171
= 1 14168
* 146 1
* 127 70
= 14174 14175
spec 12646 5 12647
spec 14176 17 14177
subst 14173 14167 14146 14178 14171
subst 14154 14167 14161 14172 14179
subst 14154 14161 14155 14166 14180
subst 14154 14155 13640 14160 14181
refl 14151
law 14183
subst 14153 14146 13640 14182 14184
+ 1 14148
= 14149 14186
refl 14147
law 14188
subst 14187 148 11939 12671 14189
subst 14150 14151 14141 14185 14190
* 127 25
+ 146 11810
= 14192 14193
* 273 8
+ 11812 11475
= 14195 14196
all 14197
spec 74 112 1711
spec 14198 5 14199
spec 14194 11963 14200
subst 14140 14147 14141 14191 14201
subst 14140 14141 14115 14145 14202
refl 14137
law 14204
subst 14139 14131 14115 14203 14205
+ 1 14134
= 14135 14207
= 14133 1
* 51 11963
+ 228 14210
+ 6566 12717
= 14212 1
+ 5 14210
+ 17 12717
= 14215 25
spec 56 11963 1711
refl 14214
law 14218
subst 14216 14210 11963 14217 14219
+ 1 12717
= 14212 14221
refl 14211
law 14223
subst 14222 228 5 12731 14224
subst 14213 14214 14120 14220 14225
spec 12738 11963 12744
subst 14209 14211 14120 14226 14227
refl 14132
law 14229
subst 14208 14130 14120 14228 14230
subst 14136 14137 14124 14206 14231
spec 12839 14120 12840
subst 14123 14132 14124 14232 14233
subst 14123 14124 14117 14129 14234
* 2478 14107
* 4091 14109
= 14237 12837
= 14109 1
* 4151 5
* 2478 17
= 14241 1
+ 228 69
+ 6566 490
= 14244 1
+ 5 69
+ 17 490
= 14247 25
refl 14246
law 14249
subst 14248 69 11963 13541 14250
= 14244 13665
refl 14243
law 14253
subst 14252 228 5 12731 14254
subst 14245 14246 14120 14251 14255
= 12818 12821
spec 11482 17 11483
spec 14257 5 14258
subst 14242 14243 14120 14256 14259
= 14109 13268
refl 14107
law 14262
subst 14261 168 4151 4190 14263
subst 14239 14240 14120 14260 14264
refl 14236
law 14266
subst 14238 14107 14120 14265 14267
* 1 14109
= 14110 14269
subst 14270 260 2478 2513 14113
subst 14119 14236 14121 14268 14271
subst 14119 14121 14117 14235 14272
subst 14118 14108 14117 14273 14113
+ 5 11939
* 4151 14275
+ 17 11964
* 2478 14277
= 14278 1
+ 11963 13640
+ 14275 14280
+ 11941 13739
+ 14277 14282
= 14283 1
+ 11939 14280
+ 5 14285
+ 11964 14282
+ 17 14287
= 14288 25
= 14287 1
+ 11963 14141
+ 11964 13739
+ 11941 14292
= 14293 13332
refl 14291
law 14295
subst 14294 14141 14115 14145 14296
+ 11964 13332
+ 11941 13300
= 14298 14299
+ 12073 8
+ 12073 1
+ 5 14302
= 14301 14303
all 14304
spec 34 11939 1711
spec 14305 11963 14306
spec 14300 13640 14307
subst 14290 14291 14116 14297 14308
refl 14286
law 14310
subst 14289 14285 14116 14309 14311
+ 14277 1
+ 17 13300
= 14313 14314
spec 11219 11939 11220
spec 14315 14280 14316
subst 14284 14286 14117 14312 14317
* 51 14275
* 17 14275
+ 14319 14320
* 51 14277
* 112 14277
+ 14322 14323
= 14324 1
+ 14275 14320
+ 14277 14323
= 14327 14313
= 14323 1
+ 69 13775
* 112 11964
+ 490 14331
= 14332 1
+ 11963 13775
+ 11941 14331
= 14335 13332
= 14331 1
* 11963 112
spec 13406 112 13407
* 490 127
= 14340 11802
refl 13785
law 14342
subst 14341 69 11963 13541 14343
= 1 14340
spec 13683 112 13684
subst 14345 13785 13775 14346 14343
subst 14337 13785 14338 14344 14347
subst 14337 14338 13640 14339 14348
refl 14334
law 14350
subst 14336 13775 13640 14349 14351
+ 1 14331
= 14332 14353
refl 14330
law 14355
subst 14354 69 11963 13541 14356
subst 14333 14334 14280 14352 14357
* 112 25
+ 490 434
= 14359 14360
spec 12160 5 12161
spec 14361 11939 14362
subst 14329 14330 14280 14358 14363
refl 14326
law 14365
subst 14328 14320 14280 14364 14366
+ 1 14323
= 14324 14368
= 14322 1
+ 228 13443
* 51 11964
+ 6566 14372
= 14373 1
+ 5 13443
+ 17 14372
= 14376 25
spec 56 11939 1711
refl 14375
law 14379
subst 14377 13443 11939 14378 14380
+ 1 14372
= 14373 14382
refl 14371
law 14384
subst 14383 228 5 12731 14385
subst 14374 14375 14275 14381 14386
spec 12738 11939 12744
subst 14370 14371 14275 14387 14388
refl 14321
law 14390
subst 14369 14319 14275 14389 14391
subst 14325 14326 14281 14367 14392
spec 14257 14275 14258
subst 14279 14321 14281 14393 14394
subst 14279 14281 14117 14318 14395
* 4151 1985
* 2478 13955
= 14398 12818
= 13955 1
* 2478 5
* 4091 17
= 14402 1
+ 228 148
+ 6566 146
= 14405 1
+ 5 148
+ 17 146
= 14408 25
refl 14407
law 14410
subst 14409 148 11939 12671 14411
+ 1 146
= 14405 14413
refl 14404
law 14415
subst 14414 228 5 12731 14416
subst 14406 14407 14275 14412 14417
spec 12839 5 12840
subst 14403 14404 14275 14418 14419
= 13955 13268
refl 1985
law 14422
subst 14421 260 2478 2513 14423
subst 14400 14401 14275 14420 14424
refl 14397
law 14426
subst 14399 1985 14275 14425 14427
* 1 13955
= 14104 14429
refl 14098
law 14431
subst 14430 168 4151 4190 14432
subst 14106 14397 14276 14428 14433
subst 14106 14276 14117 14396 14434
subst 14106 14117 14108 14274 14435
subst 14106 14108 5656 14114 14436
subst 14105 14098 5656 14437 14432
* 5739 1
= 14439 13981
= 1 14101
= 14101 1
* 634 260
* 14443 5656
* 641 680
* 14445 5739
* 1 5739
= 14446 14447
* 641 1
= 14449 14038
spec 66 634 1711
spec 14450 260 14451
refl 14444
law 14453
subst 14448 14443 5656 14452 14454
= 1 14446
* 14445 1
* 641 690
= 14457 14458
* 809 5
* 14460 1
* 809 59
= 14461 14462
all 14463
spec 86 634 1711
spec 14464 260 14465
spec 14459 5656 14466
subst 14456 14444 14099 14467 14454
subst 14442 14444 13924 14455 14468
refl 14099
law 14470
subst 14441 14099 13924 14469 14471
refl 13925
law 14473
subst 14440 13924 14099 14472 14474
subst 14103 5656 14098 14438 14475
* 13955 1
* 7610 14477
* 14104 14449
= 14478 14479
* 7629 59
* 809 1
* 687 14482
= 14481 14483
all 14484
* 5435 59
* 925 70
= 14486 14487
all 14488
all 14489
spec 496 168 1711
spec 14490 634 14491
spec 14485 1985 14492
spec 14480 13964 14493
subst 14097 14100 13925 14476 14494
refl 13985
law 14496
subst 14096 13985 13925 14495 14497
refl 13979
law 14499
subst 14095 13925 13985 14498 14500
subst 13984 13987 13970 14093 14501
+ 13976 1
= 13977 14503
refl 13975
law 14505
subst 14504 13923 13926 1711 14506
subst 13978 13979 13970 14502 14507
+ 13957 1
* 5740 14509
+ 13976 14071
= 14510 14511
* 5794 8
+ 13946 14077
= 14513 14514
all 14515
spec 74 5657 1711
spec 14516 13965 14517
spec 14512 1 14518
subst 13973 13975 13970 14508 14519
mp 13971 13972 14520
intro 14521
mp 13963 13967 14522
intro 14523
mp 13954 1711 14524
intro 14525
gen 14526
mp 13929 13945 14527
intro 14528
dne 14529
mp 13922 1711 14530
intro 14531
gen 14532
mp 13843 13913 14533
intro 14534
dne 14535
mp 13840 1711 14536
intro 14537
gen 14538
mp 218 1711 14539
intro 14540
dne 14541
intro 14542
intro 14543
intro 14544
intro 14545
gen 14546
gen 14547
gen 14548
gen 14549
mp 538 13830 14550
intro 14551
* 11934 69
= 14553 1
* 112 83
* 112 69
* 127 14556
= 14557 1
* 112 12262
* 146 148
= 1 14560
spec 14176 70 14177
refl 492
law 14563
subst 14561 492 14559 14562 14564
= 14557 11810
= 14556 1
* 17 148
= 1 14568
= 14568 1
= 14568 70
refl 12262
law 14572
subst 14571 70 13268 13392 14573
subst 14570 13773 13636 13794 14574
subst 14569 12262 13636 14575 14573
* 17 64
= 14146 1
* 1 69
= 14155 59
refl 14579
law 14581
subst 14580 69 11963 13541 14582
* 13268 5
spec 13384 5 13385
* 70 5
= 14167 13268
refl 14586
law 14588
subst 14587 70 13268 13392 14589
= 1 14167
spec 13367 5 13397
subst 14591 14586 14577 14592 14589
subst 14578 14586 14584 14590 14593
subst 14578 14584 14579 14585 14594
subst 14578 14579 13636 14583 14595
= 14556 434
refl 83
law 14598
subst 14597 59 64 13360 14599
subst 14567 14577 13636 14596 14600
subst 14567 13636 12262 14576 14601
refl 14555
law 14603
subst 14566 83 12262 14602 14604
subst 14558 14559 492 14565 14605
spec 12645 59 12648
subst 14554 14555 492 14606 14607
gen 14608
gen 14609
gen 14610
gen 14611
mp 497 14552 14612
intro 14613
spec 479 1 1711
mp 425 14615 1711
* 168 1
* 17 13265
s 14618
= 14617 14619
imp 14620 89
all 14621
imp 14622 89
s 59
* 6 14624
= 14625 483
spec 14621 14624 1711
s 64
* 193 14628
* 1 1
* 1 14630
s 14631
= 14629 14632
subst 1948 5 193 1711 2018
* 6 5
s 14635
* 2884 14636
= 14637 1
+ 14630 14631
+ 14630 14639
+ 14630 14640
+ 1 14641
+ 1 14642
+ 1 14643
+ 51 14644
+ 51 14645
* 193 193
* 193 14647
s 14648
* 6 6
* 6 14650
s 14651
= 1 14652
= 14652 1
+ 14645 51
+ 481 482
+ 481 14656
+ 481 14657
+ 5 14658
+ 5 14659
+ 5 14660
+ 51 14661
+ 14662 51
= 14663 1
+ 14644 51
+ 51 14665
+ 14661 51
+ 51 14667
= 14668 227
= 14667 1
+ 51 14643
+ 1 14671
spec 12774 14643 12776
+ 14643 51
+ 1 14674
+ 14660 51
+ 5 14676
= 14677 8
= 14676 1
+ 51 14642
+ 1 14680
spec 12774 14642 12776
+ 14642 51
+ 1 14683
+ 14659 51
+ 5 14685
= 14686 8
= 14685 1
+ 51 14641
+ 1 14689
spec 12774 14641 12776
+ 14641 51
+ 1 14692
+ 14658 51
+ 5 14694
= 14695 8
= 14694 1
+ 51 14640
+ 14630 14698
+ 481 227
+ 481 1
+ 51 14701
= 14700 14702
+ 13265 8
+ 13265 1
+ 5 14705
= 14704 14706
all 14707
spec 34 14630 1711
spec 14708 51 14709
spec 14703 14640 14710
+ 14640 51
+ 14630 14712
+ 14657 51
+ 481 14714
= 14715 14701
= 14714 1
+ 51 14639
+ 14630 14718
spec 14703 14639 14710
+ 14639 51
+ 14630 14721
+ 14656 51
+ 481 14723
= 14724 14701
= 14723 1
+ 51 14631
+ 14630 14727
spec 14703 14631 14710
+ 14631 51
+ 14630 14730
+ 482 51
+ 481 14732
= 14733 14701
+ 482 1
+ 1 482
= 14735 14736
spec 15 14631 1711
spec 14737 51 14738
refl 14731
law 14740
subst 14734 14730 14727 14739 14741
+ 14656 1
+ 481 14735
= 14743 14744
+ 13265 5
+ 14746 1
= 14747 14704
all 14748
spec 23 14630 1711
spec 14749 14631 14750
spec 14745 51 14751
subst 14726 14731 14728 14742 14752
subst 14726 14728 14718 14729 14753
refl 14722
law 14755
subst 14725 14721 14718 14754 14756
+ 14657 1
+ 481 14743
= 14758 14759
spec 14749 14639 14750
spec 14760 51 14761
subst 14717 14722 14719 14757 14762
subst 14717 14719 14698 14720 14763
refl 14713
law 14765
subst 14716 14712 14698 14764 14766
+ 14658 1
+ 481 14758
= 14768 14769
spec 14749 14640 14750
spec 14770 51 14771
subst 14697 14713 14699 14767 14772
subst 14697 14699 14689 14711 14773
refl 14693
law 14775
subst 14696 14692 14689 14774 14776
+ 14659 1
+ 5 14768
= 14778 14779
spec 22 14641 11262
spec 14780 51 14781
subst 14688 14693 14690 14777 14782
subst 14688 14690 14680 14691 14783
refl 14684
law 14785
subst 14687 14683 14680 14784 14786
+ 14660 1
+ 5 14778
= 14788 14789
spec 22 14642 11262
spec 14790 51 14791
subst 14679 14684 14681 14787 14792
subst 14679 14681 14671 14682 14793
refl 14675
law 14795
subst 14678 14674 14671 14794 14796
+ 14661 1
+ 5 14788
= 14798 14799
spec 22 14643 11262
spec 14800 51 14801
subst 14670 14675 14672 14797 14802
subst 14670 14672 14645 14673 14803
refl 14666
law 14805
subst 14669 14665 14645 14804 14806
+ 14662 1
+ 51 14798
= 14808 14809
spec 13315 14644 13316
spec 14810 51 14811
subst 14664 14666 14646 14807 14812
s 14645
= 1 14663
+ 14645 0
s 14816
+ 14662 0
s 14818
= 14819 193
add0 14645
law 14821
refl 14817
law 14823
subst 14820 14816 14645 14822 14824
addS 14645 0
law 14826
subst 14664 14817 14814 14825 14827
refl 14655
law 14829
subst 14815 14655 14814 14828 14830
= 14652 193
= 14651 1
+ 1 14630
+ 1 14834
+ 51 14835
* 227 14836
+ 5 481
+ 5 14838
+ 51 14839
* 11478 14840
= 14841 1
+ 1 14640
+ 14836 14843
+ 5 14657
+ 14840 14845
= 14846 1
+ 14835 14843
+ 51 14848
+ 14839 14845
+ 51 14850
= 14851 227
= 14850 1
+ 14834 14843
+ 1 14854
+ 14838 14845
+ 5 14856
= 14857 8
= 14856 1
+ 14630 14843
+ 1 14860
+ 481 14845
+ 5 14862
= 14863 8
+ 481 8
+ 5 14701
= 14865 14866
spec 14708 1 14709
spec 14867 14640 14868
refl 14861
law 14870
subst 14864 14860 14642 14869 14871
+ 14838 1
= 14873 14866
spec 22 14630 11262
spec 14874 14843 14875
subst 14859 14861 14643 14872 14876
refl 14855
law 14878
subst 14858 14854 14643 14877 14879
+ 14839 1
+ 5 14873
= 14881 14882
spec 22 14834 11262
spec 14883 14843 14884
subst 14853 14855 14644 14880 14885
refl 14849
law 14887
subst 14852 14848 14644 14886 14888
+ 14840 1
+ 51 14881
= 14890 14891
spec 13315 14835 13316
spec 14892 14843 14893
subst 14847 14849 14645 14889 14894
* 51 14836
* 1 14836
+ 14896 14897
* 51 14840
* 5 14840
+ 14899 14900
= 14901 1
+ 14836 14897
+ 14840 14900
= 14904 14890
= 14900 1
* 1 14835
+ 52 14907
* 5 14839
+ 11312 14909
= 14910 1
+ 1 14907
+ 5 14909
= 14913 8
= 14909 1
* 1 14834
+ 14630 14916
* 5 14838
+ 481 14918
= 14919 14701
* 5 8
+ 481 59
= 14921 14922
spec 73 1 11366
spec 14923 14630 14924
refl 14917
law 14926
subst 14920 14916 14639 14925 14927
spec 14923 14834 14924
subst 14915 14917 14640 14928 14929
refl 14912
law 14931
subst 14914 14907 14640 14930 14932
+ 1 14909
= 14910 14934
refl 14908
law 14936
subst 14935 52 1 11374 14937
subst 14911 14912 14843 14933 14938
spec 11381 14835 11382
subst 14906 14908 14843 14939 14940
refl 14903
law 14942
subst 14905 14897 14843 14941 14943
+ 1 14900
= 14901 14945
= 14899 1
* 51 14835
+ 13440 14948
* 51 14839
+ 13440 14950
= 14951 1
+ 51 14948
+ 51 14950
= 14954 227
= 14950 1
* 51 14834
+ 55 14957
* 51 14838
+ 228 14959
= 14960 1
+ 1 14957
+ 5 14959
= 14963 8
= 14959 1
* 51 14630
+ 55 14966
* 51 481
+ 228 14968
= 14969 1
+ 1 14966
+ 5 14968
= 14972 8
spec 56 14630 1711
refl 14971
law 14975
subst 14973 14966 14630 14974 14976
+ 1 14968
= 14969 14978
refl 14967
law 14980
subst 14979 55 1 11869 14981
subst 14970 14971 14834 14977 14982
spec 12742 1 12743
spec 12741 14630 14984
subst 14965 14967 14834 14983 14985
refl 14962
law 14987
subst 14964 14957 14834 14986 14988
+ 1 14959
= 14960 14990
refl 14958
law 14992
subst 14991 55 1 11869 14993
subst 14961 14962 14835 14989 14994
spec 12741 14834 14984
subst 14956 14958 14835 14995 14996
refl 14953
law 14998
subst 14955 14948 14835 14997 14999
+ 1 14950
= 14951 15001
refl 14949
law 15003
subst 15002 13440 51 13455 15004
subst 14952 14953 14836 15000 15005
spec 13462 14835 13463
subst 14947 14949 14836 15006 15007
refl 14898
law 15009
subst 14946 14896 14836 15008 15010
subst 14902 14903 14844 14944 15011
spec 11482 1 11483
spec 11481 14836 15013
subst 14842 14898 14844 15012 15014
subst 14842 14844 14645 14895 15015
* 227 14647
* 11478 14650
= 15018 11479
= 14650 1
* 227 227
* 11478 11478
= 15022 1
+ 227 14834
spec 13314 14834 13900
* 1 227
+ 13460 15026
* 51 11478
* 5 11478
+ 15028 15029
= 15030 1
+ 227 15026
+ 11478 15029
= 15033 13313
= 15029 1
+ 52 14630
+ 11312 481
+ 1 481
= 15037 15038
refl 15036
law 15040
subst 15039 52 1 11374 15041
spec 11381 1 11382
subst 15035 15036 14834 15042 15043
refl 15032
law 15045
subst 15034 15026 14834 15044 15046
+ 1 15029
= 15030 15048
= 15028 1
+ 13440 228
= 15051 1
+ 51 55
+ 51 228
= 15054 227
refl 15053
law 15056
subst 15055 55 1 11869 15057
+ 1 228
= 15051 15059
refl 13461
law 15061
subst 15060 13440 51 13455 15062
subst 15052 15053 227 15058 15063
spec 13462 1 13463
subst 15050 13461 227 15064 15065
refl 15027
law 15067
subst 15049 13460 227 15066 15068
subst 15031 15032 15024 15047 15069
spec 11481 227 15013
subst 15023 15027 15024 15070 15071
subst 15023 15024 14836 15025 15072
* 227 193
* 11478 6
= 15075 11479
refl 15074
law 15077
subst 15076 193 227 2236 15078
* 1 6
= 14650 15080
refl 14647
law 15082
subst 15081 193 227 2236 15083
subst 15020 15074 15021 15079 15084
subst 15020 15021 14836 15073 15085
refl 15017
law 15087
subst 15019 14647 14836 15086 15088
* 1 14650
= 14651 15090
refl 14648
law 15092
subst 15091 193 227 2236 15093
subst 14833 15017 14837 15089 15094
subst 14833 14837 14645 15016 15095
refl 14649
law 15097
subst 14832 14648 14645 15096 15098
subst 14654 14814 14655 14831 15099
subst 14654 14655 14646 14813 15100
subst 14653 14649 14646 15101 15098
+ 51 227
+ 51 14834
* 15103 15104
+ 51 11478
+ 51 14838
* 15106 15107
= 15108 1
+ 1 14843
+ 51 15110
+ 15104 15111
+ 5 14845
+ 51 15113
+ 15107 15114
= 15115 1
+ 14834 15111
+ 51 15117
+ 14838 15114
+ 51 15119
= 15120 227
= 15119 1
+ 14630 15111
+ 1 15123
+ 481 15114
+ 5 15125
= 15126 8
= 15125 1
+ 14630 15110
+ 51 15129
+ 481 15113
+ 51 15131
= 15132 227
= 15131 1
spec 14867 14843 14868
subst 15134 14861 14643 14872 15135
refl 15130
law 15137
subst 15133 15129 14643 15136 15138
spec 14703 15110 14710
subst 15128 15130 14671 15139 15140
refl 15124
law 15142
subst 15127 15123 14671 15141 15143
spec 14874 15111 14875
subst 15122 15124 14672 15144 15145
subst 15122 14672 14645 14673 15146
refl 15118
law 15148
subst 15121 15117 14645 15147 15149
+ 15107 1
+ 51 14873
= 15151 15152
spec 13315 14834 13316
spec 15153 15111 15154
subst 15116 15118 14646 15150 15155
* 51 15104
* 227 15104
+ 15157 15158
* 51 15107
* 11478 15107
+ 15160 15161
= 15162 1
+ 15104 15158
+ 15107 15161
= 15165 15151
= 15161 1
+ 1 14639
+ 15104 15168
+ 5 14656
+ 15107 15170
= 15171 1
+ 14834 15168
+ 51 15173
+ 14838 15170
+ 51 15175
= 15176 227
= 15175 1
+ 14630 15168
+ 1 15179
+ 481 15170
+ 5 15181
= 15182 8
spec 14867 14639 14868
refl 15180
law 15185
subst 15183 15179 14843 15184 15186
spec 14874 15168 14875
subst 15178 15180 15110 15187 15188
refl 15174
law 15190
subst 15177 15173 15110 15189 15191
spec 15153 15168 15154
subst 15172 15174 15111 15192 15193
* 1 15104
+ 15157 15195
* 5 15107
+ 15160 15197
= 15198 1
+ 15104 15195
+ 15107 15197
= 15201 15151
= 15197 1
+ 52 14916
+ 11312 14918
= 15205 1
+ 1 14916
+ 5 14918
= 15208 8
refl 15207
law 15210
subst 15209 14916 14639 14925 15211
+ 1 14918
= 15205 15213
refl 15204
law 15215
subst 15214 52 1 11374 15216
subst 15206 15207 15168 15212 15217
spec 11381 14834 11382
subst 15203 15204 15168 15218 15219
refl 15200
law 15221
subst 15202 15195 15168 15220 15222
+ 1 15197
= 15198 15224
= 15160 1
+ 13440 14957
+ 13440 14959
= 15228 1
+ 51 14957
+ 51 14959
= 15231 227
refl 15230
law 15233
subst 15232 14957 14834 14986 15234
= 15228 14990
refl 15227
law 15237
subst 15236 13440 51 13455 15238
subst 15229 15230 15104 15235 15239
spec 13462 14834 13463
subst 15226 15227 15104 15240 15241
refl 15196
law 15243
subst 15225 15157 15104 15242 15244
subst 15199 15200 15169 15223 15245
spec 11481 15104 15013
subst 15167 15196 15169 15246 15247
subst 15167 15169 15111 15194 15248
refl 15164
law 15250
subst 15166 15158 15111 15249 15251
+ 1 15161
= 15162 15253
refl 15159
law 15255
subst 15254 15157 15104 15242 15256
subst 15163 15164 15112 15252 15257
* 15106 1
+ 55 11479
= 15259 15260
spec 11482 227 11483
spec 15261 15104 15262
subst 15109 15159 15112 15258 15263
subst 15109 15112 14646 15156 15264
* 193 1
s 15266
* 15103 15267
* 15106 14636
= 15269 15259
= 14636 1
+ 14834 51
+ 14838 51
= 15273 1
+ 51 14630
+ 1 15275
spec 12774 14630 12776
+ 14630 51
+ 1 15278
+ 481 51
+ 5 15280
= 15281 8
= 14701 15038
spec 15 14630 1711
spec 15283 51 15284
refl 15279
law 15286
subst 15282 15278 15275 15285 15287
spec 14874 51 14875
subst 15274 15279 15276 15288 15289
subst 15274 15276 15104 15277 15290
s 14834
= 1 15273
+ 14834 0
s 15294
+ 14838 0
s 15296
= 15297 193
add0 14834
law 15299
refl 15295
law 15301
subst 15298 15294 14834 15300 15302
addS 14834 0
law 15304
subst 15274 15295 15292 15303 15305
refl 15272
law 15307
subst 15293 15272 15292 15306 15308
= 14636 193
= 14635 1
* 227 1
* 11478 5
= 15313 1
+ 55 14630
+ 228 481
= 15316 15038
refl 15315
law 15318
subst 15317 55 1 11869 15319
spec 11481 1 15013
subst 15314 15315 14834 15320 15321
= 14635 64
refl 15266
law 15324
subst 15323 193 227 2236 15325
subst 15311 15312 14834 15322 15326
refl 15267
law 15328
subst 15310 15266 14834 15327 15329
subst 15271 15292 15272 15309 15330
subst 15271 15272 15104 15291 15331
refl 15268
law 15333
subst 15270 15267 15104 15332 15334
* 1 14636
= 14637 15336
s 193
= 2884 1
+ 227 51
+ 11478 51
= 15341 1
+ 51 2198
+ 51 1614
= 15344 227
refl 15343
law 15346
subst 15345 2198 227 2218 15347
spec 13314 51 13900
subst 15342 15343 15103 15348 15349
s 227
= 1 15341
+ 227 0
s 15353
+ 11478 0
s 15355
= 15356 193
add0 227
law 15358
refl 15354
law 15360
subst 15357 15353 227 15359 15361
addS 227 0
law 15363
subst 15342 15354 15351 15362 15364
refl 15340
law 15366
subst 15352 15340 15351 15365 15367
= 2884 193
refl 15338
law 15370
subst 15369 193 227 2236 15371
subst 15339 15351 15340 15368 15372
subst 15339 15340 15103 15350 15373
* 15338 15267
refl 15375
law 15376
subst 15337 15338 15103 15374 15377
subst 14638 15268 15105 15335 15378
subst 14638 15105 14646 15265 15379
subst 14638 14646 14649 15102 15380
subst 14633 193 5 14634 15381
mp 14626 14627 15382
intro 15383
mp 14623 1711 15384
intro 15385
gen 15386
mp 196 14616 15387
intro 15388
dne 15389
intro 15390
gen 15391
mp 489 14614 15392
intro 15393
spec 198 1 1711
imp 425 1923
spec 189 0 1711
spec 15396 1 15397
mp 425 15398 1711
subst 1842 1 0 1711 2055
mp 1922 15399 15400
intro 15401
mp 192 15395 15402
intro 15403
gen 15404
mp 480 15394 15405
intro 15406
imp 1718 464
imp 425 15408
all 15409
imp 15410 468
imp 15411 89
imp 15412 89
imp 425 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 476 15418
all 15419
= 8 0
imp 15421 89
all 15422
imp 15423 89
imp 15424 464
imp 425 15425
all 15426
imp 15427 200
imp 15428 89
imp 15429 89
imp 425 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
ind 476
= 59 168
imp 15437 89
all 15438
imp 15439 89
imp 15424 15440
imp 425 15441
all 15442
imp 102 89
imp 15443 15444
imp 15445 89
imp 15446 89
imp 340 15447
imp 15448 89
spec 15433 193 1711
mp 340 1711 13845
= 227 0
imp 15452 89
all 15453
imp 15454 89
spec 181 0 1711
spec 2418 0 2993
mp 425 15457 1711
mp 15424 15458 1711
mp 15455 15456 15459
intro 15460
dne 15461
intro 15462
intro 15463
gen 15464
mp 15443 1711 15465
mp 102 15466 9944
intro 15467
mp 15446 15451 15468
intro 15469
mp 15449 15450 15470
intro 15471
mp 15435 15436 15472
= 8 680
imp 15474 89
all 15475
imp 15476 89
imp 15477 464
imp 425 15478
all 15479
imp 15480 2342
imp 15481 89
imp 15482 89
imp 425 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
* 5 168
= 227 15489
imp 15490 89
all 15491
imp 15492 89
* 17 260
= 59 15494
imp 15495 89
all 15496
imp 15497 89
imp 1718 15498
imp 425 15499
all 15500
= 113 15489
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
imp 15501 15506
imp 15507 89
imp 15508 89
imp 15493 15509
imp 15510 89
spec 15486 15080 1711
spec 432 1 1711
spec 431 6 15513
mp 425 15514 1711
mp 2380 15515 2389
mp 15493 1711 15516
= 1 168
imp 15518 89
= 70 112
imp 15520 89
all 15521
imp 15522 89
= 70 148
imp 15524 89
all 15525
imp 15526 89
imp 15523 15527
spec 445 1 1711
spec 444 5 15529
spec 15528 168 15530
imp 505 553
imp 425 15532
spec 15533 1 1711
mp 425 15534 1711
spec 447 17 13147
spec 209 168 13145
mp 1718 15537 1711
mp 15519 15538 1711
mp 368 15536 15539
mp 460 15535 15540
mp 464 15531 15541
mp 15498 1711 15542
intro 15543
= 64 15489
spec 15496 5 1711
= 13268 15494
subst 1842 1 168 1711 2055
* 1 260
= 369 15549
spec 66 168 1711
spec 15550 5 15551
subst 15547 168 1 15548 15552
mp 15545 15546 15553
intro 15554
mp 15498 1711 15555
intro 15556
mp 15519 15544 15557
intro 15558
dne 15559
intro 15560
intro 15561
gen 15562
mp 15501 1711 15563
= 8 15489
imp 15565 89
all 15566
imp 15567 89
spec 2320 1 2321
spec 2371 15080 15569
mp 121 15570 1711
spec 455 1 1711
spec 454 6 15572
mp 2380 15573 2389
mp 15568 15571 15574
mp 15505 15564 15575
intro 15576
mp 15508 15517 15577
intro 15578
mp 15511 15512 15579
intro 15580
intro 15581
mp 121 1711 1711
intro 15583
intro 15584
mp 469 1711 15585
intro 15586
dne 15587
mp 121 15582 15588
intro 15589
mp 467 1711 1711
intro 15591
intro 15592
mp 469 1711 15593
intro 15594
dne 15595
mp 467 15590 15596
intro 15597
mp 470 1711 1711
intro 15599
intro 15600
mp 472 1711 15601
intro 15602
dne 15603
mp 470 15598 15604
intro 15605
mp 472 1711 9238
intro 15607
dne 15608
mp 425 15606 15609
intro 15610
mp 473 15611 1711
mp 15488 1711 15612
intro 15613
gen 15614
mp 475 1711 15615
intro 15616
dne 15617
intro 15618
gen 15619
mp 15420 15473 15620
gen 15621
mp 478 15407 15622
intro 15623
+ 11315 1
= 15625 69
imp 15626 89
all 15627
imp 15628 89
= 25 11315
imp 15630 89
all 15631
imp 15632 89
= 113 12146
imp 15634 89
all 15635
imp 15636 89
+ 12146 1
= 15638 5
imp 15639 89
all 15640
imp 15641 89
imp 15642 121
imp 15637 15643
spec 2372 11312 2373
spec 15644 59 15645
= 5 11312
spec 3764 11312 3765
= 1 11315
refl 11312
law 15650
subst 15649 11312 5 11338 15651
mp 15647 15648 15652
mp 15633 15646 15653
= 15638 148
imp 15655 89
all 15656
imp 15657 89
imp 425 15658
imp 3172 15659
= 147 12157
imp 15661 89
all 15662
imp 15663 89
imp 108 15664
imp 2560 15665
all 15666
= 2309 112
imp 15668 89
all 15669
imp 15670 89
* 273 17
+ 15672 1
= 15673 148
imp 15674 89
all 15675
imp 15676 89
imp 108 15677
imp 15671 15678
all 15679
all 15680
spec 157 5 1711
spec 15681 5 15682
spec 15667 51 15683
spec 15660 1 15684
mp 9273 15685 9275
mp 425 15686 1711
mp 15629 15654 15687
intro 15688
gen 15689
gen 15690
mp 456 15624 15691
intro 15692
= 2191 1614
imp 15694 89
all 15695
imp 15696 89
= 4117 18
imp 15698 89
all 15699
imp 15700 89
imp 15701 2369
all 15702
spec 166 5 1711
spec 15703 1 15704
spec 164 51 15705
= 2191 168
imp 15707 89
all 15708
imp 15709 89
+ 2481 1
= 15711 260
imp 15712 89
all 15713
imp 15714 89
= 15711 5
imp 15716 89
all 15717
imp 15718 89
imp 1646 15719
imp 15715 15720
+ 2486 1
= 15722 17
imp 15723 89
all 15724
imp 15725 89
= 15722 5
imp 15727 89
all 15728
imp 15729 89
imp 108 15730
imp 15726 15731
all 15732
spec 125 1614 1711
spec 15733 6 15734
spec 15721 2198 15735
= 1614 6
imp 13880 15719
spec 110 1614 1711
spec 15738 6 15739
subst 15518 6 11478 13893 2174
subst 13880 11478 6 15741 13878
mp 15737 15740 15742
mp 15710 15736 15743
= 7 1614
imp 15745 89
all 15746
imp 15747 89
spec 2145 2198 2154
mp 173 15749 1711
= 193 2198
imp 2216 186
spec 110 193 1711
spec 15752 2198 15753
mp 15751 15754 2279
mp 15748 15750 15755
mp 2185 15744 15756
mp 15697 15706 15757
intro 15758
gen 15759
gen 15760
mp 449 15693 15761
intro 15762
= 11810 490
imp 15764 89
all 15765
imp 15766 89
* 112 64
= 15768 69
spec 15765 64 1711
* 127 11963
= 15771 1
* 434 5
* 12157 17
= 15774 13268
refl 15773
law 15776
subst 15775 434 17 1711 15777
= 1 15774
spec 12646 1 12647
spec 12192 5 15780
subst 15779 15773 15768 15781 15777
subst 15772 15773 69 15778 15782
mp 15769 15770 15783
intro 15784
mp 15767 1711 15785
intro 15786
gen 15787
mp 437 1711 15788
intro 15789
dne 15790
intro 15791
gen 15792
gen 15793
gen 15794
mp 446 15763 15795
intro 15796
+ 13440 1
= 15798 69
imp 15799 89
all 15800
imp 15801 89
= 227 13440
imp 15803 89
all 15804
imp 15805 89
= 15798 5
imp 15807 89
all 15808
imp 15809 89
imp 15810 425
imp 15806 15811
spec 2419 13440 2420
spec 15812 59 15813
= 51 13440
imp 1906 425
spec 110 51 1711
spec 15816 13440 15817
= 1 13440
refl 13440
law 15820
subst 15819 13440 51 13455 15821
mp 15815 15818 15822
mp 15806 15814 15823
= 15798 148
imp 15825 89
all 15826
imp 15827 89
imp 425 15828
imp 615 15829
= 10855 12157
imp 15831 89
all 15832
imp 15833 89
imp 108 15834
imp 501 15835
all 15836
spec 10870 5 10871
spec 15837 51 15838
spec 15830 1 15839
mp 421 15840 1711
mp 425 15841 1711
mp 15802 15824 15842
intro 15843
intro 15844
gen 15845
gen 15846
mp 433 15797 15847
intro 15848
imp 397 89
all 15850
= 9962 17
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 735 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
* 193 5
spec 381 15862 1711
spec 15861 17 15863
imp 743 89
all 15865
imp 15866 89
spec 15865 1 1711
imp 9969 743
* 518 1
+ 15870 5
= 15871 634
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
imp 8949 15876
imp 15877 89
imp 15878 9313
all 15879
= 390 641
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 388 15885
imp 15886 89
= 641 399
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 388 15892
imp 15893 89
imp 15887 15894
all 15895
all 15896
spec 410 112 1711
spec 15897 17 15898
spec 15880 5 15899
spec 15869 1 15900
mp 397 15901 1711
mp 406 15868 15902
intro 15903
mp 15867 1711 15904
intro 15905
gen 15906
mp 15851 15864 15907
intro 15908
dne 15909
gen 15910
gen 15911
gen 15912
mp 417 15849 15913
intro 15914
mp 396 1711 10096
intro 15916
dne 15917
mp 388 1711 15918
mp 394 1711 1711
intro 15920
intro 15921
mp 396 1711 15922
intro 15923
dne 15924
spec 277 1 1711
= 1 10109
subst 15927 390 127 1711 10117
subst 6152 390 399 10118 15928
mp 400 15926 15929
intro 15930
mp 279 1711 15931
intro 15932
gen 15933
mp 393 15925 15934
intro 15935
dne 15936
mp 403 15919 15937
intro 15938
intro 15939
gen 15940
gen 15941
gen 15942
gen 15943
mp 411 15915 15944
intro 15945
= 370 168
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 368 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 380 15956
all 15957
= 7 168
imp 15959 89
all 15960
imp 15961 89
+ 14617 5
= 15963 0
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 15962 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
ind 380
+ 58 0
= 15975 0
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
imp 340 15980
imp 15981 89
spec 15971 0 1711
* 193 0
+ 15984 0
= 15985 0
spec 15977 0 1711
* 6 0
+ 15988 0
= 15989 1
mul0 193
law 15991
add0 15984
law 15993
subst 15990 15984 0 15992 15994
mp 15986 15987 15995
intro 15996
mp 15979 15451 15997
intro 15998
mp 15982 15983 15999
intro 16000
mp 15973 15974 16001
+ 690 5
= 16003 260
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
imp 12938 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
mp 374 1711 1711
intro 16014
intro 16015
mp 376 1711 16016
intro 16017
dne 16018
+ 10152 5
= 16020 680
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 13024 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
= 6 260
imp 16031 89
+ 5931 1
= 16033 680
imp 16034 89
all 16035
imp 16036 89
+ 690 168
= 16038 260
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 16037 16043
imp 16044 89
spec 16028 6 1711
imp 2169 89
= 262 5
imp 16048 89
all 16049
imp 16050 89
imp 16047 16051
imp 1646 16052
spec 210 6 1711
spec 16053 260 16054
mp 9281 16055 1711
mp 16032 16056 1711
mp 16037 1711 16057
+ 369 6
= 16059 168
spec 16040 1 1711
+ 687 168
= 16062 1
s 370
s 10139
= 16065 193
refl 16064
law 16067
subst 16066 370 17 1711 16068
addS 369 5
law 16070
subst 16063 16064 168 16069 16071
mp 16060 16061 16072
intro 16073
mp 16042 16058 16074
intro 16075
mp 16045 16046 16076
intro 16077
mp 16030 1711 16078
intro 16079
+ 690 0
= 16081 260
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 10844 16086
imp 16087 89
spec 16028 0 1711
spec 340 112 1711
mp 10844 1711 16090
* 260 193
+ 16092 0
= 16093 168
spec 16083 193 1711
+ 10570 0
= 16096 1
+ 369 260
= 10415 1
+ 64 1
+ 64 168
= 16100 16101
= 1 680
subst 15518 6 260 1711 2174
refl 260
law 16105
subst 16103 260 6 16104 16106
+ 58 6
refl 16108
law 16109
subst 16102 6 260 16107 16110
subst 16099 16059 168 16072 16111
mulS 260 1
law 16113
add0 16092
law 16115
subst 16097 16092 16098 16114 16116
subst 16097 16098 168 16112 16117
mp 16094 16095 16118
intro 16119
mp 16085 16091 16120
intro 16121
mp 16088 16089 16122
intro 16123
mp 16030 1711 16124
intro 16125
mp 16032 16080 16126
intro 16127
dne 16128
mp 16030 1711 16129
intro 16130
gen 16131
mp 373 16019 16132
intro 16133
dne 16134
intro 16135
mp 376 1711 10306
intro 16137
dne 16138
mp 368 16136 16139
mp 16013 1711 16140
intro 16141
gen 16142
mp 379 1711 16143
intro 16144
dne 16145
intro 16146
gen 16147
mp 15958 16002 16148
gen 16149
mp 382 15946 16150
intro 16151
s 243
s 16153
= 16154 235
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
imp 233 16159
imp 16160 89
= 16154 252
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 250 16166
imp 16167 89
= 16154 275
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 272 16173
imp 16174 89
= 16154 290
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
imp 288 16180
imp 16181 89
= 16154 308
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 306 16187
imp 16188 89
imp 16182 16189
imp 16175 16190
imp 345 16191
all 16192
all 16193
all 16194
imp 16168 89
imp 16195 16196
imp 16197 89
imp 16198 89
imp 16168 16199
imp 16200 89
imp 16201 89
imp 16161 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
spec 362 16154 1711
s 13440
= 227 16209
imp 16210 89
all 16211
imp 16212 89
* 1 16209
+ 16214 0
= 16154 16215
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 16213 16220
imp 16221 89
* 243 51
s 16223
= 244 16224
imp 16225 89
all 16226
imp 16227 89
* 1 16224
+ 16229 51
= 16154 16230
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
imp 16228 16235
imp 16236 89
* 260 51
s 16238
= 169 16239
imp 16240 89
all 16241
imp 16242 89
* 1 16239
+ 16244 17
= 16154 16245
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 16243 16250
imp 16251 89
* 261 51
s 16253
= 7 16254
imp 16255 89
all 16256
imp 16257 89
* 1 16254
+ 16259 5
= 16154 16260
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16258 16265
imp 16266 89
* 300 51
s 16268
= 299 16269
imp 16270 89
all 16271
imp 16272 89
* 1 16269
+ 16274 18
= 16154 16275
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 16273 16280
imp 16281 89
imp 16267 16282
imp 16252 16283
imp 345 16284
all 16285
all 16286
all 16287
imp 16237 89
imp 16288 16289
imp 16290 89
imp 16291 89
imp 16237 16292
imp 16293 89
imp 16294 89
imp 16222 16295
imp 16296 89
spec 16205 51 1711
+ 51 51
= 16299 16209
spec 16211 51 1711
= 1 16209
= 16209 1
= 1 16299
= 16299 1
+ 51 0
s 16306
= 16307 193
add0 51
law 16309
refl 16307
law 16311
subst 16308 16306 51 16310 16312
addS 51 0
law 16314
subst 16305 16307 243 16313 16315
refl 16299
law 16317
subst 16304 16299 243 16316 16318
= 16209 193
refl 16209
law 16321
subst 16320 13440 51 13455 16322
subst 16303 243 16299 16319 16323
subst 16302 16209 16299 16324 16322
mp 16300 16301 16325
intro 16326
mp 16213 1711 16327
* 243 16209
+ 16329 0
= 16154 16330
spec 16217 243 1711
= 16154 1
+ 51 16299
+ 51 16334
= 1 16330
= 16330 1
+ 16335 0
add0 16335
law 16339
= 16330 2220
= 16329 1
* 16299 16299
= 16343 1
+ 16299 16299
+ 16299 1
= 16346 15103
spec 13315 51 13316
spec 16347 16299 16348
* 51 16299
+ 16350 16350
= 16351 1
+ 16299 16350
= 16353 16346
= 16350 1
+ 13440 13440
= 16356 1
+ 51 13440
= 16358 227
refl 16358
law 16360
subst 16359 13440 51 13455 16361
+ 1 13440
= 16356 16363
refl 16356
law 16365
subst 16364 13440 51 13455 16366
subst 16357 16358 16299 16362 16367
spec 13462 51 13463
subst 16355 16356 16299 16368 16369
refl 16353
law 16371
subst 16354 16350 16299 16370 16372
+ 1 16350
= 16351 16374
refl 16351
law 16376
subst 16375 16350 16299 16370 16377
subst 16352 16353 16345 16373 16378
* 16299 1
+ 55 55
= 16380 16381
spec 11482 51 11483
spec 16382 16299 16383
subst 16344 16351 16345 16379 16384
subst 16344 16345 16335 16349 16385
* 16299 16209
= 16387 16380
refl 16387
law 16389
subst 16388 16209 16299 16324 16390
= 16329 16214
refl 16329
law 16393
subst 16392 243 16299 16319 16394
subst 16342 16387 16343 16391 16395
subst 16342 16343 16335 16386 16396
refl 16330
law 16398
subst 16341 16329 16335 16397 16399
subst 16337 16338 16335 16340 16400
subst 16336 16330 16335 16401 16399
+ 16334 51
= 16403 1
+ 16299 51
+ 51 16405
= 16406 227
spec 16347 51 16348
refl 16406
law 16409
subst 16407 16405 16334 16408 16410
+ 16334 1
+ 51 16346
= 16412 16413
spec 13315 16299 13316
spec 16414 51 16415
subst 16404 16406 16335 16411 16416
s 16334
= 1 16403
+ 16334 0
s 16420
= 16421 193
add0 16334
law 16423
refl 16421
law 16425
subst 16422 16420 16334 16424 16426
addS 16334 0
law 16428
subst 16404 16421 16418 16427 16429
refl 16403
law 16431
subst 16419 16403 16418 16430 16432
= 16154 193
= 16153 1
s 16299
= 1 16405
= 16405 1
+ 16299 0
s 16439
= 16440 193
add0 16299
law 16442
refl 16440
law 16444
subst 16441 16439 16299 16443 16445
addS 16299 0
law 16447
subst 16438 16440 16436 16446 16448
refl 16405
law 16450
subst 16437 16405 16436 16449 16451
= 16153 193
refl 16153
law 16454
subst 16453 243 16299 16319 16455
subst 16435 16436 16405 16452 16456
subst 16435 16405 16334 16408 16457
refl 16154
law 16459
subst 16434 16153 16334 16458 16460
subst 16333 16418 16403 16433 16461
subst 16333 16403 16335 16417 16462
subst 16333 16335 16330 16402 16463
mp 16331 16332 16464
intro 16465
mp 16219 16328 16466
intro 16467
mp 16222 1711 16468
+ 243 51
= 16470 16224
spec 16226 51 1711
= 16470 1
= 1 16224
= 16224 1
= 16224 193
= 16223 1
* 16299 51
= 16478 1
spec 16382 51 16383
subst 16479 16356 16299 16368 16480
= 16223 52
refl 16223
law 16483
subst 16482 243 16299 16319 16484
subst 16477 16478 16299 16481 16485
refl 16224
law 16487
subst 16476 16223 16299 16486 16488
subst 16475 16436 16405 16452 16489
subst 16475 16405 16334 16408 16490
subst 16474 16224 16334 16491 16488
= 16470 2198
refl 16470
law 16494
subst 16493 243 16299 16319 16495
subst 16473 16405 16334 16408 16496
subst 16473 16334 16224 16492 16497
mp 16471 16472 16498
intro 16499
mp 16228 1711 16500
* 51 16224
+ 16502 51
= 16154 16503
spec 16232 51 1711
= 1 16503
= 16503 1
= 16503 2198
= 16502 1
* 51 16334
= 16510 1
+ 13440 16350
= 16512 1
+ 51 16350
= 16514 227
refl 16514
law 16516
subst 16515 16350 16299 16370 16517
= 16512 16374
refl 16512
law 16520
subst 16519 13440 51 13455 16521
subst 16513 16514 16334 16518 16522
spec 13462 16299 13463
subst 16511 16512 16334 16523 16524
= 16502 55
refl 16502
law 16527
subst 16526 16224 16334 16491 16528
subst 16509 16510 16334 16525 16529
refl 16503
law 16531
subst 16508 16502 16334 16530 16532
subst 16507 16403 16335 16417 16533
subst 16506 16503 16335 16534 16532
subst 16333 16335 16503 16535 16463
mp 16504 16505 16536
intro 16537
mp 16234 16501 16538
intro 16539
mp 16237 1711 16540
= 262 260
imp 16542 89
all 16543
imp 16544 89
spec 181 168 1711
= 5734 51
imp 16547 89
all 16548
imp 16549 89
imp 425 5917
imp 16550 16551
spec 5930 51 5932
spec 16552 168 16553
mp 345 16554 1711
mp 2384 16555 10875
mp 16545 16546 16556
intro 16557
dne 16558
intro 16559
intro 16560
intro 16561
gen 16562
gen 16563
gen 16564
mp 16288 1711 16565
mp 16237 16566 16540
intro 16567
mp 16291 16541 16568
intro 16569
mp 16294 16469 16570
intro 16571
mp 16297 16298 16572
intro 16573
mp 16207 16208 16574
intro 16575
mp 364 16152 16576
intro 16577
imp 97 340
spec 175 0 1711
spec 16579 1 16580
mp 97 16581 4237
gen 16582
mp 341 16578 16583
intro 16584
imp 266 16191
all 16586
all 16587
all 16588
imp 16161 89
imp 16589 16590
imp 16591 89
imp 16592 89
imp 16168 16593
imp 16594 89
imp 16595 89
imp 16161 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
spec 334 16154 1711
imp 266 16284
all 16603
all 16604
all 16605
imp 16222 89
imp 16606 16607
imp 16608 89
imp 16609 89
imp 16237 16610
imp 16611 89
imp 16612 89
imp 16222 16613
imp 16614 89
spec 16599 51 1711
= 2 260
imp 16617 89
all 16618
imp 16619 89
= 5734 0
imp 16621 89
all 16622
imp 16623 89
imp 97 5917
imp 16624 16625
spec 5930 0 5932
spec 16626 168 16627
mp 266 16628 1711
spec 97 168 1711
mp 16620 16629 16630
mp 16545 16546 16631
intro 16632
dne 16633
intro 16634
intro 16635
intro 16636
gen 16637
gen 16638
gen 16639
mp 16606 1711 16640
mp 16222 16641 16468
intro 16642
mp 16609 16541 16643
intro 16644
mp 16612 16469 16645
intro 16646
mp 16615 16616 16647
intro 16648
mp 16601 16602 16649
intro 16650
mp 336 16585 16651
intro 16652
mp 186 1711 10660
intro 16654
dne 16655
intro 16656
gen 16657
gen 16658
mp 226 16653 16659
intro 16660
imp 1842 89
spec 209 5 13145
imp 468 460
spec 206 5 1711
spec 16664 1 16665
mp 200 16666 1711
mp 204 16663 16667
subst 1842 1 5 1711 2055
mp 104 3766 16669
mp 108 1711 16670
intro 16671
mp 16662 16668 16672
intro 16673
gen 16674
gen 16675
mp 222 16661 16676
intro 16677
spec 2152 1 2153
spec 12915 5 16679
spec 9678 1 9679
mp 108 16681 1711
mp 187 16682 1711
mp 186 16680 16683
mp 204 16684 1711
mp 2094 2095 16685
intro 16686
dne 16687
intro 16688
intro 16689
gen 16690
gen 16691
mp 215 16678 16692
intro 16693
mp 192 15395 1711
spec 1582 1 1711
+ 680 5
= 16697 1
= 1 133
refl 135
law 16700
subst 16699 135 17 1711 16701
subst 2610 17 135 16702 2892
= 16697 128
+ 51 2553
+ 112 193
+ 127 6
= 1 16707
= 16707 1
+ 127 11478
= 16710 1
+ 51 3115
= 16712 227
refl 4094
law 16714
subst 16713 113 2553 4219 16715
+ 127 227
+ 51 128
= 16717 16718
spec 11718 51 11719
spec 16719 1 16720
subst 16711 4094 16705 16716 16721
= 16707 128
refl 16706
law 16724
subst 16723 193 227 2236 16725
subst 16709 4093 16705 16722 16726
subst 16708 16706 16705 16727 16725
+ 2478 1
+ 4091 5
= 16730 1
+ 4091 1
= 16732 16718
spec 13315 112 13316
spec 16733 1 16734
subst 16731 4094 16705 16716 16735
= 16697 13
refl 784
law 16738
subst 16737 260 2478 2513 16739
subst 16698 16729 16705 16736 16740
subst 16698 16705 16706 16728 16741
subst 16704 193 5 14634 16742
subst 16698 135 17 16703 16743
mp 2427 16696 16744
intro 16745
mp 1584 1711 16746
intro 16747
gen 16748
mp 196 16695 16749
intro 16750
dne 16751
mp 2430 1711 16752
intro 16753
= 112 113
= 1 2489
refl 3772
law 16757
subst 16756 3772 17 3774 16758
subst 16755 0 1 15400 16759
subst 5300 25 5 1711 16760
mp 37 1711 16761
intro 16762
dne 16763
mp 2430 1711 16764
intro 16765
mp 192 16754 16766
intro 16767
dne 16768
mp 2430 1711 16769
intro 16770
gen 16771
mp 107 1711 16772
intro 16773
dne 16774
intro 16775
intro 16776
gen 16777
gen 16778
mp 211 16694 16779
intro 16780
imp 223 1625
all 16782
imp 206 16783
all 16784
imp 97 89
imp 16786 15424
all 16787
ind 206
mp 97 1711 4237
intro 16790
dne 16791
intro 16792
gen 16793
mp 16788 16789 16794
imp 2342 505
spec 16796 1 1711
imp 754 8080
spec 175 17 1711
spec 16798 1 16799
mp 121 16800 1711
subst 1556 193 5 14634 16801
mp 2430 1711 16802
intro 16803
mp 468 16797 16804
mp 460 2246 16805
subst 15477 193 5 14634 16806
mp 2121 1711 16807
intro 16808
gen 16809
mp 196 16695 16810
intro 16811
dne 16812
mp 1625 1711 16813
intro 16814
spec 97 6 1711
subst 1718 0 1 15400 16816
mp 1625 1711 16817
intro 16818
mp 192 16815 16819
intro 16820
dne 16821
intro 16822
gen 16823
intro 16824
gen 16825
mp 16785 16795 16826
mp 207 16781 16827
intro 16828
= 193 0
imp 16830 89
= 6 193
imp 16832 89
all 16833
imp 16834 89
imp 16831 16835
imp 198 16836
all 16837
= 0 0
imp 16839 89
= 0 193
imp 16841 89
all 16842
imp 16843 89
imp 16840 16844
ind 198
mp 16839 1711 1931
intro 16847
dne 16848
intro 16849
mp 16845 16846 16850
= 193 193
spec 16833 1 1711
mp 16852 16853 2238
intro 16854
intro 16855
intro 16856
gen 16857
mp 16838 16851 16858
mp 199 16829 16859
intro 16860
mp 186 16680 1711
subst 1948 5 1 1711 2018
mp 1842 1844 16863
mp 204 16862 16864
mp 2094 2095 16865
intro 16866
intro 16867
gen 16868
gen 16869
mp 190 16861 16870
intro 16871
nz 1
law 16873
+ 5 193
= 16875 2222
+ 1 6
= 16877 2220
= 6 0
imp 16878 16879
+ 1 168
= 16881 13
= 168 5
imp 16882 16883
all 16884
spec 46 193 1711
spec 16885 0 16886
spec 16880 5 16887
+ 17 6
= 16889 1
= 1 3772
refl 2222
law 16892
subst 16891 2222 5 13883 16893
subst 13863 5 2222 16894 1711
+ 17 11478
= 16896 1
+ 17 227
= 16898 13872
spec 11561 51 11562
spec 16899 1 16900
subst 16897 12773 13860 13870 16901
= 16889 25
refl 16875
law 16904
subst 16903 193 227 2236 16905
subst 16890 12772 13860 16902 16906
subst 16890 13860 7 13898 16907
subst 16890 7 2222 16895 16908
mp 16876 16888 16909
mp 16830 16874 16910
mp 89 1711 16911
intro 16912
gen 16913
mp 179 1711 16914
intro 16915
dne 16916
intro 16917
gen 16918
mp 182 16872 16919
intro 16920
spec 2141 1 1711
= 3091 193
= 1 135
refl 25
law 16925
subst 16924 25 5 1711 16926
subst 1948 5 25 16927 2018
= 3091 1
+ 51 42
s 25
= 1 3092
= 3092 1
+ 42 51
+ 5 112
+ 16935 51
= 16936 1
+ 1 4151
spec 12774 17 12776
+ 1 2186
+ 5 2481
= 16941 8
refl 16940
law 16943
subst 16942 2186 4151 4176 16944
+ 16935 1
= 16946 11559
spec 22 17 11262
spec 16947 51 16948
subst 16937 16940 16938 16945 16949
subst 16937 16938 16930 16939 16950
s 42
= 1 16936
+ 42 0
s 16954
+ 16935 0
s 16956
= 16957 193
add0 42
law 16959
refl 16955
law 16961
subst 16958 16954 42 16960 16962
addS 42 0
law 16964
subst 16937 16955 16952 16963 16965
refl 16934
law 16967
subst 16953 16934 16952 16966 16968
= 3092 193
spec 4174 1 4175
refl 16931
law 16972
subst 16970 25 42 16971 16973
subst 16933 16952 16934 16969 16974
subst 16933 16934 16930 16951 16975
subst 16932 16931 16930 16976 16973
+ 2478 5
= 16978 1
+ 51 135
= 16980 227
refl 13872
law 16982
subst 16981 25 42 16971 16983
= 16729 4094
spec 13315 17 13316
spec 16985 1 16986
subst 16979 13872 16930 16984 16987
= 3091 13
refl 169
law 16990
subst 16989 168 4151 4190 16991
subst 16929 13871 16930 16988 16992
subst 16929 16930 16931 16977 16993
subst 16923 25 5 16928 16994
mp 170 16922 16995
intro 16996
mp 2143 1711 16997
intro 16998
gen 16999
mp 107 1711 17000
intro 17001
dne 17002
intro 17003
gen 17004
gen 17005
mp 176 16921 17006
intro 17007
+ 113 5
= 17009 18
= 4117 113
= 3115 112
imp 17011 17012
= 8788 8
= 8787 5
imp 17014 17015
all 17016
spec 40 113 1711
spec 17017 17 17018
spec 17013 5 17019
+ 3115 17
= 17021 1
+ 1 16935
+ 133 5
= 1 17024
= 17024 1
+ 4083 5
= 17027 1
+ 5 2553
spec 32 112 11577
+ 17 3115
= 17031 25
refl 11559
law 17033
subst 17032 113 2553 4219 17034
+ 4083 1
+ 17 128
= 17036 17037
spec 11219 112 11220
spec 17038 1 17039
subst 17028 11559 17029 17035 17040
subst 17028 17029 17023 17030 17041
= 17024 13
spec 2483 5 2484
refl 159
law 17045
subst 17043 135 16935 17044 17046
subst 17026 16946 17023 17042 17047
subst 17025 159 17023 17048 17046
+ 2553 5
+ 2517 17
= 17051 1
+ 1 135
+ 5 133
= 17054 8
refl 17053
law 17056
subst 17055 135 16935 17044 17057
= 2518 4097
spec 22 112 11262
spec 17059 5 17060
subst 17052 17053 17023 17058 17061
= 17021 42
refl 17009
law 17064
subst 17063 113 2553 4219 17065
subst 17022 17050 17023 17062 17066
subst 17022 17023 159 17049 17067
subst 17022 159 18 1711 17068
mp 17010 17020 17069
mp 114 4217 17070
intro 17071
mp 132 1711 17072
intro 17073
gen 17074
mp 162 1711 17075
intro 17076
dne 17077
intro 17078
gen 17079
gen 17080
gen 17081
mp 167 17008 17082
intro 17083
* 273 112
+ 17085 1
= 17086 146
imp 17087 89
all 17088
imp 17089 89
* 634 127
+ 17091 1
= 17092 17085
imp 17093 89
all 17094
imp 17095 89
+ 11939 11810
+ 17085 17097
= 17098 146
spec 17094 17097 1711
+ 11964 64
+ 17091 17101
= 17102 12430
= 1 11103
refl 597
law 17105
subst 17104 597 127 1711 17106
subst 5000 127 597 17107 5002
* 11103 5
+ 11964 17109
+ 17091 17110
* 11103 1
= 17111 17112
= 1 3115
refl 113
law 17115
subst 17114 113 17 1711 17116
subst 2610 17 113 17117 2892
= 17111 1
+ 11939 12073
+ 11143 17120
+ 64 17121
* 597 113
* 11103 3115
= 1 17124
= 17124 1
+ 5 273
* 17127 2553
+ 17 634
* 17129 2517
= 17130 1
+ 64 11939
+ 11143 12073
+ 17132 17133
+ 11963 11964
* 127 634
+ 11162 17136
+ 17135 17137
= 17138 1
+ 11939 17133
+ 64 17140
+ 11964 17137
+ 11963 17142
= 17143 11982
+ 11964 11189
+ 11162 13300
= 17145 17146
spec 14305 11143 14306
spec 17147 12073 17148
refl 17141
law 17150
subst 17144 17140 17121 17149 17151
+ 17135 1
+ 11963 13300
= 17153 17154
spec 12093 11939 12094
spec 17155 17133 17156
subst 17139 17141 17122 17152 17157
* 5 2553
* 273 2553
+ 17159 17160
* 17 2517
* 634 2517
+ 17162 17163
= 17164 1
+ 17132 17160
+ 17135 17163
= 17167 17153
= 17163 1
+ 11475 17085
+ 11783 17091
= 17171 1
+ 11143 17085
+ 11162 17091
= 17174 11189
spec 11790 112 11791
refl 17173
law 17177
subst 17175 17085 12073 17176 17178
+ 1 17091
= 17171 17180
refl 17170
law 17182
subst 17181 11475 11143 11792 17183
subst 17172 17173 17133 17179 17184
* 634 8
+ 11783 11789
= 17186 17187
* 641 8
* 641 5
+ 17190 14449
= 17189 17191
all 17192
spec 74 273 1711
spec 17193 1 17194
spec 17188 112 17195
subst 17169 17170 17133 17185 17196
refl 17166
law 17198
subst 17168 17160 17133 17197 17199
+ 1 17163
= 17164 17201
= 17162 1
+ 59 11939
+ 69 11964
= 17205 14142
refl 17204
law 17207
subst 17206 59 64 13360 17208
spec 11329 1 11330
spec 72 112 17210
subst 17203 17204 17132 17209 17211
refl 17161
law 17213
subst 17202 17159 17132 17212 17214
subst 17165 17166 17134 17200 17215
* 17129 1
+ 70 11789
= 17217 17218
* 135 1
+ 434 59
= 17220 17221
all 17222
spec 80 5 1711
spec 17223 273 17224
spec 17219 2553 17225
subst 17131 17161 17134 17216 17226
subst 17131 17134 17122 17158 17227
* 17127 113
* 17129 3115
= 17230 17217
refl 17229
law 17232
subst 17231 113 2553 4219 17233
* 1 3115
= 17124 17235
spec 11422 5 11423
refl 17123
law 17238
subst 17236 597 17127 17237 17239
subst 17126 17229 17128 17234 17240
subst 17126 17128 17122 17228 17241
subst 17125 17123 17122 17242 17239
+ 11143 11939
+ 64 17244
+ 12073 17245
+ 11162 11964
+ 11963 17247
+ 17136 17248
= 17249 1
+ 12073 17244
+ 64 17251
+ 17136 17247
+ 11963 17253
= 17254 11982
= 17253 1
+ 12073 11939
+ 11143 17257
+ 17136 11964
+ 11162 17259
= 17260 11189
+ 17136 1
+ 1 17136
= 17262 17263
spec 15 12073 1711
spec 17264 11939 17265
refl 17258
law 17267
subst 17261 17257 17120 17266 17268
+ 17136 11189
+ 11162 17262
= 17270 17271
* 273 641
+ 17273 8
+ 17273 1
+ 5 17275
= 17274 17276
all 17277
spec 34 12073 1711
spec 17278 11143 17279
spec 17272 11939 17280
subst 17256 17258 17121 17269 17281
refl 17252
law 17283
subst 17255 17251 17121 17282 17284
+ 17136 11982
+ 11963 17262
= 17286 17287
spec 17278 64 17279
spec 17288 17244 17289
subst 17250 17252 17122 17285 17290
* 597 1
+ 11939 17292
+ 12073 17293
+ 17136 17110
= 17295 17262
= 17110 1
+ 64 11143
+ 11939 17298
+ 11963 11162
+ 11964 17300
= 17301 1
+ 11939 11143
+ 64 17303
+ 11964 11162
+ 11963 17305
= 17306 11982
spec 14143 11143 14144
refl 17304
law 17309
subst 17307 17303 17244 17308 17310
+ 11964 11982
= 17312 17154
spec 14305 64 14306
spec 17313 11143 17314
subst 17302 17304 17245 17311 17315
= 17110 13300
= 17109 1
* 17127 1
* 17129 5
= 17320 1
+ 59 11475
+ 69 11783
= 17323 1
+ 64 11475
+ 11963 11783
= 17326 11982
refl 17325
law 17328
subst 17327 11475 11143 11792 17329
= 17323 11796
refl 17322
law 17332
subst 17331 59 64 13360 17333
subst 17324 17325 17298 17330 17334
spec 17219 1 17225
subst 17321 17322 17298 17335 17336
= 17109 64
refl 17292
law 17339
subst 17338 597 17127 17237 17340
subst 17318 17319 17298 17337 17341
refl 17293
law 17343
subst 17317 17292 17298 17342 17344
subst 17297 17299 17245 17316 17345
refl 17294
law 17347
subst 17296 17293 17245 17346 17348
+ 1 17110
= 17111 17350
+ 17085 17293
refl 17352
law 17353
subst 17351 17085 12073 17176 17354
subst 17119 17294 17246 17349 17355
subst 17119 17246 17122 17291 17356
subst 17119 17122 17123 17243 17357
subst 17113 113 17 17118 17358
subst 17103 597 127 17108 17359
mp 17099 17100 17360
intro 17361
mp 17096 1711 17362
intro 17363
gen 17364
mp 116 1711 17365
intro 17366
dne 17367
mp 17090 1711 17368
intro 17369
gen 17370
mp 131 1711 17371
intro 17372
dne 17373
intro 17374
intro 17375
gen 17376
gen 17377
gen 17378
gen 17379
mp 158 17084 17380
intro 17381
+ 3060 1
= 17383 133
imp 17384 89
all 17385
imp 17386 89
+ 1491 1
= 17388 3060
imp 17389 89
all 17390
imp 17391 89
+ 3060 8
= 17393 133
spec 17390 8 1711
+ 1491 18
= 17396 2553
+ 11103 1
= 17396 17398
= 17396 1
+ 5 4088
+ 1 17401
+ 597 113
+ 11103 3115
= 1 17404
= 17404 1
+ 17127 2553
+ 17129 2517
= 17408 1
+ 1 4088
+ 5 17410
spec 32 4088 11577
+ 273 2553
+ 5 17413
+ 634 2517
+ 17 17415
= 17416 25
= 17415 1
+ 1 3060
+ 5 1491
= 17420 8
spec 11422 112 11423
refl 17419
law 17423
subst 17421 3060 4088 17422 17424
+ 641 8
+ 5 3425
= 17426 17427
all 17428
spec 34 273 1711
spec 17429 1 17430
spec 4166 112 17431
subst 17418 17419 17410 17425 17432
refl 17414
law 17434
subst 17417 17413 17410 17433 17435
+ 17129 1
+ 17 3209
= 17437 17438
spec 11219 273 11220
spec 17439 2553 17440
subst 17409 17414 17411 17436 17441
subst 17409 17411 17402 17412 17442
+ 17127 113
+ 17129 3115
= 17445 17437
refl 17444
law 17447
subst 17446 113 2553 4219 17448
+ 1 3115
= 17404 17450
refl 17403
law 17452
subst 17451 597 17127 17237 17453
subst 17406 17444 17407 17449 17454
subst 17406 17407 17402 17443 17455
subst 17405 17403 17402 17456 17453
+ 4088 13
+ 127 634
+ 17459 8114
= 17460 1
+ 1 17127
+ 112 17462
+ 5 17129
+ 127 17464
= 17465 1
+ 112 17127
+ 1 17467
+ 127 17129
+ 5 17469
= 17470 8
+ 127 25
= 17472 17037
spec 11718 5 11719
spec 17473 273 17474
refl 17468
law 17476
subst 17471 17467 17401 17475 17477
spec 4098 17127 11726
subst 17466 17468 17402 17478 17479
+ 273 13
+ 112 17481
+ 634 8114
+ 127 17483
= 17484 128
= 17483 1
+ 1 597
+ 5 11103
= 17488 8
refl 17487
law 17490
subst 17489 597 17127 17237 17491
spec 4166 5 17431
subst 17486 17487 17462 17492 17493
refl 17482
law 17495
subst 17485 17481 17462 17494 17496
+ 17459 1
+ 127 3209
= 17498 17499
+ 597 1
= 17501 11715
all 17502
spec 23 112 1711
spec 17503 273 17504
spec 17500 13 17505
subst 17461 17482 17463 17497 17506
subst 17461 17463 17402 17480 17507
+ 4088 8
+ 17459 18
= 17510 17498
refl 17509
law 17512
subst 17511 8 13 11519 17513
+ 1 18
= 17396 17515
refl 17393
law 17517
subst 17516 3060 4088 17422 17518
subst 17400 17509 17458 17514 17519
subst 17400 17458 17402 17508 17520
subst 17400 17402 17403 17457 17521
subst 17399 113 17 17118 17522
subst 17397 597 127 17108 17523
mp 17394 17395 17524
intro 17525
mp 17392 1711 17526
intro 17527
gen 17528
mp 116 1711 17529
intro 17530
dne 17531
mp 17387 1711 17532
intro 17533
gen 17534
mp 131 1711 17535
intro 17536
dne 17537
intro 17538
intro 17539
gen 17540
gen 17541
gen 17542
gen 17543
mp 145 17382 17544
intro 17545
= 4096 17
spec 15669 8 1711
+ 273 18
= 17549 1
= 17549 13
= 1 8787
subst 17552 3115 112 1711 8908
subst 5005 112 3115 17553 5243
+ 1 2517
+ 8787 5
= 1 17556
= 17556 1
+ 2527 5
= 17559 1
+ 5 2482
spec 32 127 11577
+ 17 597
= 17563 25
spec 4108 1 4109
refl 4097
law 17566
subst 17564 128 2482 17565 17567
+ 17 2309
= 2532 17569
spec 11219 127 11220
spec 17570 1 17571
subst 17560 4097 17561 17568 17572
subst 17560 17561 17555 17562 17573
= 17556 13
spec 4108 5 4109
refl 4117
law 17577
subst 17575 3115 2517 17576 17578
subst 17558 2518 17555 17574 17579
subst 17557 4117 17555 17580 17578
+ 127 13
+ 273 8114
= 17583 1
+ 5 8787
= 17585 8
refl 17450
law 17587
subst 17586 3115 2517 17576 17588
spec 4167 1 4168
spec 11717 5 17590
subst 17584 17450 17555 17589 17591
= 17549 2309
refl 4096
law 17594
subst 17593 8 13 11519 17595
subst 17550 17582 17555 17592 17596
subst 17550 17555 4117 17581 17597
subst 17551 3115 112 17554 17598
subst 17550 113 17 17118 17599
mp 17547 17548 17600
intro 17601
mp 15671 1711 17602
intro 17603
gen 17604
mp 116 1711 17605
intro 17606
dne 17607
mp 2369 1711 17608
intro 17609
gen 17610
mp 116 1711 17611
intro 17612
dne 17613
intro 17614
intro 17615
gen 17616
gen 17617
gen 17618
mp 126 17546 17619
intro 17620
= 2222 1
spec 106 0 1711
= 3772 1
subst 17624 5 1 1711 13883
mp 17622 17623 17625
intro 17626
intro 17627
gen 17628
gen 17629
mp 111 17621 17630
intro 17631
spec 100 51 1711
mp 2210 17633 2240
intro 17634
gen 17635
mp 103 17632 17636
intro 17637
spec 95 1 1711
spec 3 1 1711
mp 3 17639 17640
intro 17641
gen 17642
mp 98 17638 17643
intro 17644
= 2220 1
spec 90 0 1711
mp 17646 17647 2226
intro 17648
gen 17649
mp 93 17645 17650
intro 17651
* 69 193
* 5 193
* 17 17654
= 17653 17655
imp 84 17656
all 17657
* 59 0
* 1 0
* 5 17660
= 17659 17661
ind 84
* 69 0
= 17664 1
* 5 0
* 17 0
= 17667 70
= 1 17666
mul0 1
law 17670
refl 17660
law 17672
subst 17669 17660 0 17671 17673
refl 17666
law 17675
subst 17668 0 17660 17674 17676
= 1 17667
mul0 5
law 17679
subst 17678 17666 0 17680 17676
subst 1922 17666 17661 17677 17681
mul0 59
law 17683
subst 17665 0 17661 17682 17684
mp 17662 17663 17685
* 490 6
= 17687 1
+ 82 69
* 490 5
+ 17690 490
= 17691 1
+ 83 69
+ 14556 490
= 17694 1
+ 59 5
* 17 17696
+ 69 17
* 112 17698
= 17699 434
* 17 6
= 1 17701
mulS 5 1
law 17703
refl 17654
law 17705
subst 17702 17654 17696 17704 17706
refl 17697
law 17708
subst 17700 17696 17654 17707 17709
= 1 17699
+ 69 1
* 112 17712
+ 14556 434
= 17713 17714
spec 12160 59 12161
spec 17715 5 17716
subst 17711 17697 17693 17717 17709
subst 17695 17697 17655 17710 17718
= 17691 13665
refl 17689
law 17721
subst 17720 82 83 1711 17722
subst 17692 17693 17655 17719 17723
mulS 69 1
law 17725
subst 17688 17689 17655 17724 17726
intro 17727
gen 17728
mp 17658 17686 17729
gen 17730
gen 17731
mp 87 17652 17732
intro 17733
* 4998 5
= 17735 1
* 1 18
* 5 4998
= 17738 1
+ 13268 64
+ 11939 11963
= 17741 1
+ 70 64
+ 148 11963
+ 148 1
= 17744 17745
spec 66 1 1711
spec 65 5 17747
refl 17743
law 17749
subst 17746 64 59 17748 17750
+ 1 11963
= 17741 17752
spec 65 17 17747
refl 17740
law 17755
subst 17753 13268 70 17754 17756
subst 17742 17743 77 17751 17757
* 5 113
+ 11939 59
= 17759 17760
spec 73 17 11366
spec 17761 5 17762
subst 17739 17740 77 17758 17763
* 4998 1
* 1 4998
= 17765 17766
spec 66 18 1711
spec 17767 1 17768
subst 17736 17737 77 17764 17769
gen 17770
gen 17771
gen 17772
mp 81 17734 17773
intro 17774
* 17 16875
* 17 193
+ 69 17777
= 17776 17778
imp 72 17779
all 17780
* 5 2220
+ 59 17666
= 17782 17783
ind 72
* 17 2222
= 17786 1
= 69 1
+ 59 0
+ 69 0
= 17790 17712
refl 17789
law 17792
subst 17791 0 17666 17681 17793
= 1 17790
add0 59
law 17796
subst 17795 17789 59 17797 17793
subst 17788 17789 17783 17794 17798
= 17786 70
refl 17782
law 17801
subst 17800 2220 1 2226 17802
subst 17787 59 17783 17799 17803
mp 17784 17785 17804
* 112 16889
= 17806 1
* 17 9
* 112 298
= 17809 1
+ 68 17
* 112 18
+ 17812 112
= 17813 1
+ 71 17
+ 490 148
+ 17816 112
= 17817 1
+ 70 17
+ 69 17819
+ 148 112
+ 490 17821
+ 490 1
= 17822 17823
* 112 6
= 1 17825
mulS 17 1
law 17827
refl 17777
law 17829
subst 17826 17777 17819 17828 17830
refl 17820
law 17832
subst 17824 17819 17777 17831 17833
+ 17816 1
+ 490 17745
= 17835 17836
+ 11934 5
+ 17838 1
+ 11934 8
= 17839 17840
all 17841
spec 23 69 1711
spec 17842 70 17843
spec 17837 17 17844
subst 17818 17820 17778 17834 17845
= 17813 2553
refl 17811
law 17848
subst 17847 68 71 1711 17849
subst 17814 17815 17778 17846 17850
mulS 17 8
law 17852
subst 17810 17811 17778 17851 17853
= 17806 434
addS 5 1
law 17856
refl 17776
law 17858
subst 17855 16875 9 17857 17859
subst 17807 17808 17778 17854 17860
intro 17861
gen 17862
mp 17781 17805 17863
gen 17864
gen 17865
mp 75 17775 17866
intro 17867
= 17654 15862
imp 65 17869
all 17870
= 17660 48
ind 65
= 17666 1
* 0 5
= 1 17875
spec 49 1 1711
refl 48
law 17878
subst 17876 48 0 17877 17879
subst 17874 0 48 17880 17671
mp 17872 17873 17881
= 17701 1
= 17698 1
+ 64 5
* 6 17
= 1 17886
spec 62 1 1711
spec 61 5 17888
refl 15862
law 17890
subst 17887 15862 17885 17889 17891
= 17698 42
refl 17696
law 17894
subst 17893 59 64 1711 17895
subst 17884 17885 15862 17892 17896
subst 17883 17696 15862 17897 17704
intro 17898
gen 17899
mp 17871 17882 17900
gen 17901
mp 67 17868 17902
intro 17903
* 6 193
+ 17654 193
= 17905 17906
imp 61 17907
all 17908
+ 17660 0
= 15984 17910
ind 61
= 15988 1
+ 17666 0
= 1 17914
add0 17660
law 17916
refl 17910
law 17918
subst 17915 17910 17660 17917 17919
subst 1922 17660 17910 17920 17674
subst 17913 0 17910 17921 15992
mp 17911 17912 17922
* 168 6
= 17924 1
+ 14107 168
= 17926 1
+ 60 6
+ 69 5
+ 17929 168
= 17930 1
+ 60 5
s 17932
+ 17929 17
s 17934
= 17935 1
+ 17696 1
s 17937
+ 17698 5
s 17939
= 17940 1
+ 17696 193
+ 17698 6
= 17943 16877
refl 17942
law 17945
subst 17944 17696 17654 17707 17946
= 1 17943
addS 17696 1
law 17949
subst 17948 17942 17938 17950 17946
subst 17941 17942 17906 17947 17951
= 17935 193
+ 17929 1
+ 17712 5
= 17954 17955
+ 580 1
+ 17823 5
= 17957 17958
all 17959
spec 29 59 1711
spec 17960 1 17961
spec 17956 5 17962
refl 17933
law 17964
subst 17953 17932 17937 17963 17965
subst 17936 17938 17906 17952 17966
addS 60 5
law 17968
subst 17931 17933 17906 17967 17969
= 17926 16881
subst 17971 58 60 1711 16110
subst 17927 17928 17906 17970 17972
mulS 6 1
law 17974
subst 17925 16108 17906 17973 17975
intro 17976
gen 17977
mp 17909 17923 17978
gen 17979
mp 63 17904 17980
intro 17981
* 51 193
= 17983 193
imp 56 17984
all 17985
* 51 0
= 17987 0
ind 56
mul0 51
law 17990
mp 17988 17989 17991
* 51 6
= 17993 1
+ 55 51
+ 228 51
= 17996 1
+ 55 0
s 17998
+ 228 0
s 18000
= 18001 1
s 55
= 229 193
refl 18003
law 18005
subst 18004 55 1 1711 18006
= 18001 193
add0 55
law 18009
refl 17999
law 18011
subst 18008 17998 55 18010 18012
subst 18002 18003 193 18007 18013
addS 55 0
law 18015
subst 17997 17999 193 18014 18016
mulS 51 1
law 18018
subst 17994 17995 193 18017 18019
intro 18020
gen 18021
mp 17986 17992 18022
mp 57 17982 18023
intro 18024
= 11312 1
+ 17660 1
+ 17666 5
= 18028 1
= 18028 13
refl 18027
law 18031
subst 18030 17660 0 17671 18032
subst 18029 2 1 17640 18033
mulS 1 0
law 18035
subst 18026 18027 1 18034 18036
gen 18037
mp 54 18025 18038
intro 18039
* 0 193
= 18041 0
imp 49 18042
all 18043
* 0 0
= 18045 0
ind 49
mul0 0
law 18048
mp 18046 18047 18049
* 0 6
= 18051 1
+ 48 0
+ 17875 0
= 18054 1
add0 48
law 18056
subst 18055 48 0 1711 18057
mulS 0 1
law 18059
subst 18052 18053 0 18058 18060
intro 18061
gen 18062
mp 18044 18050 18063
mp 50 18040 18064
intro 18065
= 113 25
imp 18067 4786
= 128 8
= 127 5
imp 18069 18070
all 18071
spec 40 17 1711
spec 18072 5 18073
spec 18068 1 18074
= 135 1
= 16935 1
spec 14 5 2217
subst 18077 13 8 18078 1711
subst 18076 42 8 18079 16971
mp 36 18075 18080
intro 18081
gen 18082
gen 18083
gen 18084
mp 47 18066 18085
intro 18086
+ 17 193
= 18088 16875
imp 18089 37
imp 38 18090
all 18091
= 2222 2220
imp 18093 104
ind 38
subst 17624 2220 1 2226 1711
subst 3164 2222 1 18096 16894
intro 18097
mp 18094 18095 18098
= 16931 9
inj 25 8
law 18101
+ 112 6
= 18103 1
subst 18104 16875 9 17857 1711
= 1 18103
addS 17 1
law 18107
refl 18088
law 18109
subst 18106 18088 16931 18108 18110
subst 16933 18088 9 18105 18111
mp 18100 18102 18112
mp 36 1711 18113
intro 18114
intro 18115
gen 18116
mp 18092 18099 18117
gen 18118
gen 18119
mp 41 18087 18120
intro 18121
+ 112 18
= 18123 1
+ 4998 5
= 18125 1
+ 8114 1
+ 17 112
+ 18128 1
= 18129 12009
spec 11219 17 11220
spec 18130 1 18131
= 18125 13
spec 4174 5 4175
refl 19
law 18135
subst 18133 18 8114 18134 18136
subst 18126 18127 31 18132 18137
= 1 18125
+ 4998 1
= 18140 12008
spec 4119 5 4120
spec 18141 1 18142
subst 18139 19 20 18143 18136
subst 18124 19 31 18138 18144
gen 18145
gen 18146
gen 18147
mp 35 18122 18148
intro 18149
+ 17 13
+ 135 17
= 1 18152
spec 4119 1 4120
spec 11218 5 18154
refl 26
law 18156
subst 18153 26 18151 18155 18157
= 18123 113
refl 20
law 18160
subst 18159 8 13 11519 18161
subst 18124 18151 26 18158 18162
subst 18126 20 26 18163 18143
gen 18164
gen 18165
gen 18166
mp 30 18150 18167
intro 18168
+ 18 193
+ 17 16875
= 18170 18171
imp 21 18172
all 18173
+ 8 0
+ 5 2220
= 18175 18176
ind 21
+ 18 0
= 18179 1
= 18 25
= 1 2222
refl 2220
law 18183
subst 18182 2220 1 2226 18184
subst 18181 1 2220 18185 5315
add0 8
law 18187
subst 18180 8 18176 18186 18188
mp 18177 18178 18189
+ 4998 6
= 18191 1
s 19
s 18125
= 18194 1
s 20
s 18123
= 18197 1
+ 17 9
+ 112 298
= 18200 113
= 1 16889
subst 18202 16875 9 17857 16905
refl 18199
law 18204
subst 18201 9 16875 18203 18205
= 1 18200
addS 17 8
law 18208
subst 18207 18199 18196 18209 18205
subst 18198 18199 18171 18206 18210
= 18194 193
refl 18193
law 18213
subst 18212 19 20 1711 18214
subst 18195 18196 18171 18211 18215
addS 18 1
law 18217
subst 18192 18193 18171 18216 18218
intro 18219
gen 18220
mp 18174 18190 18221
gen 18222
gen 18223
mp 24 18169 18224
intro 18225
= 16875 13855
imp 14 18227
all 18228
= 2220 2
ind 14
+ 0 5
= 1 18232
refl 2
law 18234
subst 18233 2 1 17640 18235
subst 17622 1 2 18236 2226
mp 18230 18231 18237
= 298 1
s 13
= 1 13858
spec 11 1 1711
spec 10 5 18242
subst 18241 13855 18240 18243 13904
= 298 193
refl 9
law 18246
subst 18245 8 13 1711 18247
subst 18239 18240 13855 18244 18248
subst 16890 9 13855 18249 17857
intro 18250
gen 18251
mp 18229 18238 18252
gen 18253
mp 16 18226 18254
intro 18255
+ 6 193
s 16875
= 18257 18258
imp 10 18259
all 18260
+ 193 0
= 18262 2221
ind 10
+ 6 0
= 18265 1
subst 16832 1 2220 18185 2238
add0 193
law 18268
subst 18266 193 2221 18267 18269
mp 18263 18264 18270
+ 168 6
= 18272 1
s 7
s 13861
= 18275 1
s 9
s 298
= 18278 193
refl 18277
law 18280
subst 18279 9 16875 18203 18281
= 18275 193
refl 18274
law 18284
subst 18283 7 9 1711 18285
subst 18276 18277 18258 18282 18286
addS 6 1
law 18288
subst 18273 18274 18258 18287 18289
intro 18290
gen 18291
mp 18261 18271 18292
gen 18293
mp 12 18256 18294
intro 18295
+ 0 193
= 18297 193
imp 3 18298
all 18299
+ 0 0
= 18301 0
ind 3
add0 0
law 18304
mp 18302 18303 18305
+ 0 6
= 18307 1
s 2
s 18232
= 18310 193
refl 18309
law 18312
subst 18311 2 1 1711 18313
addS 0 1
law 18315
subst 18308 18309 193 18314 18316
intro 18317
gen 18318
mp 18300 18306 18319
mp 4 18296 18320"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 9 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = (Nat.succ n1)) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False))) → ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = (Nat.succ n1)) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → (n2 = n0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → (((∃ n3 : Nat, ((n2 + n3) = (Nat.succ n1))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3))))))))) → (∃ n4 : Nat, ((n3 + n4) = n1)))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4))))))))) → ((∃ n5 : Nat, ((n3 + n5) = (Nat.succ n1))) → ((∃ n5 : Nat, ((n4 + n5) = n1)) → (∃ n5 : Nat, ((n3 + n5) = n2))))))))) → (n2 = n0))))))) :=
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
