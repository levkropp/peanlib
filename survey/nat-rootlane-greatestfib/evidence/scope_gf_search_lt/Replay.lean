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
v n0
+ 0 1
v n4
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
v n2
* 1 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
s 11
+ 30 1
* 30 13
s 32
= 31 33
imp 34 6
all 35
imp 36 6
* 1 33
+ 38 11
= 20 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 37 44
imp 45 6
s 0
s 47
+ 48 1
v n9
= 49 50
imp 51 6
all 52
imp 53 6
s 20
+ 55 1
* 47 3
s 57
= 56 58
imp 59 6
all 60
imp 61 6
v n5
* 1 58
+ 64 20
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
s 13
+ 73 1
* 48 3
s 75
= 74 76
imp 77 6
all 78
imp 79 6
* 1 76
+ 81 13
= 63 82
imp 83 6
all 84
imp 85 6
imp 86 6
imp 80 87
imp 88 6
+ 20 13
s 90
+ 91 1
s 48
* 93 3
s 94
= 92 95
imp 96 6
all 97
imp 98 6
* 1 95
+ 100 90
= 63 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 89 108
imp 72 109
imp 54 110
all 111
all 112
all 113
+ 47 1
v n6
s 116
* 117 13
s 118
= 115 119
imp 120 6
all 121
imp 122 6
* 1 119
+ 124 0
= 20 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
imp 132 6
imp 114 133
imp 134 6
imp 135 6
imp 46 136
imp 137 6
imp 138 6
imp 29 139
imp 140 6
imp 141 6
all 142
imp 143 6
imp 144 6
all 145
imp 146 6
+ 13 1
= 148 63
imp 149 6
all 150
imp 151 6
imp 147 152
all 153
v n7
= 49 155
imp 156 6
all 157
imp 158 6
imp 159 110
all 160
all 161
all 162
* 4 13
s 164
= 115 165
imp 166 6
all 167
imp 168 6
* 1 165
+ 170 0
= 20 171
imp 172 6
all 173
imp 174 6
imp 175 6
imp 169 176
imp 177 6
imp 178 6
imp 163 179
imp 180 6
imp 181 6
imp 46 182
imp 183 6
imp 184 6
imp 29 185
imp 186 6
imp 187 6
all 188
imp 189 6
imp 190 6
all 191
imp 192 6
+ 20 1
= 194 117
imp 195 6
all 196
imp 197 6
= 148 116
imp 199 6
all 200
imp 201 6
= 194 63
imp 203 6
all 204
imp 205 6
imp 202 206
imp 198 207
imp 193 208
all 209
all 210
imp 211 6
imp 154 212
imp 213 6
imp 214 6
imp 9 215
imp 216 6
= 115 20
imp 218 6
all 219
imp 220 6
+ 4 1
= 222 13
imp 223 6
all 224
imp 225 6
imp 221 226
imp 226 221
imp 228 6
imp 227 229
imp 230 6
imp 193 231
imp 217 232
all 233
all 234
all 235
all 236"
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
= 780 225
imp 1036 89
all 1037
imp 1038 89
+ 230 112
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 317 1048
imp 1049 89
imp 1050 89
imp 255 1051
imp 1052 89
imp 1053 89
imp 238 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 191
all 1063
= 780 242
imp 1065 89
all 1066
imp 1067 89
+ 247 112
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 345 1077
imp 1078 89
imp 1079 89
imp 255 1080
imp 1081 89
imp 1082 89
imp 238 1083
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
= 258 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 313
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
imp 255 1123
imp 1124 89
imp 1125 89
imp 238 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 258 838
imp 1135 89
all 1136
imp 1137 89
imp 1138 313
all 1139
all 1140
all 1141
s 630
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
imp 255 1162
imp 1163 89
imp 1164 89
imp 238 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
s 838
= 258 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 313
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
imp 255 1202
imp 1203 89
imp 1204 89
imp 238 1205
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
imp 255 1245
imp 1246 89
imp 1247 89
imp 238 1248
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
= 258 951
imp 1261 89
all 1262
imp 1263 89
imp 1264 313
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
imp 255 1287
imp 1288 89
imp 1289 89
imp 238 1290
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
imp 255 1314
imp 1315 89
imp 1316 89
imp 238 1317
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
imp 255 1353
imp 1354 89
imp 1355 89
imp 238 1356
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
+ 1150 269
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
imp 255 1386
imp 1387 89
imp 1388 89
imp 238 1389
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
imp 255 1413
imp 1414 89
imp 1415 89
imp 238 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 1174
= 258 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 313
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
imp 255 1453
imp 1454 89
imp 1455 89
imp 238 1456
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
imp 1325 108
imp 1256 1473
all 1474
all 1475
all 1476
+ 838 637
= 258 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 313
all 1483
all 1484
all 1485
+ 630 127
s 1487
* 1488 5
s 1489
= 780 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 112
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1486 1504
imp 1505 89
imp 1506 89
imp 255 1507
imp 1508 89
imp 1509 89
imp 238 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 121
all 1519
all 1520
imp 1031 1521
all 1522
all 1523
imp 950 108
imp 1173 1525
imp 132 1526
all 1527
all 1528
all 1529
all 1530
imp 186 89
imp 1532 204
all 1533
all 1534
= 780 1145
imp 1536 89
all 1537
imp 1538 89
+ 1150 112
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1539 1545
imp 1546 89
imp 1547 89
imp 1142 1548
imp 1549 89
imp 1550 89
imp 255 1551
imp 1552 89
imp 1553 89
imp 238 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 8 269
imp 1563 89
all 1564
imp 1565 89
imp 1562 1566
all 1567
= 1370 5
imp 1569 89
all 1570
imp 1571 89
imp 1213 1572
all 1573
imp 1574 89
imp 1568 1575
imp 1576 89
imp 512 501
imp 501 512
imp 1579 89
imp 1578 1580
imp 1581 89
imp 1031 1582
imp 1577 1583
all 1584
all 1585
all 1586
all 1587
= 780 17
imp 1589 89
all 1590
imp 1591 89
= 677 5
imp 1593 89
all 1594
imp 1595 89
imp 1592 1596
imp 1596 1592
imp 1598 89
imp 1597 1599
imp 1600 89
imp 1031 1601
imp 1577 1602
all 1603
all 1604
all 1605
all 1606
= 677 112
imp 1608 89
all 1609
imp 1610 89
s 133
+ 1612 1
= 1613 135
imp 1614 89
all 1615
imp 1616 89
imp 108 1617
imp 1611 1618
all 1619
all 1620
all 1621
all 1622
imp 912 421
all 1624
all 1625
imp 1031 421
imp 417 1627
all 1628
all 1629
= 240 112
imp 1631 89
all 1632
imp 1633 89
imp 1325 186
imp 1256 1635
imp 1634 1636
all 1637
all 1638
all 1639
+ 5 51
= 25 1641
imp 1642 89
all 1643
imp 1644 89
imp 1031 1645
all 1646
all 1647
= 8 168
imp 1649 89
all 1650
imp 1651 89
imp 1031 456
all 1653
= 25 676
imp 1655 89
all 1656
imp 1657 89
imp 1658 1579
imp 1031 1659
all 1660
all 1661
imp 1662 89
imp 1654 1663
imp 1664 89
imp 1665 89
imp 1652 1666
imp 1667 89
= 780 5
imp 1669 89
all 1670
imp 1671 89
imp 912 1672
all 1673
imp 1674 89
imp 1654 1675
imp 1676 89
imp 1668 1677
all 1678
all 1679
v n10
= 258 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 313
all 1686
all 1687
all 1688
* 873 5
s 1690
= 780 1691
imp 1692 89
all 1693
imp 1694 89
* 1 1691
+ 1696 112
= 17 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1695 1702
imp 1703 89
imp 1704 89
imp 1689 1705
imp 1706 89
imp 1707 89
imp 255 1708
imp 1709 89
imp 1710 89
imp 238 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
= 8 630
imp 1720 89
all 1721
imp 1722 89
imp 1719 1723
all 1724
s 1681
= 258 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 313
all 1731
all 1732
all 1733
* 1095 5
s 1735
= 780 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 112
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1734 1750
imp 1751 89
imp 1752 89
imp 255 1753
imp 1754 89
imp 1755 89
imp 238 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
+ 1143 1
= 1765 5
imp 1766 89
all 1767
imp 1768 89
imp 1764 1769
all 1770
imp 1771 89
imp 1725 1772
imp 1773 89
imp 1611 1572
imp 1572 1611
imp 1776 89
imp 1775 1777
imp 1778 89
imp 950 1779
imp 1774 1780
v n11
= 258 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 313
all 1787
all 1788
all 1789
* 951 5
s 1791
= 780 1792
imp 1793 89
all 1794
imp 1795 89
* 1 1792
+ 1797 112
= 17 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1796 1803
imp 1804 89
imp 1805 89
imp 1790 1806
imp 1807 89
imp 1808 89
imp 255 1809
imp 1810 89
imp 1811 89
imp 238 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
= 8 637
imp 1821 89
all 1822
imp 1823 89
imp 1820 1824
all 1825
s 1782
= 258 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 313
all 1832
all 1833
all 1834
* 952 5
s 1836
= 780 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 112
= 17 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
imp 1850 89
imp 1835 1851
imp 1852 89
imp 1853 89
imp 255 1854
imp 1855 89
imp 1856 89
imp 238 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
+ 873 1
= 1866 5
imp 1867 89
all 1868
imp 1869 89
imp 1865 1870
all 1871
imp 1872 89
imp 1826 1873
imp 1874 89
= 1370 17
imp 1876 89
all 1877
imp 1878 89
imp 1879 1769
imp 1769 1879
imp 1881 89
imp 1880 1882
imp 1883 89
imp 1031 1884
imp 1875 1885
all 1886
= 8 805
imp 1888 89
all 1889
imp 1890 89
imp 1562 1891
all 1892
+ 951 1
= 1894 5
imp 1895 89
all 1896
imp 1897 89
imp 1213 1898
all 1899
imp 1900 89
imp 1893 1901
imp 1902 89
imp 1592 1870
imp 1870 1592
imp 1905 89
imp 1904 1906
imp 1907 89
imp 1031 1908
imp 1903 1909
all 1910
all 1911
hyp
spec 1606 112 1913
spec 1912 17 1914
spec 1887 5 1915
spec 1781 1 1916
= 113 676
imp 1918 89
all 1919
imp 1920 89
= 25 1143
imp 1922 89
all 1923
imp 1924 89
= 25 269
imp 1926 89
all 1927
imp 1928 89
imp 1723 1929
imp 1925 1930
imp 1031 1931
all 1932
all 1933
imp 1934 89
imp 1568 1935
imp 1936 89
imp 1937 89
imp 1921 1938
imp 1939 89
= 8 678
imp 1941 89
all 1942
imp 1943 89
imp 1031 1723
all 1945
= 25 873
imp 1947 89
all 1948
imp 1949 89
imp 1824 512
imp 1950 1951
imp 1031 1952
all 1953
all 1954
imp 1955 89
imp 1946 1956
imp 1957 89
imp 1958 89
imp 1944 1959
imp 1960 89
imp 912 1769
all 1962
imp 1963 89
imp 1946 1964
imp 1965 89
imp 1961 1966
spec 1679 112 1913
spec 1967 17 1968
mp 1940 1969 1913
mp 1577 1917 1970
mp 1031 1971 1913
intro 1972
intro 1973
gen 1974
gen 1975
gen 1976
gen 1977
intro 1978
mp 1665 1913 1913
intro 1980
intro 1981
mp 1667 1913 1982
intro 1983
dne 1984
mp 1654 1913 1913
intro 1986
intro 1987
mp 1664 1985 1988
intro 1989
dne 1990
mp 1654 1913 1991
imp 456 89
spec 221 1 1913
spec 220 17 1994
= 169 17
imp 1996 89
all 1997
imp 1998 89
spec 181 5 1913
= 780 676
imp 2001 89
all 2002
imp 2003 89
= 780 112
imp 2005 89
all 2006
imp 2007 89
imp 501 2008
imp 2004 2009
imp 1325 2010
= 25 678
imp 2012 89
all 2013
imp 2014 89
= 25 127
imp 2016 89
all 2017
imp 2018 89
imp 1566 2019
imp 2015 2020
imp 1031 2021
all 2022
imp 950 501
all 2024
all 2023
imp 2026 89
imp 2025 2027
= 25 256
imp 2029 89
all 2030
imp 2031 89
imp 2028 89
imp 2033 89
imp 2032 2034
mp 2033 1913 1913
intro 2036
intro 2037
mp 2035 1913 2038
intro 2039
dne 2040
mp 2026 1913 1913
intro 2042
intro 2043
mp 2028 2041 2044
intro 2045
dne 2046
spec 2023 6 2047
spec 2011 1 2048
mp 912 2049 1913
= 780 168
imp 2051 89
all 2052
imp 2053 89
imp 186 1672
imp 2054 2055
= 677 17
imp 2057 89
all 2058
imp 2059 89
imp 108 1596
imp 2060 2061
all 2062
spec 125 6 1913
spec 2063 193 2064
spec 2056 168 2065
= 169 168
imp 2067 89
all 2068
imp 2069 89
= 780 256
imp 2071 89
all 2072
imp 2073 89
imp 1672 1672
imp 2074 2075
spec 2063 6 2064
spec 2076 193 2077
= 6 6
= 168 1
imp 2080 1672
spec 110 6 1913
spec 2081 6 2082
refl 6
law 2084
mp 2079 2083 2085
mp 2070 2078 2086
+ 1641 1
= 2088 6
imp 2089 89
all 2090
imp 2091 89
= 169 1641
imp 2093 89
all 2094
imp 2095 89
+ 17 51
= 780 2097
imp 2098 89
all 2099
imp 2100 89
+ 2097 1
= 2102 5
imp 2103 89
all 2104
imp 2105 89
imp 2106 1672
imp 2101 2107
+ 1 51
spec 2063 2109 2064
spec 2108 193 2110
= 780 1641
imp 2112 89
all 2113
imp 2114 89
imp 1325 2115
spec 1647 6 1913
spec 2116 1 2117
mp 912 2118 1913
mp 2096 2111 2119
= 2109 193
= 1641 1
imp 2122 2106
spec 110 2109 1913
spec 2123 193 2124
= 1 6
= 6 1
spec 15 1 1913
spec 14 51 2128
= 1 1641
+ 1 0
s 2131
+ 5 0
s 2133
= 2134 193
add0 1
law 2136
refl 2132
law 2138
subst 2135 2131 1 2137 2139
addS 1 0
law 2141
subst 2122 2132 193 2140 2142
refl 2109
law 2144
subst 2130 2109 193 2143 2145
subst 2127 2109 223 2129 2146
refl 193
law 2148
subst 2126 193 223 2147 2149
subst 2122 223 193 2150 2129
mp 2121 2125 2151
mp 2092 2120 2152
mp 173 2087 2153
mp 173 2066 2154
spec 175 1 1913
spec 174 17 2156
mp 456 2157 1913
mp 364 2155 2158
mp 701 2050 2159
mp 456 2160 1913
mp 1999 2000 2161
intro 2162
mp 1993 1995 2163
intro 2164
gen 2165
mp 1674 1992 2166
intro 2167
intro 2168
gen 2169
gen 2170
mp 1680 1979 2171
intro 2172
imp 912 2096
all 2174
imp 1647 2175
all 2176
= 2 1641
imp 2178 89
all 2179
imp 2180 89
imp 1062 2181
all 2182
ind 1647
spec 97 2109 1913
intro 2185
gen 2186
mp 2183 2184 2187
subst 2130 2109 223 2129 2145
subst 2127 223 2109 2189 2147
= 780 6
imp 2191 89
all 2192
imp 2193 89
imp 121 2194
spec 175 5 1913
spec 2195 1 2196
= 25 51
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 950 89
all 2203
spec 1034 5 1913
= 2088 17
imp 2206 89
all 2207
imp 2208 89
= 113 1641
imp 2210 89
all 2211
imp 2212 89
= 128 2097
imp 2214 89
all 2215
imp 2216 89
imp 2106 750
imp 2217 2218
+ 269 1
= 2220 17
imp 2221 89
all 2222
imp 2223 89
= 2220 5
imp 2225 89
all 2226
imp 2227 89
imp 108 2228
imp 2224 2229
all 2230
spec 125 17 1913
spec 2231 2109 2232
spec 2219 5 2233
= 128 1641
imp 2235 89
all 2236
imp 2237 89
imp 1562 2238
spec 2239 1 1913
mp 950 2240 1913
mp 2213 2234 2241
= 240 127
imp 2243 89
all 2244
imp 2245 89
imp 1213 186
imp 1173 2247
imp 2246 2248
= 240 269
imp 2250 89
all 2251
imp 2252 89
= 677 1691
imp 2254 89
all 2255
imp 2256 89
+ 1696 127
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2257 2263
imp 2264 89
imp 2265 89
imp 1689 2266
imp 2267 89
imp 2268 89
imp 255 2269
imp 2270 89
imp 2271 89
imp 238 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 1764 186
imp 2280 2281
imp 2253 2282
all 2283
spec 1639 17 1913
spec 2284 1 2285
spec 2249 5 2286
= 113 51
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 750 89
= 7 127
imp 2294 89
all 2295
imp 2296 89
imp 2293 2297
spec 221 17 1913
spec 2298 51 2299
mp 2292 2300 1913
mp 1634 2287 2301
mp 950 2302 1913
mp 1298 2303 1913
subst 456 193 2109 2190 2304
mp 2209 2242 2305
mp 117 1913 2306
intro 2307
gen 2308
mp 2204 2205 2309
intro 2310
dne 2311
mp 108 1913 2312
intro 2313
imp 421 121
imp 2291 2315
= 128 17
imp 2317 89
all 2318
imp 2319 89
imp 108 750
imp 2320 2321
all 2322
spec 125 5 1913
spec 2323 51 2324
spec 2316 1 2325
mp 2201 2326 1913
= 223 168
imp 2328 89
all 2329
imp 2330 89
= 223 256
imp 2332 89
all 2333
imp 2334 89
imp 1325 421
imp 2335 2336
spec 1629 6 1913
spec 2337 1 2338
spec 336 5 1913
mp 2331 2339 2340
mp 912 2341 1913
mp 421 2327 2342
mp 108 1913 2343
intro 2344
mp 2202 2314 2345
intro 2346
dne 2347
mp 108 2197 2348
subst 1672 193 2109 2190 2349
intro 2350
gen 2351
intro 2352
gen 2353
mp 2177 2188 2354
mp 1648 2173 2355
intro 2356
= 112 193
imp 2358 89
all 2359
spec 475 17 1913
= 223 239
imp 2362 89
all 2363
imp 2364 89
= 240 5
imp 2366 89
all 2367
imp 2368 89
imp 2369 421
imp 2365 2370
imp 108 421
imp 417 2372
all 2373
spec 125 51 1913
spec 2374 239 2375
spec 2371 17 2376
spec 102 51 1913
mp 2365 2377 2378
mp 1634 2379 1913
mp 611 2361 2380
spec 1034 1 1913
+ 0 127
s 2383
+ 2384 1
= 2385 112
imp 2386 89
all 2387
imp 2388 89
= 677 2384
imp 2390 89
all 2391
imp 2392 89
+ 0 269
s 2394
= 1370 2395
imp 2396 89
all 2397
imp 2398 89
+ 2395 1
= 2400 5
imp 2401 89
all 2402
imp 2403 89
imp 2404 1572
imp 2399 2405
= 1765 17
imp 2407 89
all 2408
imp 2409 89
imp 108 1769
imp 2410 2411
all 2412
+ 0 112
s 2414
spec 125 256 1913
spec 2413 2415 2416
spec 2406 17 2417
= 256 2415
= 676 1
imp 2420 1572
spec 110 256 1913
spec 2421 2415 2422
+ 51 112
= 1 2384
= 2384 1
+ 112 51
+ 1 127
= 128 2428
spec 15 112 1913
spec 2429 51 2430
+ 127 51
= 1 2432
= 2432 1
+ 112 0
s 2435
+ 127 0
s 2437
= 2438 193
add0 112
law 2440
refl 2436
law 2442
subst 2439 2435 112 2441 2443
addS 112 0
law 2445
subst 2434 2436 256 2444 2446
refl 2427
law 2448
subst 2433 2427 256 2447 2449
= 2384 193
spec 3 112 1913
refl 2415
law 2453
subst 2451 2414 112 2452 2454
subst 2426 256 2427 2450 2455
subst 2426 2427 2424 2431 2456
subst 2425 2415 2424 2457 2454
subst 2420 2427 2424 2431 2450
subst 2420 2424 2415 2458 2459
mp 2419 2423 2460
mp 2393 2418 2461
+ 5 127
+ 2463 1
= 2464 112
imp 2465 89
all 2466
imp 2467 89
= 2385 2463
imp 2469 89
all 2470
imp 2471 89
+ 17 269
= 2400 2473
imp 2474 89
all 2475
imp 2476 89
+ 2473 1
= 2478 5
imp 2479 89
all 2480
imp 2481 89
imp 2482 2404
imp 2477 2483
+ 0 630
s 2485
+ 2486 1
= 2487 17
imp 2488 89
all 2489
imp 2490 89
= 2487 5
imp 2492 89
all 2493
imp 2494 89
imp 108 2495
imp 2491 2496
all 2497
+ 1 112
spec 125 2415 1913
spec 2498 2499 2500
spec 2484 17 2501
= 128 127
imp 2503 89
all 2504
imp 2505 89
= 2400 18
imp 2507 89
all 2508
imp 2509 89
imp 2228 2510
imp 417 2511
+ 0 17
s 2513
+ 2514 1
= 2515 135
imp 2516 89
all 2517
imp 2518 89
imp 108 2519
imp 611 2520
all 2521
all 2522
spec 1622 0 1913
spec 2523 1 2524
spec 2522 112 2525
spec 2512 112 2526
imp 950 421
imp 611 2528
spec 1629 5 1913
spec 2529 1 2530
= 240 168
imp 2532 89
all 2533
imp 2534 89
= 240 6
imp 2536 89
all 2537
imp 2538 89
imp 2539 421
spec 444 51 1913
spec 2540 5 2541
subst 2369 127 6 1913 1913
mp 2535 2542 2543
mp 417 2531 2544
mp 1031 2545 1913
mp 421 2527 2546
spec 92 112 1913
mp 2506 2547 2548
mp 2472 2502 2549
= 2499 17
= 2463 1
imp 2552 2482
spec 110 2499 1913
spec 2553 17 2554
= 1 112
= 1370 1106
imp 2557 89
all 2558
imp 2559 89
+ 1111 269
= 17 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2560 2566
imp 2567 89
imp 2568 89
imp 1103 2569
imp 2570 89
imp 2571 89
imp 255 2572
imp 2573 89
imp 2574 89
imp 238 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
= 1765 884
imp 2584 89
all 2585
imp 2586 89
+ 889 630
= 17 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2587 2593
imp 2594 89
imp 2595 89
imp 881 2596
imp 2597 89
imp 2598 89
imp 255 2599
imp 2600 89
imp 2601 89
imp 238 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
= 1866 1270
imp 2611 89
all 2612
imp 2613 89
+ 1275 637
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2622 89
imp 1268 2623
imp 2624 89
imp 2625 89
imp 255 2626
imp 2627 89
imp 2628 89
imp 238 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 780 967
imp 2638 89
all 2639
imp 2640 89
+ 972 112
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
imp 2649 89
imp 960 2650
imp 2651 89
imp 2652 89
imp 255 2653
imp 2654 89
imp 2655 89
imp 238 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 1 2463
imp 2664 2665
imp 2637 2666
imp 1256 2667
= 1370 1691
imp 2669 89
all 2670
imp 2671 89
+ 1696 269
= 17 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2672 2678
imp 2679 89
imp 2680 89
imp 1689 2681
imp 2682 89
imp 2683 89
imp 255 2684
imp 2685 89
imp 2686 89
imp 238 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
= 677 1736
imp 2696 89
all 2697
imp 2698 89
+ 1741 127
= 17 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2699 2705
imp 2706 89
imp 2707 89
imp 1734 2708
imp 2709 89
imp 2710 89
imp 255 2711
imp 2712 89
imp 2713 89
imp 238 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
s 1726
= 258 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 313
all 2728
all 2729
all 2730
s 1095
* 2732 5
s 2733
= 780 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 112
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 89
imp 2731 2748
imp 2749 89
imp 2750 89
imp 255 2751
imp 2752 89
imp 2753 89
imp 238 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 1465
imp 2722 2763
imp 2695 2764
all 2765
all 2766
spec 1471 5 1913
spec 2767 1 2768
spec 1469 112 2769
spec 2668 17 2770
mp 1031 2771 1913
= 258 630
imp 2773 89
all 2774
imp 2775 89
imp 2776 313
all 2777
all 2778
all 2779
* 256 5
s 2781
= 1866 2782
imp 2783 89
all 2784
imp 2785 89
* 1 2782
+ 2787 637
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 89
imp 2780 2796
imp 2797 89
imp 2798 89
imp 255 2799
imp 2800 89
imp 2801 89
imp 238 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
subst 2810 127 6 1913 1913
mp 2610 2772 2811
= 1765 2782
imp 2813 89
all 2814
imp 2815 89
+ 2787 630
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
imp 2824 89
imp 2780 2825
imp 2826 89
imp 2827 89
imp 255 2828
imp 2829 89
imp 2830 89
imp 238 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
s 6
= 678 193
refl 676
law 2842
subst 2841 127 6 1913 2843
subst 2839 676 2840 2844 1913
mp 2583 2812 2845
refl 17
law 2847
subst 2556 17 2499 2846 2848
mp 2551 2555 2849
mp 2468 2550 2850
mp 2389 2462 2851
mp 1611 1913 2852
intro 2853
gen 2854
mp 1033 2382 2855
intro 2856
dne 2857
mp 1592 1913 2858
intro 2859
gen 2860
mp 2360 2381 2861
intro 2862
dne 2863
intro 2864
intro 2865
intro 2866
gen 2867
gen 2868
gen 2869
mp 1640 2357 2870
intro 2871
= 17 193
imp 2873 89
all 2874
spec 475 5 1913
mp 417 2876 1913
= 258 1143
imp 2878 89
all 2879
imp 2880 89
imp 2881 313
all 2882
all 2883
all 2884
* 257 5
s 2886
= 677 2887
imp 2888 89
all 2889
imp 2890 89
* 1 2887
+ 2892 127
= 17 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2891 2898
imp 2899 89
imp 2900 89
imp 2885 2901
imp 2902 89
imp 2903 89
imp 255 2904
imp 2905 89
imp 2906 89
imp 238 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
spec 1625 1 1913
spec 1624 5 2916
= 1370 2782
imp 2918 89
all 2919
imp 2920 89
+ 2787 269
= 17 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2921 2927
imp 2928 89
imp 2929 89
imp 2780 2930
imp 2931 89
imp 2932 89
imp 255 2933
imp 2934 89
imp 2935 89
imp 238 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
subst 2944 17 193 1913 1913
mp 2915 2917 2945
mp 417 1913 2946
intro 2947
gen 2948
mp 2875 2877 2949
intro 2950
dne 2951
intro 2952
intro 2953
gen 2954
gen 2955
mp 1630 2872 2956
intro 2957
imp 1134 421
all 2959
imp 1625 2960
all 2961
imp 1091 421
all 2963
ind 1625
= 1 5
spec 1093 1 1913
mp 1091 2967 1913
refl 1
law 2969
subst 2966 1 51 2968 2970
spec 92 51 1913
subst 421 51 1 2971 2972
intro 2973
gen 2974
mp 2964 2965 2975
imp 1325 89
all 2977
spec 1034 6 1913
spec 2374 1 2375
spec 2373 5 2980
imp 1213 421
spec 2982 1 1913
mp 1325 2983 1913
mp 421 2981 2984
= 677 967
imp 2986 89
all 2987
imp 2988 89
+ 972 127
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2997 89
imp 960 2998
imp 2999 89
imp 3000 89
imp 255 3001
imp 3002 89
imp 3003 89
imp 238 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 1464 108
imp 1424 3013
imp 2762 108
imp 2722 3015
all 3016
spec 1476 168 1913
spec 3017 1 3018
spec 3014 5 3019
mp 1325 3020 1913
mp 3012 3021 1913
mp 204 2985 3022
mp 417 1913 3023
intro 3024
gen 3025
mp 2978 2979 3026
intro 3027
dne 3028
intro 3029
gen 3030
intro 3031
gen 3032
mp 2962 2976 3033
mp 1626 2958 3034
intro 3035
+ 676 17
+ 3037 1
= 3038 135
imp 3039 89
all 3040
imp 3041 89
= 1613 3037
imp 3043 89
all 3044
imp 3045 89
+ 269 112
s 3047
+ 3048 1
+ 678 112
= 3049 3050
imp 3051 89
all 3052
imp 3053 89
+ 3050 1
= 3055 5
imp 3056 89
all 3057
imp 3058 89
= 3049 5
imp 3060 89
all 3061
imp 3062 89
imp 3059 3063
imp 3054 3064
+ 1488 1
= 3066 17
imp 3067 89
all 3068
imp 3069 89
= 3066 5
imp 3071 89
all 3072
imp 3073 89
imp 108 3074
imp 3070 3075
all 3076
+ 256 5
s 135
spec 125 3079 1913
spec 3077 3078 3080
spec 3065 25 3081
= 3079 3078
= 1612 1
imp 3084 3063
spec 110 3079 1913
spec 3085 3078 3086
= 1 3037
s 128
= 677 3089
spec 11 112 1913
spec 3090 5 3091
refl 3078
law 3093
subst 3088 3078 3079 3092 3094
mp 3083 3087 3095
mp 3046 3082 3096
= 1370 127
imp 3098 89
all 3099
imp 3100 89
+ 127 5
= 3055 3102
imp 3103 89
all 3104
imp 3105 89
imp 121 3106
imp 3101 3107
= 1765 269
imp 3109 89
all 3110
imp 3111 89
+ 1143 17
+ 3113 1
= 3114 593
imp 3115 89
all 3116
imp 3117 89
imp 108 3118
imp 3112 3119
all 3120
= 1866 112
imp 3122 89
all 3123
imp 3124 89
+ 873 17
+ 3126 1
= 3127 135
imp 3128 89
all 3129
imp 3130 89
imp 108 3131
imp 3125 3132
all 3133
all 3134
spec 144 256 1913
spec 3135 17 3136
spec 3121 5 3137
spec 3108 1 3138
mp 1611 3139 1913
mp 108 3140 1913
mp 3042 3097 3141
intro 3142
intro 3143
gen 3144
gen 3145
gen 3146
gen 3147
mp 1623 3036 3148
intro 3149
imp 501 89
spec 220 112 1994
spec 181 17 1913
imp 121 1596
imp 1611 3154
imp 108 1572
imp 1879 3156
all 3157
spec 125 168 1913
spec 3158 5 3159
spec 3155 17 3160
mp 1592 3161 1913
= 113 127
imp 3163 89
all 3164
imp 3165 89
imp 3166 1566
imp 1566 3166
imp 3168 89
imp 3167 3169
imp 3170 89
imp 950 3171
imp 1774 3172
imp 1929 1723
imp 1930 89
imp 3174 3175
imp 3176 89
imp 1031 3177
imp 1875 3178
all 3179
imp 512 1824
imp 1951 89
imp 3181 3182
imp 3183 89
imp 1031 3184
imp 1903 3185
all 3186
all 3187
spec 1587 112 1913
spec 3188 17 3189
spec 3180 5 3190
spec 3173 1 3191
mp 1577 3192 1913
mp 1031 3193 1913
mp 1579 1913 1913
intro 3195
intro 3196
mp 1581 3194 3197
intro 3198
dne 3199
mp 501 3200 1913
mp 512 3162 3201
mp 2008 3153 3202
intro 3203
mp 3151 3152 3204
intro 3205
mp 1597 1913 3206
imp 512 89
imp 464 556
spec 221 5 1913
spec 3209 17 3210
= 677 127
imp 3212 89
all 3213
imp 3214 89
spec 181 112 1913
spec 2413 1 2416
spec 3157 112 3217
mp 1596 3218 1913
mp 1578 1913 1913
intro 3220
intro 3221
mp 1581 3194 3222
intro 3223
dne 3224
mp 512 3225 1913
mp 501 3219 3226
mp 3215 3216 3227
intro 3228
mp 3208 3211 3229
intro 3230
mp 1598 3207 3231
intro 3232
intro 3233
intro 3234
gen 3235
gen 3236
gen 3237
gen 3238
mp 1607 3150 3239
intro 3240
imp 1562 89
all 3242
spec 1034 17 1913
spec 2323 1 2324
spec 123 127 3245
= 128 269
imp 3247 89
all 3248
imp 3249 89
imp 1719 121
imp 1397 3251
imp 3250 3252
= 2220 630
imp 3254 89
all 3255
imp 3256 89
imp 1820 108
imp 2280 3258
imp 3257 3259
all 3260
+ 630 1
= 3262 112
imp 3263 89
all 3264
imp 3265 89
= 677 1792
imp 3267 89
all 3268
imp 3269 89
+ 1797 127
= 17 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
imp 3278 89
imp 1790 3279
imp 3280 89
imp 3281 89
imp 255 3282
imp 3283 89
imp 3284 89
imp 238 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 1525
imp 3266 3294
all 3295
all 3296
spec 1530 17 1913
spec 3297 112 3298
spec 3261 5 3299
spec 3253 1 3300
mp 3166 3301 1913
mp 1256 3302 1913
mp 1562 3303 1913
mp 108 3246 3304
mp 1725 1913 1913
intro 3306
intro 3307
mp 1773 1913 3308
intro 3309
dne 3310
spec 1724 1 3311
mp 1562 3312 1913
mp 1566 3305 3313
mp 1929 1913 3314
intro 3315
gen 3316
mp 3243 3244 3317
intro 3318
dne 3319
intro 3320
mp 1578 1913 3321
imp 1592 89
imp 1596 89
imp 3324 501
spec 1534 17 1913
spec 3325 5 3326
imp 1213 89
all 3328
spec 1034 168 1913
= 1370 269
imp 3331 89
all 3332
imp 3333 89
spec 181 127 1913
= 1866 17
imp 3336 89
all 3337
imp 3338 89
imp 108 1870
imp 3339 3340
all 3341
spec 125 676 1913
spec 3342 1 3343
spec 2412 127 3344
mp 1771 1913 1913
intro 3346
intro 3347
mp 1773 1913 3348
intro 3349
dne 3350
spec 1770 1 3351
mp 1213 3352 1913
mp 1572 3345 3353
imp 121 108
imp 512 3355
spec 125 1 1913
spec 124 5 3357
spec 3356 127 3358
imp 1562 108
imp 2722 3360
imp 3101 3361
= 677 1837
imp 3363 89
all 3364
imp 3365 89
+ 1842 127
= 17 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 3374 89
imp 1835 3375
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
imp 1719 108
imp 3389 3390
imp 3112 3391
all 3392
v n12
s 3394
= 258 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 313
all 3400
all 3401
all 3402
* 1425 5
s 3404
= 677 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 127
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3403 3419
imp 3420 89
imp 3421 89
imp 255 3422
imp 3423 89
imp 3424 89
imp 238 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 1525
imp 3125 3434
all 3435
all 3436
spec 1530 256 1913
spec 3437 17 3438
spec 3393 1 3439
spec 3362 5 3440
mp 1611 3441 1913
mp 1213 3442 1913
mp 1256 3443 1913
mp 204 3359 3444
mp 1929 3445 1913
mp 1566 3354 3446
mp 3334 3335 3447
mp 89 1913 3448
intro 3449
gen 3450
mp 3329 3330 3451
intro 3452
dne 3453
intro 3454
mp 3323 3327 3455
intro 3456
mp 1579 3322 3457
intro 3458
intro 3459
intro 3460
gen 3461
gen 3462
gen 3463
gen 3464
mp 1588 3241 3465
intro 3466
imp 204 89
spec 220 5 1994
mp 3468 3469 1913
mp 186 1913 3470
intro 3471
dne 3472
intro 3473
gen 3474
gen 3475
mp 1535 3467 3476
intro 3477
+ 1681 630
= 258 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 313
all 3484
all 3485
all 3486
+ 637 112
s 3488
* 3489 5
s 3490
= 677 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 127
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3487 3505
imp 3506 89
imp 3507 89
imp 255 3508
imp 3509 89
imp 3510 89
imp 238 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
+ 1782 637
= 258 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 313
all 3525
all 3526
all 3527
+ 805 127
s 3529
* 3530 5
s 3531
= 780 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 112
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
imp 3545 89
imp 3528 3546
imp 3547 89
imp 3548 89
imp 255 3549
imp 3550 89
imp 3551 89
imp 238 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 750
+ 3394 637
= 258 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 313
all 3567
all 3568
all 3569
+ 838 127
s 3571
* 3572 5
s 3573
= 780 3574
imp 3575 89
all 3576
imp 3577 89
* 1 3574
+ 3579 112
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3578 3585
imp 3586 89
imp 3587 89
imp 3570 3588
imp 3589 89
imp 3590 89
imp 255 3591
imp 3592 89
imp 3593 89
imp 238 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 2228
all 3603
v n13
+ 3605 637
= 258 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 313
all 3611
all 3612
all 3613
+ 1681 127
s 3615
* 3616 5
s 3617
= 780 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 112
= 17 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
imp 3631 89
imp 3614 3632
imp 3633 89
imp 3634 89
imp 255 3635
imp 3636 89
imp 3637 89
imp 238 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 121
all 3647
all 3648
imp 1820 3649
spec 1523 127 1913
spec 3650 17 3651
mp 2695 3652 1913
spec 3604 1 3653
spec 3561 5 3654
= 1 593
refl 128
law 3657
subst 3656 128 112 1913 3658
subst 2944 112 128 3659 1913
mp 3519 3655 3660
mp 117 1913 3661
intro 3662
gen 3663
mp 131 1913 3664
intro 3665
dne 3666
intro 3667
intro 3668
intro 3669
gen 3670
gen 3671
gen 3672
gen 3673
mp 1531 3478 3674
intro 3675
+ 838 873
= 258 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 313
all 3682
all 3683
all 3684
+ 630 676
s 3686
* 3687 5
s 3688
= 780 3689
imp 3690 89
all 3691
imp 3692 89
* 1 3689
+ 3694 112
= 17 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3693 3700
imp 3701 89
imp 3702 89
imp 3685 3703
imp 3704 89
imp 3705 89
imp 255 3706
imp 3707 89
imp 3708 89
imp 238 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 121
all 3718
imp 1520 3719
all 3720
+ 805 0
= 258 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 313
all 3727
all 3728
all 3729
+ 269 0
s 3731
* 3732 5
s 3733
= 780 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 112
= 17 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
imp 3747 89
imp 3730 3748
imp 3749 89
imp 3750 89
imp 255 3751
imp 3752 89
imp 3753 89
imp 238 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 108
all 3763
ind 1520
= 17 1
imp 3766 121
spec 110 5 1913
spec 3767 1 3768
imp 1562 3766
imp 1397 3770
imp 1719 104
imp 2280 3772
all 3773
spec 1260 17 1913
spec 3774 5 3775
spec 3771 1 3776
mp 1256 3777 1913
= 677 2782
imp 3779 89
all 3780
imp 3781 89
+ 2787 127
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3782 3788
imp 3789 89
imp 3790 89
imp 2780 3791
imp 3792 89
imp 3793 89
imp 255 3794
imp 3795 89
imp 3796 89
imp 238 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
+ 17 0
add0 17
law 3807
subst 3805 3806 17 3808 1913
mp 950 3778 3809
mp 104 3769 3810
intro 3811
gen 3812
mp 3764 3765 3813
+ 1681 805
= 258 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 313
all 3820
all 3821
all 3822
+ 637 269
s 3824
* 3825 5
s 3826
= 780 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 112
= 17 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
imp 3840 89
imp 3823 3841
imp 3842 89
imp 3843 89
imp 255 3844
imp 3845 89
imp 3846 89
imp 238 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
spec 1034 135 1913
= 3262 17
imp 3859 89
all 3860
imp 3861 89
= 3262 5
imp 3863 89
all 3864
imp 3865 89
imp 108 3866
imp 3862 3867
all 3868
spec 125 112 1913
spec 3869 1 3870
spec 2230 5 3871
+ 1782 838
= 258 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 313
all 3878
all 3879
all 3880
+ 805 630
s 3882
* 3883 5
s 3884
= 780 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 112
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
imp 3898 89
imp 3881 3899
imp 3900 89
imp 3901 89
imp 255 3902
imp 3903 89
imp 3904 89
imp 238 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 2228
spec 3914 1 1913
mp 3855 3915 1913
mp 750 3872 3916
s 3815
= 258 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 313
all 3923
all 3924
all 3925
s 3825
* 3927 5
s 3928
= 677 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 127
= 17 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
imp 3942 89
imp 3926 3943
imp 3944 89
imp 3945 89
imp 255 3946
imp 3947 89
imp 3948 89
imp 238 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
= 677 3885
imp 3958 89
all 3959
imp 3960 89
+ 3890 127
= 17 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 3969 89
imp 3881 3970
imp 3971 89
imp 3972 89
imp 255 3973
imp 3974 89
imp 3975 89
imp 238 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
s 3873
= 258 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 313
all 3990
all 3991
all 3992
s 3883
* 3994 5
s 3995
= 780 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 112
= 17 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
imp 4009 89
imp 3993 4010
imp 4011 89
imp 4012 89
imp 255 4013
imp 4014 89
imp 4015 89
imp 238 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 108
imp 3984 4025
+ 3394 1681
= 258 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 313
all 4032
all 4033
all 4034
s 1478
* 4036 5
s 4037
= 677 4038
imp 4039 89
all 4040
imp 4041 89
* 1 4038
+ 4043 127
= 17 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4042 4049
imp 4050 89
imp 4051 89
imp 4035 4052
imp 4053 89
imp 4054 89
imp 255 4055
imp 4056 89
imp 4057 89
imp 238 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
s 4027
= 258 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 313
all 4072
all 4073
all 4074
s 4036
* 4076 5
s 4077
= 780 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 112
= 17 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
imp 4091 89
imp 4075 4092
imp 4093 89
imp 4094 89
imp 255 4095
imp 4096 89
imp 4097 89
imp 238 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 108
imp 4066 4107
all 4108
spec 1476 133 1913
spec 4109 1 4110
spec 4026 5 4111
mp 3855 4112 1913
+ 127 168
+ 269 256
= 4115 1
+ 17 127
+ 51 4117
= 1 3048
= 3048 1
+ 4117 51
+ 112 269
+ 4122 51
= 4123 1
+ 51 127
+ 17 4125
+ 112 223
+ 51 113
= 4127 4128
+ 127 8
+ 5 128
= 4130 4131
all 4132
spec 34 17 1913
spec 4133 51 4134
spec 4129 127 4135
+ 17 2432
+ 269 51
+ 112 4138
= 4139 113
+ 1 269
= 2220 4141
spec 15 127 1913
spec 4142 51 4143
refl 4137
law 4145
subst 4140 2432 4125 4144 4146
+ 4122 1
+ 112 2220
= 4148 4149
+ 3102 1
= 4151 4130
all 4152
spec 23 17 1913
spec 4153 127 4154
spec 4150 51 4155
subst 4124 4137 4126 4147 4156
subst 4124 4126 4118 4136 4157
s 4117
= 1 4123
+ 4117 0
s 4161
+ 4122 0
s 4163
= 4164 193
add0 4117
law 4166
refl 4162
law 4168
subst 4165 4161 4117 4167 4169
addS 4117 0
law 4171
subst 4124 4162 4159 4170 4172
refl 4121
law 4174
subst 4160 4121 4159 4173 4175
= 3048 193
spec 4142 17 4143
refl 1612
law 4179
subst 4177 133 4117 4178 4180
subst 4120 4159 4121 4176 4181
subst 4120 4121 4118 4158 4182
subst 4119 1612 4118 4183 4180
+ 51 17
+ 127 4185
+ 269 2424
= 4187 1
+ 51 133
+ 51 3047
= 4190 223
refl 4189
law 4192
subst 4191 133 4117 4178 4193
+ 269 223
+ 51 2220
= 4195 4196
+ 630 8
+ 5 3262
= 4198 4199
all 4200
spec 34 127 1913
spec 4201 51 4202
spec 4197 17 4203
subst 4188 4189 4118 4194 4204
= 4115 2220
= 256 1
= 113 2499
spec 15 17 1913
spec 4208 51 4209
= 1 2427
= 2427 1
s 3806
= 2436 193
refl 4213
law 4215
subst 4214 3806 17 3808 4216
addS 17 0
law 4218
subst 4212 4213 168 4217 4219
refl 2097
law 4221
subst 4211 2097 168 4220 4222
subst 4207 2097 4185 4210 4223
refl 4114
law 4225
subst 4206 168 4185 4224 4226
subst 4116 4186 4118 4205 4227
subst 4116 4118 1612 4184 4228
subst 2944 4114 1612 4229 1913
mp 3957 4113 4230
mp 204 3917 4231
mp 2320 1913 4232
intro 4233
gen 4234
mp 3857 3858 4235
intro 4236
dne 4237
intro 4238
gen 4239
intro 4240
gen 4241
mp 3721 3814 4242
intro 4243
gen 4244
gen 4245
mp 1524 3676 4246
intro 4247
= 17 0
imp 4249 89
spec 198 17 1913
mp 4250 4251 1913
spec 130 1 1913
= 3102 1
spec 2429 1 2430
subst 4254 2499 17 2849 4255
mp 114 4253 4256
intro 4257
mp 132 1913 4258
intro 4259
gen 4260
mp 1033 2382 4261
intro 4262
dne 4263
mp 117 1913 4264
intro 4265
gen 4266
mp 2360 4252 4267
intro 4268
dne 4269
mp 108 1913 4270
intro 4271
= 1 17
= 677 225
imp 4274 89
all 4275
imp 4276 89
+ 230 127
= 17 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4277 4283
imp 4284 89
imp 4285 89
imp 317 4286
imp 4287 89
imp 4288 89
imp 255 4289
imp 4290 89
imp 4291 89
imp 238 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
spec 1063 5 1913
subst 2944 17 0 1913 1913
mp 4300 4301 4302
refl 5
law 4304
subst 4273 5 0 4303 4305
spec 97 1 1913
subst 204 0 5 4306 4307
mp 108 1913 4308
intro 4309
mp 4250 4272 4310
intro 4311
dne 4312
intro 4313
intro 4314
gen 4315
gen 4316
gen 4317
mp 1477 4248 4318
intro 4319
+ 269 127
s 4321
+ 4322 1
= 4323 1436
imp 4324 89
all 4325
imp 4326 89
+ 1441 4321
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
imp 4335 89
imp 1433 4336
imp 4337 89
imp 4338 89
imp 255 4339
imp 4340 89
imp 4341 89
imp 238 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
= 677 2734
imp 4351 89
all 4352
imp 4353 89
+ 2739 127
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 2731 4363
imp 4364 89
imp 4365 89
imp 255 4366
imp 4367 89
imp 4368 89
imp 238 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 2762 104
imp 4377 4378
s 1827
= 258 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 313
all 4385
all 4386
all 4387
s 952
* 4389 5
s 4390
= 677 4391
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
imp 4388 4405
imp 4406 89
imp 4407 89
imp 255 4408
imp 4409 89
imp 4410 89
imp 238 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
= 780 4391
imp 4420 89
all 4421
imp 4422 89
+ 4396 112
= 17 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4423 4429
imp 4430 89
imp 4431 89
imp 4388 4432
imp 4433 89
imp 4434 89
imp 255 4435
imp 4436 89
imp 4437 89
imp 238 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 104
imp 4419 4447
all 4448
spec 1260 257 1913
spec 4449 1 4450
spec 4379 18 4451
mp 1464 4452 1913
= 1765 1691
imp 4454 89
all 4455
imp 4456 89
+ 1696 630
= 17 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
imp 4465 89
imp 1689 4466
imp 4467 89
imp 4468 89
imp 255 4469
imp 4470 89
imp 4471 89
imp 238 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
+ 630 112
s 4481
+ 4482 1
= 4483 2734
imp 4484 89
all 4485
imp 4486 89
+ 2739 4481
= 17 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4487 4493
imp 4494 89
imp 4495 89
imp 2731 4496
imp 4497 89
imp 4498 89
imp 255 4499
imp 4500 89
imp 4501 89
imp 238 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 1764 4510
imp 4480 4511
= 1337 4391
imp 4513 89
all 4514
imp 4515 89
+ 4396 1335
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
imp 4524 89
imp 4388 4525
imp 4526 89
imp 4527 89
imp 255 4528
imp 4529 89
imp 4530 89
imp 238 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 1865 4539
imp 3293 4540
all 4541
spec 1368 112 1913
spec 4542 17 4543
spec 4512 5 4544
mp 1397 4545 1913
mp 1424 4546 1913
mp 4350 4453 4547
intro 4548
intro 4549
intro 4550
gen 4551
gen 4552
gen 4553
gen 4554
mp 1472 4320 4555
intro 4556
= 963 1436
imp 4558 89
all 4559
imp 4560 89
+ 1441 961
= 17 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4561 4567
imp 4568 89
imp 4569 89
imp 1433 4570
imp 4571 89
imp 4572 89
imp 255 4573
imp 4574 89
imp 4575 89
imp 238 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 1562 4585
imp 4586 89
imp 4587 89
all 4588
= 963 2734
imp 4590 89
all 4591
imp 4592 89
+ 2739 961
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4593 4599
imp 4600 89
imp 4601 89
imp 2731 4602
imp 4603 89
imp 4604 89
imp 255 4605
imp 4606 89
imp 4607 89
imp 238 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 1719 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 1213 4622
spec 1003 17 1913
spec 4623 1 4624
mp 1325 4625 1913
s 4122
+ 4627 1
= 4628 2734
imp 4629 89
all 4630
imp 4631 89
+ 2739 4122
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 2731 4641
imp 4642 89
imp 4643 89
imp 255 4644
imp 4645 89
imp 4646 89
imp 238 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 1820 104
imp 3293 4656
all 4657
spec 1260 112 1913
spec 4658 1 4659
spec 3773 17 4660
mp 1562 1913 1913
intro 4662
intro 4663
mp 4586 1913 4664
intro 4665
dne 4666
mp 1562 4661 4667
mp 1397 4668 1913
mp 4584 1913 1913
intro 4670
intro 4671
mp 4586 1913 4672
intro 4673
dne 4674
subst 4655 1 17 4669 4675
mp 4350 1913 4676
intro 4677
gen 4678
mp 4589 4626 4679
intro 4680
dne 4681
intro 4682
intro 4683
gen 4684
gen 4685
gen 4686
mp 1369 4557 4687
intro 4688
spec 1332 1 1913
mp 1260 1913 1913
intro 4691
intro 4692
mp 1331 4690 4693
intro 4694
dne 4695
gen 4696
mp 1334 4689 4697
intro 4698
imp 2664 104
imp 3012 4700
all 4701
all 4702
imp 4703 89
imp 1329 4704
imp 4705 89
imp 1332 4706
all 4707
imp 1062 104
imp 4300 4709
all 4710
all 4711
= 677 242
imp 4713 89
all 4714
imp 4715 89
+ 247 127
= 17 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4716 4722
imp 4723 89
imp 4724 89
imp 345 4725
imp 4726 89
imp 4727 89
imp 255 4728
imp 4729 89
imp 4730 89
imp 238 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 1091 104
imp 4739 4740
all 4741
all 4742
imp 4743 89
imp 4712 4744
imp 4745 89
ind 1332
spec 1063 1 1913
mp 1062 4748 1913
subst 2966 1 0 4749 2970
mp 4300 4301 1913
subst 3766 0 1 4750 4751
intro 4752
intro 4753
gen 4754
gen 4755
mp 4712 1913 4756
spec 1093 5 1913
mp 4739 4758 1913
subst 3766 51 1 2971 4759
intro 4760
intro 4761
gen 4762
gen 4763
mp 4743 4757 4764
intro 4765
mp 4746 4747 4766
mp 1329 1913 1913
intro 4768
intro 4769
mp 1331 1913 4770
intro 4771
dne 4772
mp 1329 1913 4773
= 112 8
imp 4775 89
imp 1764 4776
imp 4777 89
imp 4778 89
imp 2280 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 1865 1215
imp 4787 89
imp 4788 89
imp 3293 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 1464 4797
spec 1228 17 1913
spec 4798 5 4799
mp 3012 4800 1913
= 112 17
= 258 3394
imp 4803 89
all 4804
imp 4805 89
imp 4806 313
all 4807
all 4808
all 4809
* 1174 5
s 4811
= 677 4812
imp 4813 89
all 4814
imp 4815 89
* 1 4812
+ 4817 127
= 17 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
imp 4825 89
imp 4810 4826
imp 4827 89
imp 4828 89
imp 255 4829
imp 4830 89
imp 4831 89
imp 238 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
= 780 3405
imp 4841 89
all 4842
imp 4843 89
+ 3410 112
= 17 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4844 4850
imp 4851 89
imp 4852 89
imp 3403 4853
imp 4854 89
imp 4855 89
imp 255 4856
imp 4857 89
imp 4858 89
imp 238 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
= 127 8
imp 4868 89
imp 4867 4869
imp 4870 89
imp 4871 89
imp 4840 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
= 1370 2734
imp 4880 89
all 4881
imp 4882 89
+ 2739 269
= 17 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4883 4889
imp 4890 89
imp 4891 89
imp 2731 4892
imp 4893 89
imp 4894 89
imp 255 4895
imp 4896 89
imp 4897 89
imp 238 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
= 258 3605
imp 4907 89
all 4908
imp 4909 89
imp 4910 313
all 4911
all 4912
all 4913
* 1726 5
s 4915
= 677 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 127
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
imp 4929 89
imp 4914 4930
imp 4931 89
imp 4932 89
imp 255 4933
imp 4934 89
imp 4935 89
imp 238 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
s 3605
= 258 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 313
all 4950
all 4951
all 4952
* 2723 5
s 4954
= 780 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 112
= 17 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
imp 4968 89
imp 4953 4969
imp 4970 89
imp 4971 89
imp 255 4972
imp 4973 89
imp 4974 89
imp 238 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 1215
imp 4984 89
imp 4985 89
imp 4944 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4446 4994
spec 1228 127 1913
spec 4995 17 4996
mp 4906 4997 1913
= 127 112
= 269 127
= 630 1
+ 112 17
= 1335 1
= 1 269
refl 127
law 5005
subst 5004 127 8 1913 5006
= 2499 18
= 1 127
= 1765 4812
imp 5010 89
all 5011
imp 5012 89
+ 4817 630
= 17 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5013 5019
imp 5020 89
imp 5021 89
imp 4810 5022
imp 5023 89
imp 5024 89
imp 255 5025
imp 5026 89
imp 5027 89
imp 238 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
= 1866 4916
imp 5037 89
all 5038
imp 5039 89
+ 4921 637
= 17 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5040 5046
imp 5047 89
imp 5048 89
imp 4914 5049
imp 5050 89
imp 5051 89
imp 255 5052
imp 5053 89
imp 5054 89
imp 238 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
= 780 4916
imp 5064 89
all 5065
imp 5066 89
+ 4921 112
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5067 5073
imp 5074 89
imp 5075 89
imp 4914 5076
imp 5077 89
imp 5078 89
imp 255 5079
imp 5080 89
imp 5081 89
imp 238 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
= 127 1
imp 5090 5091
imp 5063 5092
v n14
= 258 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 313
all 5099
all 5100
all 5101
* 1827 5
s 5103
= 677 5104
imp 5105 89
all 5106
imp 5107 89
* 1 5104
+ 5109 127
= 17 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5108 5115
imp 5116 89
imp 5117 89
imp 5102 5118
imp 5119 89
imp 5120 89
imp 255 5121
imp 5122 89
imp 5123 89
imp 238 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
= 780 5104
imp 5133 89
all 5134
imp 5135 89
+ 5109 112
= 17 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5136 5142
imp 5143 89
imp 5144 89
imp 5102 5145
imp 5146 89
imp 5147 89
imp 255 5148
imp 5149 89
imp 5150 89
imp 238 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 104
imp 5132 5160
all 5161
all 5162
s 5094
= 258 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 313
all 5169
all 5170
all 5171
* 4380 5
s 5173
= 677 5174
imp 5175 89
all 5176
imp 5177 89
* 1 5174
+ 5179 127
= 17 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5178 5185
imp 5186 89
imp 5187 89
imp 5172 5188
imp 5189 89
imp 5190 89
imp 255 5191
imp 5192 89
imp 5193 89
imp 238 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
= 780 5174
imp 5203 89
all 5204
imp 5205 89
+ 5179 112
= 17 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5206 5212
imp 5213 89
imp 5214 89
imp 5172 5215
imp 5216 89
imp 5217 89
imp 255 5218
imp 5219 89
imp 5220 89
imp 238 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 104
imp 5202 5230
all 5231
all 5232
imp 5233 89
imp 5163 5234
mp 5163 1913 1913
intro 5236
intro 5237
mp 5235 1913 5238
intro 5239
dne 5240
spec 5162 112 5241
spec 5093 5 5242
mp 5036 5243 1913
mp 4840 5244 1913
refl 112
law 5246
subst 5009 112 5 5245 5247
= 25 18
= 1370 3405
imp 5250 89
all 5251
imp 5252 89
+ 3410 269
= 17 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5253 5259
imp 5260 89
imp 5261 89
imp 3403 5262
imp 5263 89
imp 5264 89
imp 255 5265
imp 5266 89
imp 5267 89
imp 238 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
= 1765 4955
imp 5277 89
all 5278
imp 5279 89
+ 4960 630
= 17 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5280 5286
imp 5287 89
imp 5288 89
imp 4953 5289
imp 5290 89
imp 5291 89
imp 255 5292
imp 5293 89
imp 5294 89
imp 238 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
= 112 1
imp 4983 5304
imp 5303 5305
mp 5233 1913 1913
intro 5307
intro 5308
mp 5235 1913 5309
intro 5310
dne 5311
spec 5232 17 5312
spec 5306 1 5313
mp 5276 5314 1913
mp 4867 5315 1913
subst 2556 17 1 5316 2848
refl 8
law 5318
subst 5249 1 17 5317 5319
subst 5008 5 112 5248 5320
subst 5003 8 127 5007 5321
subst 5001 5002 127 5322 1913
intro 5323
mp 4868 1913 1913
intro 5325
intro 5326
mp 4870 1913 5327
intro 5328
dne 5329
mp 4868 5324 5330
intro 5331
mp 4867 1913 1913
intro 5333
intro 5334
mp 4870 1913 5335
intro 5336
dne 5337
mp 4867 5332 5338
intro 5339
mp 4871 1913 1913
intro 5341
intro 5342
mp 4873 1913 5343
intro 5344
dne 5345
mp 4871 5340 5346
intro 5347
mp 4840 1913 1913
intro 5349
intro 5350
mp 4873 1913 5351
intro 5352
dne 5353
mp 4840 5348 5354
intro 5355
mp 4874 5356 1913
mp 5000 1913 5357
intro 5358
gen 5359
mp 4876 1913 5360
intro 5361
dne 5362
mp 4999 1913 5363
intro 5364
gen 5365
mp 4879 4998 5366
intro 5367
dne 5368
intro 5369
mp 4775 1913 1913
intro 5371
intro 5372
mp 4777 1913 5373
intro 5374
dne 5375
mp 4775 5370 5376
intro 5377
mp 1764 1913 1913
intro 5379
intro 5380
mp 4777 1913 5381
intro 5382
dne 5383
mp 1764 5378 5384
intro 5385
mp 4778 1913 1913
intro 5387
intro 5388
mp 4780 1913 5389
intro 5390
dne 5391
mp 4778 5386 5392
intro 5393
mp 2280 1913 1913
intro 5395
intro 5396
mp 4780 1913 5397
intro 5398
dne 5399
mp 2280 5394 5400
intro 5401
mp 4781 5402 1913
mp 4802 1913 5403
intro 5404
gen 5405
mp 4783 1913 5406
intro 5407
dne 5408
mp 37 1913 5409
intro 5410
gen 5411
mp 4786 4801 5412
intro 5413
dne 5414
intro 5415
intro 5416
gen 5417
gen 5418
mp 4703 4774 5419
intro 5420
intro 5421
gen 5422
mp 4708 4767 5423
mp 1333 4699 5424
intro 5425
imp 4786 89
imp 1865 4869
imp 5428 89
imp 5429 89
imp 3293 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
* 678 17
s 5439
= 7 5440
imp 5441 89
all 5442
imp 5443 89
* 1 5440
+ 5445 5
= 112 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5444 5451
imp 5452 89
imp 5453 89
all 5454
= 269 395
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 384 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
all 5465
spec 412 5 1913
spec 5466 1 5467
spec 410 112 5468
= 269 8
imp 5470 89
imp 4867 5471
imp 5472 89
imp 5473 89
imp 4840 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
* 1183 112
s 5483
= 7 5484
imp 5485 89
all 5486
imp 5487 89
* 1 5484
+ 5489 5
= 127 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5488 5495
imp 5496 89
imp 5497 89
all 5498
imp 862 89
all 5500
imp 5501 89
= 630 395
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 384 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
all 5512
spec 412 17 1913
spec 5513 5 5514
spec 5502 676 5515
= 630 8
imp 5517 89
imp 4983 5518
imp 5519 89
imp 5520 89
imp 4944 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 1370 4812
imp 5530 89
all 5531
imp 5532 89
+ 4817 269
= 17 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5533 5539
imp 5540 89
imp 5541 89
imp 4810 5542
imp 5543 89
imp 5544 89
imp 255 5545
imp 5546 89
imp 5547 89
imp 238 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
= 269 25
imp 5557 89
imp 4867 5558
imp 5559 89
imp 5560 89
imp 5556 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
spec 5527 5 1913
spec 5564 1 1913
= 269 231
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 229 5573
imp 5574 89
= 269 248
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 246 5580
imp 5581 89
= 805 271
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 268 5587
imp 5588 89
= 805 286
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 284 5594
imp 5595 89
= 805 304
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 302 5601
imp 5602 89
imp 5596 5603
imp 5589 5604
imp 1685 5605
all 5606
all 5607
all 5608
= 269 1697
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 1695 5614
imp 5615 89
imp 5616 89
imp 5609 5617
imp 5618 89
imp 5619 89
imp 5582 5620
imp 5621 89
imp 5622 89
imp 5575 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
spec 3291 112 1913
* 51 112
s 5630
= 223 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 0
= 127 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
* 239 112
s 5645
= 240 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 51
= 127 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5650 5657
imp 5658 89
* 256 630
s 5660
= 169 5661
imp 5662 89
all 5663
imp 5664 89
* 1 5661
+ 5666 17
= 637 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5665 5672
imp 5673 89
* 257 630
s 5675
= 7 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 5
= 637 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
* 296 630
s 5690
= 295 5691
imp 5692 89
all 5693
imp 5694 89
* 1 5691
+ 5696 18
= 637 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5695 5702
imp 5703 89
imp 5689 5704
imp 5674 5705
imp 1138 5706
all 5707
all 5708
all 5709
* 1143 112
s 5711
= 169 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 17
= 127 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
imp 5725 89
imp 5710 5726
imp 5727 89
imp 5728 89
imp 5659 5729
imp 5730 89
imp 5731 89
imp 5644 5732
imp 5733 89
spec 5626 17 1913
mp 5644 1913 1913
mp 5659 1913 1913
+ 882 1
= 5738 2723
imp 5739 89
all 5740
imp 5741 89
* 676 637
s 5743
= 780 5744
imp 5745 89
all 5746
imp 5747 89
* 1 5744
+ 5749 112
= 805 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5748 5755
imp 5756 89
* 882 637
s 5758
= 7 5759
imp 5760 89
all 5761
imp 5762 89
* 1 5759
+ 5764 5
= 805 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5763 5770
imp 5771 89
+ 3079 1
* 1104 637
s 5774
= 5773 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 135
= 805 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
imp 5772 5788
imp 5757 5789
imp 5742 5790
+ 964 1
= 5792 4380
imp 5793 89
all 5794
imp 5795 89
* 678 805
s 5797
= 169 5798
imp 5799 89
all 5800
imp 5801 89
* 1 5798
+ 5803 17
= 838 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5802 5809
imp 5810 89
* 964 805
s 5812
= 7 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 5
= 838 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
* 965 805
s 5827
= 295 5828
imp 5829 89
all 5830
imp 5831 89
* 1 5828
+ 5833 18
= 838 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5832 5839
imp 5840 89
imp 5826 5841
imp 5811 5842
imp 5796 5843
all 5844
s 3395
= 258 5846
imp 5847 89
all 5848
imp 5849 89
* 256 838
s 5851
= 169 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 17
= 1681 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
* 257 838
s 5866
= 7 5867
imp 5868 89
all 5869
imp 5870 89
* 1 5867
+ 5872 5
= 1681 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5871 5878
imp 5879 89
* 296 838
s 5881
= 295 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 18
= 1681 5888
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
all 5899
spec 5900 17 1913
spec 5845 5 5901
spec 5791 1 5902
+ 838 1
= 5904 1425
imp 5905 89
all 5906
imp 5907 89
= 5738 1681
imp 5909 89
all 5910
imp 5911 89
+ 1681 1
= 5913 5
imp 5914 89
all 5915
imp 5916 89
= 5738 5
imp 5918 89
all 5919
imp 5920 89
imp 5917 5921
imp 5912 5922
= 5792 17
imp 5924 89
all 5925
imp 5926 89
= 5792 5
imp 5928 89
all 5929
imp 5930 89
imp 108 5931
imp 5927 5932
all 5933
s 168
spec 125 5935 1913
spec 5934 805 5936
spec 5923 952 5937
mp 1138 5938 1913
+ 1174 1
= 5940 1425
imp 5941 89
all 5942
imp 5943 89
= 5904 1174
imp 5945 89
all 5946
imp 5947 89
= 5913 1726
imp 5949 89
all 5950
imp 5951 89
+ 1726 1
= 5953 5
imp 5954 89
all 5955
imp 5956 89
imp 5957 5917
imp 5952 5958
+ 1782 1
= 5960 17
imp 5961 89
all 5962
imp 5963 89
= 5960 5
imp 5965 89
all 5966
imp 5967 89
imp 108 5968
imp 5964 5969
all 5970
spec 125 805 1913
spec 5971 951 5972
spec 5959 952 5973
spec 102 805 1913
mp 5948 5974 5975
= 5940 1174
imp 5977 89
all 5978
imp 5979 89
= 5953 1726
imp 5981 89
all 5982
imp 5983 89
imp 5957 5957
imp 5984 5985
+ 1827 1
= 5987 17
imp 5988 89
all 5989
imp 5990 89
= 5987 5
imp 5992 89
all 5993
imp 5994 89
imp 108 5995
imp 5991 5996
all 5997
spec 125 951 1913
spec 5998 951 5999
spec 5986 952 6000
spec 92 951 1913
mp 5980 6001 6002
spec 102 951 1913
mp 5944 6003 6004
mp 5944 5976 6005
mp 5908 5939 6006
mp 1429 5903 6007
mp 5674 6008 1913
mp 5689 6009 1913
intro 6010
intro 6011
intro 6012
gen 6013
gen 6014
gen 6015
mp 5710 1913 6016
mp 5725 6017 1913
intro 6018
mp 5728 5737 6019
intro 6020
mp 5731 5736 6021
intro 6022
mp 5734 5735 6023
intro 6024
mp 5628 5629 6025
intro 6026
mp 3293 1913 6027
imp 1730 5605
all 6029
all 6030
all 6031
= 169 1736
imp 6033 89
all 6034
imp 6035 89
+ 1741 17
= 269 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6036 6042
imp 6043 89
imp 6044 89
imp 6032 6045
imp 6046 89
imp 6047 89
imp 5582 6048
imp 6049 89
imp 6050 89
imp 5575 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
spec 1863 112 1913
imp 1178 5706
all 6058
all 6059
all 6060
imp 6061 5498
imp 6062 89
imp 6063 89
imp 5659 6064
imp 6065 89
imp 6066 89
imp 5644 6067
imp 6068 89
spec 6054 17 1913
= 5738 1726
imp 6071 89
all 6072
imp 6073 89
imp 5957 5921
imp 6074 6075
spec 5934 951 5936
spec 6076 952 6077
mp 1178 6078 1913
mp 5944 6079 6004
mp 1429 5903 6080
mp 5674 6081 1913
mp 5689 6082 1913
intro 6083
intro 6084
intro 6085
gen 6086
gen 6087
gen 6088
mp 6061 1913 6089
mp 5497 6090 1913
intro 6091
mp 6063 5737 6092
intro 6093
mp 6066 5736 6094
intro 6095
mp 6069 6070 6096
intro 6097
mp 6056 6057 6098
intro 6099
mp 1865 1913 6100
* 1434 112
s 6102
= 295 6103
imp 6104 89
all 6105
imp 6106 89
* 1 6103
+ 6108 18
= 127 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
= 1370 6103
imp 6117 89
all 6118
imp 6119 89
+ 6108 269
= 127 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
* 2732 127
s 6129
= 1765 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 630
= 269 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
= 7 6130
imp 6144 89
all 6145
imp 6146 89
+ 6135 5
= 269 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6147 6153
imp 6154 89
= 269 1
imp 6155 6156
imp 6143 6157
* 4389 269
s 6159
= 169 6160
imp 6161 89
all 6162
imp 6163 89
* 1 6160
+ 6165 17
= 630 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6164 6171
imp 6172 89
= 7 6160
imp 6174 89
all 6175
imp 6176 89
+ 6165 5
= 630 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6177 6183
imp 6184 89
imp 6185 104
imp 6173 6186
all 6187
= 7 5661
imp 6189 89
all 6190
imp 6191 89
+ 5666 5
= 637 6193
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 6192 6198
imp 6199 89
imp 6200 104
imp 5674 6201
all 6202
all 6203
= 805 732
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 731 6209
imp 6210 89
imp 6211 104
imp 5589 6212
all 6213
all 6214
all 6215
spec 745 112 1913
spec 6216 17 6217
spec 6204 964 6218
spec 6188 127 6219
spec 6158 8 6220
mp 6128 6221 1913
+ 1183 1
= 6223 1183
imp 6224 89
all 6225
imp 6226 89
+ 1095 1
= 6228 1095
imp 6229 89
all 6230
imp 6231 89
* 873 127
s 6233
= 780 6234
imp 6235 89
all 6236
imp 6237 89
* 1 6234
+ 6239 112
= 269 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6238 6245
imp 6246 89
* 1095 127
s 6248
= 7 6249
imp 6250 89
all 6251
imp 6252 89
* 1 6249
+ 6254 5
= 269 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6253 6260
imp 6261 89
= 5773 6130
imp 6263 89
all 6264
imp 6265 89
+ 6135 135
= 269 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6266 6272
imp 6273 89
imp 6262 6274
imp 6247 6275
imp 6232 6276
+ 952 1
= 6278 952
imp 6279 89
all 6280
imp 6281 89
* 951 269
s 6283
= 169 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 17
= 630 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
* 952 269
s 6298
= 7 6299
imp 6300 89
all 6301
imp 6302 89
* 1 6299
+ 6304 5
= 630 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 6303 6310
imp 6311 89
= 295 6160
imp 6313 89
all 6314
imp 6315 89
+ 6165 18
= 630 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6316 6322
imp 6323 89
imp 6312 6324
imp 6297 6325
imp 6282 6326
all 6327
imp 1429 5706
all 6329
all 6330
spec 6331 269 1913
spec 6328 5 6332
spec 6277 1 6333
spec 92 964 1913
mp 6227 6334 6335
mp 5725 6336 1913
mp 5497 6337 1913
mp 6116 6222 6338
mp 4868 6101 6339
intro 6340
mp 5429 6028 6341
intro 6342
mp 5432 5568 6343
intro 6344
mp 5566 5567 6345
intro 6346
mp 5529 1913 6347
intro 6348
gen 6349
mp 5499 5516 6350
intro 6351
dne 6352
mp 5482 1913 6353
intro 6354
gen 6355
mp 5455 5469 6356
intro 6357
dne 6358
intro 6359
mp 1119 1913 1913
intro 6361
intro 6362
mp 1121 1913 6363
intro 6364
dne 6365
mp 1119 6360 6366
intro 6367
mp 1103 1913 1913
intro 6369
intro 6370
mp 1121 1913 6371
intro 6372
dne 6373
mp 1103 6368 6374
intro 6375
mp 1122 1913 1913
intro 6377
intro 6378
mp 1124 1913 6379
intro 6380
dne 6381
mp 1122 6376 6382
intro 6383
mp 255 1913 1913
intro 6385
intro 6386
mp 1124 1913 6387
intro 6388
dne 6389
mp 255 6384 6390
intro 6391
mp 1125 1913 1913
intro 6393
intro 6394
mp 1127 1913 6395
intro 6396
dne 6397
mp 1125 6392 6398
intro 6399
mp 238 1913 1913
intro 6401
intro 6402
mp 1127 1913 6403
intro 6404
dne 6405
mp 238 6400 6406
intro 6407
mp 1128 6408 1913
mp 5438 1913 6409
intro 6410
gen 6411
mp 1130 1913 6412
intro 6413
dne 6414
mp 5427 1913 6415
intro 6416
gen 6417
mp 1133 1913 6418
intro 6419
dne 6420
intro 6421
gen 6422
gen 6423
mp 1229 5426 6424
intro 6425
= 5 51
= 17 51
* 239 17
s 6429
= 677 6430
imp 6431 89
all 6432
imp 6433 89
* 1 6430
+ 6435 127
= 112 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6434 6441
imp 6442 89
= 7 6430
imp 6444 89
all 6445
imp 6446 89
+ 6435 5
= 112 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 5304
imp 6443 6456
= 169 5646
imp 6458 89
all 6459
imp 6460 89
+ 5651 17
= 127 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6461 6467
imp 6468 89
= 7 5646
imp 6470 89
all 6471
imp 6472 89
+ 5651 5
= 127 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6473 6479
imp 6480 89
imp 6481 104
imp 6469 6482
all 6483
= 630 271
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 268 6489
imp 6490 89
= 630 732
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 731 6496
imp 6497 89
imp 6498 104
imp 6491 6499
all 6500
all 6501
all 6502
spec 745 5 1913
spec 6503 1 6504
spec 743 51 6505
spec 6484 17 6506
spec 6457 51 6507
mp 1076 6508 1913
mp 255 6509 1913
intro 6510
mp 1076 1913 1913
intro 6512
intro 6513
mp 1078 1913 6514
intro 6515
dne 6516
mp 1076 6511 6517
intro 6518
mp 345 1913 1913
intro 6520
intro 6521
mp 1078 1913 6522
intro 6523
dne 6524
mp 345 6519 6525
intro 6526
mp 1079 1913 1913
intro 6528
intro 6529
mp 1081 1913 6530
intro 6531
dne 6532
mp 1079 6527 6533
intro 6534
mp 1081 1913 6387
intro 6536
dne 6537
mp 255 6535 6538
intro 6539
mp 1082 1913 1913
intro 6541
intro 6542
mp 1084 1913 6543
intro 6544
dne 6545
mp 1082 6540 6546
intro 6547
mp 1084 1913 6403
intro 6549
dne 6550
mp 238 6548 6551
intro 6552
mp 1085 6553 1913
mp 6428 1913 6554
intro 6555
gen 6556
mp 1087 1913 6557
intro 6558
dne 6559
mp 6427 1913 6560
intro 6561
gen 6562
mp 1090 1913 6563
intro 6564
dne 6565
intro 6566
gen 6567
mp 1094 6426 6568
intro 6569
= 5 0
* 51 17
s 6572
= 677 6573
imp 6574 89
all 6575
imp 6576 89
* 1 6573
+ 6578 127
= 112 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6577 6584
imp 6585 89
= 7 6573
imp 6587 89
all 6588
imp 6589 89
+ 6578 5
= 112 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6590 6596
imp 6597 89
imp 6598 5304
imp 6586 6599
= 169 5631
imp 6601 89
all 6602
imp 6603 89
+ 5636 17
= 127 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6604 6610
imp 6611 89
= 7 5631
imp 6613 89
all 6614
imp 6615 89
+ 5636 5
= 127 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6616 6622
imp 6623 89
imp 6624 104
imp 6612 6625
all 6626
spec 743 0 6505
spec 6627 17 6628
spec 6600 0 6629
mp 1047 6630 1913
mp 238 6631 1913
intro 6632
mp 1047 1913 1913
intro 6634
intro 6635
mp 1049 1913 6636
intro 6637
dne 6638
mp 1047 6633 6639
intro 6640
mp 317 1913 1913
intro 6642
intro 6643
mp 1049 1913 6644
intro 6645
dne 6646
mp 317 6641 6647
intro 6648
mp 1050 1913 1913
intro 6650
intro 6651
mp 1052 1913 6652
intro 6653
dne 6654
mp 1050 6649 6655
intro 6656
mp 1052 1913 6387
intro 6658
dne 6659
mp 255 6657 6660
intro 6661
mp 1053 1913 1913
intro 6663
intro 6664
mp 1055 1913 6665
intro 6666
dne 6667
mp 1053 6662 6668
intro 6669
mp 1055 1913 6403
intro 6671
dne 6672
mp 238 6670 6673
intro 6674
mp 1056 6675 1913
mp 4249 1913 6676
intro 6677
gen 6678
mp 1058 1913 6679
intro 6680
dne 6681
mp 6571 1913 6682
intro 6683
gen 6684
mp 1061 1913 6685
intro 6686
dne 6687
intro 6688
gen 6689
mp 1064 6570 6690
intro 6691
imp 1034 1007
all 6693
imp 1062 89
all 6695
imp 6696 89
ind 1034
spec 6695 0 1913
mp 332 6699 1913
intro 6700
mp 6697 6698 6701
spec 1007 1 1913
intro 6703
gen 6704
mp 6694 6702 6705
mp 1035 6692 6706
intro 6707
imp 1134 89
all 6709
imp 6710 89
imp 1007 6711
all 6712
imp 1091 89
all 6714
imp 6715 89
ind 1007
spec 6714 51 1913
mp 360 6718 1913
intro 6719
mp 6716 6717 6720
imp 2664 89
all 6722
imp 6723 89
imp 4589 89
imp 1325 6725
spec 1003 5 1913
spec 6726 1 6727
mp 912 6728 1913
imp 1464 89
all 6730
imp 6731 89
spec 6730 13 1913
mp 995 1913 1913
intro 6734
intro 6735
mp 997 1913 6736
intro 6737
dne 6738
mp 995 6733 6739
intro 6740
mp 6732 1913 6741
intro 6742
gen 6743
mp 1000 6729 6744
intro 6745
dne 6746
mp 6724 1913 6747
intro 6748
gen 6749
mp 1006 1913 6750
intro 6751
dne 6752
intro 6753
gen 6754
mp 6713 6721 6755
mp 1008 6708 6756
intro 6757
= 4628 1436
imp 6759 89
all 6760
imp 6761 89
+ 1441 4122
= 17 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6770 89
imp 1433 6771
imp 6772 89
imp 6773 89
imp 255 6774
imp 6775 89
imp 6776 89
imp 238 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 1562 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
+ 112 630
s 6792
+ 6793 1
= 6794 2734
imp 6795 89
all 6796
imp 6797 89
+ 2739 6792
= 17 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6798 6804
imp 6805 89
imp 6806 89
imp 2731 6807
imp 6808 89
imp 6809 89
imp 255 6810
imp 6811 89
imp 6812 89
imp 238 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 1719 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
+ 112 637
s 6828
+ 6829 1
= 6830 4391
imp 6831 89
all 6832
imp 6833 89
+ 4396 6828
= 17 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6834 6840
imp 6841 89
imp 6842 89
imp 4388 6843
imp 6844 89
imp 6845 89
imp 255 6846
imp 6847 89
imp 6848 89
imp 238 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 1820 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
spec 6861 1 1913
= 127 231
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 229 6869
imp 6870 89
= 127 248
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 246 6876
imp 6877 89
= 637 271
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 268 6883
imp 6884 89
= 637 286
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 284 6890
imp 6891 89
= 637 304
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 302 6897
imp 6898 89
imp 6892 6899
imp 6885 6900
imp 1138 6901
all 6902
all 6903
all 6904
= 169 1145
imp 6906 89
all 6907
imp 6908 89
+ 1150 17
= 127 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6909 6915
imp 6916 89
imp 6917 89
imp 6905 6918
imp 6919 89
imp 6920 89
imp 6878 6921
imp 6922 89
imp 6923 89
imp 6871 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
spec 1717 17 1913
= 223 6573
imp 6931 89
all 6932
imp 6933 89
+ 6578 0
= 112 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
= 240 6430
imp 6943 89
all 6944
imp 6945 89
+ 6435 51
= 112 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
= 169 517
imp 6955 89
all 6956
imp 6957 89
* 1 517
+ 6959 17
= 630 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
* 257 269
s 6968
= 7 6969
imp 6970 89
all 6971
imp 6972 89
* 1 6969
+ 6974 5
= 630 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6973 6980
imp 6981 89
* 296 269
s 6983
= 295 6984
imp 6985 89
all 6986
imp 6987 89
* 1 6984
+ 6989 18
= 630 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6988 6995
imp 6996 89
imp 6982 6997
imp 6967 6998
imp 916 6999
all 7000
all 7001
all 7002
imp 7003 5454
imp 7004 89
imp 7005 89
imp 6954 7006
imp 7007 89
imp 7008 89
imp 6942 7009
imp 7010 89
spec 6927 5 1913
mp 6942 1913 1913
mp 6954 1913 1913
= 5738 1174
imp 7015 89
all 7016
imp 7017 89
* 676 630
s 7019
= 780 7020
imp 7021 89
all 7022
imp 7023 89
* 1 7020
+ 7025 112
= 637 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7024 7031
imp 7032 89
* 882 630
s 7034
= 7 7035
imp 7036 89
all 7037
imp 7038 89
* 1 7035
+ 7040 5
= 637 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
* 1104 630
s 7049
= 5773 7050
imp 7051 89
all 7052
imp 7053 89
* 1 7050
+ 7055 135
= 637 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7054 7061
imp 7062 89
imp 7048 7063
imp 7033 7064
imp 7018 7065
= 5792 1726
imp 7067 89
all 7068
imp 7069 89
* 678 637
s 7071
= 169 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 17
= 805 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
* 964 637
s 7086
= 7 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 5
= 805 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
* 965 637
s 7101
= 295 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 18
= 805 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
imp 7100 7115
imp 7085 7116
imp 7070 7117
all 7118
* 256 805
s 7120
= 169 7121
imp 7122 89
all 7123
imp 7124 89
* 1 7121
+ 7126 17
= 838 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7125 7132
imp 7133 89
* 257 805
s 7135
= 7 7136
imp 7137 89
all 7138
imp 7139 89
* 1 7136
+ 7141 5
= 838 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7140 7147
imp 7148 89
* 296 805
s 7150
= 295 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 18
= 838 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7155 7162
imp 7163 89
imp 7149 7164
imp 7134 7165
imp 1831 7166
all 7167
all 7168
spec 7169 17 1913
spec 7119 5 7170
spec 7066 1 7171
+ 805 1
= 7173 951
imp 7174 89
all 7175
imp 7176 89
= 5738 838
imp 7178 89
all 7179
imp 7180 89
= 5904 5
imp 7182 89
all 7183
imp 7184 89
imp 7185 5921
imp 7181 7186
spec 5934 637 5936
spec 7187 873 7188
mp 916 7189 1913
spec 102 637 1913
mp 7177 7190 7191
mp 1264 7172 7192
mp 6967 7193 1913
mp 6982 7194 1913
intro 7195
intro 7196
intro 7197
gen 7198
gen 7199
gen 7200
mp 7003 1913 7201
mp 5453 7202 1913
intro 7203
mp 7005 7014 7204
intro 7205
mp 7008 7013 7206
intro 7207
mp 7011 7012 7208
intro 7209
mp 6929 6930 7210
intro 7211
mp 1719 1913 7212
= 169 1425
imp 7214 89
all 7215
imp 7216 89
imp 646 402
imp 7217 7218
all 7219
all 7220
imp 7221 89
imp 6806 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
= 169 2723
imp 7230 89
all 7231
imp 7232 89
imp 7233 815
all 7234
all 7235
imp 7236 89
imp 4431 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 847 402
imp 798 7246
all 7247
all 7248
imp 7249 89
imp 794 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
all 7258
= 1681 807
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 804 7264
imp 7265 89
imp 7266 402
imp 798 7267
all 7268
all 7269
imp 7270 89
imp 794 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
all 7279
all 7280
spec 830 17 1913
spec 7281 5 7282
spec 7259 882 7283
spec 7245 2499 7284
+ 127 637
s 7286
+ 7287 1
= 7288 4391
imp 7289 89
all 7290
imp 7291 89
+ 4396 7286
= 17 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7292 7298
imp 7299 89
imp 7300 89
imp 4388 7301
imp 7302 89
imp 7303 89
imp 255 7304
imp 7305 89
imp 7306 89
imp 238 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 5850 313
all 7316
all 7317
all 7318
+ 269 805
s 7320
+ 7321 1
s 1425
* 7323 5
s 7324
= 7322 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 7320
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
imp 7338 89
imp 7319 7339
imp 7340 89
imp 7341 89
imp 255 7342
imp 7343 89
imp 7344 89
imp 238 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
= 112 231
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 229 7358
imp 7359 89
= 112 248
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 246 7365
imp 7366 89
= 630 286
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 284 7372
imp 7373 89
= 630 304
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 302 7379
imp 7380 89
imp 7374 7381
imp 6491 7382
imp 4384 7383
all 7384
all 7385
all 7386
= 112 7293
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7292 7392
imp 7393 89
imp 7394 89
imp 7387 7395
imp 7396 89
imp 7397 89
imp 7367 7398
imp 7399 89
imp 7400 89
imp 7360 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
spec 7351 5 1913
spec 7404 1 1913
* 51 127
s 7409
= 223 7410
imp 7411 89
all 7412
imp 7413 89
* 1 7410
+ 7415 0
= 269 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7414 7421
imp 7422 89
= 223 1095
imp 7424 89
all 7425
imp 7426 89
= 223 952
imp 7428 89
all 7429
imp 7430 89
* 51 269
s 7432
= 7 7433
imp 7434 89
all 7435
imp 7436 89
* 1 7433
+ 7438 5
= 630 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 7437 7444
imp 7445 89
imp 7446 6598
imp 7431 7447
spec 7220 0 1913
spec 7448 0 7449
spec 336 1143 1913
mp 7427 7450 7451
mp 7423 7452 1913
mp 238 1913 7453
* 239 127
s 7455
= 240 7456
imp 7457 89
all 7458
imp 7459 89
* 1 7456
+ 7461 51
= 269 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 7460 7467
imp 7468 89
= 240 1095
imp 7470 89
all 7471
imp 7472 89
= 240 952
imp 7474 89
all 7475
imp 7476 89
* 239 269
s 7478
= 7 7479
imp 7480 89
all 7481
imp 7482 89
* 1 7479
+ 7484 5
= 630 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7483 7490
imp 7491 89
imp 7492 6455
imp 7477 7493
spec 7220 51 1913
spec 7494 51 7495
= 223 873
imp 7497 89
all 7498
imp 7499 89
imp 421 2539
spec 175 51 1913
spec 7501 1143 7502
spec 336 630 1913
mp 7500 7503 7504
mp 7473 7496 7505
mp 7469 7506 1913
mp 255 1913 7507
= 17 838
imp 7509 89
* 296 637
s 7511
= 295 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 18
= 805 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
+ 296 1
= 7526 2723
imp 7527 89
all 7528
imp 7529 89
+ 1104 1
= 7531 4380
imp 7532 89
all 7533
imp 7534 89
* 1104 805
s 7536
= 7 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 5
= 838 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
* 1104 269
s 7551
= 7 7552
imp 7553 89
all 7554
imp 7555 89
* 1 7552
+ 7557 5
= 630 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7556 7563
imp 7564 89
imp 7550 7565
imp 7535 7566
= 169 5846
imp 7568 89
all 7569
imp 7570 89
* 168 838
s 7572
= 7 7573
imp 7574 89
all 7575
imp 7576 89
* 1 7573
+ 7578 5
= 1681 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7577 7584
imp 7585 89
imp 7586 646
imp 7571 7587
all 7588
spec 7589 5935 1913
spec 7567 8 7590
= 7531 6
imp 7592 89
all 7593
imp 7594 89
imp 5921 7595
spec 175 5935 1913
spec 7596 1174 7597
mp 1730 7598 1913
mp 7530 7591 7599
* 257 637
s 7601
= 7 7602
imp 7603 89
all 7604
imp 7605 89
* 1 7602
+ 7607 5
= 805 7608
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 7606 7613
imp 7614 89
* 256 637
s 7616
= 169 7617
imp 7618 89
all 7619
imp 7620 89
* 1 7617
+ 7622 17
= 805 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7621 7628
imp 7629 89
= 5738 1827
imp 7631 89
all 7632
imp 7633 89
* 676 805
s 7635
= 780 7636
imp 7637 89
all 7638
imp 7639 89
* 1 7636
+ 7641 112
= 838 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7640 7647
imp 7648 89
* 882 805
s 7650
= 7 7651
imp 7652 89
all 7653
imp 7654 89
* 1 7651
+ 7656 5
= 838 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7655 7662
imp 7663 89
= 5773 7537
imp 7665 89
all 7666
imp 7667 89
+ 7542 135
= 838 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7668 7674
imp 7675 89
imp 7664 7676
imp 7649 7677
imp 7634 7678
= 5792 3395
imp 7680 89
all 7681
imp 7682 89
* 678 838
s 7684
= 169 7685
imp 7686 89
all 7687
imp 7688 89
* 1 7685
+ 7690 17
= 1681 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7689 7696
imp 7697 89
* 964 838
s 7699
= 7 7700
imp 7701 89
all 7702
imp 7703 89
* 1 7700
+ 7705 5
= 1681 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7704 7711
imp 7712 89
* 965 838
s 7714
= 295 7715
imp 7716 89
all 7717
imp 7718 89
* 1 7715
+ 7720 18
= 1681 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7719 7726
imp 7727 89
imp 7713 7728
imp 7698 7729
imp 7683 7730
all 7731
* 256 1681
s 7733
= 169 7734
imp 7735 89
all 7736
imp 7737 89
* 1 7734
+ 7739 17
= 1782 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7738 7745
imp 7746 89
* 257 1681
s 7748
= 7 7749
imp 7750 89
all 7751
imp 7752 89
* 1 7749
+ 7754 5
= 1782 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7753 7760
imp 7761 89
* 296 1681
s 7763
= 295 7764
imp 7765 89
all 7766
imp 7767 89
* 1 7764
+ 7769 18
= 1782 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7768 7775
imp 7776 89
imp 7762 7777
imp 7747 7778
imp 4949 7779
all 7780
all 7781
spec 7782 17 1913
spec 7732 5 7783
spec 7679 1 7784
mp 1730 7785 1913
= 780 2723
imp 7787 89
all 7788
imp 7789 89
all 7589
s 4945
= 169 7792
imp 7793 89
all 7794
imp 7795 89
* 168 1681
s 7797
= 7 7798
imp 7799 89
all 7800
imp 7801 89
* 1 7798
+ 7803 5
= 1782 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7802 7809
imp 7810 89
imp 7811 814
imp 7796 7812
all 7813
all 7814
= 677 4380
imp 7816 89
all 7817
imp 7818 89
* 676 269
s 7820
= 7 7821
imp 7822 89
all 7823
imp 7824 89
* 1 7821
+ 7826 5
= 630 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7825 7832
imp 7833 89
= 7 7636
imp 7835 89
all 7836
imp 7837 89
+ 7641 5
= 838 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7838 7844
imp 7845 89
imp 7834 7846
imp 7819 7847
imp 7815 7848
s 5164
= 169 7850
imp 7851 89
all 7852
imp 7853 89
* 168 1782
s 7855
= 7 7856
imp 7857 89
all 7858
imp 7859 89
* 1 7856
+ 7861 5
= 3394 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7860 7867
imp 7868 89
imp 7869 847
imp 7854 7870
all 7871
all 7872
imp 646 7586
imp 7571 7874
imp 7873 7875
all 7876
* 168 3394
s 7878
= 7 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 5
= 3605 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
imp 7892 7586
imp 629 7893
all 7894
all 7895
imp 814 7811
imp 855 7897
imp 7896 7898
all 7899
all 7900
* 168 3605
s 7902
= 7 7903
imp 7904 89
all 7905
imp 7906 89
* 1 7903
+ 7908 5
= 5094 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7907 7914
imp 7915 89
= 1782 639
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 636 7921
imp 7922 89
imp 7916 7923
imp 629 7924
all 7925
all 7926
= 838 758
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 756 7932
imp 7933 89
imp 7934 7869
imp 855 7935
imp 7927 7936
all 7937
all 7938
all 7939
* 168 5094
s 7941
= 7 7942
imp 7943 89
all 7944
imp 7945 89
v n15
* 1 7942
+ 7948 5
= 7947 7949
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
imp 7946 7954
imp 7955 89
imp 7956 646
imp 629 7957
all 7958
all 7959
imp 862 7892
imp 855 7961
imp 7960 7962
all 7963
all 7964
all 7965
all 7966
v n16
= 7968 840
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 837 7973
imp 7974 89
imp 7975 646
imp 629 7976
all 7977
all 7978
= 5094 639
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 636 7984
imp 7985 89
imp 862 7986
imp 855 7987
imp 7979 7988
all 7989
all 7990
all 7991
all 7992
all 7993
spec 871 637 1913
spec 7994 630 7995
spec 7967 127 7996
spec 7940 112 7997
spec 7901 1425 7998
spec 7877 17 7999
spec 7849 5 8000
mp 7791 8001 1913
= 780 257
imp 8003 89
all 8004
imp 8005 89
= 677 882
imp 8007 89
all 8008
imp 8009 89
imp 5921 1596
imp 8010 8011
spec 3158 5935 3159
spec 8012 1425 8013
spec 102 168 1913
mp 8006 8014 8015
mp 2727 8016 1913
mp 7790 8002 8017
mp 278 8018 1913
mp 7630 7786 8019
= 5738 4380
imp 8021 89
all 8022
imp 8023 89
* 882 269
s 8025
= 7 8026
imp 8027 89
all 8028
imp 8029 89
* 1 8026
+ 8031 5
= 630 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8030 8037
imp 8038 89
imp 8039 7664
imp 8024 8040
imp 7815 8041
spec 7877 168 7999
spec 8042 1 8043
mp 7791 8044 1913
mp 2727 8045 1913
mp 293 8046 1913
mp 7615 8020 8047
mp 7525 7600 8048
intro 8049
= 780 1681
imp 8051 89
all 8052
imp 8053 89
= 5738 6
imp 8055 89
all 8056
imp 8057 89
imp 1596 8058
spec 175 168 1913
spec 8059 838 8060
= 113 1681
imp 8062 89
all 8063
imp 8064 89
imp 5304 89
imp 8066 1596
imp 750 8067
spec 210 17 1913
spec 8068 838 8069
= 780 1726
imp 8071 89
all 8072
imp 8073 89
= 677 6
imp 8075 89
all 8076
imp 8077 89
imp 8078 750
spec 444 17 1913
spec 8079 838 8080
imp 8058 1596
spec 444 168 1913
spec 8082 1174 8083
mp 2727 8084 1913
mp 8074 8081 8085
mp 8065 8070 8086
mp 7510 8087 1913
mp 8054 8061 8088
mp 1730 8050 8089
mp 311 1913 8090
intro 8091
s 5002
+ 8093 1
s 2840
* 8095 269
s 8096
= 8094 8097
imp 8098 89
all 8099
imp 8100 89
* 1 8097
+ 8102 5002
= 630 8103
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 8101 8108
imp 8109 89
subst 2556 17 838 1913 2848
+ 5 17
s 8112
+ 8113 1
s 4380
* 8115 269
s 8116
= 8114 8117
imp 8118 89
all 8119
imp 8120 89
* 1 8117
+ 8122 8112
= 630 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
* 1726 127
s 8131
= 169 8132
imp 8133 89
all 8134
imp 8135 89
* 1 8132
+ 8137 17
= 269 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8136 8143
imp 8144 89
= 1765 8132
imp 8146 89
all 8147
imp 8148 89
+ 8137 630
= 269 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
* 1827 269
s 8158
= 1866 8159
imp 8160 89
all 8161
imp 8162 89
* 1 8159
+ 8164 637
= 630 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8163 8170
imp 8171 89
= 7 8159
imp 8173 89
all 8174
imp 8175 89
+ 8164 5
= 630 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8176 8182
imp 8183 89
imp 8184 5001
imp 8172 8185
* 3395 630
s 8187
= 169 8188
imp 8189 89
all 8190
imp 8191 89
* 1 8188
+ 8193 17
= 637 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8192 8199
imp 8200 89
= 7 8188
imp 8202 89
all 8203
imp 8204 89
+ 8193 5
= 637 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8205 8211
imp 8212 89
imp 8213 104
imp 8201 8214
all 8215
= 7 7617
imp 8217 89
all 8218
imp 8219 89
+ 7622 5
= 805 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8220 8226
imp 8227 89
imp 8228 104
imp 7630 8229
all 8230
all 8231
= 838 271
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 268 8237
imp 8238 89
= 838 732
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 731 8244
imp 8245 89
imp 8246 104
imp 8239 8247
all 8248
all 8249
all 8250
spec 745 127 1913
spec 8251 112 8252
spec 8232 838 8253
spec 8216 269 8254
spec 8186 5 8255
* 1726 637
s 8257
= 1765 8258
imp 8259 89
all 8260
imp 8261 89
* 1 8258
+ 8263 630
= 805 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8262 8269
imp 8270 89
= 5953 2723
imp 8272 89
all 8273
imp 8274 89
= 5987 4380
imp 8276 89
all 8277
imp 8278 89
* 1827 805
s 8280
= 7 8281
imp 8282 89
all 8283
imp 8284 89
* 1 8281
+ 8286 5
= 838 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8285 8292
imp 8293 89
imp 8294 8184
imp 8279 8295
spec 7589 838 1913
spec 8296 269 8297
= 5987 1827
imp 8299 89
all 8300
imp 8301 89
imp 5995 5995
imp 8302 8303
+ 3395 1
= 8305 17
imp 8306 89
all 8307
imp 8308 89
= 8305 5
imp 8310 89
all 8311
imp 8312 89
imp 108 8313
imp 8309 8314
all 8315
spec 125 1174 1913
spec 8316 1174 8317
spec 8304 1425 8318
spec 92 1174 1913
mp 5984 8319 8320
spec 102 1174 1913
mp 8275 8321 8322
mp 8275 8298 8323
mp 8271 8324 1913
mp 8157 8256 8325
* 6 269
s 8327
= 780 8328
imp 8329 89
all 8330
imp 8331 89
* 1 8328
+ 8333 112
= 630 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8332 8339
imp 8340 89
subst 8341 17 838 1913 1913
mp 8145 8326 8342
+ 637 5
s 8344
+ 8345 1
= 8346 8117
imp 8347 89
all 8348
imp 8349 89
+ 8122 8344
= 630 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8350 8356
imp 8357 89
* 2723 127
s 8359
= 7 8360
imp 8361 89
all 8362
imp 8363 89
* 1 8360
+ 8365 5
= 269 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8364 8371
imp 8372 89
= 5940 8360
imp 8374 89
all 8375
imp 8376 89
+ 8365 838
= 269 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8377 8383
imp 8384 89
* 4380 269
s 8386
= 5953 8387
imp 8388 89
all 8389
imp 8390 89
* 1 8387
+ 8392 1681
= 630 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 8391 8398
imp 8399 89
= 7 8387
imp 8401 89
all 8402
imp 8403 89
+ 8392 5
= 630 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8404 8410
imp 8411 89
= 838 1
imp 8412 8413
imp 8400 8414
* 5846 630
s 8416
= 169 8417
imp 8418 89
all 8419
imp 8420 89
* 1 8417
+ 8422 17
= 637 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8421 8428
imp 8429 89
= 7 8417
imp 8431 89
all 8432
imp 8433 89
+ 8422 5
= 637 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8434 8440
imp 8441 89
imp 8442 104
imp 8430 8443
all 8444
spec 8232 1174 8253
spec 8445 805 8446
spec 8415 1 8447
* 2723 637
s 8449
= 5940 8450
imp 8451 89
all 8452
imp 8453 89
* 1 8450
+ 8455 838
= 805 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8454 8461
imp 8462 89
+ 2723 1
= 8464 2723
imp 8465 89
all 8466
imp 8467 89
+ 4380 1
= 8469 4380
imp 8470 89
all 8471
imp 8472 89
* 4380 805
s 8474
= 7 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 5
= 838 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8479 8486
imp 8487 89
imp 8488 8412
imp 8473 8489
spec 7589 1174 1913
spec 8490 805 8491
spec 92 1425 1913
mp 8468 8492 8493
mp 8463 8494 1913
mp 8385 8448 8495
* 2840 269
s 8497
= 169 8498
imp 8499 89
all 8500
imp 8501 89
* 1 8498
+ 8503 17
= 630 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8502 8509
imp 8510 89
subst 8511 17 838 1913 1913
mp 8373 8496 8512
subst 8358 805 1 8513 1913
subst 8130 269 5 8343 8514
subst 8110 838 17 8111 8515
mp 311 1913 8516
intro 8517
mp 7510 8092 8518
intro 8519
dne 8520
intro 8521
intro 8522
intro 8523
gen 8524
gen 8525
gen 8526
mp 2731 1913 8527
mp 6806 8528 1913
intro 8529
mp 6809 7508 8530
intro 8531
mp 6812 7454 8532
intro 8533
mp 6815 7408 8534
intro 8535
mp 7406 7407 8536
intro 8537
intro 8538
mp 7221 1913 1913
intro 8540
intro 8541
mp 7223 1913 8542
intro 8543
dne 8544
mp 7221 8539 8545
intro 8546
mp 6806 1913 1913
intro 8548
intro 8549
mp 7223 1913 8550
intro 8551
dne 8552
mp 6806 8547 8553
intro 8554
mp 7224 8555 1913
mp 7353 1913 8556
intro 8557
gen 8558
mp 7226 1913 8559
intro 8560
dne 8561
mp 7315 1913 8562
intro 8563
gen 8564
mp 7229 7285 8565
intro 8566
dne 8567
mp 6821 7213 8568
intro 8569
mp 6824 6864 8570
intro 8571
mp 6863 1913 8572
intro 8573
gen 8574
mp 5455 5469 8575
intro 8576
dne 8577
intro 8578
mp 897 1913 1913
intro 8580
intro 8581
mp 899 1913 8582
intro 8583
dne 8584
mp 897 8579 8585
intro 8586
mp 881 1913 1913
intro 8588
intro 8589
mp 899 1913 8590
intro 8591
dne 8592
mp 881 8587 8593
intro 8594
mp 900 1913 1913
intro 8596
intro 8597
mp 902 1913 8598
intro 8599
dne 8600
mp 900 8595 8601
intro 8602
mp 902 1913 6387
intro 8604
dne 8605
mp 255 8603 8606
intro 8607
mp 903 1913 1913
intro 8609
intro 8610
mp 905 1913 8611
intro 8612
dne 8613
mp 903 8608 8614
intro 8615
mp 905 1913 6403
intro 8617
dne 8618
mp 238 8616 8619
intro 8620
mp 906 8621 1913
mp 6827 1913 8622
intro 8623
gen 8624
mp 908 1913 8625
intro 8626
dne 8627
mp 6791 1913 8628
intro 8629
gen 8630
mp 911 1913 8631
intro 8632
dne 8633
intro 8634
gen 8635
gen 8636
mp 1004 6758 8637
intro 8638
imp 8228 89
all 8640
imp 847 89
all 8642
imp 8643 89
= 1681 395
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 384 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
all 8654
spec 412 630 1913
spec 8655 269 8656
spec 8644 5 8657
= 7 517
imp 8659 89
all 8660
imp 8661 89
+ 6959 5
= 630 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8662 8668
imp 8669 89
= 169 7020
imp 8671 89
all 8672
imp 8673 89
+ 7025 17
= 637 8675
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 8674 8680
imp 8681 89
= 7 7020
imp 8683 89
all 8684
imp 8685 89
+ 7025 5
= 637 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8686 8692
imp 8693 89
imp 8694 104
imp 8682 8695
= 7 7072
imp 8697 89
all 8698
imp 8699 89
+ 7077 5
= 805 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8700 8706
imp 8707 89
imp 8708 104
imp 7085 8709
all 8710
= 7 7121
imp 8712 89
all 8713
imp 8714 89
+ 7126 5
= 838 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8715 8721
imp 8722 89
imp 8723 104
imp 7134 8724
all 8725
all 8726
= 1681 271
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 268 8732
imp 8733 89
= 1681 732
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 731 8739
imp 8740 89
imp 8741 104
imp 8734 8742
all 8743
all 8744
all 8745
spec 745 269 1913
spec 8746 127 8747
spec 8727 17 8748
spec 8711 1 8749
spec 8696 5 8750
= 780 127
imp 8752 89
all 8753
imp 8754 89
= 677 269
imp 8756 89
all 8757
imp 8758 89
imp 7846 8694
imp 8759 8760
imp 7586 814
imp 798 8762
all 8763
spec 8764 17 1913
spec 8761 1 8765
mp 8755 8766 1913
mp 8228 8767 1913
mp 8670 8751 8768
mp 6967 8769 1913
subst 7846 1 5 8770 1913
mp 7630 1913 8771
intro 8772
gen 8773
mp 8641 8658 8774
intro 8775
dne 8776
intro 8777
intro 8778
intro 8779
gen 8780
gen 8781
gen 8782
gen 8783
gen 8784
gen 8785
gen 8786
mp 872 8639 8787
intro 8788
imp 501 460
imp 421 8790
all 8791
+ 269 17
+ 8793 1
= 8794 5
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 8792 8799
imp 8800 89
imp 8801 89
imp 421 8802
imp 8803 89
imp 8804 89
all 8805
+ 4481 1
= 8807 5
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 463 8812
imp 8813 89
imp 8814 89
imp 421 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
spec 473 113 1913
spec 8820 5 8821
= 169 637
imp 8823 89
all 8824
imp 8825 89
imp 8826 7246
all 8827
all 8828
imp 8829 89
imp 1241 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 814 765
imp 798 8839
all 8840
all 8841
imp 8842 89
all 8843
imp 1566 460
imp 421 8845
all 8846
imp 847 765
imp 8826 8848
all 8849
all 8850
imp 8851 89
all 8852
imp 8853 89
imp 3866 8854
imp 8847 8855
imp 421 8856
+ 637 1
= 8858 5
imp 8859 89
all 8860
imp 8861 89
imp 7586 765
imp 629 8863
all 8864
all 8865
imp 8866 89
all 8867
imp 8868 89
imp 8862 8869
imp 463 8870
imp 421 8871
all 8872
= 7173 5
imp 8874 89
all 8875
imp 8876 89
imp 7923 765
imp 629 8878
all 8879
all 8880
imp 8881 89
all 8882
imp 8883 89
imp 8877 8884
imp 463 8885
imp 421 8886
all 8887
all 8888
spec 778 127 1913
spec 8889 112 8890
spec 8873 17 8891
spec 8857 1 8892
mp 421 8893 1913
mp 8792 8894 1913
= 2220 8793
imp 8896 89
all 8897
imp 8898 89
= 3262 4481
imp 8900 89
all 8901
imp 8902 89
imp 8811 3866
imp 8903 8904
= 8858 17
imp 8906 89
all 8907
imp 8908 89
imp 108 8862
imp 8909 8910
all 8911
spec 125 127 1913
spec 8912 3102 8913
spec 8905 1 8914
= 3102 3102
spec 8897 5 1913
refl 3102
law 8918
mp 8916 8917 8919
intro 8920
mp 8899 8915 8921
mp 8798 8922 1913
mp 2228 8895 8923
= 169 805
imp 8925 89
all 8926
imp 8927 89
imp 7586 402
imp 8928 8929
all 8930
all 8931
imp 8932 89
imp 1382 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
* 678 112
s 8942
= 677 8943
imp 8944 89
all 8945
imp 8946 89
* 1 8943
+ 8948 127
= 5 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8947 8954
imp 8955 89
= 7 514
imp 8957 89
all 8958
imp 8959 89
* 1 514
+ 8961 5
= 127 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8960 8967
imp 8968 89
= 112 8962
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8960 8974
imp 8975 89
imp 8969 8976
imp 8826 8977
all 8978
all 8979
imp 8980 89
imp 8956 8981
imp 8982 89
imp 8983 89
all 8984
imp 1566 549
imp 421 8986
all 8987
imp 1723 615
imp 421 8989
all 8990
* 1143 127
s 8992
= 169 8993
imp 8994 89
all 8995
imp 8996 89
* 1 8993
+ 8998 17
= 5 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8997 9004
imp 9005 89
= 269 639
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 636 9011
imp 9012 89
imp 9013 653
imp 8928 9014
all 9015
all 9016
imp 9017 89
imp 9006 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 456 9023
imp 8991 9024
imp 611 9025
imp 456 505
imp 421 9027
all 9028
= 5 6960
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 6958 9034
imp 9035 89
= 630 807
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 804 9041
imp 9042 89
= 112 807
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 804 9048
imp 9049 89
imp 9043 9050
imp 629 9051
all 9052
all 9053
imp 9054 89
imp 9036 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 501 9060
imp 9029 9061
imp 497 9062
all 9063
spec 669 1 1913
spec 668 5 9065
spec 9064 112 9066
spec 9026 17 9067
mp 417 9068 1913
mp 8988 9069 1913
= 8807 17
imp 9071 89
all 9072
imp 9073 89
= 113 4481
imp 9075 89
all 9076
imp 9077 89
+ 637 127
= 128 9079
imp 9080 89
all 9081
imp 9082 89
+ 9079 1
= 9084 5
imp 9085 89
all 9086
imp 9087 89
imp 9088 750
imp 9083 9089
spec 2231 8793 2232
spec 9090 5 9091
= 2473 8793
spec 9076 269 1913
spec 4208 269 4209
mp 9093 9094 9095
intro 9096
mp 9078 9092 9097
mp 9074 9098 1913
mp 117 9070 9099
= 169 838
imp 9101 89
all 9102
imp 9103 89
imp 7811 402
imp 9104 9105
all 9106
all 9107
imp 9108 89
imp 4465 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
spec 9115 1 1913
imp 847 8976
imp 8826 9119
all 9120
all 9121
imp 9122 89
imp 8956 9123
imp 9124 89
spec 8936 17 1913
mp 8956 1913 1913
= 780 805
imp 9128 89
all 9129
imp 9130 89
= 269 6193
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 6192 9136
imp 9137 89
= 127 6193
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 6192 9143
imp 9144 89
imp 9138 9145
imp 9131 9146
= 269 807
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 804 9152
imp 9153 89
imp 9043 9154
imp 9104 9155
all 9156
spec 9157 5 1913
spec 9147 1 9158
mp 8826 9159 1913
= 7 5852
imp 9161 89
all 9162
imp 9163 89
+ 5857 5
= 1681 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9164 9170
imp 9171 89
imp 9172 9138
imp 9131 9173
imp 7811 9043
imp 9104 9175
all 9176
spec 9177 5 1913
spec 9174 1 9178
mp 8826 9179 1913
mp 847 9180 1913
mp 8969 9160 9181
intro 9182
intro 9183
gen 9184
gen 9185
mp 9122 9127 9186
intro 9187
mp 9125 9126 9188
intro 9189
mp 8938 9118 9190
intro 9191
intro 9192
mp 8980 1913 1913
intro 9194
intro 9195
mp 8982 1913 9196
intro 9197
dne 9198
mp 8980 9193 9199
intro 9200
intro 9127
intro 9202
mp 8982 1913 9203
intro 9204
dne 9205
mp 8956 9201 9206
intro 9207
mp 8983 9208 1913
mp 9117 1913 9209
intro 9210
gen 9211
mp 8985 9100 9212
intro 9213
dne 9214
mp 8941 1913 9215
intro 9216
gen 9217
mp 8844 8924 9218
intro 9219
dne 9220
intro 9221
mp 8798 1913 1913
intro 9223
intro 9224
mp 8800 1913 9225
intro 9226
dne 9227
mp 8798 9222 9228
intro 9229
mp 8792 1913 1913
intro 9231
intro 9232
mp 8800 1913 9233
intro 9234
dne 9235
mp 8792 9230 9236
intro 9237
mp 8801 1913 1913
intro 9239
intro 9240
mp 8803 1913 9241
intro 9242
dne 9243
mp 8801 9238 9244
intro 9245
mp 421 1913 1913
intro 9247
intro 9248
mp 8803 1913 9249
intro 9250
dne 9251
mp 421 9246 9252
intro 9253
mp 8804 9254 1913
mp 8838 1913 9255
intro 9256
gen 9257
mp 8806 8822 9258
intro 9259
dne 9260
gen 9261
gen 9262
gen 9263
gen 9264
mp 831 8789 9265
intro 9266
= 169 127
imp 9268 89
all 9269
imp 9270 89
imp 814 8976
imp 9271 9272
all 9273
all 9274
imp 9275 89
all 9276
imp 9277 89
imp 456 9278
all 9279
= 25 17
imp 9281 89
all 9282
imp 9283 89
spec 9279 5 1913
spec 92 5 1913
mp 9284 9285 9286
intro 9287
= 169 676
imp 9289 89
all 9290
imp 9291 89
imp 9292 9272
all 9293
all 9294
imp 9295 89
all 9296
imp 9297 89
imp 556 9298
imp 9279 9299
all 9300
= 2 17
imp 9302 89
all 9303
imp 9304 89
= 169 0
imp 9306 89
all 9307
imp 9308 89
imp 9309 766
all 9310
all 9311
imp 9312 89
all 9313
imp 9314 89
imp 9305 9315
ind 9279
= 630 8962
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 8960 9322
imp 9323 89
= 0 395
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 384 9329
imp 9330 89
imp 9324 9331
imp 9309 9332
all 9333
all 9334
spec 9313 0 1913
= 780 0
imp 9337 89
all 9338
imp 9339 89
imp 97 1672
imp 9340 9341
spec 2063 0 2064
spec 9342 5 9343
mp 9309 9344 1913
spec 97 5 1913
mp 9305 9345 9346
mp 1999 2000 9347
intro 9348
dne 9349
intro 9350
intro 9351
gen 9352
gen 9353
mp 9335 9336 9354
intro 9355
intro 9356
mp 9316 9317 9357
mp 456 1913 1913
= 169 678
imp 9360 89
all 9361
imp 9362 89
imp 847 653
imp 9363 9364
all 9365
all 9366
imp 9367 89
all 9368
imp 9369 89
imp 6200 89
all 9371
imp 814 89
all 9373
imp 9374 89
= 838 395
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 384 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
all 9385
spec 412 269 1913
spec 9386 127 9387
spec 9375 5 9388
= 169 1143
imp 9390 89
all 9391
imp 9392 89
imp 7586 9050
imp 9393 9394
all 9395
all 9396
imp 9397 89
all 9398
imp 9399 89
= 169 7821
imp 9401 89
all 9402
imp 9403 89
+ 7826 17
= 5 9405
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9404 9410
imp 9411 89
imp 9154 9050
imp 798 9413
all 9414
all 9415
imp 9416 89
imp 9412 9417
imp 9418 89
imp 9419 89
all 9420
= 223 269
imp 9422 89
all 9423
imp 9424 89
= 59 630
imp 9426 89
all 9427
imp 9428 89
imp 1566 9429
imp 421 9430
all 9431
* 678 630
s 9433
= 169 9434
imp 9435 89
all 9436
imp 9437 89
* 1 9434
+ 9439 17
= 5 9440
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
imp 9438 9445
imp 9446 89
= 630 840
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 837 9452
imp 9453 89
= 112 840
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
imp 837 9459
imp 9460 89
imp 9454 9461
imp 8826 9462
all 9463
all 9464
imp 9465 89
imp 9447 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 1566 9471
imp 9432 9472
imp 9425 9473
= 223 630
imp 9475 89
all 9476
imp 9477 89
= 59 637
imp 9479 89
all 9480
imp 9481 89
imp 456 9482
imp 421 9483
all 9484
= 5 7623
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
imp 7621 9490
imp 9491 89
= 637 7579
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
imp 7577 9497
imp 9498 89
= 112 7579
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 7577 9504
imp 9505 89
imp 9499 9506
imp 629 9507
all 9508
all 9509
imp 9510 89
imp 9492 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 1723 9516
imp 9485 9517
imp 9478 9518
all 9519
= 805 639
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 636 9525
imp 9526 89
imp 9527 653
imp 629 9528
all 9529
all 9530
imp 9531 89
imp 625 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 456 9537
imp 618 9538
imp 611 9539
all 9540
all 9541
spec 669 5 1913
spec 9542 112 9543
spec 9520 17 9544
spec 9474 1 9545
mp 497 9546 1913
imp 1824 9429
imp 421 9548
spec 9549 1 1913
mp 421 9550 1913
= 128 630
imp 9552 89
all 9553
imp 9554 89
imp 2228 108
imp 1929 9556
spec 124 112 3357
spec 9557 269 9558
mp 501 9559 1913
mp 9555 9560 1913
mp 1723 9551 9561
intro 9562
intro 9563
gen 9564
mp 508 9547 9565
= 8858 127
imp 9567 89
all 9568
imp 9569 89
= 25 805
imp 9571 89
all 9572
imp 9573 89
imp 8877 108
imp 9574 9575
spec 124 630 3357
spec 9576 112 9577
= 7 5744
imp 9579 89
all 9580
imp 9581 89
+ 5749 5
= 805 9583
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 9582 9588
imp 9589 89
imp 9590 1891
= 8 838
imp 9592 89
all 9593
imp 9594 89
imp 847 9595
all 9596
= 8 1681
imp 9598 89
all 9599
imp 9600 89
imp 8651 9601
all 9602
all 9603
spec 674 630 1913
spec 9604 269 9605
spec 9597 17 9606
spec 9591 1 9607
mp 6200 9608 1913
mp 1824 9578 9609
mp 9570 9610 1913
mp 501 9566 9611
= 169 873
imp 9613 89
all 9614
imp 9615 89
imp 7811 9461
imp 9616 9617
all 9618
all 9619
imp 9620 89
all 9621
imp 9622 89
spec 9621 1 1913
= 5 269
imp 9625 89
= 780 637
imp 9627 89
all 9628
imp 9629 89
= 630 8716
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 8715 9635
imp 9636 89
= 127 8716
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 8715 9642
imp 9643 89
imp 9637 9644
imp 9630 9645
= 269 7579
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 7577 9651
imp 9652 89
imp 9499 9653
imp 8928 9654
all 9655
spec 9656 5 1913
spec 9646 1 9657
mp 798 9658 1913
= 7 7734
imp 9660 89
all 9661
imp 9662 89
+ 7739 5
= 1782 9664
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 9663 9669
imp 9670 89
imp 9671 9637
imp 9630 9672
imp 7869 9499
imp 8928 9674
all 9675
spec 9676 5 1913
spec 9673 1 9677
mp 798 9678 1913
mp 7586 9679 1913
mp 9154 9659 9680
intro 9681
= 25 630
imp 9683 89
all 9684
imp 9685 89
imp 3766 89
imp 9687 1672
imp 121 9688
spec 210 5 1913
spec 9689 269 9690
imp 2194 121
spec 444 5 1913
spec 9692 269 9693
mp 9393 9694 1913
mp 9686 9691 9695
mp 9626 9696 1913
mp 798 9682 9697
mp 9050 1913 9698
intro 9699
* 6 805
s 9701
= 169 9702
imp 9703 89
all 9704
imp 9705 89
* 1 9702
+ 9707 17
= 127 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
subst 4273 5 269 1913 4305
* 1143 838
s 9717
= 7 9718
imp 9719 89
all 9720
imp 9721 89
* 1 9718
+ 9723 5
= 1681 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9722 9729
imp 9730 89
* 873 805
s 9732
= 7 9733
imp 9734 89
all 9735
imp 9736 89
* 1 9733
+ 9738 5
= 127 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9737 9744
imp 9745 89
= 677 9718
imp 9747 89
all 9748
imp 9749 89
+ 9723 127
= 1681 9751
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9750 9756
imp 9757 89
* 873 1681
s 9759
= 1370 9760
imp 9761 89
all 9762
imp 9763 89
* 1 9760
+ 9765 269
= 1782 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9764 9771
imp 9772 89
= 7 9760
imp 9774 89
all 9775
imp 9776 89
+ 9765 5
= 1782 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9777 9783
imp 9784 89
imp 9785 5091
imp 9773 9786
* 951 1782
s 9788
= 169 9789
imp 9790 89
all 9791
imp 9792 89
* 1 9789
+ 9794 17
= 3394 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9793 9800
imp 9801 89
= 7 9789
imp 9803 89
all 9804
imp 9805 89
+ 9794 5
= 3394 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 9806 9812
imp 9813 89
imp 9814 104
imp 9802 9815
all 9816
* 256 3394
s 9818
= 169 9819
imp 9820 89
all 9821
imp 9822 89
* 1 9819
+ 9824 17
= 3605 9825
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
imp 9823 9830
imp 9831 89
= 7 9819
imp 9833 89
all 9834
imp 9835 89
+ 9824 5
= 3605 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 9836 9842
imp 9843 89
imp 9844 104
imp 9832 9845
all 9846
all 9847
= 5094 271
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 268 9853
imp 9854 89
= 5094 732
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
imp 731 9860
imp 9861 89
imp 9862 104
imp 9855 9863
all 9864
all 9865
all 9866
spec 745 838 1913
spec 9867 805 9868
spec 9848 269 9869
spec 9817 112 9870
spec 9787 1 9871
mp 9758 9872 1913
mp 9731 9873 1913
subst 9746 112 1 9874 1913
intro 9875
* 6 1681
s 9877
= 169 9878
imp 9879 89
all 9880
imp 9881 89
* 1 9878
+ 9883 17
= 1782 9884
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 9882 9889
imp 9890 89
= 1 630
refl 269
law 9893
subst 9892 269 5 9716 9894
subst 9891 5 269 9895 1913
mp 9731 9876 9896
subst 9715 269 5 9716 9897
mp 9050 1913 9898
intro 9899
mp 9626 9700 9900
intro 9901
dne 9902
intro 9903
intro 9904
gen 9905
gen 9906
mp 9397 9624 9907
intro 9908
intro 9909
mp 9416 1913 1913
intro 9911
intro 9912
mp 9418 1913 9913
intro 9914
dne 9915
mp 9416 9910 9916
intro 9917
mp 9412 1913 1913
intro 9919
intro 9920
mp 9418 1913 9921
intro 9922
dne 9923
mp 9412 9918 9924
intro 9925
mp 9419 9926 1913
mp 9623 1913 9927
intro 9928
gen 9929
mp 9421 9612 9930
intro 9931
dne 9932
mp 9400 1913 9933
intro 9934
gen 9935
mp 9372 9389 9936
intro 9937
dne 9938
mp 9370 1913 9939
intro 9940
gen 9941
mp 9277 9359 9942
intro 9943
dne 9944
intro 9945
= 25 168
imp 9947 89
all 9948
imp 9949 89
imp 186 108
imp 9950 9951
spec 124 193 3357
spec 9952 17 9953
spec 102 1 1913
mp 102 9954 9955
mp 556 9956 1913
mp 456 9946 9957
intro 9958
intro 9959
gen 9960
mp 9301 9358 9961
mp 9280 9288 9962
intro 9963
intro 9964
intro 9965
gen 9966
gen 9967
gen 9968
gen 9969
mp 779 9267 9970
intro 9971
+ 588 5
= 9973 269
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 731 9978
imp 9979 89
+ 588 17
= 9981 269
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 268 9986
imp 9987 89
= 780 7821
imp 9989 89
all 9990
imp 9991 89
* 7821 1
+ 9993 112
= 9994 630
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 9992 9999
imp 10000 89
+ 9993 5
= 10002 630
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 7825 10007
imp 10008 89
imp 10009 3766
imp 10001 10010
* 9434 1
+ 10012 17
= 10013 637
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
imp 9438 10018
imp 10019 89
= 7 9434
imp 10021 89
all 10022
imp 10023 89
+ 10012 5
= 10025 637
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
imp 10024 10030
imp 10031 89
imp 10032 104
imp 10020 10033
all 10034
= 702 805
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 701 10040
imp 10041 89
= 366 805
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 364 10047
imp 10048 89
imp 10049 104
imp 10042 10050
all 10051
all 10052
spec 721 127 1913
spec 10053 379 10054
spec 10035 5 10055
spec 10011 1 10056
imp 7834 10009
* 632 1
+ 10059 5
= 10060 637
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 636 10065
imp 10066 89
imp 646 10067
all 10068
= 805 395
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 384 10074
imp 10075 89
= 386 805
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 384 10081
imp 10082 89
imp 10076 10083
all 10084
all 10085
spec 726 127 1913
spec 10086 112 10087
spec 10069 17 10088
spec 10058 5 10089
mp 278 10090 1913
mp 9988 10057 10091
spec 10058 1 10089
mp 739 10093 1913
mp 9980 10092 10094
intro 10095
intro 10096
gen 10097
gen 10098
gen 10099
gen 10100
gen 10101
mp 746 9972 10102
intro 10103
mp 384 1913 1913
intro 10105
intro 10106
mp 401 1913 10107
intro 10108
dne 10109
mp 384 1913 10110
mp 399 1913 1913
intro 10112
intro 10113
mp 401 1913 10114
intro 10115
dne 10116
spec 9983 1 1913
* 264 5
+ 10119 17
= 10120 1
subst 5004 127 395 1913 5006
= 10120 42
= 588 270
spec 66 380 1913
spec 10124 1 10125
refl 386
law 10127
subst 10123 385 394 10126 10128
subst 10121 395 127 10122 10129
mp 387 10118 10130
intro 10131
mp 9985 1913 10132
intro 10133
gen 10134
mp 398 10117 10135
intro 10136
dne 10137
mp 390 10111 10138
intro 10139
intro 10140
gen 10141
gen 10142
gen 10143
gen 10144
mp 727 10104 10145
intro 10146
imp 688 89
all 10148
+ 683 17
= 684 10150
= 2428 2499
imp 10152 4999
= 4141 13
= 269 5
imp 10154 10155
all 10156
spec 46 112 1913
spec 10157 17 10158
spec 10153 683 10159
+ 5439 127
= 10161 1
* 678 1
+ 10163 112
+ 5439 112
= 10164 10165
imp 456 3766
imp 121 10167
spec 214 5 1913
spec 10168 1 10169
= 780 678
imp 10171 89
all 10172
imp 10173 89
= 677 1143
imp 10175 89
all 10176
imp 10177 89
+ 921 112
= 10179 630
+ 10163 127
= 10181 630
imp 10182 204
imp 10180 10183
imp 10178 10184
= 1370 873
imp 10186 89
all 10187
imp 10188 89
+ 1144 127
= 10190 637
* 1143 1
+ 10192 269
= 10193 637
imp 10194 204
imp 10191 10195
imp 10189 10196
all 10197
= 1765 951
imp 10199 89
all 10200
imp 10201 89
+ 1690 269
= 10203 805
* 873 1
+ 10205 17
= 10206 805
imp 10207 204
imp 10204 10208
imp 10202 10209
all 10210
all 10211
= 677 1174
imp 10213 89
all 10214
imp 10215 89
+ 1791 112
= 10217 838
* 951 1
+ 10219 17
= 10220 838
imp 10221 204
imp 10218 10222
imp 10216 10223
all 10224
all 10225
all 10226
= 684 1681
= 687 1681
imp 10229 204
imp 10228 10230
imp 682 10231
all 10232
all 10233
all 10234
all 10235
spec 696 269 1913
spec 10236 127 10237
spec 10227 17 10238
spec 10212 112 10239
spec 10198 1 10240
spec 10185 5 10241
mp 10174 10242 1913
mp 688 10243 1913
mp 685 10244 1913
mp 108 10170 10245
= 1370 1143
imp 10247 89
all 10248
imp 10249 89
= 10161 630
= 10164 630
imp 10252 456
imp 10251 10253
imp 10250 10254
= 1765 873
imp 10256 89
all 10257
imp 10258 89
+ 1144 269
= 10260 637
+ 10192 127
= 10262 637
imp 10263 204
imp 10261 10264
imp 10259 10265
all 10266
= 1866 951
imp 10268 89
all 10269
imp 10270 89
+ 1690 630
= 10272 805
imp 10273 10208
imp 10271 10274
all 10275
all 10276
spec 10227 112 10238
spec 10277 17 10278
spec 10267 5 10279
spec 10255 1 10280
mp 682 10281 1913
mp 685 10282 1913
mp 688 10283 1913
mp 204 10246 10284
subst 4273 5 1 10285 4305
subst 2966 1 5 10286 2970
refl 10150
law 10288
subst 10166 5 1 10287 10289
= 1 10179
refl 687
law 10292
subst 10291 687 269 1913 10293
subst 5001 687 10150 10290 10294
subst 10162 269 10150 10295 1913
mp 10151 10160 10296
mp 4802 1913 10297
intro 10298
gen 10299
mp 10149 1913 10300
intro 10301
dne 10302
mp 37 1913 10303
intro 10304
gen 10305
mp 705 1913 10306
intro 10307
dne 10308
intro 10309
mp 713 1913 1913
intro 10311
intro 10312
mp 715 1913 10313
intro 10314
dne 10315
mp 713 10310 10316
intro 10317
mp 364 1913 1913
intro 10319
intro 10320
mp 715 1913 10321
intro 10322
dne 10323
mp 364 10318 10324
intro 10325
mp 716 10326 1913
intro 10327
mp 706 1913 1913
intro 10329
intro 10330
mp 708 1913 10331
intro 10332
dne 10333
mp 706 10328 10334
intro 10335
mp 701 1913 1913
intro 10337
intro 10338
mp 708 1913 10339
intro 10340
dne 10341
mp 701 10336 10342
intro 10343
mp 709 10344 1913
intro 10345
intro 10346
gen 10347
gen 10348
gen 10349
gen 10350
mp 722 10147 10351
intro 10352
s 10161
+ 10354 1
= 10355 10161
imp 10356 89
all 10357
imp 10358 89
spec 181 684 1913
+ 10179 1
= 10361 10161
imp 10362 89
all 10363
imp 10364 89
= 10355 10179
imp 10366 89
all 10367
imp 10368 89
+ 5711 269
s 10370
+ 10371 1
* 1143 17
+ 10373 127
= 10372 10374
imp 10375 89
all 10376
imp 10377 89
+ 10374 1
= 10379 5
imp 10380 89
all 10381
imp 10382 89
= 10372 5
imp 10384 89
all 10385
imp 10386 89
imp 10383 10387
imp 10378 10388
+ 6233 630
s 10390
+ 10391 1
= 10392 17
imp 10393 89
all 10394
imp 10395 89
= 10392 5
imp 10397 89
all 10398
imp 10399 89
imp 108 10400
imp 10396 10401
all 10402
s 684
spec 125 10404 1913
spec 10403 687 10405
spec 10389 684 10406
+ 5439 678
+ 10408 1
= 10409 10179
imp 10410 89
all 10411
imp 10412 89
= 10355 10408
imp 10414 89
all 10415
imp 10416 89
+ 5711 1143
= 10372 10418
imp 10419 89
all 10420
imp 10421 89
+ 10418 1
= 10423 5
imp 10424 89
all 10425
imp 10426 89
imp 10427 10387
imp 10422 10428
+ 683 676
spec 10403 10430 10405
spec 10429 687 10431
+ 5439 676
+ 10433 1
= 10434 10408
imp 10435 89
all 10436
imp 10437 89
= 10355 10433
imp 10439 89
all 10440
imp 10441 89
+ 5711 678
= 10372 10443
imp 10444 89
all 10445
imp 10446 89
+ 10443 1
= 10448 5
imp 10449 89
all 10450
imp 10451 89
imp 10452 10387
imp 10447 10453
+ 683 256
spec 10403 10455 10405
spec 10454 10430 10456
= 10404 10455
= 10354 1
imp 10459 10387
spec 110 10404 1913
spec 10460 10455 10461
= 1 10433
addS 683 112
law 10464
refl 10455
law 10466
subst 10463 10455 10404 10465 10467
mp 10458 10462 10468
mp 10442 10457 10469
+ 5439 1
= 10471 5439
imp 10472 89
all 10473
imp 10474 89
+ 5711 1
= 10476 5711
imp 10477 89
all 10478
imp 10479 89
+ 5711 5
= 10448 10481
imp 10482 89
all 10483
imp 10484 89
imp 1572 10485
imp 10480 10486
+ 6233 1
= 10488 6233
imp 10489 89
all 10490
imp 10491 89
+ 6233 17
+ 10493 1
+ 6233 5
= 10494 10495
imp 10496 89
all 10497
imp 10498 89
imp 108 10499
imp 10492 10500
all 10501
+ 6283 1
= 10503 112
imp 10504 89
all 10505
imp 10506 89
+ 6283 17
+ 10508 1
= 10509 135
imp 10510 89
all 10511
imp 10512 89
imp 108 10513
imp 10507 10514
all 10515
all 10516
spec 144 683 1913
spec 10517 683 10518
spec 10502 256 10519
spec 10487 676 10520
spec 92 683 1913
mp 10475 10521 10522
mp 682 10523 1913
mp 10438 10470 10524
mp 10417 10432 10525
+ 921 1
= 10527 10179
imp 10528 89
all 10529
imp 10530 89
= 10409 921
imp 10532 89
all 10533
imp 10534 89
= 10423 10373
imp 10536 89
all 10537
imp 10538 89
+ 10373 1
= 10540 5
imp 10541 89
all 10542
imp 10543 89
imp 10544 10427
imp 10539 10545
+ 6233 873
+ 10547 1
= 10548 17
imp 10549 89
all 10550
imp 10551 89
= 10548 5
imp 10553 89
all 10554
imp 10555 89
imp 108 10556
imp 10552 10557
all 10558
spec 125 10430 1913
spec 10559 686 10560
spec 10546 687 10561
* 678 168
+ 10563 1
= 10564 921
imp 10565 89
all 10566
imp 10567 89
= 10409 10563
imp 10569 89
all 10570
imp 10571 89
* 1143 256
= 10423 10573
imp 10574 89
all 10575
imp 10576 89
+ 10573 1
= 10578 5
imp 10579 89
all 10580
imp 10581 89
imp 10582 10427
imp 10577 10583
* 676 6
spec 10559 10585 10560
spec 10584 686 10586
= 10430 10585
= 10408 1
imp 10589 10427
spec 110 10430 1913
spec 10590 10585 10591
= 1 10563
mulS 676 5
law 10594
refl 10585
law 10596
subst 10593 10585 10430 10595 10597
mp 10588 10592 10598
mp 10572 10587 10599
= 1370 678
imp 10601 89
all 10602
imp 10603 89
= 1765 1143
imp 10605 89
all 10606
imp 10607 89
= 10578 1144
imp 10609 89
all 10610
imp 10611 89
imp 1672 10612
imp 10608 10613
= 1866 873
imp 10615 89
all 10616
imp 10617 89
* 873 17
+ 10619 1
= 10620 1690
imp 10621 89
all 10622
imp 10623 89
imp 108 10624
imp 10618 10625
all 10626
= 1894 112
imp 10628 89
all 10629
imp 10630 89
* 951 17
+ 10632 1
= 10633 148
imp 10634 89
all 10635
imp 10636 89
imp 108 10637
imp 10631 10638
all 10639
all 10640
spec 157 676 1913
spec 10641 676 10642
spec 10627 6 10643
spec 10614 1 10644
spec 92 676 1913
mp 10604 10645 10646
mp 186 10647 1913
mp 10568 10600 10648
mp 10535 10562 10649
= 687 687
spec 10529 17 1913
mp 10651 10652 10293
intro 10653
mp 10531 10650 10654
mp 10413 10526 10655
mp 10369 10407 10656
= 687 684
= 10179 1
imp 10659 10383
spec 110 687 1913
spec 10660 684 10661
= 1 10161
refl 684
law 10664
subst 10663 684 269 1913 10665
subst 10659 269 684 10666 1913
mp 10658 10662 10667
mp 10365 10657 10668
mp 10359 10360 10669
intro 10670
mp 186 10671 3470
intro 10672
dne 10673
intro 10674
intro 10675
intro 10676
gen 10677
gen 10678
gen 10679
gen 10680
gen 10681
gen 10682
mp 697 10353 10683
intro 10684
+ 5 394
= 10686 127
spec 1927 394 1913
* 5 264
+ 17 10689
= 10690 1
= 25 42
spec 15 5 1913
spec 10692 394 10693
subst 10691 395 127 10122 10694
mp 10687 10688 10695
intro 10696
mp 1929 1913 10697
intro 10698
gen 10699
mp 398 10117 10700
intro 10701
dne 10702
intro 10703
gen 10704
gen 10705
gen 10706
gen 10707
mp 675 10685 10708
intro 10709
* 8328 1
* 7821 17
s 10712
= 10711 10713
imp 10714 89
all 10715
imp 10716 89
imp 2297 10717
all 10718
imp 10719 89
all 10720
imp 204 505
imp 421 10722
all 10723
* 6 630
s 10725
* 10726 1
* 5661 17
s 10728
= 10727 10729
imp 10730 89
all 10731
imp 10732 89
imp 556 10733
all 10734
imp 10735 89
all 10736
imp 10737 89
imp 10724 10738
imp 497 10739
spec 573 17 1913
spec 10740 5 10741
mp 611 10742 1913
mp 618 10743 1913
+ 7826 112
= 5 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 9992 10750
imp 10751 89
imp 814 9050
imp 798 10753
all 10754
all 10755
imp 10756 89
imp 10752 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
s 10119
* 263 269
+ 10764 17
* 10763 10765
+ 269 10766
= 10767 271
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 268 10772
imp 10773 89
* 9434 112
s 10775
* 9433 637
+ 10777 127
* 10776 10778
+ 637 10779
= 10780 639
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 636 10785
imp 10786 89
imp 646 10787
imp 629 10788
all 10789
all 10790
imp 10791 89
imp 10774 10792
imp 10793 89
s 385
* 379 127
+ 10796 5
* 10795 10797
+ 127 10798
spec 10760 10799 1913
= 25 263
imp 10801 89
all 10802
imp 10803 89
spec 2195 379 2196
= 128 263
imp 10806 89
all 10807
imp 10808 89
= 113 269
imp 10810 89
all 10811
imp 10812 89
imp 2228 121
imp 10813 10814
spec 2323 112 2324
spec 10815 379 10816
mp 2019 10817 1913
+ 7409 1
= 10819 263
imp 10820 89
all 10821
imp 10822 89
= 128 7409
imp 10824 89
all 10825
imp 10826 89
= 2220 7432
imp 10828 89
all 10829
imp 10830 89
+ 7432 1
= 10832 5
imp 10833 89
all 10834
imp 10835 89
imp 10836 2228
imp 10831 10837
spec 3869 5630 3870
spec 10838 379 10839
= 112 5630
imp 5091 2228
spec 110 112 1913
spec 10842 5630 10843
= 1 7409
spec 56 112 1913
refl 5630
law 10847
subst 10845 5630 112 10846 10848
mp 10841 10844 10849
mp 10827 10840 10850
= 223 676
imp 10852 89
all 10853
imp 10854 89
= 10832 683
imp 10856 89
all 10857
imp 10858 89
imp 2228 10859
imp 10855 10860
= 223 678
imp 10862 89
all 10863
imp 10864 89
+ 6572 1
= 10866 921
imp 10867 89
all 10868
imp 10869 89
imp 108 10870
imp 10865 10871
all 10872
= 10866 148
imp 10874 89
all 10875
imp 10876 89
imp 108 10877
imp 611 10878
all 10879
all 10880
spec 157 51 1913
spec 10881 168 10882
spec 10873 112 10883
spec 10861 112 10884
spec 336 17 1913
mp 2335 10885 10886
mp 2506 10887 2548
mp 10823 10851 10888
mp 10809 10818 10889
mp 10804 10805 10890
mp 268 1913 10891
* 1 10797
+ 10893 127
* 10894 380
+ 10895 5
= 10799 10896
spec 10769 10894 1913
s 588
* 10899 10765
+ 269 10900
* 1 10765
+ 10902 269
* 10903 264
+ 10904 17
= 10901 10905
s 9993
* 7820 630
+ 10908 5
* 10907 10909
+ 630 10910
* 1 10909
+ 10912 630
* 10913 7821
+ 10914 5
= 10911 10915
all 10916
s 10012
* 9433 17
+ 10919 5
* 10918 10920
+ 17 10921
* 1 10920
+ 10923 17
* 10924 9434
+ 10925 5
= 10922 10926
all 10927
all 10928
spec 586 379 1913
spec 10929 127 10930
spec 10917 5 10931
spec 10906 1 10932
mp 10897 10898 10933
intro 10934
mp 10771 10892 10935
intro 10936
mp 10774 1913 10937
= 10059 10779
imp 10939 89
all 10940
imp 10941 89
* 7617 1
= 10943 5
imp 10944 89
all 10945
imp 10946 89
+ 805 5
= 10948 7623
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 7621 10953
imp 10954 89
imp 10947 10955
imp 7630 10956
+ 10908 112
* 10713 10958
= 169 7636
imp 10960 89
all 10961
imp 10962 89
+ 7641 17
= 838 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10963 10969
imp 10970 89
* 7636 1
= 10972 5
imp 10973 89
all 10974
imp 10975 89
+ 838 5
= 10977 10964
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
imp 10963 10982
imp 10983 89
imp 10976 10984
imp 10971 10985
all 10986
* 5852 1
= 10988 5
imp 10989 89
all 10990
imp 10991 89
+ 1681 5
= 10993 5858
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 5856 10998
imp 10999 89
imp 10992 11000
imp 5865 11001
all 11002
all 11003
= 1782 271
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
imp 268 11009
imp 11010 89
+ 1782 5
= 11012 271
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 268 11017
imp 11018 89
imp 592 11019
imp 11011 11020
all 11021
all 11022
all 11023
spec 606 630 1913
spec 11024 269 11025
spec 11004 5 11026
spec 10987 1 11027
spec 10957 10959 11028
mp 646 11029 1913
= 10059 10776
imp 11031 89
all 11032
imp 11033 89
* 1143 637
s 11035
* 11036 127
s 11037
= 10943 11038
imp 11039 89
all 11040
imp 11041 89
* 11038 5
= 10943 11043
imp 11044 89
all 11045
imp 11046 89
imp 11042 11047
= 10972 17
imp 11049 89
all 11050
imp 11051 89
= 10972 69
imp 11053 89
all 11054
imp 11055 89
imp 11052 11056
all 11057
spec 441 8328 1913
spec 11058 10713 11059
spec 11048 10958 11060
= 7 630
imp 11062 89
all 11063
imp 11064 89
* 6 637
s 11066
* 11067 1
= 11068 11038
imp 11069 89
all 11070
imp 11071 89
imp 11065 11072
spec 11073 5 1913
mp 629 11074 1913
mp 11034 11061 11075
mp 10942 11030 11076
intro 11077
intro 11078
gen 11079
gen 11080
mp 10791 10938 11081
intro 11082
mp 10794 10800 11083
intro 11084
mp 10762 1913 11085
intro 11086
gen 11087
mp 10721 10744 11088
intro 11089
dne 11090
intro 11091
intro 11092
intro 11093
gen 11094
gen 11095
gen 11096
gen 11097
mp 670 10710 11098
intro 11099
mp 268 1913 1913
intro 11101
intro 11102
mp 277 1913 11103
intro 11104
dne 11105
mp 268 1913 11106
mp 275 1913 1913
intro 11108
intro 11109
mp 277 1913 11110
intro 11111
dne 11112
+ 630 17
= 11114 10745
imp 11115 89
all 11116
imp 11117 89
= 9993 17
imp 11119 89
all 11120
+ 9439 127
= 3488 11122
imp 11123 89
all 11124
imp 11125 89
* 8 7821
+ 11127 112
= 11114 11128
spec 11124 8 1913
* 18 9434
+ 11131 127
= 2499 11132
* 5 7821
+ 11134 112
= 1 637
refl 630
law 11137
subst 11136 630 11135 1913 11138
* 17 9434
+ 11140 127
+ 11141 1
= 11142 11132
* 9434 5
= 1 11144
refl 9993
law 11146
subst 11145 9993 17 1913 11147
subst 2556 17 9993 11148 2848
+ 11141 11144
= 11150 1
* 127 269
* 1 11152
* 1 269
* 5 11152
* 5 269
+ 11156 112
+ 11155 11157
+ 5 11158
+ 11154 11159
+ 11153 11160
+ 1 11161
= 1 11132
= 11132 1
+ 11155 11156
+ 5 11165
+ 11154 11166
+ 11153 11167
+ 1 11168
+ 11169 112
* 269 630
* 5 11171
* 5 630
* 17 11171
* 17 630
+ 11174 11175
+ 17 11176
+ 11173 11177
+ 11172 11178
+ 5 11179
+ 11180 127
= 11181 1
+ 11168 112
+ 1 11183
+ 11179 127
+ 5 11185
= 11186 8
= 11185 1
+ 11167 112
+ 11153 11189
+ 11178 127
+ 11172 11191
+ 11172 1
= 11192 11193
= 11191 1
+ 11166 112
+ 11154 11196
+ 11177 127
+ 11173 11198
+ 11173 1
= 11199 11200
= 11198 1
+ 11165 112
+ 5 11203
+ 11176 127
+ 17 11205
= 11206 25
+ 11176 1
+ 11175 1
+ 11174 11209
= 11208 11210
* 630 637
* 112 11212
+ 11213 5
+ 11214 1
+ 11213 8
= 11215 11216
all 11217
spec 23 11155 1913
spec 11218 11156 11219
spec 11211 112 11220
refl 11204
law 11222
subst 11207 11203 11158 11221 11223
+ 11177 1
+ 17 11208
= 11225 11226
+ 112 8
= 159 11228
all 11229
spec 23 5 1913
spec 11230 11165 11231
spec 11227 112 11232
subst 11202 11204 11159 11224 11233
refl 11197
law 11235
subst 11201 11196 11159 11234 11236
+ 11178 1
+ 11173 11225
= 11238 11239
* 17 637
+ 11241 5
+ 11242 1
+ 11241 8
= 11243 11244
all 11245
spec 23 11154 1913
spec 11246 11166 11247
spec 11240 112 11248
subst 11195 11197 11160 11237 11249
refl 11190
law 11251
subst 11194 11189 11160 11250 11252
+ 11179 1
+ 11172 11238
= 11254 11255
* 17 11212
+ 11257 5
+ 11258 1
+ 11257 8
= 11259 11260
all 11261
spec 23 11153 1913
spec 11262 11167 11263
spec 11256 112 11264
subst 11188 11190 11161 11253 11265
refl 11184
law 11267
subst 11187 11183 11161 11266 11268
+ 11180 1
+ 5 11254
= 11270 11271
spec 23 1 1913
spec 22 11168 11273
spec 11272 112 11274
subst 11182 11184 11162 11269 11275
= 11132 2428
= 11131 1
+ 11152 269
+ 51 11279
* 13 11280
+ 11171 630
+ 51 11282
* 8112 11283
= 11284 1
+ 11153 11154
+ 1 11286
+ 11287 11166
+ 11172 11173
+ 5 11289
+ 11290 11177
= 11291 1
+ 11286 11166
+ 1 11293
+ 11289 11177
+ 5 11295
= 11296 8
+ 11289 1
+ 11172 11200
= 11298 11299
spec 11262 11154 11263
spec 11300 11166 11301
refl 11294
law 11303
subst 11297 11293 11168 11302 11304
+ 11290 1
+ 5 11298
= 11306 11307
spec 22 11286 11273
spec 11308 11166 11309
subst 11292 11294 11169 11305 11310
* 1 11280
* 5 11280
+ 11312 11313
* 5 11283
* 17 11283
+ 11315 11316
= 11317 1
+ 11287 11313
+ 11290 11316
= 11320 11306
= 11316 1
* 5 51
* 5 11279
+ 11323 11324
* 17 51
* 17 11282
+ 11326 11327
= 11328 1
+ 5 11324
+ 17 11327
= 11331 25
+ 11171 1
* 17 11333
+ 11174 70
= 11334 11335
* 112 8
+ 148 430
= 11337 11338
all 11339
spec 74 5 1913
spec 11340 11152 11341
spec 11336 269 11342
refl 11330
law 11344
subst 11332 11324 11165 11343 11345
+ 1 11327
= 11328 11347
spec 53 5 1913
refl 11325
law 11350
subst 11348 11323 5 11349 11351
subst 11329 11330 11166 11346 11352
* 17 223
+ 11326 70
= 11354 11355
spec 11340 51 11341
spec 11356 11279 11357
subst 11322 11325 11166 11353 11358
refl 11319
law 11360
subst 11321 11313 11166 11359 11361
+ 1 11316
= 11317 11363
= 11315 1
* 1 11279
+ 52 11366
* 5 11282
+ 11323 11368
= 11369 1
+ 1 11366
+ 5 11368
= 11372 8
* 5 11333
+ 11172 59
= 11374 11375
spec 74 1 1913
spec 73 11152 11377
spec 11376 269 11378
refl 11371
law 11380
subst 11373 11366 11286 11379 11381
+ 1 11368
= 11369 11383
spec 53 1 1913
refl 11367
law 11386
subst 11384 52 1 11385 11387
subst 11370 11371 11287 11382 11388
* 5 223
+ 11323 59
= 11390 11391
spec 73 51 11377
spec 11392 11279 11393
subst 11365 11367 11287 11389 11394
refl 11314
law 11396
subst 11364 11312 11287 11395 11397
subst 11318 11319 11288 11362 11398
* 8112 1
+ 59 70
= 11400 11401
spec 80 1 1913
spec 79 5 11403
spec 11402 11280 11404
subst 11285 11314 11288 11399 11405
subst 11285 11288 11169 11311 11406
* 13 7821
* 8112 9434
= 11409 11400
= 9434 1
+ 11279 51
+ 11282 51
= 11413 1
+ 51 269
+ 11152 11415
+ 11171 223
+ 51 11333
= 11417 11418
+ 11212 8
+ 11212 1
+ 5 11421
= 11420 11422
all 11423
spec 34 11152 1913
spec 11424 51 11425
spec 11419 269 11426
+ 11152 4138
+ 630 51
+ 11171 11429
= 11430 11333
+ 1 630
= 3262 11432
spec 15 269 1913
spec 11433 51 11434
refl 11428
law 11436
subst 11431 4138 11415 11435 11437
+ 11282 1
+ 11171 3262
= 11439 11440
+ 11212 5
+ 11442 1
= 11443 11420
all 11444
spec 23 11152 1913
spec 11445 269 11446
spec 11441 51 11447
subst 11414 11428 11416 11438 11448
subst 11414 11416 11280 11427 11449
s 11279
= 1 11413
+ 11279 0
s 11453
+ 11282 0
s 11455
= 11456 193
add0 11279
law 11458
refl 11454
law 11460
subst 11457 11453 11279 11459 11461
addS 11279 0
law 11463
subst 11414 11454 11451 11462 11464
refl 11412
law 11466
subst 11452 11412 11451 11465 11467
= 9434 193
= 9433 1
* 4125 269
* 11415 630
= 11472 1
+ 269 11152
spec 11433 11152 11434
+ 7432 11152
* 51 630
+ 11477 11171
+ 1 11171
= 11478 11479
spec 56 269 1913
refl 11476
law 11482
subst 11480 7432 269 11481 11483
* 11415 1
* 269 1
+ 55 11486
= 11485 11487
+ 51 5
* 11489 1
+ 55 59
= 11490 11491
all 11492
spec 80 51 1913
spec 11493 127 11494
spec 11488 269 11495
subst 11473 11476 11474 11484 11496
subst 11473 11474 11279 11475 11497
* 1 630
= 9433 11499
= 678 1
= 1 4138
= 4138 1
= 3732 193
add0 127
law 11505
refl 2438
law 11507
subst 11504 2437 127 11506 11508
addS 127 0
law 11510
subst 11503 2438 676 11509 11511
refl 2432
law 11513
subst 11502 2432 676 11512 11514
subst 11501 2432 4125 4144 11515
refl 7820
law 11517
subst 11500 676 4125 11516 11518
subst 11470 11471 11279 11498 11519
refl 7821
law 11521
subst 11469 7820 11279 11520 11522
subst 11411 11451 11412 11468 11523
subst 11411 11412 11280 11450 11524
refl 11408
law 11526
subst 11410 7821 11280 11525 11527
= 11131 9439
spec 10692 1 10693
refl 11127
law 11531
subst 11529 8 13 11530 11532
subst 11278 11408 11281 11528 11533
subst 11278 11281 11169 11407 11534
refl 11128
law 11536
subst 11277 11127 11169 11535 11537
subst 11164 11170 11162 11276 11538
subst 11163 11128 11162 11539 11537
+ 11159 11287
+ 11175 127
+ 11174 11542
+ 17 11543
+ 11544 11290
= 11545 1
+ 11154 11158
+ 11153 11547
+ 1 11548
+ 5 11549
+ 11173 11543
+ 11172 11551
+ 5 11552
+ 17 11553
= 11554 1
+ 5 11548
+ 1 11556
+ 17 11552
+ 5 11558
= 11559 8
= 11558 1
+ 5 11547
+ 11153 11562
+ 17 11551
+ 11172 11564
= 11565 11193
+ 17 11200
+ 11173 25
= 11567 11568
+ 5 113
= 11228 11570
all 11571
spec 34 5 1913
spec 11572 11154 11573
spec 11569 11158 11574
refl 11563
law 11576
subst 11566 11562 11160 11575 11577
+ 17 11193
+ 11172 25
= 11579 11580
spec 11572 11153 11573
spec 11581 11547 11582
subst 11561 11563 11161 11578 11583
refl 11557
law 11585
subst 11560 11556 11161 11584 11586
spec 11572 1 11573
spec 32 11548 11588
subst 11555 11557 11162 11587 11589
+ 11158 11287
+ 5 11591
+ 11543 11290
+ 17 11593
= 11594 25
= 11593 1
+ 11154 11157
+ 11153 11597
+ 1 11598
+ 11155 11599
+ 11173 11542
+ 11172 11601
+ 5 11602
+ 11174 11603
= 11604 1
+ 11155 11598
+ 1 11606
+ 11174 11602
+ 5 11608
= 11609 8
= 11608 1
+ 11155 11597
+ 11153 11612
+ 11174 11601
+ 11172 11614
= 11615 11193
+ 11174 11200
+ 11174 1
+ 11173 11618
= 11617 11619
+ 11213 1
+ 5 11621
= 11216 11622
all 11623
spec 34 11155 1913
spec 11624 11154 11625
spec 11620 11157 11626
refl 11613
law 11628
subst 11616 11612 11547 11627 11629
+ 11174 11193
+ 11172 11618
= 11631 11632
spec 11624 11153 11625
spec 11633 11597 11634
subst 11611 11613 11548 11630 11635
refl 11607
law 11637
subst 11610 11606 11548 11636 11638
+ 11174 8
+ 5 11618
= 11640 11641
spec 11624 1 11625
spec 11642 11598 11643
subst 11605 11607 11549 11639 11644
+ 11157 11287
+ 11155 11646
+ 11542 11290
+ 11174 11648
= 11649 11618
= 11648 1
+ 11154 112
+ 11153 11652
+ 1 11653
+ 11156 11654
+ 11173 127
+ 11172 11656
+ 5 11657
+ 11175 11658
= 11659 1
+ 11156 11653
+ 1 11661
+ 11175 11657
+ 5 11663
= 11664 8
= 11663 1
+ 11156 11652
+ 11153 11667
+ 11175 11656
+ 11172 11669
= 11670 11193
+ 11175 11200
+ 11173 11209
= 11672 11673
* 112 637
+ 11675 8
+ 11675 1
+ 5 11677
= 11676 11678
all 11679
spec 34 11156 1913
spec 11680 11154 11681
spec 11674 112 11682
refl 11668
law 11684
subst 11671 11667 11597 11683 11685
+ 11175 11193
+ 11172 11209
= 11687 11688
spec 11680 11153 11681
spec 11689 11652 11690
subst 11666 11668 11598 11686 11691
refl 11662
law 11693
subst 11665 11661 11598 11692 11694
+ 11175 8
+ 5 11209
= 11696 11697
spec 11680 1 11681
spec 11698 11653 11699
subst 11660 11662 11599 11695 11700
+ 112 11287
+ 11156 11702
+ 127 11290
+ 11175 11704
= 11705 11209
= 11704 1
+ 112 11286
+ 1 11708
+ 127 11289
+ 5 11710
= 11711 8
= 11710 1
+ 112 11154
+ 11153 11714
+ 127 11173
+ 11172 11716
= 11717 11193
spec 2429 11154 2430
refl 11715
law 11720
subst 11718 11714 11652 11719 11721
+ 127 11193
+ 11172 128
= 11723 11724
+ 269 8
+ 5 2220
= 11726 11727
all 11728
spec 34 112 1913
spec 11729 11153 11730
spec 11725 11154 11731
subst 11713 11715 11653 11722 11732
refl 11709
law 11734
subst 11712 11708 11653 11733 11735
spec 11729 1 11730
spec 4132 11286 11737
subst 11707 11709 11654 11736 11738
refl 11703
law 11740
subst 11706 11702 11654 11739 11741
+ 11542 1
+ 11175 128
= 11743 11744
+ 11675 5
+ 11746 1
= 11747 11676
all 11748
spec 23 11156 1913
spec 11749 112 11750
spec 11745 11287 11751
subst 11651 11703 11655 11742 11752
subst 11651 11655 11599 11701 11753
refl 11647
law 11755
subst 11650 11646 11599 11754 11756
+ 11543 1
+ 11174 11743
= 11758 11759
spec 11218 11157 11219
spec 11760 11287 11761
subst 11596 11647 11600 11757 11762
subst 11596 11600 11549 11645 11763
refl 11592
law 11765
subst 11595 11591 11549 11764 11766
+ 11544 1
+ 17 11758
= 11768 11769
spec 11230 11158 11231
spec 11770 11287 11771
subst 11546 11592 11550 11767 11772
subst 11546 11550 11162 11590 11773
+ 11159 9993
+ 11544 11144
= 11776 11768
= 11144 1
* 11280 1
* 11283 5
= 11780 1
* 11279 1
+ 55 11782
* 11282 5
+ 224 11784
= 11785 1
+ 1 11782
+ 5 11784
= 11788 8
= 11784 1
* 11152 1
+ 11791 11486
* 11171 5
* 630 5
+ 11793 11794
= 11795 1
+ 11153 11486
+ 11172 11794
= 11798 11193
* 630 1
= 11800 11499
spec 66 269 1913
spec 11801 1 11802
refl 11797
law 11804
subst 11799 11486 11154 11803 11805
+ 1 11794
= 11795 11807
= 11793 1
* 127 11154
* 269 11173
= 11811 1
* 1 127
* 11813 269
* 11156 1
* 5 11486
= 11815 11816
spec 86 1 1913
spec 85 127 11818
spec 11817 269 11819
* 127 1
* 11821 269
* 269 5
* 11823 630
= 11824 11499
= 11486 11154
spec 66 127 1913
spec 11826 1 11827
refl 11822
law 11829
subst 11825 11821 11813 11828 11830
= 1 11824
* 11823 1
* 269 59
= 11833 11834
* 11794 1
* 630 59
= 11836 11837
all 11838
spec 86 127 1913
spec 11839 1 11840
spec 11835 269 11841
subst 11832 11822 11810 11842 11830
subst 11812 11822 11814 11831 11843
subst 11812 11814 11153 11820 11844
* 127 11486
* 269 11794
= 11847 11486
refl 11846
law 11849
subst 11848 11486 11154 11803 11850
* 11171 1
* 269 11800
= 11852 11853
spec 11839 269 11840
spec 11854 1 11855
subst 11809 11846 11810 11851 11856
subst 11809 11810 11153 11845 11857
refl 11792
law 11859
subst 11808 11791 11153 11858 11860
subst 11796 11797 11286 11806 11861
* 11282 1
+ 11852 11800
= 11863 11864
* 11442 1
* 11212 1
+ 11867 59
= 11866 11868
all 11869
spec 80 11152 1913
spec 11870 269 11871
spec 11865 1 11872
subst 11790 11792 11286 11862 11873
refl 11787
law 11875
subst 11789 11782 11286 11874 11876
+ 1 11784
= 11785 11878
spec 56 1 1913
refl 11783
law 11881
subst 11879 55 1 11880 11882
subst 11786 11787 11287 11877 11883
* 11283 1
+ 55 11863
= 11885 11886
spec 11493 11279 11494
spec 11887 1 11888
subst 11781 11783 11287 11884 11889
= 11144 64
subst 11891 7821 11280 11525 11147
subst 11778 11779 11287 11890 11892
refl 11775
law 11894
subst 11777 9993 11287 11893 11895
+ 1 11144
= 11150 11897
= 11141 1
= 11141 2428
= 11140 1
= 11140 70
refl 11134
law 11903
subst 11902 7821 11280 11525 11904
subst 11901 11313 11166 11359 11905
refl 11135
law 11907
subst 11900 11134 11166 11906 11908
subst 11899 11196 11159 11234 11909
+ 11135 9993
refl 11911
law 11912
subst 11898 11135 11159 11910 11913
subst 11151 11775 11541 11896 11914
subst 11151 11541 11162 11774 11915
subst 11151 11162 11128 11540 11916
subst 11143 9993 17 11149 11917
subst 11133 11135 630 11139 11918
mp 11129 11130 11919
intro 11920
mp 11126 1913 11921
intro 11922
gen 11923
mp 11121 1913 11924
intro 11925
dne 11926
mp 11118 1913 11927
intro 11928
gen 11929
mp 274 11113 11930
intro 11931
dne 11932
mp 597 11107 11933
intro 11934
intro 11935
intro 11936
gen 11937
gen 11938
gen 11939
gen 11940
gen 11941
mp 607 11100 11942
intro 11943
* 127 112
+ 11945 17
* 781 11946
+ 112 11947
= 11948 1
* 5 112
* 1 11950
* 17 112
* 1 11952
* 112 112
* 17 11954
* 1 11955
+ 17 11952
+ 5 11957
+ 11956 11958
+ 11953 11959
+ 11951 11960
+ 64 11961
* 5 11946
+ 11963 112
* 11964 676
+ 11965 17
= 1 11966
= 11966 1
+ 11956 11957
+ 11953 11969
+ 11951 11970
+ 64 11971
+ 11972 5
* 5 17
* 17 127
* 5 11975
* 112 127
* 5 11977
* 127 127
* 112 11979
* 5 11980
+ 112 11977
+ 11981 11982
+ 11978 11983
+ 11976 11984
+ 11974 11985
+ 11986 17
= 11987 1
+ 11971 5
+ 64 11989
+ 11985 17
+ 11974 11991
+ 11974 1
= 11992 11993
= 11991 1
+ 11970 5
+ 11951 11996
+ 11984 17
+ 11976 11998
+ 11976 1
= 11999 12000
= 11998 1
+ 11969 5
+ 11953 12003
+ 11983 17
+ 11978 12005
+ 11978 1
= 12006 12007
= 12005 1
+ 11957 5
+ 11956 12010
+ 11982 17
+ 11981 12012
+ 11981 1
= 12013 12014
= 12012 1
+ 5 11952
+ 17 12017
+ 112 25
+ 17 113
= 12019 12020
spec 4133 5 4134
spec 12021 11952 12022
+ 11952 5
+ 17 12024
+ 11977 17
+ 112 12026
= 12027 113
+ 11977 1
+ 1 11977
= 12029 12030
spec 15 11952 1913
spec 12031 5 12032
refl 12025
law 12034
subst 12028 12024 12017 12033 12035
+ 11982 1
+ 112 12029
= 12037 12038
spec 4153 11952 4154
spec 12039 5 12040
subst 12016 12025 12018 12036 12041
subst 12016 12018 11958 12023 12042
refl 12011
law 12044
subst 12015 12010 11958 12043 12045
+ 11983 1
+ 11981 12037
= 12047 12048
* 269 269
* 127 12050
* 17 12051
+ 12052 5
+ 12053 1
+ 12052 8
= 12054 12055
all 12056
spec 23 11956 1913
spec 12057 11957 12058
spec 12049 5 12059
subst 12009 12011 11959 12046 12060
refl 12004
law 12062
subst 12008 12003 11959 12061 12063
+ 11984 1
+ 11978 12047
= 12065 12066
* 17 11152
+ 12068 5
+ 12069 1
+ 12068 8
= 12070 12071
all 12072
spec 23 11953 1913
spec 12073 11969 12074
spec 12067 5 12075
subst 12002 12004 11960 12064 12076
refl 11997
law 12078
subst 12001 11996 11960 12077 12079
+ 11985 1
+ 11976 12065
= 12081 12082
* 112 269
* 17 12084
+ 12085 5
+ 12086 1
+ 12085 8
= 12087 12088
all 12089
spec 23 11951 1913
spec 12090 11970 12091
spec 12083 5 12092
subst 11995 11997 11961 12080 12093
refl 11990
law 12095
subst 11994 11989 11961 12094 12096
+ 11986 1
+ 11974 12081
= 12098 12099
+ 12024 1
+ 11952 8
= 12101 12102
all 12103
spec 23 64 1913
spec 12104 11971 12105
spec 12100 5 12106
subst 11988 11990 11962 12097 12107
= 11966 42
= 11965 1
+ 11953 17
+ 64 12111
* 12112 2424
+ 11978 112
+ 11974 12114
* 12115 4125
= 12116 1
+ 64 11951
+ 12118 11970
+ 11974 11976
+ 12120 1
+ 11974 12000
= 12121 12122
spec 12104 11951 12105
spec 12123 11970 12124
* 64 2424
* 12111 2424
+ 12126 12127
* 11974 4125
* 12114 4125
+ 12129 12130
= 12131 1
+ 12118 12127
+ 12120 12130
= 12134 12121
= 12130 1
+ 11953 11956
+ 12137 11957
+ 11978 11981
+ 12139 1
+ 11978 12014
= 12140 12141
spec 12073 11956 12074
spec 12142 11957 12143
* 11953 2424
* 17 2424
+ 12145 12146
* 11978 4125
* 112 4125
+ 12148 12149
= 12150 1
+ 12137 12146
+ 12139 12149
= 12153 12140
= 12149 1
+ 11326 11952
* 112 51
+ 12157 11977
= 12158 12030
spec 53 17 1913
refl 12156
law 12161
subst 12159 11326 17 12160 12162
* 112 223
+ 12157 430
= 12164 12165
* 127 8
* 127 5
+ 12168 11821
= 12167 12169
all 12170
spec 74 17 1913
spec 12171 51 12172
spec 12166 112 12173
subst 12155 12156 11957 12163 12174
refl 12152
law 12176
subst 12154 12146 11957 12175 12177
+ 1 12149
= 12150 12179
= 12148 1
* 11953 51
* 11953 112
+ 12182 12183
* 11978 51
* 11978 127
+ 12185 12186
= 12187 1
+ 11953 12183
+ 11978 12186
= 12190 12007
= 12186 1
* 11952 112
* 1 12193
* 11977 127
* 5 12195
= 12196 59
* 11977 1
* 112 11821
= 12198 12199
* 12168 1
* 127 59
= 12201 12202
all 12203
spec 86 17 1913
spec 12204 112 12205
spec 12200 112 12206
refl 12194
law 12208
subst 12197 12193 11955 12207 12209
* 11978 1
* 5 12198
= 12211 12212
spec 85 11952 11818
spec 12213 112 12214
subst 12192 12194 11956 12210 12215
refl 12189
law 12217
subst 12191 12183 11956 12216 12218
+ 1 12186
= 12187 12220
spec 53 11953 1913
refl 12184
law 12223
subst 12221 12182 11953 12222 12224
subst 12188 12189 12137 12219 12225
* 11978 223
+ 12185 12211
= 12227 12228
* 12068 8
* 12068 5
* 12068 1
+ 12231 12232
= 12230 12233
all 12234
spec 74 11953 1913
spec 12235 51 12236
spec 12229 112 12237
subst 12181 12184 12137 12226 12238
refl 12147
law 12240
subst 12180 12145 12137 12239 12241
subst 12151 12152 12138 12178 12242
* 12114 1
+ 12211 430
= 12244 12245
* 12069 1
+ 12232 59
= 12247 12248
all 12249
spec 80 11953 1913
spec 12250 17 12251
spec 12246 2424 12252
subst 12136 12147 12138 12243 12253
subst 12136 12138 11970 12144 12254
refl 12133
law 12256
subst 12135 12127 11970 12255 12257
+ 1 12130
= 12131 12259
= 12129 1
* 64 51
* 64 112
+ 12262 12263
* 11974 51
* 11974 127
+ 12265 12266
= 12267 1
+ 64 12263
+ 11974 12266
= 12270 11993
* 11974 1
* 5 70
= 12272 12273
spec 85 5 11818
spec 12274 112 12275
refl 12269
law 12277
subst 12271 12263 11951 12276 12278
+ 1 12266
= 12267 12280
spec 53 64 1913
refl 12264
law 12283
subst 12281 12262 64 12282 12284
subst 12268 12269 12118 12279 12285
* 11974 223
+ 12265 12272
= 12287 12288
* 11952 8
* 11952 5
* 11952 1
+ 12291 12292
= 12290 12293
all 12294
spec 74 64 1913
spec 12295 51 12296
spec 12289 112 12297
subst 12261 12264 12118 12286 12298
refl 12128
law 12300
subst 12260 12126 12118 12299 12301
subst 12132 12133 12119 12258 12302
* 12115 1
+ 12272 12244
= 12304 12305
* 12024 1
+ 12292 59
= 12307 12308
all 12309
spec 80 64 1913
spec 12310 12111 12311
spec 12306 2424 12312
subst 12117 12128 12119 12303 12313
subst 12117 12119 11972 12125 12314
* 12112 256
* 12115 676
= 12317 12304
refl 12316
law 12319
subst 12318 256 2424 2459 12320
* 1 676
= 11965 12322
= 11964 1
+ 64 11953
+ 12325 17
+ 11974 11978
+ 12327 1
+ 11974 12007
= 12328 12329
spec 12104 11953 12105
spec 12330 17 12331
= 11964 2499
= 11963 1
* 1 12017
* 5 25
+ 11974 59
= 12336 12337
spec 73 5 11377
spec 12338 11952 12339
= 11963 59
= 11946 1
= 11946 42
= 11821 11813
spec 66 112 1913
spec 12344 17 12345
refl 576
law 12347
subst 12343 486 11952 12346 12348
subst 12342 12024 12017 12033 12349
refl 579
law 12351
subst 12341 576 12017 12350 12352
subst 12334 12335 12325 12340 12353
refl 580
law 12355
subst 12333 579 12325 12354 12356
subst 12324 12326 12112 12332 12357
refl 581
law 12359
subst 12323 580 12112 12358 12360
subst 12110 12316 12113 12321 12361
subst 12110 12113 11972 12315 12362
refl 582
law 12364
subst 12109 581 11972 12363 12365
subst 11968 11973 11962 12108 12366
subst 11967 582 11962 12367 12365
+ 11956 12017
+ 11953 12369
+ 11951 12370
+ 64 12371
+ 17 12372
+ 17 11977
+ 11981 12374
+ 11978 12375
+ 11976 12376
+ 11974 12377
+ 112 12378
= 12379 1
+ 17 12371
+ 64 12381
+ 112 12377
+ 11974 12383
= 12384 11993
= 12383 1
+ 17 12370
+ 11951 12387
+ 112 12376
+ 11976 12389
= 12390 12000
= 12389 1
+ 17 12369
+ 11953 12393
+ 112 12375
+ 11978 12395
= 12396 12007
= 12395 1
+ 11956 12018
+ 112 12374
+ 11981 12400
= 12401 12014
refl 12399
law 12403
subst 12402 12018 11958 12023 12404
+ 112 12014
+ 11981 113
= 12406 12407
spec 4133 11956 4134
spec 12408 12017 12409
subst 12398 12399 11959 12405 12410
refl 12394
law 12412
subst 12397 12393 11959 12411 12413
+ 112 12007
+ 11978 113
= 12415 12416
spec 4133 11953 4134
spec 12417 12369 12418
subst 12392 12394 11960 12414 12419
refl 12388
law 12421
subst 12391 12387 11960 12420 12422
+ 112 12000
+ 11976 113
= 12424 12425
spec 4133 11951 4134
spec 12426 12370 12427
subst 12386 12388 11961 12423 12428
refl 12382
law 12430
subst 12385 12381 11961 12429 12431
+ 112 11993
+ 11974 113
= 12433 12434
spec 4133 64 4134
spec 12435 12371 12436
subst 12380 12382 11962 12432 12437
= 11948 113
= 11947 1
* 1 112
+ 1 12441
+ 51 12442
* 12443 12017
* 5 127
+ 5 12445
+ 51 12446
* 12447 12374
= 12448 1
+ 11951 12137
+ 64 12450
+ 12017 12451
+ 11976 12139
+ 11974 12453
+ 12374 12454
= 12455 1
+ 11956 11952
+ 11953 12457
+ 11951 12458
+ 64 12459
+ 5 12460
+ 11981 11977
+ 11978 12462
+ 11976 12463
+ 11974 12464
+ 17 12465
= 12466 1
+ 5 12459
+ 64 12468
+ 17 12464
+ 11974 12470
= 12471 11993
= 12470 1
+ 5 12458
+ 11951 12474
+ 17 12463
+ 11976 12476
= 12477 12000
= 12476 1
+ 5 12457
+ 11953 12480
+ 17 12462
+ 11978 12482
= 12483 12007
+ 17 12014
+ 11981 25
= 12485 12486
spec 11572 11956 11573
spec 12487 11952 12488
refl 12481
law 12490
subst 12484 12480 12369 12489 12491
+ 17 12007
+ 11978 25
= 12493 12494
spec 11572 11953 11573
spec 12495 12457 12496
subst 12479 12481 12370 12492 12497
refl 12475
law 12499
subst 12478 12474 12370 12498 12500
+ 17 12000
+ 11976 25
= 12502 12503
spec 11572 11951 11573
spec 12504 12458 12505
subst 12473 12475 12371 12501 12506
refl 12469
law 12508
subst 12472 12468 12371 12507 12509
+ 17 11993
+ 11974 25
= 12511 12512
spec 11572 64 11573
spec 12513 12459 12514
subst 12467 12469 12372 12510 12515
+ 11952 12451
+ 5 12517
+ 11977 12454
+ 17 12519
= 12520 25
= 12519 1
+ 11952 12450
+ 64 12523
+ 11977 12453
+ 11974 12525
= 12526 11993
= 12525 1
+ 11952 12137
+ 11951 12529
+ 11977 12139
+ 11976 12531
= 12532 12000
= 12531 1
+ 11952 11956
+ 11953 12535
+ 11977 11981
+ 11978 12537
= 12538 12007
spec 12031 11956 12032
refl 12536
law 12541
subst 12539 12535 12457 12540 12542
+ 11977 12007
+ 11978 12029
= 12544 12545
+ 11152 8
+ 11152 1
+ 5 12548
= 12547 12549
all 12550
spec 34 11952 1913
spec 12551 11953 12552
spec 12546 11956 12553
subst 12534 12536 12458 12543 12554
refl 12530
law 12556
subst 12533 12529 12458 12555 12557
+ 11977 12000
+ 11976 12029
= 12559 12560
spec 12551 11951 12552
spec 12561 12137 12562
subst 12528 12530 12459 12558 12563
refl 12524
law 12565
subst 12527 12523 12459 12564 12566
+ 11977 11993
+ 11974 12029
= 12568 12569
spec 12551 64 12552
spec 12570 12450 12571
subst 12522 12524 12460 12567 12572
refl 12518
law 12574
subst 12521 12517 12460 12573 12575
+ 12374 1
+ 17 12029
= 12577 12578
spec 11230 11952 11231
spec 12579 12451 12580
subst 12456 12518 12461 12576 12581
subst 12456 12461 12372 12516 12582
* 51 12017
* 12442 12017
+ 12584 12585
* 51 12374
* 12446 12374
+ 12587 12588
= 12589 1
+ 12017 12585
+ 12374 12588
= 12592 12577
= 12588 1
+ 11951 11956
+ 12325 12595
+ 11976 11981
+ 12327 12597
= 12598 1
+ 11953 12595
+ 64 12600
+ 11978 12597
+ 11974 12602
= 12603 11993
+ 11978 12000
+ 11976 12007
= 12605 12606
+ 12068 1
+ 5 12608
= 12071 12609
all 12610
spec 34 11953 1913
spec 12611 11951 12612
spec 12607 11956 12613
refl 12601
law 12615
subst 12604 12600 12450 12614 12616
spec 12330 12595 12331
subst 12599 12601 12451 12617 12618
* 12441 12017
+ 12335 12620
* 5 12374
* 12445 12374
+ 12622 12623
= 12624 1
+ 12325 12620
+ 12327 12623
= 12627 12328
= 12623 1
* 12441 5
* 12441 11952
+ 12630 12631
* 12445 17
* 12445 11977
+ 12633 12634
= 12635 1
+ 11951 12631
+ 11976 12634
= 12638 12000
= 12634 1
* 112 11952
* 1 12641
* 127 11977
* 5 12643
= 12644 59
= 12643 1
* 486 112
* 11945 127
= 12648 11813
refl 12647
law 12650
subst 12649 486 11952 12346 12651
= 1 12648
* 11945 1
* 127 430
= 12654 12655
all 11835
spec 86 112 1913
spec 12657 17 12658
spec 12656 112 12659
subst 12653 12647 12641 12660 12651
subst 12646 12647 12193 12652 12661
subst 12646 12193 11955 12207 12662
refl 12642
law 12664
subst 12645 12641 11955 12663 12665
* 12445 1
* 5 11821
= 12667 12668
spec 85 112 11818
spec 12669 11952 12670
subst 12640 12642 11956 12666 12671
refl 12637
law 12673
subst 12639 12631 11956 12672 12674
+ 1 12634
= 12635 12676
= 12633 1
* 1 148
* 5 146
= 12680 59
spec 12344 5 12345
refl 12679
law 12683
subst 12681 148 11950 12682 12684
spec 12669 5 12670
subst 12678 12679 11951 12685 12686
refl 12632
law 12688
subst 12677 12630 11951 12687 12689
subst 12636 12637 12595 12675 12690
* 12445 25
+ 12633 12667
= 12692 12693
* 17 269
* 12695 8
* 12695 5
* 12695 1
+ 12697 12698
= 12696 12699
all 12700
spec 74 12441 1913
spec 12701 5 12702
spec 12694 11952 12703
subst 12629 12632 12595 12691 12704
refl 12626
law 12706
subst 12628 12620 12595 12705 12707
+ 1 12623
= 12624 12709
refl 12621
law 12711
subst 12710 12335 12325 12340 12712
subst 12625 12626 12596 12708 12713
* 12446 1
+ 59 12667
= 12715 12716
spec 79 12441 11403
spec 12717 12017 12718
subst 12594 12621 12596 12714 12719
subst 12594 12596 12451 12619 12720
refl 12591
law 12722
subst 12593 12585 12451 12721 12723
+ 1 12588
= 12589 12725
= 12587 1
* 51 11952
+ 224 12728
* 51 11977
+ 6572 12730
= 12731 1
+ 5 12728
+ 17 12730
= 12734 25
spec 56 11952 1913
refl 12733
law 12737
subst 12735 12728 11952 12736 12738
+ 1 12730
= 12731 12740
spec 56 5 1913
refl 12729
law 12743
subst 12741 224 5 12742 12744
subst 12732 12733 12017 12739 12745
* 51 25
+ 6572 55
= 12747 12748
* 51 8
+ 224 55
= 12750 12751
all 12752
spec 74 51 1913
spec 12753 5 12754
spec 12749 11952 12755
subst 12727 12729 12017 12746 12756
refl 12586
law 12758
subst 12726 12584 12017 12757 12759
subst 12590 12591 12452 12724 12760
* 12447 1
+ 55 12715
= 12762 12763
spec 11493 12442 11494
spec 12764 12017 12765
subst 12449 12586 12452 12761 12766
subst 12449 12452 12372 12583 12767
* 12443 576
* 12447 11946
= 12770 12762
refl 12769
law 12772
subst 12771 576 12017 12350 12773
* 1 11946
= 11947 12775
= 781 1
+ 12442 51
+ 12446 51
= 12779 1
+ 51 12441
+ 1 12781
+ 5 223
+ 51 8
= 12783 12784
spec 34 1 1913
spec 33 51 12786
spec 12785 12441 12787
+ 12441 51
+ 1 12789
+ 12445 51
+ 5 12791
= 12792 8
+ 12445 1
+ 1 12445
= 12794 12795
spec 15 12441 1913
spec 12796 51 12797
refl 12790
law 12799
subst 12793 12789 12781 12798 12800
+ 12446 1
+ 5 12794
= 12802 12803
spec 22 12441 11273
spec 12804 51 12805
subst 12780 12790 12782 12801 12806
subst 12780 12782 12443 12788 12807
s 12442
= 1 12779
+ 12442 0
s 12811
+ 12446 0
s 12813
= 12814 193
add0 12442
law 12816
refl 12812
law 12818
subst 12815 12811 12442 12817 12819
addS 12442 0
law 12821
subst 12780 12812 12809 12820 12822
refl 12778
law 12824
subst 12810 12778 12809 12823 12825
= 781 193
= 683 1
* 2424 1
* 4125 5
= 12830 1
+ 55 430
+ 224 12168
= 12833 1
+ 1 430
+ 5 12168
= 12836 8
spec 12344 1 12345
refl 12835
law 12839
subst 12837 430 12441 12838 12840
+ 1 12168
= 12833 12842
refl 12832
law 12844
subst 12843 55 1 11880 12845
subst 12834 12835 12442 12841 12846
* 4125 1
+ 55 11821
= 12848 12849
spec 11493 112 11494
spec 12850 1 12851
subst 12831 12832 12442 12847 12852
= 683 64
refl 365
law 12855
subst 12854 256 2424 2459 12856
subst 12828 12829 12442 12853 12857
refl 575
law 12859
subst 12827 365 12442 12858 12860
subst 12777 12809 12778 12826 12861
subst 12777 12778 12443 12808 12862
refl 577
law 12864
subst 12776 575 12443 12863 12865
subst 12440 12769 12444 12774 12866
subst 12440 12444 12372 12768 12867
refl 578
law 12869
subst 12439 577 12372 12868 12870
subst 11949 12373 11962 12438 12871
subst 11949 11962 582 12368 12872
gen 12873
gen 12874
gen 12875
gen 12876
mp 587 11944 12877
intro 12878
imp 556 10717
all 12880
imp 12881 89
all 12882
imp 12883 89
imp 204 12884
all 12885
spec 12885 1 1913
spec 92 1 1913
mp 92 12887 12888
intro 12889
imp 364 10717
all 12891
imp 12892 89
all 12893
imp 12894 89
imp 219 12895
imp 12885 12896
all 12897
= 7 0
imp 12899 89
all 12900
imp 12901 89
imp 12902 565
all 12903
imp 12904 89
all 12905
imp 12906 89
imp 97 12907
ind 12885
* 6 112
s 12910
* 12911 1
* 380 0
s 12913
= 12912 12914
imp 12915 89
all 12916
imp 12917 89
imp 12902 12918
all 12919
spec 12905 0 1913
spec 181 1 1913
imp 97 186
imp 9309 12923
imp 108 1672
imp 1592 12925
all 12926
spec 125 193 1913
spec 12927 0 12928
spec 12924 1 12929
mp 12902 12930 1913
mp 97 12931 4307
mp 180 12922 12932
intro 12933
dne 12934
intro 12935
gen 12936
mp 12920 12921 12937
intro 12938
intro 12939
mp 12908 12909 12940
spec 9952 5 9953
mp 102 12942 9955
mp 219 12943 1913
mp 204 1913 12944
= 7 676
imp 12946 89
all 12947
imp 12948 89
* 9434 17
s 12950
= 10727 12951
imp 12952 89
all 12953
imp 12954 89
imp 12949 12955
all 12956
imp 12957 89
all 12958
imp 12959 89
* 517 5
= 12961 10907
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
= 113 112
imp 12968 89
all 12969
imp 12970 89
* 632 5
= 12972 10918
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 2297 12979
imp 2506 12980
imp 9432 12981
imp 9425 12982
imp 1723 9482
imp 421 12984
all 12985
* 800 5
s 10943
= 12987 12988
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 219 12995
imp 1929 12996
imp 12986 12997
imp 9478 12998
all 12999
= 223 637
imp 13001 89
all 13002
imp 13003 89
= 59 805
imp 13005 89
all 13006
imp 13007 89
imp 501 13008
imp 421 13009
all 13010
* 833 5
* 7121 1
s 13013
= 13012 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 219 13021
imp 512 13022
imp 13011 13023
imp 13004 13024
all 13025
all 13026
spec 533 112 1913
spec 13027 17 13028
spec 13000 17 13029
spec 12983 5 13030
mp 497 13031 1913
mp 508 13032 1913
spec 92 17 1913
mp 12971 13033 13034
mp 855 13035 1913
= 7 678
imp 13037 89
all 13038
imp 13039 89
* 11036 17
s 13041
= 11068 13042
imp 13043 89
all 13044
imp 13045 89
imp 13040 13046
all 13047
imp 13048 89
all 13049
imp 13050 89
= 7 1143
imp 13052 89
all 13053
imp 13054 89
* 9702 1
* 9733 17
s 13057
= 13056 13058
imp 13059 89
all 13060
imp 13061 89
imp 13055 13062
all 13063
imp 13064 89
all 13065
imp 13066 89
* 127 13042
+ 13068 17
* 11036 13069
s 13070
= 11068 13071
imp 13072 89
all 13073
imp 13074 89
imp 13040 13075
all 13076
* 17 10907
+ 13078 1
spec 13065 13079 1913
* 833 1
= 13081 5
imp 13082 89
all 13083
imp 13084 89
s 11144
* 10776 13086
* 112 13086
+ 13088 5
* 9434 13089
s 13090
= 1 13071
* 11036 1
s 13093
* 127 13094
+ 13095 1
* 11036 13096
s 13097
* 11038 13094
= 13098 13099
* 9733 1
s 13101
* 5 13102
+ 13103 1
* 9733 13104
s 13105
* 9733 5
s 13107
* 13108 13102
= 13106 13109
all 13110
spec 544 9434 1913
spec 13111 112 13112
spec 13100 5 13113
refl 13091
law 13115
subst 13092 13091 13087 13114 13116
imp 5009 89
* 11038 13042
= 11068 13119
imp 13120 89
all 13121
imp 13122 89
* 9733 269
s 13124
= 13081 13125
imp 13126 89
all 13127
imp 13128 89
* 13125 5
= 13081 13130
imp 13131 89
all 13132
imp 13133 89
imp 13129 13134
= 10988 17
imp 13136 89
all 13137
imp 13138 89
= 10988 69
imp 13140 89
all 13141
imp 13142 89
imp 13139 13143
all 13144
* 193 630
s 13146
spec 441 13147 1913
spec 13145 10776 13148
spec 13135 13086 13149
= 7 269
imp 13151 89
all 13152
imp 13153 89
= 13056 13125
imp 13155 89
all 13156
imp 13157 89
imp 11065 13158
spec 13159 1 1913
spec 210 1 1913
spec 209 127 13161
spec 444 1 1913
spec 443 127 13163
mp 13040 13164 1913
mp 1566 13162 13165
mp 13118 13166 1913
mp 13154 13160 13167
mp 11072 13150 13168
mp 13123 1913 13169
intro 13170
* 9733 112
s 13172
* 13125 13173
= 13056 13174
imp 13175 89
all 13176
imp 13177 89
subst 2966 1 127 1913 2970
* 1143 805
s 13180
* 13181 1
= 13182 5
imp 13183 89
all 13184
imp 13185 89
* 13086 10776
= 1 13119
* 11038 1
* 1 11038
= 13189 13190
spec 66 10776 1913
spec 13191 13086 13192
refl 13087
law 13194
subst 13188 13087 13187 13193 13195
* 7072 1
= 13197 13042
imp 13198 89
all 13199
imp 13200 89
= 13182 13173
imp 13202 89
all 13203
imp 13204 89
* 13173 5
= 13182 13206
imp 13207 89
all 13208
imp 13209 89
imp 13205 13210
* 873 838
s 13212
* 13213 1
= 13214 17
imp 13215 89
all 13216
imp 13217 89
= 13214 69
imp 13219 89
all 13220
imp 13221 89
imp 13218 13222
all 13223
spec 441 7020 1913
spec 13224 13086 13225
spec 13211 10776 13226
* 7020 17
= 13228 13086
spec 13199 17 1913
mp 13229 13230 1913
intro 13231
mp 13201 13227 13232
subst 13186 13187 13087 13196 13233
subst 13178 127 1 13179 13234
mp 13123 1913 13235
intro 13236
mp 13118 13171 13237
intro 13238
dne 13239
subst 13085 13087 13091 13117 13240
intro 13241
gen 13242
mp 13077 13080 13243
intro 13244
mp 13067 1913 13245
intro 13246
gen 13247
mp 12964 1913 13248
intro 13249
dne 13250
mp 13051 1913 13251
intro 13252
gen 13253
mp 12967 13036 13254
intro 13255
dne 13256
mp 12960 1913 13257
intro 13258
gen 13259
mp 12883 12945 13260
intro 13261
dne 13262
intro 13263
intro 13264
gen 13265
mp 12898 12941 13266
mp 12886 12890 13267
intro 13268
intro 13269
gen 13270
gen 13271
mp 574 12879 13272
intro 13273
s 148
* 17 13275
+ 13276 5
* 112 13277
s 13278
= 13279 1
* 17 17
* 5 13281
* 1 13282
* 1 17
+ 13284 11974
+ 13283 13285
+ 51 13286
s 486
* 13288 13275
= 1 13289
= 13289 1
+ 51 11974
+ 51 13284
* 13292 13293
+ 51 11952
+ 51 11950
* 13295 13296
= 13297 1
+ 13283 11974
+ 13293 13299
* 5 11955
+ 13301 11952
+ 13296 13302
= 13303 1
+ 13284 13299
+ 51 13305
+ 11950 13302
+ 51 13307
= 13308 223
+ 13301 1
+ 11950 13310
+ 11950 1
+ 13301 13312
= 13311 13313
+ 11975 8
+ 11975 1
+ 5 13316
= 13315 13317
all 13318
spec 34 13284 1913
spec 13319 13283 13320
spec 13314 11974 13321
refl 13306
law 13323
subst 13309 13305 13286 13322 13324
+ 13296 1
+ 51 13312
= 13326 13327
+ 11489 1
= 13329 12784
all 13330
spec 23 51 1913
spec 13331 13284 13332
spec 13328 13299 13333
subst 13304 13306 13287 13325 13334
* 51 13293
* 11974 13293
+ 13336 13337
* 51 13296
* 11952 13296
+ 13339 13340
= 13341 1
+ 13293 13337
+ 13296 13340
= 13344 13326
= 13340 1
+ 11974 13283
+ 11952 1
+ 1 11952
= 13348 13349
spec 15 11974 1913
spec 13350 13283 13351
* 11974 13284
+ 12265 13353
* 11952 51
* 11952 11950
+ 13355 13356
= 13357 1
+ 11974 13353
+ 11952 13356
= 13360 13348
= 13356 1
* 1 13281
* 5 13363
* 5 11954
* 17 13365
= 13366 1
* 64 13281
spec 12274 13281 12275
* 59 13281
* 69 11954
* 1 11954
= 13371 13372
= 70 13284
spec 66 5 1913
spec 13374 1 13375
refl 13370
law 13377
subst 13373 59 64 13376 13378
= 1 13371
* 148 1
* 112 59
= 13381 13382
all 13383
spec 86 5 1913
spec 13384 1 13385
spec 84 13281 13386
subst 13380 13370 13364 13387 13378
subst 13367 13370 13368 13379 13388
subst 13367 13368 13283 13369 13389
* 17 13284
* 5 13391
* 112 11950
* 17 13393
= 13394 70
= 13393 1
* 13284 17
* 11950 1
* 5 430
= 13398 13399
spec 85 17 11818
spec 13400 17 13401
* 70 17
* 148 112
= 13404 12441
= 430 12441
spec 66 17 1913
spec 13406 1 13407
refl 13403
law 13409
subst 13405 70 13284 13408 13410
= 1 13404
spec 12204 1 12205
spec 13383 17 13413
subst 13412 13403 13391 13414 13410
subst 13396 13403 13397 13411 13415
subst 13396 13397 13363 13402 13416
refl 13392
law 13418
subst 13395 13391 13363 13417 13419
* 17 430
= 12292 13421
spec 13384 17 13385
spec 13422 13284 13423
subst 13362 13392 13364 13420 13424
subst 13362 13364 13283 13390 13425
refl 13359
law 13427
subst 13361 13353 13283 13426 13428
+ 1 13356
= 13357 13430
spec 53 11974 1913
refl 13354
law 13433
subst 13431 12265 11974 13432 13434
subst 13358 13359 13347 13429 13435
* 11952 223
+ 13355 12292
= 13437 13438
* 11977 8
* 11977 5
+ 13441 12198
= 13440 13442
all 13443
spec 74 11974 1913
spec 13444 51 13445
spec 13439 13284 13446
subst 13346 13354 13347 13436 13447
subst 13346 13347 13299 13352 13448
refl 13343
law 13450
subst 13345 13337 13299 13449 13451
+ 1 13340
= 13341 13453
= 13339 1
* 51 51
* 51 13284
+ 13456 13457
* 51 11950
+ 13456 13459
= 13460 1
+ 51 13457
+ 51 13459
= 13463 223
spec 56 13284 1913
refl 13462
law 13466
subst 13464 13457 13284 13465 13467
+ 1 13459
= 13460 13469
spec 56 51 1913
refl 13458
law 13472
subst 13470 13456 51 13471 13473
subst 13461 13462 13293 13468 13474
* 51 223
+ 13456 55
= 13476 13477
spec 12753 51 12754
spec 13478 13284 13479
subst 13455 13458 13293 13475 13480
refl 13338
law 13482
subst 13454 13336 13293 13481 13483
subst 13342 13343 13300 13452 13484
* 13295 1
+ 55 12292
= 13486 13487
spec 11493 11974 11494
spec 13488 13293 13489
subst 13298 13338 13300 13485 13490
subst 13298 13300 13287 13335 13491
* 13292 535
* 13295 13275
= 13494 13486
= 13275 1
+ 13284 51
+ 1 11950
= 13312 13498
spec 15 13284 1913
spec 13499 51 13500
s 13284
+ 11950 51
= 1 13503
= 13503 1
+ 13284 0
s 13506
+ 11950 0
s 13508
= 13509 193
add0 13284
law 13511
refl 13507
law 13513
subst 13510 13506 13284 13512 13514
addS 13284 0
law 13516
subst 13505 13507 13502 13515 13517
refl 13497
law 13519
subst 13504 13497 13502 13518 13520
= 13275 193
refl 535
law 13523
subst 13522 70 13284 13408 13524
subst 13496 13502 13497 13521 13525
subst 13496 13497 13293 13501 13526
refl 13493
law 13528
subst 13495 535 13293 13527 13529
* 1 13275
= 13289 13531
= 13288 1
+ 11974 51
spec 13350 51 13351
s 11974
+ 11952 51
= 1 13537
= 13537 1
+ 11974 0
s 13540
+ 11952 0
s 13542
= 13543 193
add0 11974
law 13545
refl 13541
law 13547
subst 13544 13540 11974 13546 13548
addS 11974 0
law 13550
subst 13539 13541 13536 13549 13551
refl 13534
law 13553
subst 13538 13534 13536 13552 13554
= 13288 193
spec 13406 5 13407
refl 540
law 13558
subst 13556 69 11974 13557 13559
subst 13533 13536 13534 13555 13560
subst 13533 13534 13292 13535 13561
refl 541
law 13563
subst 13532 540 13292 13562 13564
subst 13291 13493 13294 13530 13565
subst 13291 13294 13287 13492 13566
subst 13290 541 13287 13567 13564
+ 13286 51
+ 11950 11952
+ 13301 13570
+ 13571 51
= 13572 1
+ 51 13285
+ 13283 13574
+ 13301 223
+ 51 13310
= 13576 13577
* 17 11980
+ 13579 8
+ 13579 1
+ 5 13581
= 13580 13582
all 13583
spec 34 13283 1913
spec 13584 51 13585
spec 13578 13285 13586
+ 13285 51
+ 13283 13588
+ 13570 51
+ 13301 13590
= 13591 13310
= 13590 1
+ 13284 13292
+ 11950 223
= 13595 13327
spec 13319 51 13320
spec 13596 11974 13597
+ 13284 13534
+ 11950 13537
= 13600 13312
refl 13599
law 13602
subst 13601 13534 13292 13535 13603
+ 13570 1
+ 11950 13348
= 13605 13606
+ 11975 5
+ 13608 1
= 13609 13315
all 13610
spec 23 13284 1913
spec 13611 11974 13612
spec 13607 51 13613
subst 13593 13599 13594 13604 13614
subst 13593 13594 13574 13598 13615
refl 13589
law 13617
subst 13592 13588 13574 13616 13618
+ 13571 1
+ 13301 13605
= 13620 13621
+ 13579 5
+ 13623 1
= 13624 13580
all 13625
spec 23 13283 1913
spec 13626 13285 13627
spec 13622 51 13628
subst 13573 13589 13575 13619 13629
subst 13573 13575 13287 13587 13630
s 13286
= 1 13572
+ 13286 0
s 13634
+ 13571 0
s 13636
= 13637 193
add0 13286
law 13639
refl 13635
law 13641
subst 13638 13634 13286 13640 13642
addS 13286 0
law 13644
subst 13573 13635 13632 13643 13645
refl 13569
law 13647
subst 13633 13569 13632 13646 13648
= 13279 193
= 13278 1
* 1 11974
+ 13652 5
+ 1 13653
* 17 13654
* 5 11952
+ 13656 17
+ 5 13657
* 112 13658
= 13659 1
* 17 13653
+ 70 13661
* 112 13657
+ 148 13663
= 13664 1
+ 13284 13661
+ 11950 13663
= 13667 13312
= 13663 1
* 17 13652
+ 13670 69
* 112 13656
+ 13672 486
= 13673 1
+ 13283 69
+ 13301 486
= 13676 13310
refl 13675
law 13678
subst 13677 69 11974 13557 13679
+ 1 486
= 13673 13681
= 13672 1
* 17 11974
* 1 13684
* 5 12641
= 13686 59
= 12641 1
* 11974 17
spec 13422 17 13423
* 69 17
= 12647 12441
refl 13691
law 13693
subst 13692 69 11974 13557 13694
= 1 12647
* 486 1
* 112 70
= 13697 13698
spec 12204 5 12205
spec 13699 17 13700
subst 13696 13691 13684 13701 13694
subst 13688 13691 13689 13695 13702
subst 13688 13689 13282 13690 13703
refl 13685
law 13705
subst 13687 13684 13282 13704 13706
* 13284 11974
spec 13400 11974 13401
* 70 11974
* 148 11952
= 13711 11953
refl 13710
law 13713
subst 13712 70 13284 13408 13714
= 1 13711
spec 13383 11974 13413
subst 13716 13710 13670 13717 13714
subst 13683 13710 13708 13715 13718
subst 13683 13708 13685 13709 13719
subst 13683 13685 13283 13707 13720
refl 13671
law 13722
subst 13682 13670 13283 13721 13723
subst 13674 13675 13299 13680 13724
+ 13656 1
* 112 13726
+ 13672 430
= 13727 13728
spec 12171 13652 12172
spec 13729 5 13730
subst 13669 13671 13299 13725 13731
refl 13666
law 13733
subst 13668 13661 13299 13732 13734
+ 1 13663
= 13664 13736
refl 13662
law 13738
subst 13737 70 13284 13408 13739
subst 13665 13666 13305 13735 13740
spec 12171 1 12172
spec 11339 13653 13742
subst 13660 13662 13305 13741 13743
subst 13660 13305 13286 13322 13744
= 13278 430
= 13277 1
+ 13653 1
+ 13657 5
= 13749 1
+ 13652 13
+ 13656 8
+ 5 13726
= 13752 13753
* 17 11977
+ 13755 8
+ 13755 1
+ 5 13757
= 13756 13758
all 13759
spec 34 13652 1913
spec 13760 1 13761
spec 13754 5 13762
+ 13652 8
+ 13656 18
= 13765 13726
refl 13764
law 13767
subst 13766 8 13 11530 13768
+ 13657 1
+ 13656 25
= 13770 13771
+ 13755 5
+ 13773 1
= 13774 13756
all 13775
spec 23 13652 1913
spec 13776 5 13777
spec 13772 1 13778
subst 13750 13764 13751 13769 13779
subst 13750 13751 13654 13763 13780
= 13277 13
= 13276 1
* 5 13293
* 17 13296
= 13785 1
+ 5 13652
spec 10692 13652 10693
* 5 13284
+ 11323 13789
* 17 11950
+ 11326 13791
= 13792 1
+ 5 13789
+ 17 13791
= 13795 25
= 13791 1
* 64 17
spec 12274 17 12275
* 59 17
* 69 112
= 13801 12441
refl 13800
law 13803
subst 13802 59 64 13376 13804
= 1 13801
spec 84 17 13386
subst 13806 13800 13789 13807 13804
subst 13797 13800 13798 13805 13808
subst 13797 13798 13652 13799 13809
refl 13794
law 13811
subst 13796 13789 13652 13810 13812
+ 1 13791
= 13792 13814
refl 13790
law 13816
subst 13815 11323 5 11349 13817
subst 13793 13794 13787 13813 13818
spec 11356 13284 11357
subst 13786 13790 13787 13819 13820
subst 13786 13787 13653 13788 13821
= 13276 70
refl 536
law 13824
subst 13823 535 13293 13527 13825
subst 13783 13784 13653 13822 13826
refl 537
law 13828
subst 13782 536 13653 13827 13829
subst 13747 13748 13654 13781 13830
refl 538
law 13832
subst 13746 537 13654 13831 13833
subst 13651 13655 13286 13745 13834
refl 539
law 13836
subst 13650 538 13286 13835 13837
subst 13280 13632 13569 13649 13838
subst 13280 13569 13287 13631 13839
subst 13280 13287 541 13568 13840
gen 13841
gen 13842
gen 13843
mp 545 13274 13844
intro 13845
* 5661 5
* 7020 1
s 13848
= 13847 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
= 58 269
imp 13857 89
all 13858
spec 9431 193 1913
spec 336 1 1913
mp 336 13860 13861
imp 750 186
imp 9271 13863
spec 12927 17 12928
spec 13864 112 13865
+ 193 5
= 13867 17
spec 554 5 1913
+ 6 17
= 13870 1
+ 51 13
+ 168 5
= 1 13873
= 13873 1
+ 4185 5
= 13876 1
+ 51 18
= 13878 223
refl 12784
law 13880
subst 13879 8 13 11530 13881
+ 4185 1
+ 51 25
= 13883 13884
spec 13331 5 13332
spec 13885 1 13886
subst 13877 12784 13872 13882 13887
= 13873 13
spec 10692 51 10693
= 1 2097
= 2097 1
= 4213 193
add0 5
law 13894
refl 2134
law 13896
subst 13893 2133 5 13895 13897
addS 5 0
law 13899
subst 13892 2134 6 13898 13900
refl 1641
law 13902
subst 13891 1641 6 13901 13903
subst 2080 1641 11489 13890 13904
refl 7
law 13906
subst 13889 6 11489 13905 13907
subst 13875 13329 13872 13888 13908
subst 13874 7 13872 13909 13907
+ 223 5
spec 13331 1 13332
spec 13330 5 13912
= 13870 42
refl 13867
law 13915
subst 13914 193 223 2147 13916
subst 13871 13911 13872 13913 13917
subst 13871 13872 7 13910 13918
subst 13871 7 17 1913 13919
mp 13868 13869 13920
intro 13921
mp 556 13866 13922
mp 3166 13923 1913
mp 2297 13862 13924
* 5744 5
s 13197
= 13926 13927
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
* 5661 1
* 5660 5660
* 5660 13936
s 13937
= 13935 13938
imp 13939 89
all 13940
= 223 5660
imp 13942 89
all 13943
imp 13944 89
spec 484 513 1913
= 223 683
imp 13947 89
all 13948
imp 13949 89
imp 421 13950
imp 10855 13951
spec 428 168 1913
spec 13952 269 13953
mp 2335 13954 10886
mp 9478 13955 1913
mp 13945 13946 13956
* 5798 5
s 13182
= 13958 13959
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
* 676 17
* 676 5743
* 13967 13968
+ 13969 5
* 5744 13970
= 13971 13927
imp 13972 89
all 13973
imp 13974 89
* 256 5660
* 2781 13976
+ 13977 1
spec 13964 13978 1913
* 5661 13978
* 7020 13977
s 13981
= 13980 13982
spec 13973 13977 1913
= 13971 1
* 5661 13977
+ 13986 13935
* 5744 13969
+ 13988 13926
= 13989 1
+ 13986 13938
* 5743 5743
* 5743 13992
s 13993
+ 13988 13994
= 13995 1
* 631 13977
s 13997
+ 13986 13998
* 7616 13969
s 14000
+ 13988 14001
= 14002 1
+ 5661 631
* 14004 13977
s 14005
+ 5744 7616
* 14007 13969
s 14008
* 1 13969
s 14010
= 14009 14011
= 1 7072
= 7072 1
+ 256 168
* 14015 630
s 14016
+ 676 256
* 14018 637
s 14019
= 14020 1
+ 5660 631
s 14022
= 1 14007
+ 5744 1
+ 5743 1
s 14026
= 14025 14027
spec 11 5660 1913
spec 14028 631 14029
refl 14004
law 14031
subst 14024 14004 14023 14030 14032
= 14020 193
* 14018 1
+ 686 365
= 14035 14036
+ 678 5
* 14038 1
+ 10163 59
= 14039 14040
all 14041
spec 80 256 1913
spec 14042 168 14043
spec 14037 630 14044
refl 14017
law 14046
subst 14034 14016 14022 14045 14047
subst 14021 14023 14004 14033 14048
* 1 637
s 14050
= 7072 14051
+ 256 17
s 14053
= 1 14018
addS 256 17
law 14056
refl 14015
law 14058
subst 14055 14015 14054 14057 14059
+ 676 112
= 1 14061
refl 14053
law 14063
subst 14062 14053 127 1913 14064
subst 2841 127 14053 14065 2843
subst 11501 14054 14015 14060 14066
refl 7020
law 14068
subst 14052 676 14015 14067 14069
subst 14014 14017 14004 14049 14070
subst 14013 7020 14004 14071 14069
refl 14006
law 14073
subst 14012 14004 7020 14072 14074
+ 13986 13997
s 14076
+ 13988 14000
s 14078
= 14079 193
= 1 14008
* 14007 1
* 5744 1
* 7616 1
+ 14083 14084
= 14082 14085
+ 5798 5
* 14087 1
* 5798 1
+ 14089 59
= 14088 14090
all 14091
spec 80 5661 1913
spec 14092 631 14093
spec 14086 13977 14094
refl 14005
law 14096
subst 14081 14005 14076 14095 14097
refl 14077
law 14099
subst 14080 14076 14005 14098 14100
addS 13986 13997
law 14102
subst 14003 14077 14006 14101 14103
subst 14003 14006 13982 14075 14104
+ 13988 193
= 13995 14106
= 1 14000
= 14000 1
* 168 2781
* 630 13976
* 14110 14111
* 637 13968
* 1 14113
= 14114 13993
* 256 13967
= 1 14116
= 14116 1
* 168 5
* 256 14119
* 256 17
* 676 14121
= 14122 686
refl 14120
law 14124
subst 14123 14119 630 1913 14125
+ 13656 11950
+ 11974 14127
+ 5 14128
= 1 14122
= 14122 1
+ 5 11974
* 2424 14132
* 4125 11957
= 14134 1
+ 14132 14127
+ 11957 1
+ 17 13348
= 14137 14138
spec 11230 11974 11231
spec 14139 14127 14140
* 51 14132
* 112 14132
+ 14142 14143
* 51 11957
* 127 11957
+ 14145 14146
= 14147 1
+ 14132 14143
+ 11957 14146
= 14150 14137
= 14146 1
+ 11950 13656
+ 1 11975
= 13316 14154
spec 15 11950 1913
spec 14155 13656 14156
* 112 11974
+ 148 14158
* 127 11952
+ 146 14160
= 14161 1
+ 11950 14158
+ 11975 14160
= 14164 13316
= 14160 1
* 5 486
* 17 11945
= 14168 70
refl 14167
law 14170
subst 14169 486 11952 12346 14171
* 11950 17
* 11975 1
* 17 11821
= 14174 14175
spec 13384 112 13385
spec 14176 17 14177
* 148 17
* 146 112
= 14180 12441
refl 14179
law 14182
subst 14181 148 11950 12682 14183
= 1 14180
* 146 1
* 127 70
= 14186 14187
spec 12657 5 12658
spec 14188 17 14189
subst 14185 14179 14158 14190 14183
subst 14166 14179 14173 14184 14191
subst 14166 14173 14167 14178 14192
subst 14166 14167 13656 14172 14193
refl 14163
law 14195
subst 14165 14158 13656 14194 14196
+ 1 14160
= 14161 14198
refl 14159
law 14200
subst 14199 148 11950 12682 14201
subst 14162 14163 14153 14197 14202
* 127 25
+ 146 11821
= 14204 14205
* 269 8
+ 11823 11486
= 14207 14208
all 14209
spec 74 112 1913
spec 14210 5 14211
spec 14206 11974 14212
subst 14152 14159 14153 14203 14213
subst 14152 14153 14127 14157 14214
refl 14149
law 14216
subst 14151 14143 14127 14215 14217
+ 1 14146
= 14147 14219
= 14145 1
* 51 11974
+ 224 14222
+ 6572 12728
= 14224 1
+ 5 14222
+ 17 12728
= 14227 25
spec 56 11974 1913
refl 14226
law 14230
subst 14228 14222 11974 14229 14231
+ 1 12728
= 14224 14233
refl 14223
law 14235
subst 14234 224 5 12742 14236
subst 14225 14226 14132 14232 14237
spec 12749 11974 12755
subst 14221 14223 14132 14238 14239
refl 14144
law 14241
subst 14220 14142 14132 14240 14242
subst 14148 14149 14136 14218 14243
spec 12850 14132 12851
subst 14135 14144 14136 14244 14245
subst 14135 14136 14129 14141 14246
* 2424 14119
* 4125 14121
= 14249 12848
= 14121 1
* 4185 5
* 2424 17
= 14253 1
+ 224 69
+ 6572 486
= 14256 1
+ 5 69
+ 17 486
= 14259 25
refl 14258
law 14261
subst 14260 69 11974 13557 14262
= 14256 13681
refl 14255
law 14265
subst 14264 224 5 12742 14266
subst 14257 14258 14132 14263 14267
= 12829 12832
spec 11493 17 11494
spec 14269 5 14270
subst 14254 14255 14132 14268 14271
= 14121 13284
refl 14119
law 14274
subst 14273 168 4185 4224 14275
subst 14251 14252 14132 14272 14276
refl 14248
law 14278
subst 14250 14119 14132 14277 14279
* 1 14121
= 14122 14281
subst 14282 256 2424 2459 14125
subst 14131 14248 14133 14280 14283
subst 14131 14133 14129 14247 14284
subst 14130 14120 14129 14285 14125
+ 5 11950
* 4185 14287
+ 17 11975
* 2424 14289
= 14290 1
+ 11974 13656
+ 14287 14292
+ 11952 13755
+ 14289 14294
= 14295 1
+ 11950 14292
+ 5 14297
+ 11975 14294
+ 17 14299
= 14300 25
= 14299 1
+ 11974 14153
+ 11975 13755
+ 11952 14304
= 14305 13348
refl 14303
law 14307
subst 14306 14153 14127 14157 14308
+ 11975 13348
+ 11952 13316
= 14310 14311
+ 12084 8
+ 12084 1
+ 5 14314
= 14313 14315
all 14316
spec 34 11950 1913
spec 14317 11974 14318
spec 14312 13656 14319
subst 14302 14303 14128 14309 14320
refl 14298
law 14322
subst 14301 14297 14128 14321 14323
+ 14289 1
+ 17 13316
= 14325 14326
spec 11230 11950 11231
spec 14327 14292 14328
subst 14296 14298 14129 14324 14329
* 51 14287
* 17 14287
+ 14331 14332
* 51 14289
* 112 14289
+ 14334 14335
= 14336 1
+ 14287 14332
+ 14289 14335
= 14339 14325
= 14335 1
+ 69 13791
* 112 11975
+ 486 14343
= 14344 1
+ 11974 13791
+ 11952 14343
= 14347 13348
= 14343 1
* 11974 112
spec 13422 112 13423
* 486 127
= 14352 11813
refl 13801
law 14354
subst 14353 69 11974 13557 14355
= 1 14352
spec 13699 112 13700
subst 14357 13801 13791 14358 14355
subst 14349 13801 14350 14356 14359
subst 14349 14350 13656 14351 14360
refl 14346
law 14362
subst 14348 13791 13656 14361 14363
+ 1 14343
= 14344 14365
refl 14342
law 14367
subst 14366 69 11974 13557 14368
subst 14345 14346 14292 14364 14369
* 112 25
+ 486 430
= 14371 14372
spec 12171 5 12172
spec 14373 11950 14374
subst 14341 14342 14292 14370 14375
refl 14338
law 14377
subst 14340 14332 14292 14376 14378
+ 1 14335
= 14336 14380
= 14334 1
+ 224 13459
* 51 11975
+ 6572 14384
= 14385 1
+ 5 13459
+ 17 14384
= 14388 25
spec 56 11950 1913
refl 14387
law 14391
subst 14389 13459 11950 14390 14392
+ 1 14384
= 14385 14394
refl 14383
law 14396
subst 14395 224 5 12742 14397
subst 14386 14387 14287 14393 14398
spec 12749 11950 12755
subst 14382 14383 14287 14399 14400
refl 14333
law 14402
subst 14381 14331 14287 14401 14403
subst 14337 14338 14293 14379 14404
spec 14269 14287 14270
subst 14291 14333 14293 14405 14406
subst 14291 14293 14129 14330 14407
* 4185 2781
* 2424 13967
= 14410 12829
= 13967 1
* 2424 5
* 4125 17
= 14414 1
+ 224 148
+ 6572 146
= 14417 1
+ 5 148
+ 17 146
= 14420 25
refl 14419
law 14422
subst 14421 148 11950 12682 14423
+ 1 146
= 14417 14425
refl 14416
law 14427
subst 14426 224 5 12742 14428
subst 14418 14419 14287 14424 14429
spec 12850 5 12851
subst 14415 14416 14287 14430 14431
= 13967 13284
refl 2781
law 14434
subst 14433 256 2424 2459 14435
subst 14412 14413 14287 14432 14436
refl 14409
law 14438
subst 14411 2781 14287 14437 14439
* 1 13967
= 14116 14441
refl 14110
law 14443
subst 14442 168 4185 4224 14444
subst 14118 14409 14288 14440 14445
subst 14118 14288 14129 14408 14446
subst 14118 14129 14120 14286 14447
subst 14118 14120 5660 14126 14448
subst 14117 14110 5660 14449 14444
* 5743 1
= 14451 13993
= 1 14113
= 14113 1
* 630 256
* 14455 5660
* 637 676
* 14457 5743
* 1 5743
= 14458 14459
* 637 1
= 14461 14050
spec 66 630 1913
spec 14462 256 14463
refl 14456
law 14465
subst 14460 14455 5660 14464 14466
= 1 14458
* 14457 1
* 637 686
= 14469 14470
* 805 5
* 14472 1
* 805 59
= 14473 14474
all 14475
spec 86 630 1913
spec 14476 256 14477
spec 14471 5660 14478
subst 14468 14456 14111 14479 14466
subst 14454 14456 13936 14467 14480
refl 14111
law 14482
subst 14453 14111 13936 14481 14483
refl 13937
law 14485
subst 14452 13936 14111 14484 14486
subst 14115 5660 14110 14450 14487
* 13967 1
* 7616 14489
* 14116 14461
= 14490 14491
* 7635 59
* 805 1
* 683 14494
= 14493 14495
all 14496
* 5439 59
* 921 70
= 14498 14499
all 14500
all 14501
spec 492 168 1913
spec 14502 630 14503
spec 14497 2781 14504
spec 14492 13976 14505
subst 14109 14112 13937 14488 14506
refl 13997
law 14508
subst 14108 13997 13937 14507 14509
refl 13991
law 14511
subst 14107 13937 13997 14510 14512
subst 13996 13999 13982 14105 14513
+ 13988 1
= 13989 14515
refl 13987
law 14517
subst 14516 13935 13938 1913 14518
subst 13990 13991 13982 14514 14519
+ 13969 1
* 5744 14521
+ 13988 14083
= 14522 14523
* 5798 8
+ 13958 14089
= 14525 14526
all 14527
spec 74 5661 1913
spec 14528 13977 14529
spec 14524 1 14530
subst 13985 13987 13982 14520 14531
mp 13983 13984 14532
intro 14533
mp 13975 13979 14534
intro 14535
mp 13966 1913 14536
intro 14537
gen 14538
mp 13941 13957 14539
intro 14540
dne 14541
mp 13934 1913 14542
intro 14543
gen 14544
mp 13859 13925 14545
intro 14546
dne 14547
mp 13856 1913 14548
intro 14549
gen 14550
mp 218 1913 14551
intro 14552
dne 14553
intro 14554
intro 14555
intro 14556
intro 14557
gen 14558
gen 14559
gen 14560
gen 14561
mp 534 13846 14562
intro 14563
* 11945 69
= 14565 1
* 112 83
* 112 69
* 127 14568
= 14569 1
* 112 12273
* 146 148
= 1 14572
spec 14188 70 14189
refl 488
law 14575
subst 14573 488 14571 14574 14576
= 14569 11821
= 14568 1
* 17 148
= 1 14580
= 14580 1
= 14580 70
refl 12273
law 14584
subst 14583 70 13284 13408 14585
subst 14582 13789 13652 13810 14586
subst 14581 12273 13652 14587 14585
* 17 64
= 14158 1
* 1 69
= 14167 59
refl 14591
law 14593
subst 14592 69 11974 13557 14594
* 13284 5
spec 13400 5 13401
* 70 5
= 14179 13284
refl 14598
law 14600
subst 14599 70 13284 13408 14601
= 1 14179
spec 13383 5 13413
subst 14603 14598 14589 14604 14601
subst 14590 14598 14596 14602 14605
subst 14590 14596 14591 14597 14606
subst 14590 14591 13652 14595 14607
= 14568 430
refl 83
law 14610
subst 14609 59 64 13376 14611
subst 14579 14589 13652 14608 14612
subst 14579 13652 12273 14588 14613
refl 14567
law 14615
subst 14578 83 12273 14614 14616
subst 14570 14571 488 14577 14617
spec 12656 59 12659
subst 14566 14567 488 14618 14619
gen 14620
gen 14621
gen 14622
gen 14623
mp 493 14564 14624
intro 14625
spec 475 1 1913
mp 421 14627 1913
* 168 1
* 17 13281
s 14630
= 14629 14631
imp 14632 89
all 14633
imp 14634 89
s 59
* 6 14636
= 14637 479
spec 14633 14636 1913
s 64
* 193 14640
* 1 1
* 1 14642
s 14643
= 14641 14644
subst 4273 5 193 1913 4305
* 6 5
s 14647
* 2840 14648
= 14649 1
+ 14642 14643
+ 14642 14651
+ 14642 14652
+ 1 14653
+ 1 14654
+ 1 14655
+ 51 14656
+ 51 14657
* 193 193
* 193 14659
s 14660
* 6 6
* 6 14662
s 14663
= 1 14664
= 14664 1
+ 14657 51
+ 477 478
+ 477 14668
+ 477 14669
+ 5 14670
+ 5 14671
+ 5 14672
+ 51 14673
+ 14674 51
= 14675 1
+ 14656 51
+ 51 14677
+ 14673 51
+ 51 14679
= 14680 223
= 14679 1
+ 51 14655
+ 1 14683
spec 12785 14655 12787
+ 14655 51
+ 1 14686
+ 14672 51
+ 5 14688
= 14689 8
= 14688 1
+ 51 14654
+ 1 14692
spec 12785 14654 12787
+ 14654 51
+ 1 14695
+ 14671 51
+ 5 14697
= 14698 8
= 14697 1
+ 51 14653
+ 1 14701
spec 12785 14653 12787
+ 14653 51
+ 1 14704
+ 14670 51
+ 5 14706
= 14707 8
= 14706 1
+ 51 14652
+ 14642 14710
+ 477 223
+ 477 1
+ 51 14713
= 14712 14714
+ 13281 8
+ 13281 1
+ 5 14717
= 14716 14718
all 14719
spec 34 14642 1913
spec 14720 51 14721
spec 14715 14652 14722
+ 14652 51
+ 14642 14724
+ 14669 51
+ 477 14726
= 14727 14713
= 14726 1
+ 51 14651
+ 14642 14730
spec 14715 14651 14722
+ 14651 51
+ 14642 14733
+ 14668 51
+ 477 14735
= 14736 14713
= 14735 1
+ 51 14643
+ 14642 14739
spec 14715 14643 14722
+ 14643 51
+ 14642 14742
+ 478 51
+ 477 14744
= 14745 14713
+ 478 1
+ 1 478
= 14747 14748
spec 15 14643 1913
spec 14749 51 14750
refl 14743
law 14752
subst 14746 14742 14739 14751 14753
+ 14668 1
+ 477 14747
= 14755 14756
+ 13281 5
+ 14758 1
= 14759 14716
all 14760
spec 23 14642 1913
spec 14761 14643 14762
spec 14757 51 14763
subst 14738 14743 14740 14754 14764
subst 14738 14740 14730 14741 14765
refl 14734
law 14767
subst 14737 14733 14730 14766 14768
+ 14669 1
+ 477 14755
= 14770 14771
spec 14761 14651 14762
spec 14772 51 14773
subst 14729 14734 14731 14769 14774
subst 14729 14731 14710 14732 14775
refl 14725
law 14777
subst 14728 14724 14710 14776 14778
+ 14670 1
+ 477 14770
= 14780 14781
spec 14761 14652 14762
spec 14782 51 14783
subst 14709 14725 14711 14779 14784
subst 14709 14711 14701 14723 14785
refl 14705
law 14787
subst 14708 14704 14701 14786 14788
+ 14671 1
+ 5 14780
= 14790 14791
spec 22 14653 11273
spec 14792 51 14793
subst 14700 14705 14702 14789 14794
subst 14700 14702 14692 14703 14795
refl 14696
law 14797
subst 14699 14695 14692 14796 14798
+ 14672 1
+ 5 14790
= 14800 14801
spec 22 14654 11273
spec 14802 51 14803
subst 14691 14696 14693 14799 14804
subst 14691 14693 14683 14694 14805
refl 14687
law 14807
subst 14690 14686 14683 14806 14808
+ 14673 1
+ 5 14800
= 14810 14811
spec 22 14655 11273
spec 14812 51 14813
subst 14682 14687 14684 14809 14814
subst 14682 14684 14657 14685 14815
refl 14678
law 14817
subst 14681 14677 14657 14816 14818
+ 14674 1
+ 51 14810
= 14820 14821
spec 13331 14656 13332
spec 14822 51 14823
subst 14676 14678 14658 14819 14824
s 14657
= 1 14675
+ 14657 0
s 14828
+ 14674 0
s 14830
= 14831 193
add0 14657
law 14833
refl 14829
law 14835
subst 14832 14828 14657 14834 14836
addS 14657 0
law 14838
subst 14676 14829 14826 14837 14839
refl 14667
law 14841
subst 14827 14667 14826 14840 14842
= 14664 193
= 14663 1
+ 1 14642
+ 1 14846
+ 51 14847
* 223 14848
+ 5 477
+ 5 14850
+ 51 14851
* 11489 14852
= 14853 1
+ 1 14652
+ 14848 14855
+ 5 14669
+ 14852 14857
= 14858 1
+ 14847 14855
+ 51 14860
+ 14851 14857
+ 51 14862
= 14863 223
= 14862 1
+ 14846 14855
+ 1 14866
+ 14850 14857
+ 5 14868
= 14869 8
= 14868 1
+ 14642 14855
+ 1 14872
+ 477 14857
+ 5 14874
= 14875 8
+ 477 8
+ 5 14713
= 14877 14878
spec 14720 1 14721
spec 14879 14652 14880
refl 14873
law 14882
subst 14876 14872 14654 14881 14883
+ 14850 1
= 14885 14878
spec 22 14642 11273
spec 14886 14855 14887
subst 14871 14873 14655 14884 14888
refl 14867
law 14890
subst 14870 14866 14655 14889 14891
+ 14851 1
+ 5 14885
= 14893 14894
spec 22 14846 11273
spec 14895 14855 14896
subst 14865 14867 14656 14892 14897
refl 14861
law 14899
subst 14864 14860 14656 14898 14900
+ 14852 1
+ 51 14893
= 14902 14903
spec 13331 14847 13332
spec 14904 14855 14905
subst 14859 14861 14657 14901 14906
* 51 14848
* 1 14848
+ 14908 14909
* 51 14852
* 5 14852
+ 14911 14912
= 14913 1
+ 14848 14909
+ 14852 14912
= 14916 14902
= 14912 1
* 1 14847
+ 52 14919
* 5 14851
+ 11323 14921
= 14922 1
+ 1 14919
+ 5 14921
= 14925 8
= 14921 1
* 1 14846
+ 14642 14928
* 5 14850
+ 477 14930
= 14931 14713
* 5 8
+ 477 59
= 14933 14934
spec 73 1 11377
spec 14935 14642 14936
refl 14929
law 14938
subst 14932 14928 14651 14937 14939
spec 14935 14846 14936
subst 14927 14929 14652 14940 14941
refl 14924
law 14943
subst 14926 14919 14652 14942 14944
+ 1 14921
= 14922 14946
refl 14920
law 14948
subst 14947 52 1 11385 14949
subst 14923 14924 14855 14945 14950
spec 11392 14847 11393
subst 14918 14920 14855 14951 14952
refl 14915
law 14954
subst 14917 14909 14855 14953 14955
+ 1 14912
= 14913 14957
= 14911 1
* 51 14847
+ 13456 14960
* 51 14851
+ 13456 14962
= 14963 1
+ 51 14960
+ 51 14962
= 14966 223
= 14962 1
* 51 14846
+ 55 14969
* 51 14850
+ 224 14971
= 14972 1
+ 1 14969
+ 5 14971
= 14975 8
= 14971 1
* 51 14642
+ 55 14978
* 51 477
+ 224 14980
= 14981 1
+ 1 14978
+ 5 14980
= 14984 8
spec 56 14642 1913
refl 14983
law 14987
subst 14985 14978 14642 14986 14988
+ 1 14980
= 14981 14990
refl 14979
law 14992
subst 14991 55 1 11880 14993
subst 14982 14983 14846 14989 14994
spec 12753 1 12754
spec 12752 14642 14996
subst 14977 14979 14846 14995 14997
refl 14974
law 14999
subst 14976 14969 14846 14998 15000
+ 1 14971
= 14972 15002
refl 14970
law 15004
subst 15003 55 1 11880 15005
subst 14973 14974 14847 15001 15006
spec 12752 14846 14996
subst 14968 14970 14847 15007 15008
refl 14965
law 15010
subst 14967 14960 14847 15009 15011
+ 1 14962
= 14963 15013
refl 14961
law 15015
subst 15014 13456 51 13471 15016
subst 14964 14965 14848 15012 15017
spec 13478 14847 13479
subst 14959 14961 14848 15018 15019
refl 14910
law 15021
subst 14958 14908 14848 15020 15022
subst 14914 14915 14856 14956 15023
spec 11493 1 11494
spec 11492 14848 15025
subst 14854 14910 14856 15024 15026
subst 14854 14856 14657 14907 15027
* 223 14659
* 11489 14662
= 15030 11490
= 14662 1
* 223 223
* 11489 11489
= 15034 1
+ 223 14846
spec 13330 14846 13912
* 1 223
+ 13476 15038
* 51 11489
* 5 11489
+ 15040 15041
= 15042 1
+ 223 15038
+ 11489 15041
= 15045 13329
= 15041 1
+ 52 14642
+ 11323 477
+ 1 477
= 15049 15050
refl 15048
law 15052
subst 15051 52 1 11385 15053
spec 11392 1 11393
subst 15047 15048 14846 15054 15055
refl 15044
law 15057
subst 15046 15038 14846 15056 15058
+ 1 15041
= 15042 15060
= 15040 1
+ 13456 224
= 15063 1
+ 51 55
+ 51 224
= 15066 223
refl 15065
law 15068
subst 15067 55 1 11880 15069
+ 1 224
= 15063 15071
refl 13477
law 15073
subst 15072 13456 51 13471 15074
subst 15064 15065 223 15070 15075
spec 13478 1 13479
subst 15062 13477 223 15076 15077
refl 15039
law 15079
subst 15061 13476 223 15078 15080
subst 15043 15044 15036 15059 15081
spec 11492 223 15025
subst 15035 15039 15036 15082 15083
subst 15035 15036 14848 15037 15084
* 223 193
* 11489 6
= 15087 11490
refl 15086
law 15089
subst 15088 193 223 2147 15090
* 1 6
= 14662 15092
refl 14659
law 15094
subst 15093 193 223 2147 15095
subst 15032 15086 15033 15091 15096
subst 15032 15033 14848 15085 15097
refl 15029
law 15099
subst 15031 14659 14848 15098 15100
* 1 14662
= 14663 15102
refl 14660
law 15104
subst 15103 193 223 2147 15105
subst 14845 15029 14849 15101 15106
subst 14845 14849 14657 15028 15107
refl 14661
law 15109
subst 14844 14660 14657 15108 15110
subst 14666 14826 14667 14843 15111
subst 14666 14667 14658 14825 15112
subst 14665 14661 14658 15113 15110
+ 51 223
+ 51 14846
* 15115 15116
+ 51 11489
+ 51 14850
* 15118 15119
= 15120 1
+ 1 14855
+ 51 15122
+ 15116 15123
+ 5 14857
+ 51 15125
+ 15119 15126
= 15127 1
+ 14846 15123
+ 51 15129
+ 14850 15126
+ 51 15131
= 15132 223
= 15131 1
+ 14642 15123
+ 1 15135
+ 477 15126
+ 5 15137
= 15138 8
= 15137 1
+ 14642 15122
+ 51 15141
+ 477 15125
+ 51 15143
= 15144 223
= 15143 1
spec 14879 14855 14880
subst 15146 14873 14655 14884 15147
refl 15142
law 15149
subst 15145 15141 14655 15148 15150
spec 14715 15122 14722
subst 15140 15142 14683 15151 15152
refl 15136
law 15154
subst 15139 15135 14683 15153 15155
spec 14886 15123 14887
subst 15134 15136 14684 15156 15157
subst 15134 14684 14657 14685 15158
refl 15130
law 15160
subst 15133 15129 14657 15159 15161
+ 15119 1
+ 51 14885
= 15163 15164
spec 13331 14846 13332
spec 15165 15123 15166
subst 15128 15130 14658 15162 15167
* 51 15116
* 223 15116
+ 15169 15170
* 51 15119
* 11489 15119
+ 15172 15173
= 15174 1
+ 15116 15170
+ 15119 15173
= 15177 15163
= 15173 1
+ 1 14651
+ 15116 15180
+ 5 14668
+ 15119 15182
= 15183 1
+ 14846 15180
+ 51 15185
+ 14850 15182
+ 51 15187
= 15188 223
= 15187 1
+ 14642 15180
+ 1 15191
+ 477 15182
+ 5 15193
= 15194 8
spec 14879 14651 14880
refl 15192
law 15197
subst 15195 15191 14855 15196 15198
spec 14886 15180 14887
subst 15190 15192 15122 15199 15200
refl 15186
law 15202
subst 15189 15185 15122 15201 15203
spec 15165 15180 15166
subst 15184 15186 15123 15204 15205
* 1 15116
+ 15169 15207
* 5 15119
+ 15172 15209
= 15210 1
+ 15116 15207
+ 15119 15209
= 15213 15163
= 15209 1
+ 52 14928
+ 11323 14930
= 15217 1
+ 1 14928
+ 5 14930
= 15220 8
refl 15219
law 15222
subst 15221 14928 14651 14937 15223
+ 1 14930
= 15217 15225
refl 15216
law 15227
subst 15226 52 1 11385 15228
subst 15218 15219 15180 15224 15229
spec 11392 14846 11393
subst 15215 15216 15180 15230 15231
refl 15212
law 15233
subst 15214 15207 15180 15232 15234
+ 1 15209
= 15210 15236
= 15172 1
+ 13456 14969
+ 13456 14971
= 15240 1
+ 51 14969
+ 51 14971
= 15243 223
refl 15242
law 15245
subst 15244 14969 14846 14998 15246
= 15240 15002
refl 15239
law 15249
subst 15248 13456 51 13471 15250
subst 15241 15242 15116 15247 15251
spec 13478 14846 13479
subst 15238 15239 15116 15252 15253
refl 15208
law 15255
subst 15237 15169 15116 15254 15256
subst 15211 15212 15181 15235 15257
spec 11492 15116 15025
subst 15179 15208 15181 15258 15259
subst 15179 15181 15123 15206 15260
refl 15176
law 15262
subst 15178 15170 15123 15261 15263
+ 1 15173
= 15174 15265
refl 15171
law 15267
subst 15266 15169 15116 15254 15268
subst 15175 15176 15124 15264 15269
* 15118 1
+ 55 11490
= 15271 15272
spec 11493 223 11494
spec 15273 15116 15274
subst 15121 15171 15124 15270 15275
subst 15121 15124 14658 15168 15276
* 193 1
s 15278
* 15115 15279
* 15118 14648
= 15281 15271
= 14648 1
+ 14846 51
+ 14850 51
= 15285 1
+ 51 14642
+ 1 15287
spec 12785 14642 12787
+ 14642 51
+ 1 15290
+ 477 51
+ 5 15292
= 15293 8
= 14713 15050
spec 15 14642 1913
spec 15295 51 15296
refl 15291
law 15298
subst 15294 15290 15287 15297 15299
spec 14886 51 14887
subst 15286 15291 15288 15300 15301
subst 15286 15288 15116 15289 15302
s 14846
= 1 15285
+ 14846 0
s 15306
+ 14850 0
s 15308
= 15309 193
add0 14846
law 15311
refl 15307
law 15313
subst 15310 15306 14846 15312 15314
addS 14846 0
law 15316
subst 15286 15307 15304 15315 15317
refl 15284
law 15319
subst 15305 15284 15304 15318 15320
= 14648 193
= 14647 1
* 223 1
* 11489 5
= 15325 1
+ 55 14642
+ 224 477
= 15328 15050
refl 15327
law 15330
subst 15329 55 1 11880 15331
spec 11492 1 15025
subst 15326 15327 14846 15332 15333
= 14647 64
refl 15278
law 15336
subst 15335 193 223 2147 15337
subst 15323 15324 14846 15334 15338
refl 15279
law 15340
subst 15322 15278 14846 15339 15341
subst 15283 15304 15284 15321 15342
subst 15283 15284 15116 15303 15343
refl 15280
law 15345
subst 15282 15279 15116 15344 15346
* 1 14648
= 14649 15348
s 193
= 2840 1
+ 223 51
+ 11489 51
= 15353 1
+ 51 2109
+ 51 1641
= 15356 223
refl 15355
law 15358
subst 15357 2109 223 2129 15359
spec 13330 51 13912
subst 15354 15355 15115 15360 15361
s 223
= 1 15353
+ 223 0
s 15365
+ 11489 0
s 15367
= 15368 193
add0 223
law 15370
refl 15366
law 15372
subst 15369 15365 223 15371 15373
addS 223 0
law 15375
subst 15354 15366 15363 15374 15376
refl 15352
law 15378
subst 15364 15352 15363 15377 15379
= 2840 193
refl 15350
law 15382
subst 15381 193 223 2147 15383
subst 15351 15363 15352 15380 15384
subst 15351 15352 15115 15362 15385
* 15350 15279
refl 15387
law 15388
subst 15349 15350 15115 15386 15389
subst 14650 15280 15117 15347 15390
subst 14650 15117 14658 15277 15391
subst 14650 14658 14661 15114 15392
subst 14645 193 5 14646 15393
mp 14638 14639 15394
intro 15395
mp 14635 1913 15396
intro 15397
gen 15398
mp 196 14628 15399
intro 15400
dne 15401
intro 15402
gen 15403
mp 485 14626 15404
intro 15405
spec 198 1 1913
= 0 1
imp 15408 89
imp 421 15409
spec 189 0 1913
spec 15410 1 15411
mp 421 15412 1913
subst 2966 1 0 1913 2970
mp 15408 15413 15414
intro 15415
mp 192 15407 15416
intro 15417
gen 15418
mp 476 15406 15419
intro 15420
= 8 256
imp 15422 89
all 15423
imp 15424 89
imp 15425 460
imp 421 15426
all 15427
imp 15428 464
imp 15429 89
imp 15430 89
imp 421 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
imp 472 15436
all 15437
= 8 0
imp 15439 89
all 15440
imp 15441 89
imp 15442 460
imp 421 15443
all 15444
imp 15445 200
imp 15446 89
imp 15447 89
imp 421 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
ind 472
= 59 168
imp 15455 89
all 15456
imp 15457 89
imp 15442 15458
imp 421 15459
all 15460
imp 102 89
imp 15461 15462
imp 15463 89
imp 15464 89
imp 336 15465
imp 15466 89
spec 15451 193 1913
mp 336 1913 13861
= 223 0
imp 15470 89
all 15471
imp 15472 89
spec 181 0 1913
spec 2373 0 2980
mp 421 15475 1913
mp 15442 15476 1913
mp 15473 15474 15477
intro 15478
dne 15479
intro 15480
intro 15481
gen 15482
mp 15461 1913 15483
mp 102 15484 9955
intro 15485
mp 15464 15469 15486
intro 15487
mp 15467 15468 15488
intro 15489
mp 15453 15454 15490
= 8 676
imp 15492 89
all 15493
imp 15494 89
imp 15495 460
imp 421 15496
all 15497
imp 15498 2293
imp 15499 89
imp 15500 89
imp 421 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
* 5 168
= 223 15507
imp 15508 89
all 15509
imp 15510 89
* 17 256
= 59 15512
imp 15513 89
all 15514
imp 15515 89
imp 15425 15516
imp 421 15517
all 15518
= 113 15507
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
imp 15519 15524
imp 15525 89
imp 15526 89
imp 15511 15527
imp 15528 89
spec 15504 15092 1913
spec 428 1 1913
spec 427 6 15531
mp 421 15532 1913
mp 2331 15533 2340
mp 15511 1913 15534
= 1 168
imp 15536 89
= 70 112
imp 15538 89
all 15539
imp 15540 89
= 70 148
imp 15542 89
all 15543
imp 15544 89
imp 15541 15545
spec 441 1 1913
spec 440 5 15547
spec 15546 168 15548
imp 501 549
imp 421 15550
spec 15551 1 1913
mp 421 15552 1913
spec 443 17 13163
spec 209 168 13161
mp 15425 15555 1913
mp 15537 15556 1913
mp 364 15554 15557
mp 456 15553 15558
mp 460 15549 15559
mp 15516 1913 15560
intro 15561
= 64 15507
spec 15514 5 1913
= 13284 15512
subst 2966 1 168 1913 2970
* 1 256
= 365 15567
spec 66 168 1913
spec 15568 5 15569
subst 15565 168 1 15566 15570
mp 15563 15564 15571
intro 15572
mp 15516 1913 15573
intro 15574
mp 15537 15562 15575
intro 15576
dne 15577
intro 15578
intro 15579
gen 15580
mp 15519 1913 15581
= 8 15507
imp 15583 89
all 15584
imp 15585 89
spec 2231 1 2232
spec 2322 15092 15587
mp 121 15588 1913
spec 451 1 1913
spec 450 6 15590
mp 2331 15591 2340
mp 15586 15589 15592
mp 15523 15582 15593
intro 15594
mp 15526 15535 15595
intro 15596
mp 15529 15530 15597
intro 15598
intro 15599
mp 121 1913 1913
intro 15601
intro 15602
mp 465 1913 15603
intro 15604
dne 15605
mp 121 15600 15606
intro 15607
mp 463 1913 1913
intro 15609
intro 15610
mp 465 1913 15611
intro 15612
dne 15613
mp 463 15608 15614
intro 15615
mp 466 1913 1913
intro 15617
intro 15618
mp 468 1913 15619
intro 15620
dne 15621
mp 466 15616 15622
intro 15623
mp 468 1913 9249
intro 15625
dne 15626
mp 421 15624 15627
intro 15628
mp 469 15629 1913
mp 15506 1913 15630
intro 15631
gen 15632
mp 471 1913 15633
intro 15634
dne 15635
intro 15636
gen 15637
mp 15438 15491 15638
gen 15639
mp 474 15421 15640
intro 15641
+ 11326 1
= 15643 69
imp 15644 89
all 15645
imp 15646 89
= 25 11326
imp 15648 89
all 15649
imp 15650 89
= 113 12157
imp 15652 89
all 15653
imp 15654 89
+ 12157 1
= 15656 5
imp 15657 89
all 15658
imp 15659 89
imp 15660 121
imp 15655 15661
spec 2323 11323 2324
spec 15662 59 15663
= 5 11323
spec 3767 11323 3768
= 1 11326
refl 11323
law 15668
subst 15667 11323 5 11349 15669
mp 15665 15666 15670
mp 15651 15664 15671
= 15656 148
imp 15673 89
all 15674
imp 15675 89
imp 421 15676
imp 12971 15677
= 147 12168
imp 15679 89
all 15680
imp 15681 89
imp 108 15682
imp 2506 15683
all 15684
= 2220 112
imp 15686 89
all 15687
imp 15688 89
* 269 17
+ 15690 1
= 15691 148
imp 15692 89
all 15693
imp 15694 89
imp 108 15695
imp 15689 15696
all 15697
all 15698
spec 157 5 1913
spec 15699 5 15700
spec 15685 51 15701
spec 15678 1 15702
mp 9284 15703 9286
mp 421 15704 1913
mp 15647 15672 15705
intro 15706
gen 15707
gen 15708
mp 452 15642 15709
intro 15710
= 2102 1641
imp 15712 89
all 15713
imp 15714 89
= 4151 18
imp 15716 89
all 15717
imp 15718 89
imp 15719 2320
all 15720
spec 166 5 1913
spec 15721 1 15722
spec 164 51 15723
= 2102 168
imp 15725 89
all 15726
imp 15727 89
+ 2427 1
= 15729 256
imp 15730 89
all 15731
imp 15732 89
= 15729 5
imp 15734 89
all 15735
imp 15736 89
imp 1672 15737
imp 15733 15738
+ 2432 1
= 15740 17
imp 15741 89
all 15742
imp 15743 89
= 15740 5
imp 15745 89
all 15746
imp 15747 89
imp 108 15748
imp 15744 15749
all 15750
spec 125 1641 1913
spec 15751 6 15752
spec 15739 2109 15753
= 1641 6
imp 13892 15737
spec 110 1641 1913
spec 15756 6 15757
subst 15536 6 11489 13905 2085
subst 13892 11489 6 15759 13890
mp 15755 15758 15760
mp 15728 15754 15761
= 7 1641
imp 15763 89
all 15764
imp 15765 89
spec 2056 2109 2065
mp 173 15767 1913
= 193 2109
imp 2127 186
spec 110 193 1913
spec 15770 2109 15771
mp 15769 15772 2190
mp 15766 15768 15773
mp 2096 15762 15774
mp 15715 15724 15775
intro 15776
gen 15777
gen 15778
mp 445 15711 15779
intro 15780
= 11821 486
imp 15782 89
all 15783
imp 15784 89
* 112 64
= 15786 69
spec 15783 64 1913
* 127 11974
= 15789 1
* 430 5
* 12168 17
= 15792 13284
refl 15791
law 15794
subst 15793 430 17 1913 15795
= 1 15792
spec 12657 1 12658
spec 12203 5 15798
subst 15797 15791 15786 15799 15795
subst 15790 15791 69 15796 15800
mp 15787 15788 15801
intro 15802
mp 15785 1913 15803
intro 15804
gen 15805
mp 433 1913 15806
intro 15807
dne 15808
intro 15809
gen 15810
gen 15811
gen 15812
mp 442 15781 15813
intro 15814
+ 13456 1
= 15816 69
imp 15817 89
all 15818
imp 15819 89
= 223 13456
imp 15821 89
all 15822
imp 15823 89
= 15816 5
imp 15825 89
all 15826
imp 15827 89
imp 15828 421
imp 15824 15829
spec 2374 13456 2375
spec 15830 59 15831
= 51 13456
= 51 1
imp 15834 421
spec 110 51 1913
spec 15835 13456 15836
= 1 13456
refl 13456
law 15839
subst 15838 13456 51 13471 15840
mp 15833 15837 15841
mp 15824 15832 15842
= 15816 148
imp 15844 89
all 15845
imp 15846 89
imp 421 15847
imp 611 15848
= 10866 12168
imp 15850 89
all 15851
imp 15852 89
imp 108 15853
imp 497 15854
all 15855
spec 10881 5 10882
spec 15856 51 15857
spec 15849 1 15858
mp 417 15859 1913
mp 421 15860 1913
mp 15820 15843 15861
intro 15862
intro 15863
gen 15864
gen 15865
mp 429 15815 15866
intro 15867
imp 393 89
all 15869
= 9973 17
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 731 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
* 193 5
spec 377 15881 1913
spec 15880 17 15882
imp 739 89
all 15884
imp 15885 89
spec 15884 1 1913
imp 9980 739
* 514 1
+ 15889 5
= 15890 630
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
imp 8960 15895
imp 15896 89
imp 15897 9324
all 15898
= 386 637
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
imp 384 15904
imp 15905 89
= 637 395
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
imp 384 15911
imp 15912 89
imp 15906 15913
all 15914
all 15915
spec 406 112 1913
spec 15916 17 15917
spec 15899 5 15918
spec 15888 1 15919
mp 393 15920 1913
mp 402 15887 15921
intro 15922
mp 15886 1913 15923
intro 15924
gen 15925
mp 15870 15883 15926
intro 15927
dne 15928
gen 15929
gen 15930
gen 15931
mp 413 15868 15932
intro 15933
mp 392 1913 10107
intro 15935
dne 15936
mp 384 1913 15937
mp 390 1913 1913
intro 15939
intro 15940
mp 392 1913 15941
intro 15942
dne 15943
spec 273 1 1913
= 1 10120
subst 15946 386 127 1913 10128
subst 6156 386 395 10129 15947
mp 396 15945 15948
intro 15949
mp 275 1913 15950
intro 15951
gen 15952
mp 389 15944 15953
intro 15954
dne 15955
mp 399 15938 15956
intro 15957
intro 15958
gen 15959
gen 15960
gen 15961
gen 15962
mp 407 15934 15963
intro 15964
= 366 168
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 364 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
imp 376 15975
all 15976
= 7 168
imp 15978 89
all 15979
imp 15980 89
+ 14629 5
= 15982 0
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 15981 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
ind 376
+ 58 0
= 15994 0
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 336 15999
imp 16000 89
spec 15990 0 1913
* 193 0
+ 16003 0
= 16004 0
spec 15996 0 1913
* 6 0
+ 16007 0
= 16008 1
mul0 193
law 16010
add0 16003
law 16012
subst 16009 16003 0 16011 16013
mp 16005 16006 16014
intro 16015
mp 15998 15469 16016
intro 16017
mp 16001 16002 16018
intro 16019
mp 15992 15993 16020
+ 686 5
= 16022 256
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 12949 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
mp 370 1913 1913
intro 16033
intro 16034
mp 372 1913 16035
intro 16036
dne 16037
+ 10163 5
= 16039 676
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
imp 13040 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
= 6 256
imp 16050 89
+ 5935 1
= 16052 676
imp 16053 89
all 16054
imp 16055 89
+ 686 168
= 16057 256
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 16056 16062
imp 16063 89
spec 16047 6 1913
imp 2080 89
= 258 5
imp 16067 89
all 16068
imp 16069 89
imp 16066 16070
imp 1672 16071
spec 210 6 1913
spec 16072 256 16073
mp 9292 16074 1913
mp 16051 16075 1913
mp 16056 1913 16076
+ 365 6
= 16078 168
spec 16059 1 1913
+ 683 168
= 16081 1
s 366
s 10150
= 16084 193
refl 16083
law 16086
subst 16085 366 17 1913 16087
addS 365 5
law 16089
subst 16082 16083 168 16088 16090
mp 16079 16080 16091
intro 16092
mp 16061 16077 16093
intro 16094
mp 16064 16065 16095
intro 16096
mp 16049 1913 16097
intro 16098
+ 686 0
= 16100 256
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 10855 16105
imp 16106 89
spec 16047 0 1913
spec 336 112 1913
mp 10855 1913 16109
* 256 193
+ 16111 0
= 16112 168
spec 16102 193 1913
+ 10585 0
= 16115 1
+ 365 256
= 10430 1
+ 64 1
+ 64 168
= 16119 16120
= 1 676
subst 15536 6 256 1913 2085
refl 256
law 16124
subst 16122 256 6 16123 16125
+ 58 6
refl 16127
law 16128
subst 16121 6 256 16126 16129
subst 16118 16078 168 16091 16130
mulS 256 1
law 16132
add0 16111
law 16134
subst 16116 16111 16117 16133 16135
subst 16116 16117 168 16131 16136
mp 16113 16114 16137
intro 16138
mp 16104 16110 16139
intro 16140
mp 16107 16108 16141
intro 16142
mp 16049 1913 16143
intro 16144
mp 16051 16099 16145
intro 16146
dne 16147
mp 16049 1913 16148
intro 16149
gen 16150
mp 369 16038 16151
intro 16152
dne 16153
intro 16154
mp 372 1913 10321
intro 16156
dne 16157
mp 364 16155 16158
mp 16032 1913 16159
intro 16160
gen 16161
mp 375 1913 16162
intro 16163
dne 16164
intro 16165
gen 16166
mp 15977 16021 16167
gen 16168
mp 378 15965 16169
intro 16170
s 239
s 16172
= 16173 231
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 229 16178
imp 16179 89
= 16173 248
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
imp 246 16185
imp 16186 89
= 16173 271
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 268 16192
imp 16193 89
= 16173 286
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 284 16199
imp 16200 89
= 16173 304
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
imp 302 16206
imp 16207 89
imp 16201 16208
imp 16194 16209
imp 341 16210
all 16211
all 16212
all 16213
imp 16187 89
imp 16214 16215
imp 16216 89
imp 16217 89
imp 16187 16218
imp 16219 89
imp 16220 89
imp 16180 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
spec 358 16173 1913
s 13456
= 223 16228
imp 16229 89
all 16230
imp 16231 89
* 1 16228
+ 16233 0
= 16173 16234
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
imp 16232 16239
imp 16240 89
* 239 51
s 16242
= 240 16243
imp 16244 89
all 16245
imp 16246 89
* 1 16243
+ 16248 51
= 16173 16249
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 16247 16254
imp 16255 89
* 256 51
s 16257
= 169 16258
imp 16259 89
all 16260
imp 16261 89
* 1 16258
+ 16263 17
= 16173 16264
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
imp 16262 16269
imp 16270 89
* 257 51
s 16272
= 7 16273
imp 16274 89
all 16275
imp 16276 89
* 1 16273
+ 16278 5
= 16173 16279
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
imp 16277 16284
imp 16285 89
* 296 51
s 16287
= 295 16288
imp 16289 89
all 16290
imp 16291 89
* 1 16288
+ 16293 18
= 16173 16294
imp 16295 89
all 16296
imp 16297 89
imp 16298 89
imp 16292 16299
imp 16300 89
imp 16286 16301
imp 16271 16302
imp 341 16303
all 16304
all 16305
all 16306
imp 16256 89
imp 16307 16308
imp 16309 89
imp 16310 89
imp 16256 16311
imp 16312 89
imp 16313 89
imp 16241 16314
imp 16315 89
spec 16224 51 1913
+ 51 51
= 16318 16228
spec 16230 51 1913
= 1 16228
= 16228 1
= 1 16318
= 16318 1
+ 51 0
s 16325
= 16326 193
add0 51
law 16328
refl 16326
law 16330
subst 16327 16325 51 16329 16331
addS 51 0
law 16333
subst 16324 16326 239 16332 16334
refl 16318
law 16336
subst 16323 16318 239 16335 16337
= 16228 193
refl 16228
law 16340
subst 16339 13456 51 13471 16341
subst 16322 239 16318 16338 16342
subst 16321 16228 16318 16343 16341
mp 16319 16320 16344
intro 16345
mp 16232 1913 16346
* 239 16228
+ 16348 0
= 16173 16349
spec 16236 239 1913
= 16173 1
+ 51 16318
+ 51 16353
= 1 16349
= 16349 1
+ 16354 0
add0 16354
law 16358
= 16349 2131
= 16348 1
* 16318 16318
= 16362 1
+ 16318 16318
+ 16318 1
= 16365 15115
spec 13331 51 13332
spec 16366 16318 16367
* 51 16318
+ 16369 16369
= 16370 1
+ 16318 16369
= 16372 16365
= 16369 1
+ 13456 13456
= 16375 1
+ 51 13456
= 16377 223
refl 16377
law 16379
subst 16378 13456 51 13471 16380
+ 1 13456
= 16375 16382
refl 16375
law 16384
subst 16383 13456 51 13471 16385
subst 16376 16377 16318 16381 16386
spec 13478 51 13479
subst 16374 16375 16318 16387 16388
refl 16372
law 16390
subst 16373 16369 16318 16389 16391
+ 1 16369
= 16370 16393
refl 16370
law 16395
subst 16394 16369 16318 16389 16396
subst 16371 16372 16364 16392 16397
* 16318 1
+ 55 55
= 16399 16400
spec 11493 51 11494
spec 16401 16318 16402
subst 16363 16370 16364 16398 16403
subst 16363 16364 16354 16368 16404
* 16318 16228
= 16406 16399
refl 16406
law 16408
subst 16407 16228 16318 16343 16409
= 16348 16233
refl 16348
law 16412
subst 16411 239 16318 16338 16413
subst 16361 16406 16362 16410 16414
subst 16361 16362 16354 16405 16415
refl 16349
law 16417
subst 16360 16348 16354 16416 16418
subst 16356 16357 16354 16359 16419
subst 16355 16349 16354 16420 16418
+ 16353 51
= 16422 1
+ 16318 51
+ 51 16424
= 16425 223
spec 16366 51 16367
refl 16425
law 16428
subst 16426 16424 16353 16427 16429
+ 16353 1
+ 51 16365
= 16431 16432
spec 13331 16318 13332
spec 16433 51 16434
subst 16423 16425 16354 16430 16435
s 16353
= 1 16422
+ 16353 0
s 16439
= 16440 193
add0 16353
law 16442
refl 16440
law 16444
subst 16441 16439 16353 16443 16445
addS 16353 0
law 16447
subst 16423 16440 16437 16446 16448
refl 16422
law 16450
subst 16438 16422 16437 16449 16451
= 16173 193
= 16172 1
s 16318
= 1 16424
= 16424 1
+ 16318 0
s 16458
= 16459 193
add0 16318
law 16461
refl 16459
law 16463
subst 16460 16458 16318 16462 16464
addS 16318 0
law 16466
subst 16457 16459 16455 16465 16467
refl 16424
law 16469
subst 16456 16424 16455 16468 16470
= 16172 193
refl 16172
law 16473
subst 16472 239 16318 16338 16474
subst 16454 16455 16424 16471 16475
subst 16454 16424 16353 16427 16476
refl 16173
law 16478
subst 16453 16172 16353 16477 16479
subst 16352 16437 16422 16452 16480
subst 16352 16422 16354 16436 16481
subst 16352 16354 16349 16421 16482
mp 16350 16351 16483
intro 16484
mp 16238 16347 16485
intro 16486
mp 16241 1913 16487
+ 239 51
= 16489 16243
spec 16245 51 1913
= 16489 1
= 1 16243
= 16243 1
= 16243 193
= 16242 1
* 16318 51
= 16497 1
spec 16401 51 16402
subst 16498 16375 16318 16387 16499
= 16242 52
refl 16242
law 16502
subst 16501 239 16318 16338 16503
subst 16496 16497 16318 16500 16504
refl 16243
law 16506
subst 16495 16242 16318 16505 16507
subst 16494 16455 16424 16471 16508
subst 16494 16424 16353 16427 16509
subst 16493 16243 16353 16510 16507
= 16489 2109
refl 16489
law 16513
subst 16512 239 16318 16338 16514
subst 16492 16424 16353 16427 16515
subst 16492 16353 16243 16511 16516
mp 16490 16491 16517
intro 16518
mp 16247 1913 16519
* 51 16243
+ 16521 51
= 16173 16522
spec 16251 51 1913
= 1 16522
= 16522 1
= 16522 2109
= 16521 1
* 51 16353
= 16529 1
+ 13456 16369
= 16531 1
+ 51 16369
= 16533 223
refl 16533
law 16535
subst 16534 16369 16318 16389 16536
= 16531 16393
refl 16531
law 16539
subst 16538 13456 51 13471 16540
subst 16532 16533 16353 16537 16541
spec 13478 16318 13479
subst 16530 16531 16353 16542 16543
= 16521 55
refl 16521
law 16546
subst 16545 16243 16353 16510 16547
subst 16528 16529 16353 16544 16548
refl 16522
law 16550
subst 16527 16521 16353 16549 16551
subst 16526 16422 16354 16436 16552
subst 16525 16522 16354 16553 16551
subst 16352 16354 16522 16554 16482
mp 16523 16524 16555
intro 16556
mp 16253 16520 16557
intro 16558
mp 16256 1913 16559
= 258 256
imp 16561 89
all 16562
imp 16563 89
spec 181 168 1913
= 5738 51
imp 16566 89
all 16567
imp 16568 89
imp 421 5921
imp 16569 16570
spec 5934 51 5936
spec 16571 168 16572
mp 341 16573 1913
mp 2335 16574 10886
mp 16564 16565 16575
intro 16576
dne 16577
intro 16578
intro 16579
intro 16580
gen 16581
gen 16582
gen 16583
mp 16307 1913 16584
mp 16256 16585 16559
intro 16586
mp 16310 16560 16587
intro 16588
mp 16313 16488 16589
intro 16590
mp 16316 16317 16591
intro 16592
mp 16226 16227 16593
intro 16594
mp 360 16171 16595
intro 16596
imp 97 336
spec 175 0 1913
spec 16598 1 16599
mp 97 16600 4307
gen 16601
mp 337 16597 16602
intro 16603
imp 262 16210
all 16605
all 16606
all 16607
imp 16180 89
imp 16608 16609
imp 16610 89
imp 16611 89
imp 16187 16612
imp 16613 89
imp 16614 89
imp 16180 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
spec 330 16173 1913
imp 262 16303
all 16622
all 16623
all 16624
imp 16241 89
imp 16625 16626
imp 16627 89
imp 16628 89
imp 16256 16629
imp 16630 89
imp 16631 89
imp 16241 16632
imp 16633 89
spec 16618 51 1913
= 2 256
imp 16636 89
all 16637
imp 16638 89
= 5738 0
imp 16640 89
all 16641
imp 16642 89
imp 97 5921
imp 16643 16644
spec 5934 0 5936
spec 16645 168 16646
mp 262 16647 1913
spec 97 168 1913
mp 16639 16648 16649
mp 16564 16565 16650
intro 16651
dne 16652
intro 16653
intro 16654
intro 16655
gen 16656
gen 16657
gen 16658
mp 16625 1913 16659
mp 16241 16660 16487
intro 16661
mp 16628 16560 16662
intro 16663
mp 16631 16488 16664
intro 16665
mp 16634 16635 16666
intro 16667
mp 16620 16621 16668
intro 16669
mp 332 16604 16670
intro 16671
imp 2966 89
spec 209 5 13161
imp 464 456
spec 206 5 1913
spec 16675 1 16676
mp 200 16677 1913
mp 204 16674 16678
subst 2966 1 5 1913 2970
mp 104 3769 16680
mp 108 1913 16681
intro 16682
mp 16673 16679 16683
intro 16684
gen 16685
gen 16686
mp 222 16672 16687
intro 16688
spec 2063 1 2064
spec 12926 5 16690
spec 9689 1 9690
mp 108 16692 1913
mp 187 16693 1913
mp 186 16691 16694
mp 204 16695 1913
mp 1999 2000 16696
intro 16697
dne 16698
intro 16699
intro 16700
gen 16701
gen 16702
mp 215 16689 16703
intro 16704
mp 192 15407 1913
spec 1609 1 1913
+ 676 5
= 16708 1
= 1 133
refl 135
law 16711
subst 16710 135 17 1913 16712
subst 2556 17 135 16713 2848
= 16708 128
+ 51 2499
+ 112 193
+ 127 6
= 1 16718
= 16718 1
+ 127 11489
= 16721 1
+ 51 3102
= 16723 223
refl 4128
law 16725
subst 16724 113 2499 4255 16726
+ 127 223
+ 51 128
= 16728 16729
spec 11729 51 11730
spec 16730 1 16731
subst 16722 4128 16716 16727 16732
= 16718 128
refl 16717
law 16735
subst 16734 193 223 2147 16736
subst 16720 4127 16716 16733 16737
subst 16719 16717 16716 16738 16736
+ 2424 1
+ 4125 5
= 16741 1
+ 4125 1
= 16743 16729
spec 13331 112 13332
spec 16744 1 16745
subst 16742 4128 16716 16727 16746
= 16708 13
refl 780
law 16749
subst 16748 256 2424 2459 16750
subst 16709 16740 16716 16747 16751
subst 16709 16716 16717 16739 16752
subst 16715 193 5 14646 16753
subst 16709 135 17 16714 16754
mp 1589 16707 16755
intro 16756
mp 1611 1913 16757
intro 16758
gen 16759
mp 196 16706 16760
intro 16761
dne 16762
mp 1592 1913 16763
intro 16764
= 112 113
= 1 2435
refl 3806
law 16768
subst 16767 3806 17 3808 16769
subst 16766 0 1 15414 16770
subst 5304 25 5 1913 16771
mp 37 1913 16772
intro 16773
dne 16774
mp 1592 1913 16775
intro 16776
mp 192 16765 16777
intro 16778
dne 16779
mp 1592 1913 16780
intro 16781
gen 16782
mp 107 1913 16783
intro 16784
dne 16785
intro 16786
intro 16787
gen 16788
gen 16789
mp 211 16705 16790
intro 16791
imp 1532 1652
all 16793
imp 206 16794
all 16795
imp 97 89
imp 16797 15442
all 16798
ind 206
mp 97 1913 4307
intro 16801
dne 16802
intro 16803
gen 16804
mp 16799 16800 16805
imp 2293 501
spec 16807 1 1913
imp 750 8078
spec 175 17 1913
spec 16809 1 16810
mp 121 16811 1913
subst 1596 193 5 14646 16812
mp 1592 1913 16813
intro 16814
mp 464 16808 16815
mp 456 2157 16816
subst 15495 193 5 14646 16817
mp 2032 1913 16818
intro 16819
gen 16820
mp 196 16706 16821
intro 16822
dne 16823
mp 1652 1913 16824
intro 16825
spec 97 6 1913
subst 15425 0 1 15414 16827
mp 1652 1913 16828
intro 16829
mp 192 16826 16830
intro 16831
dne 16832
intro 16833
gen 16834
intro 16835
gen 16836
mp 16796 16806 16837
mp 207 16792 16838
intro 16839
= 193 0
imp 16841 89
= 6 193
imp 16843 89
all 16844
imp 16845 89
imp 16842 16846
imp 198 16847
all 16848
= 0 0
imp 16850 89
= 0 193
imp 16852 89
all 16853
imp 16854 89
imp 16851 16855
ind 198
refl 0
law 16858
mp 16850 1913 16859
intro 16860
dne 16861
intro 16862
mp 16856 16857 16863
= 193 193
spec 16844 1 1913
mp 16865 16866 2149
intro 16867
intro 16868
intro 16869
gen 16870
mp 16849 16864 16871
mp 199 16840 16872
intro 16873
mp 186 16691 1913
spec 110 1 1913
spec 109 5 16876
subst 4273 5 1 1913 4305
mp 2966 16877 16878
mp 204 16875 16879
mp 1999 2000 16880
intro 16881
intro 16882
gen 16883
gen 16884
mp 190 16874 16885
intro 16886
nz 1
law 16888
+ 5 193
= 16890 2133
+ 1 6
= 16892 2131
= 6 0
imp 16893 16894
+ 1 168
= 16896 13
= 168 5
imp 16897 16898
all 16899
spec 46 193 1913
spec 16900 0 16901
spec 16895 5 16902
+ 17 6
= 16904 1
= 1 3806
refl 2133
law 16907
subst 16906 2133 5 13895 16908
subst 13875 5 2133 16909 1913
+ 17 11489
= 16911 1
+ 17 223
= 16913 13884
spec 11572 51 11573
spec 16914 1 16915
subst 16912 12784 13872 13882 16916
= 16904 25
refl 16890
law 16919
subst 16918 193 223 2147 16920
subst 16905 12783 13872 16917 16921
subst 16905 13872 7 13910 16922
subst 16905 7 2133 16910 16923
mp 16891 16903 16924
mp 16841 16889 16925
mp 89 1913 16926
intro 16927
gen 16928
mp 179 1913 16929
intro 16930
dne 16931
intro 16932
gen 16933
mp 182 16887 16934
intro 16935
spec 2052 1 1913
= 3078 193
= 1 135
refl 25
law 16940
subst 16939 25 5 1913 16941
subst 4273 5 25 16942 4305
= 3078 1
+ 51 42
s 25
= 1 3079
= 3079 1
+ 42 51
+ 5 112
+ 16950 51
= 16951 1
+ 1 4185
spec 12785 17 12787
+ 1 2097
+ 5 2427
= 16956 8
refl 16955
law 16958
subst 16957 2097 4185 4210 16959
+ 16950 1
= 16961 11570
spec 22 17 11273
spec 16962 51 16963
subst 16952 16955 16953 16960 16964
subst 16952 16953 16945 16954 16965
s 42
= 1 16951
+ 42 0
s 16969
+ 16950 0
s 16971
= 16972 193
add0 42
law 16974
refl 16970
law 16976
subst 16973 16969 42 16975 16977
addS 42 0
law 16979
subst 16952 16970 16967 16978 16980
refl 16949
law 16982
subst 16968 16949 16967 16981 16983
= 3079 193
spec 4208 1 4209
refl 16946
law 16987
subst 16985 25 42 16986 16988
subst 16948 16967 16949 16984 16989
subst 16948 16949 16945 16966 16990
subst 16947 16946 16945 16991 16988
+ 2424 5
= 16993 1
+ 51 135
= 16995 223
refl 13884
law 16997
subst 16996 25 42 16986 16998
= 16740 4128
spec 13331 17 13332
spec 17000 1 17001
subst 16994 13884 16945 16999 17002
= 3078 13
refl 169
law 17005
subst 17004 168 4185 4224 17006
subst 16944 13883 16945 17003 17007
subst 16944 16945 16946 16992 17008
subst 16938 25 5 16943 17009
mp 170 16937 17010
intro 17011
mp 2054 1913 17012
intro 17013
gen 17014
mp 107 1913 17015
intro 17016
dne 17017
intro 17018
gen 17019
gen 17020
mp 176 16936 17021
intro 17022
+ 113 5
= 17024 18
= 4151 113
= 3102 112
imp 17026 17027
= 8794 8
= 8793 5
imp 17029 17030
all 17031
spec 40 113 1913
spec 17032 17 17033
spec 17028 5 17034
+ 3102 17
= 17036 1
+ 1 16950
+ 133 5
= 1 17039
= 17039 1
+ 4117 5
= 17042 1
+ 5 2499
spec 32 112 11588
+ 17 3102
= 17046 25
refl 11570
law 17048
subst 17047 113 2499 4255 17049
+ 4117 1
+ 17 128
= 17051 17052
spec 11230 112 11231
spec 17053 1 17054
subst 17043 11570 17044 17050 17055
subst 17043 17044 17038 17045 17056
= 17039 13
spec 2429 5 2430
refl 159
law 17060
subst 17058 135 16950 17059 17061
subst 17041 16961 17038 17057 17062
subst 17040 159 17038 17063 17061
+ 2499 5
+ 2463 17
= 17066 1
+ 1 135
+ 5 133
= 17069 8
refl 17068
law 17071
subst 17070 135 16950 17059 17072
= 2464 4131
spec 22 112 11273
spec 17074 5 17075
subst 17067 17068 17038 17073 17076
= 17036 42
refl 17024
law 17079
subst 17078 113 2499 4255 17080
subst 17037 17065 17038 17077 17081
subst 17037 17038 159 17064 17082
subst 17037 159 18 1913 17083
mp 17025 17035 17084
mp 114 4253 17085
intro 17086
mp 132 1913 17087
intro 17088
gen 17089
mp 162 1913 17090
intro 17091
dne 17092
intro 17093
gen 17094
gen 17095
gen 17096
mp 167 17023 17097
intro 17098
* 269 112
+ 17100 1
= 17101 146
imp 17102 89
all 17103
imp 17104 89
* 630 127
+ 17106 1
= 17107 17100
imp 17108 89
all 17109
imp 17110 89
+ 11950 11821
+ 17100 17112
= 17113 146
spec 17109 17112 1913
+ 11975 64
+ 17106 17116
= 17117 12441
= 1 11114
refl 593
law 17120
subst 17119 593 127 1913 17121
subst 5004 127 593 17122 5006
* 11114 5
+ 11975 17124
+ 17106 17125
* 11114 1
= 17126 17127
= 1 3102
refl 113
law 17130
subst 17129 113 17 1913 17131
subst 2556 17 113 17132 2848
= 17126 1
+ 11950 12084
+ 11154 17135
+ 64 17136
* 593 113
* 11114 3102
= 1 17139
= 17139 1
+ 5 269
* 17142 2499
+ 17 630
* 17144 2463
= 17145 1
+ 64 11950
+ 11154 12084
+ 17147 17148
+ 11974 11975
* 127 630
+ 11173 17151
+ 17150 17152
= 17153 1
+ 11950 17148
+ 64 17155
+ 11975 17152
+ 11974 17157
= 17158 11993
+ 11975 11200
+ 11173 13316
= 17160 17161
spec 14317 11154 14318
spec 17162 12084 17163
refl 17156
law 17165
subst 17159 17155 17136 17164 17166
+ 17150 1
+ 11974 13316
= 17168 17169
spec 12104 11950 12105
spec 17170 17148 17171
subst 17154 17156 17137 17167 17172
* 5 2499
* 269 2499
+ 17174 17175
* 17 2463
* 630 2463
+ 17177 17178
= 17179 1
+ 17147 17175
+ 17150 17178
= 17182 17168
= 17178 1
+ 11486 17100
+ 11794 17106
= 17186 1
+ 11154 17100
+ 11173 17106
= 17189 11200
spec 11801 112 11802
refl 17188
law 17192
subst 17190 17100 12084 17191 17193
+ 1 17106
= 17186 17195
refl 17185
law 17197
subst 17196 11486 11154 11803 17198
subst 17187 17188 17148 17194 17199
* 630 8
+ 11794 11800
= 17201 17202
* 637 8
* 637 5
+ 17205 14461
= 17204 17206
all 17207
spec 74 269 1913
spec 17208 1 17209
spec 17203 112 17210
subst 17184 17185 17148 17200 17211
refl 17181
law 17213
subst 17183 17175 17148 17212 17214
+ 1 17178
= 17179 17216
= 17177 1
+ 59 11950
+ 69 11975
= 17220 14154
refl 17219
law 17222
subst 17221 59 64 13376 17223
spec 11340 1 11341
spec 72 112 17225
subst 17218 17219 17147 17224 17226
refl 17176
law 17228
subst 17217 17174 17147 17227 17229
subst 17180 17181 17149 17215 17230
* 17144 1
+ 70 11800
= 17232 17233
* 135 1
+ 430 59
= 17235 17236
all 17237
spec 80 5 1913
spec 17238 269 17239
spec 17234 2499 17240
subst 17146 17176 17149 17231 17241
subst 17146 17149 17137 17173 17242
* 17142 113
* 17144 3102
= 17245 17232
refl 17244
law 17247
subst 17246 113 2499 4255 17248
* 1 3102
= 17139 17250
spec 11433 5 11434
refl 17138
law 17253
subst 17251 593 17142 17252 17254
subst 17141 17244 17143 17249 17255
subst 17141 17143 17137 17243 17256
subst 17140 17138 17137 17257 17254
+ 11154 11950
+ 64 17259
+ 12084 17260
+ 11173 11975
+ 11974 17262
+ 17151 17263
= 17264 1
+ 12084 17259
+ 64 17266
+ 17151 17262
+ 11974 17268
= 17269 11993
= 17268 1
+ 12084 11950
+ 11154 17272
+ 17151 11975
+ 11173 17274
= 17275 11200
+ 17151 1
+ 1 17151
= 17277 17278
spec 15 12084 1913
spec 17279 11950 17280
refl 17273
law 17282
subst 17276 17272 17135 17281 17283
+ 17151 11200
+ 11173 17277
= 17285 17286
* 269 637
+ 17288 8
+ 17288 1
+ 5 17290
= 17289 17291
all 17292
spec 34 12084 1913
spec 17293 11154 17294
spec 17287 11950 17295
subst 17271 17273 17136 17284 17296
refl 17267
law 17298
subst 17270 17266 17136 17297 17299
+ 17151 11993
+ 11974 17277
= 17301 17302
spec 17293 64 17294
spec 17303 17259 17304
subst 17265 17267 17137 17300 17305
* 593 1
+ 11950 17307
+ 12084 17308
+ 17151 17125
= 17310 17277
= 17125 1
+ 64 11154
+ 11950 17313
+ 11974 11173
+ 11975 17315
= 17316 1
+ 11950 11154
+ 64 17318
+ 11975 11173
+ 11974 17320
= 17321 11993
spec 14155 11154 14156
refl 17319
law 17324
subst 17322 17318 17259 17323 17325
+ 11975 11993
= 17327 17169
spec 14317 64 14318
spec 17328 11154 17329
subst 17317 17319 17260 17326 17330
= 17125 13316
= 17124 1
* 17142 1
* 17144 5
= 17335 1
+ 59 11486
+ 69 11794
= 17338 1
+ 64 11486
+ 11974 11794
= 17341 11993
refl 17340
law 17343
subst 17342 11486 11154 11803 17344
= 17338 11807
refl 17337
law 17347
subst 17346 59 64 13376 17348
subst 17339 17340 17313 17345 17349
spec 17234 1 17240
subst 17336 17337 17313 17350 17351
= 17124 64
refl 17307
law 17354
subst 17353 593 17142 17252 17355
subst 17333 17334 17313 17352 17356
refl 17308
law 17358
subst 17332 17307 17313 17357 17359
subst 17312 17314 17260 17331 17360
refl 17309
law 17362
subst 17311 17308 17260 17361 17363
+ 1 17125
= 17126 17365
+ 17100 17308
refl 17367
law 17368
subst 17366 17100 12084 17191 17369
subst 17134 17309 17261 17364 17370
subst 17134 17261 17137 17306 17371
subst 17134 17137 17138 17258 17372
subst 17128 113 17 17133 17373
subst 17118 593 127 17123 17374
mp 17114 17115 17375
intro 17376
mp 17111 1913 17377
intro 17378
gen 17379
mp 116 1913 17380
intro 17381
dne 17382
mp 17105 1913 17383
intro 17384
gen 17385
mp 131 1913 17386
intro 17387
dne 17388
intro 17389
intro 17390
gen 17391
gen 17392
gen 17393
gen 17394
mp 158 17099 17395
intro 17396
+ 3047 1
= 17398 133
imp 17399 89
all 17400
imp 17401 89
+ 1487 1
= 17403 3047
imp 17404 89
all 17405
imp 17406 89
+ 3047 8
= 17408 133
spec 17405 8 1913
+ 1487 18
= 17411 2499
+ 11114 1
= 17411 17413
= 17411 1
+ 5 4122
+ 1 17416
+ 593 113
+ 11114 3102
= 1 17419
= 17419 1
+ 17142 2499
+ 17144 2463
= 17423 1
+ 1 4122
+ 5 17425
spec 32 4122 11588
+ 269 2499
+ 5 17428
+ 630 2463
+ 17 17430
= 17431 25
= 17430 1
+ 1 3047
+ 5 1487
= 17435 8
spec 11433 112 11434
refl 17434
law 17438
subst 17436 3047 4122 17437 17439
+ 637 8
+ 5 8858
= 17441 17442
all 17443
spec 34 269 1913
spec 17444 1 17445
spec 4200 112 17446
subst 17433 17434 17425 17440 17447
refl 17429
law 17449
subst 17432 17428 17425 17448 17450
+ 17144 1
+ 17 3262
= 17452 17453
spec 11230 269 11231
spec 17454 2499 17455
subst 17424 17429 17426 17451 17456
subst 17424 17426 17417 17427 17457
+ 17142 113
+ 17144 3102
= 17460 17452
refl 17459
law 17462
subst 17461 113 2499 4255 17463
+ 1 3102
= 17419 17465
refl 17418
law 17467
subst 17466 593 17142 17252 17468
subst 17421 17459 17422 17464 17469
subst 17421 17422 17417 17458 17470
subst 17420 17418 17417 17471 17468
+ 4122 13
+ 127 630
+ 17474 8112
= 17475 1
+ 1 17142
+ 112 17477
+ 5 17144
+ 127 17479
= 17480 1
+ 112 17142
+ 1 17482
+ 127 17144
+ 5 17484
= 17485 8
+ 127 25
= 17487 17052
spec 11729 5 11730
spec 17488 269 17489
refl 17483
law 17491
subst 17486 17482 17416 17490 17492
spec 4132 17142 11737
subst 17481 17483 17417 17493 17494
+ 269 13
+ 112 17496
+ 630 8112
+ 127 17498
= 17499 128
= 17498 1
+ 1 593
+ 5 11114
= 17503 8
refl 17502
law 17505
subst 17504 593 17142 17252 17506
spec 4200 5 17446
subst 17501 17502 17477 17507 17508
refl 17497
law 17510
subst 17500 17496 17477 17509 17511
+ 17474 1
+ 127 3262
= 17513 17514
+ 593 1
= 17516 11726
all 17517
spec 23 112 1913
spec 17518 269 17519
spec 17515 13 17520
subst 17476 17497 17478 17512 17521
subst 17476 17478 17417 17495 17522
+ 4122 8
+ 17474 18
= 17525 17513
refl 17524
law 17527
subst 17526 8 13 11530 17528
+ 1 18
= 17411 17530
refl 17408
law 17532
subst 17531 3047 4122 17437 17533
subst 17415 17524 17473 17529 17534
subst 17415 17473 17417 17523 17535
subst 17415 17417 17418 17472 17536
subst 17414 113 17 17133 17537
subst 17412 593 127 17123 17538
mp 17409 17410 17539
intro 17540
mp 17407 1913 17541
intro 17542
gen 17543
mp 116 1913 17544
intro 17545
dne 17546
mp 17402 1913 17547
intro 17548
gen 17549
mp 131 1913 17550
intro 17551
dne 17552
intro 17553
intro 17554
gen 17555
gen 17556
gen 17557
gen 17558
mp 145 17397 17559
intro 17560
= 4130 17
spec 15687 8 1913
+ 269 18
= 17564 1
= 17564 13
= 1 8793
subst 17567 3102 112 1913 8919
subst 5009 112 3102 17568 5247
+ 1 2463
+ 8793 5
= 1 17571
= 17571 1
+ 2473 5
= 17574 1
+ 5 2428
spec 32 127 11588
+ 17 593
= 17578 25
spec 4142 1 4143
refl 4131
law 17581
subst 17579 128 2428 17580 17582
+ 17 2220
= 2478 17584
spec 11230 127 11231
spec 17585 1 17586
subst 17575 4131 17576 17583 17587
subst 17575 17576 17570 17577 17588
= 17571 13
spec 4142 5 4143
refl 4151
law 17592
subst 17590 3102 2463 17591 17593
subst 17573 2464 17570 17589 17594
subst 17572 4151 17570 17595 17593
+ 127 13
+ 269 8112
= 17598 1
+ 5 8793
= 17600 8
refl 17465
law 17602
subst 17601 3102 2463 17591 17603
spec 4201 1 4202
spec 11728 5 17605
subst 17599 17465 17570 17604 17606
= 17564 2220
refl 4130
law 17609
subst 17608 8 13 11530 17610
subst 17565 17597 17570 17607 17611
subst 17565 17570 4151 17596 17612
subst 17566 3102 112 17569 17613
subst 17565 113 17 17133 17614
mp 17562 17563 17615
intro 17616
mp 15689 1913 17617
intro 17618
gen 17619
mp 116 1913 17620
intro 17621
dne 17622
mp 2320 1913 17623
intro 17624
gen 17625
mp 116 1913 17626
intro 17627
dne 17628
intro 17629
intro 17630
gen 17631
gen 17632
gen 17633
mp 126 17561 17634
intro 17635
= 2133 1
spec 106 0 1913
= 3806 1
subst 17639 5 1 1913 13895
mp 17637 17638 17640
intro 17641
intro 17642
gen 17643
gen 17644
mp 111 17636 17645
intro 17646
spec 100 51 1913
mp 2121 17648 2151
intro 17649
gen 17650
mp 103 17647 17651
intro 17652
spec 95 1 1913
spec 3 1 1913
mp 3 17654 17655
intro 17656
gen 17657
mp 98 17653 17658
intro 17659
= 2131 1
spec 90 0 1913
mp 17661 17662 2137
intro 17663
gen 17664
mp 93 17660 17665
intro 17666
* 69 193
* 5 193
* 17 17669
= 17668 17670
imp 84 17671
all 17672
* 59 0
* 1 0
* 5 17675
= 17674 17676
ind 84
* 69 0
= 17679 1
* 5 0
* 17 0
= 17682 70
= 1 17681
mul0 1
law 17685
refl 17675
law 17687
subst 17684 17675 0 17686 17688
refl 17681
law 17690
subst 17683 0 17675 17689 17691
= 1 17682
mul0 5
law 17694
subst 17693 17681 0 17695 17691
subst 15408 17681 17676 17692 17696
mul0 59
law 17698
subst 17680 0 17676 17697 17699
mp 17677 17678 17700
* 486 6
= 17702 1
+ 82 69
* 486 5
+ 17705 486
= 17706 1
+ 83 69
+ 14568 486
= 17709 1
+ 59 5
* 17 17711
+ 69 17
* 112 17713
= 17714 430
* 17 6
= 1 17716
mulS 5 1
law 17718
refl 17669
law 17720
subst 17717 17669 17711 17719 17721
refl 17712
law 17723
subst 17715 17711 17669 17722 17724
= 1 17714
+ 69 1
* 112 17727
+ 14568 430
= 17728 17729
spec 12171 59 12172
spec 17730 5 17731
subst 17726 17712 17708 17732 17724
subst 17710 17712 17670 17725 17733
= 17706 13681
refl 17704
law 17736
subst 17735 82 83 1913 17737
subst 17707 17708 17670 17734 17738
mulS 69 1
law 17740
subst 17703 17704 17670 17739 17741
intro 17742
gen 17743
mp 17673 17701 17744
gen 17745
gen 17746
mp 87 17667 17747
intro 17748
* 5002 5
= 17750 1
* 1 18
* 5 5002
= 17753 1
+ 13284 64
+ 11950 11974
= 17756 1
+ 70 64
+ 148 11974
+ 148 1
= 17759 17760
spec 66 1 1913
spec 65 5 17762
refl 17758
law 17764
subst 17761 64 59 17763 17765
+ 1 11974
= 17756 17767
spec 65 17 17762
refl 17755
law 17770
subst 17768 13284 70 17769 17771
subst 17757 17758 77 17766 17772
* 5 113
+ 11950 59
= 17774 17775
spec 73 17 11377
spec 17776 5 17777
subst 17754 17755 77 17773 17778
* 5002 1
* 1 5002
= 17780 17781
spec 66 18 1913
spec 17782 1 17783
subst 17751 17752 77 17779 17784
gen 17785
gen 17786
gen 17787
mp 81 17749 17788
intro 17789
* 17 16890
* 17 193
+ 69 17792
= 17791 17793
imp 72 17794
all 17795
* 5 2131
+ 59 17681
= 17797 17798
ind 72
* 17 2133
= 17801 1
= 69 1
+ 59 0
+ 69 0
= 17805 17727
refl 17804
law 17807
subst 17806 0 17681 17696 17808
= 1 17805
add0 59
law 17811
subst 17810 17804 59 17812 17808
subst 17803 17804 17798 17809 17813
= 17801 70
refl 17797
law 17816
subst 17815 2131 1 2137 17817
subst 17802 59 17798 17814 17818
mp 17799 17800 17819
* 112 16904
= 17821 1
* 17 9
* 112 294
= 17824 1
+ 68 17
* 112 18
+ 17827 112
= 17828 1
+ 71 17
+ 486 148
+ 17831 112
= 17832 1
+ 70 17
+ 69 17834
+ 148 112
+ 486 17836
+ 486 1
= 17837 17838
* 112 6
= 1 17840
mulS 17 1
law 17842
refl 17792
law 17844
subst 17841 17792 17834 17843 17845
refl 17835
law 17847
subst 17839 17834 17792 17846 17848
+ 17831 1
+ 486 17760
= 17850 17851
+ 11945 5
+ 17853 1
+ 11945 8
= 17854 17855
all 17856
spec 23 69 1913
spec 17857 70 17858
spec 17852 17 17859
subst 17833 17835 17793 17849 17860
= 17828 2499
refl 17826
law 17863
subst 17862 68 71 1913 17864
subst 17829 17830 17793 17861 17865
mulS 17 8
law 17867
subst 17825 17826 17793 17866 17868
= 17821 430
addS 5 1
law 17871
refl 17791
law 17873
subst 17870 16890 9 17872 17874
subst 17822 17823 17793 17869 17875
intro 17876
gen 17877
mp 17796 17820 17878
gen 17879
gen 17880
mp 75 17790 17881
intro 17882
= 17669 15881
imp 65 17884
all 17885
= 17675 48
ind 65
= 17681 1
* 0 5
= 1 17890
spec 49 1 1913
refl 48
law 17893
subst 17891 48 0 17892 17894
subst 17889 0 48 17895 17686
mp 17887 17888 17896
= 17716 1
= 17713 1
+ 64 5
* 6 17
= 1 17901
spec 62 1 1913
spec 61 5 17903
refl 15881
law 17905
subst 17902 15881 17900 17904 17906
= 17713 42
refl 17711
law 17909
subst 17908 59 64 1913 17910
subst 17899 17900 15881 17907 17911
subst 17898 17711 15881 17912 17719
intro 17913
gen 17914
mp 17886 17897 17915
gen 17916
mp 67 17883 17917
intro 17918
* 6 193
+ 17669 193
= 17920 17921
imp 61 17922
all 17923
+ 17675 0
= 16003 17925
ind 61
= 16007 1
+ 17681 0
= 1 17929
add0 17675
law 17931
refl 17925
law 17933
subst 17930 17925 17675 17932 17934
subst 15408 17675 17925 17935 17689
subst 17928 0 17925 17936 16011
mp 17926 17927 17937
* 168 6
= 17939 1
+ 14119 168
= 17941 1
+ 60 6
+ 69 5
+ 17944 168
= 17945 1
+ 60 5
s 17947
+ 17944 17
s 17949
= 17950 1
+ 17711 1
s 17952
+ 17713 5
s 17954
= 17955 1
+ 17711 193
+ 17713 6
= 17958 16892
refl 17957
law 17960
subst 17959 17711 17669 17722 17961
= 1 17958
addS 17711 1
law 17964
subst 17963 17957 17953 17965 17961
subst 17956 17957 17921 17962 17966
= 17950 193
+ 17944 1
+ 17727 5
= 17969 17970
+ 576 1
+ 17838 5
= 17972 17973
all 17974
spec 29 59 1913
spec 17975 1 17976
spec 17971 5 17977
refl 17948
law 17979
subst 17968 17947 17952 17978 17980
subst 17951 17953 17921 17967 17981
addS 60 5
law 17983
subst 17946 17948 17921 17982 17984
= 17941 16896
subst 17986 58 60 1913 16129
subst 17942 17943 17921 17985 17987
mulS 6 1
law 17989
subst 17940 16127 17921 17988 17990
intro 17991
gen 17992
mp 17924 17938 17993
gen 17994
mp 63 17919 17995
intro 17996
* 51 193
= 17998 193
imp 56 17999
all 18000
* 51 0
= 18002 0
ind 56
mul0 51
law 18005
mp 18003 18004 18006
* 51 6
= 18008 1
+ 55 51
+ 224 51
= 18011 1
+ 55 0
s 18013
+ 224 0
s 18015
= 18016 1
s 55
= 225 193
refl 18018
law 18020
subst 18019 55 1 1913 18021
= 18016 193
add0 55
law 18024
refl 18014
law 18026
subst 18023 18013 55 18025 18027
subst 18017 18018 193 18022 18028
addS 55 0
law 18030
subst 18012 18014 193 18029 18031
mulS 51 1
law 18033
subst 18009 18010 193 18032 18034
intro 18035
gen 18036
mp 18001 18007 18037
mp 57 17997 18038
intro 18039
= 11323 1
+ 17675 1
+ 17681 5
= 18043 1
= 18043 13
refl 18042
law 18046
subst 18045 17675 0 17686 18047
subst 18044 2 1 17655 18048
mulS 1 0
law 18050
subst 18041 18042 1 18049 18051
gen 18052
mp 54 18040 18053
intro 18054
* 0 193
= 18056 0
imp 49 18057
all 18058
* 0 0
= 18060 0
ind 49
mul0 0
law 18063
mp 18061 18062 18064
* 0 6
= 18066 1
+ 48 0
+ 17890 0
= 18069 1
add0 48
law 18071
subst 18070 48 0 1913 18072
mulS 0 1
law 18074
subst 18067 18068 0 18073 18075
intro 18076
gen 18077
mp 18059 18065 18078
mp 50 18055 18079
intro 18080
= 113 25
imp 18082 4802
= 128 8
= 127 5
imp 18084 18085
all 18086
spec 40 17 1913
spec 18087 5 18088
spec 18083 1 18089
= 135 1
= 16950 1
spec 14 5 2128
subst 18092 13 8 18093 1913
subst 18091 42 8 18094 16986
mp 36 18090 18095
intro 18096
gen 18097
gen 18098
gen 18099
mp 47 18081 18100
intro 18101
+ 17 193
= 18103 16890
imp 18104 37
imp 38 18105
all 18106
= 2133 2131
imp 18108 104
ind 38
subst 17639 2131 1 2137 1913
subst 3766 2133 1 18111 16909
intro 18112
mp 18109 18110 18113
= 16946 9
inj 25 8
law 18116
+ 112 6
= 18118 1
subst 18119 16890 9 17872 1913
= 1 18118
addS 17 1
law 18122
refl 18103
law 18124
subst 18121 18103 16946 18123 18125
subst 16948 18103 9 18120 18126
mp 18115 18117 18127
mp 36 1913 18128
intro 18129
intro 18130
gen 18131
mp 18107 18114 18132
gen 18133
gen 18134
mp 41 18102 18135
intro 18136
+ 112 18
= 18138 1
+ 5002 5
= 18140 1
+ 8112 1
+ 17 112
+ 18143 1
= 18144 12020
spec 11230 17 11231
spec 18145 1 18146
= 18140 13
spec 4208 5 4209
refl 19
law 18150
subst 18148 18 8112 18149 18151
subst 18141 18142 31 18147 18152
= 1 18140
+ 5002 1
= 18155 12019
spec 4153 5 4154
spec 18156 1 18157
subst 18154 19 20 18158 18151
subst 18139 19 31 18153 18159
gen 18160
gen 18161
gen 18162
mp 35 18137 18163
intro 18164
+ 17 13
+ 135 17
= 1 18167
spec 4153 1 4154
spec 11229 5 18169
refl 26
law 18171
subst 18168 26 18166 18170 18172
= 18138 113
refl 20
law 18175
subst 18174 8 13 11530 18176
subst 18139 18166 26 18173 18177
subst 18141 20 26 18178 18158
gen 18179
gen 18180
gen 18181
mp 30 18165 18182
intro 18183
+ 18 193
+ 17 16890
= 18185 18186
imp 21 18187
all 18188
+ 8 0
+ 5 2131
= 18190 18191
ind 21
+ 18 0
= 18194 1
= 18 25
= 1 2133
refl 2131
law 18198
subst 18197 2131 1 2137 18199
subst 18196 1 2131 18200 5319
add0 8
law 18202
subst 18195 8 18191 18201 18203
mp 18192 18193 18204
+ 5002 6
= 18206 1
s 19
s 18140
= 18209 1
s 20
s 18138
= 18212 1
+ 17 9
+ 112 294
= 18215 113
= 1 16904
subst 18217 16890 9 17872 16920
refl 18214
law 18219
subst 18216 9 16890 18218 18220
= 1 18215
addS 17 8
law 18223
subst 18222 18214 18211 18224 18220
subst 18213 18214 18186 18221 18225
= 18209 193
refl 18208
law 18228
subst 18227 19 20 1913 18229
subst 18210 18211 18186 18226 18230
addS 18 1
law 18232
subst 18207 18208 18186 18231 18233
intro 18234
gen 18235
mp 18189 18205 18236
gen 18237
gen 18238
mp 24 18184 18239
intro 18240
= 16890 13867
imp 14 18242
all 18243
= 2131 2
ind 14
+ 0 5
= 1 18247
refl 2
law 18249
subst 18248 2 1 17655 18250
subst 17637 1 2 18251 2137
mp 18245 18246 18252
= 294 1
s 13
= 1 13870
spec 11 1 1913
spec 10 5 18257
subst 18256 13867 18255 18258 13916
= 294 193
refl 9
law 18261
subst 18260 8 13 1913 18262
subst 18254 18255 13867 18259 18263
subst 16905 9 13867 18264 17872
intro 18265
gen 18266
mp 18244 18253 18267
gen 18268
mp 16 18241 18269
intro 18270
+ 6 193
s 16890
= 18272 18273
imp 10 18274
all 18275
+ 193 0
= 18277 2132
ind 10
+ 6 0
= 18280 1
subst 16843 1 2131 18200 2149
add0 193
law 18283
subst 18281 193 2132 18282 18284
mp 18278 18279 18285
+ 168 6
= 18287 1
s 7
s 13873
= 18290 1
s 9
s 294
= 18293 193
refl 18292
law 18295
subst 18294 9 16890 18218 18296
= 18290 193
refl 18289
law 18299
subst 18298 7 9 1913 18300
subst 18291 18292 18273 18297 18301
addS 6 1
law 18303
subst 18288 18289 18273 18302 18304
intro 18305
gen 18306
mp 18276 18286 18307
gen 18308
mp 12 18271 18309
intro 18310
+ 0 193
= 18312 193
imp 3 18313
all 18314
+ 0 0
= 18316 0
ind 3
add0 0
law 18319
mp 18317 18318 18320
+ 0 6
= 18322 1
s 2
s 18247
= 18325 193
refl 18324
law 18327
subst 18326 2 1 1913 18328
addS 0 1
law 18330
subst 18323 18324 193 18329 18331
intro 18332
gen 18333
mp 18315 18321 18334
mp 4 18311 18335"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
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
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 8 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False))) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = (Nat.succ n0)) → False)) → False) → (((∀ n6 : Nat, (((n5 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) ∧ ((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4))))))))) → (∃ n5 : Nat, ((n4 + n5) = n0)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5))))))))) → ((∃ n6 : Nat, ((n4 + n6) = (Nat.succ n0))) → ((∃ n6 : Nat, ((n5 + n6) = n0)) → (∃ n6 : Nat, ((n4 + n6) = n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3))))))))) → (((∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n0) + n4) = n3))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)))))))))) :=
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
