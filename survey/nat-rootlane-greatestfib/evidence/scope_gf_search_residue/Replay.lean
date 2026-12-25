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
z
= 0 1
bot
imp 2 3
v n0
+ 0 5
v n6
s 7
= 6 8
imp 9 3
all 10
imp 11 3
s 1
+ 13 5
v n1
* 13 15
s 16
= 14 17
imp 18 3
all 19
imp 20 3
v n2
* 5 17
+ 23 1
= 22 24
imp 25 3
all 26
imp 27 3
imp 28 3
imp 21 29
imp 30 3
s 13
+ 32 5
* 32 15
s 34
= 33 35
imp 36 3
all 37
imp 38 3
* 5 35
+ 40 13
= 22 41
imp 42 3
all 43
imp 44 3
imp 45 3
imp 39 46
imp 47 3
v n3
s 49
s 50
+ 51 5
v n11
= 52 53
imp 54 3
all 55
imp 56 3
s 22
+ 58 5
v n4
* 50 60
s 61
= 59 62
imp 63 3
all 64
imp 65 3
* 5 62
+ 67 22
= 0 68
imp 69 3
all 70
imp 71 3
imp 72 3
imp 66 73
imp 74 3
s 15
+ 76 5
* 51 60
s 78
= 77 79
imp 80 3
all 81
imp 82 3
* 5 79
+ 84 15
= 0 85
imp 86 3
all 87
imp 88 3
imp 89 3
imp 83 90
imp 91 3
+ 22 15
s 93
+ 94 5
s 51
* 96 60
s 97
= 95 98
imp 99 3
all 100
imp 101 3
* 5 98
+ 103 93
= 0 104
imp 105 3
all 106
imp 107 3
imp 108 3
imp 102 109
imp 110 3
imp 92 111
imp 75 112
imp 57 113
all 114
all 115
all 116
+ 50 5
v n8
s 119
* 120 15
s 121
= 118 122
imp 123 3
all 124
imp 125 3
* 5 122
+ 127 49
= 22 128
imp 129 3
all 130
imp 131 3
imp 132 3
imp 126 133
imp 134 3
imp 135 3
imp 117 136
imp 137 3
imp 138 3
imp 48 139
imp 140 3
imp 141 3
imp 31 142
imp 143 3
imp 144 3
all 145
imp 146 3
imp 147 3
all 148
imp 149 3
+ 15 5
v n7
= 151 152
imp 153 3
all 154
imp 155 3
imp 150 156
all 157
= 52 152
imp 159 3
all 160
imp 161 3
imp 162 113
all 163
all 164
all 165
s 60
* 167 15
s 168
= 118 169
imp 170 3
all 171
imp 172 3
* 5 169
+ 174 49
= 22 175
imp 176 3
all 177
imp 178 3
imp 179 3
imp 173 180
imp 181 3
imp 182 3
imp 166 183
imp 184 3
imp 185 3
imp 48 186
imp 187 3
imp 188 3
imp 31 189
imp 190 3
imp 191 3
all 192
imp 193 3
imp 194 3
all 195
imp 196 3
+ 22 5
= 198 120
imp 199 3
all 200
imp 201 3
= 151 119
imp 203 3
all 204
imp 205 3
= 198 152
imp 207 3
all 208
imp 209 3
imp 206 210
imp 202 211
imp 197 212
all 213
all 214
imp 215 3
imp 158 216
imp 217 3
imp 218 3
imp 12 219
imp 220 3
v n10
= 52 222
imp 223 3
all 224
imp 225 3
imp 226 113
all 227
all 228
all 229
+ 8 5
s 152
* 232 15
s 233
= 231 234
imp 235 3
all 236
imp 237 3
* 5 234
+ 239 7
= 22 240
imp 241 3
all 242
imp 243 3
imp 244 3
imp 238 245
imp 246 3
imp 247 3
imp 230 248
imp 249 3
imp 250 3
imp 48 251
imp 252 3
imp 253 3
imp 31 254
imp 255 3
imp 256 3
all 257
imp 258 3
imp 259 3
all 260
imp 261 3
+ 60 5
= 263 7
imp 264 3
all 265
imp 266 3
+ 49 22
= 268 0
imp 267 269
+ 7 5
= 271 60
imp 272 3
all 273
imp 274 3
= 22 1
imp 275 276
imp 277 3
imp 270 278
imp 279 3
= 198 50
imp 281 3
all 282
imp 283 3
= 52 119
imp 285 3
all 286
imp 287 3
imp 288 113
all 289
all 290
all 291
s 0
* 293 15
s 294
= 118 295
imp 296 3
all 297
imp 298 3
* 5 295
+ 300 49
= 22 301
imp 302 3
all 303
imp 304 3
imp 305 3
imp 299 306
imp 307 3
imp 308 3
imp 292 309
imp 310 3
imp 311 3
imp 48 312
imp 313 3
imp 314 3
imp 31 315
imp 316 3
imp 317 3
all 318
imp 319 3
imp 320 3
all 321
imp 322 3
= 151 60
imp 324 3
all 325
imp 326 3
imp 323 327
all 328
= 198 293
imp 330 3
all 331
imp 332 3
= 151 0
imp 334 3
all 335
imp 336 3
= 198 60
imp 338 3
all 339
imp 340 3
imp 337 341
imp 333 342
imp 197 343
all 344
all 345
imp 346 3
imp 329 347
imp 348 3
imp 349 3
imp 284 350
imp 351 3
= 33 0
imp 353 3
all 354
imp 355 3
= 33 60
imp 356 357
= 6 32
imp 359 3
all 360
imp 361 3
= 5 1
imp 362 363
imp 364 3
imp 358 365
imp 366 3
= 198 15
imp 368 3
all 369
imp 370 3
imp 367 371
imp 352 372
imp 280 373
imp 262 374
imp 221 375
imp 4 376
all 377
all 378
all 379
all 380
all 381
all 382"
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
imp 1325 108
imp 1256 1473
all 1474
all 1475
all 1476
+ 838 634
= 251 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 306
all 1483
all 1484
all 1485
+ 627 127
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
imp 248 1507
imp 1508 89
imp 1509 89
imp 231 1510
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
imp 248 1551
imp 1552 89
imp 1553 89
imp 231 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 8 262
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
imp 505 494
imp 494 505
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
= 262 0
imp 1608 89
v n11
= 251 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 306
all 1615
all 1616
all 1617
* 951 5
s 1619
= 780 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 112
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
imp 1633 89
imp 1618 1634
imp 1635 89
imp 1636 89
imp 248 1637
imp 1638 89
imp 1639 89
imp 231 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
= 8 634
imp 1649 89
all 1650
imp 1651 89
imp 1648 1652
all 1653
s 1610
= 251 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 306
all 1660
all 1661
all 1662
* 952 5
s 1664
= 780 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 112
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
imp 1678 89
imp 1663 1679
imp 1680 89
imp 1681 89
imp 248 1682
imp 1683 89
imp 1684 89
imp 231 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
+ 873 1
= 1694 5
imp 1695 89
all 1696
imp 1697 89
imp 1693 1698
all 1699
imp 1700 89
imp 1654 1701
imp 1702 89
v n10
= 251 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 306
all 1709
all 1710
all 1711
+ 1143 1
* 873 5
s 1714
= 1713 1715
imp 1716 89
all 1717
imp 1718 89
* 1 1715
+ 1720 627
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1728 89
imp 1712 1729
imp 1730 89
imp 1731 89
imp 248 1732
imp 1733 89
imp 1734 89
imp 231 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
= 128 627
imp 1744 89
all 1745
imp 1746 89
+ 112 17
= 1748 262
imp 1747 1749
+ 627 1
= 1751 127
imp 1752 89
all 1753
imp 1754 89
= 17 0
imp 1755 1756
imp 1757 89
imp 1750 1758
imp 1759 89
imp 950 494
all 1761
imp 1325 1596
all 1763
imp 1764 89
imp 1762 1765
imp 1766 89
= 233 262
imp 1768 89
all 1769
imp 1770 89
= 233 127
imp 1771 1772
+ 262 1
= 1774 232
imp 1775 89
all 1776
imp 1777 89
imp 1778 191
imp 1779 89
imp 1773 1780
imp 1781 89
imp 1782 108
imp 1767 1783
imp 1760 1784
imp 1743 1785
imp 1703 1786
imp 1609 1787
all 1788
all 1789
all 1790
all 1791
all 1792
all 1793
= 677 112
imp 1795 89
all 1796
imp 1797 89
s 133
+ 1799 1
= 1800 135
imp 1801 89
all 1802
imp 1803 89
imp 108 1804
imp 1798 1805
all 1806
all 1807
all 1808
all 1809
imp 912 414
all 1811
all 1812
imp 1031 414
imp 410 1814
all 1815
all 1816
= 233 112
imp 1818 89
all 1819
imp 1820 89
imp 1325 186
imp 1256 1822
imp 1821 1823
all 1824
all 1825
all 1826
+ 5 51
= 25 1828
imp 1829 89
all 1830
imp 1831 89
imp 1031 1832
all 1833
all 1834
= 8 168
imp 1836 89
all 1837
imp 1838 89
imp 1031 449
all 1840
= 25 676
imp 1842 89
all 1843
imp 1844 89
imp 1845 1579
imp 1031 1846
all 1847
all 1848
imp 1849 89
imp 1841 1850
imp 1851 89
imp 1852 89
imp 1839 1853
imp 1854 89
= 780 5
imp 1856 89
all 1857
imp 1858 89
imp 912 1859
all 1860
imp 1861 89
imp 1841 1862
imp 1863 89
imp 1855 1864
all 1865
all 1866
= 627 0
imp 1868 89
v n12
= 251 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 306
all 1875
all 1876
all 1877
* 1174 5
s 1879
= 780 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 112
= 17 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
imp 1893 89
imp 1878 1894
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
= 8 805
imp 1909 89
all 1910
imp 1911 89
imp 1908 1912
all 1913
s 1870
= 251 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 306
all 1920
all 1921
all 1922
* 1425 5
s 1924
= 780 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 112
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
imp 1938 89
imp 1923 1939
imp 1940 89
imp 1941 89
imp 248 1942
imp 1943 89
imp 1944 89
imp 231 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
+ 951 1
= 1954 5
imp 1955 89
all 1956
imp 1957 89
imp 1953 1958
all 1959
imp 1960 89
imp 1914 1961
imp 1962 89
= 1694 1620
imp 1964 89
all 1965
imp 1966 89
+ 1625 634
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 1975 89
imp 1618 1976
imp 1977 89
imp 1978 89
imp 248 1979
imp 1980 89
imp 1981 89
imp 231 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
= 1774 634
imp 1991 89
all 1992
imp 1993 89
= 1335 627
imp 1994 1995
+ 634 1
= 1997 262
imp 1998 89
all 1999
imp 2000 89
= 112 0
imp 2001 2002
imp 2003 89
imp 1996 2004
imp 2005 89
= 233 627
imp 2007 89
all 2008
imp 2009 89
imp 2010 1768
= 1751 232
imp 2012 89
all 2013
imp 2014 89
imp 2015 191
imp 2016 89
imp 2011 2017
imp 2018 89
imp 2019 121
imp 1577 2020
imp 2006 2021
imp 1990 2022
imp 1963 2023
imp 1869 2024
= 634 0
imp 2026 89
v n13
= 251 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 306
all 2033
all 2034
all 2035
s 1704
* 2037 5
s 2038
= 780 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 112
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
imp 2052 89
imp 2036 2053
imp 2054 89
imp 2055 89
imp 248 2056
imp 2057 89
imp 2058 89
imp 231 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
= 8 838
imp 2068 89
all 2069
imp 2070 89
imp 2067 2071
all 2072
s 2028
= 251 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 306
all 2079
all 2080
all 2081
s 2037
* 2083 5
s 2084
= 780 2085
imp 2086 89
all 2087
imp 2088 89
* 1 2085
+ 2090 112
= 17 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2089 2096
imp 2097 89
imp 2098 89
imp 2082 2099
imp 2100 89
imp 2101 89
imp 248 2102
imp 2103 89
imp 2104 89
imp 231 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
+ 1174 1
= 2114 5
imp 2115 89
all 2116
imp 2117 89
imp 2113 2118
all 2119
imp 2120 89
imp 2073 2121
imp 2122 89
= 1954 1880
imp 2124 89
all 2125
imp 2126 89
+ 1885 805
= 17 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
imp 2135 89
imp 1878 2136
imp 2137 89
imp 2138 89
imp 248 2139
imp 2140 89
imp 2141 89
imp 231 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
= 1751 805
imp 2151 89
all 2152
imp 2153 89
+ 262 127
= 2155 634
imp 2154 2156
+ 805 1
= 2158 627
imp 2159 89
all 2160
imp 2161 89
= 127 0
imp 2162 2163
imp 2164 89
imp 2157 2165
imp 2166 89
= 8 627
imp 2168 89
all 2169
imp 2170 89
imp 950 2171
all 2172
= 1713 5
imp 2174 89
all 2175
imp 2176 89
imp 1325 2177
all 2178
imp 2179 89
imp 2173 2180
imp 2181 89
= 233 634
imp 2183 89
all 2184
imp 2185 89
imp 2186 2007
= 1997 232
imp 2188 89
all 2189
imp 2190 89
imp 2191 191
imp 2192 89
imp 2187 2193
imp 2194 89
imp 2195 108
imp 2182 2196
imp 2167 2197
imp 2150 2198
imp 2123 2199
imp 2027 2200
all 2201
= 805 0
imp 2203 89
v n14
= 251 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 306
all 2210
all 2211
all 2212
* 1655 5
s 2214
= 780 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 112
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
imp 2228 89
imp 2213 2229
imp 2230 89
imp 2231 89
imp 248 2232
imp 2233 89
imp 2234 89
imp 231 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
= 8 1704
imp 2244 89
all 2245
imp 2246 89
imp 2243 2247
all 2248
s 2205
= 251 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 306
all 2255
all 2256
all 2257
s 1655
* 2259 5
s 2260
= 780 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 112
= 17 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
imp 2274 89
imp 2258 2275
imp 2276 89
imp 2277 89
imp 248 2278
imp 2279 89
imp 2280 89
imp 231 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
+ 2037 1
= 2290 5
imp 2291 89
all 2292
imp 2293 89
imp 2289 2294
all 2295
imp 2296 89
imp 2249 2297
imp 2298 89
= 2114 2039
imp 2300 89
all 2301
imp 2302 89
+ 2044 838
= 17 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2303 2309
imp 2310 89
imp 2311 89
imp 2036 2312
imp 2313 89
imp 2314 89
imp 248 2315
imp 2316 89
imp 2317 89
imp 231 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
= 1997 838
imp 2327 89
all 2328
imp 2329 89
+ 627 17
= 2331 805
imp 2330 2332
+ 838 1
= 2334 634
imp 2335 89
all 2336
imp 2337 89
imp 2338 1756
imp 2339 89
imp 2333 2340
imp 2341 89
= 233 805
imp 2343 89
all 2344
imp 2345 89
imp 2346 2183
= 2158 232
imp 2348 89
all 2349
imp 2350 89
imp 2351 191
imp 2352 89
imp 2347 2353
imp 2354 89
imp 2355 108
imp 1767 2356
imp 2342 2357
imp 2326 2358
imp 2299 2359
imp 2204 2360
all 2361
all 2362
= 838 0
imp 2364 89
v n15
= 251 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 306
all 2371
all 2372
all 2373
* 1915 5
s 2375
= 780 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 112
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
imp 2389 89
imp 2374 2390
imp 2391 89
imp 2392 89
imp 248 2393
imp 2394 89
imp 2395 89
imp 231 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
= 8 1610
imp 2405 89
all 2406
imp 2407 89
imp 2404 2408
all 2409
s 2366
= 251 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 306
all 2416
all 2417
all 2418
s 1915
* 2420 5
s 2421
= 780 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 112
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2419 2436
imp 2437 89
imp 2438 89
imp 248 2439
imp 2440 89
imp 2441 89
imp 231 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
+ 1655 1
= 2451 5
imp 2452 89
all 2453
imp 2454 89
imp 2450 2455
all 2456
imp 2457 89
imp 2410 2458
imp 2459 89
= 1713 2215
imp 2461 89
all 2462
imp 2463 89
+ 2220 627
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2464 2470
imp 2471 89
imp 2472 89
imp 2213 2473
imp 2474 89
imp 2475 89
imp 248 2476
imp 2477 89
imp 2478 89
imp 231 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
= 128 1704
imp 2488 89
all 2489
imp 2490 89
= 1748 838
imp 2491 2492
+ 1704 1
= 2494 127
imp 2495 89
all 2496
imp 2497 89
imp 2498 1756
imp 2499 89
imp 2493 2500
imp 2501 89
= 233 838
imp 2503 89
all 2504
imp 2505 89
imp 2506 2343
= 2334 232
imp 2508 89
all 2509
imp 2510 89
imp 2511 191
imp 2512 89
imp 2507 2513
imp 2514 89
imp 2515 108
imp 1767 2516
imp 2502 2517
imp 2487 2518
imp 2460 2519
imp 2365 2520
all 2521
all 2522
all 2523
= 1704 0
imp 2525 89
= 8 1870
imp 2527 89
all 2528
imp 2529 89
imp 1648 2530
all 2531
+ 1915 1
= 2533 5
imp 2534 89
all 2535
imp 2536 89
imp 1693 2537
all 2538
imp 2539 89
imp 2532 2540
imp 2541 89
= 128 1610
imp 2543 89
all 2544
imp 2545 89
= 1748 1704
imp 2546 2547
+ 1610 1
= 2549 127
imp 2550 89
all 2551
imp 2552 89
imp 2553 1756
imp 2554 89
imp 2548 2555
imp 2556 89
imp 2557 1784
imp 1743 2558
imp 2542 2559
imp 2526 2560
all 2561
all 2562
all 2563
all 2564
hyp
spec 1793 262 2566
spec 2565 127 2567
spec 2524 112 2568
spec 2363 17 2569
spec 2202 5 2570
spec 2025 1 2571
mp 1609 2572 2566
= 1774 1143
imp 2574 89
all 2575
imp 2576 89
= 25 951
imp 2578 89
all 2579
imp 2580 89
= 25 634
imp 2582 89
all 2583
imp 2584 89
imp 1912 2585
imp 2581 2586
imp 1031 2587
all 2588
all 2589
imp 2590 89
imp 1654 2591
imp 2592 89
imp 2593 89
imp 2577 2594
imp 2595 89
= 8 873
imp 2597 89
all 2598
imp 2599 89
imp 1031 1912
all 2601
= 25 1174
imp 2603 89
all 2604
imp 2605 89
imp 2071 505
imp 2606 2607
imp 1031 2608
all 2609
all 2610
imp 2611 89
imp 2602 2612
imp 2613 89
imp 2614 89
imp 2600 2615
imp 2616 89
imp 912 1958
all 2618
imp 2619 89
imp 2602 2620
imp 2621 89
imp 2617 2622
spec 1866 262 2566
spec 2623 127 2624
mp 2596 2625 2566
mp 1703 2573 2626
mp 1743 2627 2566
mp 1760 2628 2566
= 25 249
imp 2630 89
all 2631
imp 2632 89
= 25 678
imp 2634 89
all 2635
imp 2636 89
= 25 127
imp 2638 89
all 2639
imp 2640 89
imp 1566 2641
imp 2637 2642
imp 1031 2643
all 2644
all 2645
imp 2646 89
imp 1762 2647
imp 2648 89
imp 2649 89
imp 2633 2650
imp 2651 89
= 8 676
imp 2653 89
all 2654
imp 2655 89
imp 1031 1566
all 2657
= 25 1143
imp 2659 89
all 2660
imp 2661 89
imp 2171 505
imp 2662 2663
imp 1031 2664
all 2665
all 2666
imp 2667 89
imp 2658 2668
imp 2669 89
imp 2670 89
imp 2656 2671
imp 2672 89
imp 912 1572
all 2674
imp 2675 89
imp 2658 2676
imp 2677 89
imp 2673 2678
spec 1866 17 2566
spec 2679 5 2680
mp 2652 2681 2566
mp 1767 2629 2682
mp 1782 2683 2566
intro 2684
intro 2685
intro 2686
intro 2687
intro 2688
intro 2689
gen 2690
gen 2691
gen 2692
gen 2693
gen 2694
gen 2695
intro 2696
mp 1852 2566 2566
intro 2698
intro 2699
mp 1854 2566 2700
intro 2701
dne 2702
mp 1841 2566 2566
intro 2704
intro 2705
mp 1851 2703 2706
intro 2707
dne 2708
mp 1841 2566 2709
imp 449 89
spec 674 1 2566
spec 673 17 2712
= 169 17
imp 2714 89
all 2715
imp 2716 89
spec 181 5 2566
= 780 676
imp 2719 89
all 2720
imp 2721 89
= 780 112
imp 2723 89
all 2724
imp 2725 89
imp 494 2726
imp 2722 2727
imp 1325 2728
mp 2649 2566 2566
intro 2730
intro 2731
mp 2651 2566 2732
intro 2733
dne 2734
mp 2646 2566 2566
intro 2736
intro 2737
mp 2648 2735 2738
intro 2739
dne 2740
spec 2645 6 2741
spec 2729 1 2742
mp 912 2743 2566
= 780 168
imp 2745 89
all 2746
imp 2747 89
imp 186 1859
imp 2748 2749
= 677 17
imp 2751 89
all 2752
imp 2753 89
imp 108 1596
imp 2754 2755
all 2756
spec 125 6 2566
spec 2757 193 2758
spec 2750 168 2759
= 169 168
imp 2761 89
all 2762
imp 2763 89
= 780 249
imp 2765 89
all 2766
imp 2767 89
imp 1859 1859
imp 2768 2769
spec 2757 6 2758
spec 2770 193 2771
= 6 6
= 168 1
imp 2774 1859
spec 110 6 2566
spec 2775 6 2776
refl 6
law 2778
mp 2773 2777 2779
mp 2764 2772 2780
+ 1828 1
= 2782 6
imp 2783 89
all 2784
imp 2785 89
= 169 1828
imp 2787 89
all 2788
imp 2789 89
+ 17 51
= 780 2791
imp 2792 89
all 2793
imp 2794 89
+ 2791 1
= 2796 5
imp 2797 89
all 2798
imp 2799 89
imp 2800 1859
imp 2795 2801
+ 1 51
spec 2757 2803 2758
spec 2802 193 2804
= 780 1828
imp 2806 89
all 2807
imp 2808 89
imp 1325 2809
spec 1834 6 2566
spec 2810 1 2811
mp 912 2812 2566
mp 2790 2805 2813
= 2803 193
= 1828 1
imp 2816 2800
spec 110 2803 2566
spec 2817 193 2818
= 1 6
= 6 1
spec 15 1 2566
spec 14 51 2822
= 1 1828
+ 1 0
s 2825
+ 5 0
s 2827
= 2828 193
add0 1
law 2830
refl 2826
law 2832
subst 2829 2825 1 2831 2833
addS 1 0
law 2835
subst 2816 2826 193 2834 2836
refl 2803
law 2838
subst 2824 2803 193 2837 2839
subst 2821 2803 216 2823 2840
refl 193
law 2842
subst 2820 193 216 2841 2843
subst 2816 216 193 2844 2823
mp 2815 2819 2845
mp 2786 2814 2846
mp 173 2781 2847
mp 173 2760 2848
spec 175 1 2566
spec 174 17 2850
mp 449 2851 2566
mp 357 2849 2852
mp 701 2744 2853
mp 449 2854 2566
mp 2717 2718 2855
intro 2856
mp 2711 2713 2857
intro 2858
gen 2859
mp 1861 2710 2860
intro 2861
intro 2862
gen 2863
gen 2864
mp 1867 2697 2865
intro 2866
imp 912 2790
all 2868
imp 1834 2869
all 2870
= 2 1828
imp 2872 89
all 2873
imp 2874 89
imp 1062 2875
all 2876
ind 1834
spec 97 2803 2566
intro 2879
gen 2880
mp 2877 2878 2881
subst 2824 2803 216 2823 2839
subst 2821 216 2803 2883 2841
= 780 6
imp 2885 89
all 2886
imp 2887 89
imp 121 2888
spec 175 5 2566
spec 2889 1 2890
= 25 51
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 950 89
all 2897
spec 1034 5 2566
= 2782 17
imp 2900 89
all 2901
imp 2902 89
= 113 1828
imp 2904 89
all 2905
imp 2906 89
= 128 2791
imp 2908 89
all 2909
imp 2910 89
imp 2800 750
imp 2911 2912
= 1774 17
imp 2914 89
all 2915
imp 2916 89
= 1774 5
imp 2918 89
all 2919
imp 2920 89
imp 108 2921
imp 2917 2922
all 2923
spec 125 17 2566
spec 2924 2803 2925
spec 2913 5 2926
= 128 1828
imp 2928 89
all 2929
imp 2930 89
imp 1562 2931
spec 2932 1 2566
mp 950 2933 2566
mp 2907 2927 2934
imp 1772 89
all 2936
imp 2937 89
imp 1213 186
imp 1173 2939
imp 2938 2940
= 677 1715
imp 2942 89
all 2943
imp 2944 89
+ 1720 127
= 17 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2945 2951
imp 2952 89
imp 2953 89
imp 1712 2954
imp 2955 89
imp 2956 89
imp 248 2957
imp 2958 89
imp 2959 89
imp 231 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
= 251 2037
imp 2969 89
all 2970
imp 2971 89
imp 2972 306
all 2973
all 2974
all 2975
* 1095 5
s 2977
= 780 2978
imp 2979 89
all 2980
imp 2981 89
* 1 2978
+ 2983 112
= 17 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2982 2989
imp 2990 89
imp 2991 89
imp 2976 2992
imp 2993 89
imp 2994 89
imp 248 2995
imp 2996 89
imp 2997 89
imp 231 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 186
imp 2968 3007
imp 1771 3008
all 3009
spec 1826 17 2566
spec 3010 1 3011
spec 2941 5 3012
= 113 51
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 750 89
= 7 127
imp 3020 89
all 3021
imp 3022 89
imp 3019 3023
spec 674 17 2566
spec 3024 51 3025
mp 3018 3026 2566
mp 1821 3013 3027
mp 950 3028 2566
mp 1298 3029 2566
subst 449 193 2803 2884 3030
mp 2903 2935 3031
mp 117 2566 3032
intro 3033
gen 3034
mp 2898 2899 3035
intro 3036
dne 3037
mp 108 2566 3038
intro 3039
imp 414 121
imp 3017 3041
= 128 17
imp 3043 89
all 3044
imp 3045 89
imp 108 750
imp 3046 3047
all 3048
spec 125 5 2566
spec 3049 51 3050
spec 3042 1 3051
mp 2895 3052 2566
= 216 168
imp 3054 89
all 3055
imp 3056 89
= 216 249
imp 3058 89
all 3059
imp 3060 89
imp 1325 414
imp 3061 3062
spec 1816 6 2566
spec 3063 1 3064
spec 329 5 2566
mp 3057 3065 3066
mp 912 3067 2566
mp 414 3053 3068
mp 108 2566 3069
intro 3070
mp 2896 3040 3071
intro 3072
dne 3073
mp 108 2891 3074
subst 1859 193 2803 2884 3075
intro 3076
gen 3077
intro 3078
gen 3079
mp 2871 2882 3080
mp 1835 2867 3081
intro 3082
= 112 193
imp 3084 89
all 3085
spec 468 17 2566
= 216 232
imp 3088 89
all 3089
imp 3090 89
= 233 5
imp 3092 89
all 3093
imp 3094 89
imp 3095 414
imp 3091 3096
imp 108 414
imp 410 3098
all 3099
spec 125 51 2566
spec 3100 232 3101
spec 3097 17 3102
spec 102 51 2566
mp 3091 3103 3104
mp 1821 3105 2566
mp 608 3087 3106
spec 1034 1 2566
+ 0 127
s 3109
+ 3110 1
= 3111 112
imp 3112 89
all 3113
imp 3114 89
= 677 3110
imp 3116 89
all 3117
imp 3118 89
+ 0 262
s 3120
= 1370 3121
imp 3122 89
all 3123
imp 3124 89
+ 3121 1
= 3126 5
imp 3127 89
all 3128
imp 3129 89
imp 3130 1572
imp 3125 3131
= 1713 17
imp 3133 89
all 3134
imp 3135 89
imp 108 2177
imp 3136 3137
all 3138
+ 0 112
s 3140
spec 125 249 2566
spec 3139 3141 3142
spec 3132 17 3143
= 249 3141
= 676 1
imp 3146 1572
spec 110 249 2566
spec 3147 3141 3148
+ 51 112
= 1 3110
= 3110 1
+ 112 51
+ 1 127
= 128 3154
spec 15 112 2566
spec 3155 51 3156
+ 127 51
= 1 3158
= 3158 1
+ 112 0
s 3161
+ 127 0
s 3163
= 3164 193
add0 112
law 3166
refl 3162
law 3168
subst 3165 3161 112 3167 3169
addS 112 0
law 3171
subst 3160 3162 249 3170 3172
refl 3153
law 3174
subst 3159 3153 249 3173 3175
= 3110 193
spec 3 112 2566
refl 3141
law 3179
subst 3177 3140 112 3178 3180
subst 3152 249 3153 3176 3181
subst 3152 3153 3150 3157 3182
subst 3151 3141 3150 3183 3180
subst 3146 3153 3150 3157 3176
subst 3146 3150 3141 3184 3185
mp 3145 3149 3186
mp 3119 3144 3187
+ 5 127
+ 3189 1
= 3190 112
imp 3191 89
all 3192
imp 3193 89
= 3111 3189
imp 3195 89
all 3196
imp 3197 89
+ 17 262
= 3126 3199
imp 3200 89
all 3201
imp 3202 89
+ 3199 1
= 3204 5
imp 3205 89
all 3206
imp 3207 89
imp 3208 3130
imp 3203 3209
+ 0 627
s 3211
+ 3212 1
= 3213 17
imp 3214 89
all 3215
imp 3216 89
= 3213 5
imp 3218 89
all 3219
imp 3220 89
imp 108 3221
imp 3217 3222
all 3223
+ 1 112
spec 125 3141 2566
spec 3224 3225 3226
spec 3210 17 3227
= 128 127
imp 3229 89
all 3230
imp 3231 89
= 3126 18
imp 3233 89
all 3234
imp 3235 89
imp 2921 3236
imp 410 3237
+ 0 17
s 3239
+ 3240 1
= 3241 135
imp 3242 89
all 3243
imp 3244 89
imp 108 3245
imp 608 3246
all 3247
all 3248
spec 1809 0 2566
spec 3249 1 3250
spec 3248 112 3251
spec 3238 112 3252
imp 950 414
imp 608 3254
spec 1816 5 2566
spec 3255 1 3256
= 233 168
imp 3258 89
all 3259
imp 3260 89
= 233 6
imp 3262 89
all 3263
imp 3264 89
imp 3265 414
spec 437 51 2566
spec 3266 5 3267
subst 3095 127 6 2566 2566
mp 3261 3268 3269
mp 410 3257 3270
mp 1031 3271 2566
mp 414 3253 3272
spec 92 112 2566
mp 3232 3273 3274
mp 3198 3228 3275
= 3225 17
= 3189 1
imp 3278 3208
spec 110 3225 2566
spec 3279 17 3280
= 1 112
= 1370 1106
imp 3283 89
all 3284
imp 3285 89
+ 1111 262
= 17 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3286 3292
imp 3293 89
imp 3294 89
imp 1103 3295
imp 3296 89
imp 3297 89
imp 248 3298
imp 3299 89
imp 3300 89
imp 231 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
= 1713 884
imp 3310 89
all 3311
imp 3312 89
+ 889 627
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3313 3319
imp 3320 89
imp 3321 89
imp 881 3322
imp 3323 89
imp 3324 89
imp 248 3325
imp 3326 89
imp 3327 89
imp 231 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
= 1694 1270
imp 3337 89
all 3338
imp 3339 89
+ 1275 634
= 17 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3340 3346
imp 3347 89
imp 3348 89
imp 1268 3349
imp 3350 89
imp 3351 89
imp 248 3352
imp 3353 89
imp 3354 89
imp 231 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
= 780 967
imp 3364 89
all 3365
imp 3366 89
+ 972 112
= 17 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
imp 3375 89
imp 960 3376
imp 3377 89
imp 3378 89
imp 248 3379
imp 3380 89
imp 3381 89
imp 231 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
= 1 3189
imp 3390 3391
imp 3363 3392
imp 1256 3393
= 1370 1715
imp 3395 89
all 3396
imp 3397 89
+ 1720 262
= 17 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3398 3404
imp 3405 89
imp 3406 89
imp 1712 3407
imp 3408 89
imp 3409 89
imp 248 3410
imp 3411 89
imp 3412 89
imp 231 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
= 677 2978
imp 3422 89
all 3423
imp 3424 89
+ 2983 127
= 17 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3425 3431
imp 3432 89
imp 3433 89
imp 2976 3434
imp 3435 89
imp 3436 89
imp 248 3437
imp 3438 89
imp 3439 89
imp 231 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
= 251 2083
imp 3449 89
all 3450
imp 3451 89
imp 3452 306
all 3453
all 3454
all 3455
s 1095
* 3457 5
s 3458
= 780 3459
imp 3460 89
all 3461
imp 3462 89
* 1 3459
+ 3464 112
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3463 3470
imp 3471 89
imp 3472 89
imp 3456 3473
imp 3474 89
imp 3475 89
imp 248 3476
imp 3477 89
imp 3478 89
imp 231 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 1465
imp 3448 3488
imp 3421 3489
all 3490
all 3491
spec 1471 5 2566
spec 3492 1 3493
spec 1469 112 3494
spec 3394 17 3495
mp 1031 3496 2566
= 251 627
imp 3498 89
all 3499
imp 3500 89
imp 3501 306
all 3502
all 3503
all 3504
* 249 5
s 3506
= 1694 3507
imp 3508 89
all 3509
imp 3510 89
* 1 3507
+ 3512 634
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
imp 3520 89
imp 3505 3521
imp 3522 89
imp 3523 89
imp 248 3524
imp 3525 89
imp 3526 89
imp 231 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
subst 3535 127 6 2566 2566
mp 3336 3497 3536
= 1713 3507
imp 3538 89
all 3539
imp 3540 89
+ 3512 627
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3541 3547
imp 3548 89
imp 3549 89
imp 3505 3550
imp 3551 89
imp 3552 89
imp 248 3553
imp 3554 89
imp 3555 89
imp 231 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
s 6
= 678 193
refl 676
law 3567
subst 3566 127 6 2566 3568
subst 3564 676 3565 3569 2566
mp 3309 3537 3570
refl 17
law 3572
subst 3282 17 3225 3571 3573
mp 3277 3281 3574
mp 3194 3276 3575
mp 3115 3188 3576
mp 1798 2566 3577
intro 3578
gen 3579
mp 1033 3108 3580
intro 3581
dne 3582
mp 1592 2566 3583
intro 3584
gen 3585
mp 3086 3107 3586
intro 3587
dne 3588
intro 3589
intro 3590
intro 3591
gen 3592
gen 3593
gen 3594
mp 1827 3083 3595
intro 3596
= 17 193
imp 3598 89
all 3599
spec 468 5 2566
mp 410 3601 2566
= 251 1143
imp 3603 89
all 3604
imp 3605 89
imp 3606 306
all 3607
all 3608
all 3609
* 250 5
s 3611
= 677 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 127
= 17 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
imp 3625 89
imp 3610 3626
imp 3627 89
imp 3628 89
imp 248 3629
imp 3630 89
imp 3631 89
imp 231 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
spec 1812 1 2566
spec 1811 5 3641
= 1370 3507
imp 3643 89
all 3644
imp 3645 89
+ 3512 262
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3646 3652
imp 3653 89
imp 3654 89
imp 3505 3655
imp 3656 89
imp 3657 89
imp 248 3658
imp 3659 89
imp 3660 89
imp 231 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
subst 3669 17 193 2566 2566
mp 3640 3642 3670
mp 410 2566 3671
intro 3672
gen 3673
mp 3600 3602 3674
intro 3675
dne 3676
intro 3677
intro 3678
gen 3679
gen 3680
mp 1817 3597 3681
intro 3682
imp 1134 414
all 3684
imp 1812 3685
all 3686
imp 1091 414
all 3688
ind 1812
= 1 5
spec 1093 1 2566
mp 1091 3692 2566
refl 1
law 3694
subst 3691 1 51 3693 3695
spec 92 51 2566
subst 414 51 1 3696 3697
intro 3698
gen 3699
mp 3689 3690 3700
imp 1325 89
all 3702
spec 1034 6 2566
spec 3100 1 3101
spec 3099 5 3705
imp 1213 414
spec 3707 1 2566
mp 1325 3708 2566
mp 414 3706 3709
= 677 967
imp 3711 89
all 3712
imp 3713 89
+ 972 127
= 17 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3714 3720
imp 3721 89
imp 3722 89
imp 960 3723
imp 3724 89
imp 3725 89
imp 248 3726
imp 3727 89
imp 3728 89
imp 231 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 1464 108
imp 1424 3738
imp 3487 108
imp 3448 3740
all 3741
spec 1476 168 2566
spec 3742 1 3743
spec 3739 5 3744
mp 1325 3745 2566
mp 3737 3746 2566
mp 204 3710 3747
mp 410 2566 3748
intro 3749
gen 3750
mp 3703 3704 3751
intro 3752
dne 3753
intro 3754
gen 3755
intro 3756
gen 3757
mp 3687 3701 3758
mp 1813 3683 3759
intro 3760
+ 676 17
+ 3762 1
= 3763 135
imp 3764 89
all 3765
imp 3766 89
= 1800 3762
imp 3768 89
all 3769
imp 3770 89
+ 262 112
s 3772
+ 3773 1
+ 678 112
= 3774 3775
imp 3776 89
all 3777
imp 3778 89
+ 3775 1
= 3780 5
imp 3781 89
all 3782
imp 3783 89
= 3774 5
imp 3785 89
all 3786
imp 3787 89
imp 3784 3788
imp 3779 3789
+ 1488 1
= 3791 17
imp 3792 89
all 3793
imp 3794 89
= 3791 5
imp 3796 89
all 3797
imp 3798 89
imp 108 3799
imp 3795 3800
all 3801
+ 249 5
s 135
spec 125 3804 2566
spec 3802 3803 3805
spec 3790 25 3806
= 3804 3803
= 1799 1
imp 3809 3788
spec 110 3804 2566
spec 3810 3803 3811
= 1 3762
s 128
= 677 3814
spec 11 112 2566
spec 3815 5 3816
refl 3803
law 3818
subst 3813 3803 3804 3817 3819
mp 3808 3812 3820
mp 3771 3807 3821
= 1370 127
imp 3823 89
all 3824
imp 3825 89
+ 127 5
= 3780 3827
imp 3828 89
all 3829
imp 3830 89
imp 121 3831
imp 3826 3832
= 1713 262
imp 3834 89
all 3835
imp 3836 89
+ 1143 17
+ 3838 1
= 3839 590
imp 3840 89
all 3841
imp 3842 89
imp 108 3843
imp 3837 3844
all 3845
= 1694 112
imp 3847 89
all 3848
imp 3849 89
+ 873 17
+ 3851 1
= 3852 135
imp 3853 89
all 3854
imp 3855 89
imp 108 3856
imp 3850 3857
all 3858
all 3859
spec 144 249 2566
spec 3860 17 3861
spec 3846 5 3862
spec 3833 1 3863
mp 1798 3864 2566
mp 108 3865 2566
mp 3767 3822 3866
intro 3867
intro 3868
gen 3869
gen 3870
gen 3871
gen 3872
mp 1810 3761 3873
intro 3874
s 193
= 127 3876
spec 1034 193 2566
imp 1953 89
all 3879
spec 1034 678 2566
= 677 249
imp 3882 89
all 3883
imp 3884 89
= 1370 6
imp 3886 89
all 3887
imp 3888 89
imp 3889 2921
spec 437 112 2566
spec 3890 17 3891
= 1370 17
imp 3893 89
all 3894
imp 3895 89
imp 3885 3896
imp 3896 3885
imp 3898 89
imp 3897 3899
= 780 1715
imp 3901 89
all 3902
imp 3903 89
+ 1720 112
= 17 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3904 3910
imp 3911 89
imp 3912 89
imp 1712 3913
imp 3914 89
imp 3915 89
imp 248 3916
imp 3917 89
imp 3918 89
imp 231 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 2171
all 3928
imp 3006 2177
all 3930
imp 3931 89
imp 3929 3932
imp 3933 89
= 1370 676
imp 3935 89
all 3936
imp 3937 89
imp 3938 2177
imp 2177 3938
imp 3940 89
imp 3939 3941
imp 3942 89
imp 1213 3943
imp 1703 3944
imp 3136 1698
imp 1698 3136
imp 3947 89
imp 3946 3948
imp 3949 89
imp 1031 3950
imp 1963 3951
all 3952
imp 1562 2071
all 3954
imp 1213 2118
all 3956
imp 3957 89
imp 3955 3958
imp 3959 89
imp 1592 1958
imp 1958 1592
imp 3962 89
imp 3961 3963
imp 3964 89
imp 1031 3965
imp 3960 3966
all 3967
all 3968
spec 1606 127 2566
spec 3969 112 3970
spec 3953 168 3971
spec 3945 5 3972
mp 3934 3973 2566
mp 1298 3974 2566
mp 3898 2566 2566
intro 3976
intro 3977
mp 3900 3975 3978
intro 3979
dne 3980
= 25 262
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 457 553
spec 674 5 2566
spec 3987 127 3988
= 1954 805
imp 3990 89
all 3991
imp 3992 89
spec 181 634 2566
= 2114 17
imp 3995 89
all 3996
imp 3997 89
imp 108 2118
imp 3998 3999
= 2290 17
imp 4001 89
all 4002
imp 4003 89
imp 108 2294
imp 4004 4005
all 4006
spec 125 873 2566
spec 4007 1 4008
spec 4000 634 4009
mp 2120 2566 2566
intro 4011
intro 4012
mp 2122 2566 4013
intro 4014
dne 4015
spec 2119 1 4016
mp 1953 4017 2566
mp 1958 4010 4018
+ 17 627
+ 4020 1
= 4021 805
imp 4022 89
all 4023
imp 4024 89
= 8 4020
imp 4026 89
all 4027
imp 4028 89
+ 112 634
= 25 4030
imp 4031 89
all 4032
imp 4033 89
+ 4030 1
= 4035 5
imp 4036 89
all 4037
imp 4038 89
imp 4039 108
imp 4034 4040
+ 5 262
spec 125 1 2566
spec 124 4042 4043
spec 4041 634 4044
= 1 4042
spec 110 1 2566
spec 109 4042 4047
s 952
= 251 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 306
all 4054
all 4055
all 4056
s 965
* 4058 5
s 4059
= 780 4060
imp 4061 89
all 4062
imp 4063 89
* 1 4060
+ 4065 112
= 17 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4064 4071
imp 4072 89
imp 4073 89
imp 4057 4074
imp 4075 89
imp 4076 89
imp 248 4077
imp 4078 89
imp 4079 89
imp 231 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
= 1954 967
imp 4089 89
all 4090
imp 4091 89
+ 972 805
= 17 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4092 4098
imp 4099 89
imp 4100 89
imp 960 4101
imp 4102 89
imp 4103 89
imp 248 4104
imp 4105 89
imp 4106 89
imp 231 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
= 1370 1185
imp 4116 89
all 4117
imp 4118 89
+ 1190 262
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 89
imp 1182 4128
imp 4129 89
imp 4130 89
imp 248 4131
imp 4132 89
imp 4133 89
imp 231 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
= 2114 1436
imp 4143 89
all 4144
imp 4145 89
+ 1441 838
= 17 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4146 4152
imp 4153 89
imp 4154 89
imp 1433 4155
imp 4156 89
imp 4157 89
imp 248 4158
imp 4159 89
imp 4160 89
imp 231 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
s 1425
= 251 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 306
all 4175
all 4176
all 4177
s 1434
* 4179 5
s 4180
= 780 4181
imp 4182 89
all 4183
imp 4184 89
* 1 4181
+ 4186 112
= 17 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4185 4192
imp 4193 89
imp 4194 89
imp 4178 4195
imp 4196 89
imp 4197 89
imp 248 4198
imp 4199 89
imp 4200 89
imp 231 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
= 1 4020
imp 4209 4210
imp 4169 4211
imp 4142 4212
= 1713 2978
imp 4214 89
all 4215
imp 4216 89
+ 2983 627
= 17 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
imp 4225 89
imp 2976 4226
imp 4227 89
imp 4228 89
imp 248 4229
imp 4230 89
imp 4231 89
imp 231 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
= 677 3459
imp 4241 89
all 4242
imp 4243 89
+ 3464 127
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4244 4250
imp 4251 89
imp 4252 89
imp 3456 4253
imp 4254 89
imp 4255 89
imp 248 4256
imp 4257 89
imp 4258 89
imp 231 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
s 2083
= 251 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 306
all 4273
all 4274
all 4275
s 3457
* 4277 5
s 4278
= 780 4279
imp 4280 89
all 4281
imp 4282 89
* 1 4279
+ 4284 112
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4283 4290
imp 4291 89
imp 4292 89
imp 4276 4293
imp 4294 89
imp 4295 89
imp 248 4296
imp 4297 89
imp 4298 89
imp 231 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
= 1 135
imp 4307 4308
imp 4267 4309
imp 4240 4310
all 4311
= 1370 1665
imp 4313 89
all 4314
imp 4315 89
+ 1670 262
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4316 4322
imp 4323 89
imp 4324 89
imp 1663 4325
imp 4326 89
imp 4327 89
imp 248 4328
imp 4329 89
imp 4330 89
imp 231 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
= 251 2259
imp 4340 89
all 4341
imp 4342 89
imp 4343 306
all 4344
all 4345
all 4346
* 4049 5
s 4348
= 677 4349
imp 4350 89
all 4351
imp 4352 89
* 1 4349
+ 4354 127
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4353 4360
imp 4361 89
imp 4362 89
imp 4347 4363
imp 4364 89
imp 4365 89
imp 248 4366
imp 4367 89
imp 4368 89
imp 231 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
s 2259
= 251 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 306
all 4383
all 4384
all 4385
s 4049
* 4387 5
s 4388
= 780 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 112
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
imp 4402 89
imp 4386 4403
imp 4404 89
imp 4405 89
imp 248 4406
imp 4407 89
imp 4408 89
imp 231 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 1465
imp 4377 4418
imp 4339 4419
all 4420
all 4421
spec 1471 168 2566
spec 4422 5 4423
spec 4312 262 4424
spec 4213 1 4425
mp 1298 4426 2566
= 2114 3507
imp 4428 89
all 4429
imp 4430 89
+ 3512 838
= 17 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4431 4437
imp 4438 89
imp 4439 89
imp 3505 4440
imp 4441 89
imp 4442 89
imp 248 4443
imp 4444 89
imp 4445 89
imp 231 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
s 168
subst 4454 627 4455 2566 2566
mp 4115 4427 4456
= 677 3507
imp 4458 89
all 4459
imp 4460 89
+ 3512 127
= 17 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 4469 89
imp 3505 4470
imp 4471 89
imp 4472 89
imp 248 4473
imp 4474 89
imp 4475 89
imp 231 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
s 4455
= 873 193
refl 1143
law 4487
subst 4486 627 4455 2566 4488
subst 4484 1143 4485 4489 2566
mp 4088 4457 4490
mp 4046 4048 4491
mp 4029 4045 4492
+ 262 627
+ 4494 1
= 4495 805
imp 4496 89
all 4497
imp 4498 89
= 4021 4494
imp 4500 89
all 4501
imp 4502 89
+ 627 634
= 4035 4504
imp 4505 89
all 4506
imp 4507 89
+ 4504 1
= 4509 5
imp 4510 89
all 4511
imp 4512 89
imp 4513 4039
imp 4508 4514
+ 127 805
+ 4516 1
= 4517 17
imp 4518 89
all 4519
imp 4520 89
= 4517 5
imp 4522 89
all 4523
imp 4524 89
imp 108 4525
imp 4521 4526
all 4527
+ 127 262
spec 125 4042 2566
spec 4528 4529 4530
spec 4515 634 4531
= 1751 627
imp 4533 89
all 4534
imp 4535 89
= 113 627
imp 4537 89
all 4538
imp 4539 89
= 1997 5
imp 4541 89
all 4542
imp 4543 89
+ 627 5
= 4035 4545
imp 4546 89
all 4547
imp 4548 89
imp 4544 4549
imp 4540 4550
= 128 634
imp 4552 89
all 4553
imp 4554 89
+ 634 5
= 134 4556
imp 4557 89
all 4558
imp 4559 89
imp 108 4560
imp 4555 4561
all 4562
= 1774 112
imp 4564 89
all 4565
imp 4566 89
+ 262 17
+ 4568 1
= 4569 135
imp 4570 89
all 4571
imp 4572 89
imp 108 4573
imp 4567 4574
all 4575
all 4576
spec 144 5 2566
spec 4577 127 4578
spec 4563 262 4579
spec 4551 262 4580
mp 3985 4581 2566
spec 92 262 2566
mp 4536 4582 4583
mp 4503 4532 4584
= 4529 634
= 4494 1
imp 4587 4513
spec 110 4529 2566
spec 4588 634 4589
mp 2157 2566 2566
intro 4591
intro 4592
mp 2166 2566 4593
intro 4594
dne 4595
mp 2073 2566 2566
intro 4597
intro 4598
mp 2122 2566 4599
intro 4600
dne 4601
spec 2072 262 4602
mp 2150 4603 2566
mp 2154 4596 4604
+ 627 262
= 1 4606
+ 1 627
= 1751 4608
spec 15 262 2566
spec 4609 127 4610
refl 2155
law 4612
subst 4607 2155 4529 4611 4613
subst 4587 2155 634 4605 4614
mp 4586 4590 4615
mp 4499 4585 4616
mp 4025 4493 4617
mp 1912 4019 4618
mp 3993 3994 4619
intro 4620
mp 3986 3989 4621
mp 3896 3981 4622
mp 3885 3892 4623
mp 132 2566 4624
intro 4625
gen 4626
mp 3880 3881 4627
intro 4628
dne 4629
mp 117 2566 4630
intro 4631
gen 4632
mp 1006 3878 4633
intro 4634
dne 4635
intro 4636
= 262 1
+ 232 5
= 4639 1
+ 51 216
= 1 3565
= 3565 1
+ 216 51
+ 51 5
+ 4645 51
= 4646 1
+ 51 2803
+ 51 1828
= 4649 216
refl 4648
law 4651
subst 4650 2803 216 2823 4652
+ 4645 1
+ 51 8
= 4654 4655
all 4656
spec 23 51 2566
spec 4657 1 4658
spec 4656 51 4659
subst 4647 4648 4641 4653 4660
s 216
= 1 4646
+ 216 0
s 4664
+ 4645 0
s 4666
= 4667 193
add0 216
law 4669
refl 4665
law 4671
subst 4668 4664 216 4670 4672
addS 216 0
law 4674
subst 4647 4665 4662 4673 4675
refl 4644
law 4677
subst 4663 4644 4662 4676 4678
= 3565 193
refl 3876
law 4681
subst 4680 193 216 2841 4682
subst 4643 4662 4644 4679 4683
subst 4643 4644 4641 4661 4684
subst 4642 3876 4641 4685 4682
+ 51 51
+ 4687 1
= 4688 4641
spec 4657 51 4658
spec 4689 1 4690
= 4639 13
= 1 4687
= 4687 1
+ 51 0
s 4695
= 4696 193
add0 51
law 4698
refl 4696
law 4700
subst 4697 4695 51 4699 4701
addS 51 0
law 4703
subst 4694 4696 232 4702 4704
refl 4687
law 4706
subst 4693 4687 232 4705 4707
refl 233
law 4709
subst 4692 232 4687 4708 4710
subst 4640 4688 4641 4691 4711
subst 4640 4641 3876 4686 4712
= 1 4639
mp 1773 2566 2566
intro 4715
intro 4716
mp 1781 2566 4717
intro 4718
dne 4719
= 216 627
imp 4721 89
all 4722
imp 4723 89
imp 1771 4724
imp 4724 1771
imp 4726 89
imp 4725 4727
= 251 232
imp 4729 89
all 4730
imp 4731 89
imp 4732 306
all 4733
all 4734
all 4735
s 232
* 4737 5
s 4738
= 233 4739
imp 4740 89
all 4741
imp 4742 89
* 1 4739
+ 4744 51
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4743 4750
imp 4751 89
imp 4752 89
imp 4736 4753
imp 4754 89
imp 4755 89
imp 248 4756
imp 4757 89
imp 4758 89
imp 231 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
= 780 4739
imp 4768 89
all 4769
imp 4770 89
+ 4744 112
= 17 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4779 89
imp 4736 4780
imp 4781 89
imp 4782 89
imp 248 4783
imp 4784 89
imp 4785 89
imp 231 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 2010 1652
imp 1652 2010
imp 4796 89
imp 4795 4797
imp 4798 89
imp 4794 4799
imp 1963 4800
imp 2585 1912
imp 2586 89
imp 4802 4803
imp 4804 89
imp 1031 4805
imp 2123 4806
all 4807
imp 1562 2247
all 4809
imp 1213 2294
all 4811
imp 4812 89
imp 4810 4813
imp 4814 89
imp 505 2071
imp 2607 89
imp 4816 4817
imp 4818 89
imp 1031 4819
imp 4815 4820
all 4821
all 4822
spec 1587 262 2566
spec 4823 127 4824
spec 4808 232 4825
spec 4801 51 4826
mp 1703 4827 2566
+ 0 51
spec 3 51 2566
+ 3141 1
= 4831 4739
imp 4832 89
all 4833
imp 4834 89
+ 4744 3140
= 17 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 89
imp 4736 4844
imp 4845 89
imp 4846 89
imp 248 4847
imp 4848 89
imp 4849 89
imp 231 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 1091 4858
imp 325 4859
= 677 218
imp 4861 89
all 4862
imp 4863 89
+ 223 127
= 17 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4864 4870
imp 4871 89
imp 4872 89
imp 310 4873
imp 4874 89
imp 4875 89
imp 248 4876
imp 4877 89
imp 4878 89
imp 231 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
= 1337 4739
imp 4888 89
all 4889
imp 4890 89
+ 4744 1335
= 17 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
imp 4899 89
imp 4736 4900
imp 4901 89
imp 4902 89
imp 248 4903
imp 4904 89
imp 4905 89
imp 231 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 1091 4914
imp 4887 4915
all 4916
spec 1368 0 2566
spec 4917 0 4918
spec 4860 51 4919
mp 325 4920 2566
mp 353 4921 2566
subst 4794 4829 51 4830 4922
mp 4767 4828 4923
mp 4726 2566 2566
intro 4925
intro 4926
mp 4728 4924 4927
intro 4928
dne 4929
= 0 262
imp 4931 89
= 2 627
imp 4933 89
all 4934
imp 4935 89
= 0 1
imp 4937 89
imp 4938 414
imp 97 4939
spec 210 0 2566
spec 4940 262 4941
spec 97 262 2566
mp 4936 4942 4943
refl 0
law 4945
subst 191 0 262 2566 4946
mp 1608 2566 4947
intro 4948
mp 4932 4944 4949
mp 4724 4930 4950
mp 1771 4720 4951
subst 4714 233 127 4952 4710
subst 4638 233 3876 4713 4953
mp 3877 4637 4954
intro 4955
mp 1771 4956 4951
intro 4957
intro 4958
intro 4959
intro 4960
intro 4961
intro 4962
gen 4963
gen 4964
gen 4965
gen 4966
gen 4967
gen 4968
mp 1794 3875 4969
intro 4970
imp 494 89
spec 673 112 2712
spec 181 17 2566
imp 121 1596
imp 1798 4975
imp 108 1572
imp 3896 4977
all 4978
spec 125 168 2566
spec 4979 5 4980
spec 4976 17 4981
mp 1592 4982 2566
= 113 127
imp 4984 89
all 4985
imp 4986 89
imp 4987 1566
imp 1566 4987
imp 4989 89
imp 4988 4990
imp 4991 89
imp 950 4992
imp 3934 4993
imp 3985 2171
imp 2171 3985
imp 4996 89
imp 4995 4997
imp 4998 89
imp 1031 4999
imp 1703 5000
all 5001
imp 1562 1912
all 5003
imp 1213 1958
all 5005
imp 5006 89
imp 5004 5007
imp 5008 89
imp 505 1652
imp 1652 505
imp 5011 89
imp 5010 5012
imp 5013 89
imp 1031 5014
imp 5009 5015
all 5016
all 5017
spec 1587 112 2566
spec 5018 17 5019
spec 5002 5 5020
spec 4994 1 5021
mp 1577 5022 2566
mp 1031 5023 2566
mp 1579 2566 2566
intro 5025
intro 5026
mp 1581 5024 5027
intro 5028
dne 5029
mp 494 5030 2566
mp 505 4983 5031
mp 2726 4974 5032
intro 5033
mp 4972 4973 5034
intro 5035
mp 1597 2566 5036
imp 505 89
spec 3987 17 3988
= 677 127
imp 5040 89
all 5041
imp 5042 89
spec 181 112 2566
spec 3139 1 3142
spec 4978 112 5045
mp 1596 5046 2566
mp 1578 2566 2566
intro 5048
intro 5049
mp 1581 5024 5050
intro 5051
dne 5052
mp 505 5053 2566
mp 494 5047 5054
mp 5043 5044 5055
intro 5056
mp 5038 5039 5057
intro 5058
mp 1598 5037 5059
intro 5060
intro 5061
intro 5062
gen 5063
gen 5064
gen 5065
gen 5066
mp 1607 4971 5067
intro 5068
imp 1562 89
all 5070
spec 1034 17 2566
spec 3049 1 3050
spec 123 127 5073
= 128 262
imp 5075 89
all 5076
imp 5077 89
imp 3927 121
imp 1397 5079
imp 5078 5080
= 1774 627
imp 5082 89
all 5083
imp 5084 89
imp 1648 108
imp 2968 5086
imp 5085 5087
all 5088
= 1751 112
imp 5090 89
all 5091
imp 5092 89
= 677 1620
imp 5094 89
all 5095
imp 5096 89
+ 1625 127
= 17 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5097 5103
imp 5104 89
imp 5105 89
imp 1618 5106
imp 5107 89
imp 5108 89
imp 248 5109
imp 5110 89
imp 5111 89
imp 231 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 1525
imp 5093 5121
all 5122
all 5123
spec 1530 17 2566
spec 5124 112 5125
spec 5089 5 5126
spec 5081 1 5127
mp 4987 5128 2566
mp 1256 5129 2566
mp 1562 5130 2566
mp 108 5074 5131
mp 3929 2566 2566
intro 5133
intro 5134
mp 3933 2566 5135
intro 5136
dne 5137
spec 3928 1 5138
mp 1562 5139 2566
mp 1566 5132 5140
mp 3985 2566 5141
intro 5142
gen 5143
mp 5071 5072 5144
intro 5145
dne 5146
intro 5147
mp 1578 2566 5148
imp 1592 89
imp 1596 89
imp 5151 494
spec 1534 17 2566
spec 5152 5 5153
imp 1213 89
all 5155
spec 1034 168 2566
= 1370 262
imp 5158 89
all 5159
imp 5160 89
spec 181 127 2566
= 1694 17
imp 5163 89
all 5164
imp 5165 89
imp 108 1698
imp 5166 5167
all 5168
spec 125 676 2566
spec 5169 1 5170
spec 3138 127 5171
mp 3931 2566 2566
intro 5173
intro 5174
mp 3933 2566 5175
intro 5176
dne 5177
spec 3930 1 5178
mp 1213 5179 2566
mp 1572 5172 5180
imp 121 108
imp 505 5182
spec 124 5 4043
spec 5183 127 5184
imp 1562 108
imp 3448 5186
imp 3826 5187
= 677 1665
imp 5189 89
all 5190
imp 5191 89
+ 1670 127
= 17 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
imp 5200 89
imp 1663 5201
imp 5202 89
imp 5203 89
imp 248 5204
imp 5205 89
imp 5206 89
imp 231 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 3927 108
imp 5215 5216
imp 3837 5217
all 5218
= 677 1925
imp 5220 89
all 5221
imp 5222 89
+ 1930 127
= 17 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
imp 5231 89
imp 1923 5232
imp 5233 89
imp 5234 89
imp 248 5235
imp 5236 89
imp 5237 89
imp 231 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 1525
imp 3850 5247
all 5248
all 5249
spec 1530 249 2566
spec 5250 17 5251
spec 5219 1 5252
spec 5188 5 5253
mp 1798 5254 2566
mp 1213 5255 2566
mp 1256 5256 2566
mp 204 5185 5257
mp 3985 5258 2566
mp 1566 5181 5259
mp 5161 5162 5260
mp 89 2566 5261
intro 5262
gen 5263
mp 5156 5157 5264
intro 5265
dne 5266
intro 5267
mp 5150 5154 5268
intro 5269
mp 1579 5149 5270
intro 5271
intro 5272
intro 5273
gen 5274
gen 5275
gen 5276
gen 5277
mp 1588 5069 5278
intro 5279
imp 204 89
spec 673 5 2712
mp 5281 5282 2566
mp 186 2566 5283
intro 5284
dne 5285
intro 5286
gen 5287
gen 5288
mp 1535 5280 5289
intro 5290
+ 1704 627
= 251 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 306
all 5297
all 5298
all 5299
+ 634 112
s 5301
* 5302 5
s 5303
= 677 5304
imp 5305 89
all 5306
imp 5307 89
* 1 5304
+ 5309 127
= 17 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5308 5315
imp 5316 89
imp 5317 89
imp 5300 5318
imp 5319 89
imp 5320 89
imp 248 5321
imp 5322 89
imp 5323 89
imp 231 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
+ 1610 634
= 251 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 306
all 5338
all 5339
all 5340
+ 805 127
s 5342
* 5343 5
s 5344
= 780 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 112
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
imp 5358 89
imp 5341 5359
imp 5360 89
imp 5361 89
imp 248 5362
imp 5363 89
imp 5364 89
imp 231 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 750
+ 1870 634
= 251 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 306
all 5380
all 5381
all 5382
+ 838 127
s 5384
* 5385 5
s 5386
= 780 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 112
= 17 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
imp 5400 89
imp 5383 5401
imp 5402 89
imp 5403 89
imp 248 5404
imp 5405 89
imp 5406 89
imp 231 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 2921
all 5416
+ 2028 634
= 251 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 306
all 5423
all 5424
all 5425
+ 1704 127
s 5427
* 5428 5
s 5429
= 780 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 112
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
imp 5443 89
imp 5426 5444
imp 5445 89
imp 5446 89
imp 248 5447
imp 5448 89
imp 5449 89
imp 231 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 121
all 5459
all 5460
imp 1648 5461
spec 1523 127 2566
spec 5462 17 5463
mp 3421 5464 2566
spec 5417 1 5465
spec 5374 5 5466
= 1 590
refl 128
law 5469
subst 5468 128 112 2566 5470
subst 3669 112 128 5471 2566
mp 5332 5467 5472
mp 117 2566 5473
intro 5474
gen 5475
mp 131 2566 5476
intro 5477
dne 5478
intro 5479
intro 5480
intro 5481
gen 5482
gen 5483
gen 5484
gen 5485
mp 1531 5291 5486
intro 5487
+ 838 873
= 251 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 306
all 5494
all 5495
all 5496
+ 627 676
s 5498
* 5499 5
s 5500
= 780 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 112
= 17 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
imp 5514 89
imp 5497 5515
imp 5516 89
imp 5517 89
imp 248 5518
imp 5519 89
imp 5520 89
imp 231 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 121
all 5530
imp 1520 5531
all 5532
+ 805 0
= 251 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 306
all 5539
all 5540
all 5541
+ 262 0
s 5543
* 5544 5
s 5545
= 780 5546
imp 5547 89
all 5548
imp 5549 89
* 1 5546
+ 5551 112
= 17 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5550 5557
imp 5558 89
imp 5559 89
imp 5542 5560
imp 5561 89
imp 5562 89
imp 248 5563
imp 5564 89
imp 5565 89
imp 231 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 108
all 5575
ind 1520
= 17 1
imp 5578 121
spec 110 5 2566
spec 5579 1 5580
imp 1562 5578
imp 1397 5582
imp 3927 104
imp 2968 5584
all 5585
spec 1260 17 2566
spec 5586 5 5587
spec 5583 1 5588
mp 1256 5589 2566
+ 17 0
add0 17
law 5592
subst 4484 5591 17 5593 2566
mp 950 5590 5594
mp 104 5581 5595
intro 5596
gen 5597
mp 5576 5577 5598
+ 1704 805
= 251 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 306
all 5605
all 5606
all 5607
+ 634 262
s 5609
* 5610 5
s 5611
= 780 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 112
= 17 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
imp 5625 89
imp 5608 5626
imp 5627 89
imp 5628 89
imp 248 5629
imp 5630 89
imp 5631 89
imp 231 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
spec 1034 135 2566
= 1751 17
imp 5644 89
all 5645
imp 5646 89
= 1751 5
imp 5648 89
all 5649
imp 5650 89
imp 108 5651
imp 5647 5652
all 5653
spec 125 112 2566
spec 5654 1 5655
spec 2923 5 5656
+ 1610 838
= 251 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 306
all 5663
all 5664
all 5665
+ 805 627
s 5667
* 5668 5
s 5669
= 780 5670
imp 5671 89
all 5672
imp 5673 89
* 1 5670
+ 5675 112
= 17 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5674 5681
imp 5682 89
imp 5683 89
imp 5666 5684
imp 5685 89
imp 5686 89
imp 248 5687
imp 5688 89
imp 5689 89
imp 231 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 2921
spec 5699 1 2566
mp 5640 5700 2566
mp 750 5657 5701
s 5600
= 251 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 306
all 5708
all 5709
all 5710
s 5610
* 5712 5
s 5713
= 677 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 127
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
imp 5727 89
imp 5711 5728
imp 5729 89
imp 5730 89
imp 248 5731
imp 5732 89
imp 5733 89
imp 231 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
= 677 5670
imp 5743 89
all 5744
imp 5745 89
+ 5675 127
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5754 89
imp 5666 5755
imp 5756 89
imp 5757 89
imp 248 5758
imp 5759 89
imp 5760 89
imp 231 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
s 5658
= 251 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 306
all 5775
all 5776
all 5777
s 5668
* 5779 5
s 5780
= 780 5781
imp 5782 89
all 5783
imp 5784 89
* 1 5781
+ 5786 112
= 17 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 5785 5792
imp 5793 89
imp 5794 89
imp 5778 5795
imp 5796 89
imp 5797 89
imp 248 5798
imp 5799 89
imp 5800 89
imp 231 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 108
imp 5769 5810
+ 1870 1704
= 251 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 306
all 5817
all 5818
all 5819
s 1478
* 5821 5
s 5822
= 677 5823
imp 5824 89
all 5825
imp 5826 89
* 1 5823
+ 5828 127
= 17 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 5827 5834
imp 5835 89
imp 5836 89
imp 5820 5837
imp 5838 89
imp 5839 89
imp 248 5840
imp 5841 89
imp 5842 89
imp 231 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
s 5812
= 251 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 306
all 5857
all 5858
all 5859
s 5821
* 5861 5
s 5862
= 780 5863
imp 5864 89
all 5865
imp 5866 89
* 1 5863
+ 5868 112
= 17 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5867 5874
imp 5875 89
imp 5876 89
imp 5860 5877
imp 5878 89
imp 5879 89
imp 248 5880
imp 5881 89
imp 5882 89
imp 231 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 108
imp 5851 5892
all 5893
spec 1476 133 2566
spec 5894 1 5895
spec 5811 5 5896
mp 5640 5897 2566
+ 127 168
+ 262 249
= 5900 1
+ 17 127
+ 51 5902
= 1 3773
= 3773 1
+ 5902 51
+ 112 262
+ 5907 51
= 5908 1
+ 51 127
+ 17 5910
+ 112 216
+ 51 113
= 5912 5913
+ 127 8
+ 5 128
= 5915 5916
all 5917
spec 34 17 2566
spec 5918 51 5919
spec 5914 127 5920
+ 17 3158
+ 262 51
+ 112 5923
= 5924 113
+ 1 262
= 1774 5926
spec 15 127 2566
spec 5927 51 5928
refl 5922
law 5930
subst 5925 3158 5910 5929 5931
+ 5907 1
+ 112 1774
= 5933 5934
+ 3827 1
= 5936 5915
all 5937
spec 23 17 2566
spec 5938 127 5939
spec 5935 51 5940
subst 5909 5922 5911 5932 5941
subst 5909 5911 5903 5921 5942
s 5902
= 1 5908
+ 5902 0
s 5946
+ 5907 0
s 5948
= 5949 193
add0 5902
law 5951
refl 5947
law 5953
subst 5950 5946 5902 5952 5954
addS 5902 0
law 5956
subst 5909 5947 5944 5955 5957
refl 5906
law 5959
subst 5945 5906 5944 5958 5960
= 3773 193
spec 5927 17 5928
refl 1799
law 5964
subst 5962 133 5902 5963 5965
subst 5905 5944 5906 5961 5966
subst 5905 5906 5903 5943 5967
subst 5904 1799 5903 5968 5965
+ 51 17
+ 127 5970
+ 262 3150
= 5972 1
+ 51 133
+ 51 3772
= 5975 216
refl 5974
law 5977
subst 5976 133 5902 5963 5978
+ 262 216
+ 51 1774
= 5980 5981
+ 627 8
+ 5 1751
= 5983 5984
all 5985
spec 34 127 2566
spec 5986 51 5987
spec 5982 17 5988
subst 5973 5974 5903 5979 5989
= 5900 1774
= 249 1
= 113 3225
spec 15 17 2566
spec 5993 51 5994
= 1 3153
= 3153 1
s 5591
= 3162 193
refl 5998
law 6000
subst 5999 5591 17 5593 6001
addS 17 0
law 6003
subst 5997 5998 168 6002 6004
refl 2791
law 6006
subst 5996 2791 168 6005 6007
subst 5992 2791 5970 5995 6008
refl 5899
law 6010
subst 5991 168 5970 6009 6011
subst 5901 5971 5903 5990 6012
subst 5901 5903 1799 5969 6013
subst 3669 5899 1799 6014 2566
mp 5742 5898 6015
mp 204 5702 6016
mp 3046 2566 6017
intro 6018
gen 6019
mp 5642 5643 6020
intro 6021
dne 6022
intro 6023
gen 6024
intro 6025
gen 6026
mp 5533 5599 6027
intro 6028
gen 6029
gen 6030
mp 1524 5488 6031
intro 6032
imp 1756 89
spec 198 17 2566
mp 6034 6035 2566
spec 130 1 2566
= 3827 1
spec 3155 1 3156
subst 6038 3225 17 3574 6039
mp 114 6037 6040
intro 6041
mp 132 2566 6042
intro 6043
gen 6044
mp 1033 3108 6045
intro 6046
dne 6047
mp 117 2566 6048
intro 6049
gen 6050
mp 3086 6036 6051
intro 6052
dne 6053
mp 108 2566 6054
intro 6055
= 1 17
spec 1063 5 2566
subst 3669 17 0 2566 2566
mp 4887 6058 6059
refl 5
law 6061
subst 6057 5 0 6060 6062
spec 97 1 2566
subst 204 0 5 6063 6064
mp 108 2566 6065
intro 6066
mp 6034 6056 6067
intro 6068
dne 6069
intro 6070
intro 6071
gen 6072
gen 6073
gen 6074
mp 1477 6033 6075
intro 6076
s 2155
+ 6078 1
= 6079 1436
imp 6080 89
all 6081
imp 6082 89
+ 1441 2155
= 17 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6083 6089
imp 6090 89
imp 6091 89
imp 1433 6092
imp 6093 89
imp 6094 89
imp 248 6095
imp 6096 89
imp 6097 89
imp 231 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 3487 104
imp 4267 6107
= 780 4349
imp 6109 89
all 6110
imp 6111 89
+ 4354 112
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
imp 4347 6121
imp 6122 89
imp 6123 89
imp 248 6124
imp 6125 89
imp 6126 89
imp 231 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 104
imp 4377 6136
all 6137
spec 1260 250 2566
spec 6138 1 6139
spec 6108 18 6140
mp 1464 6141 2566
+ 627 112
s 6143
+ 6144 1
= 6145 3459
imp 6146 89
all 6147
imp 6148 89
+ 3464 6143
= 17 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
imp 6157 89
imp 3456 6158
imp 6159 89
imp 6160 89
imp 248 6161
imp 6162 89
imp 6163 89
imp 231 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 3006 6172
imp 1743 6173
= 1337 4349
imp 6175 89
all 6176
imp 6177 89
+ 4354 1335
= 17 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6178 6184
imp 6185 89
imp 6186 89
imp 4347 6187
imp 6188 89
imp 6189 89
imp 248 6190
imp 6191 89
imp 6192 89
imp 231 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 1693 6201
imp 5120 6202
all 6203
spec 1368 112 2566
spec 6204 17 6205
spec 6174 5 6206
mp 1397 6207 2566
mp 1424 6208 2566
mp 6106 6142 6209
intro 6210
intro 6211
intro 6212
gen 6213
gen 6214
gen 6215
gen 6216
mp 1472 6077 6217
intro 6218
= 963 1436
imp 6220 89
all 6221
imp 6222 89
+ 1441 961
= 17 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6223 6229
imp 6230 89
imp 6231 89
imp 1433 6232
imp 6233 89
imp 6234 89
imp 248 6235
imp 6236 89
imp 6237 89
imp 231 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 1562 6247
imp 6248 89
imp 6249 89
all 6250
= 963 3459
imp 6252 89
all 6253
imp 6254 89
+ 3464 961
= 17 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6255 6261
imp 6262 89
imp 6263 89
imp 3456 6264
imp 6265 89
imp 6266 89
imp 248 6267
imp 6268 89
imp 6269 89
imp 231 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 3927 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 1213 6284
spec 1003 17 2566
spec 6285 1 6286
mp 1325 6287 2566
s 5907
+ 6289 1
= 6290 3459
imp 6291 89
all 6292
imp 6293 89
+ 3464 5907
= 17 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6294 6300
imp 6301 89
imp 6302 89
imp 3456 6303
imp 6304 89
imp 6305 89
imp 248 6306
imp 6307 89
imp 6308 89
imp 231 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 1648 104
imp 5120 6318
all 6319
spec 1260 112 2566
spec 6320 1 6321
spec 5585 17 6322
mp 1562 2566 2566
intro 6324
intro 6325
mp 6248 2566 6326
intro 6327
dne 6328
mp 1562 6323 6329
mp 1397 6330 2566
mp 6246 2566 2566
intro 6332
intro 6333
mp 6248 2566 6334
intro 6335
dne 6336
subst 6317 1 17 6331 6337
mp 6106 2566 6338
intro 6339
gen 6340
mp 6251 6288 6341
intro 6342
dne 6343
intro 6344
intro 6345
gen 6346
gen 6347
gen 6348
mp 1369 6219 6349
intro 6350
spec 1332 1 2566
mp 1260 2566 2566
intro 6353
intro 6354
mp 1331 6352 6355
intro 6356
dne 6357
gen 6358
mp 1334 6351 6359
intro 6360
imp 3390 104
imp 3737 6362
all 6363
all 6364
imp 6365 89
imp 1329 6366
imp 6367 89
imp 1332 6368
all 6369
imp 1062 104
imp 4887 6371
all 6372
all 6373
= 677 235
imp 6375 89
all 6376
imp 6377 89
+ 240 127
= 17 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6378 6384
imp 6385 89
imp 6386 89
imp 338 6387
imp 6388 89
imp 6389 89
imp 248 6390
imp 6391 89
imp 6392 89
imp 231 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 1091 104
imp 6401 6402
all 6403
all 6404
imp 6405 89
imp 6374 6406
imp 6407 89
ind 1332
spec 1063 1 2566
mp 1062 6410 2566
subst 3691 1 0 6411 3695
mp 4887 6058 2566
subst 5578 0 1 6412 6413
intro 6414
intro 6415
gen 6416
gen 6417
mp 6374 2566 6418
spec 1093 5 2566
mp 6401 6420 2566
subst 5578 51 1 3696 6421
intro 6422
intro 6423
gen 6424
gen 6425
mp 6405 6419 6426
intro 6427
mp 6408 6409 6428
mp 1329 2566 2566
intro 6430
intro 6431
mp 1331 2566 6432
intro 6433
dne 6434
mp 1329 2566 6435
= 112 8
imp 6437 89
imp 3006 6438
imp 6439 89
imp 6440 89
imp 2968 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 1693 1215
imp 6449 89
imp 6450 89
imp 5120 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 1464 6459
spec 1228 17 2566
spec 6460 5 6461
mp 3737 6462 2566
= 112 17
= 677 1880
imp 6465 89
all 6466
imp 6467 89
+ 1885 127
= 17 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 6476 89
imp 1878 6477
imp 6478 89
imp 6479 89
imp 248 6480
imp 6481 89
imp 6482 89
imp 231 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
= 127 8
imp 6492 89
imp 1953 6493
imp 6494 89
imp 6495 89
imp 6491 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
= 1370 3459
imp 6504 89
all 6505
imp 6506 89
+ 3464 262
= 17 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6507 6513
imp 6514 89
imp 6515 89
imp 3456 6516
imp 6517 89
imp 6518 89
imp 248 6519
imp 6520 89
imp 6521 89
imp 231 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
= 677 2039
imp 6531 89
all 6532
imp 6533 89
+ 2044 127
= 17 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6534 6540
imp 6541 89
imp 6542 89
imp 2036 6543
imp 6544 89
imp 6545 89
imp 248 6546
imp 6547 89
imp 6548 89
imp 231 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 2113 1215
imp 6558 89
imp 6559 89
imp 6557 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6135 6568
spec 1228 127 2566
spec 6569 17 6570
mp 6530 6571 2566
= 127 112
= 262 127
= 627 1
= 1335 1
= 1 262
refl 127
law 6578
subst 6577 127 8 2566 6579
= 3225 18
= 1 127
= 1713 1880
imp 6583 89
all 6584
imp 6585 89
+ 1885 627
= 17 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6586 6592
imp 6593 89
imp 6594 89
imp 1878 6595
imp 6596 89
imp 6597 89
imp 248 6598
imp 6599 89
imp 6600 89
imp 231 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
= 1694 2039
imp 6610 89
all 6611
imp 6612 89
+ 2044 634
= 17 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6613 6619
imp 6620 89
imp 6621 89
imp 2036 6622
imp 6623 89
imp 6624 89
imp 248 6625
imp 6626 89
imp 6627 89
imp 231 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
= 127 1
imp 2067 6637
imp 6636 6638
= 677 2215
imp 6640 89
all 6641
imp 6642 89
+ 2220 127
= 17 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6643 6649
imp 6650 89
imp 6651 89
imp 2213 6652
imp 6653 89
imp 6654 89
imp 248 6655
imp 6656 89
imp 6657 89
imp 231 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 2243 104
imp 6666 6667
all 6668
all 6669
= 677 2261
imp 6671 89
all 6672
imp 6673 89
+ 2266 127
= 17 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
imp 6682 89
imp 2258 6683
imp 6684 89
imp 6685 89
imp 248 6686
imp 6687 89
imp 6688 89
imp 231 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 2289 104
imp 6697 6698
all 6699
all 6700
imp 6701 89
imp 6670 6702
mp 6670 2566 2566
intro 6704
intro 6705
mp 6703 2566 6706
intro 6707
dne 6708
spec 6669 112 6709
spec 6639 5 6710
mp 6609 6711 2566
mp 6491 6712 2566
refl 112
law 6714
subst 6582 112 5 6713 6715
= 25 18
= 1370 1925
imp 6718 89
all 6719
imp 6720 89
+ 1930 262
= 17 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
imp 6729 89
imp 1923 6730
imp 6731 89
imp 6732 89
imp 248 6733
imp 6734 89
imp 6735 89
imp 231 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
= 1713 2085
imp 6745 89
all 6746
imp 6747 89
+ 2090 627
= 17 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
imp 6756 89
imp 2082 6757
imp 6758 89
imp 6759 89
imp 248 6760
imp 6761 89
imp 6762 89
imp 231 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
= 112 1
imp 2113 6772
imp 6771 6773
mp 6701 2566 2566
intro 6775
intro 6776
mp 6703 2566 6777
intro 6778
dne 6779
spec 6700 17 6780
spec 6774 1 6781
mp 6744 6782 2566
mp 1953 6783 2566
subst 3282 17 1 6784 3573
refl 8
law 6786
subst 6717 1 17 6785 6787
subst 6581 5 112 6716 6788
subst 6576 8 127 6580 6789
subst 6575 1748 127 6790 2566
intro 6791
mp 6492 2566 2566
intro 6793
intro 6794
mp 6494 2566 6795
intro 6796
dne 6797
mp 6492 6792 6798
intro 6799
mp 1953 2566 2566
intro 6801
intro 6802
mp 6494 2566 6803
intro 6804
dne 6805
mp 1953 6800 6806
intro 6807
mp 6495 2566 2566
intro 6809
intro 6810
mp 6497 2566 6811
intro 6812
dne 6813
mp 6495 6808 6814
intro 6815
mp 6491 2566 2566
intro 6817
intro 6818
mp 6497 2566 6819
intro 6820
dne 6821
mp 6491 6816 6822
intro 6823
mp 6498 6824 2566
mp 6574 2566 6825
intro 6826
gen 6827
mp 6500 2566 6828
intro 6829
dne 6830
mp 6573 2566 6831
intro 6832
gen 6833
mp 6503 6572 6834
intro 6835
dne 6836
intro 6837
mp 6437 2566 2566
intro 6839
intro 6840
mp 6439 2566 6841
intro 6842
dne 6843
mp 6437 6838 6844
intro 6845
mp 3006 2566 2566
intro 6847
intro 6848
mp 6439 2566 6849
intro 6850
dne 6851
mp 3006 6846 6852
intro 6853
mp 6440 2566 2566
intro 6855
intro 6856
mp 6442 2566 6857
intro 6858
dne 6859
mp 6440 6854 6860
intro 6861
mp 2968 2566 2566
intro 6863
intro 6864
mp 6442 2566 6865
intro 6866
dne 6867
mp 2968 6862 6868
intro 6869
mp 6443 6870 2566
mp 6464 2566 6871
intro 6872
gen 6873
mp 6445 2566 6874
intro 6875
dne 6876
mp 37 2566 6877
intro 6878
gen 6879
mp 6448 6463 6880
intro 6881
dne 6882
intro 6883
intro 6884
gen 6885
gen 6886
mp 6365 6436 6887
intro 6888
intro 6889
gen 6890
mp 6370 6429 6891
mp 1333 6361 6892
intro 6893
imp 6448 89
imp 1693 6493
imp 6896 89
imp 6897 89
imp 5120 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
* 678 17
s 6907
= 7 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 5
= 112 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
imp 6921 89
all 6922
= 262 388
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 377 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
all 6933
spec 405 5 2566
spec 6934 1 6935
spec 403 112 6936
= 262 8
imp 6938 89
imp 1953 6939
imp 6940 89
imp 6941 89
imp 6491 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
* 1183 112
s 6951
= 7 6952
imp 6953 89
all 6954
imp 6955 89
* 1 6952
+ 6957 5
= 127 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
imp 6965 89
all 6966
imp 862 89
all 6968
imp 6969 89
= 627 388
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 377 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
all 6980
spec 405 17 2566
spec 6981 5 6982
spec 6970 676 6983
= 627 8
imp 6985 89
imp 2113 6986
imp 6987 89
imp 6988 89
imp 6557 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
= 1370 1880
imp 6998 89
all 6999
imp 7000 89
+ 1885 262
= 17 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7001 7007
imp 7008 89
imp 7009 89
imp 1878 7010
imp 7011 89
imp 7012 89
imp 248 7013
imp 7014 89
imp 7015 89
imp 231 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
= 262 25
imp 7025 89
imp 1953 7026
imp 7027 89
imp 7028 89
imp 7024 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
spec 6995 5 2566
spec 7032 1 2566
= 262 224
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 222 7041
imp 7042 89
= 262 241
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 239 7048
imp 7049 89
= 805 264
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 261 7055
imp 7056 89
= 805 279
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 277 7062
imp 7063 89
= 805 297
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 295 7069
imp 7070 89
imp 7064 7071
imp 7057 7072
imp 1708 7073
all 7074
all 7075
all 7076
= 262 3905
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 3904 7082
imp 7083 89
imp 7084 89
imp 7077 7085
imp 7086 89
imp 7087 89
imp 7050 7088
imp 7089 89
imp 7090 89
imp 7043 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
spec 5118 112 2566
* 51 112
s 7098
= 216 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 0
= 127 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
* 232 112
s 7113
= 233 7114
imp 7115 89
all 7116
imp 7117 89
* 1 7114
+ 7119 51
= 127 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7118 7125
imp 7126 89
* 249 627
s 7128
= 169 7129
imp 7130 89
all 7131
imp 7132 89
* 1 7129
+ 7134 17
= 634 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7133 7140
imp 7141 89
* 250 627
s 7143
= 7 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 5
= 634 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
* 289 627
s 7158
= 288 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 18
= 634 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
imp 7157 7172
imp 7142 7173
imp 1138 7174
all 7175
all 7176
all 7177
* 1143 112
s 7179
= 169 7180
imp 7181 89
all 7182
imp 7183 89
* 1 7180
+ 7185 17
= 127 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7184 7191
imp 7192 89
imp 7193 89
imp 7178 7194
imp 7195 89
imp 7196 89
imp 7127 7197
imp 7198 89
imp 7199 89
imp 7112 7200
imp 7201 89
spec 7094 17 2566
mp 7112 2566 2566
mp 7127 2566 2566
+ 882 1
= 7206 2083
imp 7207 89
all 7208
imp 7209 89
* 676 634
s 7211
= 780 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 112
= 805 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
* 882 634
s 7226
= 7 7227
imp 7228 89
all 7229
imp 7230 89
* 1 7227
+ 7232 5
= 805 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7231 7238
imp 7239 89
+ 3804 1
* 1104 634
s 7242
= 7241 7243
imp 7244 89
all 7245
imp 7246 89
* 1 7243
+ 7248 135
= 805 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7247 7254
imp 7255 89
imp 7240 7256
imp 7225 7257
imp 7210 7258
+ 964 1
= 7260 2259
imp 7261 89
all 7262
imp 7263 89
* 678 805
s 7265
= 169 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 17
= 838 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
* 964 805
s 7280
= 7 7281
imp 7282 89
all 7283
imp 7284 89
* 1 7281
+ 7286 5
= 838 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7285 7292
imp 7293 89
* 965 805
s 7295
= 288 7296
imp 7297 89
all 7298
imp 7299 89
* 1 7296
+ 7301 18
= 838 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7300 7307
imp 7308 89
imp 7294 7309
imp 7279 7310
imp 7264 7311
all 7312
= 251 2420
imp 7314 89
all 7315
imp 7316 89
* 249 838
s 7318
= 169 7319
imp 7320 89
all 7321
imp 7322 89
* 1 7319
+ 7324 17
= 1704 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7323 7330
imp 7331 89
* 250 838
s 7333
= 7 7334
imp 7335 89
all 7336
imp 7337 89
* 1 7334
+ 7339 5
= 1704 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
* 289 838
s 7348
= 288 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 18
= 1704 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
imp 7347 7362
imp 7332 7363
imp 7317 7364
all 7365
all 7366
spec 7367 17 2566
spec 7313 5 7368
spec 7259 1 7369
= 2334 1425
imp 7371 89
all 7372
imp 7373 89
= 7206 1704
imp 7375 89
all 7376
imp 7377 89
= 2494 5
imp 7379 89
all 7380
imp 7381 89
= 7206 5
imp 7383 89
all 7384
imp 7385 89
imp 7382 7386
imp 7378 7387
= 7260 17
imp 7389 89
all 7390
imp 7391 89
= 7260 5
imp 7393 89
all 7394
imp 7395 89
imp 108 7396
imp 7392 7397
all 7398
spec 125 4455 2566
spec 7399 805 7400
spec 7388 952 7401
mp 1138 7402 2566
= 2114 1425
imp 7404 89
all 7405
imp 7406 89
= 2334 1174
imp 7408 89
all 7409
imp 7410 89
= 2494 2037
imp 7412 89
all 7413
imp 7414 89
imp 2294 7382
imp 7415 7416
= 2549 17
imp 7418 89
all 7419
imp 7420 89
= 2549 5
imp 7422 89
all 7423
imp 7424 89
imp 108 7425
imp 7421 7426
all 7427
spec 125 805 2566
spec 7428 951 7429
spec 7417 952 7430
spec 102 805 2566
mp 7411 7431 7432
= 2114 1174
imp 7434 89
all 7435
imp 7436 89
= 2290 2037
imp 7438 89
all 7439
imp 7440 89
imp 2294 2294
imp 7441 7442
= 2451 17
imp 7444 89
all 7445
imp 7446 89
imp 108 2455
imp 7447 7448
all 7449
spec 125 951 2566
spec 7450 951 7451
spec 7443 952 7452
spec 92 951 2566
mp 7437 7453 7454
spec 102 951 2566
mp 7407 7455 7456
mp 7407 7433 7457
mp 7374 7403 7458
mp 1429 7370 7459
mp 7142 7460 2566
mp 7157 7461 2566
intro 7462
intro 7463
intro 7464
gen 7465
gen 7466
gen 7467
mp 7178 2566 7468
mp 7193 7469 2566
intro 7470
mp 7196 7205 7471
intro 7472
mp 7199 7204 7473
intro 7474
mp 7202 7203 7475
intro 7476
mp 7096 7097 7477
intro 7478
mp 5120 2566 7479
imp 2972 7073
all 7481
all 7482
all 7483
= 169 2978
imp 7485 89
all 7486
imp 7487 89
+ 2983 17
= 262 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7488 7494
imp 7495 89
imp 7496 89
imp 7484 7497
imp 7498 89
imp 7499 89
imp 7050 7500
imp 7501 89
imp 7502 89
imp 7043 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
spec 1691 112 2566
imp 1178 7174
all 7510
all 7511
all 7512
imp 7513 6966
imp 7514 89
imp 7515 89
imp 7127 7516
imp 7517 89
imp 7518 89
imp 7112 7519
imp 7520 89
spec 7506 17 2566
= 7206 2037
imp 7523 89
all 7524
imp 7525 89
imp 2294 7386
imp 7526 7527
spec 7399 951 7400
spec 7528 952 7529
mp 1178 7530 2566
mp 7407 7531 7456
mp 1429 7370 7532
mp 7142 7533 2566
mp 7157 7534 2566
intro 7535
intro 7536
intro 7537
gen 7538
gen 7539
gen 7540
mp 7513 2566 7541
mp 6965 7542 2566
intro 7543
mp 7515 7205 7544
intro 7545
mp 7518 7204 7546
intro 7547
mp 7521 7522 7548
intro 7549
mp 7508 7509 7550
intro 7551
mp 1693 2566 7552
* 1434 112
s 7554
= 288 7555
imp 7556 89
all 7557
imp 7558 89
* 1 7555
+ 7560 18
= 127 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7559 7566
imp 7567 89
= 1370 7555
imp 7569 89
all 7570
imp 7571 89
+ 7560 262
= 127 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7572 7578
imp 7579 89
* 3457 127
s 7581
= 1713 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 627
= 262 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
= 7 7582
imp 7596 89
all 7597
imp 7598 89
+ 7587 5
= 262 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7599 7605
imp 7606 89
imp 7607 4638
imp 7595 7608
* 4049 262
s 7610
= 169 7611
imp 7612 89
all 7613
imp 7614 89
* 1 7611
+ 7616 17
= 627 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
= 7 7611
imp 7625 89
all 7626
imp 7627 89
+ 7616 5
= 627 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7628 7634
imp 7635 89
imp 7636 104
imp 7624 7637
all 7638
= 7 7129
imp 7640 89
all 7641
imp 7642 89
+ 7134 5
= 634 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7643 7649
imp 7650 89
imp 7651 104
imp 7142 7652
all 7653
all 7654
= 805 732
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 731 7660
imp 7661 89
imp 7662 104
imp 7057 7663
all 7664
all 7665
all 7666
spec 745 112 2566
spec 7667 17 7668
spec 7655 964 7669
spec 7639 127 7670
spec 7609 8 7671
mp 7580 7672 2566
+ 1183 1
= 7674 1183
imp 7675 89
all 7676
imp 7677 89
+ 1095 1
= 7679 1095
imp 7680 89
all 7681
imp 7682 89
* 873 127
s 7684
= 780 7685
imp 7686 89
all 7687
imp 7688 89
* 1 7685
+ 7690 112
= 262 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7689 7696
imp 7697 89
* 1095 127
s 7699
= 7 7700
imp 7701 89
all 7702
imp 7703 89
* 1 7700
+ 7705 5
= 262 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7704 7711
imp 7712 89
= 7241 7582
imp 7714 89
all 7715
imp 7716 89
+ 7587 135
= 262 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7717 7723
imp 7724 89
imp 7713 7725
imp 7698 7726
imp 7683 7727
+ 952 1
= 7729 952
imp 7730 89
all 7731
imp 7732 89
* 951 262
s 7734
= 169 7735
imp 7736 89
all 7737
imp 7738 89
* 1 7735
+ 7740 17
= 627 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7739 7746
imp 7747 89
* 952 262
s 7749
= 7 7750
imp 7751 89
all 7752
imp 7753 89
* 1 7750
+ 7755 5
= 627 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7754 7761
imp 7762 89
= 288 7611
imp 7764 89
all 7765
imp 7766 89
+ 7616 18
= 627 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7767 7773
imp 7774 89
imp 7763 7775
imp 7748 7776
imp 7733 7777
all 7778
imp 1429 7174
all 7780
all 7781
spec 7782 262 2566
spec 7779 5 7783
spec 7728 1 7784
spec 92 964 2566
mp 7678 7785 7786
mp 7193 7787 2566
mp 6965 7788 2566
mp 7568 7673 7789
mp 6492 7553 7790
intro 7791
mp 6897 7480 7792
intro 7793
mp 6900 7036 7794
intro 7795
mp 7034 7035 7796
intro 7797
mp 6997 2566 7798
intro 7799
gen 7800
mp 6967 6984 7801
intro 7802
dne 7803
mp 6950 2566 7804
intro 7805
gen 7806
mp 6923 6937 7807
intro 7808
dne 7809
intro 7810
mp 1119 2566 2566
intro 7812
intro 7813
mp 1121 2566 7814
intro 7815
dne 7816
mp 1119 7811 7817
intro 7818
mp 1103 2566 2566
intro 7820
intro 7821
mp 1121 2566 7822
intro 7823
dne 7824
mp 1103 7819 7825
intro 7826
mp 1122 2566 2566
intro 7828
intro 7829
mp 1124 2566 7830
intro 7831
dne 7832
mp 1122 7827 7833
intro 7834
mp 248 2566 2566
intro 7836
intro 7837
mp 1124 2566 7838
intro 7839
dne 7840
mp 248 7835 7841
intro 7842
mp 1125 2566 2566
intro 7844
intro 7845
mp 1127 2566 7846
intro 7847
dne 7848
mp 1125 7843 7849
intro 7850
mp 231 2566 2566
intro 7852
intro 7853
mp 1127 2566 7854
intro 7855
dne 7856
mp 231 7851 7857
intro 7858
mp 1128 7859 2566
mp 6906 2566 7860
intro 7861
gen 7862
mp 1130 2566 7863
intro 7864
dne 7865
mp 6895 2566 7866
intro 7867
gen 7868
mp 1133 2566 7869
intro 7870
dne 7871
intro 7872
gen 7873
gen 7874
mp 1229 6894 7875
intro 7876
= 5 51
= 17 51
* 232 17
s 7880
= 677 7881
imp 7882 89
all 7883
imp 7884 89
* 1 7881
+ 7886 127
= 112 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7885 7892
imp 7893 89
= 7 7881
imp 7895 89
all 7896
imp 7897 89
+ 7886 5
= 112 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7898 7904
imp 7905 89
imp 7906 6772
imp 7894 7907
= 169 7114
imp 7909 89
all 7910
imp 7911 89
+ 7119 17
= 127 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7912 7918
imp 7919 89
= 7 7114
imp 7921 89
all 7922
imp 7923 89
+ 7119 5
= 127 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7924 7930
imp 7931 89
imp 7932 104
imp 7920 7933
all 7934
= 627 264
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 261 7940
imp 7941 89
= 627 732
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 731 7947
imp 7948 89
imp 7949 104
imp 7942 7950
all 7951
all 7952
all 7953
spec 745 5 2566
spec 7954 1 7955
spec 743 51 7956
spec 7935 17 7957
spec 7908 51 7958
mp 1076 7959 2566
mp 248 7960 2566
intro 7961
mp 1076 2566 2566
intro 7963
intro 7964
mp 1078 2566 7965
intro 7966
dne 7967
mp 1076 7962 7968
intro 7969
mp 338 2566 2566
intro 7971
intro 7972
mp 1078 2566 7973
intro 7974
dne 7975
mp 338 7970 7976
intro 7977
mp 1079 2566 2566
intro 7979
intro 7980
mp 1081 2566 7981
intro 7982
dne 7983
mp 1079 7978 7984
intro 7985
mp 1081 2566 7838
intro 7987
dne 7988
mp 248 7986 7989
intro 7990
mp 1082 2566 2566
intro 7992
intro 7993
mp 1084 2566 7994
intro 7995
dne 7996
mp 1082 7991 7997
intro 7998
mp 1084 2566 7854
intro 8000
dne 8001
mp 231 7999 8002
intro 8003
mp 1085 8004 2566
mp 7879 2566 8005
intro 8006
gen 8007
mp 1087 2566 8008
intro 8009
dne 8010
mp 7878 2566 8011
intro 8012
gen 8013
mp 1090 2566 8014
intro 8015
dne 8016
intro 8017
gen 8018
mp 1094 7877 8019
intro 8020
= 5 0
* 51 17
s 8023
= 677 8024
imp 8025 89
all 8026
imp 8027 89
* 1 8024
+ 8029 127
= 112 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8028 8035
imp 8036 89
= 7 8024
imp 8038 89
all 8039
imp 8040 89
+ 8029 5
= 112 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8041 8047
imp 8048 89
imp 8049 6772
imp 8037 8050
= 169 7099
imp 8052 89
all 8053
imp 8054 89
+ 7104 17
= 127 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 8055 8061
imp 8062 89
= 7 7099
imp 8064 89
all 8065
imp 8066 89
+ 7104 5
= 127 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
imp 8075 104
imp 8063 8076
all 8077
spec 743 0 7956
spec 8078 17 8079
spec 8051 0 8080
mp 1047 8081 2566
mp 231 8082 2566
intro 8083
mp 1047 2566 2566
intro 8085
intro 8086
mp 1049 2566 8087
intro 8088
dne 8089
mp 1047 8084 8090
intro 8091
mp 310 2566 2566
intro 8093
intro 8094
mp 1049 2566 8095
intro 8096
dne 8097
mp 310 8092 8098
intro 8099
mp 1050 2566 2566
intro 8101
intro 8102
mp 1052 2566 8103
intro 8104
dne 8105
mp 1050 8100 8106
intro 8107
mp 1052 2566 7838
intro 8109
dne 8110
mp 248 8108 8111
intro 8112
mp 1053 2566 2566
intro 8114
intro 8115
mp 1055 2566 8116
intro 8117
dne 8118
mp 1053 8113 8119
intro 8120
mp 1055 2566 7854
intro 8122
dne 8123
mp 231 8121 8124
intro 8125
mp 1056 8126 2566
mp 1756 2566 8127
intro 8128
gen 8129
mp 1058 2566 8130
intro 8131
dne 8132
mp 8022 2566 8133
intro 8134
gen 8135
mp 1061 2566 8136
intro 8137
dne 8138
intro 8139
gen 8140
mp 1064 8021 8141
intro 8142
imp 1034 1007
all 8144
imp 1062 89
all 8146
imp 8147 89
ind 1034
spec 8146 0 2566
mp 325 8150 2566
intro 8151
mp 8148 8149 8152
spec 1007 1 2566
intro 8154
gen 8155
mp 8145 8153 8156
mp 1035 8143 8157
intro 8158
imp 1134 89
all 8160
imp 8161 89
imp 1007 8162
all 8163
imp 1091 89
all 8165
imp 8166 89
ind 1007
spec 8165 51 2566
mp 353 8169 2566
intro 8170
mp 8167 8168 8171
imp 3390 89
all 8173
imp 8174 89
imp 6251 89
imp 1325 8176
spec 1003 5 2566
spec 8177 1 8178
mp 912 8179 2566
imp 1464 89
all 8181
imp 8182 89
spec 8181 13 2566
mp 995 2566 2566
intro 8185
intro 8186
mp 997 2566 8187
intro 8188
dne 8189
mp 995 8184 8190
intro 8191
mp 8183 2566 8192
intro 8193
gen 8194
mp 1000 8180 8195
intro 8196
dne 8197
mp 8175 2566 8198
intro 8199
gen 8200
mp 1006 2566 8201
intro 8202
dne 8203
intro 8204
gen 8205
mp 8164 8172 8206
mp 1008 8159 8207
intro 8208
= 6290 1436
imp 8210 89
all 8211
imp 8212 89
+ 1441 5907
= 17 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 8213 8219
imp 8220 89
imp 8221 89
imp 1433 8222
imp 8223 89
imp 8224 89
imp 248 8225
imp 8226 89
imp 8227 89
imp 231 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 1562 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
+ 112 627
s 8243
+ 8244 1
= 8245 3459
imp 8246 89
all 8247
imp 8248 89
+ 3464 8243
= 17 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 8249 8255
imp 8256 89
imp 8257 89
imp 3456 8258
imp 8259 89
imp 8260 89
imp 248 8261
imp 8262 89
imp 8263 89
imp 231 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 3927 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
s 4030
+ 8279 1
= 8280 4349
imp 8281 89
all 8282
imp 8283 89
+ 4354 4030
= 17 8285
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 8284 8290
imp 8291 89
imp 8292 89
imp 4347 8293
imp 8294 89
imp 8295 89
imp 248 8296
imp 8297 89
imp 8298 89
imp 231 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 1648 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
spec 8311 1 2566
= 127 224
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 222 8319
imp 8320 89
= 127 241
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 239 8326
imp 8327 89
= 634 264
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 261 8333
imp 8334 89
= 634 279
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 277 8340
imp 8341 89
= 634 297
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 295 8347
imp 8348 89
imp 8342 8349
imp 8335 8350
imp 1138 8351
all 8352
all 8353
all 8354
= 169 1145
imp 8356 89
all 8357
imp 8358 89
+ 1150 17
= 127 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8359 8365
imp 8366 89
imp 8367 89
imp 8355 8368
imp 8369 89
imp 8370 89
imp 8328 8371
imp 8372 89
imp 8373 89
imp 8321 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
spec 3925 17 2566
= 216 8024
imp 8381 89
all 8382
imp 8383 89
+ 8029 0
= 112 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8384 8390
imp 8391 89
= 233 7881
imp 8393 89
all 8394
imp 8395 89
+ 7886 51
= 112 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8396 8402
imp 8403 89
= 169 514
imp 8405 89
all 8406
imp 8407 89
* 1 514
+ 8409 17
= 627 8410
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 8408 8415
imp 8416 89
* 250 262
s 8418
= 7 8419
imp 8420 89
all 8421
imp 8422 89
* 1 8419
+ 8424 5
= 627 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8423 8430
imp 8431 89
* 289 262
s 8433
= 288 8434
imp 8435 89
all 8436
imp 8437 89
* 1 8434
+ 8439 18
= 627 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8438 8445
imp 8446 89
imp 8432 8447
imp 8417 8448
imp 916 8449
all 8450
all 8451
all 8452
imp 8453 6922
imp 8454 89
imp 8455 89
imp 8404 8456
imp 8457 89
imp 8458 89
imp 8392 8459
imp 8460 89
spec 8377 5 2566
mp 8392 2566 2566
mp 8404 2566 2566
= 7206 1174
imp 8465 89
all 8466
imp 8467 89
* 676 627
s 8469
= 780 8470
imp 8471 89
all 8472
imp 8473 89
* 1 8470
+ 8475 112
= 634 8476
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 8474 8481
imp 8482 89
* 882 627
s 8484
= 7 8485
imp 8486 89
all 8487
imp 8488 89
* 1 8485
+ 8490 5
= 634 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 8489 8496
imp 8497 89
* 1104 627
s 8499
= 7241 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 135
= 634 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
imp 8498 8513
imp 8483 8514
imp 8468 8515
= 7260 2037
imp 8517 89
all 8518
imp 8519 89
* 678 634
s 8521
= 169 8522
imp 8523 89
all 8524
imp 8525 89
* 1 8522
+ 8527 17
= 805 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8526 8533
imp 8534 89
* 964 634
s 8536
= 7 8537
imp 8538 89
all 8539
imp 8540 89
* 1 8537
+ 8542 5
= 805 8543
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
imp 8541 8548
imp 8549 89
* 965 634
s 8551
= 288 8552
imp 8553 89
all 8554
imp 8555 89
* 1 8552
+ 8557 18
= 805 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8556 8563
imp 8564 89
imp 8550 8565
imp 8535 8566
imp 8520 8567
all 8568
* 249 805
s 8570
= 169 8571
imp 8572 89
all 8573
imp 8574 89
* 1 8571
+ 8576 17
= 838 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 8575 8582
imp 8583 89
* 250 805
s 8585
= 7 8586
imp 8587 89
all 8588
imp 8589 89
* 1 8586
+ 8591 5
= 838 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8590 8597
imp 8598 89
* 289 805
s 8600
= 288 8601
imp 8602 89
all 8603
imp 8604 89
* 1 8601
+ 8606 18
= 838 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8605 8612
imp 8613 89
imp 8599 8614
imp 8584 8615
imp 1659 8616
all 8617
all 8618
spec 8619 17 2566
spec 8569 5 8620
spec 8516 1 8621
= 2158 951
imp 8623 89
all 8624
imp 8625 89
= 7206 838
imp 8627 89
all 8628
imp 8629 89
= 2334 5
imp 8631 89
all 8632
imp 8633 89
imp 8634 7386
imp 8630 8635
spec 7399 634 7400
spec 8636 873 8637
mp 916 8638 2566
spec 102 634 2566
mp 8626 8639 8640
mp 1264 8622 8641
mp 8417 8642 2566
mp 8432 8643 2566
intro 8644
intro 8645
intro 8646
gen 8647
gen 8648
gen 8649
mp 8453 2566 8650
mp 6921 8651 2566
intro 8652
mp 8455 8464 8653
intro 8654
mp 8458 8463 8655
intro 8656
mp 8461 8462 8657
intro 8658
mp 8379 8380 8659
intro 8660
mp 3927 2566 8661
= 169 1425
imp 8663 89
all 8664
imp 8665 89
imp 643 395
imp 8666 8667
all 8668
all 8669
imp 8670 89
imp 8257 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
= 169 2083
imp 8679 89
all 8680
imp 8681 89
imp 8682 815
all 8683
all 8684
imp 8685 89
imp 6120 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 847 395
imp 798 8695
all 8696
all 8697
imp 8698 89
imp 794 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
all 8707
= 1704 807
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 804 8713
imp 8714 89
imp 8715 395
imp 798 8716
all 8717
all 8718
imp 8719 89
imp 794 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
all 8728
all 8729
spec 830 17 2566
spec 8730 5 8731
spec 8708 882 8732
spec 8694 3225 8733
+ 127 634
s 8735
+ 8736 1
= 8737 4349
imp 8738 89
all 8739
imp 8740 89
+ 4354 8735
= 17 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8741 8747
imp 8748 89
imp 8749 89
imp 4347 8750
imp 8751 89
imp 8752 89
imp 248 8753
imp 8754 89
imp 8755 89
imp 231 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 7317 306
all 8765
all 8766
all 8767
+ 262 805
s 8769
+ 8770 1
* 4170 5
s 8772
= 8771 8773
imp 8774 89
all 8775
imp 8776 89
* 1 8773
+ 8778 8769
= 17 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8777 8784
imp 8785 89
imp 8786 89
imp 8768 8787
imp 8788 89
imp 8789 89
imp 248 8790
imp 8791 89
imp 8792 89
imp 231 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
= 112 224
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 222 8806
imp 8807 89
= 112 241
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 239 8813
imp 8814 89
= 627 279
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 277 8820
imp 8821 89
= 627 297
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 295 8827
imp 8828 89
imp 8822 8829
imp 7942 8830
imp 4343 8831
all 8832
all 8833
all 8834
= 112 8742
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8741 8840
imp 8841 89
imp 8842 89
imp 8835 8843
imp 8844 89
imp 8845 89
imp 8815 8846
imp 8847 89
imp 8848 89
imp 8808 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
spec 8799 5 2566
spec 8852 1 2566
* 51 127
s 8857
= 216 8858
imp 8859 89
all 8860
imp 8861 89
* 1 8858
+ 8863 0
= 262 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 8862 8869
imp 8870 89
= 216 1095
imp 8872 89
all 8873
imp 8874 89
= 216 952
imp 8876 89
all 8877
imp 8878 89
* 51 262
s 8880
= 7 8881
imp 8882 89
all 8883
imp 8884 89
* 1 8881
+ 8886 5
= 627 8887
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
imp 8885 8892
imp 8893 89
imp 8894 8049
imp 8879 8895
spec 8669 0 2566
spec 8896 0 8897
spec 329 1143 2566
mp 8875 8898 8899
mp 8871 8900 2566
mp 231 2566 8901
* 232 127
s 8903
= 233 8904
imp 8905 89
all 8906
imp 8907 89
* 1 8904
+ 8909 51
= 262 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8908 8915
imp 8916 89
= 233 1095
imp 8918 89
all 8919
imp 8920 89
= 233 952
imp 8922 89
all 8923
imp 8924 89
* 232 262
s 8926
= 7 8927
imp 8928 89
all 8929
imp 8930 89
* 1 8927
+ 8932 5
= 627 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8931 8938
imp 8939 89
imp 8940 7906
imp 8925 8941
spec 8669 51 2566
spec 8942 51 8943
= 216 873
imp 8945 89
all 8946
imp 8947 89
imp 414 3265
spec 175 51 2566
spec 8949 1143 8950
spec 329 627 2566
mp 8948 8951 8952
mp 8921 8944 8953
mp 8917 8954 2566
mp 248 2566 8955
= 17 838
imp 8957 89
* 289 634
s 8959
= 288 8960
imp 8961 89
all 8962
imp 8963 89
* 1 8960
+ 8965 18
= 805 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 8964 8971
imp 8972 89
+ 289 1
= 8974 2083
imp 8975 89
all 8976
imp 8977 89
+ 1104 1
= 8979 2259
imp 8980 89
all 8981
imp 8982 89
* 1104 805
s 8984
= 7 8985
imp 8986 89
all 8987
imp 8988 89
* 1 8985
+ 8990 5
= 838 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 8989 8996
imp 8997 89
* 1104 262
s 8999
= 7 9000
imp 9001 89
all 9002
imp 9003 89
* 1 9000
+ 9005 5
= 627 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9004 9011
imp 9012 89
imp 8998 9013
imp 8983 9014
= 169 2420
imp 9016 89
all 9017
imp 9018 89
* 168 838
s 9020
= 7 9021
imp 9022 89
all 9023
imp 9024 89
* 1 9021
+ 9026 5
= 1704 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9025 9032
imp 9033 89
imp 9034 643
imp 9019 9035
all 9036
spec 9037 4455 2566
spec 9015 8 9038
= 8979 6
imp 9040 89
all 9041
imp 9042 89
imp 7386 9043
spec 175 4455 2566
spec 9044 1174 9045
mp 2972 9046 2566
mp 8978 9039 9047
* 250 634
s 9049
= 7 9050
imp 9051 89
all 9052
imp 9053 89
* 1 9050
+ 9055 5
= 805 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9054 9061
imp 9062 89
* 249 634
s 9064
= 169 9065
imp 9066 89
all 9067
imp 9068 89
* 1 9065
+ 9070 17
= 805 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9069 9076
imp 9077 89
= 7206 1655
imp 9079 89
all 9080
imp 9081 89
* 676 805
s 9083
= 780 9084
imp 9085 89
all 9086
imp 9087 89
* 1 9084
+ 9089 112
= 838 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 9088 9095
imp 9096 89
* 882 805
s 9098
= 7 9099
imp 9100 89
all 9101
imp 9102 89
* 1 9099
+ 9104 5
= 838 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9103 9110
imp 9111 89
= 7241 8985
imp 9113 89
all 9114
imp 9115 89
+ 8990 135
= 838 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9116 9122
imp 9123 89
imp 9112 9124
imp 9097 9125
imp 9082 9126
= 7260 1915
imp 9128 89
all 9129
imp 9130 89
* 678 838
s 9132
= 169 9133
imp 9134 89
all 9135
imp 9136 89
* 1 9133
+ 9138 17
= 1704 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9137 9144
imp 9145 89
* 964 838
s 9147
= 7 9148
imp 9149 89
all 9150
imp 9151 89
* 1 9148
+ 9153 5
= 1704 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9152 9159
imp 9160 89
* 965 838
s 9162
= 288 9163
imp 9164 89
all 9165
imp 9166 89
* 1 9163
+ 9168 18
= 1704 9169
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9167 9174
imp 9175 89
imp 9161 9176
imp 9146 9177
imp 9131 9178
all 9179
* 249 1704
s 9181
= 169 9182
imp 9183 89
all 9184
imp 9185 89
* 1 9182
+ 9187 17
= 1610 9188
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 9186 9193
imp 9194 89
* 250 1704
s 9196
= 7 9197
imp 9198 89
all 9199
imp 9200 89
* 1 9197
+ 9202 5
= 1610 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 9201 9208
imp 9209 89
* 289 1704
s 9211
= 288 9212
imp 9213 89
all 9214
imp 9215 89
* 1 9212
+ 9217 18
= 1610 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9216 9223
imp 9224 89
imp 9210 9225
imp 9195 9226
imp 2078 9227
all 9228
all 9229
spec 9230 17 2566
spec 9180 5 9231
spec 9127 1 9232
mp 2972 9233 2566
= 780 2083
imp 9235 89
all 9236
imp 9237 89
all 9037
s 2074
= 169 9240
imp 9241 89
all 9242
imp 9243 89
* 168 1704
s 9245
= 7 9246
imp 9247 89
all 9248
imp 9249 89
* 1 9246
+ 9251 5
= 1610 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9250 9257
imp 9258 89
imp 9259 814
imp 9244 9260
all 9261
all 9262
= 677 2259
imp 9264 89
all 9265
imp 9266 89
* 676 262
s 9268
= 7 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 5
= 627 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
= 7 9084
imp 9283 89
all 9284
imp 9285 89
+ 9089 5
= 838 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9286 9292
imp 9293 89
imp 9282 9294
imp 9267 9295
imp 9263 9296
s 2250
= 169 9298
imp 9299 89
all 9300
imp 9301 89
* 168 1610
s 9303
= 7 9304
imp 9305 89
all 9306
imp 9307 89
* 1 9304
+ 9309 5
= 1870 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9308 9315
imp 9316 89
imp 9317 847
imp 9302 9318
all 9319
all 9320
imp 643 9034
imp 9019 9322
imp 9321 9323
all 9324
* 168 1870
s 9326
= 7 9327
imp 9328 89
all 9329
imp 9330 89
* 1 9327
+ 9332 5
= 2028 9333
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9331 9338
imp 9339 89
imp 9340 9034
imp 626 9341
all 9342
all 9343
imp 814 9259
imp 855 9345
imp 9344 9346
all 9347
all 9348
* 168 2028
s 9350
= 7 9351
imp 9352 89
all 9353
imp 9354 89
* 1 9351
+ 9356 5
= 2205 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9355 9362
imp 9363 89
= 1610 636
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 633 9369
imp 9370 89
imp 9364 9371
imp 626 9372
all 9373
all 9374
= 838 758
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 756 9380
imp 9381 89
imp 9382 9317
imp 855 9383
imp 9375 9384
all 9385
all 9386
all 9387
* 168 2205
s 9389
= 7 9390
imp 9391 89
all 9392
imp 9393 89
* 1 9390
+ 9395 5
= 2366 9396
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 9394 9401
imp 9402 89
imp 9403 643
imp 626 9404
all 9405
all 9406
imp 862 9340
imp 855 9408
imp 9407 9409
all 9410
all 9411
all 9412
all 9413
v n16
= 9415 840
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 837 9420
imp 9421 89
imp 9422 643
imp 626 9423
all 9424
all 9425
= 2205 636
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
imp 633 9431
imp 9432 89
imp 862 9433
imp 855 9434
imp 9426 9435
all 9436
all 9437
all 9438
all 9439
all 9440
spec 871 634 2566
spec 9441 627 9442
spec 9414 127 9443
spec 9388 112 9444
spec 9349 1425 9445
spec 9325 17 9446
spec 9297 5 9447
mp 9239 9448 2566
= 780 250
imp 9450 89
all 9451
imp 9452 89
= 677 882
imp 9454 89
all 9455
imp 9456 89
imp 7386 1596
imp 9457 9458
spec 4979 4455 4980
spec 9459 1425 9460
spec 102 168 2566
mp 9453 9461 9462
mp 3452 9463 2566
mp 9238 9449 9464
mp 271 9465 2566
mp 9078 9234 9466
= 7206 2259
imp 9468 89
all 9469
imp 9470 89
* 882 262
s 9472
= 7 9473
imp 9474 89
all 9475
imp 9476 89
* 1 9473
+ 9478 5
= 627 9479
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 9477 9484
imp 9485 89
imp 9486 9112
imp 9471 9487
imp 9263 9488
spec 9325 168 9446
spec 9489 1 9490
mp 9239 9491 2566
mp 3452 9492 2566
mp 286 9493 2566
mp 9063 9467 9494
mp 8973 9048 9495
intro 9496
= 780 1704
imp 9498 89
all 9499
imp 9500 89
= 7206 6
imp 9502 89
all 9503
imp 9504 89
imp 1596 9505
spec 175 168 2566
spec 9506 838 9507
= 113 1704
imp 9509 89
all 9510
imp 9511 89
imp 6772 89
imp 9513 1596
imp 750 9514
spec 210 17 2566
spec 9515 838 9516
= 780 2037
imp 9518 89
all 9519
imp 9520 89
= 677 6
imp 9522 89
all 9523
imp 9524 89
imp 9525 750
spec 437 17 2566
spec 9526 838 9527
imp 9505 1596
spec 437 168 2566
spec 9529 1174 9530
mp 3452 9531 2566
mp 9521 9528 9532
mp 9512 9517 9533
mp 8958 9534 2566
mp 9501 9508 9535
mp 2972 9497 9536
mp 304 2566 9537
intro 9538
s 1748
+ 9540 1
s 3565
* 9542 262
s 9543
= 9541 9544
imp 9545 89
all 9546
imp 9547 89
* 1 9544
+ 9549 1748
= 627 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 9548 9555
imp 9556 89
subst 3282 17 838 2566 3573
+ 5 17
s 9559
+ 9560 1
* 4378 262
s 9562
= 9561 9563
imp 9564 89
all 9565
imp 9566 89
* 1 9563
+ 9568 9559
= 627 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9567 9574
imp 9575 89
* 2037 127
s 9577
= 169 9578
imp 9579 89
all 9580
imp 9581 89
* 1 9578
+ 9583 17
= 262 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9582 9589
imp 9590 89
= 1713 9578
imp 9592 89
all 9593
imp 9594 89
+ 9583 627
= 262 9596
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 9595 9601
imp 9602 89
* 1655 262
s 9604
= 1694 9605
imp 9606 89
all 9607
imp 9608 89
* 1 9605
+ 9610 634
= 627 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 9609 9616
imp 9617 89
= 7 9605
imp 9619 89
all 9620
imp 9621 89
+ 9610 5
= 627 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9622 9628
imp 9629 89
imp 9630 6575
imp 9618 9631
* 1915 627
s 9633
= 169 9634
imp 9635 89
all 9636
imp 9637 89
* 1 9634
+ 9639 17
= 634 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9638 9645
imp 9646 89
= 7 9634
imp 9648 89
all 9649
imp 9650 89
+ 9639 5
= 634 9652
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 9651 9657
imp 9658 89
imp 9659 104
imp 9647 9660
all 9661
= 7 9065
imp 9663 89
all 9664
imp 9665 89
+ 9070 5
= 805 9667
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
imp 9666 9672
imp 9673 89
imp 9674 104
imp 9078 9675
all 9676
all 9677
= 838 264
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 261 9683
imp 9684 89
= 838 732
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 731 9690
imp 9691 89
imp 9692 104
imp 9685 9693
all 9694
all 9695
all 9696
spec 745 127 2566
spec 9697 112 9698
spec 9678 838 9699
spec 9662 262 9700
spec 9632 5 9701
* 2037 634
s 9703
= 1713 9704
imp 9705 89
all 9706
imp 9707 89
* 1 9704
+ 9709 627
= 805 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9708 9715
imp 9716 89
= 2290 2083
imp 9718 89
all 9719
imp 9720 89
= 2451 2259
imp 9722 89
all 9723
imp 9724 89
* 1655 805
s 9726
= 7 9727
imp 9728 89
all 9729
imp 9730 89
* 1 9727
+ 9732 5
= 838 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9731 9738
imp 9739 89
imp 9740 9630
imp 9725 9741
spec 9037 838 2566
spec 9742 262 9743
= 2451 1655
imp 9745 89
all 9746
imp 9747 89
imp 2455 2455
imp 9748 9749
= 2533 17
imp 9751 89
all 9752
imp 9753 89
imp 108 2537
imp 9754 9755
all 9756
spec 125 1174 2566
spec 9757 1174 9758
spec 9750 1425 9759
spec 92 1174 2566
mp 7441 9760 9761
spec 102 1174 2566
mp 9721 9762 9763
mp 9721 9744 9764
mp 9717 9765 2566
mp 9603 9702 9766
* 6 262
s 9768
= 780 9769
imp 9770 89
all 9771
imp 9772 89
* 1 9769
+ 9774 112
= 627 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 9773 9780
imp 9781 89
subst 9782 17 838 2566 2566
mp 9591 9767 9783
s 4556
+ 9785 1
= 9786 9563
imp 9787 89
all 9788
imp 9789 89
+ 9568 4556
= 627 9791
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
imp 9790 9796
imp 9797 89
* 2083 127
s 9799
= 7 9800
imp 9801 89
all 9802
imp 9803 89
* 1 9800
+ 9805 5
= 262 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 9804 9811
imp 9812 89
= 2114 9800
imp 9814 89
all 9815
imp 9816 89
+ 9805 838
= 262 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
* 2259 262
s 9826
= 2290 9827
imp 9828 89
all 9829
imp 9830 89
* 1 9827
+ 9832 1704
= 627 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9831 9838
imp 9839 89
= 7 9827
imp 9841 89
all 9842
imp 9843 89
+ 9832 5
= 627 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 9844 9850
imp 9851 89
= 838 1
imp 9852 9853
imp 9840 9854
* 2420 627
s 9856
= 169 9857
imp 9858 89
all 9859
imp 9860 89
* 1 9857
+ 9862 17
= 634 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9861 9868
imp 9869 89
= 7 9857
imp 9871 89
all 9872
imp 9873 89
+ 9862 5
= 634 9875
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 9874 9880
imp 9881 89
imp 9882 104
imp 9870 9883
all 9884
spec 9678 1174 9699
spec 9885 805 9886
spec 9855 1 9887
* 2083 634
s 9889
= 2114 9890
imp 9891 89
all 9892
imp 9893 89
* 1 9890
+ 9895 838
= 805 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9894 9901
imp 9902 89
+ 2083 1
= 9904 2083
imp 9905 89
all 9906
imp 9907 89
+ 2259 1
= 9909 2259
imp 9910 89
all 9911
imp 9912 89
* 2259 805
s 9914
= 7 9915
imp 9916 89
all 9917
imp 9918 89
* 1 9915
+ 9920 5
= 838 9921
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 9919 9926
imp 9927 89
imp 9928 9852
imp 9913 9929
spec 9037 1174 2566
spec 9930 805 9931
spec 92 1425 2566
mp 9908 9932 9933
mp 9903 9934 2566
mp 9825 9888 9935
* 3565 262
s 9937
= 169 9938
imp 9939 89
all 9940
imp 9941 89
* 1 9938
+ 9943 17
= 627 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9942 9949
imp 9950 89
subst 9951 17 838 2566 2566
mp 9813 9936 9952
subst 9798 805 1 9953 2566
subst 9576 262 5 9784 9954
subst 9557 838 17 9558 9955
mp 304 2566 9956
intro 9957
mp 8958 9539 9958
intro 9959
dne 9960
intro 9961
intro 9962
intro 9963
gen 9964
gen 9965
gen 9966
mp 3456 2566 9967
mp 8257 9968 2566
intro 9969
mp 8260 8956 9970
intro 9971
mp 8263 8902 9972
intro 9973
mp 8266 8856 9974
intro 9975
mp 8854 8855 9976
intro 9977
intro 9978
mp 8670 2566 2566
intro 9980
intro 9981
mp 8672 2566 9982
intro 9983
dne 9984
mp 8670 9979 9985
intro 9986
mp 8257 2566 2566
intro 9988
intro 9989
mp 8672 2566 9990
intro 9991
dne 9992
mp 8257 9987 9993
intro 9994
mp 8673 9995 2566
mp 8801 2566 9996
intro 9997
gen 9998
mp 8675 2566 9999
intro 10000
dne 10001
mp 8764 2566 10002
intro 10003
gen 10004
mp 8678 8734 10005
intro 10006
dne 10007
mp 8272 8662 10008
intro 10009
mp 8275 8314 10010
intro 10011
mp 8313 2566 10012
intro 10013
gen 10014
mp 6923 6937 10015
intro 10016
dne 10017
intro 10018
mp 897 2566 2566
intro 10020
intro 10021
mp 899 2566 10022
intro 10023
dne 10024
mp 897 10019 10025
intro 10026
mp 881 2566 2566
intro 10028
intro 10029
mp 899 2566 10030
intro 10031
dne 10032
mp 881 10027 10033
intro 10034
mp 900 2566 2566
intro 10036
intro 10037
mp 902 2566 10038
intro 10039
dne 10040
mp 900 10035 10041
intro 10042
mp 902 2566 7838
intro 10044
dne 10045
mp 248 10043 10046
intro 10047
mp 903 2566 2566
intro 10049
intro 10050
mp 905 2566 10051
intro 10052
dne 10053
mp 903 10048 10054
intro 10055
mp 905 2566 7854
intro 10057
dne 10058
mp 231 10056 10059
intro 10060
mp 906 10061 2566
mp 8278 2566 10062
intro 10063
gen 10064
mp 908 2566 10065
intro 10066
dne 10067
mp 8242 2566 10068
intro 10069
gen 10070
mp 911 2566 10071
intro 10072
dne 10073
intro 10074
gen 10075
gen 10076
mp 1004 8209 10077
intro 10078
imp 9674 89
all 10080
imp 847 89
all 10082
imp 10083 89
= 1704 388
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 377 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
all 10094
spec 405 627 2566
spec 10095 262 10096
spec 10084 5 10097
= 7 514
imp 10099 89
all 10100
imp 10101 89
+ 8409 5
= 627 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10102 10108
imp 10109 89
= 169 8470
imp 10111 89
all 10112
imp 10113 89
+ 8475 17
= 634 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10114 10120
imp 10121 89
= 7 8470
imp 10123 89
all 10124
imp 10125 89
+ 8475 5
= 634 10127
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
imp 10126 10132
imp 10133 89
imp 10134 104
imp 10122 10135
= 7 8522
imp 10137 89
all 10138
imp 10139 89
+ 8527 5
= 805 10141
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
imp 10140 10146
imp 10147 89
imp 10148 104
imp 8535 10149
all 10150
= 7 8571
imp 10152 89
all 10153
imp 10154 89
+ 8576 5
= 838 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10155 10161
imp 10162 89
imp 10163 104
imp 8584 10164
all 10165
all 10166
= 1704 264
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 261 10172
imp 10173 89
= 1704 732
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 731 10179
imp 10180 89
imp 10181 104
imp 10174 10182
all 10183
all 10184
all 10185
spec 745 262 2566
spec 10186 127 10187
spec 10167 17 10188
spec 10151 1 10189
spec 10136 5 10190
= 780 127
imp 10192 89
all 10193
imp 10194 89
= 677 262
imp 10196 89
all 10197
imp 10198 89
imp 9294 10134
imp 10199 10200
imp 9034 814
imp 798 10202
all 10203
spec 10204 17 2566
spec 10201 1 10205
mp 10195 10206 2566
mp 9674 10207 2566
mp 10110 10191 10208
mp 8417 10209 2566
subst 9294 1 5 10210 2566
mp 9078 2566 10211
intro 10212
gen 10213
mp 10081 10098 10214
intro 10215
dne 10216
intro 10217
intro 10218
intro 10219
gen 10220
gen 10221
gen 10222
gen 10223
gen 10224
gen 10225
gen 10226
mp 872 10079 10227
intro 10228
imp 494 453
imp 414 10230
all 10231
= 4569 5
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10232 10237
imp 10238 89
imp 10239 89
imp 414 10240
imp 10241 89
imp 10242 89
all 10243
+ 6143 1
= 10245 5
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
imp 456 10250
imp 10251 89
imp 10252 89
imp 414 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
spec 466 113 2566
spec 10258 5 10259
= 169 634
imp 10261 89
all 10262
imp 10263 89
imp 10264 8695
all 10265
all 10266
imp 10267 89
imp 1241 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 814 765
imp 798 10277
all 10278
all 10279
imp 10280 89
all 10281
imp 1566 453
imp 414 10283
all 10284
imp 847 765
imp 10264 10286
all 10287
all 10288
imp 10289 89
all 10290
imp 10291 89
imp 5651 10292
imp 10285 10293
imp 414 10294
imp 9034 765
imp 626 10296
all 10297
all 10298
imp 10299 89
all 10300
imp 10301 89
imp 4544 10302
imp 456 10303
imp 414 10304
all 10305
= 2158 5
imp 10307 89
all 10308
imp 10309 89
imp 9371 765
imp 626 10311
all 10312
all 10313
imp 10314 89
all 10315
imp 10316 89
imp 10310 10317
imp 456 10318
imp 414 10319
all 10320
all 10321
spec 778 127 2566
spec 10322 112 10323
spec 10306 17 10324
spec 10295 1 10325
mp 414 10326 2566
mp 10232 10327 2566
= 1774 4568
imp 10329 89
all 10330
imp 10331 89
= 1751 6143
imp 10333 89
all 10334
imp 10335 89
imp 10249 5651
imp 10336 10337
= 1997 17
imp 10339 89
all 10340
imp 10341 89
imp 108 4544
imp 10342 10343
all 10344
spec 125 127 2566
spec 10345 3827 10346
spec 10338 1 10347
= 3827 3827
spec 10330 5 2566
refl 3827
law 10351
mp 10349 10350 10352
intro 10353
mp 10332 10348 10354
mp 10236 10355 2566
mp 2921 10328 10356
= 169 805
imp 10358 89
all 10359
imp 10360 89
imp 9034 395
imp 10361 10362
all 10363
all 10364
imp 10365 89
imp 1382 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
* 678 112
s 10375
= 677 10376
imp 10377 89
all 10378
imp 10379 89
* 1 10376
+ 10381 127
= 5 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10380 10387
imp 10388 89
= 7 511
imp 10390 89
all 10391
imp 10392 89
* 1 511
+ 10394 5
= 127 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10393 10400
imp 10401 89
= 112 10395
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10393 10407
imp 10408 89
imp 10402 10409
imp 10264 10410
all 10411
all 10412
imp 10413 89
imp 10389 10414
imp 10415 89
imp 10416 89
all 10417
imp 1566 546
imp 414 10419
all 10420
imp 2171 612
imp 414 10422
all 10423
* 1143 127
s 10425
= 169 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 17
= 5 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
= 262 636
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 633 10444
imp 10445 89
imp 10446 650
imp 10361 10447
all 10448
all 10449
imp 10450 89
imp 10439 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 449 10456
imp 10424 10457
imp 608 10458
imp 449 498
imp 414 10460
all 10461
= 5 8410
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 8408 10467
imp 10468 89
= 627 807
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 804 10474
imp 10475 89
= 112 807
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 804 10481
imp 10482 89
imp 10476 10483
imp 626 10484
all 10485
all 10486
imp 10487 89
imp 10469 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 494 10493
imp 10462 10494
imp 490 10495
all 10496
spec 666 1 2566
spec 665 5 10498
spec 10497 112 10499
spec 10459 17 10500
mp 410 10501 2566
mp 10421 10502 2566
= 10245 17
imp 10504 89
all 10505
imp 10506 89
= 113 6143
imp 10508 89
all 10509
imp 10510 89
+ 634 127
= 128 10512
imp 10513 89
all 10514
imp 10515 89
+ 10512 1
= 10517 5
imp 10518 89
all 10519
imp 10520 89
imp 10521 750
imp 10516 10522
spec 2924 4568 2925
spec 10523 5 10524
= 3199 4568
spec 10509 262 2566
spec 5993 262 5994
mp 10526 10527 10528
intro 10529
mp 10511 10525 10530
mp 10507 10531 2566
mp 117 10503 10532
= 169 838
imp 10534 89
all 10535
imp 10536 89
imp 9259 395
imp 10537 10538
all 10539
all 10540
imp 10541 89
imp 1728 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
spec 10548 1 2566
imp 847 10409
imp 10264 10552
all 10553
all 10554
imp 10555 89
imp 10389 10556
imp 10557 89
spec 10369 17 2566
mp 10389 2566 2566
= 780 805
imp 10561 89
all 10562
imp 10563 89
= 262 7644
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 7643 10569
imp 10570 89
= 127 7644
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 7643 10576
imp 10577 89
imp 10571 10578
imp 10564 10579
= 262 807
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 804 10585
imp 10586 89
imp 10476 10587
imp 10537 10588
all 10589
spec 10590 5 2566
spec 10580 1 10591
mp 10264 10592 2566
= 7 7319
imp 10594 89
all 10595
imp 10596 89
+ 7324 5
= 1704 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10597 10603
imp 10604 89
imp 10605 10571
imp 10564 10606
imp 9259 10476
imp 10537 10608
all 10609
spec 10610 5 2566
spec 10607 1 10611
mp 10264 10612 2566
mp 847 10613 2566
mp 10402 10593 10614
intro 10615
intro 10616
gen 10617
gen 10618
mp 10555 10560 10619
intro 10620
mp 10558 10559 10621
intro 10622
mp 10371 10551 10623
intro 10624
intro 10625
mp 10413 2566 2566
intro 10627
intro 10628
mp 10415 2566 10629
intro 10630
dne 10631
mp 10413 10626 10632
intro 10633
intro 10560
intro 10635
mp 10415 2566 10636
intro 10637
dne 10638
mp 10389 10634 10639
intro 10640
mp 10416 10641 2566
mp 10550 2566 10642
intro 10643
gen 10644
mp 10418 10533 10645
intro 10646
dne 10647
mp 10374 2566 10648
intro 10649
gen 10650
mp 10282 10357 10651
intro 10652
dne 10653
intro 10654
mp 10236 2566 2566
intro 10656
intro 10657
mp 10238 2566 10658
intro 10659
dne 10660
mp 10236 10655 10661
intro 10662
mp 10232 2566 2566
intro 10664
intro 10665
mp 10238 2566 10666
intro 10667
dne 10668
mp 10232 10663 10669
intro 10670
mp 10239 2566 2566
intro 10672
intro 10673
mp 10241 2566 10674
intro 10675
dne 10676
mp 10239 10671 10677
intro 10678
mp 414 2566 2566
intro 10680
intro 10681
mp 10241 2566 10682
intro 10683
dne 10684
mp 414 10679 10685
intro 10686
mp 10242 10687 2566
mp 10276 2566 10688
intro 10689
gen 10690
mp 10244 10260 10691
intro 10692
dne 10693
gen 10694
gen 10695
gen 10696
gen 10697
mp 831 10229 10698
intro 10699
= 169 127
imp 10701 89
all 10702
imp 10703 89
imp 814 10409
imp 10704 10705
all 10706
all 10707
imp 10708 89
all 10709
imp 10710 89
imp 449 10711
all 10712
= 25 17
imp 10714 89
all 10715
imp 10716 89
spec 10712 5 2566
spec 92 5 2566
mp 10717 10718 10719
intro 10720
= 169 676
imp 10722 89
all 10723
imp 10724 89
imp 10725 10705
all 10726
all 10727
imp 10728 89
all 10729
imp 10730 89
imp 553 10731
imp 10712 10732
all 10733
= 2 17
imp 10735 89
all 10736
imp 10737 89
= 169 0
imp 10739 89
all 10740
imp 10741 89
imp 10742 766
all 10743
all 10744
imp 10745 89
all 10746
imp 10747 89
imp 10738 10748
ind 10712
= 627 10395
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
imp 10393 10755
imp 10756 89
= 0 388
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 377 10762
imp 10763 89
imp 10757 10764
imp 10742 10765
all 10766
all 10767
spec 10746 0 2566
= 780 0
imp 10770 89
all 10771
imp 10772 89
imp 97 1859
imp 10773 10774
spec 2757 0 2758
spec 10775 5 10776
mp 10742 10777 2566
spec 97 5 2566
mp 10738 10778 10779
mp 2717 2718 10780
intro 10781
dne 10782
intro 10783
intro 10784
gen 10785
gen 10786
mp 10768 10769 10787
intro 10788
intro 10789
mp 10749 10750 10790
mp 449 2566 2566
= 169 678
imp 10793 89
all 10794
imp 10795 89
imp 847 650
imp 10796 10797
all 10798
all 10799
imp 10800 89
all 10801
imp 10802 89
imp 7651 89
all 10804
imp 814 89
all 10806
imp 10807 89
= 838 388
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 377 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
all 10818
spec 405 262 2566
spec 10819 127 10820
spec 10808 5 10821
= 169 1143
imp 10823 89
all 10824
imp 10825 89
imp 9034 10483
imp 10826 10827
all 10828
all 10829
imp 10830 89
all 10831
imp 10832 89
= 169 9269
imp 10834 89
all 10835
imp 10836 89
+ 9274 17
= 5 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10837 10843
imp 10844 89
imp 10587 10483
imp 798 10846
all 10847
all 10848
imp 10849 89
imp 10845 10850
imp 10851 89
imp 10852 89
all 10853
= 216 262
imp 10855 89
all 10856
imp 10857 89
= 59 627
imp 10859 89
all 10860
imp 10861 89
imp 1566 10862
imp 414 10863
all 10864
* 678 627
s 10866
= 169 10867
imp 10868 89
all 10869
imp 10870 89
* 1 10867
+ 10872 17
= 5 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 10871 10878
imp 10879 89
= 627 840
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 837 10885
imp 10886 89
= 112 840
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 837 10892
imp 10893 89
imp 10887 10894
imp 10264 10895
all 10896
all 10897
imp 10898 89
imp 10880 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 1566 10904
imp 10865 10905
imp 10858 10906
= 59 634
imp 10908 89
all 10909
imp 10910 89
imp 449 10911
imp 414 10912
all 10913
= 5 9071
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 9069 10919
imp 10920 89
= 634 9027
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 9025 10926
imp 10927 89
= 112 9027
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 9025 10933
imp 10934 89
imp 10928 10935
imp 626 10936
all 10937
all 10938
imp 10939 89
imp 10921 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 2171 10945
imp 10914 10946
imp 4724 10947
all 10948
= 805 636
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 633 10954
imp 10955 89
imp 10956 650
imp 626 10957
all 10958
all 10959
imp 10960 89
imp 622 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 449 10966
imp 615 10967
imp 608 10968
all 10969
all 10970
spec 666 5 2566
spec 10971 112 10972
spec 10949 17 10973
spec 10907 1 10974
mp 490 10975 2566
imp 1652 10862
imp 414 10977
spec 10978 1 2566
mp 414 10979 2566
imp 2921 108
imp 3985 10981
spec 124 112 4043
spec 10982 262 10983
mp 494 10984 2566
mp 1747 10985 2566
mp 2171 10980 10986
intro 10987
intro 10988
gen 10989
mp 501 10976 10990
= 1997 127
imp 10992 89
all 10993
imp 10994 89
= 25 805
imp 10996 89
all 10997
imp 10998 89
imp 10310 108
imp 10999 11000
spec 124 627 4043
spec 11001 112 11002
= 7 7212
imp 11004 89
all 11005
imp 11006 89
+ 7217 5
= 805 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11007 11013
imp 11014 89
imp 11015 1912
imp 847 2071
all 11017
imp 10091 2247
all 11019
all 11020
spec 671 627 2566
spec 11021 262 11022
spec 11018 17 11023
spec 11016 1 11024
mp 7651 11025 2566
mp 1652 11003 11026
mp 10995 11027 2566
mp 494 10991 11028
= 169 873
imp 11030 89
all 11031
imp 11032 89
imp 9259 10894
imp 11033 11034
all 11035
all 11036
imp 11037 89
all 11038
imp 11039 89
spec 11038 1 2566
= 5 262
imp 11042 89
= 780 634
imp 11044 89
all 11045
imp 11046 89
= 627 10156
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 10155 11052
imp 11053 89
= 127 10156
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 10155 11059
imp 11060 89
imp 11054 11061
imp 11047 11062
= 262 9027
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 9025 11068
imp 11069 89
imp 10928 11070
imp 10361 11071
all 11072
spec 11073 5 2566
spec 11063 1 11074
mp 798 11075 2566
= 7 9182
imp 11077 89
all 11078
imp 11079 89
+ 9187 5
= 1610 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 11080 11086
imp 11087 89
imp 11088 11054
imp 11047 11089
imp 9317 10928
imp 10361 11091
all 11092
spec 11093 5 2566
spec 11090 1 11094
mp 798 11095 2566
mp 9034 11096 2566
mp 10587 11076 11097
intro 11098
= 25 627
imp 11100 89
all 11101
imp 11102 89
imp 5578 89
imp 11104 1859
imp 121 11105
spec 210 5 2566
spec 11106 262 11107
imp 2888 121
spec 437 5 2566
spec 11109 262 11110
mp 10826 11111 2566
mp 11103 11108 11112
mp 11043 11113 2566
mp 798 11099 11114
mp 10483 2566 11115
intro 11116
* 6 805
s 11118
= 169 11119
imp 11120 89
all 11121
imp 11122 89
* 1 11119
+ 11124 17
= 127 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11123 11130
imp 11131 89
subst 6057 5 262 2566 6062
* 1143 838
s 11134
= 7 11135
imp 11136 89
all 11137
imp 11138 89
* 1 11135
+ 11140 5
= 1704 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 11139 11146
imp 11147 89
* 873 805
s 11149
= 7 11150
imp 11151 89
all 11152
imp 11153 89
* 1 11150
+ 11155 5
= 127 11156
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 11154 11161
imp 11162 89
= 677 11135
imp 11164 89
all 11165
imp 11166 89
+ 11140 127
= 1704 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11167 11173
imp 11174 89
* 873 1704
s 11176
= 1370 11177
imp 11178 89
all 11179
imp 11180 89
* 1 11177
+ 11182 262
= 1610 11183
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
imp 11181 11188
imp 11189 89
= 7 11177
imp 11191 89
all 11192
imp 11193 89
+ 11182 5
= 1610 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11194 11200
imp 11201 89
imp 11202 6637
imp 11190 11203
* 951 1610
s 11205
= 169 11206
imp 11207 89
all 11208
imp 11209 89
* 1 11206
+ 11211 17
= 1870 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11210 11217
imp 11218 89
= 7 11206
imp 11220 89
all 11221
imp 11222 89
+ 11211 5
= 1870 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11223 11229
imp 11230 89
imp 11231 104
imp 11219 11232
all 11233
* 249 1870
s 11235
= 169 11236
imp 11237 89
all 11238
imp 11239 89
* 1 11236
+ 11241 17
= 2028 11242
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 11240 11247
imp 11248 89
= 7 11236
imp 11250 89
all 11251
imp 11252 89
+ 11241 5
= 2028 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 11253 11259
imp 11260 89
imp 11261 104
imp 11249 11262
all 11263
all 11264
= 2205 264
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 261 11270
imp 11271 89
= 2205 732
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
imp 731 11277
imp 11278 89
imp 11279 104
imp 11272 11280
all 11281
all 11282
all 11283
spec 745 838 2566
spec 11284 805 11285
spec 11265 262 11286
spec 11234 112 11287
spec 11204 1 11288
mp 11175 11289 2566
mp 11148 11290 2566
subst 11163 112 1 11291 2566
intro 11292
* 6 1704
s 11294
= 169 11295
imp 11296 89
all 11297
imp 11298 89
* 1 11295
+ 11300 17
= 1610 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
imp 11299 11306
imp 11307 89
= 1 627
refl 262
law 11310
subst 11309 262 5 11133 11311
subst 11308 5 262 11312 2566
mp 11148 11293 11313
subst 11132 262 5 11133 11314
mp 10483 2566 11315
intro 11316
mp 11043 11117 11317
intro 11318
dne 11319
intro 11320
intro 11321
gen 11322
gen 11323
mp 10830 11041 11324
intro 11325
intro 11326
mp 10849 2566 2566
intro 11328
intro 11329
mp 10851 2566 11330
intro 11331
dne 11332
mp 10849 11327 11333
intro 11334
mp 10845 2566 2566
intro 11336
intro 11337
mp 10851 2566 11338
intro 11339
dne 11340
mp 10845 11335 11341
intro 11342
mp 10852 11343 2566
mp 11040 2566 11344
intro 11345
gen 11346
mp 10854 11029 11347
intro 11348
dne 11349
mp 10833 2566 11350
intro 11351
gen 11352
mp 10805 10822 11353
intro 11354
dne 11355
mp 10803 2566 11356
intro 11357
gen 11358
mp 10710 10792 11359
intro 11360
dne 11361
intro 11362
= 25 168
imp 11364 89
all 11365
imp 11366 89
imp 186 108
imp 11367 11368
spec 124 193 4043
spec 11369 17 11370
spec 102 1 2566
mp 102 11371 11372
mp 553 11373 2566
mp 449 11363 11374
intro 11375
intro 11376
gen 11377
mp 10734 10791 11378
mp 10713 10721 11379
intro 11380
intro 11381
intro 11382
gen 11383
gen 11384
gen 11385
gen 11386
mp 779 10700 11387
intro 11388
+ 585 5
= 11390 262
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 731 11395
imp 11396 89
+ 585 17
= 11398 262
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 261 11403
imp 11404 89
= 780 9269
imp 11406 89
all 11407
imp 11408 89
* 9269 1
+ 11410 112
= 11411 627
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
+ 11410 5
= 11419 627
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
imp 9273 11424
imp 11425 89
imp 11426 5578
imp 11418 11427
* 10867 1
+ 11429 17
= 11430 634
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 10871 11435
imp 11436 89
= 7 10867
imp 11438 89
all 11439
imp 11440 89
+ 11429 5
= 11442 634
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11441 11447
imp 11448 89
imp 11449 104
imp 11437 11450
all 11451
= 702 805
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 701 11457
imp 11458 89
= 359 805
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 357 11464
imp 11465 89
imp 11466 104
imp 11459 11467
all 11468
all 11469
spec 721 127 2566
spec 11470 372 11471
spec 11452 5 11472
spec 11428 1 11473
imp 9282 11426
* 629 1
+ 11476 5
= 11477 634
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 633 11482
imp 11483 89
imp 643 11484
all 11485
= 805 388
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
imp 377 11491
imp 11492 89
= 379 805
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 377 11498
imp 11499 89
imp 11493 11500
all 11501
all 11502
spec 726 127 2566
spec 11503 112 11504
spec 11486 17 11505
spec 11475 5 11506
mp 271 11507 2566
mp 11405 11474 11508
spec 11475 1 11506
mp 739 11510 2566
mp 11397 11509 11511
intro 11512
intro 11513
gen 11514
gen 11515
gen 11516
gen 11517
gen 11518
mp 746 11389 11519
intro 11520
mp 377 2566 2566
intro 11522
intro 11523
mp 394 2566 11524
intro 11525
dne 11526
mp 377 2566 11527
mp 392 2566 2566
intro 11529
intro 11530
mp 394 2566 11531
intro 11532
dne 11533
spec 11400 1 2566
* 257 5
+ 11536 17
= 11537 1
subst 6577 127 388 2566 6579
= 11537 42
= 585 263
spec 66 373 2566
spec 11541 1 11542
refl 379
law 11544
subst 11540 378 387 11543 11545
subst 11538 388 127 11539 11546
mp 380 11535 11547
intro 11548
mp 11402 2566 11549
intro 11550
gen 11551
mp 391 11534 11552
intro 11553
dne 11554
mp 383 11528 11555
intro 11556
intro 11557
gen 11558
gen 11559
gen 11560
gen 11561
mp 727 11521 11562
intro 11563
imp 688 89
all 11565
+ 683 17
= 684 11567
= 3154 3225
imp 11569 6573
= 5926 13
= 262 5
imp 11571 11572
all 11573
spec 46 112 2566
spec 11574 17 11575
spec 11570 683 11576
+ 6907 127
= 11578 1
* 678 1
+ 11580 112
+ 6907 112
= 11581 11582
imp 449 5578
imp 121 11584
spec 214 5 2566
spec 11585 1 11586
= 780 678
imp 11588 89
all 11589
imp 11590 89
= 677 1143
imp 11592 89
all 11593
imp 11594 89
+ 921 112
= 11596 627
+ 11580 127
= 11598 627
imp 11599 204
imp 11597 11600
imp 11595 11601
= 1370 873
imp 11603 89
all 11604
imp 11605 89
+ 1144 127
= 11607 634
* 1143 1
+ 11609 262
= 11610 634
imp 11611 204
imp 11608 11612
imp 11606 11613
all 11614
= 1713 951
imp 11616 89
all 11617
imp 11618 89
+ 1714 262
= 11620 805
* 873 1
+ 11622 17
= 11623 805
imp 11624 204
imp 11621 11625
imp 11619 11626
all 11627
all 11628
= 677 1174
imp 11630 89
all 11631
imp 11632 89
+ 1619 112
= 11634 838
* 951 1
+ 11636 17
= 11637 838
imp 11638 204
imp 11635 11639
imp 11633 11640
all 11641
all 11642
all 11643
= 684 1704
= 687 1704
imp 11646 204
imp 11645 11647
imp 682 11648
all 11649
all 11650
all 11651
all 11652
spec 696 262 2566
spec 11653 127 11654
spec 11644 17 11655
spec 11629 112 11656
spec 11615 1 11657
spec 11602 5 11658
mp 11591 11659 2566
mp 688 11660 2566
mp 685 11661 2566
mp 108 11587 11662
= 1370 1143
imp 11664 89
all 11665
imp 11666 89
= 11578 627
= 11581 627
imp 11669 449
imp 11668 11670
imp 11667 11671
= 1713 873
imp 11673 89
all 11674
imp 11675 89
+ 1144 262
= 11677 634
+ 11609 127
= 11679 634
imp 11680 204
imp 11678 11681
imp 11676 11682
all 11683
= 1694 951
imp 11685 89
all 11686
imp 11687 89
+ 1714 627
= 11689 805
imp 11690 11625
imp 11688 11691
all 11692
all 11693
spec 11644 112 11655
spec 11694 17 11695
spec 11684 5 11696
spec 11672 1 11697
mp 682 11698 2566
mp 685 11699 2566
mp 688 11700 2566
mp 204 11663 11701
subst 6057 5 1 11702 6062
subst 3691 1 5 11703 3695
refl 11567
law 11705
subst 11583 5 1 11704 11706
= 1 11596
refl 687
law 11709
subst 11708 687 262 2566 11710
subst 6575 687 11567 11707 11711
subst 11579 262 11567 11712 2566
mp 11568 11577 11713
mp 6464 2566 11714
intro 11715
gen 11716
mp 11566 2566 11717
intro 11718
dne 11719
mp 37 2566 11720
intro 11721
gen 11722
mp 705 2566 11723
intro 11724
dne 11725
intro 11726
mp 713 2566 2566
intro 11728
intro 11729
mp 715 2566 11730
intro 11731
dne 11732
mp 713 11727 11733
intro 11734
mp 357 2566 2566
intro 11736
intro 11737
mp 715 2566 11738
intro 11739
dne 11740
mp 357 11735 11741
intro 11742
mp 716 11743 2566
intro 11744
mp 706 2566 2566
intro 11746
intro 11747
mp 708 2566 11748
intro 11749
dne 11750
mp 706 11745 11751
intro 11752
mp 701 2566 2566
intro 11754
intro 11755
mp 708 2566 11756
intro 11757
dne 11758
mp 701 11753 11759
intro 11760
mp 709 11761 2566
intro 11762
intro 11763
gen 11764
gen 11765
gen 11766
gen 11767
mp 722 11564 11768
intro 11769
s 11578
+ 11771 1
= 11772 11578
imp 11773 89
all 11774
imp 11775 89
spec 181 684 2566
+ 11596 1
= 11778 11578
imp 11779 89
all 11780
imp 11781 89
= 11772 11596
imp 11783 89
all 11784
imp 11785 89
+ 7179 262
s 11787
+ 11788 1
* 1143 17
+ 11790 127
= 11789 11791
imp 11792 89
all 11793
imp 11794 89
+ 11791 1
= 11796 5
imp 11797 89
all 11798
imp 11799 89
= 11789 5
imp 11801 89
all 11802
imp 11803 89
imp 11800 11804
imp 11795 11805
+ 7684 627
s 11807
+ 11808 1
= 11809 17
imp 11810 89
all 11811
imp 11812 89
= 11809 5
imp 11814 89
all 11815
imp 11816 89
imp 108 11817
imp 11813 11818
all 11819
s 684
spec 125 11821 2566
spec 11820 687 11822
spec 11806 684 11823
+ 6907 678
+ 11825 1
= 11826 11596
imp 11827 89
all 11828
imp 11829 89
= 11772 11825
imp 11831 89
all 11832
imp 11833 89
+ 7179 1143
= 11789 11835
imp 11836 89
all 11837
imp 11838 89
+ 11835 1
= 11840 5
imp 11841 89
all 11842
imp 11843 89
imp 11844 11804
imp 11839 11845
+ 683 676
spec 11820 11847 11822
spec 11846 687 11848
+ 6907 676
+ 11850 1
= 11851 11825
imp 11852 89
all 11853
imp 11854 89
= 11772 11850
imp 11856 89
all 11857
imp 11858 89
+ 7179 678
= 11789 11860
imp 11861 89
all 11862
imp 11863 89
+ 11860 1
= 11865 5
imp 11866 89
all 11867
imp 11868 89
imp 11869 11804
imp 11864 11870
+ 683 249
spec 11820 11872 11822
spec 11871 11847 11873
= 11821 11872
= 11771 1
imp 11876 11804
spec 110 11821 2566
spec 11877 11872 11878
= 1 11850
addS 683 112
law 11881
refl 11872
law 11883
subst 11880 11872 11821 11882 11884
mp 11875 11879 11885
mp 11859 11874 11886
+ 6907 1
= 11888 6907
imp 11889 89
all 11890
imp 11891 89
+ 7179 1
= 11893 7179
imp 11894 89
all 11895
imp 11896 89
+ 7179 5
= 11865 11898
imp 11899 89
all 11900
imp 11901 89
imp 1572 11902
imp 11897 11903
+ 7684 1
= 11905 7684
imp 11906 89
all 11907
imp 11908 89
+ 7684 17
+ 11910 1
+ 7684 5
= 11911 11912
imp 11913 89
all 11914
imp 11915 89
imp 108 11916
imp 11909 11917
all 11918
+ 7734 1
= 11920 112
imp 11921 89
all 11922
imp 11923 89
+ 7734 17
+ 11925 1
= 11926 135
imp 11927 89
all 11928
imp 11929 89
imp 108 11930
imp 11924 11931
all 11932
all 11933
spec 144 683 2566
spec 11934 683 11935
spec 11919 249 11936
spec 11904 676 11937
spec 92 683 2566
mp 11892 11938 11939
mp 682 11940 2566
mp 11855 11887 11941
mp 11834 11849 11942
+ 921 1
= 11944 11596
imp 11945 89
all 11946
imp 11947 89
= 11826 921
imp 11949 89
all 11950
imp 11951 89
= 11840 11790
imp 11953 89
all 11954
imp 11955 89
+ 11790 1
= 11957 5
imp 11958 89
all 11959
imp 11960 89
imp 11961 11844
imp 11956 11962
+ 7684 873
+ 11964 1
= 11965 17
imp 11966 89
all 11967
imp 11968 89
= 11965 5
imp 11970 89
all 11971
imp 11972 89
imp 108 11973
imp 11969 11974
all 11975
spec 125 11847 2566
spec 11976 686 11977
spec 11963 687 11978
* 678 168
+ 11980 1
= 11981 921
imp 11982 89
all 11983
imp 11984 89
= 11826 11980
imp 11986 89
all 11987
imp 11988 89
* 1143 249
= 11840 11990
imp 11991 89
all 11992
imp 11993 89
+ 11990 1
= 11995 5
imp 11996 89
all 11997
imp 11998 89
imp 11999 11844
imp 11994 12000
* 676 6
spec 11976 12002 11977
spec 12001 686 12003
= 11847 12002
= 11825 1
imp 12006 11844
spec 110 11847 2566
spec 12007 12002 12008
= 1 11980
mulS 676 5
law 12011
refl 12002
law 12013
subst 12010 12002 11847 12012 12014
mp 12005 12009 12015
mp 11989 12004 12016
= 1370 678
imp 12018 89
all 12019
imp 12020 89
= 1713 1143
imp 12022 89
all 12023
imp 12024 89
= 11995 1144
imp 12026 89
all 12027
imp 12028 89
imp 1859 12029
imp 12025 12030
= 1694 873
imp 12032 89
all 12033
imp 12034 89
* 873 17
+ 12036 1
= 12037 1714
imp 12038 89
all 12039
imp 12040 89
imp 108 12041
imp 12035 12042
all 12043
= 1954 112
imp 12045 89
all 12046
imp 12047 89
* 951 17
+ 12049 1
= 12050 148
imp 12051 89
all 12052
imp 12053 89
imp 108 12054
imp 12048 12055
all 12056
all 12057
spec 157 676 2566
spec 12058 676 12059
spec 12044 6 12060
spec 12031 1 12061
spec 92 676 2566
mp 12021 12062 12063
mp 186 12064 2566
mp 11985 12017 12065
mp 11952 11979 12066
= 687 687
spec 11946 17 2566
mp 12068 12069 11710
intro 12070
mp 11948 12067 12071
mp 11830 11943 12072
mp 11786 11824 12073
= 687 684
= 11596 1
imp 12076 11800
spec 110 687 2566
spec 12077 684 12078
= 1 11578
refl 684
law 12081
subst 12080 684 262 2566 12082
subst 12076 262 684 12083 2566
mp 12075 12079 12084
mp 11782 12074 12085
mp 11776 11777 12086
intro 12087
mp 186 12088 5283
intro 12089
dne 12090
intro 12091
intro 12092
intro 12093
gen 12094
gen 12095
gen 12096
gen 12097
gen 12098
gen 12099
mp 697 11770 12100
intro 12101
imp 3691 89
spec 210 1 2566
spec 209 5 12104
imp 457 449
spec 206 5 2566
spec 12106 1 12107
mp 200 12108 2566
mp 204 12105 12109
subst 3691 1 5 2566 3695
mp 104 5581 12111
mp 108 2566 12112
intro 12113
mp 12103 12110 12114
intro 12115
gen 12116
gen 12117
mp 675 12102 12118
intro 12119
+ 5 387
= 12121 127
spec 3983 387 2566
* 5 257
+ 17 12124
= 12125 1
= 25 42
spec 15 5 2566
spec 12127 387 12128
subst 12126 388 127 11539 12129
mp 12122 12123 12130
intro 12131
mp 3985 2566 12132
intro 12133
gen 12134
mp 391 11534 12135
intro 12136
dne 12137
intro 12138
gen 12139
gen 12140
gen 12141
gen 12142
mp 672 12120 12143
intro 12144
* 9769 1
* 9269 17
s 12147
= 12146 12148
imp 12149 89
all 12150
imp 12151 89
imp 3023 12152
all 12153
imp 12154 89
all 12155
imp 204 498
imp 414 12157
all 12158
* 6 627
s 12160
* 12161 1
* 7129 17
s 12163
= 12162 12164
imp 12165 89
all 12166
imp 12167 89
imp 553 12168
all 12169
imp 12170 89
all 12171
imp 12172 89
imp 12159 12173
imp 490 12174
spec 570 17 2566
spec 12175 5 12176
mp 608 12177 2566
mp 615 12178 2566
+ 9274 112
= 5 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 11409 12185
imp 12186 89
imp 814 10483
imp 798 12188
all 12189
all 12190
imp 12191 89
imp 12187 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
s 11536
* 256 262
+ 12199 17
* 12198 12200
+ 262 12201
= 12202 264
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 261 12207
imp 12208 89
* 10867 112
s 12210
* 10866 634
+ 12212 127
* 12211 12213
+ 634 12214
= 12215 636
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 633 12220
imp 12221 89
imp 643 12222
imp 626 12223
all 12224
all 12225
imp 12226 89
imp 12209 12227
imp 12228 89
s 378
* 372 127
+ 12231 5
* 12230 12232
+ 127 12233
spec 12195 12234 2566
= 25 256
imp 12236 89
all 12237
imp 12238 89
spec 2889 372 2890
= 128 256
imp 12241 89
all 12242
imp 12243 89
= 113 262
imp 12245 89
all 12246
imp 12247 89
imp 2921 121
imp 12248 12249
spec 3049 112 3050
spec 12250 372 12251
mp 2641 12252 2566
+ 8857 1
= 12254 256
imp 12255 89
all 12256
imp 12257 89
= 128 8857
imp 12259 89
all 12260
imp 12261 89
= 1774 8880
imp 12263 89
all 12264
imp 12265 89
+ 8880 1
= 12267 5
imp 12268 89
all 12269
imp 12270 89
imp 12271 2921
imp 12266 12272
spec 5654 7098 5655
spec 12273 372 12274
= 112 7098
imp 6637 2921
spec 110 112 2566
spec 12277 7098 12278
= 1 8857
spec 56 112 2566
refl 7098
law 12282
subst 12280 7098 112 12281 12283
mp 12276 12279 12284
mp 12262 12275 12285
= 216 676
imp 12287 89
all 12288
imp 12289 89
= 12267 683
imp 12291 89
all 12292
imp 12293 89
imp 2921 12294
imp 12290 12295
= 216 678
imp 12297 89
all 12298
imp 12299 89
+ 8023 1
= 12301 921
imp 12302 89
all 12303
imp 12304 89
imp 108 12305
imp 12300 12306
all 12307
= 12301 148
imp 12309 89
all 12310
imp 12311 89
imp 108 12312
imp 608 12313
all 12314
all 12315
spec 157 51 2566
spec 12316 168 12317
spec 12308 112 12318
spec 12296 112 12319
spec 329 17 2566
mp 3061 12320 12321
mp 3232 12322 3274
mp 12258 12286 12323
mp 12244 12253 12324
mp 12239 12240 12325
mp 261 2566 12326
* 1 12232
+ 12328 127
* 12329 373
+ 12330 5
= 12234 12331
spec 12204 12329 2566
s 585
* 12334 12200
+ 262 12335
* 1 12200
+ 12337 262
* 12338 257
+ 12339 17
= 12336 12340
s 11410
* 9268 627
+ 12343 5
* 12342 12344
+ 627 12345
* 1 12344
+ 12347 627
* 12348 9269
+ 12349 5
= 12346 12350
all 12351
s 11429
* 10866 17
+ 12354 5
* 12353 12355
+ 17 12356
* 1 12355
+ 12358 17
* 12359 10867
+ 12360 5
= 12357 12361
all 12362
all 12363
spec 583 372 2566
spec 12364 127 12365
spec 12352 5 12366
spec 12341 1 12367
mp 12332 12333 12368
intro 12369
mp 12206 12327 12370
intro 12371
mp 12209 2566 12372
= 11476 12214
imp 12374 89
all 12375
imp 12376 89
* 9065 1
= 12378 5
imp 12379 89
all 12380
imp 12381 89
+ 805 5
= 12383 9071
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
imp 9069 12388
imp 12389 89
imp 12382 12390
imp 9078 12391
+ 12343 112
* 12148 12393
= 169 9084
imp 12395 89
all 12396
imp 12397 89
+ 9089 17
= 838 12399
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 12398 12404
imp 12405 89
* 9084 1
= 12407 5
imp 12408 89
all 12409
imp 12410 89
+ 838 5
= 12412 12399
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12398 12417
imp 12418 89
imp 12411 12419
imp 12406 12420
all 12421
* 7319 1
= 12423 5
imp 12424 89
all 12425
imp 12426 89
+ 1704 5
= 12428 7325
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 7323 12433
imp 12434 89
imp 12427 12435
imp 7332 12436
all 12437
all 12438
= 1610 264
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 261 12444
imp 12445 89
+ 1610 5
= 12447 264
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 261 12452
imp 12453 89
imp 589 12454
imp 12446 12455
all 12456
all 12457
all 12458
spec 603 627 2566
spec 12459 262 12460
spec 12439 5 12461
spec 12422 1 12462
spec 12392 12394 12463
mp 643 12464 2566
= 11476 12211
imp 12466 89
all 12467
imp 12468 89
* 1143 634
s 12470
* 12471 127
s 12472
= 12378 12473
imp 12474 89
all 12475
imp 12476 89
* 12473 5
= 12378 12478
imp 12479 89
all 12480
imp 12481 89
imp 12477 12482
= 12407 17
imp 12484 89
all 12485
imp 12486 89
= 12407 69
imp 12488 89
all 12489
imp 12490 89
imp 12487 12491
all 12492
spec 434 9769 2566
spec 12493 12148 12494
spec 12483 12393 12495
= 7 627
imp 12497 89
all 12498
imp 12499 89
* 6 634
s 12501
* 12502 1
= 12503 12473
imp 12504 89
all 12505
imp 12506 89
imp 12500 12507
spec 12508 5 2566
mp 626 12509 2566
mp 12469 12496 12510
mp 12377 12465 12511
intro 12512
intro 12513
gen 12514
gen 12515
mp 12226 12373 12516
intro 12517
mp 12229 12235 12518
intro 12519
mp 12197 2566 12520
intro 12521
gen 12522
mp 12156 12179 12523
intro 12524
dne 12525
intro 12526
intro 12527
intro 12528
gen 12529
gen 12530
gen 12531
gen 12532
mp 667 12145 12533
intro 12534
mp 261 2566 2566
intro 12536
intro 12537
mp 270 2566 12538
intro 12539
dne 12540
mp 261 2566 12541
mp 268 2566 2566
intro 12543
intro 12544
mp 270 2566 12545
intro 12546
dne 12547
= 2331 12180
imp 12549 89
all 12550
imp 12551 89
= 11410 17
imp 12553 89
all 12554
+ 10872 127
= 5301 12556
imp 12557 89
all 12558
imp 12559 89
* 8 9269
+ 12561 112
= 2331 12562
spec 12558 8 2566
* 18 10867
+ 12565 127
= 3225 12566
* 5 9269
+ 12568 112
= 1 634
refl 627
law 12571
subst 12570 627 12569 2566 12572
* 17 10867
+ 12574 127
+ 12575 1
= 12576 12566
* 10867 5
= 1 12578
refl 11410
law 12580
subst 12579 11410 17 2566 12581
subst 3282 17 11410 12582 3573
+ 12575 12578
= 12584 1
* 127 262
* 1 12586
* 1 262
* 5 12586
* 5 262
+ 12590 112
+ 12589 12591
+ 5 12592
+ 12588 12593
+ 12587 12594
+ 1 12595
= 1 12566
= 12566 1
+ 12589 12590
+ 5 12599
+ 12588 12600
+ 12587 12601
+ 1 12602
+ 12603 112
* 262 627
* 5 12605
* 5 627
* 17 12605
* 17 627
+ 12608 12609
+ 17 12610
+ 12607 12611
+ 12606 12612
+ 5 12613
+ 12614 127
= 12615 1
+ 12602 112
+ 1 12617
+ 12613 127
+ 5 12619
= 12620 8
= 12619 1
+ 12601 112
+ 12587 12623
+ 12612 127
+ 12606 12625
+ 12606 1
= 12626 12627
= 12625 1
+ 12600 112
+ 12588 12630
+ 12611 127
+ 12607 12632
+ 12607 1
= 12633 12634
= 12632 1
+ 12599 112
+ 5 12637
+ 12610 127
+ 17 12639
= 12640 25
+ 12610 1
+ 12609 1
+ 12608 12643
= 12642 12644
* 627 634
* 112 12646
+ 12647 5
+ 12648 1
+ 12647 8
= 12649 12650
all 12651
spec 23 12589 2566
spec 12652 12590 12653
spec 12645 112 12654
refl 12638
law 12656
subst 12641 12637 12592 12655 12657
+ 12611 1
+ 17 12642
= 12659 12660
+ 112 8
= 159 12662
all 12663
spec 23 5 2566
spec 12664 12599 12665
spec 12661 112 12666
subst 12636 12638 12593 12658 12667
refl 12631
law 12669
subst 12635 12630 12593 12668 12670
+ 12612 1
+ 12607 12659
= 12672 12673
* 17 634
+ 12675 5
+ 12676 1
+ 12675 8
= 12677 12678
all 12679
spec 23 12588 2566
spec 12680 12600 12681
spec 12674 112 12682
subst 12629 12631 12594 12671 12683
refl 12624
law 12685
subst 12628 12623 12594 12684 12686
+ 12613 1
+ 12606 12672
= 12688 12689
* 17 12646
+ 12691 5
+ 12692 1
+ 12691 8
= 12693 12694
all 12695
spec 23 12587 2566
spec 12696 12601 12697
spec 12690 112 12698
subst 12622 12624 12595 12687 12699
refl 12618
law 12701
subst 12621 12617 12595 12700 12702
+ 12614 1
+ 5 12688
= 12704 12705
spec 23 1 2566
spec 22 12602 12707
spec 12706 112 12708
subst 12616 12618 12596 12703 12709
= 12566 3154
= 12565 1
+ 12586 262
+ 51 12713
* 13 12714
+ 12605 627
+ 51 12716
* 9559 12717
= 12718 1
+ 12587 12588
+ 1 12720
+ 12721 12600
+ 12606 12607
+ 5 12723
+ 12724 12611
= 12725 1
+ 12720 12600
+ 1 12727
+ 12723 12611
+ 5 12729
= 12730 8
+ 12723 1
+ 12606 12634
= 12732 12733
spec 12696 12588 12697
spec 12734 12600 12735
refl 12728
law 12737
subst 12731 12727 12602 12736 12738
+ 12724 1
+ 5 12732
= 12740 12741
spec 22 12720 12707
spec 12742 12600 12743
subst 12726 12728 12603 12739 12744
* 1 12714
* 5 12714
+ 12746 12747
* 5 12717
* 17 12717
+ 12749 12750
= 12751 1
+ 12721 12747
+ 12724 12750
= 12754 12740
= 12750 1
* 5 51
* 5 12713
+ 12757 12758
* 17 51
* 17 12716
+ 12760 12761
= 12762 1
+ 5 12758
+ 17 12761
= 12765 25
+ 12605 1
* 17 12767
+ 12608 70
= 12768 12769
* 112 8
+ 148 423
= 12771 12772
all 12773
spec 74 5 2566
spec 12774 12586 12775
spec 12770 262 12776
refl 12764
law 12778
subst 12766 12758 12599 12777 12779
+ 1 12761
= 12762 12781
spec 53 5 2566
refl 12759
law 12784
subst 12782 12757 5 12783 12785
subst 12763 12764 12600 12780 12786
* 17 216
+ 12760 70
= 12788 12789
spec 12774 51 12775
spec 12790 12713 12791
subst 12756 12759 12600 12787 12792
refl 12753
law 12794
subst 12755 12747 12600 12793 12795
+ 1 12750
= 12751 12797
= 12749 1
* 1 12713
+ 52 12800
* 5 12716
+ 12757 12802
= 12803 1
+ 1 12800
+ 5 12802
= 12806 8
* 5 12767
+ 12606 59
= 12808 12809
spec 74 1 2566
spec 73 12586 12811
spec 12810 262 12812
refl 12805
law 12814
subst 12807 12800 12720 12813 12815
+ 1 12802
= 12803 12817
spec 53 1 2566
refl 12801
law 12820
subst 12818 52 1 12819 12821
subst 12804 12805 12721 12816 12822
* 5 216
+ 12757 59
= 12824 12825
spec 73 51 12811
spec 12826 12713 12827
subst 12799 12801 12721 12823 12828
refl 12748
law 12830
subst 12798 12746 12721 12829 12831
subst 12752 12753 12722 12796 12832
* 9559 1
+ 59 70
= 12834 12835
spec 80 1 2566
spec 79 5 12837
spec 12836 12714 12838
subst 12719 12748 12722 12833 12839
subst 12719 12722 12603 12745 12840
* 13 9269
* 9559 10867
= 12843 12834
= 10867 1
+ 12713 51
+ 12716 51
= 12847 1
+ 51 262
+ 12586 12849
+ 12605 216
+ 51 12767
= 12851 12852
+ 12646 8
+ 12646 1
+ 5 12855
= 12854 12856
all 12857
spec 34 12586 2566
spec 12858 51 12859
spec 12853 262 12860
+ 12586 5923
+ 627 51
+ 12605 12863
= 12864 12767
spec 4609 51 4610
refl 12862
law 12867
subst 12865 5923 12849 12866 12868
+ 12716 1
+ 12605 1751
= 12870 12871
+ 12646 5
+ 12873 1
= 12874 12854
all 12875
spec 23 12586 2566
spec 12876 262 12877
spec 12872 51 12878
subst 12848 12862 12850 12869 12879
subst 12848 12850 12714 12861 12880
s 12713
= 1 12847
+ 12713 0
s 12884
+ 12716 0
s 12886
= 12887 193
add0 12713
law 12889
refl 12885
law 12891
subst 12888 12884 12713 12890 12892
addS 12713 0
law 12894
subst 12848 12885 12882 12893 12895
refl 12846
law 12897
subst 12883 12846 12882 12896 12898
= 10867 193
= 10866 1
* 5910 262
* 12849 627
= 12903 1
+ 262 12586
spec 4609 12586 4610
+ 8880 12586
* 51 627
+ 12908 12605
+ 1 12605
= 12909 12910
spec 56 262 2566
refl 12907
law 12913
subst 12911 8880 262 12912 12914
* 12849 1
* 262 1
+ 55 12917
= 12916 12918
* 4645 1
+ 55 59
= 12920 12921
all 12922
spec 80 51 2566
spec 12923 127 12924
spec 12919 262 12925
subst 12904 12907 12905 12915 12926
subst 12904 12905 12713 12906 12927
* 1 627
= 10866 12929
= 678 1
= 1 5923
= 5923 1
= 5544 193
add0 127
law 12935
refl 3164
law 12937
subst 12934 3163 127 12936 12938
addS 127 0
law 12940
subst 12933 3164 676 12939 12941
refl 3158
law 12943
subst 12932 3158 676 12942 12944
subst 12931 3158 5910 5929 12945
refl 9268
law 12947
subst 12930 676 5910 12946 12948
subst 12901 12902 12713 12928 12949
refl 9269
law 12951
subst 12900 9268 12713 12950 12952
subst 12845 12882 12846 12899 12953
subst 12845 12846 12714 12881 12954
refl 12842
law 12956
subst 12844 9269 12714 12955 12957
= 12565 10872
spec 12127 1 12128
refl 12561
law 12961
subst 12959 8 13 12960 12962
subst 12712 12842 12715 12958 12963
subst 12712 12715 12603 12841 12964
refl 12562
law 12966
subst 12711 12561 12603 12965 12967
subst 12598 12604 12596 12710 12968
subst 12597 12562 12596 12969 12967
+ 12593 12721
+ 12609 127
+ 12608 12972
+ 17 12973
+ 12974 12724
= 12975 1
+ 12588 12592
+ 12587 12977
+ 1 12978
+ 5 12979
+ 12607 12973
+ 12606 12981
+ 5 12982
+ 17 12983
= 12984 1
+ 5 12978
+ 1 12986
+ 17 12982
+ 5 12988
= 12989 8
= 12988 1
+ 5 12977
+ 12587 12992
+ 17 12981
+ 12606 12994
= 12995 12627
+ 17 12634
+ 12607 25
= 12997 12998
+ 5 113
= 12662 13000
all 13001
spec 34 5 2566
spec 13002 12588 13003
spec 12999 12592 13004
refl 12993
law 13006
subst 12996 12992 12594 13005 13007
+ 17 12627
+ 12606 25
= 13009 13010
spec 13002 12587 13003
spec 13011 12977 13012
subst 12991 12993 12595 13008 13013
refl 12987
law 13015
subst 12990 12986 12595 13014 13016
spec 13002 1 13003
spec 32 12978 13018
subst 12985 12987 12596 13017 13019
+ 12592 12721
+ 5 13021
+ 12973 12724
+ 17 13023
= 13024 25
= 13023 1
+ 12588 12591
+ 12587 13027
+ 1 13028
+ 12589 13029
+ 12607 12972
+ 12606 13031
+ 5 13032
+ 12608 13033
= 13034 1
+ 12589 13028
+ 1 13036
+ 12608 13032
+ 5 13038
= 13039 8
= 13038 1
+ 12589 13027
+ 12587 13042
+ 12608 13031
+ 12606 13044
= 13045 12627
+ 12608 12634
+ 12608 1
+ 12607 13048
= 13047 13049
+ 12647 1
+ 5 13051
= 12650 13052
all 13053
spec 34 12589 2566
spec 13054 12588 13055
spec 13050 12591 13056
refl 13043
law 13058
subst 13046 13042 12977 13057 13059
+ 12608 12627
+ 12606 13048
= 13061 13062
spec 13054 12587 13055
spec 13063 13027 13064
subst 13041 13043 12978 13060 13065
refl 13037
law 13067
subst 13040 13036 12978 13066 13068
+ 12608 8
+ 5 13048
= 13070 13071
spec 13054 1 13055
spec 13072 13028 13073
subst 13035 13037 12979 13069 13074
+ 12591 12721
+ 12589 13076
+ 12972 12724
+ 12608 13078
= 13079 13048
= 13078 1
+ 12588 112
+ 12587 13082
+ 1 13083
+ 12590 13084
+ 12607 127
+ 12606 13086
+ 5 13087
+ 12609 13088
= 13089 1
+ 12590 13083
+ 1 13091
+ 12609 13087
+ 5 13093
= 13094 8
= 13093 1
+ 12590 13082
+ 12587 13097
+ 12609 13086
+ 12606 13099
= 13100 12627
+ 12609 12634
+ 12607 12643
= 13102 13103
* 112 634
+ 13105 8
+ 13105 1
+ 5 13107
= 13106 13108
all 13109
spec 34 12590 2566
spec 13110 12588 13111
spec 13104 112 13112
refl 13098
law 13114
subst 13101 13097 13027 13113 13115
+ 12609 12627
+ 12606 12643
= 13117 13118
spec 13110 12587 13111
spec 13119 13082 13120
subst 13096 13098 13028 13116 13121
refl 13092
law 13123
subst 13095 13091 13028 13122 13124
+ 12609 8
+ 5 12643
= 13126 13127
spec 13110 1 13111
spec 13128 13083 13129
subst 13090 13092 13029 13125 13130
+ 112 12721
+ 12590 13132
+ 127 12724
+ 12609 13134
= 13135 12643
= 13134 1
+ 112 12720
+ 1 13138
+ 127 12723
+ 5 13140
= 13141 8
= 13140 1
+ 112 12588
+ 12587 13144
+ 127 12607
+ 12606 13146
= 13147 12627
spec 3155 12588 3156
refl 13145
law 13150
subst 13148 13144 13082 13149 13151
+ 127 12627
+ 12606 128
= 13153 13154
+ 262 8
+ 5 1774
= 13156 13157
all 13158
spec 34 112 2566
spec 13159 12587 13160
spec 13155 12588 13161
subst 13143 13145 13083 13152 13162
refl 13139
law 13164
subst 13142 13138 13083 13163 13165
spec 13159 1 13160
spec 5917 12720 13167
subst 13137 13139 13084 13166 13168
refl 13133
law 13170
subst 13136 13132 13084 13169 13171
+ 12972 1
+ 12609 128
= 13173 13174
+ 13105 5
+ 13176 1
= 13177 13106
all 13178
spec 23 12590 2566
spec 13179 112 13180
spec 13175 12721 13181
subst 13081 13133 13085 13172 13182
subst 13081 13085 13029 13131 13183
refl 13077
law 13185
subst 13080 13076 13029 13184 13186
+ 12973 1
+ 12608 13173
= 13188 13189
spec 12652 12591 12653
spec 13190 12721 13191
subst 13026 13077 13030 13187 13192
subst 13026 13030 12979 13075 13193
refl 13022
law 13195
subst 13025 13021 12979 13194 13196
+ 12974 1
+ 17 13188
= 13198 13199
spec 12664 12592 12665
spec 13200 12721 13201
subst 12976 13022 12980 13197 13202
subst 12976 12980 12596 13020 13203
+ 12593 11410
+ 12974 12578
= 13206 13198
= 12578 1
* 12714 1
* 12717 5
= 13210 1
* 12713 1
+ 55 13212
* 12716 5
+ 217 13214
= 13215 1
+ 1 13212
+ 5 13214
= 13218 8
= 13214 1
* 12586 1
+ 13221 12917
* 12605 5
* 627 5
+ 13223 13224
= 13225 1
+ 12587 12917
+ 12606 13224
= 13228 12627
* 627 1
= 13230 12929
spec 66 262 2566
spec 13231 1 13232
refl 13227
law 13234
subst 13229 12917 12588 13233 13235
+ 1 13224
= 13225 13237
= 13223 1
* 127 12588
* 262 12607
= 13241 1
* 1 127
* 13243 262
* 12590 1
* 5 12917
= 13245 13246
spec 86 1 2566
spec 85 127 13248
spec 13247 262 13249
* 127 1
* 13251 262
* 262 5
* 13253 627
= 13254 12929
= 12917 12588
spec 66 127 2566
spec 13256 1 13257
refl 13252
law 13259
subst 13255 13251 13243 13258 13260
= 1 13254
* 13253 1
* 262 59
= 13263 13264
* 13224 1
* 627 59
= 13266 13267
all 13268
spec 86 127 2566
spec 13269 1 13270
spec 13265 262 13271
subst 13262 13252 13240 13272 13260
subst 13242 13252 13244 13261 13273
subst 13242 13244 12587 13250 13274
* 127 12917
* 262 13224
= 13277 12917
refl 13276
law 13279
subst 13278 12917 12588 13233 13280
* 12605 1
* 262 13230
= 13282 13283
spec 13269 262 13270
spec 13284 1 13285
subst 13239 13276 13240 13281 13286
subst 13239 13240 12587 13275 13287
refl 13222
law 13289
subst 13238 13221 12587 13288 13290
subst 13226 13227 12720 13236 13291
* 12716 1
+ 13282 13230
= 13293 13294
* 12873 1
* 12646 1
+ 13297 59
= 13296 13298
all 13299
spec 80 12586 2566
spec 13300 262 13301
spec 13295 1 13302
subst 13220 13222 12720 13292 13303
refl 13217
law 13305
subst 13219 13212 12720 13304 13306
+ 1 13214
= 13215 13308
spec 56 1 2566
refl 13213
law 13311
subst 13309 55 1 13310 13312
subst 13216 13217 12721 13307 13313
* 12717 1
+ 55 13293
= 13315 13316
spec 12923 12713 12924
spec 13317 1 13318
subst 13211 13213 12721 13314 13319
= 12578 64
subst 13321 9269 12714 12955 12581
subst 13208 13209 12721 13320 13322
refl 13205
law 13324
subst 13207 11410 12721 13323 13325
+ 1 12578
= 12584 13327
= 12575 1
= 12575 3154
= 12574 1
= 12574 70
refl 12568
law 13333
subst 13332 9269 12714 12955 13334
subst 13331 12747 12600 12793 13335
refl 12569
law 13337
subst 13330 12568 12600 13336 13338
subst 13329 12630 12593 12668 13339
+ 12569 11410
refl 13341
law 13342
subst 13328 12569 12593 13340 13343
subst 12585 13205 12971 13326 13344
subst 12585 12971 12596 13204 13345
subst 12585 12596 12562 12970 13346
subst 12577 11410 17 12583 13347
subst 12567 12569 627 12573 13348
mp 12563 12564 13349
intro 13350
mp 12560 2566 13351
intro 13352
gen 13353
mp 12555 2566 13354
intro 13355
dne 13356
mp 12552 2566 13357
intro 13358
gen 13359
mp 267 12548 13360
intro 13361
dne 13362
mp 594 12542 13363
intro 13364
intro 13365
intro 13366
gen 13367
gen 13368
gen 13369
gen 13370
gen 13371
mp 604 12535 13372
intro 13373
* 127 112
+ 13375 17
* 781 13376
+ 112 13377
= 13378 1
* 5 112
* 1 13380
* 17 112
* 1 13382
* 112 112
* 17 13384
* 1 13385
+ 17 13382
+ 5 13387
+ 13386 13388
+ 13383 13389
+ 13381 13390
+ 64 13391
* 5 13376
+ 13393 112
* 13394 676
+ 13395 17
= 1 13396
= 13396 1
+ 13386 13387
+ 13383 13399
+ 13381 13400
+ 64 13401
+ 13402 5
* 5 17
* 17 127
* 5 13405
* 112 127
* 5 13407
* 127 127
* 112 13409
* 5 13410
+ 112 13407
+ 13411 13412
+ 13408 13413
+ 13406 13414
+ 13404 13415
+ 13416 17
= 13417 1
+ 13401 5
+ 64 13419
+ 13415 17
+ 13404 13421
+ 13404 1
= 13422 13423
= 13421 1
+ 13400 5
+ 13381 13426
+ 13414 17
+ 13406 13428
+ 13406 1
= 13429 13430
= 13428 1
+ 13399 5
+ 13383 13433
+ 13413 17
+ 13408 13435
+ 13408 1
= 13436 13437
= 13435 1
+ 13387 5
+ 13386 13440
+ 13412 17
+ 13411 13442
+ 13411 1
= 13443 13444
= 13442 1
+ 5 13382
+ 17 13447
+ 112 25
+ 17 113
= 13449 13450
spec 5918 5 5919
spec 13451 13382 13452
+ 13382 5
+ 17 13454
+ 13407 17
+ 112 13456
= 13457 113
+ 13407 1
+ 1 13407
= 13459 13460
spec 15 13382 2566
spec 13461 5 13462
refl 13455
law 13464
subst 13458 13454 13447 13463 13465
+ 13412 1
+ 112 13459
= 13467 13468
spec 5938 13382 5939
spec 13469 5 13470
subst 13446 13455 13448 13466 13471
subst 13446 13448 13388 13453 13472
refl 13441
law 13474
subst 13445 13440 13388 13473 13475
+ 13413 1
+ 13411 13467
= 13477 13478
* 262 262
* 127 13480
* 17 13481
+ 13482 5
+ 13483 1
+ 13482 8
= 13484 13485
all 13486
spec 23 13386 2566
spec 13487 13387 13488
spec 13479 5 13489
subst 13439 13441 13389 13476 13490
refl 13434
law 13492
subst 13438 13433 13389 13491 13493
+ 13414 1
+ 13408 13477
= 13495 13496
* 17 12586
+ 13498 5
+ 13499 1
+ 13498 8
= 13500 13501
all 13502
spec 23 13383 2566
spec 13503 13399 13504
spec 13497 5 13505
subst 13432 13434 13390 13494 13506
refl 13427
law 13508
subst 13431 13426 13390 13507 13509
+ 13415 1
+ 13406 13495
= 13511 13512
* 112 262
* 17 13514
+ 13515 5
+ 13516 1
+ 13515 8
= 13517 13518
all 13519
spec 23 13381 2566
spec 13520 13400 13521
spec 13513 5 13522
subst 13425 13427 13391 13510 13523
refl 13420
law 13525
subst 13424 13419 13391 13524 13526
+ 13416 1
+ 13404 13511
= 13528 13529
+ 13454 1
+ 13382 8
= 13531 13532
all 13533
spec 23 64 2566
spec 13534 13401 13535
spec 13530 5 13536
subst 13418 13420 13392 13527 13537
= 13396 42
= 13395 1
+ 13383 17
+ 64 13541
* 13542 3150
+ 13408 112
+ 13404 13544
* 13545 5910
= 13546 1
+ 64 13381
+ 13548 13400
+ 13404 13406
+ 13550 1
+ 13404 13430
= 13551 13552
spec 13534 13381 13535
spec 13553 13400 13554
* 64 3150
* 13541 3150
+ 13556 13557
* 13404 5910
* 13544 5910
+ 13559 13560
= 13561 1
+ 13548 13557
+ 13550 13560
= 13564 13551
= 13560 1
+ 13383 13386
+ 13567 13387
+ 13408 13411
+ 13569 1
+ 13408 13444
= 13570 13571
spec 13503 13386 13504
spec 13572 13387 13573
* 13383 3150
* 17 3150
+ 13575 13576
* 13408 5910
* 112 5910
+ 13578 13579
= 13580 1
+ 13567 13576
+ 13569 13579
= 13583 13570
= 13579 1
+ 12760 13382
* 112 51
+ 13587 13407
= 13588 13460
spec 53 17 2566
refl 13586
law 13591
subst 13589 12760 17 13590 13592
* 112 216
+ 13587 423
= 13594 13595
* 127 8
* 127 5
+ 13598 13251
= 13597 13599
all 13600
spec 74 17 2566
spec 13601 51 13602
spec 13596 112 13603
subst 13585 13586 13387 13593 13604
refl 13582
law 13606
subst 13584 13576 13387 13605 13607
+ 1 13579
= 13580 13609
= 13578 1
* 13383 51
* 13383 112
+ 13612 13613
* 13408 51
* 13408 127
+ 13615 13616
= 13617 1
+ 13383 13613
+ 13408 13616
= 13620 13437
= 13616 1
* 13382 112
* 1 13623
* 13407 127
* 5 13625
= 13626 59
* 13407 1
* 112 13251
= 13628 13629
* 13598 1
* 127 59
= 13631 13632
all 13633
spec 86 17 2566
spec 13634 112 13635
spec 13630 112 13636
refl 13624
law 13638
subst 13627 13623 13385 13637 13639
* 13408 1
* 5 13628
= 13641 13642
spec 85 13382 13248
spec 13643 112 13644
subst 13622 13624 13386 13640 13645
refl 13619
law 13647
subst 13621 13613 13386 13646 13648
+ 1 13616
= 13617 13650
spec 53 13383 2566
refl 13614
law 13653
subst 13651 13612 13383 13652 13654
subst 13618 13619 13567 13649 13655
* 13408 216
+ 13615 13641
= 13657 13658
* 13498 8
* 13498 5
* 13498 1
+ 13661 13662
= 13660 13663
all 13664
spec 74 13383 2566
spec 13665 51 13666
spec 13659 112 13667
subst 13611 13614 13567 13656 13668
refl 13577
law 13670
subst 13610 13575 13567 13669 13671
subst 13581 13582 13568 13608 13672
* 13544 1
+ 13641 423
= 13674 13675
* 13499 1
+ 13662 59
= 13677 13678
all 13679
spec 80 13383 2566
spec 13680 17 13681
spec 13676 3150 13682
subst 13566 13577 13568 13673 13683
subst 13566 13568 13400 13574 13684
refl 13563
law 13686
subst 13565 13557 13400 13685 13687
+ 1 13560
= 13561 13689
= 13559 1
* 64 51
* 64 112
+ 13692 13693
* 13404 51
* 13404 127
+ 13695 13696
= 13697 1
+ 64 13693
+ 13404 13696
= 13700 13423
* 13404 1
* 5 70
= 13702 13703
spec 85 5 13248
spec 13704 112 13705
refl 13699
law 13707
subst 13701 13693 13381 13706 13708
+ 1 13696
= 13697 13710
spec 53 64 2566
refl 13694
law 13713
subst 13711 13692 64 13712 13714
subst 13698 13699 13548 13709 13715
* 13404 216
+ 13695 13702
= 13717 13718
* 13382 8
* 13382 5
* 13382 1
+ 13721 13722
= 13720 13723
all 13724
spec 74 64 2566
spec 13725 51 13726
spec 13719 112 13727
subst 13691 13694 13548 13716 13728
refl 13558
law 13730
subst 13690 13556 13548 13729 13731
subst 13562 13563 13549 13688 13732
* 13545 1
+ 13702 13674
= 13734 13735
* 13454 1
+ 13722 59
= 13737 13738
all 13739
spec 80 64 2566
spec 13740 13541 13741
spec 13736 3150 13742
subst 13547 13558 13549 13733 13743
subst 13547 13549 13402 13555 13744
* 13542 249
* 13545 676
= 13747 13734
refl 13746
law 13749
subst 13748 249 3150 3185 13750
* 1 676
= 13395 13752
= 13394 1
+ 64 13383
+ 13755 17
+ 13404 13408
+ 13757 1
+ 13404 13437
= 13758 13759
spec 13534 13383 13535
spec 13760 17 13761
= 13394 3225
= 13393 1
* 1 13447
* 5 25
+ 13404 59
= 13766 13767
spec 73 5 12811
spec 13768 13382 13769
= 13393 59
= 13376 1
= 13376 42
= 13251 13243
spec 66 112 2566
spec 13774 17 13775
refl 573
law 13777
subst 13773 479 13382 13776 13778
subst 13772 13454 13447 13463 13779
refl 576
law 13781
subst 13771 573 13447 13780 13782
subst 13764 13765 13755 13770 13783
refl 577
law 13785
subst 13763 576 13755 13784 13786
subst 13754 13756 13542 13762 13787
refl 578
law 13789
subst 13753 577 13542 13788 13790
subst 13540 13746 13543 13751 13791
subst 13540 13543 13402 13745 13792
refl 579
law 13794
subst 13539 578 13402 13793 13795
subst 13398 13403 13392 13538 13796
subst 13397 579 13392 13797 13795
+ 13386 13447
+ 13383 13799
+ 13381 13800
+ 64 13801
+ 17 13802
+ 17 13407
+ 13411 13804
+ 13408 13805
+ 13406 13806
+ 13404 13807
+ 112 13808
= 13809 1
+ 17 13801
+ 64 13811
+ 112 13807
+ 13404 13813
= 13814 13423
= 13813 1
+ 17 13800
+ 13381 13817
+ 112 13806
+ 13406 13819
= 13820 13430
= 13819 1
+ 17 13799
+ 13383 13823
+ 112 13805
+ 13408 13825
= 13826 13437
= 13825 1
+ 13386 13448
+ 112 13804
+ 13411 13830
= 13831 13444
refl 13829
law 13833
subst 13832 13448 13388 13453 13834
+ 112 13444
+ 13411 113
= 13836 13837
spec 5918 13386 5919
spec 13838 13447 13839
subst 13828 13829 13389 13835 13840
refl 13824
law 13842
subst 13827 13823 13389 13841 13843
+ 112 13437
+ 13408 113
= 13845 13846
spec 5918 13383 5919
spec 13847 13799 13848
subst 13822 13824 13390 13844 13849
refl 13818
law 13851
subst 13821 13817 13390 13850 13852
+ 112 13430
+ 13406 113
= 13854 13855
spec 5918 13381 5919
spec 13856 13800 13857
subst 13816 13818 13391 13853 13858
refl 13812
law 13860
subst 13815 13811 13391 13859 13861
+ 112 13423
+ 13404 113
= 13863 13864
spec 5918 64 5919
spec 13865 13801 13866
subst 13810 13812 13392 13862 13867
= 13378 113
= 13377 1
* 1 112
+ 1 13871
+ 51 13872
* 13873 13447
* 5 127
+ 5 13875
+ 51 13876
* 13877 13804
= 13878 1
+ 13381 13567
+ 64 13880
+ 13447 13881
+ 13406 13569
+ 13404 13883
+ 13804 13884
= 13885 1
+ 13386 13382
+ 13383 13887
+ 13381 13888
+ 64 13889
+ 5 13890
+ 13411 13407
+ 13408 13892
+ 13406 13893
+ 13404 13894
+ 17 13895
= 13896 1
+ 5 13889
+ 64 13898
+ 17 13894
+ 13404 13900
= 13901 13423
= 13900 1
+ 5 13888
+ 13381 13904
+ 17 13893
+ 13406 13906
= 13907 13430
= 13906 1
+ 5 13887
+ 13383 13910
+ 17 13892
+ 13408 13912
= 13913 13437
+ 17 13444
+ 13411 25
= 13915 13916
spec 13002 13386 13003
spec 13917 13382 13918
refl 13911
law 13920
subst 13914 13910 13799 13919 13921
+ 17 13437
+ 13408 25
= 13923 13924
spec 13002 13383 13003
spec 13925 13887 13926
subst 13909 13911 13800 13922 13927
refl 13905
law 13929
subst 13908 13904 13800 13928 13930
+ 17 13430
+ 13406 25
= 13932 13933
spec 13002 13381 13003
spec 13934 13888 13935
subst 13903 13905 13801 13931 13936
refl 13899
law 13938
subst 13902 13898 13801 13937 13939
+ 17 13423
+ 13404 25
= 13941 13942
spec 13002 64 13003
spec 13943 13889 13944
subst 13897 13899 13802 13940 13945
+ 13382 13881
+ 5 13947
+ 13407 13884
+ 17 13949
= 13950 25
= 13949 1
+ 13382 13880
+ 64 13953
+ 13407 13883
+ 13404 13955
= 13956 13423
= 13955 1
+ 13382 13567
+ 13381 13959
+ 13407 13569
+ 13406 13961
= 13962 13430
= 13961 1
+ 13382 13386
+ 13383 13965
+ 13407 13411
+ 13408 13967
= 13968 13437
spec 13461 13386 13462
refl 13966
law 13971
subst 13969 13965 13887 13970 13972
+ 13407 13437
+ 13408 13459
= 13974 13975
+ 12586 8
+ 12586 1
+ 5 13978
= 13977 13979
all 13980
spec 34 13382 2566
spec 13981 13383 13982
spec 13976 13386 13983
subst 13964 13966 13888 13973 13984
refl 13960
law 13986
subst 13963 13959 13888 13985 13987
+ 13407 13430
+ 13406 13459
= 13989 13990
spec 13981 13381 13982
spec 13991 13567 13992
subst 13958 13960 13889 13988 13993
refl 13954
law 13995
subst 13957 13953 13889 13994 13996
+ 13407 13423
+ 13404 13459
= 13998 13999
spec 13981 64 13982
spec 14000 13880 14001
subst 13952 13954 13890 13997 14002
refl 13948
law 14004
subst 13951 13947 13890 14003 14005
+ 13804 1
+ 17 13459
= 14007 14008
spec 12664 13382 12665
spec 14009 13881 14010
subst 13886 13948 13891 14006 14011
subst 13886 13891 13802 13946 14012
* 51 13447
* 13872 13447
+ 14014 14015
* 51 13804
* 13876 13804
+ 14017 14018
= 14019 1
+ 13447 14015
+ 13804 14018
= 14022 14007
= 14018 1
+ 13381 13386
+ 13755 14025
+ 13406 13411
+ 13757 14027
= 14028 1
+ 13383 14025
+ 64 14030
+ 13408 14027
+ 13404 14032
= 14033 13423
+ 13408 13430
+ 13406 13437
= 14035 14036
+ 13498 1
+ 5 14038
= 13501 14039
all 14040
spec 34 13383 2566
spec 14041 13381 14042
spec 14037 13386 14043
refl 14031
law 14045
subst 14034 14030 13880 14044 14046
spec 13760 14025 13761
subst 14029 14031 13881 14047 14048
* 13871 13447
+ 13765 14050
* 5 13804
* 13875 13804
+ 14052 14053
= 14054 1
+ 13755 14050
+ 13757 14053
= 14057 13758
= 14053 1
* 13871 5
* 13871 13382
+ 14060 14061
* 13875 17
* 13875 13407
+ 14063 14064
= 14065 1
+ 13381 14061
+ 13406 14064
= 14068 13430
= 14064 1
* 112 13382
* 1 14071
* 127 13407
* 5 14073
= 14074 59
= 14073 1
* 479 112
* 13375 127
= 14078 13243
refl 14077
law 14080
subst 14079 479 13382 13776 14081
= 1 14078
* 13375 1
* 127 423
= 14084 14085
all 13265
spec 86 112 2566
spec 14087 17 14088
spec 14086 112 14089
subst 14083 14077 14071 14090 14081
subst 14076 14077 13623 14082 14091
subst 14076 13623 13385 13637 14092
refl 14072
law 14094
subst 14075 14071 13385 14093 14095
* 13875 1
* 5 13251
= 14097 14098
spec 85 112 13248
spec 14099 13382 14100
subst 14070 14072 13386 14096 14101
refl 14067
law 14103
subst 14069 14061 13386 14102 14104
+ 1 14064
= 14065 14106
= 14063 1
* 1 148
* 5 146
= 14110 59
spec 13774 5 13775
refl 14109
law 14113
subst 14111 148 13380 14112 14114
spec 14099 5 14100
subst 14108 14109 13381 14115 14116
refl 14062
law 14118
subst 14107 14060 13381 14117 14119
subst 14066 14067 14025 14105 14120
* 13875 25
+ 14063 14097
= 14122 14123
* 17 262
* 14125 8
* 14125 5
* 14125 1
+ 14127 14128
= 14126 14129
all 14130
spec 74 13871 2566
spec 14131 5 14132
spec 14124 13382 14133
subst 14059 14062 14025 14121 14134
refl 14056
law 14136
subst 14058 14050 14025 14135 14137
+ 1 14053
= 14054 14139
refl 14051
law 14141
subst 14140 13765 13755 13770 14142
subst 14055 14056 14026 14138 14143
* 13876 1
+ 59 14097
= 14145 14146
spec 79 13871 12837
spec 14147 13447 14148
subst 14024 14051 14026 14144 14149
subst 14024 14026 13881 14049 14150
refl 14021
law 14152
subst 14023 14015 13881 14151 14153
+ 1 14018
= 14019 14155
= 14017 1
* 51 13382
+ 217 14158
* 51 13407
+ 8023 14160
= 14161 1
+ 5 14158
+ 17 14160
= 14164 25
spec 56 13382 2566
refl 14163
law 14167
subst 14165 14158 13382 14166 14168
+ 1 14160
= 14161 14170
spec 56 5 2566
refl 14159
law 14173
subst 14171 217 5 14172 14174
subst 14162 14163 13447 14169 14175
* 51 25
+ 8023 55
= 14177 14178
* 51 8
+ 217 55
= 14180 14181
all 14182
spec 74 51 2566
spec 14183 5 14184
spec 14179 13382 14185
subst 14157 14159 13447 14176 14186
refl 14016
law 14188
subst 14156 14014 13447 14187 14189
subst 14020 14021 13882 14154 14190
* 13877 1
+ 55 14145
= 14192 14193
spec 12923 13872 12924
spec 14194 13447 14195
subst 13879 14016 13882 14191 14196
subst 13879 13882 13802 14013 14197
* 13873 573
* 13877 13376
= 14200 14192
refl 14199
law 14202
subst 14201 573 13447 13780 14203
* 1 13376
= 13377 14205
= 781 1
+ 13872 51
+ 13876 51
= 14209 1
+ 51 13871
+ 1 14211
+ 5 216
= 14213 4655
spec 34 1 2566
spec 33 51 14215
spec 14214 13871 14216
+ 13871 51
+ 1 14218
+ 13875 51
+ 5 14220
= 14221 8
+ 13875 1
+ 1 13875
= 14223 14224
spec 15 13871 2566
spec 14225 51 14226
refl 14219
law 14228
subst 14222 14218 14211 14227 14229
+ 13876 1
+ 5 14223
= 14231 14232
spec 22 13871 12707
spec 14233 51 14234
subst 14210 14219 14212 14230 14235
subst 14210 14212 13873 14217 14236
s 13872
= 1 14209
+ 13872 0
s 14240
+ 13876 0
s 14242
= 14243 193
add0 13872
law 14245
refl 14241
law 14247
subst 14244 14240 13872 14246 14248
addS 13872 0
law 14250
subst 14210 14241 14238 14249 14251
refl 14208
law 14253
subst 14239 14208 14238 14252 14254
= 781 193
= 683 1
* 3150 1
* 5910 5
= 14259 1
+ 55 423
+ 217 13598
= 14262 1
+ 1 423
+ 5 13598
= 14265 8
spec 13774 1 13775
refl 14264
law 14268
subst 14266 423 13871 14267 14269
+ 1 13598
= 14262 14271
refl 14261
law 14273
subst 14272 55 1 13310 14274
subst 14263 14264 13872 14270 14275
* 5910 1
+ 55 13251
= 14277 14278
spec 12923 112 12924
spec 14279 1 14280
subst 14260 14261 13872 14276 14281
= 683 64
refl 358
law 14284
subst 14283 249 3150 3185 14285
subst 14257 14258 13872 14282 14286
refl 572
law 14288
subst 14256 358 13872 14287 14289
subst 14207 14238 14208 14255 14290
subst 14207 14208 13873 14237 14291
refl 574
law 14293
subst 14206 572 13873 14292 14294
subst 13870 14199 13874 14204 14295
subst 13870 13874 13802 14198 14296
refl 575
law 14298
subst 13869 574 13802 14297 14299
subst 13379 13803 13392 13868 14300
subst 13379 13392 579 13798 14301
gen 14302
gen 14303
gen 14304
gen 14305
mp 584 13374 14306
intro 14307
imp 553 12152
all 14309
imp 14310 89
all 14311
imp 14312 89
imp 204 14313
all 14314
spec 14314 1 2566
spec 92 1 2566
mp 92 14316 14317
intro 14318
imp 357 12152
all 14320
imp 14321 89
all 14322
imp 14323 89
imp 509 14324
imp 14314 14325
all 14326
= 7 0
imp 14328 89
all 14329
imp 14330 89
imp 14331 562
all 14332
imp 14333 89
all 14334
imp 14335 89
imp 97 14336
ind 14314
* 6 112
s 14339
* 14340 1
* 373 0
s 14342
= 14341 14343
imp 14344 89
all 14345
imp 14346 89
imp 14331 14347
all 14348
spec 14334 0 2566
spec 181 1 2566
imp 97 186
imp 10742 14352
imp 108 1859
imp 1592 14354
all 14355
spec 125 193 2566
spec 14356 0 14357
spec 14353 1 14358
mp 14331 14359 2566
mp 97 14360 6064
mp 180 14351 14361
intro 14362
dne 14363
intro 14364
gen 14365
mp 14349 14350 14366
intro 14367
intro 14368
mp 14337 14338 14369
spec 11369 5 11370
mp 102 14371 11372
mp 509 14372 2566
mp 204 2566 14373
= 7 676
imp 14375 89
all 14376
imp 14377 89
* 10867 17
s 14379
= 12162 14380
imp 14381 89
all 14382
imp 14383 89
imp 14378 14384
all 14385
imp 14386 89
all 14387
imp 14388 89
* 514 5
= 14390 12342
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
= 113 112
imp 14397 89
all 14398
imp 14399 89
* 629 5
= 14401 12353
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 3023 14408
imp 3232 14409
imp 10865 14410
imp 10858 14411
imp 2171 10911
imp 414 14413
all 14414
* 800 5
s 12378
= 14416 14417
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 509 14424
imp 3985 14425
imp 14415 14426
imp 4724 14427
all 14428
= 216 634
imp 14430 89
all 14431
imp 14432 89
= 59 805
imp 14434 89
all 14435
imp 14436 89
imp 494 14437
imp 414 14438
all 14439
* 833 5
* 8571 1
s 14442
= 14441 14443
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 509 14450
imp 505 14451
imp 14440 14452
imp 14433 14453
all 14454
all 14455
spec 530 112 2566
spec 14456 17 14457
spec 14429 17 14458
spec 14412 5 14459
mp 490 14460 2566
mp 501 14461 2566
spec 92 17 2566
mp 14400 14462 14463
mp 855 14464 2566
= 7 678
imp 14466 89
all 14467
imp 14468 89
* 12471 17
s 14470
= 12503 14471
imp 14472 89
all 14473
imp 14474 89
imp 14469 14475
all 14476
imp 14477 89
all 14478
imp 14479 89
= 7 1143
imp 14481 89
all 14482
imp 14483 89
* 11119 1
* 11150 17
s 14486
= 14485 14487
imp 14488 89
all 14489
imp 14490 89
imp 14484 14491
all 14492
imp 14493 89
all 14494
imp 14495 89
* 127 14471
+ 14497 17
* 12471 14498
s 14499
= 12503 14500
imp 14501 89
all 14502
imp 14503 89
imp 14469 14504
all 14505
* 17 12342
+ 14507 1
spec 14494 14508 2566
* 833 1
= 14510 5
imp 14511 89
all 14512
imp 14513 89
s 12578
* 12211 14515
* 112 14515
+ 14517 5
* 10867 14518
s 14519
= 1 14500
* 12471 1
s 14522
* 127 14523
+ 14524 1
* 12471 14525
s 14526
* 12473 14523
= 14527 14528
* 11150 1
s 14530
* 5 14531
+ 14532 1
* 11150 14533
s 14534
* 11150 5
s 14536
* 14537 14531
= 14535 14538
all 14539
spec 541 10867 2566
spec 14540 112 14541
spec 14529 5 14542
refl 14520
law 14544
subst 14521 14520 14516 14543 14545
imp 6582 89
* 12473 14471
= 12503 14548
imp 14549 89
all 14550
imp 14551 89
* 11150 262
s 14553
= 14510 14554
imp 14555 89
all 14556
imp 14557 89
* 14554 5
= 14510 14559
imp 14560 89
all 14561
imp 14562 89
imp 14558 14563
= 12423 17
imp 14565 89
all 14566
imp 14567 89
= 12423 69
imp 14569 89
all 14570
imp 14571 89
imp 14568 14572
all 14573
* 193 627
s 14575
spec 434 14576 2566
spec 14574 12211 14577
spec 14564 14515 14578
= 7 262
imp 14580 89
all 14581
imp 14582 89
= 14485 14554
imp 14584 89
all 14585
imp 14586 89
imp 12500 14587
spec 14588 1 2566
spec 209 127 12104
spec 437 1 2566
spec 436 127 14591
mp 14469 14592 2566
mp 1566 14590 14593
mp 14547 14594 2566
mp 14583 14589 14595
mp 12507 14579 14596
mp 14552 2566 14597
intro 14598
* 11150 112
s 14600
* 14554 14601
= 14485 14602
imp 14603 89
all 14604
imp 14605 89
subst 3691 1 127 2566 3695
* 1143 805
s 14608
* 14609 1
= 14610 5
imp 14611 89
all 14612
imp 14613 89
* 14515 12211
= 1 14548
* 12473 1
* 1 12473
= 14617 14618
spec 66 12211 2566
spec 14619 14515 14620
refl 14516
law 14622
subst 14616 14516 14615 14621 14623
* 8522 1
= 14625 14471
imp 14626 89
all 14627
imp 14628 89
= 14610 14601
imp 14630 89
all 14631
imp 14632 89
* 14601 5
= 14610 14634
imp 14635 89
all 14636
imp 14637 89
imp 14633 14638
* 873 838
s 14640
* 14641 1
= 14642 17
imp 14643 89
all 14644
imp 14645 89
= 14642 69
imp 14647 89
all 14648
imp 14649 89
imp 14646 14650
all 14651
spec 434 8470 2566
spec 14652 14515 14653
spec 14639 12211 14654
* 8470 17
= 14656 14515
spec 14627 17 2566
mp 14657 14658 2566
intro 14659
mp 14629 14655 14660
subst 14614 14615 14516 14624 14661
subst 14606 127 1 14607 14662
mp 14552 2566 14663
intro 14664
mp 14547 14599 14665
intro 14666
dne 14667
subst 14514 14516 14520 14546 14668
intro 14669
gen 14670
mp 14506 14509 14671
intro 14672
mp 14496 2566 14673
intro 14674
gen 14675
mp 14393 2566 14676
intro 14677
dne 14678
mp 14480 2566 14679
intro 14680
gen 14681
mp 14396 14465 14682
intro 14683
dne 14684
mp 14389 2566 14685
intro 14686
gen 14687
mp 14312 14374 14688
intro 14689
dne 14690
intro 14691
intro 14692
gen 14693
mp 14327 14370 14694
mp 14315 14319 14695
intro 14696
intro 14697
gen 14698
gen 14699
mp 571 14308 14700
intro 14701
s 148
* 17 14703
+ 14704 5
* 112 14705
s 14706
= 14707 1
* 17 17
* 5 14709
* 1 14710
* 1 17
+ 14712 13404
+ 14711 14713
+ 51 14714
s 479
* 14716 14703
= 1 14717
= 14717 1
+ 51 13404
+ 51 14712
* 14720 14721
+ 51 13382
+ 51 13380
* 14723 14724
= 14725 1
+ 14711 13404
+ 14721 14727
* 5 13385
+ 14729 13382
+ 14724 14730
= 14731 1
+ 14712 14727
+ 51 14733
+ 13380 14730
+ 51 14735
= 14736 216
+ 14729 1
+ 13380 14738
+ 13380 1
+ 14729 14740
= 14739 14741
+ 13405 8
+ 13405 1
+ 5 14744
= 14743 14745
all 14746
spec 34 14712 2566
spec 14747 14711 14748
spec 14742 13404 14749
refl 14734
law 14751
subst 14737 14733 14714 14750 14752
+ 14724 1
+ 51 14740
= 14754 14755
spec 4657 14712 4658
spec 14756 14727 14757
subst 14732 14734 14715 14753 14758
* 51 14721
* 13404 14721
+ 14760 14761
* 51 14724
* 13382 14724
+ 14763 14764
= 14765 1
+ 14721 14761
+ 14724 14764
= 14768 14754
= 14764 1
+ 13404 14711
+ 13382 1
+ 1 13382
= 14772 14773
spec 15 13404 2566
spec 14774 14711 14775
* 13404 14712
+ 13695 14777
* 13382 51
* 13382 13380
+ 14779 14780
= 14781 1
+ 13404 14777
+ 13382 14780
= 14784 14772
= 14780 1
* 1 14709
* 5 14787
* 5 13384
* 17 14789
= 14790 1
* 64 14709
spec 13704 14709 13705
* 59 14709
* 69 13384
* 1 13384
= 14795 14796
= 70 14712
spec 66 5 2566
spec 14798 1 14799
refl 14794
law 14801
subst 14797 59 64 14800 14802
= 1 14795
* 148 1
* 112 59
= 14805 14806
all 14807
spec 86 5 2566
spec 14808 1 14809
spec 84 14709 14810
subst 14804 14794 14788 14811 14802
subst 14791 14794 14792 14803 14812
subst 14791 14792 14711 14793 14813
* 17 14712
* 5 14815
* 112 13380
* 17 14817
= 14818 70
= 14817 1
* 14712 17
* 13380 1
* 5 423
= 14822 14823
spec 85 17 13248
spec 14824 17 14825
* 70 17
* 148 112
= 14828 13871
= 423 13871
spec 66 17 2566
spec 14830 1 14831
refl 14827
law 14833
subst 14829 70 14712 14832 14834
= 1 14828
spec 13634 1 13635
spec 14807 17 14837
subst 14836 14827 14815 14838 14834
subst 14820 14827 14821 14835 14839
subst 14820 14821 14787 14826 14840
refl 14816
law 14842
subst 14819 14815 14787 14841 14843
* 17 423
= 13722 14845
spec 14808 17 14809
spec 14846 14712 14847
subst 14786 14816 14788 14844 14848
subst 14786 14788 14711 14814 14849
refl 14783
law 14851
subst 14785 14777 14711 14850 14852
+ 1 14780
= 14781 14854
spec 53 13404 2566
refl 14778
law 14857
subst 14855 13695 13404 14856 14858
subst 14782 14783 14771 14853 14859
* 13382 216
+ 14779 13722
= 14861 14862
* 13407 8
* 13407 5
+ 14865 13628
= 14864 14866
all 14867
spec 74 13404 2566
spec 14868 51 14869
spec 14863 14712 14870
subst 14770 14778 14771 14860 14871
subst 14770 14771 14727 14776 14872
refl 14767
law 14874
subst 14769 14761 14727 14873 14875
+ 1 14764
= 14765 14877
= 14763 1
* 51 51
* 51 14712
+ 14880 14881
* 51 13380
+ 14880 14883
= 14884 1
+ 51 14881
+ 51 14883
= 14887 216
spec 56 14712 2566
refl 14886
law 14890
subst 14888 14881 14712 14889 14891
+ 1 14883
= 14884 14893
spec 56 51 2566
refl 14882
law 14896
subst 14894 14880 51 14895 14897
subst 14885 14886 14721 14892 14898
* 51 216
+ 14880 55
= 14900 14901
spec 14183 51 14184
spec 14902 14712 14903
subst 14879 14882 14721 14899 14904
refl 14762
law 14906
subst 14878 14760 14721 14905 14907
subst 14766 14767 14728 14876 14908
* 14723 1
+ 55 13722
= 14910 14911
spec 12923 13404 12924
spec 14912 14721 14913
subst 14726 14762 14728 14909 14914
subst 14726 14728 14715 14759 14915
* 14720 532
* 14723 14703
= 14918 14910
= 14703 1
+ 14712 51
+ 1 13380
= 14740 14922
spec 15 14712 2566
spec 14923 51 14924
s 14712
+ 13380 51
= 1 14927
= 14927 1
+ 14712 0
s 14930
+ 13380 0
s 14932
= 14933 193
add0 14712
law 14935
refl 14931
law 14937
subst 14934 14930 14712 14936 14938
addS 14712 0
law 14940
subst 14929 14931 14926 14939 14941
refl 14921
law 14943
subst 14928 14921 14926 14942 14944
= 14703 193
refl 532
law 14947
subst 14946 70 14712 14832 14948
subst 14920 14926 14921 14945 14949
subst 14920 14921 14721 14925 14950
refl 14917
law 14952
subst 14919 532 14721 14951 14953
* 1 14703
= 14717 14955
= 14716 1
+ 13404 51
spec 14774 51 14775
s 13404
+ 13382 51
= 1 14961
= 14961 1
+ 13404 0
s 14964
+ 13382 0
s 14966
= 14967 193
add0 13404
law 14969
refl 14965
law 14971
subst 14968 14964 13404 14970 14972
addS 13404 0
law 14974
subst 14963 14965 14960 14973 14975
refl 14958
law 14977
subst 14962 14958 14960 14976 14978
= 14716 193
spec 14830 5 14831
refl 537
law 14982
subst 14980 69 13404 14981 14983
subst 14957 14960 14958 14979 14984
subst 14957 14958 14720 14959 14985
refl 538
law 14987
subst 14956 537 14720 14986 14988
subst 14719 14917 14722 14954 14989
subst 14719 14722 14715 14916 14990
subst 14718 538 14715 14991 14988
+ 14714 51
+ 13380 13382
+ 14729 14994
+ 14995 51
= 14996 1
+ 51 14713
+ 14711 14998
+ 14729 216
+ 51 14738
= 15000 15001
* 17 13410
+ 15003 8
+ 15003 1
+ 5 15005
= 15004 15006
all 15007
spec 34 14711 2566
spec 15008 51 15009
spec 15002 14713 15010
+ 14713 51
+ 14711 15012
+ 14994 51
+ 14729 15014
= 15015 14738
= 15014 1
+ 14712 14720
+ 13380 216
= 15019 14755
spec 14747 51 14748
spec 15020 13404 15021
+ 14712 14958
+ 13380 14961
= 15024 14740
refl 15023
law 15026
subst 15025 14958 14720 14959 15027
+ 14994 1
+ 13380 14772
= 15029 15030
+ 13405 5
+ 15032 1
= 15033 14743
all 15034
spec 23 14712 2566
spec 15035 13404 15036
spec 15031 51 15037
subst 15017 15023 15018 15028 15038
subst 15017 15018 14998 15022 15039
refl 15013
law 15041
subst 15016 15012 14998 15040 15042
+ 14995 1
+ 14729 15029
= 15044 15045
+ 15003 5
+ 15047 1
= 15048 15004
all 15049
spec 23 14711 2566
spec 15050 14713 15051
spec 15046 51 15052
subst 14997 15013 14999 15043 15053
subst 14997 14999 14715 15011 15054
s 14714
= 1 14996
+ 14714 0
s 15058
+ 14995 0
s 15060
= 15061 193
add0 14714
law 15063
refl 15059
law 15065
subst 15062 15058 14714 15064 15066
addS 14714 0
law 15068
subst 14997 15059 15056 15067 15069
refl 14993
law 15071
subst 15057 14993 15056 15070 15072
= 14707 193
= 14706 1
* 1 13404
+ 15076 5
+ 1 15077
* 17 15078
* 5 13382
+ 15080 17
+ 5 15081
* 112 15082
= 15083 1
* 17 15077
+ 70 15085
* 112 15081
+ 148 15087
= 15088 1
+ 14712 15085
+ 13380 15087
= 15091 14740
= 15087 1
* 17 15076
+ 15094 69
* 112 15080
+ 15096 479
= 15097 1
+ 14711 69
+ 14729 479
= 15100 14738
refl 15099
law 15102
subst 15101 69 13404 14981 15103
+ 1 479
= 15097 15105
= 15096 1
* 17 13404
* 1 15108
* 5 14071
= 15110 59
= 14071 1
* 13404 17
spec 14846 17 14847
* 69 17
= 14077 13871
refl 15115
law 15117
subst 15116 69 13404 14981 15118
= 1 14077
* 479 1
* 112 70
= 15121 15122
spec 13634 5 13635
spec 15123 17 15124
subst 15120 15115 15108 15125 15118
subst 15112 15115 15113 15119 15126
subst 15112 15113 14710 15114 15127
refl 15109
law 15129
subst 15111 15108 14710 15128 15130
* 14712 13404
spec 14824 13404 14825
* 70 13404
* 148 13382
= 15135 13383
refl 15134
law 15137
subst 15136 70 14712 14832 15138
= 1 15135
spec 14807 13404 14837
subst 15140 15134 15094 15141 15138
subst 15107 15134 15132 15139 15142
subst 15107 15132 15109 15133 15143
subst 15107 15109 14711 15131 15144
refl 15095
law 15146
subst 15106 15094 14711 15145 15147
subst 15098 15099 14727 15104 15148
+ 15080 1
* 112 15150
+ 15096 423
= 15151 15152
spec 13601 15076 13602
spec 15153 5 15154
subst 15093 15095 14727 15149 15155
refl 15090
law 15157
subst 15092 15085 14727 15156 15158
+ 1 15087
= 15088 15160
refl 15086
law 15162
subst 15161 70 14712 14832 15163
subst 15089 15090 14733 15159 15164
spec 13601 1 13602
spec 12773 15077 15166
subst 15084 15086 14733 15165 15167
subst 15084 14733 14714 14750 15168
= 14706 423
= 14705 1
+ 15077 1
+ 15081 5
= 15173 1
+ 15076 13
+ 15080 8
+ 5 15150
= 15176 15177
* 17 13407
+ 15179 8
+ 15179 1
+ 5 15181
= 15180 15182
all 15183
spec 34 15076 2566
spec 15184 1 15185
spec 15178 5 15186
+ 15076 8
+ 15080 18
= 15189 15150
refl 15188
law 15191
subst 15190 8 13 12960 15192
+ 15081 1
+ 15080 25
= 15194 15195
+ 15179 5
+ 15197 1
= 15198 15180
all 15199
spec 23 15076 2566
spec 15200 5 15201
spec 15196 1 15202
subst 15174 15188 15175 15193 15203
subst 15174 15175 15078 15187 15204
= 14705 13
= 14704 1
* 5 14721
* 17 14724
= 15209 1
+ 5 15076
spec 12127 15076 12128
* 5 14712
+ 12757 15213
* 17 13380
+ 12760 15215
= 15216 1
+ 5 15213
+ 17 15215
= 15219 25
= 15215 1
* 64 17
spec 13704 17 13705
* 59 17
* 69 112
= 15225 13871
refl 15224
law 15227
subst 15226 59 64 14800 15228
= 1 15225
spec 84 17 14810
subst 15230 15224 15213 15231 15228
subst 15221 15224 15222 15229 15232
subst 15221 15222 15076 15223 15233
refl 15218
law 15235
subst 15220 15213 15076 15234 15236
+ 1 15215
= 15216 15238
refl 15214
law 15240
subst 15239 12757 5 12783 15241
subst 15217 15218 15211 15237 15242
spec 12790 14712 12791
subst 15210 15214 15211 15243 15244
subst 15210 15211 15077 15212 15245
= 14704 70
refl 533
law 15248
subst 15247 532 14721 14951 15249
subst 15207 15208 15077 15246 15250
refl 534
law 15252
subst 15206 533 15077 15251 15253
subst 15171 15172 15078 15205 15254
refl 535
law 15256
subst 15170 534 15078 15255 15257
subst 15075 15079 14714 15169 15258
refl 536
law 15260
subst 15074 535 14714 15259 15261
subst 14708 15056 14993 15073 15262
subst 14708 14993 14715 15055 15263
subst 14708 14715 538 14992 15264
gen 15265
gen 15266
gen 15267
mp 542 14702 15268
intro 15269
* 7129 5
* 8470 1
s 15272
= 15271 15273
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
= 58 262
imp 15281 89
all 15282
spec 10864 193 2566
spec 329 1 2566
mp 329 15284 15285
imp 750 186
imp 10704 15287
spec 14356 17 14357
spec 15288 112 15289
+ 193 5
= 15291 17
spec 551 5 2566
+ 6 17
= 15294 1
+ 51 13
+ 168 5
= 1 15297
= 15297 1
+ 5970 5
= 15300 1
+ 51 18
= 15302 216
refl 4655
law 15304
subst 15303 8 13 12960 15305
+ 5970 1
+ 51 25
= 15307 15308
spec 4657 5 4658
spec 15309 1 15310
subst 15301 4655 15296 15306 15311
= 15297 13
spec 12127 51 12128
= 1 2791
= 2791 1
= 5998 193
add0 5
law 15318
refl 2828
law 15320
subst 15317 2827 5 15319 15321
addS 5 0
law 15323
subst 15316 2828 6 15322 15324
refl 1828
law 15326
subst 15315 1828 6 15325 15327
subst 2774 1828 4645 15314 15328
refl 7
law 15330
subst 15313 6 4645 15329 15331
subst 15299 4654 15296 15312 15332
subst 15298 7 15296 15333 15331
+ 216 5
spec 4656 5 4659
= 15294 42
refl 15291
law 15338
subst 15337 193 216 2841 15339
subst 15295 15335 15296 15336 15340
subst 15295 15296 7 15334 15341
subst 15295 7 17 2566 15342
mp 15292 15293 15343
intro 15344
mp 553 15290 15345
mp 4987 15346 2566
mp 3023 15286 15347
* 7212 5
s 14625
= 15349 15350
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
* 7129 1
* 7128 7128
* 7128 15359
s 15360
= 15358 15361
imp 15362 89
all 15363
= 216 7128
imp 15365 89
all 15366
imp 15367 89
spec 477 510 2566
= 216 683
imp 15370 89
all 15371
imp 15372 89
imp 414 15373
imp 12290 15374
spec 421 168 2566
spec 15375 262 15376
mp 3061 15377 12321
mp 4724 15378 2566
mp 15368 15369 15379
* 7266 5
s 14610
= 15381 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
* 676 17
* 676 7211
* 15390 15391
+ 15392 5
* 7212 15393
= 15394 15350
imp 15395 89
all 15396
imp 15397 89
* 249 7128
* 3506 15399
+ 15400 1
spec 15387 15401 2566
* 7129 15401
* 8470 15400
s 15404
= 15403 15405
spec 15396 15400 2566
= 15394 1
* 7129 15400
+ 15409 15358
* 7212 15392
+ 15411 15349
= 15412 1
+ 15409 15361
* 7211 7211
* 7211 15415
s 15416
+ 15411 15417
= 15418 1
* 628 15400
s 15420
+ 15409 15421
* 9064 15392
s 15423
+ 15411 15424
= 15425 1
+ 7129 628
* 15427 15400
s 15428
+ 7212 9064
* 15430 15392
s 15431
* 1 15392
s 15433
= 15432 15434
= 1 8522
= 8522 1
+ 249 168
* 15438 627
s 15439
+ 676 249
* 15441 634
s 15442
= 15443 1
+ 7128 628
s 15445
= 1 15430
+ 7212 1
+ 7211 1
s 15449
= 15448 15450
spec 11 7128 2566
spec 15451 628 15452
refl 15427
law 15454
subst 15447 15427 15446 15453 15455
= 15443 193
* 15441 1
+ 686 358
= 15458 15459
+ 678 5
* 15461 1
+ 11580 59
= 15462 15463
all 15464
spec 80 249 2566
spec 15465 168 15466
spec 15460 627 15467
refl 15440
law 15469
subst 15457 15439 15445 15468 15470
subst 15444 15446 15427 15456 15471
* 1 634
s 15473
= 8522 15474
+ 249 17
s 15476
= 1 15441
addS 249 17
law 15479
refl 15438
law 15481
subst 15478 15438 15477 15480 15482
+ 676 112
= 1 15484
refl 15476
law 15486
subst 15485 15476 127 2566 15487
subst 3566 127 15476 15488 3568
subst 12931 15477 15438 15483 15489
refl 8470
law 15491
subst 15475 676 15438 15490 15492
subst 15437 15440 15427 15472 15493
subst 15436 8470 15427 15494 15492
refl 15429
law 15496
subst 15435 15427 8470 15495 15497
+ 15409 15420
s 15499
+ 15411 15423
s 15501
= 15502 193
= 1 15431
* 15430 1
* 7212 1
* 9064 1
+ 15506 15507
= 15505 15508
+ 7266 5
* 15510 1
* 7266 1
+ 15512 59
= 15511 15513
all 15514
spec 80 7129 2566
spec 15515 628 15516
spec 15509 15400 15517
refl 15428
law 15519
subst 15504 15428 15499 15518 15520
refl 15500
law 15522
subst 15503 15499 15428 15521 15523
addS 15409 15420
law 15525
subst 15426 15500 15429 15524 15526
subst 15426 15429 15405 15498 15527
+ 15411 193
= 15418 15529
= 1 15423
= 15423 1
* 168 3506
* 627 15399
* 15533 15534
* 634 15391
* 1 15536
= 15537 15416
* 249 15390
= 1 15539
= 15539 1
* 168 5
* 249 15542
* 249 17
* 676 15544
= 15545 686
refl 15543
law 15547
subst 15546 15542 627 2566 15548
+ 15080 13380
+ 13404 15550
+ 5 15551
= 1 15545
= 15545 1
+ 5 13404
* 3150 15555
* 5910 13387
= 15557 1
+ 15555 15550
+ 13387 1
+ 17 14772
= 15560 15561
spec 12664 13404 12665
spec 15562 15550 15563
* 51 15555
* 112 15555
+ 15565 15566
* 51 13387
* 127 13387
+ 15568 15569
= 15570 1
+ 15555 15566
+ 13387 15569
= 15573 15560
= 15569 1
+ 13380 15080
+ 1 13405
= 14744 15577
spec 15 13380 2566
spec 15578 15080 15579
* 112 13404
+ 148 15581
* 127 13382
+ 146 15583
= 15584 1
+ 13380 15581
+ 13405 15583
= 15587 14744
= 15583 1
* 5 479
* 17 13375
= 15591 70
refl 15590
law 15593
subst 15592 479 13382 13776 15594
* 13380 17
* 13405 1
* 17 13251
= 15597 15598
spec 14808 112 14809
spec 15599 17 15600
* 148 17
* 146 112
= 15603 13871
refl 15602
law 15605
subst 15604 148 13380 14112 15606
= 1 15603
* 146 1
* 127 70
= 15609 15610
spec 14087 5 14088
spec 15611 17 15612
subst 15608 15602 15581 15613 15606
subst 15589 15602 15596 15607 15614
subst 15589 15596 15590 15601 15615
subst 15589 15590 15080 15595 15616
refl 15586
law 15618
subst 15588 15581 15080 15617 15619
+ 1 15583
= 15584 15621
refl 15582
law 15623
subst 15622 148 13380 14112 15624
subst 15585 15586 15576 15620 15625
* 127 25
+ 146 13251
= 15627 15628
* 262 8
+ 13253 12917
= 15630 15631
all 15632
spec 74 112 2566
spec 15633 5 15634
spec 15629 13404 15635
subst 15575 15582 15576 15626 15636
subst 15575 15576 15550 15580 15637
refl 15572
law 15639
subst 15574 15566 15550 15638 15640
+ 1 15569
= 15570 15642
= 15568 1
* 51 13404
+ 217 15645
+ 8023 14158
= 15647 1
+ 5 15645
+ 17 14158
= 15650 25
spec 56 13404 2566
refl 15649
law 15653
subst 15651 15645 13404 15652 15654
+ 1 14158
= 15647 15656
refl 15646
law 15658
subst 15657 217 5 14172 15659
subst 15648 15649 15555 15655 15660
spec 14179 13404 14185
subst 15644 15646 15555 15661 15662
refl 15567
law 15664
subst 15643 15565 15555 15663 15665
subst 15571 15572 15559 15641 15666
spec 14279 15555 14280
subst 15558 15567 15559 15667 15668
subst 15558 15559 15552 15564 15669
* 3150 15542
* 5910 15544
= 15672 14277
= 15544 1
* 5970 5
* 3150 17
= 15676 1
+ 217 69
+ 8023 479
= 15679 1
+ 5 69
+ 17 479
= 15682 25
refl 15681
law 15684
subst 15683 69 13404 14981 15685
= 15679 15105
refl 15678
law 15688
subst 15687 217 5 14172 15689
subst 15680 15681 15555 15686 15690
= 14258 14261
spec 12923 17 12924
spec 15692 5 15693
subst 15677 15678 15555 15691 15694
= 15544 14712
refl 15542
law 15697
subst 15696 168 5970 6009 15698
subst 15674 15675 15555 15695 15699
refl 15671
law 15701
subst 15673 15542 15555 15700 15702
* 1 15544
= 15545 15704
subst 15705 249 3150 3185 15548
subst 15554 15671 15556 15703 15706
subst 15554 15556 15552 15670 15707
subst 15553 15543 15552 15708 15548
+ 5 13380
* 5970 15710
+ 17 13405
* 3150 15712
= 15713 1
+ 13404 15080
+ 15710 15715
+ 13382 15179
+ 15712 15717
= 15718 1
+ 13380 15715
+ 5 15720
+ 13405 15717
+ 17 15722
= 15723 25
= 15722 1
+ 13404 15576
+ 13405 15179
+ 13382 15727
= 15728 14772
refl 15726
law 15730
subst 15729 15576 15550 15580 15731
+ 13405 14772
+ 13382 14744
= 15733 15734
+ 13514 8
+ 13514 1
+ 5 15737
= 15736 15738
all 15739
spec 34 13380 2566
spec 15740 13404 15741
spec 15735 15080 15742
subst 15725 15726 15551 15732 15743
refl 15721
law 15745
subst 15724 15720 15551 15744 15746
+ 15712 1
+ 17 14744
= 15748 15749
spec 12664 13380 12665
spec 15750 15715 15751
subst 15719 15721 15552 15747 15752
* 51 15710
* 17 15710
+ 15754 15755
* 51 15712
* 112 15712
+ 15757 15758
= 15759 1
+ 15710 15755
+ 15712 15758
= 15762 15748
= 15758 1
+ 69 15215
* 112 13405
+ 479 15766
= 15767 1
+ 13404 15215
+ 13382 15766
= 15770 14772
= 15766 1
* 13404 112
spec 14846 112 14847
* 479 127
= 15775 13243
refl 15225
law 15777
subst 15776 69 13404 14981 15778
= 1 15775
spec 15123 112 15124
subst 15780 15225 15215 15781 15778
subst 15772 15225 15773 15779 15782
subst 15772 15773 15080 15774 15783
refl 15769
law 15785
subst 15771 15215 15080 15784 15786
+ 1 15766
= 15767 15788
refl 15765
law 15790
subst 15789 69 13404 14981 15791
subst 15768 15769 15715 15787 15792
* 112 25
+ 479 423
= 15794 15795
spec 13601 5 13602
spec 15796 13380 15797
subst 15764 15765 15715 15793 15798
refl 15761
law 15800
subst 15763 15755 15715 15799 15801
+ 1 15758
= 15759 15803
= 15757 1
+ 217 14883
* 51 13405
+ 8023 15807
= 15808 1
+ 5 14883
+ 17 15807
= 15811 25
spec 56 13380 2566
refl 15810
law 15814
subst 15812 14883 13380 15813 15815
+ 1 15807
= 15808 15817
refl 15806
law 15819
subst 15818 217 5 14172 15820
subst 15809 15810 15710 15816 15821
spec 14179 13380 14185
subst 15805 15806 15710 15822 15823
refl 15756
law 15825
subst 15804 15754 15710 15824 15826
subst 15760 15761 15716 15802 15827
spec 15692 15710 15693
subst 15714 15756 15716 15828 15829
subst 15714 15716 15552 15753 15830
* 5970 3506
* 3150 15390
= 15833 14258
= 15390 1
* 3150 5
* 5910 17
= 15837 1
+ 217 148
+ 8023 146
= 15840 1
+ 5 148
+ 17 146
= 15843 25
refl 15842
law 15845
subst 15844 148 13380 14112 15846
+ 1 146
= 15840 15848
refl 15839
law 15850
subst 15849 217 5 14172 15851
subst 15841 15842 15710 15847 15852
spec 14279 5 14280
subst 15838 15839 15710 15853 15854
= 15390 14712
refl 3506
law 15857
subst 15856 249 3150 3185 15858
subst 15835 15836 15710 15855 15859
refl 15832
law 15861
subst 15834 3506 15710 15860 15862
* 1 15390
= 15539 15864
refl 15533
law 15866
subst 15865 168 5970 6009 15867
subst 15541 15832 15711 15863 15868
subst 15541 15711 15552 15831 15869
subst 15541 15552 15543 15709 15870
subst 15541 15543 7128 15549 15871
subst 15540 15533 7128 15872 15867
* 7211 1
= 15874 15416
= 1 15536
= 15536 1
* 627 249
* 15878 7128
* 634 676
* 15880 7211
* 1 7211
= 15881 15882
* 634 1
= 15884 15473
spec 66 627 2566
spec 15885 249 15886
refl 15879
law 15888
subst 15883 15878 7128 15887 15889
= 1 15881
* 15880 1
* 634 686
= 15892 15893
* 805 5
* 15895 1
* 805 59
= 15896 15897
all 15898
spec 86 627 2566
spec 15899 249 15900
spec 15894 7128 15901
subst 15891 15879 15534 15902 15889
subst 15877 15879 15359 15890 15903
refl 15534
law 15905
subst 15876 15534 15359 15904 15906
refl 15360
law 15908
subst 15875 15359 15534 15907 15909
subst 15538 7128 15533 15873 15910
* 15390 1
* 9064 15912
* 15539 15884
= 15913 15914
* 9083 59
* 805 1
* 683 15917
= 15916 15918
all 15919
* 6907 59
* 921 70
= 15921 15922
all 15923
all 15924
spec 485 168 2566
spec 15925 627 15926
spec 15920 3506 15927
spec 15915 15399 15928
subst 15532 15535 15360 15911 15929
refl 15420
law 15931
subst 15531 15420 15360 15930 15932
refl 15414
law 15934
subst 15530 15360 15420 15933 15935
subst 15419 15422 15405 15528 15936
+ 15411 1
= 15412 15938
refl 15410
law 15940
subst 15939 15358 15361 2566 15941
subst 15413 15414 15405 15937 15942
+ 15392 1
* 7212 15944
+ 15411 15506
= 15945 15946
* 7266 8
+ 15381 15512
= 15948 15949
all 15950
spec 74 7129 2566
spec 15951 15400 15952
spec 15947 1 15953
subst 15408 15410 15405 15943 15954
mp 15406 15407 15955
intro 15956
mp 15398 15402 15957
intro 15958
mp 15389 2566 15959
intro 15960
gen 15961
mp 15364 15380 15962
intro 15963
dne 15964
mp 15357 2566 15965
intro 15966
gen 15967
mp 15283 15348 15968
intro 15969
dne 15970
mp 15280 2566 15971
intro 15972
gen 15973
mp 508 2566 15974
intro 15975
dne 15976
intro 15977
intro 15978
intro 15979
intro 15980
gen 15981
gen 15982
gen 15983
gen 15984
mp 531 15270 15985
intro 15986
* 13375 69
= 15988 1
* 112 83
* 112 69
* 127 15991
= 15992 1
* 112 13703
* 146 148
= 1 15995
spec 15611 70 15612
refl 481
law 15998
subst 15996 481 15994 15997 15999
= 15992 13251
= 15991 1
* 17 148
= 1 16003
= 16003 1
= 16003 70
refl 13703
law 16007
subst 16006 70 14712 14832 16008
subst 16005 15213 15076 15234 16009
subst 16004 13703 15076 16010 16008
* 17 64
= 15581 1
* 1 69
= 15590 59
refl 16014
law 16016
subst 16015 69 13404 14981 16017
* 14712 5
spec 14824 5 14825
* 70 5
= 15602 14712
refl 16021
law 16023
subst 16022 70 14712 14832 16024
= 1 15602
spec 14807 5 14837
subst 16026 16021 16012 16027 16024
subst 16013 16021 16019 16025 16028
subst 16013 16019 16014 16020 16029
subst 16013 16014 15076 16018 16030
= 15991 423
refl 83
law 16033
subst 16032 59 64 14800 16034
subst 16002 16012 15076 16031 16035
subst 16002 15076 13703 16011 16036
refl 15990
law 16038
subst 16001 83 13703 16037 16039
subst 15993 15994 481 16000 16040
spec 14086 59 14089
subst 15989 15990 481 16041 16042
gen 16043
gen 16044
gen 16045
gen 16046
mp 486 15987 16047
intro 16048
spec 468 1 2566
mp 414 16050 2566
* 168 1
* 17 14709
s 16053
= 16052 16054
imp 16055 89
all 16056
imp 16057 89
s 59
* 6 16059
= 16060 472
spec 16056 16059 2566
s 64
* 193 16063
* 1 1
* 1 16065
s 16066
= 16064 16067
subst 6057 5 193 2566 6062
* 6 5
s 16070
* 3565 16071
= 16072 1
+ 16065 16066
+ 16065 16074
+ 16065 16075
+ 1 16076
+ 1 16077
+ 1 16078
+ 51 16079
+ 51 16080
* 193 193
* 193 16082
s 16083
* 6 6
* 6 16085
s 16086
= 1 16087
= 16087 1
+ 16080 51
+ 470 471
+ 470 16091
+ 470 16092
+ 5 16093
+ 5 16094
+ 5 16095
+ 51 16096
+ 16097 51
= 16098 1
+ 16079 51
+ 51 16100
+ 16096 51
+ 51 16102
= 16103 216
= 16102 1
+ 51 16078
+ 1 16106
spec 14214 16078 14216
+ 16078 51
+ 1 16109
+ 16095 51
+ 5 16111
= 16112 8
= 16111 1
+ 51 16077
+ 1 16115
spec 14214 16077 14216
+ 16077 51
+ 1 16118
+ 16094 51
+ 5 16120
= 16121 8
= 16120 1
+ 51 16076
+ 1 16124
spec 14214 16076 14216
+ 16076 51
+ 1 16127
+ 16093 51
+ 5 16129
= 16130 8
= 16129 1
+ 51 16075
+ 16065 16133
+ 470 216
+ 470 1
+ 51 16136
= 16135 16137
+ 14709 8
+ 14709 1
+ 5 16140
= 16139 16141
all 16142
spec 34 16065 2566
spec 16143 51 16144
spec 16138 16075 16145
+ 16075 51
+ 16065 16147
+ 16092 51
+ 470 16149
= 16150 16136
= 16149 1
+ 51 16074
+ 16065 16153
spec 16138 16074 16145
+ 16074 51
+ 16065 16156
+ 16091 51
+ 470 16158
= 16159 16136
= 16158 1
+ 51 16066
+ 16065 16162
spec 16138 16066 16145
+ 16066 51
+ 16065 16165
+ 471 51
+ 470 16167
= 16168 16136
+ 471 1
+ 1 471
= 16170 16171
spec 15 16066 2566
spec 16172 51 16173
refl 16166
law 16175
subst 16169 16165 16162 16174 16176
+ 16091 1
+ 470 16170
= 16178 16179
+ 14709 5
+ 16181 1
= 16182 16139
all 16183
spec 23 16065 2566
spec 16184 16066 16185
spec 16180 51 16186
subst 16161 16166 16163 16177 16187
subst 16161 16163 16153 16164 16188
refl 16157
law 16190
subst 16160 16156 16153 16189 16191
+ 16092 1
+ 470 16178
= 16193 16194
spec 16184 16074 16185
spec 16195 51 16196
subst 16152 16157 16154 16192 16197
subst 16152 16154 16133 16155 16198
refl 16148
law 16200
subst 16151 16147 16133 16199 16201
+ 16093 1
+ 470 16193
= 16203 16204
spec 16184 16075 16185
spec 16205 51 16206
subst 16132 16148 16134 16202 16207
subst 16132 16134 16124 16146 16208
refl 16128
law 16210
subst 16131 16127 16124 16209 16211
+ 16094 1
+ 5 16203
= 16213 16214
spec 22 16076 12707
spec 16215 51 16216
subst 16123 16128 16125 16212 16217
subst 16123 16125 16115 16126 16218
refl 16119
law 16220
subst 16122 16118 16115 16219 16221
+ 16095 1
+ 5 16213
= 16223 16224
spec 22 16077 12707
spec 16225 51 16226
subst 16114 16119 16116 16222 16227
subst 16114 16116 16106 16117 16228
refl 16110
law 16230
subst 16113 16109 16106 16229 16231
+ 16096 1
+ 5 16223
= 16233 16234
spec 22 16078 12707
spec 16235 51 16236
subst 16105 16110 16107 16232 16237
subst 16105 16107 16080 16108 16238
refl 16101
law 16240
subst 16104 16100 16080 16239 16241
+ 16097 1
+ 51 16233
= 16243 16244
spec 4657 16079 4658
spec 16245 51 16246
subst 16099 16101 16081 16242 16247
s 16080
= 1 16098
+ 16080 0
s 16251
+ 16097 0
s 16253
= 16254 193
add0 16080
law 16256
refl 16252
law 16258
subst 16255 16251 16080 16257 16259
addS 16080 0
law 16261
subst 16099 16252 16249 16260 16262
refl 16090
law 16264
subst 16250 16090 16249 16263 16265
= 16087 193
= 16086 1
+ 1 16065
+ 1 16269
+ 51 16270
* 216 16271
+ 5 470
+ 5 16273
+ 51 16274
* 4645 16275
= 16276 1
+ 1 16075
+ 16271 16278
+ 5 16092
+ 16275 16280
= 16281 1
+ 16270 16278
+ 51 16283
+ 16274 16280
+ 51 16285
= 16286 216
= 16285 1
+ 16269 16278
+ 1 16289
+ 16273 16280
+ 5 16291
= 16292 8
= 16291 1
+ 16065 16278
+ 1 16295
+ 470 16280
+ 5 16297
= 16298 8
+ 470 8
+ 5 16136
= 16300 16301
spec 16143 1 16144
spec 16302 16075 16303
refl 16296
law 16305
subst 16299 16295 16077 16304 16306
+ 16273 1
= 16308 16301
spec 22 16065 12707
spec 16309 16278 16310
subst 16294 16296 16078 16307 16311
refl 16290
law 16313
subst 16293 16289 16078 16312 16314
+ 16274 1
+ 5 16308
= 16316 16317
spec 22 16269 12707
spec 16318 16278 16319
subst 16288 16290 16079 16315 16320
refl 16284
law 16322
subst 16287 16283 16079 16321 16323
+ 16275 1
+ 51 16316
= 16325 16326
spec 4657 16270 4658
spec 16327 16278 16328
subst 16282 16284 16080 16324 16329
* 51 16271
* 1 16271
+ 16331 16332
* 51 16275
* 5 16275
+ 16334 16335
= 16336 1
+ 16271 16332
+ 16275 16335
= 16339 16325
= 16335 1
* 1 16270
+ 52 16342
* 5 16274
+ 12757 16344
= 16345 1
+ 1 16342
+ 5 16344
= 16348 8
= 16344 1
* 1 16269
+ 16065 16351
* 5 16273
+ 470 16353
= 16354 16136
* 5 8
+ 470 59
= 16356 16357
spec 73 1 12811
spec 16358 16065 16359
refl 16352
law 16361
subst 16355 16351 16074 16360 16362
spec 16358 16269 16359
subst 16350 16352 16075 16363 16364
refl 16347
law 16366
subst 16349 16342 16075 16365 16367
+ 1 16344
= 16345 16369
refl 16343
law 16371
subst 16370 52 1 12819 16372
subst 16346 16347 16278 16368 16373
spec 12826 16270 12827
subst 16341 16343 16278 16374 16375
refl 16338
law 16377
subst 16340 16332 16278 16376 16378
+ 1 16335
= 16336 16380
= 16334 1
* 51 16270
+ 14880 16383
* 51 16274
+ 14880 16385
= 16386 1
+ 51 16383
+ 51 16385
= 16389 216
= 16385 1
* 51 16269
+ 55 16392
* 51 16273
+ 217 16394
= 16395 1
+ 1 16392
+ 5 16394
= 16398 8
= 16394 1
* 51 16065
+ 55 16401
* 51 470
+ 217 16403
= 16404 1
+ 1 16401
+ 5 16403
= 16407 8
spec 56 16065 2566
refl 16406
law 16410
subst 16408 16401 16065 16409 16411
+ 1 16403
= 16404 16413
refl 16402
law 16415
subst 16414 55 1 13310 16416
subst 16405 16406 16269 16412 16417
spec 14183 1 14184
spec 14182 16065 16419
subst 16400 16402 16269 16418 16420
refl 16397
law 16422
subst 16399 16392 16269 16421 16423
+ 1 16394
= 16395 16425
refl 16393
law 16427
subst 16426 55 1 13310 16428
subst 16396 16397 16270 16424 16429
spec 14182 16269 16419
subst 16391 16393 16270 16430 16431
refl 16388
law 16433
subst 16390 16383 16270 16432 16434
+ 1 16385
= 16386 16436
refl 16384
law 16438
subst 16437 14880 51 14895 16439
subst 16387 16388 16271 16435 16440
spec 14902 16270 14903
subst 16382 16384 16271 16441 16442
refl 16333
law 16444
subst 16381 16331 16271 16443 16445
subst 16337 16338 16279 16379 16446
spec 12923 1 12924
spec 12922 16271 16448
subst 16277 16333 16279 16447 16449
subst 16277 16279 16080 16330 16450
* 216 16082
* 4645 16085
= 16453 12920
= 16085 1
* 216 216
* 4645 4645
= 16457 1
+ 216 16269
spec 4656 16269 4659
* 1 216
+ 14900 16461
* 51 4645
* 5 4645
+ 16463 16464
= 16465 1
+ 216 16461
+ 4645 16464
= 16468 4654
= 16464 1
+ 52 16065
+ 12757 470
+ 1 470
= 16472 16473
refl 16471
law 16475
subst 16474 52 1 12819 16476
spec 12826 1 12827
subst 16470 16471 16269 16477 16478
refl 16467
law 16480
subst 16469 16461 16269 16479 16481
+ 1 16464
= 16465 16483
= 16463 1
+ 14880 217
= 16486 1
+ 51 55
+ 51 217
= 16489 216
refl 16488
law 16491
subst 16490 55 1 13310 16492
+ 1 217
= 16486 16494
refl 14901
law 16496
subst 16495 14880 51 14895 16497
subst 16487 16488 216 16493 16498
spec 14902 1 14903
subst 16485 14901 216 16499 16500
refl 16462
law 16502
subst 16484 14900 216 16501 16503
subst 16466 16467 16459 16482 16504
spec 12922 216 16448
subst 16458 16462 16459 16505 16506
subst 16458 16459 16271 16460 16507
* 216 193
* 4645 6
= 16510 12920
refl 16509
law 16512
subst 16511 193 216 2841 16513
* 1 6
= 16085 16515
refl 16082
law 16517
subst 16516 193 216 2841 16518
subst 16455 16509 16456 16514 16519
subst 16455 16456 16271 16508 16520
refl 16452
law 16522
subst 16454 16082 16271 16521 16523
* 1 16085
= 16086 16525
refl 16083
law 16527
subst 16526 193 216 2841 16528
subst 16268 16452 16272 16524 16529
subst 16268 16272 16080 16451 16530
refl 16084
law 16532
subst 16267 16083 16080 16531 16533
subst 16089 16249 16090 16266 16534
subst 16089 16090 16081 16248 16535
subst 16088 16084 16081 16536 16533
+ 51 16269
* 4641 16538
+ 51 4645
+ 51 16273
* 16540 16541
= 16542 1
+ 1 16278
+ 51 16544
+ 16538 16545
+ 5 16280
+ 51 16547
+ 16541 16548
= 16549 1
+ 16269 16545
+ 51 16551
+ 16273 16548
+ 51 16553
= 16554 216
= 16553 1
+ 16065 16545
+ 1 16557
+ 470 16548
+ 5 16559
= 16560 8
= 16559 1
+ 16065 16544
+ 51 16563
+ 470 16547
+ 51 16565
= 16566 216
= 16565 1
spec 16302 16278 16303
subst 16568 16296 16078 16307 16569
refl 16564
law 16571
subst 16567 16563 16078 16570 16572
spec 16138 16544 16145
subst 16562 16564 16106 16573 16574
refl 16558
law 16576
subst 16561 16557 16106 16575 16577
spec 16309 16545 16310
subst 16556 16558 16107 16578 16579
subst 16556 16107 16080 16108 16580
refl 16552
law 16582
subst 16555 16551 16080 16581 16583
+ 16541 1
+ 51 16308
= 16585 16586
spec 4657 16269 4658
spec 16587 16545 16588
subst 16550 16552 16081 16584 16589
* 51 16538
* 216 16538
+ 16591 16592
* 51 16541
* 4645 16541
+ 16594 16595
= 16596 1
+ 16538 16592
+ 16541 16595
= 16599 16585
= 16595 1
+ 1 16074
+ 16538 16602
+ 5 16091
+ 16541 16604
= 16605 1
+ 16269 16602
+ 51 16607
+ 16273 16604
+ 51 16609
= 16610 216
= 16609 1
+ 16065 16602
+ 1 16613
+ 470 16604
+ 5 16615
= 16616 8
spec 16302 16074 16303
refl 16614
law 16619
subst 16617 16613 16278 16618 16620
spec 16309 16602 16310
subst 16612 16614 16544 16621 16622
refl 16608
law 16624
subst 16611 16607 16544 16623 16625
spec 16587 16602 16588
subst 16606 16608 16545 16626 16627
* 1 16538
+ 16591 16629
* 5 16541
+ 16594 16631
= 16632 1
+ 16538 16629
+ 16541 16631
= 16635 16585
= 16631 1
+ 52 16351
+ 12757 16353
= 16639 1
+ 1 16351
+ 5 16353
= 16642 8
refl 16641
law 16644
subst 16643 16351 16074 16360 16645
+ 1 16353
= 16639 16647
refl 16638
law 16649
subst 16648 52 1 12819 16650
subst 16640 16641 16602 16646 16651
spec 12826 16269 12827
subst 16637 16638 16602 16652 16653
refl 16634
law 16655
subst 16636 16629 16602 16654 16656
+ 1 16631
= 16632 16658
= 16594 1
+ 14880 16392
+ 14880 16394
= 16662 1
+ 51 16392
+ 51 16394
= 16665 216
refl 16664
law 16667
subst 16666 16392 16269 16421 16668
= 16662 16425
refl 16661
law 16671
subst 16670 14880 51 14895 16672
subst 16663 16664 16538 16669 16673
spec 14902 16269 14903
subst 16660 16661 16538 16674 16675
refl 16630
law 16677
subst 16659 16591 16538 16676 16678
subst 16633 16634 16603 16657 16679
spec 12922 16538 16448
subst 16601 16630 16603 16680 16681
subst 16601 16603 16545 16628 16682
refl 16598
law 16684
subst 16600 16592 16545 16683 16685
+ 1 16595
= 16596 16687
refl 16593
law 16689
subst 16688 16591 16538 16676 16690
subst 16597 16598 16546 16686 16691
* 16540 1
+ 55 12920
= 16693 16694
spec 12923 216 12924
spec 16695 16538 16696
subst 16543 16593 16546 16692 16697
subst 16543 16546 16081 16590 16698
* 193 1
s 16700
* 4641 16701
* 16540 16071
= 16703 16693
= 16071 1
+ 16269 51
+ 16273 51
= 16707 1
+ 51 16065
+ 1 16709
spec 14214 16065 14216
+ 16065 51
+ 1 16712
+ 470 51
+ 5 16714
= 16715 8
= 16136 16473
spec 15 16065 2566
spec 16717 51 16718
refl 16713
law 16720
subst 16716 16712 16709 16719 16721
spec 16309 51 16310
subst 16708 16713 16710 16722 16723
subst 16708 16710 16538 16711 16724
s 16269
= 1 16707
+ 16269 0
s 16728
+ 16273 0
s 16730
= 16731 193
add0 16269
law 16733
refl 16729
law 16735
subst 16732 16728 16269 16734 16736
addS 16269 0
law 16738
subst 16708 16729 16726 16737 16739
refl 16706
law 16741
subst 16727 16706 16726 16740 16742
= 16071 193
= 16070 1
* 216 1
* 4645 5
= 16747 1
+ 55 16065
+ 217 470
= 16750 16473
refl 16749
law 16752
subst 16751 55 1 13310 16753
spec 12922 1 16448
subst 16748 16749 16269 16754 16755
= 16070 64
refl 16700
law 16758
subst 16757 193 216 2841 16759
subst 16745 16746 16269 16756 16760
refl 16701
law 16762
subst 16744 16700 16269 16761 16763
subst 16705 16726 16706 16743 16764
subst 16705 16706 16538 16725 16765
refl 16702
law 16767
subst 16704 16701 16538 16766 16768
* 1 16071
= 16072 16770
* 3876 16701
refl 16772
law 16773
subst 16771 3876 4641 4685 16774
subst 16073 16702 16539 16769 16775
subst 16073 16539 16081 16699 16776
subst 16073 16081 16084 16537 16777
subst 16068 193 5 16069 16778
mp 16061 16062 16779
intro 16780
mp 16058 2566 16781
intro 16782
gen 16783
mp 196 16051 16784
intro 16785
dne 16786
intro 16787
gen 16788
mp 478 16049 16789
intro 16790
spec 198 1 2566
imp 414 4938
spec 189 0 2566
spec 16793 1 16794
mp 414 16795 2566
subst 3691 1 0 2566 3695
mp 4937 16796 16797
intro 16798
mp 192 16792 16799
intro 16800
gen 16801
mp 469 16791 16802
intro 16803
= 8 249
imp 16805 89
all 16806
imp 16807 89
imp 16808 453
imp 414 16809
all 16810
imp 16811 457
imp 16812 89
imp 16813 89
imp 414 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 465 16819
all 16820
= 8 0
imp 16822 89
all 16823
imp 16824 89
imp 16825 453
imp 414 16826
all 16827
imp 16828 200
imp 16829 89
imp 16830 89
imp 414 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
ind 465
= 59 168
imp 16838 89
all 16839
imp 16840 89
imp 16825 16841
imp 414 16842
all 16843
imp 102 89
imp 16844 16845
imp 16846 89
imp 16847 89
imp 329 16848
imp 16849 89
spec 16834 193 2566
mp 329 2566 15285
= 216 0
imp 16853 89
all 16854
imp 16855 89
spec 181 0 2566
spec 3099 0 3705
mp 414 16858 2566
mp 16825 16859 2566
mp 16856 16857 16860
intro 16861
dne 16862
intro 16863
intro 16864
gen 16865
mp 16844 2566 16866
mp 102 16867 11372
intro 16868
mp 16847 16852 16869
intro 16870
mp 16850 16851 16871
intro 16872
mp 16836 16837 16873
imp 2656 453
imp 414 16875
all 16876
imp 16877 3019
imp 16878 89
imp 16879 89
imp 414 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
* 5 168
= 216 16886
imp 16887 89
all 16888
imp 16889 89
* 17 249
= 59 16891
imp 16892 89
all 16893
imp 16894 89
imp 16808 16895
imp 414 16896
all 16897
= 113 16886
imp 16899 89
all 16900
imp 16901 89
imp 16902 89
imp 16898 16903
imp 16904 89
imp 16905 89
imp 16890 16906
imp 16907 89
spec 16883 16515 2566
spec 421 1 2566
spec 420 6 16910
mp 414 16911 2566
mp 3057 16912 3066
mp 16890 2566 16913
= 1 168
imp 16915 89
= 70 112
imp 16917 89
all 16918
imp 16919 89
= 70 148
imp 16921 89
all 16922
imp 16923 89
imp 16920 16924
spec 434 1 2566
spec 433 5 16926
spec 16925 168 16927
imp 494 546
imp 414 16929
spec 16930 1 2566
mp 414 16931 2566
spec 436 17 14591
spec 209 168 12104
mp 16808 16934 2566
mp 16916 16935 2566
mp 357 16933 16936
mp 449 16932 16937
mp 453 16928 16938
mp 16895 2566 16939
intro 16940
= 64 16886
spec 16893 5 2566
= 14712 16891
subst 3691 1 168 2566 3695
* 1 249
= 358 16946
spec 66 168 2566
spec 16947 5 16948
subst 16944 168 1 16945 16949
mp 16942 16943 16950
intro 16951
mp 16895 2566 16952
intro 16953
mp 16916 16941 16954
intro 16955
dne 16956
intro 16957
intro 16958
gen 16959
mp 16898 2566 16960
= 8 16886
imp 16962 89
all 16963
imp 16964 89
spec 2924 1 2925
spec 3048 16515 16966
mp 121 16967 2566
spec 444 1 2566
spec 443 6 16969
mp 3057 16970 3066
mp 16965 16968 16971
mp 16902 16961 16972
intro 16973
mp 16905 16914 16974
intro 16975
mp 16908 16909 16976
intro 16977
intro 16978
mp 121 2566 2566
intro 16980
intro 16981
mp 458 2566 16982
intro 16983
dne 16984
mp 121 16979 16985
intro 16986
mp 456 2566 2566
intro 16988
intro 16989
mp 458 2566 16990
intro 16991
dne 16992
mp 456 16987 16993
intro 16994
mp 459 2566 2566
intro 16996
intro 16997
mp 461 2566 16998
intro 16999
dne 17000
mp 459 16995 17001
intro 17002
mp 461 2566 10682
intro 17004
dne 17005
mp 414 17003 17006
intro 17007
mp 462 17008 2566
mp 16885 2566 17009
intro 17010
gen 17011
mp 464 2566 17012
intro 17013
dne 17014
intro 17015
gen 17016
mp 16821 16874 17017
gen 17018
mp 467 16804 17019
intro 17020
+ 12760 1
= 17022 69
imp 17023 89
all 17024
imp 17025 89
= 25 12760
imp 17027 89
all 17028
imp 17029 89
= 113 13587
imp 17031 89
all 17032
imp 17033 89
+ 13587 1
= 17035 5
imp 17036 89
all 17037
imp 17038 89
imp 17039 121
imp 17034 17040
spec 3049 12757 3050
spec 17041 59 17042
= 5 12757
spec 5579 12757 5580
= 1 12760
refl 12757
law 17047
subst 17046 12757 5 12783 17048
mp 17044 17045 17049
mp 17030 17043 17050
= 17035 148
imp 17052 89
all 17053
imp 17054 89
imp 414 17055
imp 14400 17056
= 147 13598
imp 17058 89
all 17059
imp 17060 89
imp 108 17061
imp 3232 17062
all 17063
* 262 17
+ 17065 1
= 17066 148
imp 17067 89
all 17068
imp 17069 89
imp 108 17070
imp 4567 17071
all 17072
all 17073
spec 157 5 2566
spec 17074 5 17075
spec 17064 51 17076
spec 17057 1 17077
mp 10717 17078 10719
mp 414 17079 2566
mp 17026 17051 17080
intro 17081
gen 17082
gen 17083
mp 445 17021 17084
intro 17085
= 2796 1828
imp 17087 89
all 17088
imp 17089 89
= 5936 18
imp 17091 89
all 17092
imp 17093 89
imp 17094 3046
all 17095
spec 166 5 2566
spec 17096 1 17097
spec 164 51 17098
= 2796 168
imp 17100 89
all 17101
imp 17102 89
+ 3153 1
= 17104 249
imp 17105 89
all 17106
imp 17107 89
= 17104 5
imp 17109 89
all 17110
imp 17111 89
imp 1859 17112
imp 17108 17113
+ 3158 1
= 17115 17
imp 17116 89
all 17117
imp 17118 89
= 17115 5
imp 17120 89
all 17121
imp 17122 89
imp 108 17123
imp 17119 17124
all 17125
spec 125 1828 2566
spec 17126 6 17127
spec 17114 2803 17128
= 1828 6
imp 15316 17112
spec 110 1828 2566
spec 17131 6 17132
subst 16915 6 4645 15329 2779
subst 15316 4645 6 17134 15314
mp 17130 17133 17135
mp 17103 17129 17136
= 7 1828
imp 17138 89
all 17139
imp 17140 89
spec 2750 2803 2759
mp 173 17142 2566
= 193 2803
imp 2821 186
spec 110 193 2566
spec 17145 2803 17146
mp 17144 17147 2884
mp 17141 17143 17148
mp 2790 17137 17149
mp 17090 17099 17150
intro 17151
gen 17152
gen 17153
mp 438 17086 17154
intro 17155
= 13251 479
imp 17157 89
all 17158
imp 17159 89
* 112 64
= 17161 69
spec 17158 64 2566
* 127 13404
= 17164 1
* 423 5
* 13598 17
= 17167 14712
refl 17166
law 17169
subst 17168 423 17 2566 17170
= 1 17167
spec 14087 1 14088
spec 13633 5 17173
subst 17172 17166 17161 17174 17170
subst 17165 17166 69 17171 17175
mp 17162 17163 17176
intro 17177
mp 17160 2566 17178
intro 17179
gen 17180
mp 426 2566 17181
intro 17182
dne 17183
intro 17184
gen 17185
gen 17186
gen 17187
mp 435 17156 17188
intro 17189
+ 14880 1
= 17191 69
imp 17192 89
all 17193
imp 17194 89
= 216 14880
imp 17196 89
all 17197
imp 17198 89
= 17191 5
imp 17200 89
all 17201
imp 17202 89
imp 17203 414
imp 17199 17204
spec 3100 14880 3101
spec 17205 59 17206
= 51 14880
= 51 1
imp 17209 414
spec 110 51 2566
spec 17210 14880 17211
= 1 14880
refl 14880
law 17214
subst 17213 14880 51 14895 17215
mp 17208 17212 17216
mp 17199 17207 17217
= 17191 148
imp 17219 89
all 17220
imp 17221 89
imp 414 17222
imp 608 17223
= 12301 13598
imp 17225 89
all 17226
imp 17227 89
imp 108 17228
imp 490 17229
all 17230
spec 12316 5 12317
spec 17231 51 17232
spec 17224 1 17233
mp 410 17234 2566
mp 414 17235 2566
mp 17195 17218 17236
intro 17237
intro 17238
gen 17239
gen 17240
mp 422 17190 17241
intro 17242
imp 386 89
all 17244
= 11390 17
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 731 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
* 193 5
spec 370 17256 2566
spec 17255 17 17257
imp 739 89
all 17259
imp 17260 89
spec 17259 1 2566
imp 11397 739
* 511 1
+ 17264 5
= 17265 627
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
imp 10393 17270
imp 17271 89
imp 17272 10757
all 17273
= 379 634
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 377 17279
imp 17280 89
= 634 388
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
imp 377 17286
imp 17287 89
imp 17281 17288
all 17289
all 17290
spec 399 112 2566
spec 17291 17 17292
spec 17274 5 17293
spec 17263 1 17294
mp 386 17295 2566
mp 395 17262 17296
intro 17297
mp 17261 2566 17298
intro 17299
gen 17300
mp 17245 17258 17301
intro 17302
dne 17303
gen 17304
gen 17305
gen 17306
mp 406 17243 17307
intro 17308
mp 385 2566 11524
intro 17310
dne 17311
mp 377 2566 17312
mp 383 2566 2566
intro 17314
intro 17315
mp 385 2566 17316
intro 17317
dne 17318
spec 266 1 2566
= 1 11537
subst 17321 379 127 2566 11545
subst 4638 379 388 11546 17322
mp 389 17320 17323
intro 17324
mp 268 2566 17325
intro 17326
gen 17327
mp 382 17319 17328
intro 17329
dne 17330
mp 392 17313 17331
intro 17332
intro 17333
gen 17334
gen 17335
gen 17336
gen 17337
mp 400 17309 17338
intro 17339
= 359 168
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
imp 357 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 369 17350
all 17351
= 7 168
imp 17353 89
all 17354
imp 17355 89
+ 16052 5
= 17357 0
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 17356 17362
imp 17363 89
imp 17364 89
all 17365
imp 17366 89
ind 369
+ 58 0
= 17369 0
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 329 17374
imp 17375 89
spec 17365 0 2566
* 193 0
+ 17378 0
= 17379 0
spec 17371 0 2566
* 6 0
+ 17382 0
= 17383 1
mul0 193
law 17385
add0 17378
law 17387
subst 17384 17378 0 17386 17388
mp 17380 17381 17389
intro 17390
mp 17373 16852 17391
intro 17392
mp 17376 17377 17393
intro 17394
mp 17367 17368 17395
+ 686 5
= 17397 249
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
imp 14378 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
mp 363 2566 2566
intro 17408
intro 17409
mp 365 2566 17410
intro 17411
dne 17412
+ 11580 5
= 17414 676
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
imp 14469 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
= 6 249
imp 17425 89
+ 4455 1
= 17427 676
imp 17428 89
all 17429
imp 17430 89
+ 686 168
= 17432 249
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17431 17437
imp 17438 89
spec 17422 6 2566
imp 2774 89
= 251 5
imp 17442 89
all 17443
imp 17444 89
imp 17441 17445
imp 1859 17446
spec 210 6 2566
spec 17447 249 17448
mp 10725 17449 2566
mp 17426 17450 2566
mp 17431 2566 17451
+ 358 6
= 17453 168
spec 17434 1 2566
+ 683 168
= 17456 1
s 359
s 11567
= 17459 193
refl 17458
law 17461
subst 17460 359 17 2566 17462
addS 358 5
law 17464
subst 17457 17458 168 17463 17465
mp 17454 17455 17466
intro 17467
mp 17436 17452 17468
intro 17469
mp 17439 17440 17470
intro 17471
mp 17424 2566 17472
intro 17473
+ 686 0
= 17475 249
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 12290 17480
imp 17481 89
spec 17422 0 2566
spec 329 112 2566
mp 12290 2566 17484
* 249 193
+ 17486 0
= 17487 168
spec 17477 193 2566
+ 12002 0
= 17490 1
+ 358 249
= 11847 1
+ 64 1
+ 64 168
= 17494 17495
= 1 676
subst 16915 6 249 2566 2779
refl 249
law 17499
subst 17497 249 6 17498 17500
+ 58 6
refl 17502
law 17503
subst 17496 6 249 17501 17504
subst 17493 17453 168 17466 17505
mulS 249 1
law 17507
add0 17486
law 17509
subst 17491 17486 17492 17508 17510
subst 17491 17492 168 17506 17511
mp 17488 17489 17512
intro 17513
mp 17479 17485 17514
intro 17515
mp 17482 17483 17516
intro 17517
mp 17424 2566 17518
intro 17519
mp 17426 17474 17520
intro 17521
dne 17522
mp 17424 2566 17523
intro 17524
gen 17525
mp 362 17413 17526
intro 17527
dne 17528
intro 17529
mp 365 2566 11738
intro 17531
dne 17532
mp 357 17530 17533
mp 17407 2566 17534
intro 17535
gen 17536
mp 368 2566 17537
intro 17538
dne 17539
intro 17540
gen 17541
mp 17352 17396 17542
gen 17543
mp 371 17340 17544
intro 17545
s 4737
= 17547 224
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
imp 222 17552
imp 17553 89
= 17547 241
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
imp 239 17559
imp 17560 89
= 17547 264
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 261 17566
imp 17567 89
= 17547 279
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 277 17573
imp 17574 89
= 17547 297
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
imp 295 17580
imp 17581 89
imp 17575 17582
imp 17568 17583
imp 334 17584
all 17585
all 17586
all 17587
imp 17561 89
imp 17588 17589
imp 17590 89
imp 17591 89
imp 17561 17592
imp 17593 89
imp 17594 89
imp 17554 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
spec 351 17547 2566
s 14880
= 216 17602
imp 17603 89
all 17604
imp 17605 89
* 1 17602
+ 17607 0
= 17547 17608
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
imp 17606 17613
imp 17614 89
* 232 51
s 17616
= 233 17617
imp 17618 89
all 17619
imp 17620 89
* 1 17617
+ 17622 51
= 17547 17623
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
imp 17621 17628
imp 17629 89
* 249 51
s 17631
= 169 17632
imp 17633 89
all 17634
imp 17635 89
* 1 17632
+ 17637 17
= 17547 17638
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
imp 17636 17643
imp 17644 89
* 250 51
s 17646
= 7 17647
imp 17648 89
all 17649
imp 17650 89
* 1 17647
+ 17652 5
= 17547 17653
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 17651 17658
imp 17659 89
* 289 51
s 17661
= 288 17662
imp 17663 89
all 17664
imp 17665 89
* 1 17662
+ 17667 18
= 17547 17668
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
imp 17666 17673
imp 17674 89
imp 17660 17675
imp 17645 17676
imp 334 17677
all 17678
all 17679
all 17680
imp 17630 89
imp 17681 17682
imp 17683 89
imp 17684 89
imp 17630 17685
imp 17686 89
imp 17687 89
imp 17615 17688
imp 17689 89
spec 17598 51 2566
= 4687 17602
spec 17604 51 2566
= 1 17602
= 17602 1
= 17602 193
refl 17602
law 17697
subst 17696 14880 51 14895 17698
subst 17695 232 4687 4708 17699
subst 17694 17602 4687 17700 17698
mp 17692 17693 17701
intro 17702
mp 17606 2566 17703
* 232 17602
+ 17705 0
= 17547 17706
spec 17610 232 2566
= 17547 1
+ 51 4687
+ 51 17710
= 1 17706
= 17706 1
+ 17711 0
add0 17711
law 17715
= 17706 2825
= 17705 1
* 4687 4687
= 17719 1
+ 4687 4687
spec 4689 4687 4690
* 51 4687
+ 17723 17723
= 17724 1
+ 4687 17723
= 17726 4688
= 17723 1
+ 14880 14880
= 17729 1
+ 51 14880
= 17731 216
refl 17731
law 17733
subst 17732 14880 51 14895 17734
+ 1 14880
= 17729 17736
refl 17729
law 17738
subst 17737 14880 51 14895 17739
subst 17730 17731 4687 17735 17740
spec 14902 51 14903
subst 17728 17729 4687 17741 17742
refl 17726
law 17744
subst 17727 17723 4687 17743 17745
+ 1 17723
= 17724 17747
refl 17724
law 17749
subst 17748 17723 4687 17743 17750
subst 17725 17726 17721 17746 17751
* 4687 1
+ 55 55
= 17753 17754
spec 12923 51 12924
spec 17755 4687 17756
subst 17720 17724 17721 17752 17757
subst 17720 17721 17711 17722 17758
* 4687 17602
= 17760 17753
refl 17760
law 17762
subst 17761 17602 4687 17700 17763
= 17705 17607
refl 17705
law 17766
subst 17765 232 4687 4708 17767
subst 17718 17760 17719 17764 17768
subst 17718 17719 17711 17759 17769
refl 17706
law 17771
subst 17717 17705 17711 17770 17772
subst 17713 17714 17711 17716 17773
subst 17712 17706 17711 17774 17772
+ 17710 51
= 17776 1
+ 4687 51
+ 51 17778
= 17779 216
spec 4689 51 4690
refl 17779
law 17782
subst 17780 17778 17710 17781 17783
+ 17710 1
+ 51 4688
= 17785 17786
spec 4657 4687 4658
spec 17787 51 17788
subst 17777 17779 17711 17784 17789
s 17710
= 1 17776
+ 17710 0
s 17793
= 17794 193
add0 17710
law 17796
refl 17794
law 17798
subst 17795 17793 17710 17797 17799
addS 17710 0
law 17801
subst 17777 17794 17791 17800 17802
refl 17776
law 17804
subst 17792 17776 17791 17803 17805
= 17547 193
= 4737 1
s 4687
= 1 17778
= 17778 1
+ 4687 0
s 17812
= 17813 193
add0 4687
law 17815
refl 17813
law 17817
subst 17814 17812 4687 17816 17818
addS 4687 0
law 17820
subst 17811 17813 17809 17819 17821
refl 17778
law 17823
subst 17810 17778 17809 17822 17824
= 4737 193
refl 4737
law 17827
subst 17826 232 4687 4708 17828
subst 17808 17809 17778 17825 17829
subst 17808 17778 17710 17781 17830
refl 17547
law 17832
subst 17807 4737 17710 17831 17833
subst 17709 17791 17776 17806 17834
subst 17709 17776 17711 17790 17835
subst 17709 17711 17706 17775 17836
mp 17707 17708 17837
intro 17838
mp 17612 17704 17839
intro 17840
mp 17615 2566 17841
+ 232 51
= 17843 17617
spec 17619 51 2566
= 17843 1
= 1 17617
= 17617 1
= 17617 193
= 17616 1
* 4687 51
= 17851 1
spec 17755 51 17756
subst 17852 17729 4687 17741 17853
= 17616 52
refl 17616
law 17856
subst 17855 232 4687 4708 17857
subst 17850 17851 4687 17854 17858
refl 17617
law 17860
subst 17849 17616 4687 17859 17861
subst 17848 17809 17778 17825 17862
subst 17848 17778 17710 17781 17863
subst 17847 17617 17710 17864 17861
= 17843 2803
refl 17843
law 17867
subst 17866 232 4687 4708 17868
subst 17846 17778 17710 17781 17869
subst 17846 17710 17617 17865 17870
mp 17844 17845 17871
intro 17872
mp 17621 2566 17873
* 51 17617
+ 17875 51
= 17547 17876
spec 17625 51 2566
= 1 17876
= 17876 1
= 17876 2803
= 17875 1
* 51 17710
= 17883 1
+ 14880 17723
= 17885 1
+ 51 17723
= 17887 216
refl 17887
law 17889
subst 17888 17723 4687 17743 17890
= 17885 17747
refl 17885
law 17893
subst 17892 14880 51 14895 17894
subst 17886 17887 17710 17891 17895
spec 14902 4687 14903
subst 17884 17885 17710 17896 17897
= 17875 55
refl 17875
law 17900
subst 17899 17617 17710 17864 17901
subst 17882 17883 17710 17898 17902
refl 17876
law 17904
subst 17881 17875 17710 17903 17905
subst 17880 17776 17711 17790 17906
subst 17879 17876 17711 17907 17905
subst 17709 17711 17876 17908 17836
mp 17877 17878 17909
intro 17910
mp 17627 17874 17911
intro 17912
mp 17630 2566 17913
= 251 249
imp 17915 89
all 17916
imp 17917 89
spec 181 168 2566
= 7206 51
imp 17920 89
all 17921
imp 17922 89
imp 414 7386
imp 17923 17924
spec 7399 51 7400
spec 17925 168 17926
mp 334 17927 2566
mp 3061 17928 12321
mp 17918 17919 17929
intro 17930
dne 17931
intro 17932
intro 17933
intro 17934
gen 17935
gen 17936
gen 17937
mp 17681 2566 17938
mp 17630 17939 17913
intro 17940
mp 17684 17914 17941
intro 17942
mp 17687 17842 17943
intro 17944
mp 17690 17691 17945
intro 17946
mp 17600 17601 17947
intro 17948
mp 353 17546 17949
intro 17950
imp 97 329
spec 175 0 2566
spec 17952 1 17953
mp 97 17954 6064
gen 17955
mp 330 17951 17956
intro 17957
imp 255 17584
all 17959
all 17960
all 17961
imp 17554 89
imp 17962 17963
imp 17964 89
imp 17965 89
imp 17561 17966
imp 17967 89
imp 17968 89
imp 17554 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
spec 323 17547 2566
imp 255 17677
all 17976
all 17977
all 17978
imp 17615 89
imp 17979 17980
imp 17981 89
imp 17982 89
imp 17630 17983
imp 17984 89
imp 17985 89
imp 17615 17986
imp 17987 89
spec 17972 51 2566
= 2 249
imp 17990 89
all 17991
imp 17992 89
= 7206 0
imp 17994 89
all 17995
imp 17996 89
imp 97 7386
imp 17997 17998
spec 7399 0 7400
spec 17999 168 18000
mp 255 18001 2566
spec 97 168 2566
mp 17993 18002 18003
mp 17918 17919 18004
intro 18005
dne 18006
intro 18007
intro 18008
intro 18009
gen 18010
gen 18011
gen 18012
mp 17979 2566 18013
mp 17615 18014 17841
intro 18015
mp 17982 17914 18016
intro 18017
mp 17985 17842 18018
intro 18019
mp 17988 17989 18020
intro 18021
mp 17974 17975 18022
intro 18023
mp 325 17958 18024
intro 18025
spec 2757 1 2758
spec 14355 5 18027
spec 11106 1 11107
mp 108 18029 2566
mp 187 18030 2566
mp 186 18028 18031
mp 204 18032 2566
mp 2717 2718 18033
intro 18034
dne 18035
intro 18036
intro 18037
gen 18038
gen 18039
mp 215 18026 18040
intro 18041
mp 192 16792 2566
spec 1796 1 2566
+ 676 5
= 18045 1
= 1 133
refl 135
law 18048
subst 18047 135 17 2566 18049
subst 3282 17 135 18050 3573
= 18045 128
+ 51 3225
+ 112 193
+ 127 6
= 1 18055
= 18055 1
+ 127 4645
= 18058 1
+ 51 3827
= 18060 216
refl 5913
law 18062
subst 18061 113 3225 6039 18063
+ 127 216
+ 51 128
= 18065 18066
spec 13159 51 13160
spec 18067 1 18068
subst 18059 5913 18053 18064 18069
= 18055 128
refl 18054
law 18072
subst 18071 193 216 2841 18073
subst 18057 5912 18053 18070 18074
subst 18056 18054 18053 18075 18073
+ 3150 1
+ 5910 5
= 18078 1
+ 5910 1
= 18080 18066
spec 4657 112 4658
spec 18081 1 18082
subst 18079 5913 18053 18064 18083
= 18045 13
refl 780
law 18086
subst 18085 249 3150 3185 18087
subst 18046 18077 18053 18084 18088
subst 18046 18053 18054 18076 18089
subst 18052 193 5 16069 18090
subst 18046 135 17 18051 18091
mp 1589 18044 18092
intro 18093
mp 1798 2566 18094
intro 18095
gen 18096
mp 196 18043 18097
intro 18098
dne 18099
mp 1592 2566 18100
intro 18101
= 112 113
= 1 3161
refl 5591
law 18105
subst 18104 5591 17 5593 18106
subst 18103 0 1 16797 18107
subst 6772 25 5 2566 18108
mp 37 2566 18109
intro 18110
dne 18111
mp 1592 2566 18112
intro 18113
mp 192 18102 18114
intro 18115
dne 18116
mp 1592 2566 18117
intro 18118
gen 18119
mp 107 2566 18120
intro 18121
dne 18122
intro 18123
intro 18124
gen 18125
gen 18126
mp 211 18042 18127
intro 18128
imp 1532 1839
all 18130
imp 206 18131
all 18132
imp 97 89
imp 18134 16825
all 18135
ind 206
mp 97 2566 6064
intro 18138
dne 18139
intro 18140
gen 18141
mp 18136 18137 18142
imp 3019 494
spec 18144 1 2566
imp 750 9525
spec 175 17 2566
spec 18146 1 18147
mp 121 18148 2566
subst 1596 193 5 16069 18149
mp 1592 2566 18150
intro 18151
mp 457 18145 18152
mp 449 2851 18153
subst 2656 193 5 16069 18154
mp 2633 2566 18155
intro 18156
gen 18157
mp 196 18043 18158
intro 18159
dne 18160
mp 1839 2566 18161
intro 18162
spec 97 6 2566
subst 16808 0 1 16797 18164
mp 1839 2566 18165
intro 18166
mp 192 18163 18167
intro 18168
dne 18169
intro 18170
gen 18171
intro 18172
gen 18173
mp 18133 18143 18174
mp 207 18129 18175
intro 18176
= 193 0
imp 18178 89
= 6 193
imp 18180 89
all 18181
imp 18182 89
imp 18179 18183
imp 198 18184
all 18185
= 0 0
imp 18187 89
= 0 193
imp 18189 89
all 18190
imp 18191 89
imp 18188 18192
ind 198
mp 18187 2566 4946
intro 18195
dne 18196
intro 18197
mp 18193 18194 18198
= 193 193
spec 18181 1 2566
mp 18200 18201 2843
intro 18202
intro 18203
intro 18204
gen 18205
mp 18186 18199 18206
mp 199 18177 18207
intro 18208
mp 186 18028 2566
spec 109 5 4047
subst 6057 5 1 2566 6062
mp 3691 18211 18212
mp 204 18210 18213
mp 2717 2718 18214
intro 18215
intro 18216
gen 18217
gen 18218
mp 190 18209 18219
intro 18220
nz 1
law 18222
+ 5 193
= 18224 2827
+ 1 6
= 18226 2825
= 6 0
imp 18227 18228
+ 1 168
= 18230 13
= 168 5
imp 18231 18232
all 18233
spec 46 193 2566
spec 18234 0 18235
spec 18229 5 18236
+ 17 6
= 18238 1
= 1 5591
refl 2827
law 18241
subst 18240 2827 5 15319 18242
subst 15299 5 2827 18243 2566
+ 17 4645
= 18245 1
+ 17 216
= 18247 15308
spec 13002 51 13003
spec 18248 1 18249
subst 18246 4655 15296 15306 18250
= 18238 25
refl 18224
law 18253
subst 18252 193 216 2841 18254
subst 18239 14213 15296 18251 18255
subst 18239 15296 7 15334 18256
subst 18239 7 2827 18244 18257
mp 18225 18237 18258
mp 18178 18223 18259
mp 89 2566 18260
intro 18261
gen 18262
mp 179 2566 18263
intro 18264
dne 18265
intro 18266
gen 18267
mp 182 18221 18268
intro 18269
spec 2746 1 2566
= 3803 193
refl 25
law 18273
subst 4308 25 5 2566 18274
subst 6057 5 25 18275 6062
= 3803 1
+ 51 42
s 25
= 1 3804
= 3804 1
+ 42 51
+ 5 112
+ 18283 51
= 18284 1
+ 1 5970
spec 14214 17 14216
+ 1 2791
+ 5 3153
= 18289 8
refl 18288
law 18291
subst 18290 2791 5970 5995 18292
+ 18283 1
= 18294 13000
spec 22 17 12707
spec 18295 51 18296
subst 18285 18288 18286 18293 18297
subst 18285 18286 18278 18287 18298
s 42
= 1 18284
+ 42 0
s 18302
+ 18283 0
s 18304
= 18305 193
add0 42
law 18307
refl 18303
law 18309
subst 18306 18302 42 18308 18310
addS 42 0
law 18312
subst 18285 18303 18300 18311 18313
refl 18282
law 18315
subst 18301 18282 18300 18314 18316
= 3804 193
spec 5993 1 5994
refl 18279
law 18320
subst 18318 25 42 18319 18321
subst 18281 18300 18282 18317 18322
subst 18281 18282 18278 18299 18323
subst 18280 18279 18278 18324 18321
+ 3150 5
= 18326 1
+ 51 135
= 18328 216
refl 15308
law 18330
subst 18329 25 42 18319 18331
= 18077 5913
spec 4657 17 4658
spec 18333 1 18334
subst 18327 15308 18278 18332 18335
= 3803 13
refl 169
law 18338
subst 18337 168 5970 6009 18339
subst 18277 15307 18278 18336 18340
subst 18277 18278 18279 18325 18341
subst 18272 25 5 18276 18342
mp 170 18271 18343
intro 18344
mp 2748 2566 18345
intro 18346
gen 18347
mp 107 2566 18348
intro 18349
dne 18350
intro 18351
gen 18352
gen 18353
mp 176 18270 18354
intro 18355
+ 113 5
= 18357 18
= 5936 113
= 3827 112
imp 18359 18360
= 4569 8
= 4568 5
imp 18362 18363
all 18364
spec 40 113 2566
spec 18365 17 18366
spec 18361 5 18367
+ 3827 17
= 18369 1
+ 1 18283
+ 133 5
= 1 18372
= 18372 1
+ 5902 5
= 18375 1
+ 5 3225
spec 32 112 13018
+ 17 3827
= 18379 25
refl 13000
law 18381
subst 18380 113 3225 6039 18382
+ 5902 1
+ 17 128
= 18384 18385
spec 12664 112 12665
spec 18386 1 18387
subst 18376 13000 18377 18383 18388
subst 18376 18377 18371 18378 18389
= 18372 13
spec 3155 5 3156
refl 159
law 18393
subst 18391 135 18283 18392 18394
subst 18374 18294 18371 18390 18395
subst 18373 159 18371 18396 18394
+ 3225 5
+ 3189 17
= 18399 1
+ 1 135
+ 5 133
= 18402 8
refl 18401
law 18404
subst 18403 135 18283 18392 18405
= 3190 5916
spec 22 112 12707
spec 18407 5 18408
subst 18400 18401 18371 18406 18409
= 18369 42
refl 18357
law 18412
subst 18411 113 3225 6039 18413
subst 18370 18398 18371 18410 18414
subst 18370 18371 159 18397 18415
subst 18370 159 18 2566 18416
mp 18358 18368 18417
mp 114 6037 18418
intro 18419
mp 132 2566 18420
intro 18421
gen 18422
mp 162 2566 18423
intro 18424
dne 18425
intro 18426
gen 18427
gen 18428
gen 18429
mp 167 18356 18430
intro 18431
* 262 112
+ 18433 1
= 18434 146
imp 18435 89
all 18436
imp 18437 89
* 627 127
+ 18439 1
= 18440 18433
imp 18441 89
all 18442
imp 18443 89
+ 13380 13251
+ 18433 18445
= 18446 146
spec 18442 18445 2566
+ 13405 64
+ 18439 18449
= 18450 13871
= 1 2331
refl 590
law 18453
subst 18452 590 127 2566 18454
subst 6577 127 590 18455 6579
* 2331 5
+ 13405 18457
+ 18439 18458
* 2331 1
= 18459 18460
= 1 3827
refl 113
law 18463
subst 18462 113 17 2566 18464
subst 3282 17 113 18465 3573
= 18459 1
+ 13380 13514
+ 12588 18468
+ 64 18469
* 590 113
* 2331 3827
= 1 18472
= 18472 1
* 4042 3225
* 4020 3189
= 18476 1
+ 64 13380
+ 12588 13514
+ 18478 18479
+ 13404 13405
* 127 627
+ 12607 18482
+ 18481 18483
= 18484 1
+ 13380 18479
+ 64 18486
+ 13405 18483
+ 13404 18488
= 18489 13423
+ 13405 12634
+ 12607 14744
= 18491 18492
spec 15740 12588 15741
spec 18493 13514 18494
refl 18487
law 18496
subst 18490 18486 18469 18495 18497
+ 18481 1
+ 13404 14744
= 18499 18500
spec 13534 13380 13535
spec 18501 18479 18502
subst 18485 18487 18470 18498 18503
* 5 3225
* 262 3225
+ 18505 18506
* 17 3189
* 627 3189
+ 18508 18509
= 18510 1
+ 18478 18506
+ 18481 18509
= 18513 18499
= 18509 1
+ 12917 18433
+ 13224 18439
= 18517 1
+ 12588 18433
+ 12607 18439
= 18520 12634
spec 13231 112 13232
refl 18519
law 18523
subst 18521 18433 13514 18522 18524
+ 1 18439
= 18517 18526
refl 18516
law 18528
subst 18527 12917 12588 13233 18529
subst 18518 18519 18479 18525 18530
* 627 8
+ 13224 13230
= 18532 18533
* 634 8
* 634 5
+ 18536 15884
= 18535 18537
all 18538
spec 74 262 2566
spec 18539 1 18540
spec 18534 112 18541
subst 18515 18516 18479 18531 18542
refl 18512
law 18544
subst 18514 18506 18479 18543 18545
+ 1 18509
= 18510 18547
= 18508 1
+ 59 13380
+ 69 13405
= 18551 15577
refl 18550
law 18553
subst 18552 59 64 14800 18554
spec 12774 1 12775
spec 72 112 18556
subst 18549 18550 18478 18555 18557
refl 18507
law 18559
subst 18548 18505 18478 18558 18560
subst 18511 18512 18480 18546 18561
* 4020 1
+ 70 13230
= 18563 18564
* 135 1
+ 423 59
= 18566 18567
all 18568
spec 80 5 2566
spec 18569 262 18570
spec 18565 3225 18571
subst 18477 18507 18480 18562 18572
subst 18477 18480 18470 18504 18573
* 4042 113
* 4020 3827
= 18576 18563
refl 18575
law 18578
subst 18577 113 3225 6039 18579
* 1 3827
= 18472 18581
spec 4609 5 4610
refl 18471
law 18584
subst 18582 590 4042 18583 18585
subst 18474 18575 18475 18580 18586
subst 18474 18475 18470 18574 18587
subst 18473 18471 18470 18588 18585
+ 12588 13380
+ 64 18590
+ 13514 18591
+ 12607 13405
+ 13404 18593
+ 18482 18594
= 18595 1
+ 13514 18590
+ 64 18597
+ 18482 18593
+ 13404 18599
= 18600 13423
= 18599 1
+ 13514 13380
+ 12588 18603
+ 18482 13405
+ 12607 18605
= 18606 12634
+ 18482 1
+ 1 18482
= 18608 18609
spec 15 13514 2566
spec 18610 13380 18611
refl 18604
law 18613
subst 18607 18603 18468 18612 18614
+ 18482 12634
+ 12607 18608
= 18616 18617
* 262 634
+ 18619 8
+ 18619 1
+ 5 18621
= 18620 18622
all 18623
spec 34 13514 2566
spec 18624 12588 18625
spec 18618 13380 18626
subst 18602 18604 18469 18615 18627
refl 18598
law 18629
subst 18601 18597 18469 18628 18630
+ 18482 13423
+ 13404 18608
= 18632 18633
spec 18624 64 18625
spec 18634 18590 18635
subst 18596 18598 18470 18631 18636
* 590 1
+ 13380 18638
+ 13514 18639
+ 18482 18458
= 18641 18608
= 18458 1
+ 64 12588
+ 13380 18644
+ 13404 12607
+ 13405 18646
= 18647 1
+ 13380 12588
+ 64 18649
+ 13405 12607
+ 13404 18651
= 18652 13423
spec 15578 12588 15579
refl 18650
law 18655
subst 18653 18649 18590 18654 18656
+ 13405 13423
= 18658 18500
spec 15740 64 15741
spec 18659 12588 18660
subst 18648 18650 18591 18657 18661
= 18458 14744
= 18457 1
* 4042 1
* 4020 5
= 18666 1
+ 59 12917
+ 69 13224
= 18669 1
+ 64 12917
+ 13404 13224
= 18672 13423
refl 18671
law 18674
subst 18673 12917 12588 13233 18675
= 18669 13237
refl 18668
law 18678
subst 18677 59 64 14800 18679
subst 18670 18671 18644 18676 18680
spec 18565 1 18571
subst 18667 18668 18644 18681 18682
= 18457 64
refl 18638
law 18685
subst 18684 590 4042 18583 18686
subst 18664 18665 18644 18683 18687
refl 18639
law 18689
subst 18663 18638 18644 18688 18690
subst 18643 18645 18591 18662 18691
refl 18640
law 18693
subst 18642 18639 18591 18692 18694
+ 1 18458
= 18459 18696
+ 18433 18639
refl 18698
law 18699
subst 18697 18433 13514 18522 18700
subst 18467 18640 18592 18695 18701
subst 18467 18592 18470 18637 18702
subst 18467 18470 18471 18589 18703
subst 18461 113 17 18466 18704
subst 18451 590 127 18456 18705
mp 18447 18448 18706
intro 18707
mp 18444 2566 18708
intro 18709
gen 18710
mp 116 2566 18711
intro 18712
dne 18713
mp 18438 2566 18714
intro 18715
gen 18716
mp 131 2566 18717
intro 18718
dne 18719
intro 18720
intro 18721
gen 18722
gen 18723
gen 18724
gen 18725
mp 158 18432 18726
intro 18727
+ 3772 1
= 18729 133
imp 18730 89
all 18731
imp 18732 89
+ 1487 1
= 18734 3772
imp 18735 89
all 18736
imp 18737 89
+ 3772 8
= 18739 133
spec 18736 8 2566
+ 1487 18
= 18742 3225
+ 2331 1
= 18742 18744
= 18742 1
+ 5 5907
+ 1 18747
+ 590 113
+ 2331 3827
= 1 18750
= 18750 1
+ 4042 3225
+ 4020 3189
= 18754 1
+ 1 5907
+ 5 18756
spec 32 5907 13018
+ 262 3225
+ 5 18759
+ 627 3189
+ 17 18761
= 18762 25
= 18761 1
+ 1 3772
+ 5 1487
= 18766 8
spec 4609 112 4610
refl 18765
law 18769
subst 18767 3772 5907 18768 18770
+ 634 8
+ 5 1997
= 18772 18773
all 18774
spec 34 262 2566
spec 18775 1 18776
spec 5985 112 18777
subst 18764 18765 18756 18771 18778
refl 18760
law 18780
subst 18763 18759 18756 18779 18781
+ 17 1751
= 4021 18783
spec 12664 262 12665
spec 18784 3225 18785
subst 18755 18760 18757 18782 18786
subst 18755 18757 18748 18758 18787
+ 4042 113
+ 4020 3827
= 18790 4021
refl 18789
law 18792
subst 18791 113 3225 6039 18793
+ 1 3827
= 18750 18795
refl 18749
law 18797
subst 18796 590 4042 18583 18798
subst 18752 18789 18753 18794 18799
subst 18752 18753 18748 18788 18800
subst 18751 18749 18748 18801 18798
+ 5907 13
+ 127 627
+ 18804 9559
= 18805 1
+ 1 4042
+ 112 18807
+ 5 4020
+ 127 18809
= 18810 1
+ 112 4042
+ 1 18812
+ 127 4020
+ 5 18814
= 18815 8
+ 127 25
= 18817 18385
spec 13159 5 13160
spec 18818 262 18819
refl 18813
law 18821
subst 18816 18812 18747 18820 18822
spec 5917 4042 13167
subst 18811 18813 18748 18823 18824
+ 262 13
+ 112 18826
+ 627 9559
+ 127 18828
= 18829 128
= 18828 1
+ 1 590
+ 5 2331
= 18833 8
refl 18832
law 18835
subst 18834 590 4042 18583 18836
spec 5985 5 18777
subst 18831 18832 18807 18837 18838
refl 18827
law 18840
subst 18830 18826 18807 18839 18841
+ 18804 1
+ 127 1751
= 18843 18844
+ 590 1
= 18846 13156
all 18847
spec 23 112 2566
spec 18848 262 18849
spec 18845 13 18850
subst 18806 18827 18808 18842 18851
subst 18806 18808 18748 18825 18852
+ 5907 8
+ 18804 18
= 18855 18843
refl 18854
law 18857
subst 18856 8 13 12960 18858
+ 1 18
= 18742 18860
refl 18739
law 18862
subst 18861 3772 5907 18768 18863
subst 18746 18854 18803 18859 18864
subst 18746 18803 18748 18853 18865
subst 18746 18748 18749 18802 18866
subst 18745 113 17 18466 18867
subst 18743 590 127 18456 18868
mp 18740 18741 18869
intro 18870
mp 18738 2566 18871
intro 18872
gen 18873
mp 116 2566 18874
intro 18875
dne 18876
mp 18733 2566 18877
intro 18878
gen 18879
mp 131 2566 18880
intro 18881
dne 18882
intro 18883
intro 18884
gen 18885
gen 18886
gen 18887
gen 18888
mp 145 18728 18889
intro 18890
= 5915 17
spec 4565 8 2566
+ 262 18
= 18894 1
= 18894 13
= 1 4568
subst 18897 3827 112 2566 10352
subst 6582 112 3827 18898 6715
+ 1 3189
+ 4568 5
= 1 18901
= 18901 1
+ 3199 5
= 18904 1
+ 5 3154
spec 32 127 13018
+ 17 590
= 18908 25
spec 5927 1 5928
refl 5916
law 18911
subst 18909 128 3154 18910 18912
+ 17 1774
= 3204 18914
spec 12664 127 12665
spec 18915 1 18916
subst 18905 5916 18906 18913 18917
subst 18905 18906 18900 18907 18918
= 18901 13
spec 5927 5 5928
refl 5936
law 18922
subst 18920 3827 3189 18921 18923
subst 18903 3190 18900 18919 18924
subst 18902 5936 18900 18925 18923
+ 127 13
+ 262 9559
= 18928 1
+ 5 4568
= 18930 8
refl 18795
law 18932
subst 18931 3827 3189 18921 18933
spec 5986 1 5987
spec 13158 5 18935
subst 18929 18795 18900 18934 18936
= 18894 1774
refl 5915
law 18939
subst 18938 8 13 12960 18940
subst 18895 18927 18900 18937 18941
subst 18895 18900 5936 18926 18942
subst 18896 3827 112 18899 18943
subst 18895 113 17 18466 18944
mp 18892 18893 18945
intro 18946
mp 4567 2566 18947
intro 18948
gen 18949
mp 116 2566 18950
intro 18951
dne 18952
mp 3046 2566 18953
intro 18954
gen 18955
mp 116 2566 18956
intro 18957
dne 18958
intro 18959
intro 18960
gen 18961
gen 18962
gen 18963
mp 126 18891 18964
intro 18965
= 2827 1
spec 106 0 2566
= 5591 1
subst 18969 5 1 2566 15319
mp 18967 18968 18970
intro 18971
intro 18972
gen 18973
gen 18974
mp 111 18966 18975
intro 18976
spec 100 51 2566
mp 2815 18978 2845
intro 18979
gen 18980
mp 103 18977 18981
intro 18982
spec 95 1 2566
spec 3 1 2566
mp 3 18984 18985
intro 18986
gen 18987
mp 98 18983 18988
intro 18989
= 2825 1
spec 90 0 2566
mp 18991 18992 2831
intro 18993
gen 18994
mp 93 18990 18995
intro 18996
* 69 193
* 5 193
* 17 18999
= 18998 19000
imp 84 19001
all 19002
* 59 0
* 1 0
* 5 19005
= 19004 19006
ind 84
* 69 0
= 19009 1
* 5 0
* 17 0
= 19012 70
= 1 19011
mul0 1
law 19015
refl 19005
law 19017
subst 19014 19005 0 19016 19018
refl 19011
law 19020
subst 19013 0 19005 19019 19021
= 1 19012
mul0 5
law 19024
subst 19023 19011 0 19025 19021
subst 4937 19011 19006 19022 19026
mul0 59
law 19028
subst 19010 0 19006 19027 19029
mp 19007 19008 19030
* 479 6
= 19032 1
+ 82 69
* 479 5
+ 19035 479
= 19036 1
+ 83 69
+ 15991 479
= 19039 1
+ 59 5
* 17 19041
+ 69 17
* 112 19043
= 19044 423
* 17 6
= 1 19046
mulS 5 1
law 19048
refl 18999
law 19050
subst 19047 18999 19041 19049 19051
refl 19042
law 19053
subst 19045 19041 18999 19052 19054
= 1 19044
+ 69 1
* 112 19057
+ 15991 423
= 19058 19059
spec 13601 59 13602
spec 19060 5 19061
subst 19056 19042 19038 19062 19054
subst 19040 19042 19000 19055 19063
= 19036 15105
refl 19034
law 19066
subst 19065 82 83 2566 19067
subst 19037 19038 19000 19064 19068
mulS 69 1
law 19070
subst 19033 19034 19000 19069 19071
intro 19072
gen 19073
mp 19003 19031 19074
gen 19075
gen 19076
mp 87 18997 19077
intro 19078
* 1748 5
= 19080 1
* 1 18
* 5 1748
= 19083 1
+ 14712 64
+ 13380 13404
= 19086 1
+ 70 64
+ 148 13404
+ 148 1
= 19089 19090
spec 66 1 2566
spec 65 5 19092
refl 19088
law 19094
subst 19091 64 59 19093 19095
+ 1 13404
= 19086 19097
spec 65 17 19092
refl 19085
law 19100
subst 19098 14712 70 19099 19101
subst 19087 19088 77 19096 19102
* 5 113
+ 13380 59
= 19104 19105
spec 73 17 12811
spec 19106 5 19107
subst 19084 19085 77 19103 19108
* 1748 1
* 1 1748
= 19110 19111
spec 66 18 2566
spec 19112 1 19113
subst 19081 19082 77 19109 19114
gen 19115
gen 19116
gen 19117
mp 81 19079 19118
intro 19119
* 17 18224
* 17 193
+ 69 19122
= 19121 19123
imp 72 19124
all 19125
* 5 2825
+ 59 19011
= 19127 19128
ind 72
* 17 2827
= 19131 1
= 69 1
+ 59 0
+ 69 0
= 19135 19057
refl 19134
law 19137
subst 19136 0 19011 19026 19138
= 1 19135
add0 59
law 19141
subst 19140 19134 59 19142 19138
subst 19133 19134 19128 19139 19143
= 19131 70
refl 19127
law 19146
subst 19145 2825 1 2831 19147
subst 19132 59 19128 19144 19148
mp 19129 19130 19149
* 112 18238
= 19151 1
* 17 9
* 112 287
= 19154 1
+ 68 17
* 112 18
+ 19157 112
= 19158 1
+ 71 17
+ 479 148
+ 19161 112
= 19162 1
+ 70 17
+ 69 19164
+ 148 112
+ 479 19166
+ 479 1
= 19167 19168
* 112 6
= 1 19170
mulS 17 1
law 19172
refl 19122
law 19174
subst 19171 19122 19164 19173 19175
refl 19165
law 19177
subst 19169 19164 19122 19176 19178
+ 19161 1
+ 479 19090
= 19180 19181
+ 13375 5
+ 19183 1
+ 13375 8
= 19184 19185
all 19186
spec 23 69 2566
spec 19187 70 19188
spec 19182 17 19189
subst 19163 19165 19123 19179 19190
= 19158 3225
refl 19156
law 19193
subst 19192 68 71 2566 19194
subst 19159 19160 19123 19191 19195
mulS 17 8
law 19197
subst 19155 19156 19123 19196 19198
= 19151 423
addS 5 1
law 19201
refl 19121
law 19203
subst 19200 18224 9 19202 19204
subst 19152 19153 19123 19199 19205
intro 19206
gen 19207
mp 19126 19150 19208
gen 19209
gen 19210
mp 75 19120 19211
intro 19212
= 18999 17256
imp 65 19214
all 19215
= 19005 48
ind 65
= 19011 1
* 0 5
= 1 19220
spec 49 1 2566
refl 48
law 19223
subst 19221 48 0 19222 19224
subst 19219 0 48 19225 19016
mp 19217 19218 19226
= 19046 1
= 19043 1
+ 64 5
* 6 17
= 1 19231
spec 62 1 2566
spec 61 5 19233
refl 17256
law 19235
subst 19232 17256 19230 19234 19236
= 19043 42
refl 19041
law 19239
subst 19238 59 64 2566 19240
subst 19229 19230 17256 19237 19241
subst 19228 19041 17256 19242 19049
intro 19243
gen 19244
mp 19216 19227 19245
gen 19246
mp 67 19213 19247
intro 19248
* 6 193
+ 18999 193
= 19250 19251
imp 61 19252
all 19253
+ 19005 0
= 17378 19255
ind 61
= 17382 1
+ 19011 0
= 1 19259
add0 19005
law 19261
refl 19255
law 19263
subst 19260 19255 19005 19262 19264
subst 4937 19005 19255 19265 19019
subst 19258 0 19255 19266 17386
mp 19256 19257 19267
* 168 6
= 19269 1
+ 15542 168
= 19271 1
+ 60 6
+ 69 5
+ 19274 168
= 19275 1
+ 60 5
s 19277
+ 19274 17
s 19279
= 19280 1
+ 19041 1
s 19282
+ 19043 5
s 19284
= 19285 1
+ 19041 193
+ 19043 6
= 19288 18226
refl 19287
law 19290
subst 19289 19041 18999 19052 19291
= 1 19288
addS 19041 1
law 19294
subst 19293 19287 19283 19295 19291
subst 19286 19287 19251 19292 19296
= 19280 193
+ 19274 1
+ 19057 5
= 19299 19300
+ 573 1
+ 19168 5
= 19302 19303
all 19304
spec 29 59 2566
spec 19305 1 19306
spec 19301 5 19307
refl 19278
law 19309
subst 19298 19277 19282 19308 19310
subst 19281 19283 19251 19297 19311
addS 60 5
law 19313
subst 19276 19278 19251 19312 19314
= 19271 18230
subst 19316 58 60 2566 17504
subst 19272 19273 19251 19315 19317
mulS 6 1
law 19319
subst 19270 17502 19251 19318 19320
intro 19321
gen 19322
mp 19254 19268 19323
gen 19324
mp 63 19249 19325
intro 19326
* 51 193
= 19328 193
imp 56 19329
all 19330
* 51 0
= 19332 0
ind 56
mul0 51
law 19335
mp 19333 19334 19336
* 51 6
= 19338 1
+ 55 51
+ 217 51
= 19341 1
+ 55 0
s 19343
+ 217 0
s 19345
= 19346 1
s 55
= 218 193
refl 19348
law 19350
subst 19349 55 1 2566 19351
= 19346 193
add0 55
law 19354
refl 19344
law 19356
subst 19353 19343 55 19355 19357
subst 19347 19348 193 19352 19358
addS 55 0
law 19360
subst 19342 19344 193 19359 19361
mulS 51 1
law 19363
subst 19339 19340 193 19362 19364
intro 19365
gen 19366
mp 19331 19337 19367
mp 57 19327 19368
intro 19369
= 12757 1
+ 19005 1
+ 19011 5
= 19373 1
= 19373 13
refl 19372
law 19376
subst 19375 19005 0 19016 19377
subst 19374 2 1 18985 19378
mulS 1 0
law 19380
subst 19371 19372 1 19379 19381
gen 19382
mp 54 19370 19383
intro 19384
* 0 193
= 19386 0
imp 49 19387
all 19388
* 0 0
= 19390 0
ind 49
mul0 0
law 19393
mp 19391 19392 19394
* 0 6
= 19396 1
+ 48 0
+ 19220 0
= 19399 1
add0 48
law 19401
subst 19400 48 0 2566 19402
mulS 0 1
law 19404
subst 19397 19398 0 19403 19405
intro 19406
gen 19407
mp 19389 19395 19408
mp 50 19385 19409
intro 19410
= 113 25
imp 19412 6464
= 128 8
= 127 5
imp 19414 19415
all 19416
spec 40 17 2566
spec 19417 5 19418
spec 19413 1 19419
= 135 1
= 18283 1
spec 14 5 2822
subst 19422 13 8 19423 2566
subst 19421 42 8 19424 18319
mp 36 19420 19425
intro 19426
gen 19427
gen 19428
gen 19429
mp 47 19411 19430
intro 19431
+ 17 193
= 19433 18224
imp 19434 37
imp 38 19435
all 19436
= 2827 2825
imp 19438 104
ind 38
subst 18969 2825 1 2831 2566
subst 5578 2827 1 19441 18243
intro 19442
mp 19439 19440 19443
= 18279 9
inj 25 8
law 19446
+ 112 6
= 19448 1
subst 19449 18224 9 19202 2566
= 1 19448
addS 17 1
law 19452
refl 19433
law 19454
subst 19451 19433 18279 19453 19455
subst 18281 19433 9 19450 19456
mp 19445 19447 19457
mp 36 2566 19458
intro 19459
intro 19460
gen 19461
mp 19437 19444 19462
gen 19463
gen 19464
mp 41 19432 19465
intro 19466
+ 112 18
= 19468 1
+ 1748 5
= 19470 1
+ 9559 1
+ 17 112
+ 19473 1
= 19474 13450
spec 12664 17 12665
spec 19475 1 19476
= 19470 13
spec 5993 5 5994
refl 19
law 19480
subst 19478 18 9559 19479 19481
subst 19471 19472 31 19477 19482
= 1 19470
+ 1748 1
= 19485 13449
spec 5938 5 5939
spec 19486 1 19487
subst 19484 19 20 19488 19481
subst 19469 19 31 19483 19489
gen 19490
gen 19491
gen 19492
mp 35 19467 19493
intro 19494
+ 17 13
+ 135 17
= 1 19497
spec 5938 1 5939
spec 12663 5 19499
refl 26
law 19501
subst 19498 26 19496 19500 19502
= 19468 113
refl 20
law 19505
subst 19504 8 13 12960 19506
subst 19469 19496 26 19503 19507
subst 19471 20 26 19508 19488
gen 19509
gen 19510
gen 19511
mp 30 19495 19512
intro 19513
+ 18 193
+ 17 18224
= 19515 19516
imp 21 19517
all 19518
+ 8 0
+ 5 2825
= 19520 19521
ind 21
+ 18 0
= 19524 1
= 18 25
= 1 2827
refl 2825
law 19528
subst 19527 2825 1 2831 19529
subst 19526 1 2825 19530 6787
add0 8
law 19532
subst 19525 8 19521 19531 19533
mp 19522 19523 19534
+ 1748 6
= 19536 1
s 19
s 19470
= 19539 1
s 20
s 19468
= 19542 1
+ 17 9
+ 112 287
= 19545 113
= 1 18238
subst 19547 18224 9 19202 18254
refl 19544
law 19549
subst 19546 9 18224 19548 19550
= 1 19545
addS 17 8
law 19553
subst 19552 19544 19541 19554 19550
subst 19543 19544 19516 19551 19555
= 19539 193
refl 19538
law 19558
subst 19557 19 20 2566 19559
subst 19540 19541 19516 19556 19560
addS 18 1
law 19562
subst 19537 19538 19516 19561 19563
intro 19564
gen 19565
mp 19519 19535 19566
gen 19567
gen 19568
mp 24 19514 19569
intro 19570
= 18224 15291
imp 14 19572
all 19573
= 2825 2
ind 14
+ 0 5
= 1 19577
refl 2
law 19579
subst 19578 2 1 18985 19580
subst 18967 1 2 19581 2831
mp 19575 19576 19582
= 287 1
s 13
= 1 15294
spec 11 1 2566
spec 10 5 19587
subst 19586 15291 19585 19588 15339
= 287 193
refl 9
law 19591
subst 19590 8 13 2566 19592
subst 19584 19585 15291 19589 19593
subst 18239 9 15291 19594 19202
intro 19595
gen 19596
mp 19574 19583 19597
gen 19598
mp 16 19571 19599
intro 19600
+ 6 193
s 18224
= 19602 19603
imp 10 19604
all 19605
+ 193 0
= 19607 2826
ind 10
+ 6 0
= 19610 1
subst 18180 1 2825 19530 2843
add0 193
law 19613
subst 19611 193 2826 19612 19614
mp 19608 19609 19615
+ 168 6
= 19617 1
s 7
s 15297
= 19620 1
s 9
s 287
= 19623 193
refl 19622
law 19625
subst 19624 9 18224 19548 19626
= 19620 193
refl 19619
law 19629
subst 19628 7 9 2566 19630
subst 19621 19622 19603 19627 19631
addS 6 1
law 19633
subst 19618 19619 19603 19632 19634
intro 19635
gen 19636
mp 19606 19616 19637
gen 19638
mp 12 19601 19639
intro 19640
+ 0 193
= 19642 193
imp 3 19643
all 19644
+ 0 0
= 19646 0
ind 3
add0 0
law 19649
mp 19647 19648 19650
+ 0 6
= 19652 1
s 2
s 19577
= 19655 193
refl 19654
law 19657
subst 19656 2 1 2566 19658
addS 0 1
law 19660
subst 19653 19654 193 19659 19661
intro 19662
gen 19663
mp 19645 19651 19664
mp 4 19641 19665"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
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
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 2 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ n0)) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((n6 + n8) = (Nat.succ n0)) → False)) → False) → (((∀ n8 : Nat, (((n7 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((n6 + n8) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n2 + n6) = n0) → False)) → False) → ((n2 + n3) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → (((((∀ n6 : Nat, (((n4 + n6) = (Nat.succ n3)) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((n6 + n8) = (Nat.succ n3)) → False)) → False) → (((∀ n8 : Nat, (((n7 + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((n6 + n8) = n4) → False)) → False)))))) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ n0))) ∧ ((∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n6))))))))) → (∃ n7 : Nat, ((n6 + n7) = n0)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7))))))))) → ((∃ n8 : Nat, ((n6 + n8) = (Nat.succ n0))) → ((∃ n8 : Nat, ((n7 + n8) = n0)) → (∃ n8 : Nat, ((n6 + n8) = n1))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2))))))))) → ((((∃ n6 : Nat, ((n2 + n6) = n0)) → ((n2 + n3) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n2)) → (n3 = 0))) → (((∃ n6 : Nat, ((n4 + n6) = (Nat.succ n3))) ∧ ((∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6))))))))) → (∃ n7 : Nat, ((n6 + n7) = n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7))))))))) → ((∃ n8 : Nat, ((n6 + n8) = (Nat.succ n3))) → ((∃ n8 : Nat, ((n7 + n8) = n3)) → (∃ n8 : Nat, ((n6 + n8) = n4))))))))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ (Nat.succ 0)))) → (n5 = 0))) → (∃ n6 : Nat, ((n4 + n6) = n5)))))))))))))) :=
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
