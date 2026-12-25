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
  peanis_table% "v n0
z
s 1
= 0 2
bot
imp 3 4
v n1
+ 6 0
v n2
= 7 8
imp 9 4
all 10
imp 11 4
v n3
= 7 13
imp 14 4
all 15
imp 16 4
s 2
+ 18 0
= 19 8
imp 20 4
all 21
imp 22 4
* 6 0
= 24 13
imp 25 4
all 26
imp 27 4
= 0 8
imp 5 29
imp 28 30
all 31
imp 32 4
imp 23 33
imp 34 4
+ 2 0
= 36 6
imp 37 4
all 38
imp 39 4
* 2 6
s 41
= 19 42
imp 43 4
all 44
imp 45 4
* 0 42
+ 47 2
= 8 48
imp 49 4
all 50
imp 51 4
imp 52 4
imp 46 53
imp 54 4
s 8
+ 56 0
v n5
= 57 58
imp 59 4
all 60
imp 61 4
s 6
+ 63 0
* 56 13
s 65
= 64 66
imp 67 4
all 68
imp 69 4
v n4
* 0 66
+ 72 6
= 71 73
imp 74 4
all 75
imp 76 4
imp 77 4
imp 70 78
imp 79 4
v n6
* 6 81
s 82
+ 83 0
s 56
* 85 13
s 86
= 84 87
imp 88 4
all 89
imp 90 4
* 0 87
+ 92 82
= 71 93
imp 94 4
all 95
imp 96 4
imp 97 4
imp 91 98
imp 99 4
imp 80 100
imp 62 101
all 102
all 103
s 58
+ 105 0
s 13
* 107 6
s 108
= 106 109
imp 110 4
all 111
imp 112 4
* 0 109
+ 114 58
= 8 115
imp 116 4
all 117
imp 118 4
imp 119 4
imp 113 120
imp 121 4
imp 122 4
imp 104 123
imp 124 4
imp 125 4
imp 55 126
imp 127 4
imp 128 4
all 129
imp 130 4
imp 131 4
all 132
imp 133 4
imp 134 4
imp 40 135
imp 136 4
imp 137 4
imp 35 138
imp 139 4
imp 140 4
imp 17 141
imp 142 4
imp 143 4
all 144
imp 145 4
imp 146 4
imp 12 147
imp 148 4
imp 149 4
all 150
imp 151 4
= 19 6
imp 153 4
all 154
imp 155 4
= 24 8
imp 157 4
all 158
imp 159 4
= 0 6
imp 5 161
imp 160 162
all 163
imp 164 4
imp 156 165
imp 166 4
= 19 71
imp 168 4
all 169
imp 170 4
= 24 58
imp 172 4
all 173
imp 174 4
= 0 71
imp 5 176
imp 175 177
all 178
imp 179 4
imp 171 180
imp 181 4
+ 58 0
= 183 2
imp 184 4
all 185
imp 186 4
= 13 1
imp 187 188
= 58 1
imp 190 188
v n9
= 57 192
imp 193 4
all 194
imp 195 4
v n10
* 6 197
s 198
+ 199 0
= 200 87
imp 201 4
all 202
imp 203 4
+ 92 198
= 71 205
imp 206 4
all 207
imp 208 4
imp 209 4
imp 204 210
imp 211 4
imp 80 212
imp 196 213
all 214
all 215
+ 107 0
v n7
s 218
* 219 6
s 220
= 217 221
imp 222 4
all 223
imp 224 4
* 0 221
+ 226 13
= 8 227
imp 228 4
all 229
imp 230 4
imp 231 4
imp 225 232
imp 233 4
imp 234 4
imp 216 235
imp 236 4
imp 237 4
imp 55 238
imp 239 4
imp 240 4
all 241
imp 242 4
imp 243 4
all 244
imp 245 4
* 0 6
= 247 81
imp 248 4
imp 246 249
imp 250 4
imp 251 4
all 252
imp 253 4
= 19 58
imp 255 4
all 256
imp 257 4
imp 190 4
* 58 0
= 260 6
imp 261 4
all 262
imp 263 4
imp 264 4
imp 259 265
imp 258 266
imp 267 4
imp 254 268
imp 269 4
imp 270 4
imp 191 271
imp 272 4
imp 273 4
imp 189 274
imp 275 4
imp 276 4
all 277
imp 278 4
imp 182 279
imp 182 4
= 8 1
imp 281 282
imp 283 4
imp 280 284
imp 285 4
= 57 218
imp 287 4
all 288
imp 289 4
v n8
* 6 291
s 292
+ 293 0
= 294 87
imp 295 4
all 296
imp 297 4
+ 92 292
= 71 299
imp 300 4
all 301
imp 302 4
imp 303 4
imp 298 304
imp 305 4
imp 80 306
imp 290 307
all 308
all 309
s 71
+ 311 0
* 105 6
s 313
= 312 314
imp 315 4
all 316
imp 317 4
* 0 314
+ 319 71
= 8 320
imp 321 4
all 322
imp 323 4
imp 324 4
imp 318 325
imp 326 4
imp 327 4
imp 310 328
imp 329 4
imp 330 4
imp 55 331
imp 332 4
imp 333 4
all 334
imp 335 4
imp 336 4
all 337
imp 338 4
= 6 1
= 0 1
imp 340 341
= 36 8
imp 343 4
all 344
imp 345 4
= 64 13
imp 347 4
all 348
imp 349 4
* 8 6
+ 351 0
= 352 58
imp 353 4
imp 350 354
imp 355 4
imp 356 4
all 357
imp 358 4
imp 346 359
imp 360 4
imp 342 361
imp 362 4
imp 363 3
imp 339 364
imp 286 365
all 366
all 367
all 368
imp 369 4
imp 167 370
imp 371 4
imp 372 4
all 373
imp 374 4
imp 152 375
imp 375 152
imp 377 4
imp 376 378
imp 379 4
imp 5 380
all 381"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
= 7 17
imp 236 89
all 237
imp 238 89
imp 205 239
all 240
all 241
s 132
+ 243 1
v n5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 243 5
+ 251 117
= 252 245
* 243 1
+ 254 17
= 255 245
imp 256 209
imp 253 257
imp 250 258
all 259
all 260
all 261
all 262
all 263
all 264
s 117
= 174 266
imp 267 89
all 268
imp 269 89
* 266 1
+ 271 17
= 272 132
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
= 7 266
imp 280 89
all 281
imp 282 89
+ 271 5
= 284 132
imp 285 89
all 286
imp 287 89
imp 288 89
imp 283 289
imp 290 89
imp 291 109
imp 279 292
all 293
all 294
all 295
all 296
* 173 117
s 298
= 7 299
imp 300 89
all 301
imp 302 89
* 1 299
+ 304 5
= 132 305
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
* 299 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 303 319
imp 320 89
imp 312 321
all 322
all 323
all 324
all 325
* 266 132
s 327
= 174 328
imp 329 89
all 330
imp 331 89
* 1 328
+ 333 17
= 245 334
imp 335 89
all 336
imp 337 89
imp 338 89
imp 332 339
imp 340 89
= 7 328
imp 342 89
all 343
imp 344 89
+ 333 5
= 245 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
imp 353 109
imp 341 354
all 355
all 356
all 357
all 358
all 359
s 51
+ 361 1
* 51 5
s 363
= 362 364
imp 365 89
all 366
imp 367 89
* 1 364
+ 369 51
= 17 370
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
= 174 0
imp 378 89
all 379
imp 380 89
v n6
* 5 382
s 383
+ 384 1
s 173
* 386 117
s 387
= 385 388
imp 389 89
all 390
imp 391 89
* 1 388
+ 393 383
= 132 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 312 401
imp 381 402
all 403
all 404
+ 266 1
= 406 364
imp 407 89
all 408
imp 409 89
+ 369 117
= 17 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 410 416
imp 417 89
imp 418 89
imp 405 419
imp 420 89
imp 421 89
imp 377 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 1 51
imp 430 431
all 432
all 433
+ 51 1
= 435 6
imp 436 89
all 437
imp 438 89
all 439
= 284 17
imp 441 89
all 442
imp 443 89
imp 444 89
imp 283 445
imp 446 89
imp 447 89
all 448
imp 449 89
all 450
all 451
imp 321 312
all 453
all 454
all 455
all 456
imp 312 89
all 458
imp 459 89
all 460
all 461
all 462
s 382
= 174 464
imp 465 89
all 466
imp 467 89
v n7
* 5 469
s 470
+ 471 1
= 472 388
imp 473 89
all 474
imp 475 89
+ 393 470
= 132 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 476 482
imp 483 89
imp 312 484
imp 468 485
all 486
all 487
s 243
* 489 5
s 490
= 406 491
imp 492 89
all 493
imp 494 89
* 1 491
+ 496 117
= 17 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 495 502
imp 503 89
imp 504 89
imp 488 505
imp 506 89
imp 507 89
imp 377 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
= 174 469
imp 517 89
all 518
imp 519 89
v n8
* 5 521
s 522
+ 523 1
= 524 388
imp 525 89
all 526
imp 527 89
+ 393 522
= 132 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 528 534
imp 535 89
imp 312 536
imp 520 537
all 538
all 539
* 246 5
s 541
= 406 542
imp 543 89
all 544
imp 545 89
* 1 542
+ 547 117
= 17 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
imp 555 89
imp 540 556
imp 557 89
imp 558 89
imp 377 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
* 1 117
= 5 568
imp 569 89
imp 567 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 516 575
all 576
all 577
all 578
= 435 17
imp 580 89
all 581
imp 582 89
= 435 5
imp 584 89
all 585
imp 586 89
= 435 69
imp 588 89
all 589
imp 590 89
imp 587 591
imp 583 592
all 593
all 594
= 174 382
imp 596 89
all 597
imp 598 89
imp 599 485
all 600
all 601
s 251
= 406 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 117
= 17 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
imp 616 89
imp 602 617
imp 618 89
imp 619 89
imp 377 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 628 587
all 629
all 630
imp 587 631
all 632
= 362 117
imp 634 89
all 635
imp 636 89
= 59 132
imp 638 89
all 639
imp 640 89
imp 431 89
= 1 117
imp 642 643
imp 641 644
all 645
imp 646 89
imp 637 647
imp 648 89
= 133 51
imp 650 89
all 651
imp 652 89
= 17 0
imp 653 654
= 132 0
imp 656 654
= 174 521
imp 658 89
all 659
imp 660 89
v n9
* 5 662
s 663
+ 664 1
= 665 388
imp 666 89
all 667
imp 668 89
+ 393 663
= 132 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 669 675
imp 676 89
imp 312 677
imp 661 678
all 679
all 680
* 464 5
s 682
= 406 683
imp 684 89
all 685
imp 686 89
* 1 683
+ 688 117
= 17 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 687 694
imp 695 89
imp 696 89
imp 681 697
imp 698 89
imp 699 89
imp 377 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
= 64 245
imp 709 89
imp 708 710
imp 711 89
imp 712 89
all 713
imp 714 89
= 362 132
imp 716 89
all 717
imp 718 89
imp 656 89
* 132 1
= 721 5
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 719 727
imp 728 89
imp 715 729
imp 730 89
imp 731 89
imp 657 732
imp 733 89
imp 734 89
imp 655 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 649 740
imp 649 89
= 5 0
imp 742 743
imp 744 89
imp 741 745
imp 746 89
imp 747 629
all 748
all 749
all 750
all 751
= 244 542
imp 753 89
all 754
imp 755 89
+ 547 132
= 17 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 756 762
imp 763 89
imp 764 89
imp 540 765
imp 766 89
imp 767 89
imp 377 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 567 109
imp 776 777
all 778
all 779
all 780
all 781
+ 245 1
= 783 51
imp 784 89
all 785
imp 786 89
imp 787 654
= 117 0
imp 789 654
v n10
* 5 791
s 792
+ 793 1
= 794 388
imp 795 89
all 796
imp 797 89
+ 393 792
= 132 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 798 804
imp 805 89
imp 312 806
imp 661 807
all 808
all 809
imp 810 697
imp 811 89
imp 812 89
imp 377 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
* 1 17
= 822 132
imp 823 89
imp 821 824
imp 825 89
imp 826 89
all 827
imp 828 89
= 362 245
imp 830 89
all 831
imp 832 89
imp 789 89
* 245 1
= 835 17
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 833 841
imp 842 89
imp 829 843
imp 844 89
imp 845 89
imp 790 846
imp 847 89
imp 848 89
imp 788 849
imp 850 89
imp 520 678
all 852
all 853
imp 854 556
imp 855 89
imp 856 89
imp 377 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
= 64 117
imp 865 866
imp 851 867
all 868
all 869
all 870
all 871
all 872
imp 628 641
imp 747 874
all 875
all 876
all 877
all 878
imp 587 202
all 880
= 406 245
imp 882 89
all 883
imp 884 89
* 132 117
+ 886 17
= 887 245
imp 888 89
imp 885 889
imp 890 89
= 7 245
imp 892 89
all 893
imp 894 89
* 132 5
+ 896 1
= 897 245
imp 898 89
imp 895 899
imp 900 89
= 117 5
= 17 1
imp 903 89
imp 902 904
imp 905 89
imp 901 906
imp 891 907
all 908
all 909
all 910
all 911
all 912
all 913
imp 654 743
= 435 117
imp 916 89
all 917
imp 918 89
= 7 132
imp 920 89
all 921
imp 922 89
* 117 17
+ 924 1
= 925 132
imp 926 89
imp 923 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 919 932
imp 933 89
imp 915 934
imp 935 89
imp 654 196
+ 153 1
= 938 132
imp 939 89
imp 923 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 919 945
imp 946 89
imp 937 947
imp 948 89
imp 949 109
imp 936 950
all 951
all 952
all 953
all 954
= 7 117
imp 956 89
all 957
imp 958 89
+ 69 1
= 960 117
imp 961 89
imp 959 962
imp 963 89
imp 964 936
all 965
all 966
all 967
all 968
= 59 245
imp 970 89
all 971
imp 972 89
= 1 132
imp 642 974
imp 973 975
all 976
imp 977 89
imp 719 978
imp 979 89
imp 787 789
= 245 0
imp 982 789
= 174 662
imp 984 89
all 985
imp 986 89
imp 987 807
all 988
all 989
s 469
* 991 5
s 992
= 406 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 117
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 89
imp 990 1007
imp 1008 89
imp 1009 89
imp 377 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
= 64 382
imp 1019 89
imp 1018 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 982 89
= 835 5
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1026 1031
imp 833 1032
imp 1033 89
imp 1025 1034
imp 1035 89
imp 1036 89
imp 983 1037
imp 1038 89
imp 1039 89
imp 981 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 980 1045
imp 980 89
imp 1047 654
imp 1048 89
imp 1046 1049
imp 1050 89
imp 743 196
= 960 245
imp 1053 89
imp 959 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 583 1059
imp 1060 89
imp 1052 1061
imp 1062 89
imp 1063 638
imp 776 1064
imp 1051 1065
all 1066
all 1067
all 1068
all 1069
all 1070
* 5 245
s 1072
+ 1073 1
= 1074 388
imp 1075 89
all 1076
imp 1077 89
+ 393 1072
= 132 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 312 1086
imp 381 1087
all 1088
all 1089
imp 377 89
imp 1090 1091
imp 1092 89
imp 1093 89
imp 377 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
all 1102
* 117 1
= 1104 17
imp 1105 89
all 1106
imp 1107 89
= 1104 69
imp 1109 89
all 1110
imp 1111 89
imp 1108 1112
all 1113
all 1114
all 1115
imp 178 113
all 1117
all 1118
= 25 69
imp 1120 89
all 1121
imp 1122 89
imp 587 1123
all 1124
all 1125
= 8 117
imp 1127 89
all 1128
imp 1129 89
= 59 17
imp 1131 89
all 1132
imp 1133 89
imp 1130 1134
imp 587 1135
all 1136
imp 126 89
imp 1137 1138
imp 1139 89
imp 1140 89
imp 587 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
all 1146
all 1147
* 5 5
* 5 1149
s 1150
= 58 1151
imp 1152 89
all 1153
imp 1154 89
imp 587 1155
all 1156
* 924 59
* 153 70
= 1158 1159
all 1160
all 1161
all 1162
all 1163
= 435 132
imp 1165 89
all 1166
imp 1167 89
= 8 132
imp 1169 89
all 1170
imp 1171 89
imp 1172 973
imp 587 1173
all 1174
= 25 117
imp 1176 89
all 1177
imp 1178 89
* 173 245
s 1180
* 1181 5
* 266 245
s 1183
* 1184 1
s 1185
= 1182 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 239 1193
imp 1179 1194
imp 1175 1195
imp 1168 1196
all 1197
all 1198
all 1199
all 1200
s 70
* 5 1202
+ 1203 1
* 17 1204
s 1205
s 69
* 1207 1202
= 1206 1208
all 1209
all 1210
all 1211
= 59 117
imp 1213 89
all 1214
imp 1215 89
imp 209 1216
imp 587 1217
all 1218
* 6 132
s 1220
* 1221 1
* 328 17
s 1223
= 1222 1224
imp 1225 89
all 1226
imp 1227 89
imp 959 1228
all 1229
imp 1230 89
all 1231
imp 1232 89
imp 1219 1233
imp 583 1234
all 1235
all 1236
s 271
+ 924 5
* 1238 1239
+ 17 1240
* 1 1239
+ 1242 17
* 1243 266
+ 1244 5
= 1241 1245
all 1246
all 1247
all 1248
all 1249
* 328 1
= 1251 5
imp 1252 89
all 1253
imp 1254 89
+ 245 5
= 1256 334
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 332 1261
imp 1262 89
imp 1255 1263
imp 341 1264
all 1265
all 1266
all 1267
all 1268
all 1269
imp 1130 641
imp 587 1271
all 1272
= 5 334
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 332 1278
imp 1279 89
= 174 245
imp 1281 89
all 1282
imp 1283 89
* 173 382
s 1285
= 7 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 5
= 469 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
= 117 1292
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1290 1304
imp 1305 89
imp 1299 1306
imp 1284 1307
all 1308
all 1309
imp 1310 89
imp 1280 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1130 1316
imp 1273 1317
imp 919 1318
all 1319
all 1320
all 1321
all 1322
imp 312 1172
all 1324
all 1325
all 1326
all 1327
= 133 5
imp 1329 89
all 1330
imp 1331 89
* 173 132
s 1333
= 7 1334
imp 1335 89
all 1336
imp 1337 89
* 1 1334
+ 1339 5
= 117 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1338 1345
imp 1346 89
imp 1299 1347
imp 1284 1348
all 1349
all 1350
imp 1351 89
all 1352
imp 1353 89
imp 1332 1354
imp 1137 1355
imp 587 1356
all 1357
all 1358
all 1359
all 1360
* 173 469
s 1362
= 7 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 5
= 521 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
imp 1376 312
imp 599 1377
all 1378
all 1379
imp 1380 89
imp 616 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
all 1389
all 1390
all 1391
all 1392
* 173 521
s 1394
= 7 1395
imp 1396 89
all 1397
imp 1398 89
* 1 1395
+ 1400 5
= 662 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
imp 1408 1299
imp 1284 1409
all 1410
all 1411
= 174 117
imp 1413 89
all 1414
imp 1415 89
= 245 1340
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1338 1421
imp 1422 89
imp 1423 1299
imp 1416 1424
imp 1412 1425
all 1426
all 1427
all 1428
all 1429
all 1430
all 1431
all 1432
* 117 245
s 1434
+ 1435 1
= 1436 491
imp 1437 89
all 1438
imp 1439 89
+ 496 1434
= 17 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1440 1446
imp 1447 89
imp 1448 89
imp 488 1449
imp 1450 89
imp 1451 89
imp 377 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 628 1460
all 1461
all 1462
all 1463
imp 628 89
all 1465
imp 1466 89
all 1467
all 1468
= 70 5
imp 1470 89
all 1471
imp 1472 89
= 1104 5
imp 1474 89
all 1475
imp 1476 89
imp 1473 1477
imp 1108 1478
all 1479
all 1480
all 1481
imp 599 678
all 1483
all 1484
imp 1485 617
imp 1486 89
imp 1487 89
imp 377 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
+ 521 382
= 174 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 678
all 1502
all 1503
* 245 117
s 1505
+ 1506 1
+ 382 132
s 1508
* 1509 5
s 1510
= 1507 1511
imp 1512 89
all 1513
imp 1514 89
* 1 1511
+ 1516 1505
= 17 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1515 1522
imp 1523 89
imp 1524 89
imp 1504 1525
imp 1526 89
imp 1527 89
imp 377 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1496 1536
all 1537
all 1538
imp 628 1539
all 1540
all 1541
all 1542
= 244 683
imp 1544 89
all 1545
imp 1546 89
+ 688 132
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 1555 89
imp 681 1556
imp 1557 89
imp 1558 89
imp 377 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 865 1473
imp 1567 1568
imp 137 1569
all 1570
all 1571
all 1572
all 1573
all 1574
imp 654 89
* 924 1
= 1577 153
imp 1578 89
all 1579
imp 1580 89
imp 1581 1473
imp 1576 1582
all 1583
all 1584
all 1585
imp 520 807
all 1587
all 1588
imp 1589 556
imp 1590 89
imp 1591 89
imp 377 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 866
all 1601
imp 1018 641
all 1603
= 133 17
imp 1605 89
all 1606
imp 1607 89
imp 1604 1608
imp 1608 1604
imp 1610 89
imp 1609 1611
imp 1612 89
imp 1031 1613
imp 1602 1614
imp 1576 1615
imp 833 1616
all 1617
all 1618
all 1619
all 1620
all 1621
imp 653 743
imp 866 89
imp 865 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1576 726
imp 719 1630
imp 1631 89
imp 1629 1632
imp 1633 89
imp 1634 89
imp 915 1635
imp 1636 89
imp 1637 89
imp 1623 1638
imp 1639 89
all 867
imp 1640 1641
all 1642
all 1643
all 1644
all 1645
imp 1640 1631
all 1647
all 1648
all 1649
all 1650
imp 865 641
all 1652
imp 1640 1653
all 1654
all 1655
all 1656
all 1657
= 118 51
imp 1659 89
all 1660
imp 1661 89
imp 1662 743
= 0 0
imp 1664 743
= 64 0
imp 1666 89
imp 567 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1664 89
imp 1477 89
imp 1673 1674
imp 637 1675
imp 1676 89
imp 1672 1677
imp 1678 89
imp 1679 89
imp 1665 1680
imp 1681 89
imp 1682 89
imp 1663 1683
imp 1684 89
imp 1685 743
all 1686
all 1687
all 1688
imp 1640 1623
all 1690
all 1691
all 1692
all 1693
+ 382 1
= 1695 51
imp 1696 89
all 1697
imp 1698 89
imp 1699 789
imp 656 789
v n11
* 5 1702
s 1703
+ 1704 1
= 1705 388
imp 1706 89
all 1707
imp 1708 89
+ 393 1703
= 132 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 312 1717
imp 987 1718
all 1719
all 1720
imp 1721 1007
imp 1722 89
imp 1723 89
imp 377 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
= 568 245
imp 1733 89
imp 1732 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
= 362 382
imp 1740 89
all 1741
imp 1742 89
* 382 1
= 1744 117
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 720 1749
imp 1743 1750
imp 1751 89
imp 1739 1752
imp 1753 89
imp 1754 89
imp 1701 1755
imp 1756 89
imp 1757 89
imp 1700 1758
imp 1759 89
imp 1699 743
imp 656 743
imp 520 1718
all 1763
all 1764
imp 1765 556
imp 1766 89
imp 1767 89
imp 377 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 710
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
= 1744 5
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 720 1786
imp 1743 1787
imp 1788 89
imp 1781 1789
imp 1790 89
imp 1791 89
imp 1762 1792
imp 1793 89
imp 1794 89
imp 1761 1795
imp 1796 89
imp 1797 902
imp 1760 1798
all 1799
all 1800
all 1801
all 1802
all 1803
all 1804
imp 1797 89
all 1806
imp 1807 89
= 1 17
imp 1808 1809
all 1810
imp 1640 1811
all 1812
all 1813
all 1814
all 1815
imp 197 113
imp 1473 1817
all 1818
all 1819
= 48 5
imp 1821 89
all 1822
imp 1823 89
imp 1824 196
all 1825
imp 1134 109
imp 1473 1827
all 1828
all 1829
= 59 51
imp 1831 89
all 1832
imp 1833 89
imp 1834 431
all 1835
imp 196 743
= 52 5
imp 1838 89
imp 567 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
= 1104 51
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 197 1849
imp 637 1850
imp 1851 89
imp 1844 1852
imp 1853 89
imp 1854 89
imp 1837 1855
imp 1856 89
imp 1857 89
imp 1663 1858
imp 1859 89
imp 628 1860
imp 637 1861
all 1862
all 1863
all 1864
= 362 17
imp 1866 89
all 1867
imp 1868 89
imp 787 743
imp 1600 1624
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1576 1031
imp 833 1876
imp 1877 89
imp 1875 1878
imp 1879 89
imp 1880 89
imp 915 1881
imp 1882 89
imp 1883 89
imp 1870 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 1809
imp 776 1890
all 1891
all 1892
imp 1869 1893
all 1894
all 1895
imp 642 1809
imp 1216 1897
all 1898
imp 1899 89
imp 1869 1900
imp 1901 89
imp 789 743
= 64 132
imp 1904 89
imp 567 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 834 1674
imp 637 1911
imp 1912 89
imp 1910 1913
imp 1914 89
imp 1915 89
imp 1903 1916
imp 1917 89
imp 1918 89
imp 1663 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1902 1924
imp 1902 89
imp 1926 196
imp 1927 89
imp 1925 1928
imp 1929 89
imp 1930 1924
imp 1902 1931
all 1932
all 1933
all 1934
imp 980 1889
imp 1047 196
imp 1937 89
imp 1936 1938
imp 1939 89
imp 1940 1809
imp 776 1941
all 1942
all 1943
imp 1902 1944
all 1945
all 1946
+ 464 1
= 1948 993
imp 1949 89
all 1950
imp 1951 89
+ 998 382
= 17 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1952 1958
imp 1959 89
imp 1960 89
imp 990 1961
imp 1962 89
imp 1963 89
imp 377 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
= 59 469
imp 1973 89
all 1974
imp 1975 89
= 1 382
imp 642 1977
imp 1976 1978
all 1979
imp 1980 89
imp 1743 1981
imp 1982 89
+ 469 1
= 1984 51
imp 1985 89
all 1986
imp 1987 89
imp 1988 789
v n12
* 5 1990
s 1991
+ 1992 1
= 1993 388
imp 1994 89
all 1995
imp 1996 89
+ 393 1991
= 132 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 312 2005
imp 987 2006
all 2007
all 2008
imp 2009 1007
imp 2010 89
imp 2011 89
imp 377 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 710
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
= 362 469
imp 2026 89
all 2027
imp 2028 89
* 469 1
= 2030 5
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 720 2035
imp 2029 2036
imp 2037 89
imp 2025 2038
imp 2039 89
imp 2040 89
imp 1701 2041
imp 2042 89
imp 2043 89
imp 1989 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 1983 2049
imp 1983 89
imp 2051 654
imp 2052 89
imp 2050 2053
imp 2054 89
imp 1589 765
imp 2056 89
imp 2057 89
imp 377 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
= 960 132
imp 2067 89
imp 959 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 583 2073
imp 2074 89
imp 1052 2075
imp 2076 89
imp 2077 431
imp 2066 2078
imp 2055 2079
imp 1972 2080
all 2081
all 2082
all 2083
all 2084
imp 1902 2085
all 2086
all 2087
imp 1284 402
all 2089
all 2090
+ 246 1
* 266 5
s 2093
= 2092 2094
imp 2095 89
all 2096
imp 2097 89
* 1 2094
+ 2099 245
= 17 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
imp 2107 89
imp 2091 2108
imp 2109 89
imp 2110 89
imp 377 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 587 2120
imp 2121 89
imp 2122 89
imp 1902 2123
imp 2124 89
imp 2125 89
imp 1130 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 209 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
= 362 5
imp 2138 89
all 2139
imp 2140 89
= 1 5
imp 642 2142
imp 1134 2143
all 2144
imp 2145 89
imp 2141 2146
imp 2147 89
imp 1063 431
imp 776 2149
imp 1051 2150
all 2151
all 2152
all 2153
imp 2154 89
imp 2148 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2137 2160
all 2161
= 244 117
imp 2163 89
all 2164
imp 2165 89
s 151
+ 2167 1
= 2168 153
imp 2169 89
all 2170
imp 2171 89
imp 113 2172
imp 583 2173
imp 2166 2174
all 2175
all 2176
all 2177
all 2178
imp 1640 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
all 2185
all 2186
imp 1930 89
all 2188
imp 2189 89
all 2190
all 2191
imp 964 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 587 2198
all 2199
all 2200
imp 583 2195
imp 2202 89
imp 1052 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
all 2208
all 2209
= 174 51
imp 2211 89
all 2212
imp 2213 89
imp 2214 1087
all 2215
all 2216
* 361 5
s 2218
= 406 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 117
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
imp 2232 89
imp 2217 2233
imp 2234 89
imp 2235 89
imp 377 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
all 2244
= 925 5
imp 2246 89
all 2247
imp 2248 89
imp 628 2249
all 2250
all 2251
imp 642 2252
all 2253
imp 628 2137
imp 583 2255
imp 649 2256
all 2257
all 2258
all 2259
= 5 51
imp 2261 89
= 1948 2094
imp 2263 89
all 2264
imp 2265 89
+ 2099 382
= 17 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 2274 89
imp 2091 2275
imp 2276 89
imp 2277 89
imp 377 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 587 2287
imp 2288 89
imp 2289 89
imp 1902 2290
imp 2291 89
imp 2292 89
imp 1172 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 1130 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2154 2304
imp 2148 2305
imp 2262 2306
all 2307
all 2308
imp 2160 2137
hyp
spec 2161 1 2311
mp 2137 2312 2311
intro 2313
mp 2161 2311 2314
= 17 51
imp 2316 89
= 382 0
imp 2318 789
= 64 469
imp 2320 89
imp 1018 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2318 89
imp 2327 1031
imp 833 2328
imp 2329 89
imp 2326 2330
imp 2331 89
imp 2332 89
imp 2319 2333
imp 2334 89
imp 2335 89
imp 981 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 980 2341
imp 2342 1049
imp 2343 89
= 960 382
imp 2345 89
imp 959 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 583 2351
imp 2352 89
imp 1052 2353
imp 2354 89
imp 2355 431
imp 776 2356
imp 2344 2357
all 2358
all 2359
all 2360
= 8 245
imp 2362 89
all 2363
imp 2364 89
+ 991 1
= 2366 2094
imp 2367 89
all 2368
imp 2369 89
+ 2099 469
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2370 2376
imp 2377 89
imp 2378 89
imp 2091 2379
imp 2380 89
imp 2381 89
imp 377 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 587 2391
imp 2392 89
imp 2393 89
imp 1902 2394
imp 2395 89
imp 2396 89
imp 2365 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 1172 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2361 2408
imp 2148 2409
imp 2317 2410
spec 2308 5 2311
spec 2411 1 2412
mp 2262 2413 2311
mp 2148 2414 2311
mp 2154 2415 2311
intro 2416
mp 2154 2311 2311
intro 2418
intro 2419
mp 2156 2311 2420
intro 2421
dne 2422
mp 2154 2417 2423
intro 2424
mp 2148 2311 2311
intro 2426
intro 2427
mp 2156 2311 2428
intro 2429
dne 2430
mp 2148 2425 2431
intro 2432
mp 2157 2433 2311
mp 2304 2311 2434
intro 2435
gen 2436
mp 2159 2311 2437
intro 2438
dne 2439
intro 2440
mp 2310 2315 2441
intro 2442
intro 2443
gen 2444
intro 2445
imp 567 710
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 720 1674
imp 637 2452
imp 2453 89
imp 2451 2454
imp 2455 89
imp 2456 89
imp 1762 2457
imp 2458 89
imp 2459 89
imp 1663 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 1902 2465
imp 2466 1928
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
spec 2191 5 2311
spec 2471 1 2472
imp 599 537
all 2474
all 2475
imp 2476 617
imp 2477 89
imp 2478 89
imp 377 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
spec 1468 5 2311
spec 2490 1 2491
= 8 382
imp 2493 89
all 2494
imp 2495 89
s 521
+ 2497 1
= 2498 2094
imp 2499 89
all 2500
imp 2501 89
+ 2099 521
= 17 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2502 2508
imp 2509 89
imp 2510 89
imp 2091 2511
imp 2512 89
imp 2513 89
imp 377 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 587 2523
imp 2524 89
imp 2525 89
imp 1902 2526
imp 2527 89
imp 2528 89
imp 2496 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2365 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 1063 89
all 2541
imp 2355 89
all 2543
imp 2544 89
spec 2209 117 2311
spec 2545 1 2546
= 8 469
imp 2548 89
all 2549
imp 2550 89
s 662
+ 2552 1
= 2553 2094
imp 2554 89
all 2555
imp 2556 89
+ 2099 662
= 17 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2557 2563
imp 2564 89
imp 2565 89
imp 2091 2566
imp 2567 89
imp 2568 89
imp 377 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 587 2578
imp 2579 89
imp 2580 89
imp 1902 2581
imp 2582 89
imp 2583 89
imp 2551 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2496 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
= 2366 542
imp 2596 89
all 2597
imp 2598 89
+ 547 469
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 89
imp 540 2608
imp 2609 89
imp 2610 89
imp 377 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
= 59 382
imp 2620 89
all 2621
imp 2622 89
= 1 245
imp 642 2624
imp 2623 2625
all 2626
imp 2627 89
imp 833 2628
imp 2629 89
imp 708 2137
imp 1168 2631
imp 2630 2632
imp 599 807
all 2634
all 2635
imp 2636 617
imp 2637 89
imp 2638 89
imp 377 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 2137
imp 583 2648
imp 1983 2649
all 2650
spec 2259 117 2311
spec 2651 17 2652
spec 2633 132 2653
mp 980 2654 2311
= 0 17
imp 2656 89
= 2 117
imp 2658 89
all 2659
imp 2660 89
= 0 1
imp 2662 89
imp 2663 587
imp 102 2664
spec 215 0 2311
spec 2665 17 2666
spec 102 17 2311
mp 2661 2667 2668
= 132 51
imp 381 537
all 2671
all 2672
= 2366 364
imp 2674 89
all 2675
imp 2676 89
+ 369 469
= 17 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2677 2683
imp 2684 89
imp 2685 89
imp 2673 2686
imp 2687 89
imp 2688 89
imp 377 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 381 678
all 2698
all 2699
imp 2700 419
imp 2701 89
imp 2702 89
imp 377 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 431
spec 433 117 2311
spec 2712 132 2713
imp 1284 678
all 2715
all 2716
imp 2717 2511
imp 2718 89
imp 2719 89
imp 377 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 1699 656
imp 2318 656
= 174 791
imp 2731 89
all 2732
imp 2733 89
imp 2734 1718
all 2735
all 2736
* 2497 5
s 2738
= 406 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 117
= 17 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
imp 2752 89
imp 2737 2753
imp 2754 89
imp 2755 89
imp 377 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 2321
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2327 1786
imp 1743 2770
imp 2771 89
imp 2769 2772
imp 2773 89
imp 2774 89
imp 2730 2775
imp 2776 89
imp 2777 89
imp 2729 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2630 2783
imp 2630 89
imp 2785 789
imp 2786 89
imp 2784 2787
imp 2788 89
= 2092 683
imp 2790 89
all 2791
imp 2792 89
+ 688 245
= 17 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2793 2799
imp 2800 89
imp 2801 89
imp 681 2802
imp 2803 89
imp 2804 89
imp 377 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
= 938 382
imp 2814 89
imp 923 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 919 2820
imp 2821 89
imp 937 2822
imp 2823 89
= 70 245
imp 2824 2825
imp 2813 2826
imp 2789 2827
imp 1988 982
= 469 0
imp 2830 982
= 174 1702
imp 2832 89
all 2833
imp 2834 89
imp 2835 2006
all 2836
all 2837
* 2552 5
s 2839
= 406 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 117
= 17 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2853 89
imp 2838 2854
imp 2855 89
imp 2856 89
imp 377 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
= 64 521
imp 2866 89
imp 2865 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2830 89
imp 2873 2035
imp 2029 2874
imp 2875 89
imp 2872 2876
imp 2877 89
imp 2878 89
imp 2831 2879
imp 2880 89
imp 2881 89
imp 2829 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 1983 2887
imp 2051 656
imp 2889 89
imp 2888 2890
imp 2891 89
= 244 993
imp 2893 89
all 2894
imp 2895 89
+ 998 132
= 17 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2896 2902
imp 2903 89
imp 2904 89
imp 990 2905
imp 2906 89
imp 2907 89
imp 377 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
= 960 469
imp 2917 89
imp 959 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 583 2923
imp 2924 89
imp 1052 2925
imp 2926 89
imp 2927 2620
imp 2916 2928
imp 2892 2929
all 2930
= 59 521
imp 2932 89
all 2933
imp 2934 89
= 1 469
imp 642 2936
imp 2935 2937
all 2938
imp 2939 89
imp 2029 2940
imp 2941 89
+ 521 1
= 2943 51
imp 2944 89
all 2945
imp 2946 89
imp 2947 789
= 521 0
imp 2949 789
v n13
* 5 2951
s 2952
+ 2953 1
= 2954 388
imp 2955 89
all 2956
imp 2957 89
+ 393 2952
= 132 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 312 2966
imp 987 2967
all 2968
all 2969
imp 2970 1007
imp 2971 89
imp 2972 89
imp 377 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
= 64 662
imp 2982 89
imp 2981 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
= 362 521
imp 2989 89
all 2990
imp 2991 89
imp 2949 89
* 521 1
= 2994 5
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 2992 3000
imp 3001 89
imp 2988 3002
imp 3003 89
imp 3004 89
imp 2950 3005
imp 3006 89
imp 3007 89
imp 2948 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 2942 3013
imp 2942 89
imp 3015 654
imp 3016 89
imp 3014 3017
imp 3018 89
imp 1765 765
imp 3020 89
imp 3021 89
imp 377 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
= 960 521
imp 3031 89
imp 959 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 583 3037
imp 3038 89
imp 1052 3039
imp 3040 89
imp 3041 1973
imp 3030 3042
imp 3019 3043
all 3044
all 3045
= 662 0
imp 3047 789
= 64 791
imp 3049 89
imp 1018 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3047 89
imp 3056 1031
imp 833 3057
imp 3058 89
imp 3055 3059
imp 3060 89
imp 3061 89
imp 3048 3062
imp 3063 89
imp 3064 89
imp 981 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 980 3070
imp 3071 1049
imp 3072 89
= 960 662
imp 3074 89
imp 959 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 583 3080
imp 3081 89
imp 1052 3082
imp 3083 89
imp 3084 2932
imp 776 3085
imp 3073 3086
all 3087
all 3088
all 3089
spec 1070 132 2311
spec 3090 117 3091
spec 3046 17 3092
spec 2931 5 3093
spec 2828 1 3094
mp 1051 3095 2311
mp 776 3096 2311
mp 1063 3097 2311
= 17 70
refl 1
law 3100
subst 2142 1 51 2311 3101
* 17 51
= 1 3103
* 5 51
spec 53 5 2311
refl 3105
law 3107
subst 3104 3105 5 3106 3108
subst 3099 51 1 3102 3109
subst 903 59 132 3098 3110
subst 708 5 132 3111 2311
subst 2728 17 0 2311 3112
mp 2697 2714 3113
mp 2670 2311 3114
intro 3115
refl 0
law 3117
subst 196 0 17 2311 3118
mp 654 3116 3119
intro 3120
mp 2657 2669 3121
mp 919 2655 3122
mp 2619 3123 3112
intro 3124
imp 2824 431
imp 2813 3126
imp 2789 3127
imp 2927 431
imp 2916 3129
imp 2892 3130
all 3131
imp 3041 431
imp 3030 3133
imp 3019 3134
all 3135
all 3136
spec 3137 17 2311
spec 3132 5 3138
spec 3128 1 3139
mp 1051 3140 2311
mp 776 3141 2311
mp 1063 3142 2311
mp 431 3125 3143
mp 2595 2311 3144
intro 3145
gen 3146
mp 2542 2547 3147
intro 3148
dne 3149
mp 2540 2311 3150
intro 3151
gen 3152
mp 1466 2492 3153
intro 3154
dne 3155
mp 2408 2311 3156
intro 3157
gen 3158
mp 2189 2473 3159
intro 3160
dne 3161
intro 3162
intro 3163
intro 3164
gen 3165
gen 3166
mp 2309 2446 3167
intro 3168
imp 1284 537
all 3170
all 3171
= 244 2094
imp 3173 89
all 3174
imp 3175 89
+ 2099 132
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
imp 3184 89
imp 3172 3185
imp 3186 89
imp 3187 89
imp 377 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 587 3197
imp 3198 89
imp 3199 89
imp 980 3200
imp 3201 89
imp 3202 89
imp 209 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 126 3209
imp 3210 89
spec 2135 17 2311
= 118 924
imp 3213 89
all 3214
imp 3215 89
= 133 886
imp 3217 89
all 3218
imp 3219 89
+ 886 1
= 3221 5
imp 3222 89
all 3223
imp 3224 89
imp 3225 1332
imp 3220 3226
= 783 17
imp 3228 89
all 3229
imp 3230 89
= 783 5
imp 3232 89
all 3233
imp 3234 89
imp 113 3235
imp 3231 3236
all 3237
spec 130 17 2311
spec 3238 69 3239
spec 3227 1 3240
* 117 51
+ 3242 1
= 3243 924
imp 3244 89
all 3245
imp 3246 89
= 118 3242
imp 3248 89
all 3249
imp 3250 89
* 132 51
= 133 3252
imp 3253 89
all 3254
imp 3255 89
+ 3252 1
= 3257 5
imp 3258 89
all 3259
imp 3260 89
imp 3261 1332
imp 3256 3262
spec 3238 3103 3239
spec 3263 69 3264
= 17 3103
= 117 1
imp 3267 1332
spec 115 17 2311
spec 3268 3103 3269
= 1 3242
spec 53 17 2311
refl 3103
law 3273
subst 3271 3103 17 3272 3274
mp 3266 3270 3275
mp 3251 3265 3276
= 925 924
imp 3278 89
all 3279
imp 3280 89
= 3257 886
imp 3282 89
all 3283
imp 3284 89
imp 3225 3261
imp 3285 3286
* 245 51
+ 3288 1
= 3289 17
imp 3290 89
all 3291
imp 3292 89
= 3289 5
imp 3294 89
all 3295
imp 3296 89
imp 113 3297
imp 3293 3298
all 3299
spec 130 3103 2311
spec 3300 69 3301
spec 3287 69 3302
= 118 117
imp 3304 89
all 3305
imp 3306 89
= 133 132
imp 3308 89
all 3309
imp 3310 89
= 3257 896
imp 3312 89
all 3313
imp 3314 89
imp 587 3315
imp 3311 3316
= 783 245
imp 3318 89
all 3319
imp 3320 89
* 245 17
+ 3322 1
* 245 5
= 3323 3324
imp 3325 89
all 3326
imp 3327 89
imp 113 3328
imp 3321 3329
all 3330
= 1695 117
imp 3332 89
all 3333
imp 3334 89
* 382 17
+ 3336 1
= 3337 153
imp 3338 89
all 3339
imp 3340 89
imp 113 3341
imp 3335 3342
all 3343
all 3344
spec 162 17 2311
spec 3345 17 3346
spec 3331 51 3347
spec 3317 5 3348
spec 97 17 2311
mp 3307 3349 3350
mp 583 3351 2311
mp 3247 3303 3352
= 69 69
= 924 1
imp 3355 3225
spec 115 69 2311
spec 3356 69 3357
refl 69
law 3359
mp 3354 3358 3360
mp 3281 3353 3361
mp 3247 3277 3362
mp 3216 3241 3363
imp 567 3225
= 3323 5
imp 3366 89
all 3367
imp 3368 89
imp 1496 3369
all 3370
spec 2253 17 2311
= 51 17
= 51 1
imp 3374 89
imp 2141 3375
spec 194 51 2311
spec 3376 17 3377
mp 637 2311 2311
intro 3379
intro 3380
mp 648 2311 3381
intro 3382
dne 3383
mp 637 3378 3384
refl 17
law 3386
subst 643 17 51 2311 3387
mp 3373 3385 3388
intro 3389
mp 2317 3372 3390
spec 3371 5 3391
spec 3365 1 3392
mp 628 3393 2311
mp 2249 3364 3394
mp 126 2311 3395
imp 583 1465
imp 3397 89
imp 3398 89
imp 649 3399
imp 3400 89
imp 3401 89
imp 113 3402
imp 3403 89
spec 3206 5 2311
= 25 924
imp 3406 89
all 3407
imp 3408 89
= 118 886
imp 3410 89
all 3411
imp 3412 89
imp 3225 126
imp 3413 3414
imp 113 1332
imp 1608 3416
all 3417
spec 130 5 2311
spec 3418 69 3419
spec 3415 1 3420
* 51 17
+ 3422 1
= 3423 924
imp 3424 89
all 3425
imp 3426 89
= 25 3422
imp 3428 89
all 3429
imp 3430 89
* 51 117
= 118 3432
imp 3433 89
all 3434
imp 3435 89
+ 3432 1
= 3437 5
imp 3438 89
all 3439
imp 3440 89
imp 3441 126
imp 3436 3442
spec 3418 363 3419
spec 3443 69 3444
= 5 363
imp 903 126
spec 115 5 2311
spec 3447 363 3448
= 1 3422
spec 56 5 2311
refl 363
law 3452
subst 3450 363 5 3451 3453
mp 3446 3449 3454
mp 3431 3445 3455
= 3437 886
imp 3457 89
all 3458
imp 3459 89
imp 3225 3441
imp 3460 3461
* 51 132
+ 3463 1
= 3464 17
imp 3465 89
all 3466
imp 3467 89
= 3464 5
imp 3469 89
all 3470
imp 3471 89
imp 113 3472
imp 3468 3473
all 3474
spec 130 363 2311
spec 3475 69 3476
spec 3462 69 3477
= 25 17
imp 3479 89
all 3480
imp 3481 89
= 3437 896
imp 3483 89
all 3484
imp 3485 89
imp 126 3486
imp 1168 3487
= 435 245
imp 3489 89
all 3490
imp 3491 89
= 3423 3324
imp 3493 89
all 3494
imp 3495 89
imp 113 3496
imp 3492 3497
all 3498
= 3423 153
imp 3500 89
all 3501
imp 3502 89
imp 113 3503
imp 919 3504
all 3505
all 3506
spec 162 51 2311
spec 3507 17 3508
spec 3499 5 3509
spec 3488 5 3510
= 435 361
imp 3512 89
all 3513
imp 3514 89
imp 2141 587
imp 3515 3516
imp 113 587
imp 583 3518
all 3519
spec 130 51 2311
spec 3520 361 3521
spec 3517 17 3522
spec 107 51 2311
mp 3515 3523 3524
mp 637 3525 3384
mp 919 3511 3526
spec 97 5 2311
mp 3482 3527 3528
mp 3427 3478 3529
mp 3281 3530 3361
mp 3427 3456 3531
mp 3409 3421 3532
mp 2249 3533 3394
mp 113 2311 3534
mp 649 2311 2311
mp 583 2311 2311
mp 628 3537 2311
intro 3538
mp 3398 3536 3539
intro 3540
mp 3401 3535 3541
intro 3542
mp 3404 3405 3543
intro 3544
mp 3208 3396 3545
intro 3546
mp 3211 3212 3547
intro 3548
intro 3549
intro 3550
intro 3551
gen 3552
gen 3553
gen 3554
mp 2260 3169 3555
intro 3556
* 117 173
+ 3558 1
= 3559 5
imp 3560 89
all 3561
imp 3562 89
imp 516 3563
all 3564
imp 2251 3565
all 3566
* 17 0
+ 3568 1
= 3569 5
imp 3570 89
all 3571
imp 3572 89
imp 430 3573
all 3574
ind 2251
= 3569 0
imp 3577 89
all 3578
imp 3579 89
* 117 0
+ 3581 1
= 3582 0
imp 3583 89
all 3584
imp 3585 89
= 3582 5
imp 3587 89
all 3588
imp 3589 89
imp 102 3590
imp 3586 3591
* 132 0
+ 3593 1
= 3594 17
imp 3595 89
all 3596
imp 3597 89
= 3594 5
imp 3599 89
all 3600
imp 3601 89
imp 113 3602
imp 3598 3603
all 3604
* 5 0
spec 130 3606 2311
spec 3605 0 3607
spec 3592 1 3608
= 3606 0
= 3568 1
imp 3611 3590
spec 115 3606 2311
spec 3612 0 3613
mul0 5
law 3615
mp 3610 3614 3616
mp 3580 3609 3617
= 2 17
imp 3619 89
all 3620
imp 3621 89
imp 113 102
imp 3622 3623
all 3624
spec 130 0 2311
spec 3625 1 3626
spec 3624 1 3627
spec 102 1 2311
mp 102 3628 3629
= 1 1
spec 115 1 2311
spec 114 1 3632
mp 3631 3633 3101
mp 97 3630 3634
mp 102 3618 3635
intro 3636
gen 3637
mp 3575 3576 3638
imp 743 89
= 174 991
imp 3641 89
all 3642
imp 3643 89
imp 3644 537
all 3645
all 3646
s 246
* 3648 5
s 3649
= 406 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 117
= 17 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
imp 3663 89
imp 3647 3664
imp 3665 89
imp 3666 89
imp 377 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
* 1 132
= 5 3676
imp 3677 89
imp 708 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3675 3683
imp 468 678
all 3685
all 3686
imp 3687 505
imp 3688 89
imp 3689 89
imp 377 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
* 1 245
= 5 3699
imp 3700 89
imp 1600 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3698 3706
all 3707
spec 578 17 2311
spec 3708 5 3709
spec 3684 1 3710
mp 516 3711 2311
* 132 266
+ 3713 1
= 3714 17
imp 3715 89
all 3716
imp 3717 89
+ 886 132
+ 3719 1
= 3720 17
imp 3721 89
all 3722
imp 3723 89
= 3714 3719
imp 3725 89
all 3726
imp 3727 89
* 245 243
+ 3729 1
* 245 132
+ 3731 245
= 3730 3732
imp 3733 89
all 3734
imp 3735 89
+ 3732 1
= 3737 5
imp 3738 89
all 3739
imp 3740 89
= 3730 5
imp 3742 89
all 3743
imp 3744 89
imp 3741 3745
imp 3736 3746
* 382 246
+ 3748 1
= 3749 17
imp 3750 89
all 3751
imp 3752 89
= 3749 5
imp 3754 89
all 3755
imp 3756 89
imp 113 3757
imp 3753 3758
all 3759
+ 924 117
spec 130 3558 2311
spec 3760 3761 3762
spec 3747 5 3763
= 3558 3761
= 3713 1
imp 3766 3745
spec 115 3558 2311
spec 3767 3761 3768
* 17 117
+ 3770 117
= 1 3719
+ 1 132
= 3719 3773
= 721 3676
spec 66 117 2311
spec 3775 17 3776
refl 3761
law 3778
subst 3774 924 3770 3777 3779
subst 3772 3761 3771 3780 3779
+ 51 17
* 117 3782
+ 51 117
* 132 3784
= 3785 1
+ 117 3770
= 133 3773
spec 15 117 2311
spec 3788 3770 3789
+ 3242 924
+ 3252 886
= 3792 1
+ 117 924
+ 132 886
= 3795 133
refl 3794
law 3797
subst 3796 924 3770 3777 3798
+ 1 886
= 3792 3800
spec 53 117 2311
refl 3791
law 3803
subst 3801 3242 117 3802 3804
subst 3793 3794 3787 3799 3805
* 132 435
+ 3252 721
= 3807 3808
* 245 8
+ 3324 835
= 3810 3811
all 3812
spec 74 117 2311
spec 3813 51 3814
spec 3809 17 3815
subst 3786 3791 3787 3806 3816
subst 3786 3787 3771 3790 3817
= 3713 721
= 266 1
+ 17 51
+ 1 117
= 118 3822
spec 15 17 2311
spec 3823 51 3824
+ 117 51
= 1 3826
= 3826 1
+ 17 0
s 3829
+ 117 0
s 3831
= 3832 198
add0 17
law 3834
refl 3830
law 3836
subst 3833 3829 17 3835 3837
addS 17 0
law 3839
subst 3828 3830 173 3838 3840
refl 3821
law 3842
subst 3827 3821 173 3841 3843
subst 3820 3821 3782 3825 3844
refl 3558
law 3846
subst 3819 173 3782 3845 3847
subst 3766 3783 3771 3818 3848
subst 3766 3771 3761 3781 3849
mp 3765 3769 3850
mp 3728 3764 3851
* 5 132
+ 3853 1
= 3854 17
imp 3855 89
all 3856
imp 3857 89
= 3720 3853
imp 3859 89
all 3860
imp 3861 89
* 17 245
= 3737 3863
imp 3864 89
all 3865
imp 3866 89
+ 3863 1
= 3868 5
imp 3869 89
all 3870
imp 3871 89
imp 3872 3741
imp 3867 3873
* 382 245
+ 3875 382
+ 3876 1
= 3877 17
imp 3878 89
all 3879
imp 3880 89
= 3877 5
imp 3882 89
all 3883
imp 3884 89
imp 113 3885
imp 3881 3886
all 3887
spec 130 3761 2311
spec 3888 568 3889
spec 3874 5 3890
+ 5 5
+ 3892 1
= 3893 3853
imp 3894 89
all 3895
imp 3896 89
= 3720 3892
imp 3898 89
all 3899
imp 3900 89
+ 17 17
= 3737 3902
imp 3903 89
all 3904
imp 3905 89
+ 3902 1
= 3907 5
imp 3908 89
all 3909
imp 3910 89
imp 3911 3741
imp 3906 3912
+ 1 1
spec 3888 3914 3889
spec 3913 568 3915
+ 3731 1
= 3917 17
imp 3918 89
all 3919
imp 3920 89
= 3737 18
imp 3922 89
all 3923
imp 3924 89
imp 3235 3925
imp 3921 3926
+ 3875 1
= 3928 117
imp 3929 89
all 3930
imp 3931 89
+ 3875 17
+ 3933 1
= 3934 140
imp 3935 89
all 3936
imp 3937 89
imp 113 3938
imp 3932 3939
all 3940
* 469 382
+ 3942 1
= 3943 117
imp 3944 89
all 3945
imp 3946 89
+ 3942 17
+ 3948 1
= 3949 140
imp 3950 89
all 3951
imp 3952 89
imp 113 3953
imp 3947 3954
all 3955
all 3956
spec 149 924 2311
spec 3957 1 3958
spec 3941 117 3959
spec 3927 1 3960
= 3917 5
imp 3962 89
all 3963
imp 3964 89
imp 708 3965
spec 3966 1 2311
mp 567 3967 2311
mp 3225 3961 3968
= 783 3731
imp 3970 89
all 3971
imp 3972 89
imp 3965 3235
imp 3973 3974
= 1695 17
imp 3976 89
all 3977
imp 3978 89
= 1695 5
imp 3980 89
all 3981
imp 3982 89
imp 113 3983
imp 3979 3984
all 3985
spec 130 117 2311
spec 3986 924 3987
spec 3975 1 3988
= 783 3288
imp 3990 89
all 3991
imp 3992 89
imp 3297 3235
imp 3993 3994
spec 3986 3242 3987
spec 3995 924 3996
= 117 3242
= 132 1
imp 3999 3235
spec 115 117 2311
spec 4000 3242 4001
= 1 3252
refl 3242
law 4004
subst 4003 3242 117 3802 4005
mp 3998 4002 4006
mp 3256 3997 4007
= 3221 886
imp 4009 89
all 4010
imp 4011 89
= 3289 3731
imp 4013 89
all 4014
imp 4015 89
imp 3965 3297
imp 4016 4017
* 382 51
+ 4019 1
= 4020 17
imp 4021 89
all 4022
imp 4023 89
= 4020 5
imp 4025 89
all 4026
imp 4027 89
imp 113 4028
imp 4024 4029
all 4030
spec 130 3242 2311
spec 4031 924 4032
spec 4018 924 4033
= 3289 3324
imp 4035 89
all 4036
imp 4037 89
imp 587 4038
imp 3321 4039
= 1695 382
imp 4041 89
all 4042
imp 4043 89
* 382 5
= 3337 4045
imp 4046 89
all 4047
imp 4048 89
imp 113 4049
imp 4044 4050
all 4051
= 1984 117
imp 4053 89
all 4054
imp 4055 89
* 469 17
+ 4057 1
= 4058 153
imp 4059 89
all 4060
imp 4061 89
imp 113 4062
imp 4056 4063
all 4064
all 4065
spec 162 117 2311
spec 4066 117 4067
spec 4052 51 4068
spec 4040 17 4069
spec 97 117 2311
mp 3311 4070 4071
mp 654 2311 3119
intro 4073
mp 2657 2669 4074
mp 919 4072 4075
mp 3285 4034 4076
= 924 924
= 886 1
imp 4079 3965
spec 115 924 2311
spec 4080 924 4081
refl 924
law 4083
mp 4078 4082 4084
mp 4012 4077 4085
mp 3285 4008 4086
mp 3220 3989 4087
mp 3225 4088 3968
mp 1332 3969 4089
mp 3901 3916 4090
* 5 361
+ 4092 1
= 4093 3853
imp 4094 89
all 4095
imp 4096 89
= 3893 4092
imp 4098 89
all 4099
imp 4100 89
* 17 361
= 3907 4102
imp 4103 89
all 4104
imp 4105 89
+ 4102 1
= 4107 5
imp 4108 89
all 4109
imp 4110 89
imp 4111 3911
imp 4106 4112
+ 117 117
+ 4114 1
= 4115 17
imp 4116 89
all 4117
imp 4118 89
= 4115 5
imp 4120 89
all 4121
imp 4122 89
imp 113 4123
imp 4119 4124
all 4125
* 1 361
spec 130 3914 2311
spec 4126 4127 4128
spec 4113 568 4129
= 3914 4127
= 3892 1
imp 4132 3911
spec 115 3914 2311
spec 4133 4127 4134
= 1 4092
= 4092 1
+ 51 51
* 1 4138
* 5 4138
= 4140 1
+ 52 52
+ 3105 3105
= 4143 1
+ 1 52
+ 5 3105
= 4146 8
spec 53 1 2311
refl 4145
law 4149
subst 4147 52 1 4148 4150
+ 1 3105
= 4143 4152
refl 4142
law 4154
subst 4153 52 1 4148 4155
subst 4144 4145 3914 4151 4156
* 5 435
+ 3105 59
= 4158 4159
spec 74 1 2311
spec 73 51 4161
spec 4160 51 4162
subst 4141 4142 3914 4157 4163
= 4092 59
= 1 4138
= 4138 1
+ 51 0
s 4168
= 4169 198
add0 51
law 4171
refl 4169
law 4173
subst 4170 4168 51 4172 4174
addS 51 0
law 4176
subst 4167 4169 361 4175 4177
refl 4138
law 4179
subst 4166 4138 361 4178 4180
refl 4127
law 4182
subst 4165 361 4138 4181 4183
subst 4137 4139 3914 4164 4184
subst 4136 4127 3914 4185 4183
mp 4131 4135 4186
mp 4101 4130 4187
= 3854 3853
imp 4189 89
all 4190
imp 4191 89
= 4107 3863
imp 4193 89
all 4194
imp 4195 89
imp 3872 4111
imp 4196 4197
* 117 361
+ 4199 1
= 4200 17
imp 4201 89
all 4202
imp 4203 89
= 4200 5
imp 4205 89
all 4206
imp 4207 89
imp 113 4208
imp 4204 4209
all 4210
spec 130 4127 2311
spec 4211 568 4212
spec 4198 568 4213
= 4107 69
imp 4215 89
all 4216
imp 4217 89
imp 2141 4218
imp 3482 4219
= 925 153
imp 4221 89
all 4222
imp 4223 89
imp 113 4224
imp 3307 4225
all 4226
spec 162 1 2311
spec 161 1 4228
spec 4227 361 4229
spec 4220 117 4230
spec 97 1 2311
mp 97 4231 4232
= 51 117
imp 4234 89
imp 3375 2141
imp 587 4236
spec 215 51 2311
spec 4237 117 4238
= 0 117
imp 4240 89
= 2 132
imp 4242 89
all 4243
imp 4244 89
spec 2665 117 2666
spec 102 117 2311
mp 4245 4246 4247
subst 196 0 117 2311 3118
mp 789 2311 4249
intro 4250
mp 4241 4248 4251
mp 1168 4239 4252
= 117 51
refl 51
law 4255
subst 431 51 117 2311 4256
mp 4254 2311 4257
intro 4258
mp 4235 4253 4259
mp 719 4233 4260
mp 4097 4214 4261
= 568 568
= 3853 1
imp 4264 3872
spec 115 568 2311
spec 4265 568 4266
refl 568
law 4268
mp 4263 4267 4269
mp 4192 4262 4270
mp 4097 4188 4271
mp 3897 4091 4272
mp 3862 3891 4273
= 568 5
spec 4265 5 4266
refl 5
law 4277
subst 1809 5 568 2311 4278
mp 4275 4276 4279
mp 3858 4274 4280
mp 3724 3852 4281
intro 4282
mp 569 2311 2311
intro 4284
intro 4285
mp 571 2311 4286
intro 4287
dne 4288
mp 569 4283 4289
intro 4290
mp 567 2311 2311
intro 4292
intro 4293
mp 571 2311 4294
intro 4295
dne 4296
mp 567 4291 4297
intro 4298
mp 572 4299 2311
mp 3718 2311 4300
intro 4301
gen 4302
mp 574 3712 4303
intro 4304
dne 4305
mp 3563 2311 4306
intro 4307
* 132 6
+ 4309 1
= 4310 17
imp 4311 89
all 4312
imp 4313 89
subst 1809 5 0 2311 4278
= 3103 1
= 3242 1
imp 4317 3261
spec 115 3103 2311
spec 4318 1 4319
imp 2214 485
all 4321
all 4322
= 2092 2219
imp 4324 89
all 4325
imp 4326 89
+ 2224 245
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
imp 4335 89
imp 4323 4336
imp 4337 89
imp 4338 89
imp 377 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4323 2233
imp 4348 89
imp 4349 89
imp 377 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 2214 537
all 4359
all 4360
= 244 2219
imp 4362 89
all 4363
imp 4364 89
+ 2224 132
= 17 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4365 4371
imp 4372 89
imp 4373 89
imp 4361 4374
imp 4375 89
imp 4376 89
imp 377 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4361 2233
imp 4386 89
imp 4387 89
imp 377 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 109
imp 4385 4397
imp 2214 678
all 4399
all 4400
imp 4401 4374
imp 4402 89
imp 4403 89
imp 377 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4401 2233
imp 4413 89
imp 4414 89
imp 377 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 109
imp 4412 4424
all 4425
imp 1600 109
imp 2066 4427
all 4428
all 4429
spec 781 17 2311
spec 4430 51 4431
spec 4426 1 4432
spec 4398 17 4433
= 198 51
subst 4435 0 5 4315 4256
subst 3196 6 51 4436 2311
mp 4358 4434 4437
spec 2244 17 2311
mp 4347 4438 4439
subst 2142 1 17 4440 3101
subst 4317 17 1 4441 3272
mp 4316 4320 4442
subst 4314 0 5 4315 4443
mp 3563 2311 4444
intro 4445
mp 3640 4308 4446
intro 4447
dne 4448
mp 3563 2311 4449
intro 4450
* 5 266
+ 4452 1
= 4453 17
imp 4454 89
all 4455
imp 4456 89
subst 643 17 0 2311 3387
* 0 173
+ 4459 1
= 4460 0
imp 4461 89
all 4462
imp 4463 89
* 0 266
+ 4465 1
= 4466 0
imp 4467 89
all 4468
imp 4469 89
= 4466 5
imp 4471 89
all 4472
imp 4473 89
imp 102 4474
imp 4470 4475
* 0 243
+ 4477 1
= 4478 17
imp 4479 89
all 4480
imp 4481 89
= 4478 5
imp 4483 89
all 4484
imp 4485 89
imp 113 4486
imp 4482 4487
all 4488
* 0 6
spec 130 4490 2311
spec 4489 0 4491
spec 4476 1 4492
= 4490 0
= 4459 1
imp 4495 4474
spec 115 4490 2311
spec 4496 0 4497
+ 51 5
* 0 4499
spec 49 4499 2311
= 4459 48
= 173 1
+ 5 51
= 25 42
spec 15 5 2311
spec 4505 51 4506
= 1 3821
= 3821 1
+ 5 0
s 4510
= 3830 198
add0 5
law 4513
refl 4511
law 4515
subst 4512 4510 5 4514 4516
addS 5 0
law 4518
subst 4509 4511 6 4517 4519
refl 4504
law 4521
subst 4508 4504 6 4520 4522
subst 4503 4504 4499 4507 4523
refl 4490
law 4525
subst 4502 6 4499 4524 4526
subst 4495 4500 0 4501 4527
mp 4494 4498 4528
mp 4464 4493 4529
mp 102 4530 3635
subst 4457 0 17 4458 4531
mp 3563 2311 4532
intro 4533
mp 1576 4451 4534
intro 4535
dne 4536
intro 4537
gen 4538
intro 4539
gen 4540
mp 3567 3639 4541
intro 4542
gen 4543
mp 2254 3557 4544
intro 4545
imp 2214 402
all 4547
all 4548
imp 4549 2233
imp 4550 89
imp 4551 89
imp 377 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
spec 56 1 2311
* 117 132
s 4562
+ 4563 1
= 4564 2219
imp 4565 89
all 4566
imp 4567 89
+ 2224 4562
= 17 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4568 4574
imp 4575 89
imp 4576 89
imp 4549 4577
imp 4578 89
imp 4579 89
imp 377 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 430 4588
spec 1463 1 2311
spec 1462 0 4590
spec 4589 51 4591
spec 1102 1 2311
mp 1102 4592 4593
subst 4560 55 1 4561 4594
gen 4595
mp 2245 4546 4596
intro 4597
imp 2073 89
all 4599
imp 4600 89
imp 587 4601
spec 2200 5 2311
spec 4602 1 4603
spec 2665 1 2666
mp 102 4605 3629
subst 196 0 1 2311 3118
mp 196 2311 4607
intro 4608
mp 2663 4606 4609
mp 587 4604 4610
imp 949 89
all 4612
imp 4613 89
imp 789 196
imp 901 89
all 4616
imp 4617 89
imp 1168 4618
imp 4619 89
imp 4615 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
spec 4623 5 2311
= 3221 245
imp 4627 89
imp 895 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 1168 4633
imp 4634 89
imp 790 4635
imp 4636 89
imp 929 4637
= 7 382
imp 4639 89
all 4640
imp 4641 89
= 3323 382
imp 4643 89
imp 4642 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 3492 4649
imp 4650 89
imp 1762 4651
imp 4652 89
imp 901 4653
all 4654
= 925 469
imp 4656 89
imp 923 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 919 4662
imp 4663 89
imp 915 4664
imp 4665 89
imp 2348 4666
all 4667
all 4668
spec 968 117 2311
spec 4669 17 4670
spec 4655 5 4671
spec 4638 1 4672
mp 964 4673 2311
mp 936 4626 4674
intro 4675
mp 4625 2311 4676
intro 4677
gen 4678
mp 2194 2311 4679
intro 4680
dne 4681
mp 4614 2311 4682
intro 4683
gen 4684
mp 2197 4611 4685
intro 4686
dne 4687
mp 2208 2311 4688
intro 4689
imp 196 1664
+ 3606 1
= 4692 17
imp 4693 89
imp 239 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 587 4699
imp 4700 89
imp 4691 4701
imp 4702 89
spec 2206 0 2311
intro 3118
mp 4691 2311 4705
imp 587 2663
spec 194 0 2311
spec 4707 1 4708
mp 587 4709 2311
subst 2142 1 0 2311 3101
mp 2662 4710 4711
intro 4712
dne 4713
intro 4714
mp 4700 4706 4715
intro 4716
mp 4703 4704 4717
intro 4718
mp 2208 2311 4719
intro 4720
mp 197 4690 4721
intro 4722
dne 4723
gen 4724
gen 4725
mp 2210 4598 4726
intro 4727
spec 880 1 2311
mp 587 4729 2311
imp 945 89
all 4731
imp 4732 89
imp 1059 89
all 4734
imp 4735 89
subst 1809 5 198 2311 4278
= 7 173
imp 4738 89
all 4739
imp 4740 89
* 173 1
+ 4742 5
= 4743 132
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
imp 4750 89
all 4751
spec 451 1 2311
spec 450 17 4753
= 7 243
imp 4755 89
all 4756
imp 4757 89
+ 2093 1
= 4759 245
imp 4760 89
imp 4758 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
= 7 246
imp 4770 89
all 4771
imp 4772 89
+ 251 1
= 4774 382
imp 4775 89
imp 4773 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
spec 4782 1 2311
imp 270 4745
imp 4786 89
spec 4764 5 2311
mp 270 2311 2311
mp 4744 4789 2311
intro 4790
mp 4787 4788 4791
intro 4792
mp 4766 4785 4793
intro 4794
mp 4784 2311 4795
intro 4796
gen 4797
mp 4746 2311 4798
intro 4799
dne 4800
intro 4801
mp 4747 2311 2311
intro 4803
intro 4804
mp 4749 2311 4805
intro 4806
dne 4807
mp 4747 4802 4808
intro 4809
mp 4741 2311 2311
intro 4811
intro 4812
mp 4749 2311 4813
intro 4814
dne 4815
mp 4741 4810 4816
intro 4817
mp 4750 4818 2311
mp 4769 2311 4819
intro 4820
gen 4821
mp 4752 4754 4822
intro 4823
dne 4824
subst 4736 198 5 4737 4825
mp 4733 2311 4826
intro 4827
gen 4828
mp 201 4730 4829
intro 4830
dne 4831
intro 4832
gen 4833
gen 4834
mp 2201 4728 4835
intro 4836
imp 2148 89
= 25 51
imp 4839 89
all 4840
imp 4841 89
imp 4842 1664
imp 654 1664
imp 381 485
all 4845
all 4846
imp 4847 419
imp 4848 89
imp 4849 89
imp 377 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 1624
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 1473 89
imp 1576 4864
imp 1869 4865
imp 4866 89
imp 4863 4867
imp 4868 89
imp 4869 89
imp 4844 4870
imp 4871 89
imp 4872 89
imp 4843 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 2148 4878
imp 4838 1664
imp 4880 89
imp 4879 4881
imp 4882 89
spec 2188 0 2311
dne 2427
intro 4885
mp 4879 2311 4886
mp 4880 4887 4705
intro 4888
mp 4883 4884 4889
intro 4890
mp 2190 2311 4891
intro 4892
imp 1924 89
all 4894
spec 2186 1 2311
spec 2185 5 4896
imp 865 710
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 729
imp 4903 89
imp 4904 89
imp 1762 4905
imp 4906 89
imp 4907 89
imp 1623 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 649 4913
imp 742 196
imp 4915 89
imp 4914 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
spec 4919 1 2311
intro 2311
mp 1925 2311 4923
mp 1902 2311 2311
intro 4925
dne 4926
intro 4927
mp 1927 4924 4928
intro 4929
mp 1930 4922 4930
intro 4931
mp 4921 2311 4932
intro 4933
gen 4934
mp 4895 4897 4935
intro 4936
dne 4937
mp 2190 2311 4938
intro 4939
mp 4838 4893 4940
intro 4941
dne 4942
gen 4943
gen 4944
mp 2192 4837 4945
intro 4946
imp 1889 89
all 4948
imp 4949 89
spec 2186 5 2311
spec 4950 1 4951
imp 1600 1905
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 834 1031
imp 833 4958
imp 4959 89
imp 4957 4960
imp 4961 89
imp 4962 89
imp 1903 4963
imp 4964 89
imp 4965 89
imp 1870 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 1808 89
all 4975
imp 4976 89
imp 821 1905
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 4960
imp 4983 89
imp 4984 89
imp 790 4985
imp 4986 89
imp 4987 89
imp 788 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
spec 4975 5 2311
spec 4991 1 2311
mp 1640 4995 2311
intro 4996
mp 4993 4994 4997
intro 4998
mp 4977 2311 4999
intro 5000
gen 5001
mp 2181 2311 5002
intro 5003
dne 5004
mp 4974 2311 5005
intro 5006
gen 5007
mp 2184 4952 5008
intro 5009
dne 5010
gen 5011
gen 5012
mp 2187 4947 5013
intro 5014
imp 239 4950
all 5016
all 5017
= 7 6
imp 5019 89
all 5020
imp 5021 89
imp 4741 4950
imp 1776 1624
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 1576 1786
imp 1743 5029
imp 5030 89
imp 5028 5031
imp 5032 89
imp 5033 89
imp 915 5034
imp 5035 89
imp 5036 89
imp 1761 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 239 5045
all 5046
spec 5047 198 2311
spec 5023 1 5048
spec 97 198 2311
mp 5022 5049 5050
gen 5051
intro 5052
all 5023
imp 5017 5054
all 5055
= 7 0
imp 5057 89
all 5058
imp 5059 89
imp 5060 2185
all 5061
ind 5017
spec 186 1 2311
imp 102 191
imp 381 5065
= 406 17
imp 5067 89
all 5068
imp 5069 89
= 406 5
imp 5071 89
all 5072
imp 5073 89
imp 113 5074
imp 5070 5075
all 5076
spec 130 198 2311
spec 5077 0 5078
spec 5066 1 5079
mp 5060 5080 2311
mp 102 5081 3629
mp 185 5064 5082
intro 5083
dne 5084
intro 5085
gen 5086
mp 5062 5063 5087
imp 1662 89
imp 653 1664
imp 743 1664
= 64 17
imp 5092 89
imp 2711 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 3640 726
imp 719 5099
imp 5100 89
imp 5098 5101
imp 5102 89
imp 5103 89
imp 5091 5104
imp 5105 89
imp 5106 89
imp 5090 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
spec 4948 0 2311
imp 1662 1664
imp 2673 419
imp 5115 89
imp 5116 89
imp 377 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
= 64 5
imp 5126 89
imp 5125 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 197 1674
imp 637 5133
imp 5134 89
imp 5132 5135
imp 5136 89
imp 5137 89
imp 4691 5138
imp 5139 89
imp 5140 89
imp 5114 5141
imp 5142 89
spec 5110 1 2311
mp 5114 2311 4705
imp 4847 1091
imp 5146 89
imp 5147 89
imp 377 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 56 89
imp 5156 5157
imp 5158 89
spec 5130 51 2311
spec 1102 17 2311
mp 5156 2311 5161
mp 56 5162 4561
intro 5163
mp 5159 5160 5164
intro 5165
mp 5132 2311 5166
intro 4923
mp 5134 5167 5168
intro 5169
mp 5137 4706 5170
intro 5171
mp 5140 5145 5172
intro 5173
mp 5143 5144 5174
intro 5175
mp 5112 5113 5176
intro 5177
mp 4950 2311 5178
intro 5179
imp 1776 1905
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 834 1786
imp 1743 5186
imp 5187 89
imp 5185 5188
imp 5189 89
imp 5190 89
imp 1903 5191
imp 5192 89
imp 5193 89
imp 1761 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 1988 743
imp 520 2006
all 5204
all 5205
imp 5206 556
imp 5207 89
imp 5208 89
imp 377 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 1624
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 1576 2035
imp 2029 5223
imp 5224 89
imp 5222 5225
imp 5226 89
imp 5227 89
imp 915 5228
imp 5229 89
imp 5230 89
imp 5203 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 959 5239
spec 5240 1 2311
+ 364 1
= 5242 17
imp 5243 89
all 5244
imp 5245 89
= 7 364
imp 5247 89
all 5248
imp 5249 89
s 3422
= 174 5251
imp 5252 89
all 5253
imp 5254 89
+ 5251 1
= 5256 5
imp 5257 89
all 5258
imp 5259 89
imp 5260 191
imp 5255 5261
s 55
spec 5077 5263 5078
spec 5262 5 5264
= 198 5263
= 6 1
imp 5267 191
spec 115 198 2311
spec 5268 5263 5269
= 1 364
= 364 1
+ 1 51
spec 15 1 2311
spec 14 51 5274
= 1 4504
= 4504 1
+ 1 0
s 5278
= 4511 198
add0 1
law 5281
refl 5279
law 5283
subst 5280 5278 1 5282 5284
addS 1 0
law 5286
subst 5277 5279 198 5285 5287
refl 5273
law 5289
subst 5276 5273 198 5288 5290
= 364 198
refl 5263
law 5293
subst 5292 55 1 4561 5294
subst 5272 198 5273 5291 5295
subst 5272 5273 435 5275 5296
subst 5271 5263 435 5297 5294
subst 5267 5273 435 5275 5291
subst 5267 435 5263 5298 5299
mp 5266 5270 5300
mp 5250 5265 5301
= 897 17
imp 5303 89
all 5304
imp 5305 89
= 5242 896
imp 5307 89
all 5308
imp 5309 89
= 5256 3322
imp 5311 89
all 5312
imp 5313 89
imp 3369 5260
imp 5314 5315
s 3432
+ 5317 1
= 5318 17
imp 5319 89
all 5320
imp 5321 89
= 5318 5
imp 5323 89
all 5324
imp 5325 89
imp 113 5326
imp 5322 5327
all 5328
spec 130 5263 2311
spec 5329 1104 5330
spec 5316 5 5331
= 5256 3324
imp 5333 89
all 5334
imp 5335 89
imp 113 5336
imp 583 5337
imp 833 5338
= 5256 4045
imp 5340 89
all 5341
imp 5342 89
imp 113 5343
imp 583 5344
imp 1743 5345
all 5346
= 5256 153
imp 5348 89
all 5349
imp 5350 89
imp 113 5351
imp 583 5352
imp 637 5353
all 5354
all 5355
spec 2178 51 2311
spec 5356 117 5357
spec 5347 1 5358
spec 5339 1 5359
imp 653 89
imp 3235 89
imp 5362 895
spec 241 117 2311
spec 5363 51 5364
mp 5361 5365 2311
mp 719 5360 5366
= 721 0
mul0 117
law 5369
subst 5368 0 1 4711 5370
= 1 896
refl 1104
law 5373
subst 5372 1104 5 2311 5374
subst 903 1104 0 5371 5375
mp 743 2311 5376
intro 5377
mp 196 5378 4607
intro 5379
mp 2663 4606 5380
mp 587 5367 5381
mp 97 5382 4232
mp 5310 5332 5383
= 896 1
imp 5385 3369
spec 115 1104 2311
spec 5386 5 5387
mp 1474 5388 2311
mp 5306 5384 5389
mp 5246 5302 5390
mp 239 5241 5391
imp 5217 710
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 2038
imp 5398 89
imp 5399 89
imp 1762 5400
imp 5401 89
imp 5402 89
imp 5203 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 2947 743
imp 982 743
imp 520 2967
all 5414
all 5415
imp 5416 556
imp 5417 89
imp 5418 89
imp 377 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 1020
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 1026 2999
imp 2992 5433
imp 5434 89
imp 5432 5435
imp 5436 89
imp 5437 89
imp 5413 5438
imp 5439 89
imp 5440 89
imp 5412 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
+ 662 1
= 5450 51
imp 5451 89
all 5452
imp 5453 89
imp 5454 743
imp 2318 743
v n14
* 5 5457
s 5458
+ 5459 1
= 5460 388
imp 5461 89
all 5462
imp 5463 89
+ 393 5458
= 132 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5464 5470
imp 5471 89
imp 312 5472
imp 520 5473
all 5474
all 5475
imp 5476 556
imp 5477 89
imp 5478 89
imp 377 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 2321
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
= 362 662
imp 5493 89
all 5494
imp 5495 89
* 662 1
= 5497 5
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 2327 5502
imp 5496 5503
imp 5504 89
imp 5492 5505
imp 5506 89
imp 5507 89
imp 5456 5508
imp 5509 89
imp 5510 89
imp 5455 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
= 266 0
imp 2947 5520
imp 982 5520
= 174 2552
imp 5523 89
all 5524
imp 5525 89
imp 5526 2967
all 5527
all 5528
s 991
* 5530 5
s 5531
= 406 5532
imp 5533 89
all 5534
imp 5535 89
* 1 5532
+ 5537 117
= 17 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5536 5543
imp 5544 89
imp 5545 89
imp 5529 5546
imp 5547 89
imp 5548 89
imp 377 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 1020
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 5435
imp 5563 89
imp 5564 89
imp 5522 5565
imp 5566 89
imp 5567 89
imp 5521 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
spec 5517 173 2311
= 173 0
imp 1988 5575
imp 656 5575
= 174 2497
imp 5578 89
all 5579
imp 5580 89
imp 5581 2006
all 5582
all 5583
s 464
* 5585 5
s 5586
= 406 5587
imp 5588 89
all 5589
imp 5590 89
* 1 5587
+ 5592 117
= 17 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
imp 5600 89
imp 5584 5601
imp 5602 89
imp 5603 89
imp 377 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
= 822 245
imp 5613 89
imp 5612 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
= 2030 17
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 720 5624
imp 2029 5625
imp 5626 89
imp 5619 5627
imp 5628 89
imp 5629 89
imp 5577 5630
imp 5631 89
imp 5632 89
imp 5576 5633
imp 5634 89
spec 5571 5 2311
mp 1988 2311 2311
intro 5637
dne 5638
intro 5639
mp 5576 2311 5640
mp 656 2311 2311
intro 5642
dne 5643
intro 5644
mp 5577 2311 5645
imp 3644 1718
all 5647
all 5648
* 117 662
s 5650
+ 5651 1
= 5652 3650
imp 5653 89
all 5654
imp 5655 89
+ 3655 5650
= 17 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5656 5662
imp 5663 89
imp 5664 89
imp 5649 5665
imp 5666 89
imp 5667 89
imp 377 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
* 1 382
* 5677 5
= 5678 132
imp 5679 89
imp 5676 5680
imp 5681 89
spec 5617 5677 2311
imp 661 2006
all 5684
all 5685
imp 5686 697
imp 5687 89
imp 5688 89
imp 377 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
* 117 791
s 5698
+ 5699 1
= 5700 5587
imp 5701 89
all 5702
imp 5703 89
+ 5592 5698
= 17 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5704 5710
imp 5711 89
imp 5712 89
imp 5584 5713
imp 5714 89
imp 5715 89
imp 377 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5697 5724
imp 599 2967
all 5726
all 5727
imp 5728 617
imp 5729 89
imp 5730 89
imp 377 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 468 2967
all 5740
all 5741
* 117 1702
s 5743
+ 5744 1
= 5745 491
imp 5746 89
all 5747
imp 5748 89
+ 496 5743
= 17 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5749 5755
imp 5756 89
imp 5757 89
imp 5742 5758
imp 5759 89
imp 5760 89
imp 377 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5739 5769
all 5770
spec 1463 382 2311
spec 5771 17 5772
spec 5725 1 5773
mp 1776 5774 2311
mp 5676 2311 5775
* 470 17
= 5777 1
* 382 64
* 5 17
* 469 5780
= 5781 1
* 382 117
= 5781 2030
refl 5779
law 5785
subst 5784 64 117 2311 5786
subst 5782 5783 132 2311 5787
* 1 383
= 1 5781
* 1 4045
* 5 4057
= 5792 59
* 1 469
= 2030 5794
spec 66 382 2311
spec 5795 5 5796
refl 5791
law 5798
subst 5793 4045 383 5797 5799
* 470 1
* 5 2030
= 5801 5802
spec 86 1 2311
spec 85 382 5804
spec 5803 5 5805
* 1744 5
* 469 5
* 5808 17
= 5809 822
spec 5795 1 5796
refl 5807
law 5812
subst 5810 1744 5677 5811 5813
= 1 5809
* 5808 1
* 469 59
= 5816 5817
* 521 5
* 5819 1
* 521 59
= 5820 5821
all 5822
spec 86 382 2311
spec 5823 1 5824
spec 5818 5 5825
subst 5815 5807 5779 5826 5813
subst 5782 5807 5678 5814 5827
subst 5782 5678 5791 5806 5828
subst 5782 5791 5789 5800 5829
subst 5790 5779 5789 5830 5786
subst 5778 5791 5789 5800 5806
subst 5778 5789 5779 5831 5832
subst 5778 5779 132 5788 5833
mp 5679 5776 5834
intro 5835
mp 5682 5683 5836
intro 5837
mp 5619 2311 5838
mp 2029 2311 2311
= 245 1
= 2030 0
refl 117
law 5843
subst 974 117 0 2311 5844
mul0 382
law 5846
subst 5842 0 117 5845 5847
* 469 132
= 1 5849
refl 5783
law 5851
subst 5850 5783 132 2311 5852
subst 5841 5783 0 5848 5853
mp 656 2311 5854
intro 5855
mp 834 5840 5856
intro 5857
intro 5858
mp 5626 5839 5859
intro 5860
mp 5629 5646 5861
intro 5862
mp 5632 5641 5863
intro 5864
mp 5635 5636 5865
intro 5866
mp 5573 5574 5867
intro 5868
intro 5869
mp 866 2311 2311
intro 5871
intro 5872
mp 5024 2311 5873
intro 5874
dne 5875
mp 866 5870 5876
intro 5877
mp 1776 2311 2311
intro 5879
intro 5880
mp 5024 2311 5881
intro 5882
dne 5883
mp 1776 5878 5884
intro 5885
mp 5025 5886 2311
mp 5519 2311 5887
intro 5888
gen 5889
mp 5027 2311 5890
intro 5891
dne 5892
intro 5893
mp 5030 2311 2311
intro 5895
intro 5896
mp 5032 2311 5897
intro 5898
dne 5899
mp 5030 5894 5900
intro 5901
mp 5028 2311 2311
intro 5903
intro 5904
mp 5032 2311 5905
intro 5906
dne 5907
mp 5028 5902 5908
intro 5909
mp 5033 2311 2311
intro 5911
intro 5912
mp 5035 2311 5913
intro 5914
dne 5915
mp 5033 5910 5916
intro 5917
mp 915 2311 2311
intro 5919
intro 5920
mp 5035 2311 5921
intro 5922
dne 5923
mp 915 5918 5924
intro 5925
mp 5036 2311 2311
intro 5927
intro 5928
mp 5038 2311 5929
intro 5930
dne 5931
mp 5036 5926 5932
intro 5933
mp 1761 2311 2311
intro 5935
intro 5936
mp 5038 2311 5937
intro 5938
dne 5939
mp 1761 5934 5940
intro 5941
mp 5039 5942 2311
mp 5449 2311 5943
intro 5944
gen 5945
mp 5041 2311 5946
intro 5947
dne 5948
mp 5411 2311 5949
intro 5950
gen 5951
mp 5044 5392 5952
intro 5953
dne 5954
mp 5202 2311 5955
intro 5956
gen 5957
mp 1476 2311 5958
intro 5959
dne 5960
mp 4950 2311 5961
intro 5962
mp 1674 5180 5963
intro 5964
dne 5965
mp 4950 2311 5966
intro 5967
mp 196 2311 2311
intro 5969
dne 5970
intro 5971
intro 5972
mp 5134 5167 5973
intro 5974
mp 5137 4706 5975
intro 5976
mp 5140 5145 5977
intro 5978
mp 5143 5144 5979
intro 5980
mp 5112 5113 5981
intro 5982
mp 4950 2311 5983
intro 5984
mp 197 5968 5985
intro 5986
dne 5987
mp 4950 2311 5988
intro 5989
= 362 51
imp 5991 89
all 5992
imp 5993 89
spec 186 51 2311
imp 1332 2141
imp 719 5996
imp 113 2141
imp 1869 5998
all 5999
spec 130 361 2311
spec 6000 17 6001
spec 5997 51 6002
mp 637 6003 2311
mp 1662 6004 2311
mp 5994 5995 6005
intro 6006
dne 6007
intro 6008
intro 6009
mp 5134 5167 6010
intro 6011
mp 5137 4706 6012
intro 6013
mp 5140 5145 6014
intro 6015
mp 5143 5144 6016
intro 6017
mp 5112 5113 6018
intro 6019
mp 4950 2311 6020
intro 6021
mp 5089 5990 6022
intro 6023
dne 6024
intro 6025
imp 923 5239
spec 6027 1 2311
imp 126 191
imp 1416 6029
spec 5077 5 5078
spec 6030 17 6031
mp 239 6032 2311
= 406 6
imp 6034 89
all 6035
imp 6036 89
imp 6037 126
spec 1118 5 2311
spec 6038 17 6039
mp 270 6040 2311
mp 1179 6033 6041
mp 959 6028 6042
intro 6043
gen 6044
mp 5047 6026 6045
intro 6046
gen 6047
intro 6048
gen 6049
mp 5056 5088 6050
mp 5018 5053 6051
gen 6052
mp 2187 5015 6053
intro 6054
* 243 17
+ 6056 1
= 6057 153
imp 6058 89
all 6059
imp 6060 89
= 2168 6056
imp 6062 89
all 6063
imp 6064 89
* 246 117
= 1507 6066
imp 6067 89
all 6068
imp 6069 89
+ 6066 1
= 6071 5
imp 6072 89
all 6073
imp 6074 89
= 1507 5
imp 6076 89
all 6077
imp 6078 89
imp 6075 6079
imp 6070 6080
* 382 132
s 6082
+ 6083 1
= 6084 17
imp 6085 89
all 6086
imp 6087 89
= 6084 5
imp 6089 89
all 6090
imp 6091 89
imp 113 6092
imp 6088 6093
all 6094
s 153
spec 130 6096 2311
spec 6095 2093 6097
spec 6081 70 6098
+ 151 51
+ 6100 1
= 6101 6056
imp 6102 89
all 6103
imp 6104 89
= 2168 6100
imp 6106 89
all 6107
imp 6108 89
+ 1505 51
= 1507 6110
imp 6111 89
all 6112
imp 6113 89
+ 6110 1
= 6115 5
imp 6116 89
all 6117
imp 6118 89
imp 6119 6079
imp 6114 6120
+ 153 51
spec 6095 6122 6097
spec 6121 2093 6123
= 6096 6122
= 2167 1
imp 6126 6079
spec 115 6096 2311
spec 6127 6122 6128
* 5 117
+ 51 6130
= 1 6100
= 6100 1
+ 6130 51
* 17 132
+ 6135 1
+ 1 6135
= 6136 6137
spec 15 6130 2311
spec 6138 51 6139
= 6100 5273
spec 3775 5 3776
refl 6122
law 6143
subst 6141 153 6130 6142 6144
subst 6133 6134 6131 6140 6145
subst 6132 6122 6131 6146 6144
s 6130
+ 6135 51
= 1 6149
= 6149 1
+ 6130 0
s 6152
+ 6135 0
s 6154
= 6155 198
add0 6130
law 6157
refl 6153
law 6159
subst 6156 6152 6130 6158 6160
addS 6130 0
law 6162
subst 6151 6153 6148 6161 6163
refl 6134
law 6165
subst 6150 6134 6148 6164 6166
= 2167 198
refl 6096
law 6169
subst 6168 153 6130 6142 6170
subst 6126 6148 6134 6167 6171
subst 6126 6134 6131 6140 6172
subst 6126 6131 6122 6147 6173
mp 6125 6129 6174
mp 6109 6124 6175
+ 151 17
+ 6177 1
= 6178 6056
imp 6179 89
all 6180
imp 6181 89
= 6101 6177
imp 6183 89
all 6184
imp 6185 89
+ 1505 117
= 6115 6187
imp 6188 89
all 6189
imp 6190 89
+ 6187 1
= 6192 5
imp 6193 89
all 6194
imp 6195 89
imp 6196 6119
imp 6191 6197
+ 6082 51
+ 6199 1
= 6200 17
imp 6201 89
all 6202
imp 6203 89
= 6200 5
imp 6205 89
all 6206
imp 6207 89
imp 113 6208
imp 6204 6209
all 6210
+ 153 5
spec 130 6122 2311
spec 6211 6212 6213
spec 6198 2093 6214
= 152 151
imp 6216 89
all 6217
imp 6218 89
+ 1505 1
= 6220 1505
imp 6221 89
all 6222
imp 6223 89
+ 1505 5
= 6115 6225
imp 6226 89
all 6227
imp 6228 89
imp 587 6229
imp 6224 6230
+ 6082 1
= 6232 6082
imp 6233 89
all 6234
imp 6235 89
+ 6082 17
+ 6237 1
+ 6082 5
= 6238 6239
imp 6240 89
all 6241
imp 6242 89
imp 113 6243
imp 6236 6244
all 6245
* 469 245
+ 6247 1
= 6248 117
imp 6249 89
all 6250
imp 6251 89
+ 6247 17
+ 6253 1
= 6254 140
imp 6255 89
all 6256
imp 6257 89
imp 113 6258
imp 6252 6259
all 6260
all 6261
spec 149 153 2311
spec 6262 153 6263
spec 6246 51 6264
spec 6231 5 6265
spec 97 153 2311
mp 6219 6266 6267
mp 583 6268 2311
mp 6186 6215 6269
= 6212 2093
= 6177 1
imp 6272 6196
spec 115 6212 2311
spec 6273 2093 6274
+ 5 6130
= 1 6056
= 6056 1
* 3784 5
+ 51 132
* 6280 17
= 6281 1
+ 363 153
+ 3422 151
= 6284 1
+ 5 153
+ 17 151
= 6287 25
refl 6286
law 6289
subst 6288 153 6130 6142 6290
+ 1 151
= 6284 6292
refl 6283
law 6294
subst 6293 363 5 3451 6295
subst 6285 6286 6276 6291 6296
* 6280 1
+ 55 721
= 6298 6299
* 4499 1
+ 55 59
= 6301 6302
all 6303
spec 80 51 2311
spec 6304 117 6305
spec 6300 5 6306
subst 6282 6283 6276 6297 6307
= 6056 822
= 243 1
spec 3788 51 3789
+ 132 51
= 1 6312
= 6312 1
+ 132 0
s 6315
= 6316 198
add0 117
law 6318
refl 3832
law 6320
subst 6317 3831 117 6319 6321
addS 117 0
law 6323
subst 6314 3832 266 6322 6324
refl 3826
law 6326
subst 6313 3826 266 6325 6327
subst 6310 3826 3784 6311 6328
refl 2093
law 6330
subst 6309 266 3784 6329 6331
subst 6278 6279 6276 6308 6332
subst 6277 2093 6276 6333 6331
+ 6130 5
spec 6138 5 6139
= 6177 42
refl 6212
law 6338
subst 6337 153 6130 6142 6339
subst 6272 6335 6276 6336 6340
subst 6272 6276 2093 6334 6341
mp 6271 6275 6342
mp 6182 6270 6343
mp 6105 6176 6344
mp 6065 6099 6345
= 2092 132
imp 6347 89
all 6348
imp 6349 89
= 6071 896
imp 6351 89
all 6352
imp 6353 89
imp 126 6354
imp 6350 6355
= 1948 245
imp 6357 89
all 6358
imp 6359 89
* 464 17
+ 6361 1
= 6362 3324
imp 6363 89
all 6364
imp 6365 89
imp 113 6366
imp 6360 6367
all 6368
= 2366 117
imp 6370 89
all 6371
imp 6372 89
* 991 17
+ 6374 1
= 6375 153
imp 6376 89
all 6377
imp 6378 89
imp 113 6379
imp 6373 6380
all 6381
all 6382
spec 162 266 2311
spec 6383 17 6384
spec 6369 5 6385
spec 6356 1 6386
mp 2166 6387 2311
mp 113 6388 2311
mp 6061 6346 6389
intro 6390
intro 6391
intro 6392
gen 6393
gen 6394
gen 6395
gen 6396
mp 2179 6055 6397
intro 6398
imp 2361 89
imp 2148 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 2830 789
imp 1018 2867
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 2873 1031
imp 833 6412
imp 6413 89
imp 6411 6414
imp 6415 89
imp 6416 89
imp 6406 6417
imp 6418 89
imp 6419 89
imp 981 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 980 6425
imp 6426 1049
imp 6427 89
imp 776 3129
imp 6428 6429
all 6430
all 6431
all 6432
imp 6433 89
imp 2148 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 1732 2321
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 2772
imp 6445 89
imp 6446 89
imp 2319 6447
imp 6448 89
imp 6449 89
imp 1700 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 2630 6455
imp 2785 654
imp 6457 89
imp 6456 6458
imp 6459 89
imp 854 765
imp 6461 89
imp 6462 89
imp 377 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 2356
imp 6460 6472
all 6473
all 6474
all 6475
imp 6476 89
imp 1902 6477
imp 6478 89
spec 6437 5 2311
= 2498 683
imp 6481 89
all 6482
imp 6483 89
+ 688 521
= 17 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6492 89
imp 681 6493
imp 6494 89
imp 6495 89
imp 377 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
= 2553 993
imp 6505 89
all 6506
imp 6507 89
+ 998 662
= 17 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6508 6514
imp 6515 89
imp 6516 89
imp 990 6517
imp 6518 89
imp 6519 89
imp 377 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 1988 656
imp 2830 656
imp 2734 2006
all 6531
all 6532
imp 6533 2753
imp 6534 89
imp 6535 89
imp 377 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 2867
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 2876
imp 6550 89
imp 6551 89
imp 6530 6552
imp 6553 89
imp 6554 89
imp 6529 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 1983 6560
imp 2051 789
imp 6562 89
imp 6561 6563
imp 6564 89
imp 810 2802
imp 6566 89
imp 6567 89
imp 377 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
= 938 469
imp 6577 89
imp 923 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 919 6583
imp 6584 89
imp 937 6585
imp 6586 89
imp 6587 431
imp 6576 6588
imp 6565 6589
imp 6528 6590
s 791
+ 6592 1
= 6593 2739
imp 6594 89
all 6595
imp 6596 89
+ 2744 791
= 17 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
imp 6605 89
imp 2737 6606
imp 6607 89
imp 6608 89
imp 377 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 2947 982
imp 2949 982
imp 2835 2967
all 6620
all 6621
imp 6622 2854
imp 6623 89
imp 6624 89
imp 377 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 2983
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 3002
imp 6639 89
imp 6640 89
imp 6619 6641
imp 6642 89
imp 6643 89
imp 6618 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 2942 6649
imp 3015 656
imp 6651 89
imp 6650 6652
imp 6653 89
imp 1721 2905
imp 6655 89
imp 6656 89
imp 377 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 3133
imp 6654 6666
imp 6617 6667
all 6668
s 1702
+ 6670 1
= 6671 2840
imp 6672 89
all 6673
imp 6674 89
+ 2845 1702
= 17 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6675 6681
imp 6682 89
imp 6683 89
imp 2838 6684
imp 6685 89
imp 6686 89
imp 377 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
= 59 662
imp 6696 89
all 6697
imp 6698 89
= 1 521
imp 642 6700
imp 6699 6701
all 6702
imp 6703 89
imp 2992 6704
imp 6705 89
imp 5454 789
imp 987 5473
all 6708
all 6709
imp 6710 1007
imp 6711 89
imp 6712 89
imp 377 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 3050
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 3056 5502
imp 5496 6727
imp 6728 89
imp 6726 6729
imp 6730 89
imp 6731 89
imp 3048 6732
imp 6733 89
imp 6734 89
imp 6707 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6706 6740
imp 6706 89
imp 6742 654
imp 6743 89
imp 6741 6744
imp 6745 89
imp 5206 765
imp 6747 89
imp 6748 89
imp 377 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 3084 431
imp 6757 6758
imp 6746 6759
imp 6695 6760
all 6761
all 6762
= 174 1990
imp 6764 89
all 6765
imp 6766 89
imp 6767 2967
all 6768
all 6769
* 6592 5
s 6771
= 1948 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 382
= 17 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
imp 6785 89
imp 6770 6786
imp 6787 89
imp 6788 89
imp 377 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
= 59 791
imp 6798 89
all 6799
imp 6800 89
= 1 662
imp 642 6802
imp 6801 6803
all 6804
imp 6805 89
imp 5496 6806
imp 6807 89
+ 791 1
= 6809 51
imp 6810 89
all 6811
imp 6812 89
imp 6813 789
v n15
* 5 6815
s 6816
+ 6817 1
= 6818 388
imp 6819 89
all 6820
imp 6821 89
+ 393 6816
= 132 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 312 6830
imp 987 6831
all 6832
all 6833
imp 6834 1007
imp 6835 89
imp 6836 89
imp 377 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 710
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
= 362 791
imp 6851 89
all 6852
imp 6853 89
* 791 1
= 6855 5
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 720 6860
imp 6854 6861
imp 6862 89
imp 6850 6863
imp 6864 89
imp 6865 89
imp 1701 6866
imp 6867 89
imp 6868 89
imp 6814 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6808 6874
imp 6808 89
imp 6876 654
imp 6877 89
imp 6875 6878
imp 6879 89
imp 5416 765
imp 6881 89
imp 6882 89
imp 377 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 2078
imp 6880 6892
imp 6797 6893
all 6894
all 6895
all 6896
imp 6710 1961
imp 6898 89
imp 6899 89
imp 377 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
= 59 1702
imp 6909 89
all 6910
imp 6911 89
= 1 791
imp 642 6913
imp 6912 6914
all 6915
imp 6916 89
imp 6854 6917
imp 6918 89
+ 1702 1
= 6920 51
imp 6921 89
all 6922
imp 6923 89
imp 6924 789
v n16
* 5 6926
s 6927
+ 6928 1
= 6929 388
imp 6930 89
all 6931
imp 6932 89
+ 393 6927
= 132 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6933 6939
imp 6940 89
imp 312 6941
imp 987 6942
all 6943
all 6944
imp 6945 1007
imp 6946 89
imp 6947 89
imp 377 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 710
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
= 362 1702
imp 6962 89
all 6963
imp 6964 89
* 1702 1
= 6966 5
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 720 6971
imp 6965 6972
imp 6973 89
imp 6961 6974
imp 6975 89
imp 6976 89
imp 1701 6977
imp 6978 89
imp 6979 89
imp 6925 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6919 6985
imp 6919 89
imp 6987 654
imp 6988 89
imp 6986 6989
imp 6990 89
imp 5476 765
imp 6992 89
imp 6993 89
imp 377 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 2078
imp 6991 7003
imp 6908 7004
all 7005
all 7006
all 7007
all 7008
imp 1983 7009
spec 2087 132 2311
spec 7010 117 7011
mp 2630 7012 2311
spec 6897 245 7013
spec 6763 17 7014
spec 6669 5 7015
spec 6591 1 7016
mp 6504 7017 2311
mp 6460 7018 2311
mp 6471 7019 2311
mp 2355 7020 2311
intro 7021
intro 7022
intro 7023
gen 7024
gen 7025
gen 7026
mp 6476 4925 7027
intro 7028
mp 6479 6480 7029
intro 7030
intro 7031
mp 2119 2311 2311
intro 7033
intro 7034
mp 2121 2311 7035
intro 7036
dne 7037
mp 2119 7032 7038
intro 7039
mp 587 2311 2311
intro 7041
intro 7042
mp 2121 2311 7043
intro 7044
dne 7045
mp 587 7040 7046
intro 7047
mp 2122 2311 2311
intro 7049
intro 7050
mp 2124 2311 7051
intro 7052
dne 7053
mp 2122 7048 7054
intro 7055
intro 4926
mp 2124 2311 7057
intro 7058
dne 7059
mp 1902 7056 7060
intro 7061
mp 2125 2311 2311
intro 7063
intro 7064
mp 2127 2311 7065
intro 7066
dne 7067
mp 2125 7062 7068
intro 7069
mp 1130 2311 2311
intro 7071
intro 7072
mp 2127 2311 7073
intro 7074
dne 7075
mp 1130 7070 7076
intro 7077
mp 2128 7078 2311
mp 6439 2311 7079
intro 7080
gen 7081
mp 2130 2311 7082
intro 7083
dne 7084
intro 7085
mp 2131 2311 2311
intro 7087
intro 7088
mp 2133 2311 7089
intro 7090
dne 7091
mp 2131 7086 7092
intro 7093
mp 209 2311 2311
intro 7095
intro 7096
mp 2133 2311 7097
intro 7098
dne 7099
mp 209 7094 7100
intro 7101
mp 2134 7102 2311
mp 6405 2311 7103
intro 7104
gen 7105
mp 2136 2311 7106
intro 7107
dne 7108
intro 7109
gen 7110
mp 2162 6399 7111
intro 7112
= 17 198
imp 7114 89
all 7115
spec 203 5 2311
= 0 5
spec 4707 5 4708
imp 2947 656
imp 982 656
imp 2734 2967
all 7122
all 7123
imp 7124 2753
imp 7125 89
imp 7126 89
imp 377 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 1020
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 5435
imp 7141 89
imp 7142 89
imp 7121 7143
imp 7144 89
imp 7145 89
imp 7120 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 2942 7151
imp 3015 789
imp 7153 89
imp 7152 7154
imp 7155 89
imp 661 1718
all 7157
all 7158
imp 7159 697
imp 7160 89
imp 7161 89
imp 377 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 587
imp 7156 7171
imp 5454 654
imp 2318 654
imp 661 5473
all 7175
all 7176
imp 7177 697
imp 7178 89
imp 7179 89
imp 377 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 2321
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 5505
imp 7194 89
imp 7195 89
imp 7174 7196
imp 7197 89
imp 7198 89
imp 7173 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 6706 7204
imp 6742 743
imp 7206 89
imp 7205 7207
imp 7208 89
imp 599 2006
all 7210
all 7211
imp 7212 617
imp 7213 89
imp 7214 89
imp 377 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 587
imp 7209 7224
all 7225
imp 2830 654
imp 708 2867
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 2873 726
imp 719 7233
imp 7234 89
imp 7232 7235
imp 7236 89
imp 7237 89
imp 7227 7238
imp 7239 89
imp 7240 89
imp 655 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 649 7246
imp 7247 745
imp 7248 89
imp 7249 629
all 7250
all 7251
spec 751 117 2311
spec 7252 245 7253
spec 7226 17 7254
spec 7172 5 7255
mp 2055 7256 2311
mp 2066 7257 2311
mp 583 7119 7258
mp 7118 7259 4315
intro 7260
mp 3640 7117 7261
* 51 198
= 226 7263
= 225 7263
imp 7265 2316
* 117 198
= 7267 226
imp 7268 902
all 7269
spec 234 5 2311
spec 7270 51 7271
spec 7266 1 7272
= 70 55
= 3770 1
= 1 3432
spec 56 17 2311
refl 3422
law 7278
subst 7276 3422 17 7277 7279
= 2366 2739
imp 7281 89
all 7282
imp 7283 89
+ 2744 469
= 17 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7284 7290
imp 7291 89
imp 7292 89
imp 2737 7293
imp 7294 89
imp 7295 89
imp 377 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
= 2092 2739
imp 7305 89
all 7306
imp 7307 89
+ 2744 245
= 17 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
imp 7316 89
imp 2737 7317
imp 7318 89
imp 7319 89
imp 377 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
= 1948 2840
imp 7329 89
all 7330
imp 7331 89
+ 2845 382
= 17 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
imp 7340 89
imp 2838 7341
imp 7342 89
imp 7343 89
imp 377 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 2865 3267
imp 7352 7353
= 244 6772
imp 7355 89
all 7356
imp 7357 89
+ 6777 132
= 17 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
imp 7366 89
imp 6770 7367
imp 7368 89
imp 7369 89
imp 377 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
= 406 6772
imp 7379 89
all 7380
imp 7381 89
+ 6777 117
= 17 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7382 7388
imp 7389 89
imp 7390 89
imp 6770 7391
imp 7392 89
imp 7393 89
imp 377 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 109
imp 7378 7403
all 7404
imp 5487 109
imp 7002 7406
all 7407
all 7408
spec 781 382 2311
spec 7409 245 7410
spec 7405 17 7411
spec 7354 132 7412
imp 1284 2006
all 7414
all 7415
imp 7416 2275
imp 7417 89
imp 7418 89
imp 377 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
= 2498 2840
imp 7428 89
all 7429
imp 7430 89
+ 2845 521
= 17 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7431 7437
imp 7438 89
imp 7439 89
imp 2838 7440
imp 7441 89
imp 7442 89
imp 377 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 6706 5516
imp 6742 196
imp 7453 89
imp 7452 7454
imp 7455 89
imp 7456 1977
imp 7451 7457
imp 6813 743
imp 520 6831
all 7460
all 7461
imp 7462 556
imp 7463 89
imp 7464 89
imp 377 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 1624
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 1576 6860
imp 6854 7479
imp 7480 89
imp 7478 7481
imp 7482 89
imp 7483 89
imp 915 7484
imp 7485 89
imp 7486 89
imp 7459 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 6808 7492
imp 6876 196
imp 7494 89
imp 7493 7495
imp 7496 89
imp 7497 2936
imp 7378 7498
all 7499
imp 6924 743
imp 520 6942
all 7502
all 7503
imp 7504 556
imp 7505 89
imp 7506 89
imp 377 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 1624
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 1576 6971
imp 6965 7521
imp 7522 89
imp 7520 7523
imp 7524 89
imp 7525 89
imp 915 7526
imp 7527 89
imp 7528 89
imp 7501 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 6919 7534
imp 6987 196
imp 7536 89
imp 7535 7537
imp 7538 89
imp 7539 1809
imp 7002 7540
all 7541
all 7542
imp 6706 7543
spec 1946 382 2311
spec 7544 245 7545
mp 2942 7546 2311
spec 7500 132 7547
spec 7458 117 7548
mp 7304 7549 2311
mp 7156 7550 2311
subst 7427 117 245 7551 2311
mp 7328 7413 7552
mp 7304 7553 2311
subst 643 17 132 7554 3387
subst 5841 17 3422 7280 7555
= 925 245
imp 7557 89
imp 923 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 919 7563
imp 7564 89
imp 915 7565
imp 7566 89
imp 7159 2802
imp 7568 89
imp 7569 89
imp 377 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 5454 982
imp 2318 982
imp 2835 5473
all 7581
all 7582
imp 7583 2854
imp 7584 89
imp 7585 89
imp 377 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 2321
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 5505
imp 7600 89
imp 7601 89
imp 7580 7602
imp 7603 89
imp 7604 89
imp 7579 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 6706 7610
imp 6742 656
imp 7612 89
imp 7611 7613
imp 7614 89
imp 2009 1961
imp 7616 89
imp 7617 89
imp 377 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
= 897 382
imp 7627 89
imp 895 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 1168 7633
imp 7634 89
imp 4615 7635
imp 7636 89
= 1104 245
imp 7637 7638
imp 7626 7639
imp 7615 7640
imp 6813 2318
imp 2830 2318
imp 6767 6831
all 7644
all 7645
imp 7646 7391
imp 7647 89
imp 7648 89
imp 377 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 2867
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 2873 6860
imp 6854 7663
imp 7664 89
imp 7662 7665
imp 7666 89
imp 7667 89
imp 7643 7668
imp 7669 89
imp 7670 89
imp 7642 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 6808 7676
imp 6876 982
imp 7678 89
imp 7677 7679
imp 7680 89
= 244 2739
imp 7682 89
all 7683
imp 7684 89
+ 2744 132
= 17 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7685 7691
imp 7692 89
imp 7693 89
imp 7124 7694
imp 7695 89
imp 7696 89
imp 377 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 2928
imp 7681 7706
all 7707
imp 6956 2983
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 2993 6971
imp 6965 7714
imp 7715 89
imp 7713 7716
imp 7717 89
imp 7718 89
imp 2950 7719
imp 7720 89
imp 7721 89
imp 6925 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 6919 7727
imp 7728 6989
imp 7729 89
imp 7002 3042
imp 7730 7731
all 7732
all 7733
spec 3090 382 3091
spec 7734 117 7735
spec 7708 17 7736
spec 7641 5 7737
mp 7156 7738 2311
mp 7578 7739 2311
mp 7567 7740 2311
subst 3355 132 3422 7556 7741
= 1 924
= 1104 568
spec 66 17 2311
spec 7744 5 7745
subst 7743 69 5780 7746 3360
subst 7275 69 3422 7742 7747
subst 7274 17 198 2311 7748
mp 7264 7273 7749
mp 2261 2311 7750
intro 7751
gen 7752
mp 7116 7262 7753
intro 7754
dne 7755
intro 7756
intro 7757
intro 7758
intro 7759
gen 7760
gen 7761
gen 7762
gen 7763
intro 7764
gen 7765
gen 7766
mp 2088 7113 7767
intro 7768
imp 5199 643
imp 2813 7770
imp 5236 974
imp 2916 7772
all 7773
imp 5427 1624
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 1576 2999
imp 2992 7780
imp 7781 89
imp 7779 7782
imp 7783 89
imp 7784 89
imp 915 7785
imp 7786 89
imp 7787 89
imp 5412 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 1809
imp 3030 7794
all 7795
all 7796
imp 833 7797
spec 1895 117 2311
spec 7798 17 7799
mp 719 2311 2311
intro 7801
intro 7802
mp 979 2311 7803
intro 7804
dne 7805
mp 719 7800 7806
spec 7774 5 7807
spec 7771 1 7808
mp 776 7809 2311
imp 2630 5199
imp 2785 196
imp 7812 89
imp 7811 7813
imp 7814 89
imp 7815 5199
imp 2630 7816
imp 2468 2465
imp 1902 7818
all 7819
spec 1934 5 2311
spec 7820 117 7821
spec 7817 1 7822
mp 980 7823 2311
mp 1940 7824 2311
mp 1889 7810 7825
intro 7826
intro 7827
gen 7828
gen 7829
intro 7830
gen 7831
gen 7832
mp 1947 7769 7833
intro 7834
mp 1925 2311 2311
intro 7836
intro 7837
mp 1929 2311 7838
intro 7839
dne 7840
mp 1902 7841 2311
intro 7842
intro 7843
gen 7844
gen 7845
gen 7846
mp 1935 7835 7847
intro 7848
imp 743 654
= 52 17
imp 7851 89
imp 708 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
= 721 51
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 3640 7862
imp 719 7863
imp 7864 89
imp 7857 7865
imp 7866 89
imp 7867 89
imp 7850 7868
imp 7869 89
imp 7870 89
imp 655 7871
imp 7872 89
imp 654 789
imp 1018 1624
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 1878
imp 7880 89
imp 7881 89
imp 7874 7882
imp 7883 89
imp 7884 89
imp 981 7885
imp 7886 89
imp 5408 974
all 7888
imp 7887 7889
imp 5446 1809
all 7891
imp 5196 7892
all 7893
imp 5487 710
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 720 5502
imp 5496 7900
imp 7901 89
imp 7899 7902
imp 7903 89
imp 7904 89
imp 1762 7905
imp 7906 89
imp 7907 89
imp 5455 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 1809
all 7914
imp 5233 7915
all 7916
all 7917
spec 1815 117 2311
spec 7918 5 7919
spec 7894 17 7920
spec 7890 51 7921
imp 196 789
imp 1018 1839
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
= 835 51
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 197 7933
imp 833 7934
imp 7935 89
imp 7928 7936
imp 7937 89
imp 7938 89
imp 7923 7939
imp 7940 89
imp 7941 89
imp 981 7942
imp 7943 89
imp 708 7944
imp 833 7945
imp 1776 1839
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
= 1744 51
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 197 7956
imp 1743 7957
imp 7958 89
imp 7951 7959
imp 7960 89
imp 7961 89
imp 1837 7962
imp 7963 89
imp 7964 89
imp 1761 7965
imp 7966 89
imp 2647 7967
imp 1743 7968
all 7969
spec 1864 117 2311
spec 7970 17 7971
spec 7946 5 7972
mp 719 7973 2311
mp 776 7974 2311
mp 7873 7922 7975
spec 7770 1 7976
mp 1889 7977 2311
intro 7978
intro 7979
gen 7980
gen 7981
intro 7982
gen 7983
gen 7984
mp 1896 7849 7985
intro 7986
mp 1663 2311 6009
imp 567 587
imp 1496 587
all 7990
spec 632 17 2311
mp 637 3525 2311
mp 919 7992 7993
spec 7991 5 7994
spec 7989 1 7995
mp 628 7996 2311
mp 587 4709 7997
mp 2662 7998 4711
intro 7999
mp 196 8000 2311
intro 8001
dne 8002
intro 8003
mp 1837 2311 8004
imp 53 89
imp 628 8006
imp 8007 89
spec 1842 1 2311
mp 628 2311 2311
mp 53 8010 4148
intro 8011
mp 8008 8009 8012
intro 8013
mp 1844 2311 8014
mp 637 3378 2311
mp 3373 8016 3388
intro 8017
spec 1835 17 2311
mp 1848 8019 2311
mp 2316 8018 8020
intro 8021
intro 8022
intro 8023
mp 1851 8015 8024
intro 8025
mp 1854 8005 8026
intro 8027
mp 1857 7988 8028
intro 8029
intro 8030
intro 8031
gen 8032
gen 8033
gen 8034
mp 1865 7987 8035
intro 8036
spec 1829 1 2311
spec 1828 51 8038
mp 1834 8039 2311
spec 92 1 2311
mp 92 8040 8041
intro 8042
gen 8043
mp 1836 8037 8044
intro 8045
imp 1130 903
imp 126 8047
spec 219 5 2311
spec 8048 1 8049
imp 197 126
imp 1477 8051
spec 1819 5 2311
spec 8052 1 8053
mp 1473 8054 2311
mp 197 8055 2311
mp 113 8050 8056
spec 1819 1 2311
spec 1818 5 8058
mp 1134 8059 2311
mp 3640 8060 2311
mp 209 8057 8061
mp 109 2311 8062
intro 8063
subst 109 0 5 4315 2311
intro 8065
= 48 17
imp 8067 89
all 8068
imp 8069 89
spec 1825 5 2311
subst 1216 1 0 2311 2311
mp 8070 8071 8072
mp 743 8066 8073
subst 2142 1 5 8074 3101
mp 109 2311 8075
intro 8076
mp 197 8064 8077
intro 8078
dne 8079
mp 109 2311 8080
intro 8081
subst 903 0 1 4711 2311
intro 8083
spec 1825 1 2311
subst 1134 5 0 2311 2311
mp 1824 8085 8086
mp 196 8084 8087
mp 109 2311 8088
intro 8089
mp 3640 8082 8090
intro 8091
dne 8092
intro 8093
intro 8094
gen 8095
gen 8096
mp 1830 8046 8097
intro 8098
spec 49 1 2311
* 0 5
= 1 8101
refl 48
law 8103
subst 8102 48 5 2311 8104
subst 903 48 0 8100 8105
mp 743 2311 8106
intro 8107
gen 8108
mp 1823 2311 8109
intro 8110
dne 8111
intro 8112
gen 8113
mp 1826 8099 8114
intro 8115
= 938 17
imp 8117 89
all 8118
imp 8119 89
= 118 153
imp 8121 89
all 8122
imp 8123 89
= 133 151
imp 8125 89
all 8126
imp 8127 89
= 152 5
imp 8129 89
all 8130
imp 8131 89
imp 8132 1332
imp 8128 8133
spec 3238 70 3239
spec 8134 5 8135
= 133 896
imp 8137 89
all 8138
imp 8139 89
imp 587 8140
spec 1125 17 2311
spec 8141 1 8142
mp 587 8143 4610
mp 8124 8136 8144
= 153 1
imp 8146 8132
spec 115 70 2311
spec 8147 5 8148
mp 1470 8149 2311
mp 8120 8145 8150
intro 8151
mul0 17
law 8153
= 153 1104
refl 70
law 8156
subst 8155 1 0 2311 8157
subst 8146 3568 0 8154 8158
= 1 153
subst 8160 70 5 2311 8157
subst 903 70 0 8159 8161
mp 743 2311 8162
intro 8163
mp 197 8152 8164
mp 122 2311 8165
intro 8166
gen 8167
mp 1472 2311 8168
intro 8169
dne 8170
intro 8171
intro 8172
gen 8173
gen 8174
mp 1820 8116 8175
intro 8176
= 5 117
imp 1988 654
imp 982 654
= 822 382
imp 8181 89
imp 5697 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 1026 5624
imp 2029 8188
imp 8189 89
imp 8187 8190
imp 8191 89
imp 8192 89
imp 8180 8193
imp 8194 89
imp 8195 89
imp 8179 8196
imp 8197 89
imp 6544 1020
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 1026 2035
imp 2029 8204
imp 8205 89
imp 8203 8206
imp 8207 89
imp 8208 89
imp 7121 8209
imp 8210 89
imp 8211 89
imp 6529 8212
imp 8213 89
= 17 132
imp 8214 8215
imp 8198 8216
= 568 469
imp 8218 89
imp 2981 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
= 2994 117
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 2327 8229
imp 2992 8230
imp 8231 89
imp 8224 8232
imp 8233 89
imp 8234 89
imp 2319 8235
imp 8236 89
imp 8237 89
imp 2948 8238
imp 8239 89
imp 5427 2321
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 2327 2999
imp 2992 8246
imp 8247 89
imp 8245 8248
imp 8249 89
imp 8250 89
imp 5456 8251
imp 8252 89
imp 8253 89
imp 5412 8254
imp 8255 89
imp 8256 902
imp 8240 8257
all 8258
imp 5454 656
imp 2734 5473
all 8261
all 8262
imp 8263 2753
imp 8264 89
imp 8265 89
imp 377 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
= 568 521
imp 8275 89
imp 8274 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
= 5497 117
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 2873 8286
imp 5496 8287
imp 8288 89
imp 8281 8289
imp 8290 89
imp 8291 89
imp 6530 8292
imp 8293 89
imp 8294 89
imp 8260 8295
imp 8296 89
imp 2830 743
imp 5487 2867
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 2873 5502
imp 5496 8304
imp 8305 89
imp 8303 8306
imp 8307 89
imp 8308 89
imp 8298 8309
imp 8310 89
imp 8311 89
imp 5455 8312
imp 8313 89
= 132 5
imp 8314 8315
imp 8297 8316
all 8317
all 8318
= 568 662
imp 8320 89
imp 6845 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
= 6855 117
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 2993 8331
imp 6854 8332
imp 8333 89
imp 8326 8334
imp 8335 89
imp 8336 89
imp 2950 8337
imp 8338 89
imp 8339 89
imp 6814 8340
imp 8341 89
imp 2949 743
imp 7473 2983
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 2993 6860
imp 6854 8349
imp 8350 89
imp 8348 8351
imp 8352 89
imp 8353 89
imp 8343 8354
imp 8355 89
imp 8356 89
imp 7459 8357
imp 8358 89
imp 8359 902
imp 8342 8360
all 8361
all 8362
all 8363
imp 6956 1734
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
= 6966 117
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 720 8374
imp 6965 8375
imp 8376 89
imp 8369 8377
imp 8378 89
imp 8379 89
imp 1701 8380
imp 8381 89
imp 8382 89
imp 6925 8383
imp 8384 89
imp 7515 710
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 6974
imp 8391 89
imp 8392 89
imp 1762 8393
imp 8394 89
imp 8395 89
imp 7501 8396
imp 8397 89
imp 8398 902
imp 8385 8399
all 8400
all 8401
all 8402
all 8403
spec 1804 245 2311
spec 8404 132 8405
spec 8364 5 8406
spec 8319 1 8407
spec 8259 117 8408
spec 8217 17 8409
mp 1797 8410 2311
mp 1760 8411 2311
mp 8178 2311 8412
intro 8413
gen 8414
mp 1807 2311 8415
intro 8416
dne 8417
intro 8418
gen 8419
intro 8420
gen 8421
gen 8422
gen 8423
gen 8424
mp 1816 8177 8425
intro 8426
imp 1699 89
= 25 132
imp 8429 89
all 8430
imp 8431 89
imp 2365 3999
imp 3235 8433
spec 219 117 2311
spec 8434 5 8435
imp 1732 2623
all 8437
imp 8438 1608
imp 1608 8438
imp 8440 89
imp 8439 8441
imp 1776 709
all 8443
imp 5697 1019
all 8445
imp 6544 1976
all 8447
= 783 117
imp 8449 89
all 8450
imp 8451 89
imp 8448 8452
imp 8452 8448
imp 8454 89
imp 8453 8455
imp 8456 89
imp 2035 8457
imp 8446 8458
imp 1026 8459
imp 2029 8460
imp 5427 2320
all 8462
imp 6633 2935
all 8464
imp 8465 3979
imp 3979 8465
imp 8467 89
imp 8466 8468
imp 8469 89
imp 2999 8470
imp 8463 8471
imp 2327 8472
imp 2992 8473
all 8474
imp 5487 866
all 8476
imp 6767 5473
all 8478
all 8479
imp 8480 7391
imp 8481 89
imp 8482 89
imp 377 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 641
all 8492
= 1984 17
imp 8494 89
all 8495
imp 8496 89
imp 8493 8497
imp 8497 8493
imp 8499 89
imp 8498 8500
imp 8501 89
imp 5502 8502
imp 8477 8503
imp 1576 8504
imp 5496 8505
all 8506
all 8507
imp 7473 866
all 8509
imp 6845 641
all 8511
imp 8512 1608
imp 1608 8512
imp 8514 89
imp 8513 8515
imp 8516 89
imp 6860 8517
imp 8510 8518
imp 1576 8519
imp 6854 8520
all 8521
all 8522
all 8523
spec 1621 245 2311
spec 8524 117 8525
spec 8508 132 8526
spec 8475 5 8527
spec 8461 1 8528
= 1984 5
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
= 7 469
imp 8535 89
all 8536
imp 8537 89
imp 8534 8538
spec 241 245 2311
spec 8539 51 8540
mp 8428 8541 2311
mp 1743 8529 8542
mp 720 8543 2311
imp 5697 1020
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 8206
imp 8550 89
imp 8551 89
imp 8180 8552
imp 8553 89
imp 8554 89
imp 8179 8555
imp 8556 89
imp 8557 8446
imp 8256 8463
all 8559
imp 5487 1624
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 1576 5502
imp 5496 8566
imp 8567 89
imp 8565 8568
imp 8569 89
imp 8570 89
imp 915 8571
imp 8572 89
imp 8573 89
imp 5455 8574
imp 8575 89
imp 8576 8477
all 8577
all 8578
spec 1645 245 2311
spec 8579 132 8580
spec 8560 5 8581
spec 8558 1 8582
mp 1797 8583 2311
mp 8444 8544 8584
imp 8557 8205
imp 8256 8247
all 8587
imp 8576 8567
all 8589
all 8590
spec 1650 245 2311
spec 8591 132 8592
spec 8588 5 8593
spec 8586 1 8594
mp 1797 8595 2311
mp 1743 8596 8542
mp 720 8597 2311
mp 1786 8585 8598
mp 8439 2311 2311
intro 8600
intro 8601
mp 8442 8599 8602
intro 8603
dne 8604
imp 8214 8448
imp 5427 2935
all 8607
imp 8256 8608
all 8609
imp 5487 641
all 8611
imp 8576 8612
all 8613
all 8614
spec 1657 245 2311
spec 8615 132 8616
spec 8610 117 8617
spec 8606 17 8618
mp 1760 8619 2311
mp 8438 8605 8620
mp 1608 8436 8621
imp 1776 2623
all 8623
imp 8624 8432
imp 8432 8624
imp 8626 89
imp 8625 8627
imp 1732 1733
all 8629
imp 6544 1019
all 8631
imp 5697 1976
all 8633
= 118 245
imp 8635 89
all 8636
imp 8637 89
imp 8634 8638
imp 8638 8634
imp 8640 89
imp 8639 8641
imp 8642 89
imp 2035 8643
imp 8632 8644
imp 1026 8645
imp 2029 8646
imp 2981 2935
all 8648
imp 8649 1608
imp 1608 8649
imp 8651 89
imp 8650 8652
imp 8653 89
imp 2999 8654
imp 8463 8655
imp 2327 8656
imp 2992 8657
all 8658
imp 8274 641
all 8660
imp 8661 3231
imp 3231 8661
imp 8663 89
imp 8662 8664
imp 8665 89
imp 5502 8666
imp 8477 8667
imp 1576 8668
imp 5496 8669
all 8670
all 8671
spec 8524 5 8525
spec 8672 132 8673
spec 8659 117 8674
spec 8647 17 8675
mp 1743 8676 8542
mp 720 8677 2311
imp 8214 8632
spec 8560 117 8581
spec 8679 17 8680
mp 1760 8681 2311
mp 8630 8678 8682
imp 8214 8205
spec 8588 117 8593
spec 8684 17 8685
mp 1760 8686 2311
mp 1743 8687 8542
mp 720 8688 2311
mp 1749 8683 8689
mp 8625 2311 2311
intro 8691
intro 8692
mp 8628 8690 8693
intro 8694
dne 8695
imp 8557 8634
spec 8610 5 8617
spec 8697 1 8698
mp 1797 8699 2311
mp 8624 8696 8700
mp 8432 8622 8701
mp 902 2311 8702
intro 8703
imp 1776 1667
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 1673 1786
imp 1743 8710
imp 8711 89
imp 8709 8712
imp 8713 89
imp 8714 89
imp 1665 8715
imp 8716 89
imp 8717 89
imp 1761 8718
imp 8719 89
imp 1664 654
imp 5697 1667
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 1673 2035
imp 2029 8727
imp 8728 89
imp 8726 8729
imp 8730 89
imp 8731 89
imp 8721 8732
imp 8733 89
imp 8734 89
imp 8179 8735
imp 8736 89
imp 8737 654
imp 5427 1667
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 1673 2999
imp 2992 8744
imp 8745 89
imp 8743 8746
imp 8747 89
imp 8748 89
imp 1665 8749
imp 8750 89
imp 8751 89
imp 5412 8752
imp 8753 89
imp 8754 743
all 8755
spec 1688 245 2311
spec 8756 5 8757
spec 8738 1 8758
imp 196 654
= 822 5
imp 8761 89
imp 5697 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 197 5624
imp 2029 8768
imp 8769 89
imp 8767 8770
imp 8771 89
imp 8772 89
imp 8760 8773
imp 8774 89
imp 8775 89
imp 8179 8776
imp 8777 89
subst 8778 132 0 2311 2311
mp 8720 8759 8779
subst 1809 5 0 8780 4278
imp 1664 789
= 568 0
imp 8783 89
imp 1732 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 1673 1749
imp 1743 8790
imp 8791 89
imp 8789 8792
imp 8793 89
imp 8794 89
imp 8782 8795
imp 8796 89
imp 8797 89
imp 1700 8798
imp 8799 89
imp 1664 656
imp 6544 1667
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 8729
imp 8807 89
imp 8808 89
imp 8801 8809
imp 8810 89
imp 8811 89
imp 6529 8812
imp 8813 89
imp 8814 656
spec 8756 117 8757
spec 8815 17 8816
imp 196 656
= 3676 5
imp 8819 89
imp 6544 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
= 2030 132
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 197 8830
imp 2029 8831
imp 8832 89
imp 8825 8833
imp 8834 89
imp 8835 89
imp 8818 8836
imp 8837 89
imp 8838 89
imp 6529 8839
imp 8840 89
subst 8841 132 0 2311 2311
mp 8800 8817 8842
subst 3999 0 5 8781 8843
mp 902 2311 8844
intro 8845
mp 720 8704 8846
intro 8847
dne 8848
mp 902 2311 8849
intro 8850
imp 8557 8179
imp 8256 5412
all 8853
imp 8576 5455
all 8855
all 8856
spec 1693 245 2311
spec 8857 132 8858
spec 8854 5 8859
spec 8852 1 8860
mp 1797 8861 2311
mp 1699 8862 2311
subst 1809 5 0 8863 4278
imp 8214 6529
spec 8854 117 8859
spec 8865 17 8866
mp 1760 8867 2311
mp 1699 8868 2311
subst 3999 0 5 8864 8869
mp 902 2311 8870
intro 8871
mp 8428 8851 8872
intro 8873
dne 8874
intro 8875
intro 8876
gen 8877
gen 8878
gen 8879
gen 8880
gen 8881
gen 8882
mp 1805 8427 8883
intro 8884
mp 653 2311 2311
intro 8886
mp 1631 2311 2311
intro 8888
intro 8889
mp 1633 2311 8890
intro 8891
dne 8892
mp 1631 8887 8893
intro 8894
mp 1629 2311 2311
intro 8896
intro 8897
mp 1633 2311 8898
intro 8899
dne 8900
mp 1629 8895 8901
intro 8902
mp 1634 2311 2311
intro 8904
intro 8905
mp 1636 2311 8906
intro 8907
dne 8908
mp 1634 8903 8909
intro 8910
mp 1636 2311 5921
intro 8912
dne 8913
mp 915 8911 8914
intro 8915
mp 1637 2311 2311
intro 8917
intro 8918
mp 1639 2311 8919
intro 8920
dne 8921
mp 1637 8916 8922
intro 8923
mp 1623 2311 2311
intro 8925
intro 8926
mp 1639 2311 8927
intro 8928
dne 8929
mp 1623 8924 8930
intro 8931
mp 1640 8932 2311
intro 8933
intro 8934
gen 8935
gen 8936
gen 8937
gen 8938
mp 1694 8885 8939
intro 8940
mp 1664 2311 3118
intro 8942
mp 1676 2311 2311
intro 8944
intro 8945
mp 1678 2311 8946
intro 8947
dne 8948
mp 1676 8943 8949
intro 8950
mp 1672 2311 2311
intro 8952
intro 8953
mp 1678 2311 8954
intro 8955
dne 8956
mp 1672 8951 8957
intro 8958
mp 1679 2311 2311
intro 8960
intro 8961
mp 1681 2311 8962
intro 8963
dne 8964
mp 1679 8959 8965
intro 8966
mp 1665 2311 2311
intro 8968
intro 8969
mp 1681 2311 8970
intro 8971
dne 8972
mp 1665 8967 8973
intro 8974
mp 1682 2311 2311
intro 8976
intro 8977
mp 1684 2311 8978
intro 8979
dne 8980
mp 1682 8975 8981
intro 8982
mp 1663 2311 2311
intro 8984
intro 8985
mp 1684 2311 8986
intro 8987
dne 8988
mp 1663 8983 8989
intro 8990
mp 1685 8991 2311
intro 8992
gen 8993
gen 8994
gen 8995
mp 1689 8941 8996
intro 8997
spec 639 5 2311
imp 821 823
imp 1760 9000
imp 6544 8182
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 8190
imp 9007 89
imp 9008 89
imp 7121 9009
imp 9010 89
imp 9011 89
imp 6529 9012
imp 9013 89
imp 1732 709
imp 9014 9015
all 9016
imp 2947 654
imp 661 2967
all 9019
all 9020
imp 9021 697
imp 9022 89
imp 9023 89
imp 377 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
= 822 469
imp 9033 89
imp 9032 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
= 2994 17
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 2327 9044
imp 2992 9045
imp 9046 89
imp 9039 9047
imp 9048 89
imp 9049 89
imp 7174 9050
imp 9051 89
imp 9052 89
imp 9018 9053
imp 9054 89
imp 5217 1019
imp 9055 9056
all 9057
all 9058
imp 7188 824
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
= 5497 17
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 834 9069
imp 5496 9070
imp 9071 89
imp 9064 9072
imp 9073 89
imp 9074 89
imp 790 9075
imp 9076 89
imp 9077 89
imp 7173 9078
imp 9079 89
imp 5427 866
imp 9080 9081
all 9082
all 9083
all 9084
spec 872 132 2311
spec 9085 117 9086
spec 9059 17 9087
spec 9017 5 9088
spec 9001 1 9089
mp 851 9090 2311
mp 865 9091 2311
mp 866 8999 9092
intro 9093
intro 9094
gen 9095
intro 9096
gen 9097
gen 9098
gen 9099
gen 9100
mp 1658 8998 9101
intro 9102
mp 1576 7801 2311
intro 9104
mp 1631 9105 8893
intro 9106
mp 1629 9107 8901
intro 9108
mp 1634 9109 8909
intro 9110
mp 915 9111 8914
intro 9112
mp 1637 9113 8922
intro 9114
mp 1623 9115 8930
intro 9116
mp 1640 9117 2311
intro 9118
intro 9119
intro 9120
gen 9121
gen 9122
gen 9123
gen 9124
mp 1651 9103 9125
intro 9126
intro 9092
gen 9128
intro 9129
gen 9130
gen 9131
gen 9132
gen 9133
mp 1646 9127 9134
intro 9135
imp 1600 89
all 9137
imp 599 1718
all 9139
all 9140
imp 9141 617
imp 9142 89
imp 9143 89
imp 377 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
spec 1468 132 2311
spec 9155 5 9156
imp 2764 89
all 9158
imp 7223 89
all 9160
imp 9161 89
spec 1468 245 2311
spec 9162 132 9163
= 5780 132
* 17 469
* 9166 1
= 9167 245
imp 9168 89
all 9169
imp 9170 89
= 2030 117
imp 9172 89
all 9173
imp 9174 89
= 9167 3770
imp 9176 89
all 9177
imp 9178 89
* 117 521
* 9180 1
= 9181 153
imp 9182 89
all 9183
imp 9184 89
imp 9185 2998
imp 1576 9186
* 151 1
= 9188 896
imp 9189 89
all 9190
imp 9191 89
imp 9192 1473
imp 834 9193
all 9194
spec 1585 5 2311
spec 9195 382 9196
spec 9187 17 9197
spec 49 17 2311
subst 8783 0 5 4315 9199
= 1 3770
refl 5780
law 9202
subst 9201 5780 132 2311 9203
subst 5841 5780 0 9200 9204
mp 656 2311 9205
intro 9206
mp 3640 9198 9207
= 9181 5
imp 9209 89
all 9210
imp 9211 89
subst 9212 132 5780 9204 2311
mp 9179 9208 9213
mp 9175 2311 9214
intro 9215
= 9167 5
imp 9217 89
all 9218
imp 9219 89
= 9181 17
imp 9221 89
all 9222
imp 9223 89
imp 1473 9212
imp 9224 9225
* 132 662
* 9227 1
= 9228 17
imp 9229 89
all 9230
imp 9231 89
= 9228 5
imp 9233 89
all 9234
imp 9235 89
imp 1473 9236
imp 9232 9237
all 9238
spec 1481 383 2311
spec 9239 1 9240
spec 9226 132 9241
imp 5581 1718
all 9243
all 9244
s 9227
+ 9246 1
= 9247 5587
imp 9248 89
all 9249
imp 9250 89
+ 5592 9227
= 17 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9259 89
imp 9245 9260
imp 9261 89
imp 9262 89
imp 377 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
= 244 382
imp 9272 89
all 9273
imp 9274 89
= 2092 469
imp 9276 89
all 9277
imp 9278 89
imp 5526 2006
all 9280
all 9281
* 245 791
s 9283
+ 9284 1
= 9285 5532
imp 9286 89
all 9287
imp 9288 89
+ 5537 9283
= 17 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9289 9295
imp 9296 89
imp 9297 89
imp 9282 9298
imp 9299 89
imp 9300 89
imp 377 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 2865 9212
imp 9309 9310
imp 9279 9311
= 1948 521
imp 9313 89
all 9314
imp 9315 89
= 174 6592
imp 9317 89
all 9318
imp 9319 89
imp 9320 2967
all 9321
all 9322
s 2497
* 9324 5
s 9325
= 244 9326
imp 9327 89
all 9328
imp 9329 89
* 1 9326
+ 9331 132
= 17 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9330 9337
imp 9338 89
imp 9339 89
imp 9323 9340
imp 9341 89
imp 9342 89
imp 377 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 7402 1473
imp 9351 9352
imp 9316 9353
all 9354
= 174 6670
imp 9356 89
all 9357
imp 9358 89
imp 9359 5473
all 9360
all 9361
s 2552
* 9363 5
s 9364
= 244 9365
imp 9366 89
all 9367
imp 9368 89
* 1 9365
+ 9370 132
= 17 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9369 9376
imp 9377 89
imp 9378 89
imp 9362 9379
imp 9380 89
imp 9381 89
imp 377 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 5487 1473
imp 9390 9391
imp 6373 9392
all 9393
all 9394
imp 661 6831
all 9396
all 9397
imp 9398 1556
imp 9399 89
imp 9400 89
imp 377 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 7473 1473
imp 9409 9410
imp 137 9411
all 9412
all 9413
all 9414
spec 1574 382 2311
spec 9415 266 9416
spec 9395 245 9417
spec 9355 383 9418
spec 9312 1 9419
= 1695 132
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
spec 8539 117 8540
mp 9425 9426 2311
mp 9275 9420 9427
imp 7159 1556
imp 9429 89
imp 9430 89
imp 377 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
= 5700 5532
imp 9440 89
all 9441
imp 9442 89
+ 5537 5698
= 17 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
imp 9451 89
imp 9282 9452
imp 9453 89
imp 9454 89
imp 377 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 2020 9463
spec 5771 117 5772
spec 9464 5 9465
mp 9439 9466 2311
mp 9271 9428 9467
mp 2764 9468 2311
mp 9220 9242 9469
imp 2865 2623
spec 9471 1 2311
mp 2764 9472 2311
mp 973 9470 9473
mp 9171 9216 9474
intro 9475
imp 2020 1733
spec 9477 5 2311
mp 9439 9478 2311
mp 9165 9476 9479
mp 89 2311 9480
intro 9481
gen 9482
mp 9159 9164 9483
intro 9484
dne 9485
mp 89 2311 9486
intro 9487
gen 9488
mp 9138 9157 9489
intro 9490
dne 9491
intro 9492
dne 9493
intro 9494
mp 1609 2311 9495
imp 7170 89
all 9497
spec 9162 17 9163
imp 2825 89
all 9500
imp 9501 89
= 721 17
imp 9503 89
all 9504
imp 9505 89
imp 1473 725
imp 9506 9507
all 9508
spec 1481 5 2311
spec 9509 1 9510
spec 1479 132 9511
imp 2737 7694
imp 9513 89
imp 9514 89
imp 377 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
= 1984 245
imp 9524 89
all 9525
imp 9526 89
= 2092 2840
imp 9528 89
all 9529
imp 9530 89
+ 2845 245
= 17 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9531 9537
imp 9538 89
imp 9539 89
imp 2838 9540
imp 9541 89
imp 9542 89
imp 377 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 2020 1477
imp 9551 9552
imp 9527 9553
= 2943 382
imp 9555 89
all 9556
imp 9557 89
imp 7135 1473
imp 7378 9559
imp 9558 9560
all 9561
= 5450 117
imp 9563 89
all 9564
imp 9565 89
= 174 2951
imp 9567 89
all 9568
imp 9569 89
imp 9570 5473
all 9571
all 9572
* 6670 5
s 9574
= 244 9575
imp 9576 89
all 9577
imp 9578 89
* 1 9575
+ 9580 132
= 17 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9579 9586
imp 9587 89
imp 9588 89
imp 9573 9589
imp 9590 89
imp 9591 89
imp 377 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 9391
imp 9566 9601
all 9602
all 9603
spec 9415 245 9416
spec 9604 117 9605
spec 9562 5 9606
spec 9554 1 9607
mp 9424 9608 2311
mp 9523 9609 2311
mp 7170 9610 2311
mp 1473 9512 9611
spec 971 17 2311
spec 9477 1 2311
mp 7170 9614 2311
mp 823 9613 9615
intro 9616
mp 973 9612 9617
mp 9502 2311 9618
intro 9619
gen 9620
mp 9498 9499 9621
intro 9622
dne 9623
intro 9624
gen 9625
intro 9626
mp 1610 9496 9627
intro 9628
intro 9629
intro 9630
intro 9631
intro 9632
gen 9633
gen 9634
gen 9635
gen 9636
gen 9637
mp 1622 9136 9638
intro 9639
spec 1106 1 2311
= 132 198
imp 9642 89
all 9643
spec 203 117 2311
mp 834 9645 2311
= 153 17
* 153 198
= 9648 225
* 151 198
= 9650 7267
= 151 117
imp 9651 9652
* 1505 198
= 9654 226
= 1505 5
imp 9655 9656
all 9657
spec 234 153 2311
spec 9658 17 9659
spec 9653 1 9660
= 9188 1104
* 151 245
= 9663 1
* 886 5
* 3731 17
= 9666 1
= 835 3699
spec 66 132 2311
spec 9668 17 9669
subst 9667 151 6135 9670 2311
* 5 4562
= 1 9666
* 4562 5
* 132 245
* 9675 17
= 9676 1
* 117 3853
* 132 3863
= 9679 1
* 6130 132
* 6135 1
* 17 721
= 9682 9683
* 153 1
* 117 59
= 9685 9686
all 9687
spec 86 5 2311
spec 9688 117 9689
spec 9684 132 9690
* 153 132
= 9663 3699
refl 9692
law 9694
subst 9693 153 6130 6142 9695
= 1 9663
* 132 70
= 9188 9698
* 3324 1
* 245 59
= 9700 9701
all 9702
spec 86 117 2311
spec 9703 5 9704
spec 9699 132 9705
subst 9697 9692 9678 9706 9695
subst 9680 9692 9681 9696 9707
subst 9680 9681 9672 9691 9708
* 117 896
* 132 3322
= 9711 721
spec 9668 5 9669
refl 9710
law 9714
subst 9712 896 3853 9713 9715
* 9675 1
* 132 835
= 9717 9718
spec 9703 132 9704
spec 9719 5 9720
subst 9677 9710 9678 9716 9721
subst 9677 9678 9672 9709 9722
= 9666 822
spec 9668 117 9669
refl 9665
law 9726
subst 9724 886 4562 9725 9727
subst 9667 9674 9672 9723 9728
subst 9673 9665 9672 9729 9727
subst 9664 9681 9672 9691 9696
subst 9664 9672 9665 9730 9731
subst 9664 9665 6135 9671 9732
subst 9662 132 198 2311 9733
mp 9649 9661 9734
mp 9647 2311 9735
intro 9736
gen 9737
mp 9644 9646 9738
intro 9739
dne 9740
mp 1470 9641 9741
intro 9742
mp 1108 2311 9743
intro 9744
gen 9745
mp 1580 2311 9746
intro 9747
dne 9748
intro 9749
intro 9750
gen 9751
gen 9752
gen 9753
mp 1586 9640 9754
intro 9755
spec 9162 1 9163
= 721 117
imp 9758 89
all 9759
imp 9760 89
= 2092 993
imp 9762 89
all 9763
imp 9764 89
+ 998 245
= 17 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9765 9771
imp 9772 89
imp 9773 89
imp 1721 9774
imp 9775 89
imp 9776 89
imp 377 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
s 5783
+ 9786 1
= 9787 993
imp 9788 89
all 9789
imp 9790 89
+ 998 5783
= 17 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9791 9797
imp 9798 89
imp 9799 89
imp 1721 9800
imp 9801 89
imp 9802 89
imp 377 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
s 5849
+ 9812 1
= 9813 2739
imp 9814 89
all 9815
imp 9816 89
+ 2744 5849
= 17 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9825 89
imp 6533 9826
imp 9827 89
imp 9828 89
imp 377 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 6544 5385
imp 9837 9838
= 244 2840
imp 9840 89
all 9841
imp 9842 89
+ 2845 132
= 17 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9843 9849
imp 9850 89
imp 9851 89
imp 6622 9852
imp 9853 89
imp 9854 89
imp 377 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 6633 109
imp 9863 9864
all 9865
spec 7409 132 7410
spec 9866 1104 9867
spec 9839 17 9868
= 9813 2094
imp 9870 89
all 9871
imp 9872 89
+ 2099 5849
= 17 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 9873 9879
imp 9880 89
imp 9881 89
imp 7416 9882
imp 9883 89
imp 9884 89
imp 377 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
+ 1702 469
= 174 9894
imp 9895 89
all 9896
imp 9897 89
imp 9898 2006
all 9899
all 9900
* 469 117
s 9902
+ 9903 1
+ 662 245
s 9905
* 9906 5
s 9907
= 9904 9908
imp 9909 89
all 9910
imp 9911 89
* 1 9908
+ 9913 9902
= 17 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 9912 9919
imp 9920 89
imp 9921 89
imp 9901 9922
imp 9923 89
imp 9924 89
imp 377 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 5217 9933
+ 1990 382
= 174 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 2967
all 9940
all 9941
* 521 117
s 9943
+ 9944 1
+ 791 132
s 9946
* 9947 5
s 9948
= 9945 9949
imp 9950 89
all 9951
imp 9952 89
* 1 9949
+ 9954 9943
= 17 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9953 9960
imp 9961 89
imp 9962 89
imp 9942 9963
imp 9964 89
imp 9965 89
imp 377 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 5739 9974
all 9975
= 1948 2739
imp 9977 89
all 9978
imp 9979 89
+ 2744 382
= 17 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 9980 9986
imp 9987 89
imp 9988 89
imp 2737 9989
imp 9990 89
imp 9991 89
imp 377 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 599 5473
all 10001
all 10002
imp 10003 617
imp 10004 89
imp 10005 89
imp 377 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
+ 2951 382
= 174 10015
imp 10016 89
all 10017
imp 10018 89
imp 10019 5473
all 10020
all 10021
+ 1702 132
s 10023
* 10024 5
s 10025
= 1507 10026
imp 10027 89
all 10028
imp 10029 89
* 1 10026
+ 10031 1505
= 17 10032
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
imp 10030 10037
imp 10038 89
imp 10039 89
imp 10022 10040
imp 10041 89
imp 10042 89
imp 377 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10014 10051
all 10052
all 10053
imp 2865 10054
imp 599 6831
all 10056
all 10057
imp 10058 617
imp 10059 89
imp 10060 89
imp 377 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 1501 6831
all 10070
all 10071
imp 10072 1525
imp 10073 89
imp 10074 89
imp 377 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10069 10083
all 10084
all 10085
imp 5739 10086
all 10087
spec 1542 382 2311
spec 10088 245 10089
spec 10055 117 10090
mp 10000 10091 2311
spec 9976 5 10092
spec 9934 1 10093
mp 9152 10094 2311
subst 9893 1256 132 2311 10095
mp 9811 9869 10096
mp 9785 10097 2311
= 1104 1104
= 721 896
imp 10100 89
spec 10101 1 2311
mp 10099 10102 5374
intro 10103
subst 1030 1104 17 10098 10104
mp 9761 2311 10105
intro 10106
gen 10107
mp 9154 9757 10108
intro 10109
dne 10110
mp 1108 2311 10111
intro 10112
gen 10113
mp 136 2311 10114
intro 10115
dne 10116
intro 10117
intro 10118
intro 10119
gen 10120
gen 10121
gen 10122
gen 10123
gen 10124
mp 1575 9756 10125
intro 10126
+ 521 464
= 174 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 678
all 10133
all 10134
+ 382 243
s 10136
* 10137 5
s 10138
= 1507 10139
imp 10140 89
all 10141
imp 10142 89
* 1 10139
+ 10144 1505
= 17 10145
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
imp 10143 10150
imp 10151 89
imp 10152 89
imp 10135 10153
imp 10154 89
imp 10155 89
imp 377 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 3698 10164
all 10165
imp 1538 10166
all 10167
+ 469 0
= 174 10169
imp 10170 89
all 10171
imp 10172 89
imp 10173 537
all 10174
all 10175
s 886
+ 10177 1
+ 245 0
s 10179
* 10180 5
s 10181
= 10178 10182
imp 10183 89
all 10184
imp 10185 89
* 1 10182
+ 10187 886
= 17 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10186 10193
imp 10194 89
imp 10195 89
imp 10176 10196
imp 10197 89
imp 10198 89
imp 377 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 5125 10207
all 10208
ind 1538
+ 521 0
= 174 10211
imp 10212 89
all 10213
imp 10214 89
imp 10215 678
all 10216
all 10217
+ 382 0
s 10219
* 10220 5
s 10221
= 406 10222
imp 10223 89
all 10224
imp 10225 89
* 1 10222
+ 10227 117
= 17 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10226 10233
imp 10234 89
imp 10235 89
imp 10218 10236
imp 10237 89
imp 10238 89
imp 377 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
= 1 69
= 70 17
spec 2712 1 2713
mp 5125 10250 2311
subst 2142 1 51 10251 3101
subst 10249 51 1 10252 3106
refl 59
law 10254
subst 10248 59 5 10253 10255
imp 2717 2108
imp 10257 89
imp 10258 89
imp 377 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
= 1 3831
refl 3829
law 10269
subst 10268 3829 17 3835 10270
subst 10267 17 3829 10271 2311
subst 10247 5 59 10256 10272
intro 10273
gen 10274
mp 10209 10210 10275
imp 3644 807
all 10277
all 10278
imp 10279 3664
imp 10280 89
imp 10281 89
imp 377 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
= 5 5677
imp 10291 89
imp 7170 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10290 10297
imp 468 1718
all 10299
all 10300
imp 10301 505
imp 10302 89
imp 10303 89
imp 377 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
= 5 5794
imp 10313 89
imp 5217 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10312 10319
all 10320
spec 578 132 2311
spec 10321 5 10322
spec 10298 1 10323
mp 3698 10324 2311
+ 662 991
= 174 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 807
all 10331
all 10332
+ 469 246
s 10334
* 10335 5
s 10336
= 6084 10337
imp 10338 89
all 10339
imp 10340 89
* 1 10337
+ 10342 6082
= 17 10343
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10341 10348
imp 10349 89
imp 10350 89
imp 10333 10351
imp 10352 89
imp 10353 89
imp 377 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
+ 791 2497
= 174 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 1718
all 10368
all 10369
s 10128
* 10371 5
s 10372
= 406 10373
imp 10374 89
all 10375
imp 10376 89
* 1 10373
+ 10378 117
= 17 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10377 10384
imp 10385 89
imp 10386 89
imp 10370 10387
imp 10388 89
imp 10389 89
imp 377 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
* 1104 245
* 896 382
= 10400 1
* 117 3699
* 132 383
= 10403 721
subst 1809 5 3699 2311 4278
refl 10402
law 10406
subst 10404 3699 5 10405 10407
* 1 1434
= 1 10403
= 10403 1
* 568 245
* 3853 1
* 5 721
= 10413 10414
spec 85 117 5804
spec 10415 245 10416
= 10400 5677
spec 3775 1 3776
refl 10399
law 10420
subst 10418 1104 568 10419 10421
= 1 10400
* 896 1
* 132 59
= 10424 10425
spec 9703 1 9704
spec 10426 245 10427
subst 10423 10399 10402 10428 10421
subst 10411 10399 10412 10422 10429
subst 10411 10412 10409 10417 10430
subst 10410 10402 10409 10431 10407
subst 10401 10412 10409 10417 10422
subst 10401 10409 10402 10432 10433
subst 10401 10402 153 10408 10434
imp 1284 1718
all 10436
all 10437
* 5849 662
s 10439
+ 10440 1
= 10441 2094
imp 10442 89
all 10443
imp 10444 89
+ 2099 10439
= 17 10446
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
imp 10445 10451
imp 10452 89
imp 10453 89
imp 10438 10454
imp 10455 89
imp 10456 89
imp 377 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
s 138
+ 132 173
+ 245 117
s 10468
= 10469 1
+ 17 132
+ 51 10471
+ 245 266
= 1 10473
= 10473 1
+ 132 3782
+ 245 3784
= 10477 1
+ 51 138
+ 51 10468
= 10480 435
+ 1 245
= 783 10482
spec 15 132 2311
spec 10483 17 10484
refl 10479
law 10486
subst 10481 138 10471 10485 10487
+ 245 435
+ 51 783
= 10489 10490
+ 382 8
+ 5 1695
= 10492 10493
all 10494
spec 34 132 2311
spec 10495 51 10496
spec 10491 17 10497
subst 10478 10479 10472 10488 10498
= 10473 783
refl 10467
law 10501
subst 10500 173 3782 3845 10502
subst 10475 10476 10472 10499 10503
subst 10474 10467 10472 10504 10502
+ 10471 51
+ 117 245
+ 10507 51
= 10508 1
+ 17 6280
+ 117 435
+ 51 118
= 10511 10512
+ 132 8
+ 5 133
= 10514 10515
all 10516
spec 34 17 2311
spec 10517 51 10518
spec 10513 132 10519
+ 17 6312
+ 245 51
+ 117 10522
= 10523 118
spec 10483 51 10484
refl 10521
law 10526
subst 10524 6312 6280 10525 10527
+ 10507 1
+ 117 783
= 10529 10530
+ 132 5
+ 10532 1
= 10533 10514
all 10534
spec 23 17 2311
spec 10535 132 10536
spec 10531 51 10537
subst 10509 10521 10510 10528 10538
subst 10509 10510 10472 10520 10539
s 10471
= 1 10508
+ 10471 0
s 10543
+ 10507 0
s 10545
= 10546 198
add0 10471
law 10548
refl 10544
law 10550
subst 10547 10543 10471 10549 10551
addS 10471 0
law 10553
subst 10509 10544 10541 10552 10554
refl 10506
law 10556
subst 10542 10506 10541 10555 10557
= 10469 198
refl 10466
law 10560
subst 10559 138 10471 10485 10561
subst 10470 10541 10506 10558 10562
subst 10470 10506 10472 10540 10563
subst 10470 10472 10467 10505 10564
+ 662 469
= 174 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 807
all 10571
all 10572
+ 469 245
s 10574
* 10575 5
s 10576
= 9787 10577
imp 10578 89
all 10579
imp 10580 89
* 1 10577
+ 10582 5783
= 17 10583
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10581 10588
imp 10589 89
imp 10590 89
imp 10573 10591
imp 10592 89
imp 10593 89
imp 377 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
+ 791 521
= 174 10603
imp 10604 89
all 10605
imp 10606 89
imp 10607 1718
all 10608
all 10609
s 1497
* 10611 5
s 10612
= 406 10613
imp 10614 89
all 10615
imp 10616 89
* 1 10613
+ 10618 117
= 17 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10617 10624
imp 10625 89
imp 10626 89
imp 10610 10627
imp 10628 89
imp 10629 89
imp 377 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
s 10603
= 174 10639
imp 10640 89
all 10641
imp 10642 89
imp 10643 1718
all 10644
all 10645
s 10611
* 10647 5
s 10648
= 5652 10649
imp 10650 89
all 10651
imp 10652 89
* 1 10649
+ 10654 5650
= 17 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
imp 10653 10660
imp 10661 89
imp 10662 89
imp 10646 10663
imp 10664 89
imp 10665 89
imp 377 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10638 10674
imp 468 2006
all 10676
all 10677
= 5700 491
imp 10679 89
all 10680
imp 10681 89
+ 496 5698
= 17 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
imp 10682 10688
imp 10689 89
imp 10690 89
imp 10678 10691
imp 10692 89
imp 10693 89
imp 377 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 7223 10702
all 10703
spec 1463 245 2311
spec 10704 138 10705
spec 10675 1104 10706
= 9904 10613
imp 10708 89
all 10709
imp 10710 89
+ 10618 9902
= 17 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10711 10717
imp 10718 89
imp 10719 89
imp 10610 10720
imp 10721 89
imp 10722 89
imp 377 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 7170 10731
spec 10732 1 2311
mp 1600 10733 2311
mp 10602 10707 10734
subst 10465 10466 10467 10565 10735
subst 10398 10399 153 10435 10736
intro 10737
mp 3700 2311 2311
intro 10739
intro 10740
mp 3702 2311 10741
intro 10742
dne 10743
mp 3700 10738 10744
intro 10745
mp 1600 2311 2311
intro 10747
intro 10748
mp 3702 2311 10749
intro 10750
dne 10751
mp 1600 10746 10752
intro 10753
mp 3703 10754 2311
mp 10362 2311 10755
intro 10756
gen 10757
mp 3705 10325 10758
intro 10759
dne 10760
intro 10761
gen 10762
intro 10763
gen 10764
mp 10168 10276 10765
intro 10766
gen 10767
gen 10768
gen 10769
mp 1543 10127 10770
intro 10771
= 835 117
imp 10773 89
all 10774
imp 10775 89
= 10425 17
spec 10774 59 2311
* 245 69
= 10779 1
* 3322 5
= 10781 1
= 10781 64
refl 10424
law 10784
subst 10783 896 117 2311 10785
subst 10782 1104 17 2311 10786
= 1 10781
* 3322 1
* 245 70
= 10789 10790
* 4045 1
* 382 59
= 10792 10793
all 10794
spec 86 132 2311
spec 10795 5 10796
spec 10791 1 10797
subst 10788 10424 10425 10798 10785
subst 10780 10424 17 10787 10799
mp 10777 10778 10800
intro 10801
mp 10776 2311 10802
intro 10803
gen 10804
mp 1107 2311 10805
intro 10806
dne 10807
mp 9506 2311 10808
intro 10809
gen 10810
mp 1107 2311 10811
intro 10812
dne 10813
intro 10814
intro 10815
gen 10816
gen 10817
gen 10818
mp 1482 10772 10819
intro 10820
imp 516 89
all 10822
imp 10823 89
imp 1467 10824
all 10825
imp 430 89
all 10827
imp 10828 89
ind 1467
spec 10827 51 2311
mp 1102 10831 4593
intro 10832
mp 10829 10830 10833
imp 3675 89
all 10835
imp 10836 89
spec 10835 822 2311
* 117 382
s 10839
+ 10840 1
= 10841 3650
imp 10842 89
all 10843
imp 10844 89
+ 3655 10839
= 17 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10845 10851
imp 10852 89
imp 10853 89
imp 3647 10854
imp 10855 89
imp 10856 89
imp 377 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 567 10865
* 117 469
s 10867
+ 10868 1
= 10869 491
imp 10870 89
all 10871
imp 10872 89
+ 496 10867
= 17 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10873 10879
imp 10880 89
imp 10881 89
imp 3687 10882
imp 10883 89
imp 10884 89
imp 377 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 1496 10893
all 10894
spec 1463 17 2311
spec 10895 5 10896
spec 10866 1 10897
mp 628 10898 2311
mp 1460 10838 10899
intro 10900
mp 10837 2311 10901
intro 10902
gen 10903
mp 1466 2311 10904
intro 10905
dne 10906
intro 10907
gen 10908
mp 10826 10834 10909
gen 10910
mp 1469 10821 10911
intro 10912
* 132 382
s 10914
+ 10915 1
= 10916 3650
imp 10917 89
all 10918
imp 10919 89
+ 3655 10914
= 17 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10920 10926
imp 10927 89
imp 10928 89
imp 3647 10929
imp 10930 89
imp 10931 89
imp 377 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 5581 678
all 10941
all 10942
* 245 469
s 10944
+ 10945 1
= 10946 5587
imp 10947 89
all 10948
imp 10949 89
+ 5592 10944
= 17 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 10950 10956
imp 10957 89
imp 10958 89
imp 10943 10959
imp 10960 89
imp 10961 89
imp 377 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
= 7 1181
imp 10971 89
all 10972
imp 10973 89
* 1 1181
+ 10975 5
= 382 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10974 10981
imp 10982 89
imp 10983 312
imp 5581 10984
all 10985
all 10986
imp 10987 89
imp 10958 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 1299 312
imp 5526 10996
all 10997
all 10998
imp 10999 89
imp 5545 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
= 662 1369
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 1367 11013
imp 11014 89
imp 11015 312
imp 599 11016
all 11017
all 11018
imp 11019 89
imp 616 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
all 11028
all 11029
spec 1392 5 2311
spec 11030 1 11031
spec 1390 266 11032
spec 11008 6135 11033
imp 5526 807
all 11035
all 11036
* 382 521
s 11038
+ 11039 1
= 11040 5532
imp 11041 89
all 11042
imp 11043 89
+ 5537 11038
= 17 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 11044 11050
imp 11051 89
imp 11052 89
imp 11037 11053
imp 11054 89
imp 11055 89
imp 377 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 9320 1718
all 11065
all 11066
* 469 662
s 11068
+ 11069 1
= 11070 9326
imp 11071 89
all 11072
imp 11073 89
+ 9331 11068
= 17 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11074 11080
imp 11081 89
imp 11082 89
imp 11067 11083
imp 11084 89
imp 11085 89
imp 377 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
= 117 370
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 368 11099
imp 11100 89
= 245 305
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 303 11106
imp 11107 89
= 245 799
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
imp 798 11113
imp 11114 89
imp 11108 11115
imp 5526 11116
all 11117
all 11118
= 117 11045
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11044 11124
imp 11125 89
imp 11126 89
imp 11119 11127
imp 11128 89
imp 11129 89
imp 11101 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
spec 11092 5 2311
spec 11133 1 2311
= 362 5317
imp 11138 89
all 11139
imp 11140 89
* 1 5317
+ 11142 51
= 132 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11141 11148
imp 11149 89
= 435 464
imp 11151 89
all 11152
imp 11153 89
= 435 991
imp 11155 89
all 11156
imp 11157 89
s 3463
= 7 11159
imp 11160 89
all 11161
imp 11162 89
* 1 11159
+ 11164 5
= 245 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11163 11170
imp 11171 89
= 7 5251
imp 11173 89
all 11174
imp 11175 89
* 1 5251
+ 11177 5
= 117 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11176 11183
imp 11184 89
imp 11172 11185
imp 11158 11186
spec 10986 0 2311
spec 11187 51 11188
spec 439 245 2311
mp 11154 11189 11190
mp 11150 11191 2311
mp 377 2311 11192
= 5 469
imp 11194 89
* 386 245
s 11196
= 665 11197
imp 11198 89
all 11199
imp 11200 89
* 1 11197
+ 11202 663
= 382 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11201 11208
imp 11209 89
+ 386 1
= 11211 2497
imp 11212 89
all 11213
imp 11214 89
s 266
+ 11216 1
= 11217 2552
imp 11218 89
all 11219
imp 11220 89
* 11216 382
s 11222
= 7 11223
imp 11224 89
all 11225
imp 11226 89
* 1 11223
+ 11228 5
= 469 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
* 11216 132
s 11237
= 7 11238
imp 11239 89
all 11240
imp 11241 89
* 1 11238
+ 11243 5
= 245 11244
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 11242 11249
imp 11250 89
imp 11236 11251
imp 11221 11252
* 1 521
imp 1376 10983
imp 9320 11255
all 11256
spec 11257 6 2311
spec 11253 11254 11258
= 11217 6
imp 11260 89
all 11261
imp 11262 89
imp 5074 11263
spec 180 6 2311
spec 11264 469 11265
mp 661 11266 2311
mp 11215 11259 11267
= 406 662
imp 11269 89
all 11270
imp 11271 89
* 266 382
s 11273
= 7 11274
imp 11275 89
all 11276
imp 11277 89
* 1 11274
+ 11279 5
= 469 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11278 11285
imp 11286 89
= 794 11223
imp 11288 89
all 11289
imp 11290 89
+ 11228 792
= 469 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11291 11297
imp 11298 89
imp 11287 11299
imp 11272 11300
* 386 469
s 11302
= 1705 11303
imp 11304 89
all 11305
imp 11306 89
* 1 11303
+ 11308 1703
= 521 11309
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 11307 11314
imp 11315 89
imp 1376 11316
imp 2734 11317
all 11318
spec 11319 5 2311
spec 11301 1 11320
mp 661 11321 2311
all 11257
imp 9359 1409
all 11324
all 11325
= 406 2552
imp 11327 89
all 11328
imp 11329 89
imp 353 11287
imp 11330 11331
imp 11326 11332
s 1990
= 174 11334
imp 11335 89
all 11336
imp 11337 89
* 173 662
s 11339
= 7 11340
imp 11341 89
all 11342
imp 11343 89
* 1 11340
+ 11345 5
= 791 11346
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 11344 11351
imp 11352 89
imp 11353 1376
imp 11338 11354
all 11355
all 11356
imp 10983 1376
imp 9320 11358
imp 11357 11359
all 11360
* 173 791
s 11362
= 7 11363
imp 11364 89
all 11365
imp 11366 89
* 1 11363
+ 11368 5
= 1702 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11367 11374
imp 11375 89
imp 11376 1408
imp 1284 11377
all 11378
all 11379
imp 1299 1408
imp 1416 11381
imp 11380 11382
all 11383
all 11384
* 173 1702
s 11386
= 7 11387
imp 11388 89
all 11389
imp 11390 89
* 1 11387
+ 11392 5
= 1990 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11391 11398
imp 11399 89
= 791 1292
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 1290 11405
imp 11406 89
imp 11400 11407
imp 1284 11408
all 11409
all 11410
= 521 1340
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 1338 11416
imp 11417 89
imp 11418 11353
imp 1416 11419
imp 11411 11420
all 11421
all 11422
all 11423
* 173 1990
s 11425
= 7 11426
imp 11427 89
all 11428
imp 11429 89
* 1 11426
+ 11431 5
= 2951 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 11430 11437
imp 11438 89
imp 11439 1299
imp 1284 11440
all 11441
all 11442
imp 1423 11376
imp 1416 11444
imp 11443 11445
all 11446
all 11447
all 11448
all 11449
= 5457 1401
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 1399 11455
imp 11456 89
imp 11457 1299
imp 1284 11458
all 11459
all 11460
= 1990 1292
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 1290 11466
imp 11467 89
imp 1423 11468
imp 1416 11469
imp 11461 11470
all 11471
all 11472
all 11473
all 11474
all 11475
spec 1432 245 2311
spec 11476 132 11477
spec 11450 117 11478
spec 11424 17 11479
spec 11385 991 11480
spec 11361 5 11481
spec 11333 1 11482
mp 11323 11483 2311
mp 5581 11484 2311
mp 312 11485 2311
mp 10983 11322 11486
mp 11210 11268 11487
intro 11488
= 25 521
imp 11490 89
all 11491
imp 11492 89
imp 904 5074
imp 126 11494
spec 215 5 2311
spec 11495 469 11496
spec 6038 469 6039
mp 5581 11498 2311
mp 11493 11497 11499
mp 11195 11500 2311
mp 661 11489 11501
mp 677 2311 11502
intro 11503
* 17 791
s 11505
+ 11506 1
s 6
* 11508 132
s 11509
= 11507 11510
imp 11511 89
all 11512
imp 11513 89
* 1 11510
+ 11515 11505
= 245 11516
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
imp 11514 11521
imp 11522 89
subst 1809 5 469 2311 4278
* 9363 132
s 11525
= 794 11526
imp 11527 89
all 11528
imp 11529 89
* 1 11526
+ 11531 792
= 245 11532
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
imp 11530 11537
imp 11538 89
* 2497 117
s 11540
= 7 11541
imp 11542 89
all 11543
imp 11544 89
* 1 11541
+ 11546 5
= 132 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11545 11552
imp 11553 89
= 2366 11541
imp 11555 89
all 11556
imp 11557 89
+ 11546 469
= 132 11559
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 11558 11564
imp 11565 89
* 2552 132
s 11567
= 2498 11568
imp 11569 89
all 11570
imp 11571 89
* 1 11568
+ 11573 521
= 245 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11572 11579
imp 11580 89
= 7 11568
imp 11582 89
all 11583
imp 11584 89
+ 11573 5
= 245 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11585 11591
imp 11592 89
= 469 1
imp 11593 11594
imp 11581 11595
* 6592 245
s 11597
= 174 11598
imp 11599 89
all 11600
imp 11601 89
* 1 11598
+ 11603 17
= 382 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11602 11609
imp 11610 89
= 7 11598
imp 11612 89
all 11613
imp 11614 89
+ 11603 5
= 382 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11615 11621
imp 11622 89
imp 11623 109
imp 11611 11624
all 11625
= 174 11274
imp 11627 89
all 11628
imp 11629 89
+ 11279 17
= 469 11631
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
imp 11630 11636
imp 11637 89
imp 11287 109
imp 11638 11639
all 11640
all 11641
= 521 334
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 332 11647
imp 11648 89
= 521 346
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 345 11654
imp 11655 89
imp 11656 109
imp 11649 11657
all 11658
all 11659
all 11660
spec 359 117 2311
spec 11661 17 11662
spec 11642 469 11663
spec 11626 382 11664
spec 11596 1 11665
* 2497 245
s 11667
= 2366 11668
imp 11669 89
all 11670
imp 11671 89
* 1 11668
+ 11673 469
= 382 11674
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
imp 11672 11679
imp 11680 89
= 2498 2497
imp 11682 89
all 11683
imp 11684 89
= 2553 2552
imp 11686 89
all 11687
imp 11688 89
* 2552 382
s 11690
= 7 11691
imp 11692 89
all 11693
imp 11694 89
* 1 11691
+ 11696 5
= 469 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11695 11702
imp 11703 89
imp 11704 11593
imp 11689 11705
spec 11257 469 2311
spec 11706 382 11707
spec 97 991 2311
mp 11685 11708 11709
mp 11681 11710 2311
mp 11566 11666 11711
= 174 1221
imp 11713 89
all 11714
imp 11715 89
* 1 1221
+ 11717 17
= 245 11718
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 11716 11723
imp 11724 89
subst 11725 5 469 2311 2311
mp 11554 11712 11726
subst 11539 382 1 11727 2311
subst 11523 469 5 11524 11728
mp 677 2311 11729
intro 11730
mp 11195 11504 11731
intro 11732
dne 11733
intro 11734
intro 11735
gen 11736
gen 11737
mp 10943 2311 11738
mp 10958 11739 2311
intro 11740
mp 10961 11193 11741
intro 11742
mp 10964 11137 11743
intro 11744
mp 11135 11136 11745
intro 11746
intro 11747
mp 10987 2311 2311
intro 11749
intro 11750
mp 10989 2311 11751
intro 11752
dne 11753
mp 10987 11748 11754
intro 11755
mp 10958 2311 2311
intro 11757
intro 11758
mp 10989 2311 11759
intro 11760
dne 11761
mp 10958 11756 11762
intro 11763
mp 10990 11764 2311
mp 11094 2311 11765
intro 11766
gen 11767
mp 10992 2311 11768
intro 11769
dne 11770
mp 11064 2311 11771
intro 11772
gen 11773
mp 10995 11034 11774
intro 11775
dne 11776
intro 11777
mp 616 2311 2311
intro 11779
intro 11780
mp 618 2311 11781
intro 11782
dne 11783
mp 616 11778 11784
intro 11785
mp 602 2311 2311
intro 11787
intro 11788
mp 618 2311 11789
intro 11790
dne 11791
mp 602 11786 11792
intro 11793
mp 619 2311 2311
intro 11795
intro 11796
mp 621 2311 11797
intro 11798
dne 11799
mp 619 11794 11800
intro 11801
mp 377 2311 2311
intro 11803
intro 11804
mp 621 2311 11805
intro 11806
dne 11807
mp 377 11802 11808
intro 11809
mp 622 11810 2311
mp 10970 2311 11811
intro 11812
gen 11813
mp 624 2311 11814
intro 11815
dne 11816
mp 10940 2311 11817
intro 11818
gen 11819
mp 627 2311 11820
intro 11821
dne 11822
intro 11823
gen 11824
gen 11825
gen 11826
mp 1464 10913 11827
intro 11828
* 266 469
s 11830
= 7 11831
imp 11832 89
all 11833
imp 11834 89
* 1 11831
+ 11836 5
= 521 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11835 11842
imp 11843 89
imp 11844 89
all 11845
imp 1408 89
all 11847
imp 11848 89
= 791 305
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 303 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
all 11859
spec 462 382 2311
spec 11860 245 11861
spec 11849 5 11862
= 174 11831
imp 11864 89
all 11865
imp 11866 89
+ 11836 17
= 521 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 11867 11873
imp 11874 89
* 243 521
s 11876
= 7 11877
imp 11878 89
all 11879
imp 11880 89
* 1 11877
+ 11882 5
= 662 11883
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 11881 11888
imp 11889 89
= 174 1184
imp 11891 89
all 11892
imp 11893 89
* 1 1184
+ 11895 17
= 382 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11894 11901
imp 11902 89
= 7 1184
imp 11904 89
all 11905
imp 11906 89
+ 11895 5
= 382 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 11907 11913
imp 11914 89
* 243 382
s 11916
= 174 11917
imp 11918 89
all 11919
imp 11920 89
* 1 11917
+ 11922 17
= 469 11923
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
imp 11921 11928
imp 11929 89
= 7 11917
imp 11931 89
all 11932
imp 11933 89
+ 11922 5
= 469 11935
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 11934 11940
imp 11941 89
imp 11942 109
imp 11930 11943
* 246 469
s 11945
= 174 11946
imp 11947 89
all 11948
imp 11949 89
* 1 11946
+ 11951 17
= 521 11952
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11950 11957
imp 11958 89
= 7 11946
imp 11960 89
all 11961
imp 11962 89
+ 11951 5
= 521 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11963 11969
imp 11970 89
imp 11971 109
imp 11959 11972
all 11973
* 266 521
s 11975
= 174 11976
imp 11977 89
all 11978
imp 11979 89
* 1 11976
+ 11981 17
= 662 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
imp 11980 11987
imp 11988 89
= 7 11976
imp 11990 89
all 11991
imp 11992 89
+ 11981 5
= 662 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 11993 11999
imp 12000 89
imp 12001 109
imp 11989 12002
all 12003
all 12004
= 791 334
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
imp 332 12010
imp 12011 89
= 791 346
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 345 12017
imp 12018 89
imp 12019 109
imp 12012 12020
all 12021
all 12022
all 12023
spec 359 245 2311
spec 12024 132 12025
spec 12005 17 12026
spec 11974 1 12027
spec 11944 5 12028
= 406 132
imp 12030 89
all 12031
imp 12032 89
= 244 245
imp 12034 89
all 12035
imp 12036 89
imp 11890 11942
imp 12037 12038
imp 599 11354
all 12040
spec 12041 17 2311
spec 12039 1 12042
mp 12033 12043 2311
mp 11844 12044 2311
mp 11915 12029 12045
mp 11903 12046 2311
subst 11890 1 5 12047 2311
mp 11875 2311 12048
intro 12049
gen 12050
mp 11846 11863 12051
intro 12052
dne 12053
intro 12054
intro 12055
intro 12056
gen 12057
gen 12058
gen 12059
gen 12060
gen 12061
gen 12062
gen 12063
mp 1433 11829 12064
intro 12065
imp 1172 1134
imp 587 12067
all 12068
+ 245 17
+ 12070 1
= 12071 5
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 12069 12076
imp 12077 89
imp 12078 89
imp 587 12079
imp 12080 89
imp 12081 89
all 12082
+ 382 117
+ 12084 1
= 12085 5
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 1137 12090
imp 12091 89
imp 12092 89
imp 587 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
spec 1147 118 2311
spec 12098 5 12099
imp 1408 312
imp 520 12101
all 12102
all 12103
imp 12104 89
imp 764 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 1376 1347
imp 599 12114
all 12115
all 12116
imp 12117 89
all 12118
imp 2365 1134
imp 587 12120
all 12121
imp 1408 1347
imp 520 12123
all 12124
all 12125
imp 12126 89
all 12127
imp 12128 89
imp 3983 12129
imp 12122 12130
imp 587 12131
imp 11353 1347
imp 1284 12133
all 12134
all 12135
imp 12136 89
all 12137
imp 12138 89
imp 8533 12139
imp 1137 12140
imp 587 12141
all 12142
= 2943 5
imp 12144 89
all 12145
imp 12146 89
= 1702 1292
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 1290 12152
imp 12153 89
imp 12154 1347
imp 1284 12155
all 12156
all 12157
imp 12158 89
all 12159
imp 12160 89
imp 12147 12161
imp 1137 12162
imp 587 12163
all 12164
all 12165
spec 1360 132 2311
spec 12166 117 12167
spec 12143 17 12168
spec 12132 1 12169
mp 587 12170 2311
mp 12069 12171 2311
= 783 12070
imp 12173 89
all 12174
imp 12175 89
= 1695 12084
imp 12177 89
all 12178
imp 12179 89
imp 12089 3983
imp 12180 12181
imp 113 8533
imp 8497 12183
all 12184
spec 130 132 2311
spec 12185 10532 12186
spec 12182 1 12187
= 10532 10532
spec 12174 5 2311
refl 10532
law 12191
mp 12189 12190 12192
intro 12193
mp 12176 12188 12194
mp 12075 12195 2311
mp 3235 12172 12196
imp 11353 312
imp 661 12198
all 12199
all 12200
imp 12201 89
imp 2801 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
s 6066
= 244 12211
imp 12212 89
all 12213
imp 12214 89
* 1 12211
+ 12216 132
= 5 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12215 12222
imp 12223 89
= 132 10976
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 10974 12229
imp 12230 89
= 117 10976
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 10974 12236
imp 12237 89
imp 12231 12238
imp 520 12239
all 12240
all 12241
imp 12242 89
imp 12224 12243
imp 12244 89
imp 12245 89
all 12246
imp 2365 1216
imp 587 12248
all 12249
imp 2496 641
imp 587 12251
all 12252
* 464 132
s 12254
= 174 12255
imp 12256 89
all 12257
imp 12258 89
* 1 12255
+ 12260 17
= 5 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12259 12266
imp 12267 89
= 245 1292
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
imp 1290 12273
imp 12274 89
imp 12275 1306
imp 661 12276
all 12277
all 12278
imp 12279 89
imp 12268 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 1130 12285
imp 12253 12286
imp 919 12287
imp 1130 973
imp 587 12289
all 12290
= 5 11896
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 11894 12296
imp 12297 89
= 382 1369
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 1367 12303
imp 12304 89
= 117 1369
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
imp 1367 12310
imp 12311 89
imp 12305 12312
imp 1284 12313
all 12314
all 12315
imp 12316 89
imp 12298 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 1172 12322
imp 12291 12323
imp 1168 12324
all 12325
spec 1322 1 2311
spec 1321 5 12327
spec 12326 117 12328
spec 12288 17 12329
mp 583 12330 2311
mp 12250 12331 2311
= 12085 17
imp 12333 89
all 12334
imp 12335 89
= 118 12084
imp 12337 89
all 12338
imp 12339 89
+ 469 132
= 133 12341
imp 12342 89
all 12343
imp 12344 89
+ 12341 1
= 12346 5
imp 12347 89
all 12348
imp 12349 89
imp 12350 1332
imp 12345 12351
spec 3238 12070 3239
spec 12352 5 12353
+ 17 245
= 12355 12070
spec 12338 245 2311
spec 3823 245 3824
mp 12356 12357 12358
intro 12359
mp 12340 12354 12360
mp 12336 12361 2311
mp 122 12332 12362
imp 11376 312
imp 987 12364
all 12365
all 12366
imp 12367 89
imp 1960 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
spec 12374 1 2311
imp 1408 12238
imp 520 12378
all 12379
all 12380
imp 12381 89
imp 12224 12382
imp 12383 89
spec 12205 17 2311
mp 12224 2311 2311
= 406 521
imp 12387 89
all 12388
imp 12389 89
= 245 11280
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 11278 12395
imp 12396 89
= 132 11280
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 11278 12402
imp 12403 89
imp 12397 12404
imp 12390 12405
= 245 1369
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 1367 12411
imp 12412 89
imp 12305 12413
imp 987 12414
all 12415
spec 12416 5 2311
spec 12406 1 12417
mp 520 12418 2311
* 266 662
s 12420
= 7 12421
imp 12422 89
all 12423
imp 12424 89
* 1 12421
+ 12426 5
= 791 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12425 12432
imp 12433 89
imp 12434 12397
imp 12390 12435
imp 11376 12305
imp 987 12437
all 12438
spec 12439 5 2311
spec 12436 1 12440
mp 520 12441 2311
mp 1408 12442 2311
mp 12231 12419 12443
intro 12444
intro 12445
gen 12446
gen 12447
mp 12381 12386 12448
intro 12449
mp 12384 12385 12450
intro 12451
mp 12207 12377 12452
intro 12453
intro 12454
mp 12242 2311 2311
intro 12456
intro 12457
mp 12244 2311 12458
intro 12459
dne 12460
mp 12242 12455 12461
intro 12462
intro 12386
intro 12464
mp 12244 2311 12465
intro 12466
dne 12467
mp 12224 12463 12468
intro 12469
mp 12245 12470 2311
mp 12376 2311 12471
intro 12472
gen 12473
mp 12247 12363 12474
intro 12475
dne 12476
mp 12210 2311 12477
intro 12478
gen 12479
mp 12119 12197 12480
intro 12481
dne 12482
intro 12483
mp 12075 2311 2311
intro 12485
intro 12486
mp 12077 2311 12487
intro 12488
dne 12489
mp 12075 12484 12490
intro 12491
mp 12069 2311 2311
intro 12493
intro 12494
mp 12077 2311 12495
intro 12496
dne 12497
mp 12069 12492 12498
intro 12499
mp 12078 2311 2311
intro 12501
intro 12502
mp 12080 2311 12503
intro 12504
dne 12505
mp 12078 12500 12506
intro 12507
mp 12080 2311 7043
intro 12509
dne 12510
mp 587 12508 12511
intro 12512
mp 12081 12513 2311
mp 12113 2311 12514
intro 12515
gen 12516
mp 12083 12100 12517
intro 12518
dne 12519
gen 12520
gen 12521
gen 12522
gen 12523
mp 1393 12066 12524
intro 12525
= 174 132
imp 12527 89
all 12528
imp 12529 89
imp 1376 12238
imp 12530 12531
all 12532
all 12533
imp 12534 89
all 12535
imp 12536 89
imp 1130 12537
all 12538
spec 12538 5 2311
mp 3482 12540 3528
intro 12541
= 174 243
imp 12543 89
all 12544
imp 12545 89
imp 12546 12531
all 12547
all 12548
imp 12549 89
all 12550
imp 12551 89
imp 959 12552
imp 12538 12553
all 12554
imp 381 1348
all 12556
all 12557
imp 12558 89
all 12559
imp 12560 89
imp 3622 12561
ind 12538
= 0 305
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 303 12568
imp 12569 89
imp 10983 12570
imp 381 12571
all 12572
all 12573
spec 12559 0 2311
= 174 17
imp 12576 89
all 12577
imp 12578 89
spec 186 5 2311
= 406 0
imp 12581 89
all 12582
imp 12583 89
imp 102 5074
imp 12584 12585
= 244 17
imp 12587 89
all 12588
imp 12589 89
= 244 5
imp 12591 89
all 12592
imp 12593 89
imp 113 12594
imp 12590 12595
all 12596
spec 130 6 2311
spec 12597 0 12598
spec 12586 5 12599
mp 381 12600 2311
spec 102 5 2311
mp 3622 12601 12602
mp 12579 12580 12603
intro 12604
dne 12605
intro 12606
intro 12607
gen 12608
gen 12609
mp 12574 12575 12610
intro 12611
intro 12612
mp 12562 12563 12613
= 174 246
imp 12615 89
all 12616
imp 12617 89
imp 1408 1306
imp 12618 12619
all 12620
all 12621
imp 12622 89
all 12623
imp 12624 89
imp 11287 89
all 12626
imp 1376 89
all 12628
imp 12629 89
= 662 305
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 303 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
all 12640
spec 462 245 2311
spec 12641 132 12642
spec 12630 5 12643
imp 11353 12312
imp 468 12645
all 12646
all 12647
imp 12648 89
all 12649
imp 12650 89
* 243 245
s 12652
= 174 12653
imp 12654 89
all 12655
imp 12656 89
* 1 12653
+ 12658 17
= 5 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 12657 12664
imp 12665 89
imp 12413 12312
imp 599 12667
all 12668
all 12669
imp 12670 89
imp 12666 12671
imp 12672 89
imp 12673 89
all 12674
imp 2365 2623
imp 587 12676
all 12677
* 246 382
s 12679
= 174 12680
imp 12681 89
all 12682
imp 12683 89
* 1 12680
+ 12685 17
= 5 12686
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
imp 12684 12691
imp 12692 89
= 382 1401
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
imp 1399 12698
imp 12699 89
= 117 1401
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
imp 1399 12705
imp 12706 89
imp 12700 12707
imp 520 12708
all 12709
all 12710
imp 12711 89
imp 12693 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 2365 12717
imp 12678 12718
imp 3492 12719
= 435 382
imp 12721 89
all 12722
imp 12723 89
imp 1130 1976
imp 587 12725
all 12726
= 5 11868
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 11867 12732
imp 12733 89
= 469 11346
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 11344 12739
imp 12740 89
= 117 11346
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 11344 12746
imp 12747 89
imp 12741 12748
imp 1284 12749
all 12750
all 12751
imp 12752 89
imp 12734 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 2496 12758
imp 12727 12759
imp 12724 12760
all 12761
= 521 1292
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 1290 12767
imp 12768 89
imp 12769 1306
imp 1284 12770
all 12771
all 12772
imp 12773 89
imp 1280 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 1130 12779
imp 1273 12780
imp 919 12781
all 12782
all 12783
spec 1322 5 2311
spec 12784 117 12785
spec 12762 17 12786
spec 12720 1 12787
mp 1168 12788 2311
imp 2551 2623
imp 587 12790
spec 12791 1 2311
mp 587 12792 2311
= 133 382
imp 12794 89
all 12795
imp 12796 89
= 25 245
imp 12798 89
all 12799
imp 12800 89
imp 3235 113
imp 12801 12802
spec 130 1 2311
spec 129 117 12804
spec 12803 245 12805
mp 1172 12806 2311
mp 12797 12807 2311
mp 2496 12793 12808
intro 12809
intro 12810
gen 12811
mp 1175 12789 12812
= 1984 132
imp 12814 89
all 12815
imp 12816 89
imp 12147 113
imp 11493 12818
spec 129 382 12804
spec 12819 117 12820
* 243 469
s 12822
= 7 12823
imp 12824 89
all 12825
imp 12826 89
* 1 12823
+ 12828 5
= 521 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 12827 12834
imp 12835 89
= 8 521
imp 12837 89
all 12838
imp 12839 89
imp 12836 12840
= 8 662
imp 12842 89
all 12843
imp 12844 89
imp 1408 12845
all 12846
= 8 791
imp 12848 89
all 12849
imp 12850 89
imp 11856 12851
all 12852
all 12853
spec 1327 382 2311
spec 12854 245 12855
spec 12847 17 12856
spec 12841 1 12857
mp 11287 12858 2311
mp 2551 12821 12859
mp 12817 12860 2311
mp 1172 12813 12861
imp 11376 12707
imp 3644 12863
all 12864
all 12865
imp 12866 89
all 12867
imp 12868 89
spec 12867 1 2311
= 5 245
imp 12871 89
= 406 469
imp 12873 89
all 12874
imp 12875 89
= 382 11994
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 11993 12881
imp 12882 89
= 132 11994
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 11993 12888
imp 12889 89
imp 12883 12890
imp 12876 12891
= 245 11346
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 11344 12897
imp 12898 89
imp 12741 12899
imp 661 12900
all 12901
spec 12902 5 2311
spec 12892 1 12903
mp 599 12904 2311
* 266 791
s 12906
= 7 12907
imp 12908 89
all 12909
imp 12910 89
* 1 12907
+ 12912 5
= 1702 12913
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 12911 12918
imp 12919 89
imp 12920 12883
imp 12876 12921
imp 11400 12741
imp 661 12923
all 12924
spec 12925 5 2311
spec 12922 1 12926
mp 599 12927 2311
mp 11353 12928 2311
mp 12413 12905 12929
intro 12930
= 25 382
imp 12932 89
all 12933
imp 12934 89
spec 11495 245 11496
spec 6038 245 6039
mp 468 12937 2311
mp 12935 12936 12938
mp 12872 12939 2311
mp 599 12931 12940
mp 12312 2311 12941
intro 12942
* 6 521
s 12944
= 174 12945
imp 12946 89
all 12947
imp 12948 89
* 1 12945
+ 12950 17
= 132 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12949 12956
imp 12957 89
subst 1809 5 245 2311 4278
* 464 662
s 12960
= 7 12961
imp 12962 89
all 12963
imp 12964 89
* 1 12961
+ 12966 5
= 791 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12965 12972
imp 12973 89
* 991 521
s 12975
= 7 12976
imp 12977 89
all 12978
imp 12979 89
* 1 12976
+ 12981 5
= 132 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12980 12987
imp 12988 89
= 244 12961
imp 12990 89
all 12991
imp 12992 89
+ 12966 132
= 791 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
* 991 791
s 13002
= 2092 13003
imp 13004 89
all 13005
imp 13006 89
* 1 13003
+ 13008 245
= 1702 13009
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 13007 13014
imp 13015 89
= 7 13003
imp 13017 89
all 13018
imp 13019 89
+ 13008 5
= 1702 13021
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 13020 13026
imp 13027 89
imp 13028 3999
imp 13016 13029
* 2497 1702
s 13031
= 174 13032
imp 13033 89
all 13034
imp 13035 89
* 1 13032
+ 13037 17
= 1990 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13036 13043
imp 13044 89
= 7 13032
imp 13046 89
all 13047
imp 13048 89
+ 13037 5
= 1990 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 13049 13055
imp 13056 89
imp 13057 109
imp 13045 13058
all 13059
* 266 1990
s 13061
= 174 13062
imp 13063 89
all 13064
imp 13065 89
* 1 13062
+ 13067 17
= 2951 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13066 13073
imp 13074 89
= 7 13062
imp 13076 89
all 13077
imp 13078 89
+ 13067 5
= 2951 13080
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 13079 13085
imp 13086 89
imp 13087 109
imp 13075 13088
all 13089
all 13090
= 5457 334
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 332 13096
imp 13097 89
= 5457 346
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 345 13103
imp 13104 89
imp 13105 109
imp 13098 13106
all 13107
all 13108
all 13109
spec 359 662 2311
spec 13110 521 13111
spec 13091 245 13112
spec 13060 117 13113
spec 13030 1 13114
mp 13001 13115 2311
mp 12974 13116 2311
subst 12989 117 1 13117 2311
intro 13118
* 6 791
s 13120
= 174 13121
imp 13122 89
all 13123
imp 13124 89
* 1 13121
+ 13126 17
= 1702 13127
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
imp 13125 13132
imp 13133 89
refl 245
law 13135
subst 1977 245 5 12959 13136
subst 13134 5 245 13137 2311
mp 12974 13119 13138
subst 12958 245 5 12959 13139
mp 12312 2311 13140
intro 13141
mp 12872 12943 13142
intro 13143
dne 13144
intro 13145
intro 13146
gen 13147
gen 13148
mp 12648 12870 13149
intro 13150
intro 13151
mp 12670 2311 2311
intro 13153
intro 13154
mp 12672 2311 13155
intro 13156
dne 13157
mp 12670 13152 13158
intro 13159
mp 12666 2311 2311
intro 13161
intro 13162
mp 12672 2311 13163
intro 13164
dne 13165
mp 12666 13160 13166
intro 13167
mp 12673 13168 2311
mp 12869 2311 13169
intro 13170
gen 13171
mp 12675 12862 13172
intro 13173
dne 13174
mp 12651 2311 13175
intro 13176
gen 13177
mp 12627 12644 13178
intro 13179
dne 13180
mp 12625 2311 13181
intro 13182
gen 13183
mp 12536 7071 13184
intro 13185
dne 13186
intro 13187
= 25 173
imp 13189 89
all 13190
imp 13191 89
imp 191 113
imp 13192 13193
spec 129 198 12804
spec 13194 17 13195
spec 107 1 2311
mp 107 13196 13197
mp 959 13198 2311
mp 1130 13188 13199
intro 13200
intro 13201
gen 13202
mp 12555 12614 13203
mp 12539 12542 13204
intro 13205
intro 13206
intro 13207
gen 13208
gen 13209
gen 13210
gen 13211
mp 1361 12526 13212
intro 13213
mp 309 2311 2311
intro 13215
intro 13216
mp 311 2311 13217
intro 13218
dne 13219
+ 5 304
= 13221 132
spec 12799 304 2311
* 5 328
+ 17 13224
= 13225 1
refl 132
law 13227
subst 2624 132 305 2311 13228
spec 4505 304 4506
subst 13226 305 132 13229 13230
mp 13222 13223 13231
intro 13232
mp 12801 2311 13233
intro 13234
gen 13235
mp 308 13220 13236
intro 13237
dne 13238
intro 13239
gen 13240
gen 13241
gen 13242
gen 13243
mp 1328 13214 13244
intro 13245
* 6 245
s 13247
* 13248 1
* 12653 17
s 13250
= 13249 13251
imp 13252 89
all 13253
imp 13254 89
imp 923 13255
all 13256
imp 13257 89
all 13258
imp 209 973
imp 587 13260
all 13261
* 6 382
s 13263
* 13264 1
* 11274 17
s 13266
= 13265 13267
imp 13268 89
all 13269
imp 13270 89
imp 959 13271
all 13272
imp 13273 89
all 13274
imp 13275 89
imp 13262 13276
imp 1168 13277
spec 1236 17 2311
spec 13278 5 13279
mp 919 13280 2311
mp 1273 13281 2311
= 406 12653
imp 13283 89
all 13284
imp 13285 89
+ 12658 117
= 5 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13286 13292
imp 13293 89
imp 1376 12312
imp 599 13295
all 13296
all 13297
imp 13298 89
imp 13294 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
* 328 5
s 13305
* 327 245
+ 13307 17
* 13306 13308
+ 245 13309
= 13310 334
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 332 13315
imp 13316 89
* 12680 117
s 13318
* 12679 469
+ 13320 132
* 13319 13321
+ 469 13322
= 13323 1292
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
imp 1290 13328
imp 13329 89
imp 1299 13330
imp 1284 13331
all 13332
all 13333
imp 13334 89
imp 13317 13335
imp 13336 89
s 313
* 298 132
+ 13339 5
* 13338 13340
+ 132 13341
spec 13302 13342 2311
= 25 327
imp 13344 89
all 13345
imp 13346 89
imp 126 6037
spec 180 5 2311
spec 13348 298 13349
= 133 327
imp 13351 89
all 13352
imp 13353 89
imp 3235 126
imp 8638 13355
spec 3418 117 3419
spec 13356 298 13357
mp 8432 13358 2311
= 3464 327
imp 13360 89
all 13361
imp 13362 89
= 133 3463
imp 13364 89
all 13365
imp 13366 89
* 51 245
= 783 13368
imp 13369 89
all 13370
imp 13371 89
+ 13368 1
= 13373 5
imp 13374 89
all 13375
imp 13376 89
imp 13377 3235
imp 13372 13378
spec 3986 3432 3987
spec 13379 298 13380
= 117 3432
spec 4000 3432 4001
= 1 3463
spec 56 117 2311
refl 3432
law 13386
subst 13384 3432 117 13385 13387
mp 13382 13383 13388
mp 13367 13381 13389
= 435 266
imp 13391 89
all 13392
imp 13393 89
= 435 243
imp 13395 89
all 13396
imp 13397 89
= 13373 251
imp 13399 89
all 13400
imp 13401 89
imp 3235 13402
imp 13398 13403
= 435 246
imp 13405 89
all 13406
imp 13407 89
= 3423 541
imp 13409 89
all 13410
imp 13411 89
imp 113 13412
imp 13408 13413
all 13414
spec 3507 173 3508
spec 13415 117 13416
spec 13404 117 13417
spec 439 17 2311
mp 13394 13418 13419
mp 3311 13420 4071
mp 13363 13390 13421
mp 13354 13359 13422
mp 13347 13350 13423
mp 332 2311 13424
* 1 13340
+ 13426 132
* 13427 299
+ 13428 5
= 13342 13429
spec 13312 13427 2311
s 1251
* 13432 13308
+ 245 13433
* 1 13308
+ 13435 245
* 13436 328
+ 13437 17
= 13434 13438
* 12653 1
s 13440
* 12652 382
+ 13442 5
* 13441 13443
+ 382 13444
* 1 13443
+ 13446 382
* 13447 12653
+ 13448 5
= 13445 13449
all 13450
* 12680 1
s 13452
* 12679 17
+ 13454 5
* 13453 13455
+ 17 13456
* 1 13455
+ 13458 17
* 13459 12680
+ 13460 5
= 13457 13461
all 13462
all 13463
spec 1249 298 2311
spec 13464 132 13465
spec 13451 5 13466
spec 13439 1 13467
mp 13430 13431 13468
intro 13469
mp 13314 13425 13470
intro 13471
mp 13317 2311 13472
* 1286 1
= 13474 13322
imp 13475 89
all 13476
imp 13477 89
* 11831 1
= 13479 5
imp 13480 89
all 13481
imp 13482 89
+ 521 5
= 13484 11868
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 11867 13489
imp 13490 89
imp 13483 13491
imp 11875 13492
+ 13442 117
* 13251 13494
= 174 11877
imp 13496 89
all 13497
imp 13498 89
+ 11882 17
= 662 13500
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 13499 13505
imp 13506 89
* 11877 1
= 13508 5
imp 13509 89
all 13510
imp 13511 89
+ 662 5
= 13513 13500
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 13499 13518
imp 13519 89
imp 13512 13520
imp 13507 13521
all 13522
= 174 12421
imp 13524 89
all 13525
imp 13526 89
+ 12426 17
= 791 13528
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
imp 13527 13533
imp 13534 89
* 12421 1
= 13536 5
imp 13537 89
all 13538
imp 13539 89
+ 791 5
= 13541 13528
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 13527 13546
imp 13547 89
imp 13540 13548
imp 13535 13549
all 13550
all 13551
= 1702 334
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 332 13557
imp 13558 89
+ 1702 5
= 13560 334
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 332 13565
imp 13566 89
imp 1255 13567
imp 13559 13568
all 13569
all 13570
all 13571
spec 1269 382 2311
spec 13572 245 13573
spec 13552 5 13574
spec 13523 1 13575
spec 13493 13495 13576
mp 1299 13577 2311
= 13474 13319
imp 13579 89
all 13580
imp 13581 89
* 464 469
s 13583
* 13584 132
s 13585
= 13479 13586
imp 13587 89
all 13588
imp 13589 89
* 13586 5
= 13479 13591
imp 13592 89
all 13593
imp 13594 89
imp 13590 13595
= 13508 17
imp 13597 89
all 13598
imp 13599 89
= 13508 69
imp 13601 89
all 13602
imp 13603 89
imp 13600 13604
all 13605
spec 1115 13248 2311
spec 13606 13251 13607
spec 13596 13494 13608
* 6 469
s 13610
* 13611 1
= 13612 13586
imp 13613 89
all 13614
imp 13615 89
imp 4642 13616
spec 13617 5 2311
mp 1284 13618 2311
mp 13582 13609 13619
mp 13478 13578 13620
intro 13621
intro 13622
gen 13623
gen 13624
mp 13334 13473 13625
intro 13626
mp 13337 13343 13627
intro 13628
mp 13304 2311 13629
intro 13630
gen 13631
mp 13259 13282 13632
intro 13633
dne 13634
intro 13635
intro 13636
intro 13637
gen 13638
gen 13639
gen 13640
gen 13641
mp 1323 13246 13642
intro 13643
mp 332 2311 2311
intro 13645
intro 13646
mp 340 2311 13647
intro 13648
dne 13649
mp 332 2311 13650
mp 338 2311 2311
intro 13652
intro 13653
mp 340 2311 13654
intro 13655
dne 13656
+ 382 17
= 13658 13287
imp 13659 89
all 13660
imp 13661 89
= 13440 17
imp 13663 89
all 13664
+ 469 117
+ 12685 132
= 13666 13667
imp 13668 89
all 13669
imp 13670 89
* 8 12653
+ 13672 117
= 13658 13673
spec 13669 8 2311
* 18 12680
+ 13676 132
= 3822 13677
* 5 12653
+ 13679 117
refl 382
law 13681
subst 2936 382 13680 2311 13682
* 17 12680
+ 13684 132
+ 13685 1
= 13686 13677
* 12680 5
= 1 13688
refl 13440
law 13690
subst 13689 13440 17 2311 13691
subst 643 17 13440 13692 3387
+ 13685 13688
= 13694 1
* 1 9675
* 5 9675
+ 1072 117
+ 13697 13698
+ 5 13699
+ 3699 13700
+ 13696 13701
+ 1 13702
= 1 13677
= 13677 1
+ 13697 1072
+ 5 13706
+ 3699 13707
+ 13696 13708
+ 1 13709
+ 13710 117
* 245 382
* 5 13712
* 17 13712
* 17 382
+ 13714 13715
+ 17 13716
+ 383 13717
+ 13713 13718
+ 5 13719
+ 13720 132
= 13721 1
+ 13709 117
+ 1 13723
+ 13719 132
+ 5 13725
= 13726 8
= 13725 1
+ 13708 117
+ 13696 13729
+ 13718 132
+ 13713 13731
+ 13713 1
= 13732 13733
= 13731 1
+ 13707 117
+ 3699 13736
+ 13717 132
+ 383 13738
+ 383 1
= 13739 13740
= 13738 1
+ 13706 117
+ 5 13743
+ 13716 132
+ 17 13745
= 13746 25
+ 13716 1
+ 13715 1
+ 13714 13749
= 13748 13750
* 382 469
* 117 13752
+ 13753 5
+ 13754 1
+ 13753 8
= 13755 13756
all 13757
spec 23 13697 2311
spec 13758 1072 13759
spec 13751 117 13760
refl 13744
law 13762
subst 13747 13743 13699 13761 13763
+ 13717 1
+ 17 13748
= 13765 13766
+ 117 8
= 164 13768
all 13769
spec 23 5 2311
spec 13770 13706 13771
spec 13767 117 13772
subst 13742 13744 13700 13764 13773
refl 13737
law 13775
subst 13741 13736 13700 13774 13776
+ 13718 1
+ 383 13765
= 13778 13779
+ 9166 5
+ 13781 1
+ 9166 8
= 13782 13783
all 13784
spec 23 3699 2311
spec 13785 13707 13786
spec 13780 117 13787
subst 13735 13737 13701 13777 13788
refl 13730
law 13790
subst 13734 13729 13701 13789 13791
+ 13719 1
+ 13713 13778
= 13793 13794
* 17 13752
+ 13796 5
+ 13797 1
+ 13796 8
= 13798 13799
all 13800
spec 23 13696 2311
spec 13801 13708 13802
spec 13795 117 13803
subst 13728 13730 13702 13792 13804
refl 13724
law 13806
subst 13727 13723 13702 13805 13807
+ 13720 1
+ 5 13793
= 13809 13810
spec 23 1 2311
spec 22 13709 13812
spec 13811 117 13813
subst 13722 13724 13703 13808 13814
= 13677 3773
= 13676 1
+ 9675 245
+ 51 13818
* 13 13819
+ 5 17
+ 13712 382
+ 51 13822
* 13821 13823
= 13824 1
+ 13696 3699
+ 1 13826
+ 13827 13707
+ 13713 383
+ 5 13829
+ 13830 13717
= 13831 1
+ 13826 13707
+ 1 13833
+ 13829 13717
+ 5 13835
= 13836 8
+ 13829 1
+ 13713 13740
= 13838 13839
spec 13801 3699 13802
spec 13840 13707 13841
refl 13834
law 13843
subst 13837 13833 13709 13842 13844
+ 13830 1
+ 5 13838
= 13846 13847
spec 22 13826 13812
spec 13848 13707 13849
subst 13832 13834 13710 13845 13850
* 1 13819
* 5 13819
+ 13852 13853
* 5 13823
* 17 13823
+ 13855 13856
= 13857 1
+ 13827 13853
+ 13830 13856
= 13860 13846
= 13856 1
* 5 13818
+ 3105 13863
* 17 13822
+ 3103 13865
= 13866 1
+ 5 13863
+ 17 13865
= 13869 25
+ 13712 1
* 17 13871
+ 13714 70
= 13872 13873
* 117 8
+ 153 1104
= 13875 13876
all 13877
spec 74 5 2311
spec 13878 9675 13879
spec 13874 245 13880
refl 13868
law 13882
subst 13870 13863 13706 13881 13883
+ 1 13865
= 13866 13885
refl 13864
law 13887
subst 13886 3105 5 3106 13888
subst 13867 13868 13707 13884 13889
* 17 435
+ 3103 70
= 13891 13892
spec 13878 51 13879
spec 13893 13818 13894
subst 13862 13864 13707 13890 13895
refl 13859
law 13897
subst 13861 13853 13707 13896 13898
+ 1 13856
= 13857 13900
= 13855 1
* 1 13818
+ 52 13903
* 5 13822
+ 3105 13905
= 13906 1
+ 1 13903
+ 5 13905
= 13909 8
* 5 13871
+ 13713 59
= 13911 13912
spec 73 9675 4161
spec 13913 245 13914
refl 13908
law 13916
subst 13910 13903 13826 13915 13917
+ 1 13905
= 13906 13919
refl 13904
law 13921
subst 13920 52 1 4148 13922
subst 13907 13908 13827 13918 13923
spec 4160 13818 4162
subst 13902 13904 13827 13924 13925
refl 13854
law 13927
subst 13901 13852 13827 13926 13928
subst 13858 13859 13828 13899 13929
* 13821 1
+ 59 70
= 13931 13932
spec 80 1 2311
spec 79 5 13934
spec 13933 13819 13935
subst 13825 13854 13828 13930 13936
subst 13825 13828 13710 13851 13937
* 13 12653
* 13821 12680
= 13940 13931
= 12680 1
+ 13818 51
+ 13822 51
= 13944 1
+ 51 245
+ 9675 13946
+ 13712 435
+ 51 13871
= 13948 13949
+ 13752 8
+ 13752 1
+ 5 13952
= 13951 13953
all 13954
spec 34 9675 2311
spec 13955 51 13956
spec 13950 245 13957
+ 9675 10522
+ 382 51
+ 13712 13960
= 13961 13871
+ 1 382
= 1695 13963
spec 15 245 2311
spec 13964 51 13965
refl 13959
law 13967
subst 13962 10522 13946 13966 13968
+ 13822 1
+ 13712 1695
= 13970 13971
+ 13752 5
+ 13973 1
= 13974 13951
all 13975
spec 23 9675 2311
spec 13976 245 13977
spec 13972 51 13978
subst 13945 13959 13947 13969 13979
subst 13945 13947 13819 13958 13980
s 13818
= 1 13944
+ 13818 0
s 13984
+ 13822 0
s 13986
= 13987 198
add0 13818
law 13989
refl 13985
law 13991
subst 13988 13984 13818 13990 13992
addS 13818 0
law 13994
subst 13945 13985 13982 13993 13995
refl 13943
law 13997
subst 13983 13943 13982 13996 13998
= 12680 198
= 12679 1
* 6280 245
* 13946 382
= 14003 1
+ 245 9675
spec 13964 9675 13965
+ 13368 9675
* 51 382
+ 14008 13712
+ 1 13712
= 14009 14010
spec 56 245 2311
refl 14007
law 14013
subst 14011 13368 245 14012 14014
* 13946 1
+ 55 835
= 14016 14017
spec 6304 132 6305
spec 14018 245 14019
subst 14004 14007 14005 14015 14020
subst 14004 14005 13818 14006 14021
= 12679 5677
= 246 1
= 1 10522
= 10522 1
= 10180 198
add0 132
law 14028
refl 6316
law 14030
subst 14027 6315 132 14029 14031
addS 132 0
law 14033
subst 14026 6316 243 14032 14034
refl 6312
law 14036
subst 14025 6312 243 14035 14037
subst 14024 6312 6280 10525 14038
refl 12652
law 14040
subst 14023 243 6280 14039 14041
subst 14001 14002 13818 14022 14042
refl 12653
law 14044
subst 14000 12652 13818 14043 14045
subst 13942 13982 13943 13999 14046
subst 13942 13943 13819 13981 14047
refl 13939
law 14049
subst 13941 12653 13819 14048 14050
= 13676 12685
spec 4505 1 4506
refl 13672
law 14054
subst 14052 8 13 14053 14055
subst 13817 13939 13820 14051 14056
subst 13817 13820 13710 13938 14057
refl 13673
law 14059
subst 13816 13672 13710 14058 14060
subst 13705 13711 13703 13815 14061
subst 13704 13673 13703 14062 14060
+ 13700 13827
+ 13715 132
+ 13714 14065
+ 17 14066
+ 14067 13830
= 14068 1
+ 3699 13699
+ 13696 14070
+ 1 14071
+ 5 14072
+ 383 14066
+ 13713 14074
+ 5 14075
+ 17 14076
= 14077 1
+ 5 14071
+ 1 14079
+ 17 14075
+ 5 14081
= 14082 8
= 14081 1
+ 5 14070
+ 13696 14085
+ 17 14074
+ 13713 14087
= 14088 13733
+ 17 13740
+ 383 25
= 14090 14091
+ 5 118
= 13768 14093
all 14094
spec 34 5 2311
spec 14095 3699 14096
spec 14092 13699 14097
refl 14086
law 14099
subst 14089 14085 13701 14098 14100
+ 17 13733
+ 13713 25
= 14102 14103
spec 14095 13696 14096
spec 14104 14070 14105
subst 14084 14086 13702 14101 14106
refl 14080
law 14108
subst 14083 14079 13702 14107 14109
spec 14095 1 14096
spec 32 14071 14111
subst 14078 14080 13703 14110 14112
+ 13699 13827
+ 5 14114
+ 14066 13830
+ 17 14116
= 14117 25
= 14116 1
+ 3699 13698
+ 13696 14120
+ 1 14121
+ 13697 14122
+ 383 14065
+ 13713 14124
+ 5 14125
+ 13714 14126
= 14127 1
+ 13697 14121
+ 1 14129
+ 13714 14125
+ 5 14131
= 14132 8
= 14131 1
+ 13697 14120
+ 13696 14135
+ 13714 14124
+ 13713 14137
= 14138 13733
+ 13714 13740
+ 13714 1
+ 383 14141
= 14140 14142
+ 13753 1
+ 5 14144
= 13756 14145
all 14146
spec 34 13697 2311
spec 14147 3699 14148
spec 14143 13698 14149
refl 14136
law 14151
subst 14139 14135 14070 14150 14152
+ 13714 13733
+ 13713 14141
= 14154 14155
spec 14147 13696 14148
spec 14156 14120 14157
subst 14134 14136 14071 14153 14158
refl 14130
law 14160
subst 14133 14129 14071 14159 14161
+ 13714 8
+ 5 14141
= 14163 14164
spec 14147 1 14148
spec 14165 14121 14166
subst 14128 14130 14072 14162 14167
+ 13698 13827
+ 13697 14169
+ 14065 13830
+ 13714 14171
= 14172 14141
= 14171 1
+ 3699 117
+ 13696 14175
+ 1 14176
+ 1072 14177
+ 383 132
+ 13713 14179
+ 5 14180
+ 13715 14181
= 14182 1
+ 1072 14176
+ 1 14184
+ 13715 14180
+ 5 14186
= 14187 8
= 14186 1
+ 1072 14175
+ 13696 14190
+ 13715 14179
+ 13713 14192
= 14193 13733
+ 13715 13740
+ 383 13749
= 14195 14196
+ 10867 8
+ 10867 1
+ 5 14199
= 14198 14200
all 14201
spec 34 1072 2311
spec 14202 3699 14203
spec 14197 117 14204
refl 14191
law 14206
subst 14194 14190 14120 14205 14207
+ 13715 13733
+ 13713 13749
= 14209 14210
spec 14202 13696 14203
spec 14211 14175 14212
subst 14189 14191 14121 14208 14213
refl 14185
law 14215
subst 14188 14184 14121 14214 14216
+ 13715 8
+ 5 13749
= 14218 14219
spec 14202 1 14203
spec 14220 14176 14221
subst 14183 14185 14122 14217 14222
+ 117 13827
+ 1072 14224
+ 132 13830
+ 13715 14226
= 14227 13749
= 14226 1
+ 117 13826
+ 1 14230
+ 132 13829
+ 5 14232
= 14233 8
= 14232 1
+ 117 3699
+ 13696 14236
+ 132 383
+ 13713 14238
= 14239 13733
spec 3788 3699 3789
refl 14237
law 14242
subst 14240 14236 14175 14241 14243
+ 132 13733
+ 13713 133
= 14245 14246
+ 245 8
+ 5 783
= 14248 14249
all 14250
spec 34 117 2311
spec 14251 13696 14252
spec 14247 3699 14253
subst 14235 14237 14176 14244 14254
refl 14231
law 14256
subst 14234 14230 14176 14255 14257
spec 14251 1 14252
spec 10516 13826 14259
subst 14229 14231 14177 14258 14260
refl 14225
law 14262
subst 14228 14224 14177 14261 14263
+ 14065 1
+ 13715 133
= 14265 14266
+ 10867 5
+ 14268 1
= 14269 14198
all 14270
spec 23 1072 2311
spec 14271 117 14272
spec 14267 13827 14273
subst 14174 14225 14178 14264 14274
subst 14174 14178 14122 14223 14275
refl 14170
law 14277
subst 14173 14169 14122 14276 14278
+ 14066 1
+ 13714 14265
= 14280 14281
spec 13758 13698 13759
spec 14282 13827 14283
subst 14119 14170 14123 14279 14284
subst 14119 14123 14072 14168 14285
refl 14115
law 14287
subst 14118 14114 14072 14286 14288
+ 14067 1
+ 17 14280
= 14290 14291
spec 13770 13699 13771
spec 14292 13827 14293
subst 14069 14115 14073 14289 14294
subst 14069 14073 13703 14113 14295
+ 13700 13440
+ 14067 13688
= 14298 14290
= 13688 1
* 13819 1
* 13823 5
= 14302 1
* 13818 1
+ 55 14304
* 13822 5
+ 363 14306
= 14307 1
+ 1 14304
+ 5 14306
= 14310 8
= 14306 1
+ 9717 835
* 13712 5
+ 14314 4045
= 14315 1
+ 13696 835
+ 13713 4045
= 14318 13733
= 1744 5677
spec 66 245 2311
spec 14320 1 14321
refl 14317
law 14323
subst 14319 835 3699 14322 14324
+ 1 4045
= 14315 14326
= 14314 1
* 132 3699
* 245 383
= 14330 1
* 3676 245
* 1072 1
* 5 835
= 14333 14334
spec 85 132 5804
spec 14335 245 14336
* 721 245
* 3324 382
= 14339 5677
spec 9668 1 9669
refl 14338
law 14342
subst 14340 721 3676 14341 14343
= 1 14339
spec 10795 1 10796
spec 9702 245 14346
subst 14345 14338 14329 14347 14343
subst 14331 14338 14332 14344 14348
subst 14331 14332 13696 14337 14349
* 245 4045
= 14351 835
refl 9718
law 14353
subst 14352 835 3699 14322 14354
* 13712 1
* 245 1744
= 14356 14357
spec 10795 245 10796
spec 14358 1 14359
subst 14328 9718 14329 14355 14360
subst 14328 14329 13696 14350 14361
refl 14313
law 14363
subst 14327 9717 13696 14362 14364
subst 14316 14317 13826 14325 14365
* 13822 1
+ 14356 1744
= 14367 14368
* 13973 1
* 13752 1
+ 14371 59
= 14370 14372
all 14373
spec 80 9675 2311
spec 14374 245 14375
spec 14369 1 14376
subst 14312 14313 13826 14366 14377
refl 14309
law 14379
subst 14311 14304 13826 14378 14380
+ 1 14306
= 14307 14382
refl 14305
law 14384
subst 14383 55 1 4561 14385
subst 14308 14309 13827 14381 14386
* 13823 1
+ 55 14367
= 14388 14389
spec 6304 13818 6305
spec 14390 1 14391
subst 14303 14305 13827 14387 14392
= 13688 64
subst 14394 12653 13819 14048 13691
subst 14300 14301 13827 14393 14395
refl 14297
law 14397
subst 14299 13440 13827 14396 14398
+ 1 13688
= 13694 14400
= 13685 1
= 13685 3773
= 13684 1
= 13684 70
refl 13679
law 14406
subst 14405 12653 13819 14048 14407
subst 14404 13853 13707 13896 14408
refl 13680
law 14410
subst 14403 13679 13707 14409 14411
subst 14402 13736 13700 13774 14412
+ 13680 13440
refl 14414
law 14415
subst 14401 13680 13700 14413 14416
subst 13695 14297 14064 14399 14417
subst 13695 14064 13703 14296 14418
subst 13695 13703 13673 14063 14419
subst 13687 13440 17 13693 14420
subst 13678 13680 382 13683 14421
mp 13674 13675 14422
intro 14423
mp 13671 2311 14424
intro 14425
gen 14426
mp 13665 2311 14427
intro 14428
dne 14429
mp 13662 2311 14430
intro 14431
gen 14432
mp 337 13657 14433
intro 14434
dne 14435
mp 1260 13651 14436
intro 14437
intro 14438
intro 14439
gen 14440
gen 14441
gen 14442
gen 14443
gen 14444
mp 1270 13644 14445
intro 14446
* 603 887
+ 117 14448
= 14449 1
* 1 6130
* 1 3770
* 117 117
* 17 14453
* 1 14454
+ 17 3770
+ 5 14456
+ 14455 14457
+ 14452 14458
+ 14451 14459
+ 64 14460
* 5 887
+ 14462 117
* 14463 243
+ 14464 17
= 1 14465
= 14465 1
+ 14455 14456
+ 14452 14468
+ 14451 14469
+ 64 14470
+ 14471 5
* 5 6135
* 132 132
* 117 14474
* 5 14475
+ 117 4562
+ 14476 14477
+ 9672 14478
+ 14473 14479
+ 5780 14480
+ 14481 17
= 14482 1
+ 14470 5
+ 64 14484
+ 14480 17
+ 5780 14486
+ 5780 1
= 14487 14488
= 14486 1
+ 14469 5
+ 14451 14491
+ 14479 17
+ 14473 14493
+ 14473 1
= 14494 14495
= 14493 1
+ 14468 5
+ 14452 14498
+ 14478 17
+ 9672 14500
+ 9672 1
= 14501 14502
= 14500 1
+ 14456 5
+ 14455 14505
+ 14477 17
+ 14476 14507
+ 14476 1
= 14508 14509
= 14507 1
+ 5 3770
+ 17 14512
+ 117 25
+ 17 118
= 14514 14515
spec 10517 5 10518
spec 14516 3770 14517
+ 3770 5
+ 17 14519
+ 4562 17
+ 117 14521
= 14522 118
+ 4562 1
+ 1 4562
= 14524 14525
spec 15 3770 2311
spec 14526 5 14527
refl 14520
law 14529
subst 14523 14519 14512 14528 14530
+ 14477 1
+ 117 14524
= 14532 14533
spec 10535 3770 10536
spec 14534 5 14535
subst 14511 14520 14513 14531 14536
subst 14511 14513 14457 14518 14537
refl 14506
law 14539
subst 14510 14505 14457 14538 14540
+ 14478 1
+ 14476 14532
= 14542 14543
* 245 245
* 132 14545
* 17 14546
+ 14547 5
+ 14548 1
+ 14547 8
= 14549 14550
all 14551
spec 23 14455 2311
spec 14552 14456 14553
spec 14544 5 14554
subst 14504 14506 14458 14541 14555
refl 14499
law 14557
subst 14503 14498 14458 14556 14558
+ 14479 1
+ 9672 14542
= 14560 14561
* 17 9675
+ 14563 5
+ 14564 1
+ 14563 8
= 14565 14566
all 14567
spec 23 14452 2311
spec 14568 14468 14569
spec 14562 5 14570
subst 14497 14499 14459 14559 14571
refl 14492
law 14573
subst 14496 14491 14459 14572 14574
+ 14480 1
+ 14473 14560
= 14576 14577
* 17 1434
+ 14579 5
+ 14580 1
+ 14579 8
= 14581 14582
all 14583
spec 23 14451 2311
spec 14584 14469 14585
spec 14578 5 14586
subst 14490 14492 14460 14575 14587
refl 14485
law 14589
subst 14489 14484 14460 14588 14590
+ 14481 1
+ 5780 14576
= 14592 14593
+ 14519 1
+ 3770 8
= 14595 14596
all 14597
spec 23 64 2311
spec 14598 14470 14599
spec 14594 5 14600
subst 14483 14485 14461 14591 14601
= 14465 42
= 14464 1
+ 14452 17
+ 64 14605
* 14606 3784
+ 9672 117
+ 5780 14608
* 14609 6280
= 14610 1
+ 64 14451
+ 14612 14469
+ 5780 14473
+ 14614 1
+ 5780 14495
= 14615 14616
spec 14598 14451 14599
spec 14617 14469 14618
* 64 3784
* 14605 3784
+ 14620 14621
* 5780 6280
* 14608 6280
+ 14623 14624
= 14625 1
+ 14612 14621
+ 14614 14624
= 14628 14615
= 14624 1
+ 14452 14455
+ 14631 14456
+ 9672 14476
+ 14633 1
+ 9672 14509
= 14634 14635
spec 14568 14455 14569
spec 14636 14456 14637
* 14452 3784
* 17 3784
+ 14639 14640
* 9672 6280
* 117 6280
+ 14642 14643
= 14644 1
+ 14631 14640
+ 14633 14643
= 14647 14634
= 14643 1
+ 3103 3770
+ 3242 4562
= 14651 14525
refl 14650
law 14653
subst 14652 3103 17 3272 14654
* 117 435
+ 3242 1104
= 14656 14657
* 132 8
+ 896 721
= 14659 14660
all 14661
spec 74 17 2311
spec 14662 51 14663
spec 14658 117 14664
subst 14649 14650 14456 14655 14665
refl 14646
law 14667
subst 14648 14640 14456 14666 14668
+ 1 14643
= 14644 14670
= 14642 1
* 14452 51
* 14452 117
+ 14673 14674
* 9672 51
* 9672 132
+ 14676 14677
= 14678 1
+ 14452 14674
+ 9672 14677
= 14681 14502
= 14677 1
* 3770 117
* 1 14684
* 4562 132
* 5 14686
= 14687 59
* 4562 1
* 117 721
= 14689 14690
all 10426
spec 86 17 2311
spec 14692 117 14693
spec 14691 117 14694
refl 14685
law 14696
subst 14688 14684 14454 14695 14697
* 9672 1
* 5 14689
= 14699 14700
spec 85 3770 5804
spec 14701 117 14702
subst 14683 14685 14455 14698 14703
refl 14680
law 14705
subst 14682 14674 14455 14704 14706
+ 1 14677
= 14678 14708
spec 53 14452 2311
refl 14675
law 14711
subst 14709 14673 14452 14710 14712
subst 14679 14680 14631 14707 14713
* 9672 435
+ 14676 14699
= 14715 14716
* 14563 8
* 14563 5
* 14563 1
+ 14719 14720
= 14718 14721
all 14722
spec 74 14452 2311
spec 14723 51 14724
spec 14717 117 14725
subst 14672 14675 14631 14714 14726
refl 14641
law 14728
subst 14671 14639 14631 14727 14729
subst 14645 14646 14632 14669 14730
* 14608 1
+ 14699 1104
= 14732 14733
* 14564 1
+ 14720 59
= 14735 14736
all 14737
spec 80 14452 2311
spec 14738 17 14739
spec 14734 3784 14740
subst 14630 14641 14632 14731 14741
subst 14630 14632 14469 14638 14742
refl 14627
law 14744
subst 14629 14621 14469 14743 14745
+ 1 14624
= 14625 14747
= 14623 1
* 64 51
* 64 117
+ 14750 14751
* 5780 51
* 5780 132
+ 14753 14754
= 14755 1
+ 64 14751
+ 5780 14754
= 14758 14488
* 5780 1
* 5 70
= 14760 14761
spec 85 5 5804
spec 14762 117 14763
refl 14757
law 14765
subst 14759 14751 14451 14764 14766
+ 1 14754
= 14755 14768
spec 53 64 2311
refl 14752
law 14771
subst 14769 14750 64 14770 14772
subst 14756 14757 14612 14767 14773
* 5780 435
+ 14753 14760
= 14775 14776
* 3770 8
* 3770 5
* 3770 1
+ 14779 14780
= 14778 14781
all 14782
spec 74 64 2311
spec 14783 51 14784
spec 14777 117 14785
subst 14749 14752 14612 14774 14786
refl 14622
law 14788
subst 14748 14620 14612 14787 14789
subst 14626 14627 14613 14746 14790
* 14609 1
+ 14760 14732
= 14792 14793
* 14519 1
+ 14780 59
= 14795 14796
all 14797
spec 80 64 2311
spec 14798 14605 14799
spec 14794 3784 14800
subst 14611 14622 14613 14791 14801
subst 14611 14613 14471 14619 14802
* 14606 266
* 14609 243
= 14805 14792
refl 14804
law 14807
subst 14806 266 3784 6329 14808
* 1 243
= 14464 14810
= 14463 1
+ 64 14452
+ 14813 17
+ 5780 9672
+ 14815 1
+ 5780 14502
= 14816 14817
spec 14598 14452 14599
spec 14818 17 14819
= 14463 3822
= 14462 1
* 1 14512
* 5 25
+ 5780 59
= 14824 14825
spec 73 5 4161
spec 14826 3770 14827
= 14462 59
= 887 1
= 887 42
refl 1239
law 14832
subst 14831 924 3770 3777 14833
subst 14830 14519 14512 14528 14834
refl 1242
law 14836
subst 14829 1239 14512 14835 14837
subst 14822 14823 14813 14828 14838
refl 1243
law 14840
subst 14821 1242 14813 14839 14841
subst 14812 14814 14606 14820 14842
refl 1244
law 14844
subst 14811 1243 14606 14843 14845
subst 14604 14804 14607 14809 14846
subst 14604 14607 14471 14803 14847
refl 1245
law 14849
subst 14603 1244 14471 14848 14850
subst 14467 14472 14461 14602 14851
subst 14466 1245 14461 14852 14850
+ 14455 14512
+ 14452 14854
+ 14451 14855
+ 64 14856
+ 17 14857
+ 17 4562
+ 14476 14859
+ 9672 14860
+ 14473 14861
+ 5780 14862
+ 117 14863
= 14864 1
+ 17 14856
+ 64 14866
+ 117 14862
+ 5780 14868
= 14869 14488
= 14868 1
+ 17 14855
+ 14451 14872
+ 117 14861
+ 14473 14874
= 14875 14495
= 14874 1
+ 17 14854
+ 14452 14878
+ 117 14860
+ 9672 14880
= 14881 14502
= 14880 1
+ 14455 14513
+ 117 14859
+ 14476 14885
= 14886 14509
refl 14884
law 14888
subst 14887 14513 14457 14518 14889
+ 117 14509
+ 14476 118
= 14891 14892
spec 10517 14455 10518
spec 14893 14512 14894
subst 14883 14884 14458 14890 14895
refl 14879
law 14897
subst 14882 14878 14458 14896 14898
+ 117 14502
+ 9672 118
= 14900 14901
spec 10517 14452 10518
spec 14902 14854 14903
subst 14877 14879 14459 14899 14904
refl 14873
law 14906
subst 14876 14872 14459 14905 14907
+ 117 14495
+ 14473 118
= 14909 14910
spec 10517 14451 10518
spec 14911 14855 14912
subst 14871 14873 14460 14908 14913
refl 14867
law 14915
subst 14870 14866 14460 14914 14916
+ 117 14488
+ 5780 118
= 14918 14919
spec 10517 64 10518
spec 14920 14856 14921
subst 14865 14867 14461 14917 14922
= 14449 118
= 14448 1
+ 1 568
+ 51 14926
* 14927 14512
+ 5 3853
+ 51 14929
* 14930 14859
= 14931 1
+ 14451 14631
+ 64 14933
+ 14512 14934
+ 14473 14633
+ 5780 14936
+ 14859 14937
= 14938 1
+ 14455 3770
+ 14452 14940
+ 14451 14941
+ 64 14942
+ 5 14943
+ 14476 4562
+ 9672 14945
+ 14473 14946
+ 5780 14947
+ 17 14948
= 14949 1
+ 5 14942
+ 64 14951
+ 17 14947
+ 5780 14953
= 14954 14488
= 14953 1
+ 5 14941
+ 14451 14957
+ 17 14946
+ 14473 14959
= 14960 14495
= 14959 1
+ 5 14940
+ 14452 14963
+ 17 14945
+ 9672 14965
= 14966 14502
+ 17 14509
+ 14476 25
= 14968 14969
spec 14095 14455 14096
spec 14970 3770 14971
refl 14964
law 14973
subst 14967 14963 14854 14972 14974
+ 17 14502
+ 9672 25
= 14976 14977
spec 14095 14452 14096
spec 14978 14940 14979
subst 14962 14964 14855 14975 14980
refl 14958
law 14982
subst 14961 14957 14855 14981 14983
+ 17 14495
+ 14473 25
= 14985 14986
spec 14095 14451 14096
spec 14987 14941 14988
subst 14956 14958 14856 14984 14989
refl 14952
law 14991
subst 14955 14951 14856 14990 14992
+ 17 14488
+ 5780 25
= 14994 14995
spec 14095 64 14096
spec 14996 14942 14997
subst 14950 14952 14857 14993 14998
+ 3770 14934
+ 5 15000
+ 4562 14937
+ 17 15002
= 15003 25
= 15002 1
+ 3770 14933
+ 64 15006
+ 4562 14936
+ 5780 15008
= 15009 14488
= 15008 1
+ 3770 14631
+ 14451 15012
+ 4562 14633
+ 14473 15014
= 15015 14495
= 15014 1
+ 3770 14455
+ 14452 15018
+ 4562 14476
+ 9672 15020
= 15021 14502
spec 14526 14455 14527
refl 15019
law 15024
subst 15022 15018 14940 15023 15025
+ 4562 14502
+ 9672 14524
= 15027 15028
+ 9675 8
+ 9675 1
+ 5 15031
= 15030 15032
all 15033
spec 34 3770 2311
spec 15034 14452 15035
spec 15029 14455 15036
subst 15017 15019 14941 15026 15037
refl 15013
law 15039
subst 15016 15012 14941 15038 15040
+ 4562 14495
+ 14473 14524
= 15042 15043
spec 15034 14451 15035
spec 15044 14631 15045
subst 15011 15013 14942 15041 15046
refl 15007
law 15048
subst 15010 15006 14942 15047 15049
+ 4562 14488
+ 5780 14524
= 15051 15052
spec 15034 64 15035
spec 15053 14933 15054
subst 15005 15007 14943 15050 15055
refl 15001
law 15057
subst 15004 15000 14943 15056 15058
+ 14859 1
+ 17 14524
= 15060 15061
spec 13770 3770 13771
spec 15062 14934 15063
subst 14939 15001 14944 15059 15064
subst 14939 14944 14857 14999 15065
* 51 14512
* 14926 14512
+ 15067 15068
* 51 14859
* 14929 14859
+ 15070 15071
= 15072 1
+ 14512 15068
+ 14859 15071
= 15075 15060
= 15071 1
+ 14451 14455
+ 14813 15078
+ 14473 14476
+ 14815 15080
= 15081 1
+ 14452 15078
+ 64 15083
+ 9672 15080
+ 5780 15085
= 15086 14488
+ 9672 14495
+ 14473 14502
= 15088 15089
+ 14563 1
+ 5 15091
= 14566 15092
all 15093
spec 34 14452 2311
spec 15094 14451 15095
spec 15090 14455 15096
refl 15084
law 15098
subst 15087 15083 14933 15097 15099
spec 14818 15078 14819
subst 15082 15084 14934 15100 15101
* 568 14512
+ 14823 15103
* 5 14859
* 3853 14859
+ 15105 15106
= 15107 1
+ 14813 15103
+ 14815 15106
= 15110 14816
= 15106 1
* 568 5
* 568 3770
+ 15113 15114
* 3853 17
* 3853 4562
+ 15116 15117
= 15118 1
+ 14451 15114
+ 14473 15117
= 15121 14495
= 15117 1
* 117 3770
* 1 15124
* 132 4562
* 5 15126
= 15127 59
= 15126 1
* 924 117
* 886 132
= 15131 3676
refl 15130
law 15133
subst 15132 924 3770 3777 15134
= 1 15131
* 886 1
* 132 1104
= 15137 15138
spec 9703 17 9704
spec 15139 117 15140
subst 15136 15130 15124 15141 15134
subst 15129 15130 14684 15135 15142
subst 15129 14684 14454 14695 15143
refl 15125
law 15145
subst 15128 15124 14454 15144 15146
spec 10415 3770 10416
subst 15123 15125 14455 15147 15148
refl 15120
law 15150
subst 15122 15114 14455 15149 15151
+ 1 15117
= 15118 15153
= 15116 1
* 1 153
* 5 151
= 15157 59
refl 15156
law 15159
subst 15158 153 6130 6142 15160
spec 10415 5 10416
subst 15155 15156 14451 15161 15162
refl 15115
law 15164
subst 15154 15113 14451 15163 15165
subst 15119 15120 15078 15152 15166
* 3853 25
+ 15116 10413
= 15168 15169
* 3863 8
* 3863 5
* 3863 1
+ 15172 15173
= 15171 15174
all 15175
spec 74 568 2311
spec 15176 5 15177
spec 15170 3770 15178
subst 15112 15115 15078 15167 15179
refl 15109
law 15181
subst 15111 15103 15078 15180 15182
+ 1 15106
= 15107 15184
refl 15104
law 15186
subst 15185 14823 14813 14828 15187
subst 15108 15109 15079 15183 15188
* 14929 1
+ 59 10413
= 15190 15191
spec 79 568 13934
spec 15192 14512 15193
subst 15077 15104 15079 15189 15194
subst 15077 15079 14934 15102 15195
refl 15074
law 15197
subst 15076 15068 14934 15196 15198
+ 1 15071
= 15072 15200
= 15070 1
* 51 3770
+ 363 15203
* 51 4562
+ 3422 15205
= 15206 1
+ 5 15203
+ 17 15205
= 15209 25
spec 56 3770 2311
refl 15208
law 15212
subst 15210 15203 3770 15211 15213
+ 1 15205
= 15206 15215
refl 15204
law 15217
subst 15216 363 5 3451 15218
subst 15207 15208 14512 15214 15219
* 51 25
+ 3422 55
= 15221 15222
* 51 8
+ 363 55
= 15224 15225
all 15226
spec 74 51 2311
spec 15227 5 15228
spec 15223 3770 15229
subst 15202 15204 14512 15220 15230
refl 15069
law 15232
subst 15201 15067 14512 15231 15233
subst 15073 15074 14935 15199 15234
* 14930 1
+ 55 15190
= 15236 15237
spec 6304 14926 6305
spec 15238 14512 15239
subst 14932 15069 14935 15235 15240
subst 14932 14935 14857 15066 15241
* 14927 1239
* 14930 887
= 15244 15236
refl 15243
law 15246
subst 15245 1239 14512 14835 15247
* 1 887
= 14448 15249
= 603 1
+ 14926 51
+ 14929 51
= 15253 1
+ 51 568
+ 1 15255
+ 5 435
+ 51 8
= 15257 15258
spec 34 1 2311
spec 33 51 15260
spec 15259 568 15261
+ 568 51
+ 1 15263
+ 3853 51
+ 5 15265
= 15266 8
+ 1 3853
= 3854 15268
spec 15 568 2311
spec 15269 51 15270
refl 15264
law 15272
subst 15267 15263 15255 15271 15273
+ 14929 1
+ 5 3854
= 15275 15276
spec 22 568 13812
spec 15277 51 15278
subst 15254 15264 15256 15274 15279
subst 15254 15256 14927 15262 15280
s 14926
= 1 15253
+ 14926 0
s 15284
+ 14929 0
s 15286
= 15287 198
add0 14926
law 15289
refl 15285
law 15291
subst 15288 15284 14926 15290 15292
addS 14926 0
law 15294
subst 15254 15285 15282 15293 15295
refl 15252
law 15297
subst 15283 15252 15282 15296 15298
= 603 198
= 251 1
* 3784 1
* 6280 5
= 15303 1
+ 55 1104
+ 363 896
= 15306 1
+ 1 1104
+ 5 896
= 15309 8
refl 15308
law 15311
subst 15310 1104 568 10419 15312
+ 1 896
= 15306 15314
refl 15305
law 15316
subst 15315 55 1 4561 15317
subst 15307 15308 14926 15313 15318
spec 6300 1 6306
subst 15304 15305 14926 15319 15320
= 251 64
refl 271
law 15323
subst 15322 266 3784 6329 15324
subst 15301 15302 14926 15321 15325
refl 1238
law 15327
subst 15300 271 14926 15326 15328
subst 15251 15282 15252 15299 15329
subst 15251 15252 14927 15281 15330
refl 1240
law 15332
subst 15250 1238 14927 15331 15333
subst 14925 15243 14928 15248 15334
subst 14925 14928 14857 15242 15335
refl 1241
law 15337
subst 14924 1240 14857 15336 15338
subst 14450 14858 14461 14923 15339
subst 14450 14461 1245 14853 15340
gen 15341
gen 15342
gen 15343
gen 15344
mp 1250 14447 15345
intro 15346
imp 959 13255
all 15348
imp 15349 89
all 15350
imp 15351 89
imp 209 15352
all 15353
spec 15353 1 2311
mp 97 15355 4232
intro 15356
imp 283 13255
all 15358
imp 15359 89
all 15360
imp 15361 89
imp 239 15362
imp 15353 15363
all 15364
imp 5060 1228
all 15366
imp 15367 89
all 15368
imp 15369 89
imp 102 15370
ind 15353
* 6 117
s 15373
* 15374 1
* 299 0
s 15376
= 15375 15377
imp 15378 89
all 15379
imp 15380 89
imp 5060 15381
all 15382
spec 15368 0 2311
mp 15383 15384 5087
intro 15385
intro 15386
mp 15371 15372 15387
spec 13194 5 13195
mp 107 15389 13197
mp 239 15390 2311
mp 209 2311 15391
* 12680 17
s 15393
= 13265 15394
imp 15395 89
all 15396
imp 15397 89
imp 4758 15398
all 15399
imp 15400 89
all 15401
imp 15402 89
* 1184 5
= 15404 13441
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
* 1286 5
= 15411 13453
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 923 15418
imp 3311 15419
imp 12678 15420
imp 3492 15421
imp 2496 1976
imp 587 15423
all 15424
* 1363 5
s 13479
= 15426 15427
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 239 15434
imp 12801 15435
imp 15425 15436
imp 12724 15437
all 15438
= 435 469
imp 15440 89
all 15441
imp 15442 89
imp 1172 2935
imp 587 15444
all 15445
* 1395 5
* 11976 1
s 15448
= 15447 15449
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 239 15456
imp 1179 15457
imp 15446 15458
imp 15443 15459
all 15460
all 15461
spec 1200 117 2311
spec 15462 17 15463
spec 15439 17 15464
spec 15422 5 15465
mp 1168 15466 2311
mp 1175 15467 2311
mp 3307 15468 3350
mp 1416 15469 2311
* 13584 17
s 15471
= 13612 15472
imp 15473 89
all 15474
imp 15475 89
imp 4773 15476
all 15477
imp 15478 89
all 15479
imp 15480 89
= 7 464
imp 15482 89
all 15483
imp 15484 89
* 12945 1
* 12976 17
s 15487
= 15486 15488
imp 15489 89
all 15490
imp 15491 89
imp 15485 15492
all 15493
imp 15494 89
all 15495
imp 15496 89
* 132 15472
+ 15498 17
* 13584 15499
s 15500
= 13612 15501
imp 15502 89
all 15503
imp 15504 89
imp 4773 15505
all 15506
* 17 13441
+ 15508 1
spec 15495 15509 2311
* 1395 1
= 15511 5
imp 15512 89
all 15513
imp 15514 89
s 13688
* 13319 15516
* 117 15516
+ 15518 5
* 12680 15519
s 15520
= 1 15501
* 13584 1
s 15523
* 132 15524
+ 15525 1
* 13584 15526
s 15527
* 13586 15524
= 15528 15529
* 12976 1
s 15531
* 5 15532
+ 15533 1
* 12976 15534
s 15535
* 12976 5
s 15537
* 15538 15532
= 15536 15539
all 15540
spec 1211 12680 2311
spec 15541 117 15542
spec 15530 5 15543
refl 15521
law 15545
subst 15522 15521 15517 15544 15546
imp 974 89
* 13586 15472
= 13612 15549
imp 15550 89
all 15551
imp 15552 89
* 12976 245
s 15554
= 15511 15555
imp 15556 89
all 15557
imp 15558 89
* 15555 5
= 15511 15560
imp 15561 89
all 15562
imp 15563 89
imp 15559 15564
= 13536 17
imp 15566 89
all 15567
imp 15568 89
= 13536 69
imp 15570 89
all 15571
imp 15572 89
imp 15569 15573
all 15574
* 198 382
s 15576
spec 1115 15577 2311
spec 15575 13319 15578
spec 15565 15516 15579
= 15486 15555
imp 15581 89
all 15582
imp 15583 89
imp 4642 15584
spec 15585 1 2311
spec 215 1 2311
spec 214 132 15587
spec 1118 1 2311
spec 1117 132 15589
mp 4773 15590 2311
mp 2365 15588 15591
mp 15548 15592 2311
mp 895 15586 15593
mp 13616 15580 15594
mp 15553 2311 15595
intro 15596
* 12976 117
s 15598
* 15555 15599
= 15486 15600
imp 15601 89
all 15602
imp 15603 89
subst 2142 1 132 2311 3101
* 464 521
s 15606
* 15607 1
= 15608 5
imp 15609 89
all 15610
imp 15611 89
* 15516 13319
= 1 15549
* 13586 1
* 1 13586
= 15615 15616
spec 66 13319 2311
spec 15617 15516 15618
refl 15517
law 15620
subst 15614 15517 15613 15619 15621
* 11946 1
= 15623 15472
imp 15624 89
all 15625
imp 15626 89
= 15608 15599
imp 15628 89
all 15629
imp 15630 89
* 15599 5
= 15608 15632
imp 15633 89
all 15634
imp 15635 89
imp 15631 15636
* 991 662
s 15638
* 15639 1
= 15640 17
imp 15641 89
all 15642
imp 15643 89
= 15640 69
imp 15645 89
all 15646
imp 15647 89
imp 15644 15648
all 15649
spec 1115 11917 2311
spec 15650 15516 15651
spec 15637 13319 15652
* 11917 17
= 15654 15516
spec 15625 17 2311
mp 15655 15656 2311
intro 15657
mp 15627 15653 15658
subst 15612 15613 15517 15622 15659
subst 15604 132 1 15605 15660
mp 15553 2311 15661
intro 15662
mp 15548 15597 15663
intro 15664
dne 15665
subst 15515 15517 15521 15547 15666
intro 15667
gen 15668
mp 15507 15510 15669
intro 15670
mp 15497 2311 15671
intro 15672
gen 15673
mp 15407 2311 15674
intro 15675
dne 15676
mp 15481 2311 15677
intro 15678
gen 15679
mp 15410 15470 15680
intro 15681
dne 15682
mp 15403 2311 15683
intro 15684
gen 15685
mp 15351 15392 15686
intro 15687
dne 15688
intro 15689
intro 15690
gen 15691
mp 15365 15388 15692
mp 15354 15357 15693
intro 15694
intro 15695
gen 15696
gen 15697
mp 1237 15347 15698
intro 15699
* 17 6096
+ 15701 5
* 117 15702
s 15703
= 15704 1
* 17 17
* 5 15706
* 1 15707
+ 822 5780
+ 15708 15709
+ 51 15710
s 924
* 15712 6096
= 1 15713
= 15713 1
+ 51 5780
+ 51 822
* 15716 15717
+ 51 3770
* 15719 6131
= 15720 1
+ 15708 5780
+ 15717 15722
* 5 14454
+ 15724 3770
+ 6131 15725
= 15726 1
+ 822 15722
+ 51 15728
+ 6130 15725
+ 51 15730
= 15731 435
+ 15724 1
+ 6130 15733
+ 6130 1
+ 15724 15735
= 15734 15736
+ 6135 8
+ 5 6136
= 15738 15739
all 15740
spec 34 822 2311
spec 15741 15708 15742
spec 15737 5780 15743
refl 15729
law 15745
subst 15732 15728 15710 15744 15746
+ 6131 1
+ 51 15735
= 15748 15749
+ 4499 1
= 15751 15258
all 15752
spec 23 51 2311
spec 15753 822 15754
spec 15750 15722 15755
subst 15727 15729 15711 15747 15756
* 51 15717
* 5780 15717
+ 15758 15759
* 51 6131
* 3770 6131
+ 15761 15762
= 15763 1
+ 15717 15759
+ 6131 15762
= 15766 15748
= 15762 1
+ 5780 15708
+ 3770 1
+ 1 3770
= 15770 15771
spec 15 5780 2311
spec 15772 15708 15773
* 5780 822
+ 14753 15775
* 3770 51
* 3770 6130
+ 15777 15778
= 15779 1
+ 5780 15775
+ 3770 15778
= 15782 15770
= 15778 1
* 1 15706
* 5 15785
* 5 14453
* 17 15787
= 15788 1
* 64 15706
spec 14762 15706 14763
* 59 15706
* 69 14453
* 1 14453
= 15793 15794
= 70 822
spec 66 5 2311
spec 15796 1 15797
refl 15792
law 15799
subst 15795 59 64 15798 15800
= 1 15793
spec 9688 1 9689
spec 84 15706 15803
subst 15802 15792 15786 15804 15800
subst 15789 15792 15790 15801 15805
subst 15789 15790 15708 15791 15806
* 17 822
* 5 15808
* 117 6130
* 17 15810
= 15811 70
= 15810 1
* 822 17
* 6130 1
* 5 1104
= 15815 15816
spec 85 17 5804
spec 15817 17 15818
* 70 17
* 153 117
= 15821 568
spec 7744 1 7745
refl 15820
law 15824
subst 15822 70 822 15823 15825
= 1 15821
spec 14692 1 14693
spec 9687 17 15828
subst 15827 15820 15808 15829 15825
subst 15813 15820 15814 15826 15830
subst 15813 15814 15785 15819 15831
refl 15809
law 15833
subst 15812 15808 15785 15832 15834
* 17 1104
= 14780 15836
spec 9688 17 9689
spec 15837 822 15838
subst 15784 15809 15786 15835 15839
subst 15784 15786 15708 15807 15840
refl 15781
law 15842
subst 15783 15775 15708 15841 15843
+ 1 15778
= 15779 15845
spec 53 5780 2311
refl 15776
law 15848
subst 15846 14753 5780 15847 15849
subst 15780 15781 15769 15844 15850
* 3770 435
+ 15777 14780
= 15852 15853
* 4562 8
+ 9674 14689
= 15855 15856
all 15857
spec 74 5780 2311
spec 15858 51 15859
spec 15854 822 15860
subst 15768 15776 15769 15851 15861
subst 15768 15769 15722 15774 15862
refl 15765
law 15864
subst 15767 15759 15722 15863 15865
+ 1 15762
= 15763 15867
= 15761 1
* 51 51
* 51 822
+ 15870 15871
* 51 6130
+ 15870 15873
= 15874 1
+ 51 15871
+ 51 15873
= 15877 435
spec 56 822 2311
refl 15876
law 15880
subst 15878 15871 822 15879 15881
+ 1 15873
= 15874 15883
spec 56 51 2311
refl 15872
law 15886
subst 15884 15870 51 15885 15887
subst 15875 15876 15717 15882 15888
* 51 435
+ 15870 55
= 15890 15891
spec 15227 51 15228
spec 15892 822 15893
subst 15869 15872 15717 15889 15894
refl 15760
law 15896
subst 15868 15758 15717 15895 15897
subst 15764 15765 15723 15866 15898
* 15719 1
+ 55 14780
= 15900 15901
spec 6304 5780 6305
spec 15902 15717 15903
subst 15721 15760 15723 15899 15904
subst 15721 15723 15711 15757 15905
* 15716 1202
* 15719 6096
= 15908 15900
= 6096 1
+ 822 51
+ 1 6130
= 15735 15912
spec 15 822 2311
spec 15913 51 15914
s 822
= 1 6134
= 6134 1
+ 822 0
s 15919
= 6153 198
add0 822
law 15922
refl 15920
law 15924
subst 15921 15919 822 15923 15925
addS 822 0
law 15927
subst 15918 15920 15916 15926 15928
refl 15911
law 15930
subst 15917 15911 15916 15929 15931
= 6096 198
refl 1202
law 15934
subst 15933 70 822 15823 15935
subst 15910 15916 15911 15932 15936
subst 15910 15911 15717 15915 15937
refl 15907
law 15939
subst 15909 1202 15717 15938 15940
* 1 6096
= 15713 15942
= 15712 1
+ 5780 51
spec 15772 51 15773
s 5780
+ 3770 51
= 1 15948
= 15948 1
+ 5780 0
s 15951
+ 3770 0
s 15953
= 15954 198
add0 5780
law 15956
refl 15952
law 15958
subst 15955 15951 5780 15957 15959
addS 5780 0
law 15961
subst 15950 15952 15947 15960 15962
refl 15945
law 15964
subst 15949 15945 15947 15963 15965
= 15712 198
refl 1207
law 15968
subst 15967 69 5780 7746 15969
subst 15944 15947 15945 15966 15970
subst 15944 15945 15716 15946 15971
refl 1208
law 15973
subst 15943 1207 15716 15972 15974
subst 15715 15907 15718 15941 15975
subst 15715 15718 15711 15906 15976
subst 15714 1208 15711 15977 15974
+ 15710 51
+ 6130 3770
+ 15724 15980
+ 15981 51
= 15982 1
+ 51 15709
+ 15708 15984
+ 15724 435
+ 51 15733
= 15986 15987
* 17 14475
+ 15989 8
+ 15989 1
+ 5 15991
= 15990 15992
all 15993
spec 34 15708 2311
spec 15994 51 15995
spec 15988 15709 15996
+ 15709 51
+ 15708 15998
+ 15980 51
+ 15724 16000
= 16001 15733
= 16000 1
+ 822 15716
+ 6130 435
= 16005 15749
spec 15741 51 15742
spec 16006 5780 16007
+ 822 15945
+ 6130 15948
= 16010 15735
refl 16009
law 16012
subst 16011 15945 15716 15946 16013
+ 15980 1
+ 6130 15770
= 16015 16016
+ 6135 5
+ 16018 1
= 16019 15738
all 16020
spec 23 822 2311
spec 16021 5780 16022
spec 16017 51 16023
subst 16003 16009 16004 16014 16024
subst 16003 16004 15984 16008 16025
refl 15999
law 16027
subst 16002 15998 15984 16026 16028
+ 15981 1
+ 15724 16015
= 16030 16031
+ 15989 5
+ 16033 1
= 16034 15990
all 16035
spec 23 15708 2311
spec 16036 15709 16037
spec 16032 51 16038
subst 15983 15999 15985 16029 16039
subst 15983 15985 15711 15997 16040
s 15710
= 1 15982
+ 15710 0
s 16044
+ 15981 0
s 16046
= 16047 198
add0 15710
law 16049
refl 16045
law 16051
subst 16048 16044 15710 16050 16052
addS 15710 0
law 16054
subst 15983 16045 16042 16053 16055
refl 15979
law 16057
subst 16043 15979 16042 16056 16058
= 15704 198
= 15703 1
* 1 5780
+ 16062 5
+ 1 16063
* 17 16064
* 5 3770
+ 16066 17
+ 5 16067
* 117 16068
= 16069 1
* 17 16063
+ 70 16071
* 117 16067
+ 153 16073
= 16074 1
+ 822 16071
+ 6130 16073
= 16077 15735
= 16073 1
* 17 16062
+ 16080 69
* 117 16066
+ 16082 924
= 16083 1
+ 15708 69
+ 15724 924
= 16086 15733
refl 16085
law 16088
subst 16087 69 5780 7746 16089
+ 1 924
= 16083 16091
= 16082 1
* 17 5780
* 1 16094
* 5 15124
= 16096 59
= 15124 1
* 5780 17
spec 15837 17 15838
* 69 17
= 15130 568
refl 16101
law 16103
subst 16102 69 5780 7746 16104
= 1 15130
* 117 70
= 1577 16107
spec 14692 5 14693
spec 16108 17 16109
subst 16106 16101 16094 16110 16104
subst 16098 16101 16099 16105 16111
subst 16098 16099 15707 16100 16112
refl 16095
law 16114
subst 16097 16094 15707 16113 16115
* 822 5780
spec 15817 5780 15818
* 70 5780
* 153 3770
= 16120 14452
refl 16119
law 16122
subst 16121 70 822 15823 16123
= 1 16120
spec 9687 5780 15828
subst 16125 16119 16080 16126 16123
subst 16093 16119 16117 16124 16127
subst 16093 16117 16095 16118 16128
subst 16093 16095 15708 16116 16129
refl 16081
law 16131
subst 16092 16080 15708 16130 16132
subst 16084 16085 15722 16090 16133
+ 16066 1
* 117 16135
+ 16082 1104
= 16136 16137
spec 14662 16062 14663
spec 16138 5 16139
subst 16079 16081 15722 16134 16140
refl 16076
law 16142
subst 16078 16071 15722 16141 16143
+ 1 16073
= 16074 16145
refl 16072
law 16147
subst 16146 70 822 15823 16148
subst 16075 16076 15728 16144 16149
spec 14662 1 14663
spec 13877 16063 16151
subst 16070 16072 15728 16150 16152
subst 16070 15728 15710 15744 16153
= 15703 1104
= 15702 1
+ 16063 1
+ 16067 5
= 16158 1
+ 16062 13
+ 16066 8
+ 5 16135
= 16161 16162
* 17 4562
+ 16164 8
+ 16164 1
+ 5 16166
= 16165 16167
all 16168
spec 34 16062 2311
spec 16169 1 16170
spec 16163 5 16171
+ 16062 8
+ 16066 18
= 16174 16135
refl 16173
law 16176
subst 16175 8 13 14053 16177
+ 16067 1
+ 16066 25
= 16179 16180
+ 16164 5
+ 16182 1
= 16183 16165
all 16184
spec 23 16062 2311
spec 16185 5 16186
spec 16181 1 16187
subst 16159 16173 16160 16178 16188
subst 16159 16160 16064 16172 16189
= 15702 13
= 15701 1
* 5 15717
* 17 6131
= 16194 1
+ 5 16062
spec 4505 16062 4506
* 5 822
+ 3105 16198
* 17 6130
+ 3103 16200
= 16201 1
+ 5 16198
+ 17 16200
= 16204 25
= 16200 1
* 64 17
spec 14762 17 14763
* 59 17
* 69 117
= 16210 568
refl 16209
law 16212
subst 16211 59 64 15798 16213
= 1 16210
spec 84 17 15803
subst 16215 16209 16198 16216 16213
subst 16206 16209 16207 16214 16217
subst 16206 16207 16062 16208 16218
refl 16203
law 16220
subst 16205 16198 16062 16219 16221
+ 1 16200
= 16201 16223
refl 16199
law 16225
subst 16224 3105 5 3106 16226
subst 16202 16203 16196 16222 16227
spec 13893 822 13894
subst 16195 16199 16196 16228 16229
subst 16195 16196 16063 16197 16230
= 15701 70
refl 1203
law 16233
subst 16232 1202 15717 15938 16234
subst 16192 16193 16063 16231 16235
refl 1204
law 16237
subst 16191 1203 16063 16236 16238
subst 16156 16157 16064 16190 16239
refl 1205
law 16241
subst 16155 1204 16064 16240 16242
subst 16061 16065 15710 16154 16243
refl 1206
law 16245
subst 16060 1205 15710 16244 16246
subst 15705 16042 15979 16059 16247
subst 15705 15979 15711 16041 16248
subst 15705 15711 1208 15978 16249
gen 16250
gen 16251
gen 16252
mp 1212 15700 16253
intro 16254
* 11274 5
* 11917 1
s 16257
= 16256 16258
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
= 58 245
imp 16266 89
all 16267
spec 12677 198 2311
spec 439 1 2311
mp 439 16269 16270
= 118 132
imp 16272 89
all 16273
imp 16274 89
imp 1332 191
imp 12530 16276
spec 5077 17 5078
spec 16277 117 16278
+ 198 5
= 16280 17
spec 957 5 2311
+ 6 17
= 16283 1
+ 51 13
+ 173 5
= 1 16286
= 16286 1
+ 3782 5
= 16289 1
+ 51 18
= 16291 435
refl 15258
law 16293
subst 16292 8 13 14053 16294
+ 3782 1
+ 51 25
= 16296 16297
spec 15753 5 15754
spec 16298 1 16299
subst 16290 15258 16285 16295 16300
= 16286 13
refl 7
law 16303
subst 16302 6 4499 4524 16304
subst 16288 15751 16285 16301 16305
subst 16287 7 16285 16306 16304
+ 435 5
spec 15753 1 15754
spec 15752 5 16309
= 16283 42
refl 16280
law 16312
subst 16311 198 435 5299 16313
subst 16284 16308 16285 16310 16314
subst 16284 16285 7 16307 16315
subst 16284 7 17 2311 16316
mp 16281 16282 16317
intro 16318
mp 959 16279 16319
mp 16275 16320 2311
mp 923 16271 16321
* 12823 5
s 15623
= 16323 16324
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
* 11274 1
* 11273 11273
* 11273 16333
s 16334
= 16332 16335
imp 16336 89
all 16337
= 435 11273
imp 16339 89
all 16340
imp 16341 89
spec 1156 1180 2311
= 435 251
imp 16344 89
all 16345
imp 16346 89
imp 587 16347
imp 13398 16348
spec 594 173 2311
spec 16349 245 16350
mp 13394 16351 13419
mp 12724 16352 2311
mp 16342 16343 16353
* 246 521
s 16355
* 16356 5
s 15608
= 16357 16358
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
* 243 12822
* 6056 16366
+ 16367 5
* 12823 16368
= 16369 16324
imp 16370 89
all 16371
imp 16372 89
* 266 11273
* 2093 16374
+ 16375 1
spec 16363 16376 2311
* 11274 16376
* 11917 16375
s 16379
= 16378 16380
spec 16371 16375 2311
= 16369 1
* 11274 16375
+ 16384 16332
* 12823 16367
+ 16386 16323
= 16387 1
+ 16384 16335
* 12822 12822
* 12822 16390
s 16391
+ 16386 16392
= 16393 1
* 1285 16375
s 16395
+ 16384 16396
* 11830 16367
s 16398
+ 16386 16399
= 16400 1
+ 11274 1285
* 16402 16375
s 16403
+ 12823 11830
* 16405 16367
s 16406
* 1 16367
s 16408
= 16407 16409
= 1 11946
= 11946 1
+ 266 173
* 16413 382
s 16414
+ 243 266
* 16416 469
s 16417
= 16418 1
+ 11273 1285
s 16420
= 1 16405
+ 12823 1
+ 12822 1
s 16424
= 16423 16425
spec 11 11273 2311
spec 16426 1285 16427
refl 16402
law 16429
subst 16422 16402 16421 16428 16430
= 16418 198
* 16416 1
+ 254 271
= 16433 16434
+ 246 5
* 16436 1
* 246 1
+ 16438 59
= 16437 16439
all 16440
spec 80 266 2311
spec 16441 173 16442
spec 16435 382 16443
refl 16415
law 16445
subst 16432 16414 16420 16444 16446
subst 16419 16421 16402 16431 16447
s 5794
= 11946 16449
+ 266 17
s 16451
= 1 16416
addS 266 17
law 16454
refl 16413
law 16456
subst 16453 16413 16452 16455 16457
= 246 198
+ 243 117
= 1 16460
refl 16451
law 16462
subst 16461 16451 132 2311 16463
refl 243
law 16465
subst 16459 132 16451 16464 16466
subst 14024 16452 16413 16458 16467
refl 11917
law 16469
subst 16450 243 16413 16468 16470
subst 16412 16415 16402 16448 16471
subst 16411 11917 16402 16472 16470
refl 16404
law 16474
subst 16410 16402 11917 16473 16475
+ 16384 16395
s 16477
+ 16386 16398
s 16479
= 16480 198
= 1 16406
* 16405 1
* 12823 1
* 11830 1
+ 16484 16485
= 16483 16486
+ 16356 5
* 16488 1
* 16356 1
+ 16490 59
= 16489 16491
all 16492
spec 80 11274 2311
spec 16493 1285 16494
spec 16487 16375 16495
refl 16403
law 16497
subst 16482 16403 16477 16496 16498
refl 16478
law 16500
subst 16481 16477 16403 16499 16501
addS 16384 16395
law 16503
subst 16401 16478 16404 16502 16504
subst 16401 16404 16380 16476 16505
+ 16386 198
= 16393 16507
= 1 16398
= 16398 1
* 173 2093
* 382 16374
* 16511 16512
* 469 16366
* 1 16514
= 16515 16391
* 266 6056
= 1 16517
= 16517 1
* 173 5
* 266 16520
* 266 17
* 243 16522
= 16523 254
refl 16521
law 16525
subst 16524 16520 382 2311 16526
+ 16066 6130
+ 5780 16528
+ 5 16529
= 1 16523
= 16523 1
+ 5 5780
* 3784 16533
* 6280 14456
= 16535 1
+ 16533 16528
+ 14456 1
+ 17 15770
= 16538 16539
spec 13770 5780 13771
spec 16540 16528 16541
* 51 16533
* 117 16533
+ 16543 16544
* 51 14456
* 132 14456
+ 16546 16547
= 16548 1
+ 16533 16544
+ 14456 16547
= 16551 16538
= 16547 1
+ 6130 16066
spec 6138 16066 6139
* 117 5780
+ 153 16556
* 132 3770
+ 151 16558
= 16559 1
+ 6130 16556
+ 6135 16558
= 16562 6136
= 16558 1
* 5 924
* 17 886
= 16566 70
refl 16565
law 16568
subst 16567 924 3770 3777 16569
* 6130 17
spec 9684 17 9690
* 153 17
* 151 117
= 16574 568
refl 16573
law 16576
subst 16575 153 6130 6142 16577
= 1 16574
spec 9699 17 9705
subst 16579 16573 16556 16580 16577
subst 16564 16573 16571 16578 16581
subst 16564 16571 16565 16572 16582
subst 16564 16565 16066 16570 16583
refl 16561
law 16585
subst 16563 16556 16066 16584 16586
+ 1 16558
= 16559 16588
refl 16557
law 16590
subst 16589 153 6130 6142 16591
subst 16560 16561 16554 16587 16592
* 132 25
+ 151 721
= 16594 16595
spec 3813 5 3814
spec 16596 5780 16597
subst 16553 16557 16554 16593 16598
subst 16553 16554 16528 16555 16599
refl 16550
law 16601
subst 16552 16544 16528 16600 16602
+ 1 16547
= 16548 16604
= 16546 1
* 51 5780
+ 363 16607
+ 3422 15203
= 16609 1
+ 5 16607
+ 17 15203
= 16612 25
spec 56 5780 2311
refl 16611
law 16615
subst 16613 16607 5780 16614 16616
+ 1 15203
= 16609 16618
refl 16608
law 16620
subst 16619 363 5 3451 16621
subst 16610 16611 16533 16617 16622
spec 15223 5780 15229
subst 16606 16608 16533 16623 16624
refl 16545
law 16626
subst 16605 16543 16533 16625 16627
subst 16549 16550 16537 16603 16628
spec 6300 16533 6306
subst 16536 16545 16537 16629 16630
subst 16536 16537 16530 16542 16631
* 3784 16520
* 6280 16522
= 16634 6298
= 16522 1
* 3782 5
* 3784 17
= 16638 1
+ 363 69
+ 3422 924
= 16641 1
+ 5 69
+ 17 924
= 16644 25
refl 16643
law 16646
subst 16645 69 5780 7746 16647
= 16641 16091
refl 16640
law 16650
subst 16649 363 5 3451 16651
subst 16642 16643 16533 16648 16652
= 15302 15305
spec 6304 17 6305
spec 16654 5 16655
subst 16639 16640 16533 16653 16656
= 16522 822
refl 16520
law 16659
subst 16658 173 3782 3845 16660
subst 16636 16637 16533 16657 16661
refl 16633
law 16663
subst 16635 16520 16533 16662 16664
* 1 16522
= 16523 16666
subst 16667 266 3784 6329 16526
subst 16532 16633 16534 16665 16668
subst 16532 16534 16530 16632 16669
subst 16531 16521 16530 16670 16526
* 3782 6276
+ 17 6135
* 3784 16673
= 16674 1
+ 5780 16066
+ 6276 16676
+ 3770 16164
+ 16673 16678
= 16679 1
+ 6130 16676
+ 5 16681
+ 6135 16678
+ 17 16683
= 16684 25
= 16683 1
+ 5780 16554
+ 6135 16164
+ 3770 16688
= 16689 15770
refl 16687
law 16691
subst 16690 16554 16528 16555 16692
+ 6135 15770
+ 3770 6136
= 16694 16695
+ 1434 8
+ 1434 1
+ 5 16698
= 16697 16699
all 16700
spec 34 6130 2311
spec 16701 5780 16702
spec 16696 16066 16703
subst 16686 16687 16529 16693 16704
refl 16682
law 16706
subst 16685 16681 16529 16705 16707
+ 16673 1
+ 17 6136
= 16709 16710
spec 13770 6130 13771
spec 16711 16676 16712
subst 16680 16682 16530 16708 16713
* 51 6276
* 17 6276
+ 16715 16716
* 51 16673
* 117 16673
+ 16718 16719
= 16720 1
+ 6276 16716
+ 16673 16719
= 16723 16709
= 16719 1
+ 69 16200
* 117 6135
+ 924 16727
= 16728 1
+ 5780 16200
+ 3770 16727
= 16731 15770
= 16727 1
* 5780 117
spec 15837 117 15838
* 924 132
= 16736 3676
refl 16210
law 16738
subst 16737 69 5780 7746 16739
= 1 16736
spec 16108 117 16109
subst 16741 16210 16200 16742 16739
subst 16733 16210 16734 16740 16743
subst 16733 16734 16066 16735 16744
refl 16730
law 16746
subst 16732 16200 16066 16745 16747
+ 1 16727
= 16728 16749
refl 16726
law 16751
subst 16750 69 5780 7746 16752
subst 16729 16730 16676 16748 16753
* 117 25
+ 924 1104
= 16755 16756
spec 14662 5 14663
spec 16757 6130 16758
subst 16725 16726 16676 16754 16759
refl 16722
law 16761
subst 16724 16716 16676 16760 16762
+ 1 16719
= 16720 16764
= 16718 1
+ 363 15873
* 51 6135
+ 3422 16768
= 16769 1
+ 5 15873
+ 17 16768
= 16772 25
spec 56 6130 2311
refl 16771
law 16775
subst 16773 15873 6130 16774 16776
+ 1 16768
= 16769 16778
refl 16767
law 16780
subst 16779 363 5 3451 16781
subst 16770 16771 6276 16777 16782
spec 15223 6130 15229
subst 16766 16767 6276 16783 16784
refl 16717
law 16786
subst 16765 16715 6276 16785 16787
subst 16721 16722 16677 16763 16788
spec 16654 6276 16655
subst 16675 16717 16677 16789 16790
subst 16675 16677 16530 16714 16791
* 3782 2093
* 3784 6056
= 16794 15302
refl 16793
law 16796
subst 16795 2093 6276 6333 16797
* 1 6056
= 16517 16799
refl 16511
law 16801
subst 16800 173 3782 3845 16802
subst 16519 16793 16672 16798 16803
subst 16519 16672 16530 16792 16804
subst 16519 16530 16521 16671 16805
subst 16519 16521 11273 16527 16806
subst 16518 16511 11273 16807 16802
* 12822 1
= 16809 16391
= 1 16514
= 16514 1
* 382 266
* 16813 11273
* 469 243
* 16815 12822
* 1 12822
= 16816 16817
spec 5795 266 5796
refl 16814
law 16820
subst 16818 16813 11273 16819 16821
= 1 16816
* 16815 1
* 469 254
= 16824 16825
spec 5823 266 5824
spec 16826 11273 16827
subst 16823 16814 16512 16828 16821
subst 16812 16814 16333 16822 16829
refl 16512
law 16831
subst 16811 16512 16333 16830 16832
refl 16334
law 16834
subst 16810 16333 16512 16833 16835
subst 16516 11273 16511 16808 16836
* 6056 1
* 11830 16838
* 16517 2030
= 16839 16840
* 11876 59
* 251 2994
= 16842 16843
all 16844
* 246 17
* 16846 59
* 541 70
= 16847 16848
all 16849
all 16850
spec 1163 173 2311
spec 16851 382 16852
spec 16845 2093 16853
spec 16841 16374 16854
subst 16510 16513 16334 16837 16855
refl 16395
law 16857
subst 16509 16395 16334 16856 16858
refl 16389
law 16860
subst 16508 16334 16395 16859 16861
subst 16394 16397 16380 16506 16862
+ 16386 1
= 16387 16864
refl 16385
law 16866
subst 16865 16332 16335 2311 16867
subst 16388 16389 16380 16863 16868
+ 16367 1
* 12823 16870
+ 16386 16484
= 16871 16872
* 16356 8
+ 16357 16490
= 16874 16875
all 16876
spec 74 11274 2311
spec 16877 16375 16878
spec 16873 1 16879
subst 16383 16385 16380 16869 16880
mp 16381 16382 16881
intro 16882
mp 16373 16377 16883
intro 16884
mp 16365 2311 16885
intro 16886
gen 16887
mp 16338 16354 16888
intro 16889
dne 16890
mp 16331 2311 16891
intro 16892
gen 16893
mp 16268 16322 16894
intro 16895
dne 16896
mp 16265 2311 16897
intro 16898
gen 16899
mp 238 2311 16900
intro 16901
dne 16902
intro 16903
intro 16904
intro 16905
intro 16906
gen 16907
gen 16908
gen 16909
gen 16910
mp 1201 16255 16911
intro 16912
* 886 69
= 16914 1
* 117 83
* 117 69
* 132 16917
= 16918 1
* 117 14761
* 151 153
= 1 16921
spec 9699 70 9705
refl 1159
law 16924
subst 16922 1159 16920 16923 16925
= 16918 721
= 16917 1
* 17 153
= 1 16929
= 16929 1
= 16929 70
refl 14761
law 16933
subst 16932 70 822 15823 16934
subst 16931 16198 16062 16219 16935
subst 16930 14761 16062 16936 16934
* 17 64
= 16556 1
* 1 69
= 16565 59
refl 16940
law 16942
subst 16941 69 5780 7746 16943
* 822 5
spec 15817 5 15818
* 70 5
= 16573 822
refl 16947
law 16949
subst 16948 70 822 15823 16950
= 1 16573
spec 9687 5 15828
subst 16952 16947 16938 16953 16950
subst 16939 16947 16945 16951 16954
subst 16939 16945 16940 16946 16955
subst 16939 16940 16062 16944 16956
= 16917 1104
refl 83
law 16959
subst 16958 59 64 15798 16960
subst 16928 16938 16062 16957 16961
subst 16928 16062 14761 16937 16962
refl 16916
law 16964
subst 16927 83 14761 16963 16965
subst 16919 16920 1159 16926 16966
spec 15139 59 15140
subst 16915 16916 1159 16967 16968
gen 16969
gen 16970
gen 16971
gen 16972
mp 1164 16913 16973
intro 16974
* 17 15706
s 16976
= 4742 16977
imp 16978 89
all 16979
imp 16980 89
s 59
* 6 16982
= 16983 1151
spec 16979 16982 2311
s 64
* 198 16986
* 1 1
* 1 16988
s 16989
= 16987 16990
* 6 5
s 16992
* 11508 16993
= 16994 1
+ 16988 16989
+ 16988 16996
+ 16988 16997
+ 1 16998
+ 1 16999
+ 1 17000
+ 51 17001
+ 51 17002
* 198 198
* 198 17004
s 17005
* 6 6
* 6 17007
s 17008
= 1 17009
= 17009 1
+ 17002 51
+ 1149 1150
+ 1149 17013
+ 1149 17014
+ 5 17015
+ 5 17016
+ 5 17017
+ 51 17018
+ 17019 51
= 17020 1
+ 17001 51
+ 51 17022
+ 17018 51
+ 51 17024
= 17025 435
= 17024 1
+ 51 17000
+ 1 17028
spec 15259 17000 15261
+ 17000 51
+ 1 17031
+ 17017 51
+ 5 17033
= 17034 8
= 17033 1
+ 51 16999
+ 1 17037
spec 15259 16999 15261
+ 16999 51
+ 1 17040
+ 17016 51
+ 5 17042
= 17043 8
= 17042 1
+ 51 16998
+ 1 17046
spec 15259 16998 15261
+ 16998 51
+ 1 17049
+ 17015 51
+ 5 17051
= 17052 8
= 17051 1
+ 51 16997
+ 16988 17055
+ 1149 435
+ 1149 1
+ 51 17058
= 17057 17059
+ 15706 8
+ 15706 1
+ 5 17062
= 17061 17063
all 17064
spec 34 16988 2311
spec 17065 51 17066
spec 17060 16997 17067
+ 16997 51
+ 16988 17069
+ 17014 51
+ 1149 17071
= 17072 17058
= 17071 1
+ 51 16996
+ 16988 17075
spec 17060 16996 17067
+ 16996 51
+ 16988 17078
+ 17013 51
+ 1149 17080
= 17081 17058
= 17080 1
+ 51 16989
+ 16988 17084
spec 17060 16989 17067
+ 16989 51
+ 16988 17087
+ 1150 51
+ 1149 17089
= 17090 17058
+ 1150 1
+ 1 1150
= 17092 17093
spec 15 16989 2311
spec 17094 51 17095
refl 17088
law 17097
subst 17091 17087 17084 17096 17098
+ 17013 1
+ 1149 17092
= 17100 17101
+ 15706 5
+ 17103 1
= 17104 17061
all 17105
spec 23 16988 2311
spec 17106 16989 17107
spec 17102 51 17108
subst 17083 17088 17085 17099 17109
subst 17083 17085 17075 17086 17110
refl 17079
law 17112
subst 17082 17078 17075 17111 17113
+ 17014 1
+ 1149 17100
= 17115 17116
spec 17106 16996 17107
spec 17117 51 17118
subst 17074 17079 17076 17114 17119
subst 17074 17076 17055 17077 17120
refl 17070
law 17122
subst 17073 17069 17055 17121 17123
+ 17015 1
+ 1149 17115
= 17125 17126
spec 17106 16997 17107
spec 17127 51 17128
subst 17054 17070 17056 17124 17129
subst 17054 17056 17046 17068 17130
refl 17050
law 17132
subst 17053 17049 17046 17131 17133
+ 17016 1
+ 5 17125
= 17135 17136
spec 22 16998 13812
spec 17137 51 17138
subst 17045 17050 17047 17134 17139
subst 17045 17047 17037 17048 17140
refl 17041
law 17142
subst 17044 17040 17037 17141 17143
+ 17017 1
+ 5 17135
= 17145 17146
spec 22 16999 13812
spec 17147 51 17148
subst 17036 17041 17038 17144 17149
subst 17036 17038 17028 17039 17150
refl 17032
law 17152
subst 17035 17031 17028 17151 17153
+ 17018 1
+ 5 17145
= 17155 17156
spec 22 17000 13812
spec 17157 51 17158
subst 17027 17032 17029 17154 17159
subst 17027 17029 17002 17030 17160
refl 17023
law 17162
subst 17026 17022 17002 17161 17163
+ 17019 1
+ 51 17155
= 17165 17166
spec 15753 17001 15754
spec 17167 51 17168
subst 17021 17023 17003 17164 17169
s 17002
= 1 17020
+ 17002 0
s 17173
+ 17019 0
s 17175
= 17176 198
add0 17002
law 17178
refl 17174
law 17180
subst 17177 17173 17002 17179 17181
addS 17002 0
law 17183
subst 17021 17174 17171 17182 17184
refl 17012
law 17186
subst 17172 17012 17171 17185 17187
= 17009 198
= 17008 1
+ 1 16988
+ 1 17191
+ 51 17192
* 435 17193
+ 5 1149
+ 5 17195
+ 51 17196
* 4499 17197
= 17198 1
+ 1 16997
+ 17193 17200
+ 5 17014
+ 17197 17202
= 17203 1
+ 17192 17200
+ 51 17205
+ 17196 17202
+ 51 17207
= 17208 435
= 17207 1
+ 17191 17200
+ 1 17211
+ 17195 17202
+ 5 17213
= 17214 8
= 17213 1
+ 16988 17200
+ 1 17217
+ 1149 17202
+ 5 17219
= 17220 8
+ 1149 8
+ 5 17058
= 17222 17223
spec 17065 1 17066
spec 17224 16997 17225
refl 17218
law 17227
subst 17221 17217 16999 17226 17228
+ 17195 1
= 17230 17223
spec 22 16988 13812
spec 17231 17200 17232
subst 17216 17218 17000 17229 17233
refl 17212
law 17235
subst 17215 17211 17000 17234 17236
+ 17196 1
+ 5 17230
= 17238 17239
spec 22 17191 13812
spec 17240 17200 17241
subst 17210 17212 17001 17237 17242
refl 17206
law 17244
subst 17209 17205 17001 17243 17245
+ 17197 1
+ 51 17238
= 17247 17248
spec 15753 17192 15754
spec 17249 17200 17250
subst 17204 17206 17002 17246 17251
* 51 17193
* 1 17193
+ 17253 17254
* 51 17197
* 5 17197
+ 17256 17257
= 17258 1
+ 17193 17254
+ 17197 17257
= 17261 17247
= 17257 1
* 1 17192
+ 52 17264
* 5 17196
+ 3105 17266
= 17267 1
+ 1 17264
+ 5 17266
= 17270 8
= 17266 1
* 1 17191
+ 16988 17273
* 5 17195
+ 1149 17275
= 17276 17058
* 5 8
+ 1149 59
= 17278 17279
spec 73 1 4161
spec 17280 16988 17281
refl 17274
law 17283
subst 17277 17273 16996 17282 17284
spec 17280 17191 17281
subst 17272 17274 16997 17285 17286
refl 17269
law 17288
subst 17271 17264 16997 17287 17289
+ 1 17266
= 17267 17291
refl 17265
law 17293
subst 17292 52 1 4148 17294
subst 17268 17269 17200 17290 17295
spec 4160 17192 4162
subst 17263 17265 17200 17296 17297
refl 17260
law 17299
subst 17262 17254 17200 17298 17300
+ 1 17257
= 17258 17302
= 17256 1
* 51 17192
+ 15870 17305
* 51 17196
+ 15870 17307
= 17308 1
+ 51 17305
+ 51 17307
= 17311 435
= 17307 1
* 51 17191
+ 55 17314
* 51 17195
+ 363 17316
= 17317 1
+ 1 17314
+ 5 17316
= 17320 8
= 17316 1
* 51 16988
+ 55 17323
* 51 1149
+ 363 17325
= 17326 1
+ 1 17323
+ 5 17325
= 17329 8
spec 56 16988 2311
refl 17328
law 17332
subst 17330 17323 16988 17331 17333
+ 1 17325
= 17326 17335
refl 17324
law 17337
subst 17336 55 1 4561 17338
subst 17327 17328 17191 17334 17339
spec 15227 1 15228
spec 15226 16988 17341
subst 17322 17324 17191 17340 17342
refl 17319
law 17344
subst 17321 17314 17191 17343 17345
+ 1 17316
= 17317 17347
refl 17315
law 17349
subst 17348 55 1 4561 17350
subst 17318 17319 17192 17346 17351
spec 15226 17191 17341
subst 17313 17315 17192 17352 17353
refl 17310
law 17355
subst 17312 17305 17192 17354 17356
+ 1 17307
= 17308 17358
refl 17306
law 17360
subst 17359 15870 51 15885 17361
subst 17309 17310 17193 17357 17362
spec 15892 17192 15893
subst 17304 17306 17193 17363 17364
refl 17255
law 17366
subst 17303 17253 17193 17365 17367
subst 17259 17260 17201 17301 17368
spec 6304 1 6305
spec 6303 17193 17370
subst 17199 17255 17201 17369 17371
subst 17199 17201 17002 17252 17372
* 435 17004
* 4499 17007
= 17375 6301
= 17007 1
* 435 435
* 4499 4499
= 17379 1
+ 435 17191
spec 15752 17191 16309
* 1 435
+ 15890 17383
* 51 4499
* 5 4499
+ 17385 17386
= 17387 1
+ 435 17383
+ 4499 17386
= 17390 15751
= 17386 1
+ 52 16988
+ 3105 1149
+ 1 1149
= 17394 17395
refl 17393
law 17397
subst 17396 52 1 4148 17398
spec 4160 1 4162
subst 17392 17393 17191 17399 17400
refl 17389
law 17402
subst 17391 17383 17191 17401 17403
+ 1 17386
= 17387 17405
= 17385 1
+ 15870 363
= 17408 1
+ 51 55
+ 51 363
= 17411 435
refl 17410
law 17413
subst 17412 55 1 4561 17414
+ 1 363
= 17408 17416
refl 15891
law 17418
subst 17417 15870 51 15885 17419
subst 17409 17410 435 17415 17420
spec 15892 1 15893
subst 17407 15891 435 17421 17422
refl 17384
law 17424
subst 17406 15890 435 17423 17425
subst 17388 17389 17381 17404 17426
spec 6303 435 17370
subst 17380 17384 17381 17427 17428
subst 17380 17381 17193 17382 17429
* 435 198
* 4499 6
= 17432 6301
refl 17431
law 17434
subst 17433 198 435 5299 17435
* 1 6
= 17007 17437
refl 17004
law 17439
subst 17438 198 435 5299 17440
subst 17377 17431 17378 17436 17441
subst 17377 17378 17193 17430 17442
refl 17374
law 17444
subst 17376 17004 17193 17443 17445
* 1 17007
= 17008 17447
refl 17005
law 17449
subst 17448 198 435 5299 17450
subst 17190 17374 17194 17446 17451
subst 17190 17194 17002 17373 17452
refl 17006
law 17454
subst 17189 17005 17002 17453 17455
subst 17011 17171 17012 17188 17456
subst 17011 17012 17003 17170 17457
subst 17010 17006 17003 17458 17455
+ 51 435
+ 51 17191
* 17460 17461
+ 51 4499
+ 51 17195
* 17463 17464
= 17465 1
+ 1 17200
+ 51 17467
+ 17461 17468
+ 5 17202
+ 51 17470
+ 17464 17471
= 17472 1
+ 17191 17468
+ 51 17474
+ 17195 17471
+ 51 17476
= 17477 435
= 17476 1
+ 16988 17468
+ 1 17480
+ 1149 17471
+ 5 17482
= 17483 8
= 17482 1
+ 16988 17467
+ 51 17486
+ 1149 17470
+ 51 17488
= 17489 435
= 17488 1
spec 17224 17200 17225
subst 17491 17218 17000 17229 17492
refl 17487
law 17494
subst 17490 17486 17000 17493 17495
spec 17060 17467 17067
subst 17485 17487 17028 17496 17497
refl 17481
law 17499
subst 17484 17480 17028 17498 17500
spec 17231 17468 17232
subst 17479 17481 17029 17501 17502
subst 17479 17029 17002 17030 17503
refl 17475
law 17505
subst 17478 17474 17002 17504 17506
+ 17464 1
+ 51 17230
= 17508 17509
spec 15753 17191 15754
spec 17510 17468 17511
subst 17473 17475 17003 17507 17512
* 51 17461
* 435 17461
+ 17514 17515
* 51 17464
* 4499 17464
+ 17517 17518
= 17519 1
+ 17461 17515
+ 17464 17518
= 17522 17508
= 17518 1
+ 1 16996
+ 17461 17525
+ 5 17013
+ 17464 17527
= 17528 1
+ 17191 17525
+ 51 17530
+ 17195 17527
+ 51 17532
= 17533 435
= 17532 1
+ 16988 17525
+ 1 17536
+ 1149 17527
+ 5 17538
= 17539 8
spec 17224 16996 17225
refl 17537
law 17542
subst 17540 17536 17200 17541 17543
spec 17231 17525 17232
subst 17535 17537 17467 17544 17545
refl 17531
law 17547
subst 17534 17530 17467 17546 17548
spec 17510 17525 17511
subst 17529 17531 17468 17549 17550
* 1 17461
+ 17514 17552
* 5 17464
+ 17517 17554
= 17555 1
+ 17461 17552
+ 17464 17554
= 17558 17508
= 17554 1
+ 52 17273
+ 3105 17275
= 17562 1
+ 1 17273
+ 5 17275
= 17565 8
refl 17564
law 17567
subst 17566 17273 16996 17282 17568
+ 1 17275
= 17562 17570
refl 17561
law 17572
subst 17571 52 1 4148 17573
subst 17563 17564 17525 17569 17574
spec 4160 17191 4162
subst 17560 17561 17525 17575 17576
refl 17557
law 17578
subst 17559 17552 17525 17577 17579
+ 1 17554
= 17555 17581
= 17517 1
+ 15870 17314
+ 15870 17316
= 17585 1
+ 51 17314
+ 51 17316
= 17588 435
refl 17587
law 17590
subst 17589 17314 17191 17343 17591
= 17585 17347
refl 17584
law 17594
subst 17593 15870 51 15885 17595
subst 17586 17587 17461 17592 17596
spec 15892 17191 15893
subst 17583 17584 17461 17597 17598
refl 17553
law 17600
subst 17582 17514 17461 17599 17601
subst 17556 17557 17526 17580 17602
spec 6303 17461 17370
subst 17524 17553 17526 17603 17604
subst 17524 17526 17468 17551 17605
refl 17521
law 17607
subst 17523 17515 17468 17606 17608
+ 1 17518
= 17519 17610
refl 17516
law 17612
subst 17611 17514 17461 17599 17613
subst 17520 17521 17469 17609 17614
* 17463 1
+ 55 6301
= 17616 17617
spec 6304 435 6305
spec 17618 17461 17619
subst 17466 17516 17469 17615 17620
subst 17466 17469 17003 17513 17621
* 198 1
s 17623
* 17460 17624
* 17463 16993
= 17626 17616
= 16993 1
+ 17191 51
+ 17195 51
= 17630 1
+ 51 16988
+ 1 17632
spec 15259 16988 15261
+ 16988 51
+ 1 17635
+ 1149 51
+ 5 17637
= 17638 8
= 17058 17395
spec 15 16988 2311
spec 17640 51 17641
refl 17636
law 17643
subst 17639 17635 17632 17642 17644
spec 17231 51 17232
subst 17631 17636 17633 17645 17646
subst 17631 17633 17461 17634 17647
s 17191
= 1 17630
+ 17191 0
s 17651
+ 17195 0
s 17653
= 17654 198
add0 17191
law 17656
refl 17652
law 17658
subst 17655 17651 17191 17657 17659
addS 17191 0
law 17661
subst 17631 17652 17649 17660 17662
refl 17629
law 17664
subst 17650 17629 17649 17663 17665
= 16993 198
= 16992 1
* 435 1
* 4499 5
= 17670 1
+ 55 16988
+ 363 1149
= 17673 17395
refl 17672
law 17675
subst 17674 55 1 4561 17676
spec 6303 1 17370
subst 17671 17672 17191 17677 17678
= 16992 64
refl 17623
law 17681
subst 17680 198 435 5299 17682
subst 17668 17669 17191 17679 17683
refl 17624
law 17685
subst 17667 17623 17191 17684 17686
subst 17628 17649 17629 17666 17687
subst 17628 17629 17461 17648 17688
refl 17625
law 17690
subst 17627 17624 17461 17689 17691
* 1 16993
= 16994 17693
s 198
= 11508 1
+ 435 51
+ 4499 51
= 17698 1
+ 51 5273
+ 51 4504
= 17701 435
refl 17700
law 17703
subst 17702 5273 435 5275 17704
spec 15752 51 16309
subst 17699 17700 17460 17705 17706
s 435
= 1 17698
+ 435 0
s 17710
+ 4499 0
s 17712
= 17713 198
add0 435
law 17715
refl 17711
law 17717
subst 17714 17710 435 17716 17718
addS 435 0
law 17720
subst 17699 17711 17708 17719 17721
refl 17697
law 17723
subst 17709 17697 17708 17722 17724
= 11508 198
refl 17695
law 17727
subst 17726 198 435 5299 17728
subst 17696 17708 17697 17725 17729
subst 17696 17697 17460 17707 17730
* 17695 17624
refl 17732
law 17733
subst 17694 17695 17460 17731 17734
subst 16995 17625 17462 17692 17735
subst 16995 17462 17003 17622 17736
subst 16995 17003 17006 17459 17737
subst 16991 198 5 4737 17738
mp 16984 16985 17739
intro 17740
mp 16981 2311 17741
intro 17742
gen 17743
mp 201 4730 17744
intro 17745
dne 17746
intro 17747
gen 17748
mp 1157 16975 17749
intro 17750
= 8 266
imp 17752 89
all 17753
imp 17754 89
imp 17755 1134
imp 587 17756
all 17757
imp 17758 1138
imp 17759 89
imp 17760 89
imp 587 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 1146 17766
all 17767
imp 221 89
all 17769
imp 17770 89
imp 17771 1134
imp 587 17772
all 17773
imp 17774 205
imp 17775 89
imp 17776 89
imp 587 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
ind 1146
= 59 173
imp 17784 89
all 17785
imp 17786 89
imp 17771 17787
imp 587 17788
all 17789
imp 107 89
imp 17790 17791
imp 17792 89
imp 17793 89
imp 439 17794
imp 17795 89
spec 17780 198 2311
mp 439 2311 16270
= 435 0
imp 17799 89
all 17800
imp 17801 89
spec 186 0 2311
spec 3520 1 3521
spec 3519 0 17804
mp 587 17805 2311
mp 17771 17806 2311
mp 17802 17803 17807
intro 17808
dne 17809
intro 17810
intro 17811
gen 17812
mp 17790 2311 17813
mp 107 17814 13197
intro 17815
mp 17793 17798 17816
intro 17817
mp 17796 17797 17818
intro 17819
mp 17782 17783 17820
= 8 243
imp 17822 89
all 17823
imp 17824 89
imp 17825 1134
imp 587 17826
all 17827
imp 1332 89
imp 17828 17829
imp 17830 89
imp 17831 89
imp 587 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
* 5 173
= 435 17838
imp 17839 89
all 17840
imp 17841 89
* 17 266
= 59 17843
imp 17844 89
all 17845
imp 17846 89
imp 17755 17847
imp 587 17848
all 17849
= 118 17838
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
imp 17850 17855
imp 17856 89
imp 17857 89
imp 17842 17858
imp 17859 89
spec 17835 17437 2311
= 435 173
imp 17862 89
all 17863
imp 17864 89
spec 594 1 2311
spec 593 6 17866
mp 587 17867 2311
spec 439 5 2311
mp 17865 17868 17869
mp 17842 2311 17870
= 1 173
imp 17872 89
= 70 117
imp 17874 89
all 17875
imp 17876 89
= 70 153
imp 17878 89
all 17879
imp 17880 89
imp 17877 17881
spec 1115 1 2311
spec 1114 5 17883
spec 17882 173 17884
imp 1172 1216
imp 587 17886
spec 17887 1 2311
mp 587 17888 2311
spec 1117 17 15589
spec 214 173 15587
mp 17755 17891 2311
mp 17873 17892 2311
mp 283 17890 17893
mp 1130 17889 17894
mp 1134 17885 17895
mp 17847 2311 17896
intro 17897
= 64 17838
spec 17845 5 2311
= 822 17843
subst 2142 1 173 2311 3101
* 1 266
= 271 17903
spec 66 173 2311
spec 17904 5 17905
subst 17901 173 1 17902 17906
mp 17899 17900 17907
intro 17908
mp 17847 2311 17909
intro 17910
mp 17873 17898 17911
intro 17912
dne 17913
intro 17914
intro 17915
gen 17916
mp 17850 2311 17917
= 8 17838
imp 17919 89
all 17920
imp 17921 89
spec 3238 1 3239
spec 3417 17437 17923
mp 126 17924 2311
spec 1125 1 2311
spec 1124 6 17926
mp 17865 17927 17869
mp 17922 17925 17928
mp 17854 17918 17929
intro 17930
mp 17857 17871 17931
intro 17932
mp 17860 17861 17933
intro 17934
intro 17935
mp 126 2311 2311
intro 17937
intro 17938
mp 1139 2311 17939
intro 17940
dne 17941
mp 126 17936 17942
intro 17943
mp 1137 2311 2311
intro 17945
intro 17946
mp 1139 2311 17947
intro 17948
dne 17949
mp 1137 17944 17950
intro 17951
mp 1140 2311 2311
intro 17953
intro 17954
mp 1142 2311 17955
intro 17956
dne 17957
mp 1140 17952 17958
intro 17959
mp 1142 2311 7043
intro 17961
dne 17962
mp 587 17960 17963
intro 17964
mp 1143 17965 2311
mp 17837 2311 17966
intro 17967
gen 17968
mp 1145 2311 17969
intro 17970
dne 17971
intro 17972
gen 17973
mp 17768 17821 17974
gen 17975
mp 1148 17751 17976
intro 17977
+ 3103 1
= 17979 69
imp 17980 89
all 17981
imp 17982 89
= 25 3103
imp 17984 89
all 17985
imp 17986 89
= 3243 5
imp 17988 89
all 17989
imp 17990 89
imp 17991 126
imp 3251 17992
spec 3418 3105 3419
spec 17993 59 17994
= 5 3105
spec 3447 3105 3448
mp 17996 17997 3109
mp 17987 17995 17998
= 3243 153
imp 18000 89
all 18001
imp 18002 89
imp 587 18003
imp 3307 18004
= 152 896
imp 18006 89
all 18007
imp 18008 89
imp 113 18009
imp 3311 18010
all 18011
= 3323 153
imp 18013 89
all 18014
imp 18015 89
imp 113 18016
imp 8452 18017
all 18018
all 18019
spec 162 5 2311
spec 18020 5 18021
spec 18012 51 18022
spec 18005 1 18023
mp 3482 18024 3528
mp 587 18025 2311
mp 17983 17999 18026
intro 18027
gen 18028
gen 18029
mp 1126 17978 18030
intro 18031
+ 3821 1
= 18033 4504
imp 18034 89
all 18035
imp 18036 89
= 10533 18
imp 18038 89
all 18039
imp 18040 89
imp 18041 1608
all 18042
spec 171 5 2311
spec 18043 1 18044
spec 169 51 18045
= 174 4504
imp 18047 89
all 18048
imp 18049 89
= 18033 173
imp 18051 89
all 18052
imp 18053 89
+ 3826 1
= 18055 266
imp 18056 89
all 18057
imp 18058 89
= 18055 5
imp 18060 89
all 18061
imp 18062 89
imp 5074 18063
imp 18059 18064
+ 6312 1
= 18066 17
imp 18067 89
all 18068
imp 18069 89
= 18066 5
imp 18071 89
all 18072
imp 18073 89
imp 113 18074
imp 18070 18075
all 18076
spec 130 4504 2311
spec 18077 6 18078
spec 18065 5273 18079
= 4504 6
imp 4509 18063
spec 115 4504 2311
spec 18082 6 18083
refl 6
law 18085
subst 17872 6 4499 4524 18086
subst 4509 4499 6 18087 4507
mp 18081 18084 18088
mp 18054 18080 18089
= 7 4504
imp 18091 89
all 18092
imp 18093 89
= 406 173
imp 18095 89
all 18096
imp 18097 89
imp 191 5074
imp 18098 18099
spec 12597 198 12598
spec 18100 5273 18101
mp 178 18102 2311
= 198 5273
spec 5268 5273 5269
subst 5276 5273 435 5275 5290
subst 5267 435 5273 18106 5299
mp 18104 18105 18107
mp 18094 18103 18108
mp 18050 18090 18109
mp 18037 18046 18110
intro 18111
gen 18112
gen 18113
mp 1119 18032 18114
intro 18115
= 721 924
imp 18117 89
all 18118
imp 18119 89
* 117 64
= 18121 69
spec 18118 64 2311
* 132 5780
= 18124 1
* 1104 5
* 896 17
= 18127 822
refl 18126
law 18129
subst 18128 1104 17 2311 18130
= 1 18127
spec 10426 5 10427
subst 18132 18126 18121 18133 18130
subst 18125 18126 69 18131 18134
mp 18122 18123 18135
intro 18136
mp 18120 2311 18137
intro 18138
gen 18139
mp 1107 2311 18140
intro 18141
dne 18142
intro 18143
gen 18144
gen 18145
gen 18146
mp 1116 18116 18147
intro 18148
= 51 370
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
imp 368 18154
imp 18155 89
= 51 305
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
imp 303 18161
imp 18162 89
s 3853
+ 18164 1
= 18165 388
imp 18166 89
all 18167
imp 18168 89
+ 393 3853
= 51 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18169 18175
imp 18176 89
imp 18163 18177
imp 381 18178
all 18179
all 18180
imp 18156 89
imp 18181 18182
imp 18183 89
imp 18184 89
imp 18156 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
spec 1100 51 2311
s 15870
= 362 18192
imp 18193 89
all 18194
imp 18195 89
* 1 18192
+ 18197 51
= 51 18198
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
imp 18196 18203
imp 18204 89
* 173 51
s 18206
= 7 18207
imp 18208 89
all 18209
imp 18210 89
* 1 18207
+ 18212 5
= 51 18213
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
imp 18211 18218
imp 18219 89
+ 6148 1
* 386 51
s 18222
= 18221 18223
imp 18224 89
all 18225
imp 18226 89
* 1 18223
+ 18228 6130
= 51 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 18227 18234
imp 18235 89
imp 18220 18236
imp 381 18237
all 18238
all 18239
imp 18205 89
imp 18240 18241
imp 18242 89
imp 18243 89
imp 18205 18244
imp 18245 89
spec 18188 51 2311
+ 361 0
= 18248 18192
spec 18194 0 2311
= 18248 1
= 1 18192
= 18192 1
= 18192 198
refl 18192
law 18255
subst 18254 15870 51 15885 18256
subst 18253 361 4138 4181 18257
subst 18252 18192 4138 18258 18256
+ 4138 0
add0 4138
law 18261
= 18248 5278
refl 18248
law 18264
subst 18263 361 4138 4181 18265
subst 18251 18260 4138 18262 18266
subst 18251 4138 18192 18259 18267
mp 18249 18250 18268
intro 18269
mp 18196 2311 18270
* 0 18192
+ 18272 51
= 51 18273
spec 18200 0 2311
= 1 18273
= 18273 1
+ 0 51
spec 3 51 2311
= 18273 5273
= 18272 1
* 0 4138
spec 49 4138 2311
= 18272 48
refl 18272
law 18285
subst 18284 18192 4138 18258 18286
subst 18281 18282 0 18283 18287
refl 18273
law 18289
subst 18280 18272 0 18288 18290
subst 18277 18278 51 18279 18291
subst 18276 18273 51 18292 18290
mp 18274 18275 18293
intro 18294
mp 18202 18271 18295
intro 18296
mp 18205 2311 18297
mp 18240 2311 12610
mp 18205 18299 18297
intro 18300
mp 18243 18298 18301
intro 18302
mp 18246 18247 18303
intro 18304
mp 18190 18191 18305
intro 18306
gen 18307
mp 1103 18149 18308
intro 18309
imp 708 2623
imp 2789 18311
imp 5697 2867
imp 18313 89
imp 18314 89
all 18315
imp 18316 89
imp 18317 2876
imp 18318 89
imp 18319 89
imp 7227 18320
imp 18321 89
imp 18322 89
imp 8179 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
imp 1983 18328
imp 2051 743
imp 18330 89
imp 18329 18331
imp 18332 89
imp 2647 1976
imp 18333 18334
all 18335
imp 2949 654
imp 708 2983
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 2993 726
imp 719 18343
imp 18344 89
imp 18342 18345
imp 18346 89
imp 18347 89
imp 18337 18348
imp 18349 89
imp 18350 89
imp 655 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
imp 649 18356
imp 18357 745
imp 18358 89
imp 628 2935
imp 18359 18360
all 18361
all 18362
spec 878 132 2311
spec 18363 117 18364
spec 18336 17 18365
spec 18312 5 18366
mp 1051 18367 2311
mp 776 18368 2311
= 69 245
= 1104 382
= 925 382
imp 18372 89
imp 923 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 919 18378
imp 18379 89
imp 915 18380
imp 18381 89
= 3221 469
imp 18383 89
imp 895 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 1168 18389
imp 18390 89
imp 790 18391
imp 18392 89
= 897 469
imp 18394 89
imp 895 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
imp 1168 18400
imp 18401 89
imp 4615 18402
imp 18403 89
imp 18404 903
imp 18393 18405
= 3323 521
imp 18407 89
imp 4642 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 3492 18413
imp 18414 89
imp 1762 18415
imp 18416 89
imp 656 196
+ 3324 1
= 18419 521
imp 18420 89
imp 4642 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 3492 18426
imp 18427 89
imp 18418 18428
imp 18429 89
imp 18430 109
imp 18417 18431
all 18432
= 925 662
imp 18434 89
imp 923 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 919 18440
imp 18441 89
imp 915 18442
imp 18443 89
= 938 662
imp 18445 89
imp 923 18446
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
imp 919 18451
imp 18452 89
imp 937 18453
imp 18454 89
imp 18455 109
imp 18444 18456
all 18457
all 18458
spec 954 245 2311
spec 18459 17 18460
spec 18433 5 18461
spec 18406 1 18462
mp 18382 18463 2311
+ 70 0
= 18465 245
imp 18466 89
imp 919 18467
imp 18468 89
= 152 469
imp 18470 89
imp 895 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 1168 18476
imp 18477 89
imp 1903 18478
imp 18479 89
imp 2817 18480
imp 18397 18417
all 18482
imp 3034 18444
all 18484
all 18485
spec 968 245 2311
spec 18486 17 18487
spec 18483 1 18488
spec 18481 0 18489
imp 1018 587
imp 2892 18491
imp 9032 2983
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 3002
imp 18498 89
imp 18499 89
imp 18337 18500
imp 18501 89
imp 18502 89
imp 9018 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 2942 18508
imp 3015 743
imp 18510 89
imp 18509 18511
imp 18512 89
imp 9152 587
imp 18513 18514
all 18515
imp 3047 654
imp 708 3050
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 3056 726
imp 719 18523
imp 18524 89
imp 18522 18525
imp 18526 89
imp 18527 89
imp 18517 18528
imp 18529 89
imp 18530 89
imp 655 18531
imp 18532 89
imp 18533 89
all 18534
imp 18535 89
imp 649 18536
imp 18537 745
imp 18538 89
imp 18539 629
all 18540
all 18541
spec 751 245 2311
spec 18542 132 18543
spec 18516 117 18544
spec 18492 17 18545
mp 2789 18546 2311
mp 2813 18547 2311
mp 919 2311 18548
+ 153 0
= 18550 1
subst 8160 70 822 15823 8157
= 18550 5278
refl 18465
law 18554
subst 18553 70 822 15823 18555
subst 18551 15919 822 15923 18556
subst 18551 822 70 18552 18557
subst 18551 70 245 2311 18558
mp 18466 18549 18559
intro 18560
mp 18469 18490 18561
mp 2824 18464 18562
subst 1809 5 1 18563 4278
subst 18371 1 5 18564 2311
mp 18370 2311 18565
intro 18566
gen 18567
mp 9501 18369 18568
intro 18569
dne 18570
intro 18571
intro 18572
intro 18573
gen 18574
gen 18575
gen 18576
gen 18577
gen 18578
mp 1071 18310 18579
intro 18580
spec 4707 17 4708
imp 191 587
imp 17865 18583
spec 3520 198 3521
spec 18584 17 18585
imp 102 439
spec 180 0 2311
spec 18587 1 18588
mp 102 18589 3629
mp 439 18586 18590
mp 959 2311 2311
intro 18592
intro 18593
mp 963 2311 18594
intro 18595
dne 18596
mp 959 18591 18597
mp 919 18582 18598
mp 2656 18599 4458
intro 18600
dne 18601
intro 18602
mp 915 2311 18603
spec 930 1 2311
mp 964 18605 2311
intro 18606
intro 18607
mp 933 18604 18608
intro 18609
intro 18610
gen 18611
gen 18612
gen 18613
gen 18614
mp 969 18581 18615
intro 18616
mp 933 2311 2311
intro 18618
intro 18619
mp 935 2311 18620
intro 18621
dne 18622
mp 919 18623 4075
= 152 245
imp 18625 89
imp 895 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 1168 18631
imp 18632 89
imp 1903 18633
mp 18632 2311 2311
intro 18635
intro 18636
mp 18634 2311 18637
intro 18638
dne 18639
mp 1168 18640 4252
= 117 17
imp 18642 192
+ 886 5
= 18644 245
imp 18645 89
imp 1284 18646
imp 18647 89
= 406 382
imp 18649 89
all 18650
imp 18651 89
+ 3731 17
= 18653 382
imp 18654 89
imp 18652 18655
imp 18656 89
= 6220 382
imp 18658 89
imp 4642 18659
imp 18660 89
= 132 117
imp 18662 904
imp 18663 89
imp 18661 18664
imp 18657 18665
= 244 469
imp 18667 89
all 18668
imp 18669 89
+ 3875 117
= 18671 469
imp 18672 89
imp 18670 18673
imp 18674 89
+ 4045 1
= 18676 469
imp 18677 89
imp 8538 18678
imp 18679 89
= 245 5
imp 3267 89
imp 18681 18682
imp 18683 89
imp 18680 18684
imp 18675 18685
all 18686
= 3948 521
imp 18688 89
imp 12390 18689
imp 18690 89
= 7 521
imp 18692 89
all 18693
imp 18694 89
+ 5808 1
= 18696 521
imp 18697 89
imp 18695 18698
imp 18699 89
= 382 5
imp 18701 904
imp 18702 89
imp 18700 18703
imp 18691 18704
all 18705
all 18706
+ 9943 17
= 18708 662
imp 18709 89
imp 11272 18710
imp 18711 89
= 7 662
imp 18713 89
all 18714
imp 18715 89
+ 5819 1
= 18717 662
imp 18718 89
imp 18716 18719
imp 18720 89
imp 18721 906
imp 18712 18722
all 18723
all 18724
all 18725
= 887 791
imp 18727 89
imp 885 18728
imp 18729 89
= 897 791
imp 18731 89
imp 895 18732
imp 18733 89
imp 18734 906
imp 18730 18735
all 18736
all 18737
all 18738
all 18739
spec 913 245 2311
spec 18740 132 18741
spec 18726 117 18742
spec 18707 5 18743
spec 18687 17 18744
spec 18666 1 18745
mp 18648 18746 2311
mp 18628 18747 2311
mp 18642 2311 2311
intro 18749
intro 18750
mp 18643 18748 18751
intro 18752
dne 18753
intro 18754
mp 18625 2311 2311
intro 18756
intro 18757
mp 18627 2311 18758
intro 18759
dne 18760
mp 18625 18755 18761
intro 18762
mp 895 2311 2311
intro 18764
intro 18765
mp 18627 2311 18766
intro 18767
dne 18768
mp 895 18763 18769
intro 18770
mp 18628 18771 2311
mp 18642 2311 18772
intro 18773
gen 18774
mp 18630 18641 18775
intro 18776
dne 18777
intro 18778
mp 926 2311 2311
intro 18780
intro 18781
mp 928 2311 18782
intro 18783
dne 18784
mp 926 18779 18785
intro 18786
mp 923 2311 2311
intro 18788
intro 18789
mp 928 2311 18790
intro 18791
dne 18792
mp 923 18787 18793
intro 18794
mp 929 18795 2311
mp 37 2311 18796
intro 18797
gen 18798
mp 931 18624 18799
intro 18800
dne 18801
mp 109 2311 18802
intro 18803
mp 937 2311 2311
intro 18805
intro 18806
mp 948 2311 18807
intro 18808
dne 18809
mp 654 18810 2311
subst 2142 1 0 18811 3101
mp 935 2311 5921
intro 18813
dne 18814
mp 654 18815 2311
subst 903 0 1 18812 18816
mp 109 2311 18817
intro 18818
mp 1576 18804 18819
intro 18820
dne 18821
intro 18822
intro 18823
gen 18824
gen 18825
gen 18826
gen 18827
mp 955 18617 18828
intro 18829
= 245 198
imp 18831 89
all 18832
spec 880 132 2311
imp 12594 587
imp 13398 18835
spec 3520 173 3521
spec 18836 132 18837
spec 18587 17 18588
mp 2661 18839 2668
mp 13394 18838 18840
mp 885 2311 2311
intro 18842
intro 18843
mp 890 2311 18844
intro 18845
dne 18846
mp 885 18841 18847
mp 3492 18834 18848
= 132 17
imp 902 89
imp 18850 18851
imp 18852 89
= 244 6
imp 18854 89
all 18855
imp 18856 89
* 198 132
+ 18858 117
= 18859 382
imp 18860 89
imp 18857 18861
imp 18862 89
* 198 17
+ 18864 5
= 18865 382
imp 18866 89
imp 178 18867
imp 18868 89
imp 2496 5841
imp 3983 18870
spec 219 132 2311
spec 18871 17 18872
+ 15373 17
= 18874 469
+ 58 132
= 18876 469
imp 18877 1172
imp 18875 18878
imp 18098 18879
= 244 266
imp 18881 89
all 18882
imp 18883 89
+ 16520 117
= 18885 521
+ 4742 245
= 18887 521
imp 18888 209
imp 18886 18889
imp 18884 18890
all 18891
= 2092 243
imp 18893 89
all 18894
imp 18895 89
+ 2093 132
= 18897 662
= 272 662
imp 18899 209
imp 18898 18900
imp 18896 18901
all 18902
all 18903
= 252 791
= 255 791
imp 18906 209
imp 18905 18907
imp 250 18908
all 18909
all 18910
all 18911
= 252 1702
= 255 1702
imp 18914 209
imp 18913 18915
imp 250 18916
all 18917
all 18918
all 18919
all 18920
spec 264 382 2311
spec 18921 1 18922
spec 18912 5 18923
spec 18904 117 18924
spec 18892 17 18925
spec 18880 132 18926
mp 178 18927 2311
mp 18866 18928 2311
mp 18860 18929 2311
mp 8452 18873 18930
= 2092 173
imp 18932 89
all 18933
imp 18934 89
+ 13247 132
= 18936 469
+ 58 17
= 18938 469
imp 18939 2496
imp 18937 18940
imp 18935 18941
= 1948 266
imp 18943 89
all 18944
imp 18945 89
+ 16520 245
= 18947 521
+ 4742 117
= 18949 521
imp 18950 209
imp 18948 18951
imp 18946 18952
all 18953
= 2366 243
imp 18955 89
all 18956
imp 18957 89
+ 2093 382
= 18959 662
imp 18960 18900
imp 18958 18961
all 18962
all 18963
spec 18912 117 18923
spec 18964 5 18965
spec 18954 132 18966
spec 18942 17 18967
mp 18857 18968 2311
mp 18860 18969 2311
mp 18866 18970 2311
mp 8638 18931 18971
mp 18850 2311 18972
+ 18858 5
= 18859 18974
= 3773 42
imp 18976 18850
= 10482 13
imp 18978 18681
all 18979
spec 46 117 2311
spec 18980 5 18981
spec 18977 18858 18982
= 18936 1
= 18874 18938
subst 2624 132 17 18972 13228
refl 18865
law 18987
subst 18985 17 132 18986 18988
= 1 18874
subst 18990 18865 382 2311 18988
subst 11594 18865 18974 18989 18991
subst 18984 382 18974 18992 2311
mp 18975 18983 18993
mp 902 18973 18994
intro 18995
intro 18996
mp 18866 2311 2311
intro 18998
intro 18999
mp 18868 2311 19000
intro 19001
dne 19002
mp 18866 18997 19003
intro 19004
mp 178 2311 2311
intro 19006
intro 19007
mp 18868 2311 19008
intro 19009
dne 19010
mp 178 19005 19011
intro 19012
+ 568 17
= 19014 469
imp 19015 89
imp 5074 19016
imp 19017 89
subst 19018 245 198 2311 2311
mp 18869 19013 19019
intro 19020
mp 18860 2311 2311
intro 19022
intro 19023
mp 18862 2311 19024
intro 19025
dne 19026
mp 18860 19021 19027
intro 19028
mp 18857 2311 2311
intro 19030
intro 19031
mp 18862 2311 19032
intro 19033
dne 19034
mp 18857 19029 19035
intro 19036
= 2092 5
imp 19038 89
all 19039
imp 19040 89
+ 3699 132
= 19042 469
imp 19043 89
imp 19041 19044
imp 19045 89
subst 19046 245 198 2311 2311
mp 18863 19037 19047
mp 18853 2311 19048
intro 19049
gen 19050
mp 18833 18849 19051
intro 19052
dne 19053
intro 19054
intro 19055
gen 19056
gen 19057
gen 19058
gen 19059
gen 19060
gen 19061
mp 914 18830 19062
intro 19063
spec 203 1 2311
mp 197 19065 4713
intro 19066
gen 19067
mp 881 19064 19068
intro 19069
imp 5125 431
spec 433 17 2311
spec 19071 1 19072
mp 744 2311 2311
intro 19074
intro 19075
mp 746 2311 19076
intro 19077
dne 19078
mp 742 19079 2311
subst 3196 5 0 19080 2311
mp 4858 19073 19081
subst 2142 1 51 19082 3101
spec 92 117 2311
subst 973 51 1 19083 19084
mp 641 2311 19085
intro 19086
mp 741 2311 2311
intro 19088
intro 19089
mp 746 2311 19090
intro 19091
dne 19092
mp 649 19093 2311
spec 9500 1 2311
imp 1018 8182
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 1026 840
imp 833 19101
imp 19102 89
imp 19100 19103
imp 19104 89
imp 19105 89
imp 983 19106
imp 19107 89
imp 19108 89
imp 981 19109
imp 19110 89
imp 708 709
imp 19111 19112
imp 2764 9034
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
= 1744 17
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
imp 2327 19123
imp 1743 19124
imp 19125 89
imp 19118 19126
imp 19127 89
imp 19128 89
imp 2730 19129
imp 19130 89
imp 19131 89
imp 2729 19132
imp 19133 89
imp 1018 1019
imp 19134 19135
all 19136
= 822 521
imp 19138 89
imp 5697 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 2873 5624
imp 2029 19145
imp 19146 89
imp 19144 19147
imp 19148 89
imp 19149 89
imp 7227 19150
imp 19151 89
imp 19152 89
imp 8179 19153
imp 19154 89
imp 1776 2320
imp 19155 19156
all 19157
all 19158
imp 9032 824
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
imp 834 9044
imp 2992 19165
imp 19166 89
imp 19164 19167
imp 19168 89
imp 19169 89
imp 790 19170
imp 19171 89
imp 19172 89
imp 9018 19173
imp 19174 89
imp 5217 866
imp 19175 19176
all 19177
all 19178
all 19179
spec 872 117 2311
spec 19180 132 19181
spec 19159 17 19182
spec 19137 1 19183
spec 19113 5 19184
mp 737 19185 2311
mp 776 19186 2311
mp 638 19095 19187
intro 19188
mp 9502 2311 19189
intro 19190
gen 19191
mp 739 19094 19192
intro 19193
dne 19194
mp 641 2311 19195
intro 19196
mp 742 19087 19197
intro 19198
dne 19199
intro 19200
intro 19201
gen 19202
gen 19203
gen 19204
gen 19205
mp 879 19070 19206
intro 19207
imp 810 1556
imp 19209 89
imp 19210 89
imp 377 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 1732 109
imp 6665 19220
imp 6533 7694
imp 19222 89
imp 19223 89
imp 377 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 6544 109
imp 19232 19233
all 19234
imp 5427 109
imp 6891 19236
all 19237
all 19238
spec 781 245 2311
spec 19239 117 19240
spec 19235 1 19241
spec 19221 5 19242
mp 821 19243 2311
mp 19219 19244 2311
subst 1733 1 5 19245 2311
intro 19246
mp 823 2311 2311
intro 19248
intro 19249
mp 825 2311 19250
intro 19251
dne 19252
mp 823 19247 19253
intro 19254
mp 821 2311 2311
intro 19256
intro 19257
mp 825 2311 19258
intro 19259
dne 19260
mp 821 19255 19261
intro 19262
mp 826 19263 2311
mp 9165 2311 19264
intro 19265
gen 19266
mp 828 2311 19267
intro 19268
dne 19269
intro 19270
mp 842 2311 2311
intro 19272
intro 19273
mp 844 2311 19274
intro 19275
dne 19276
mp 842 19271 19277
intro 19278
mp 829 2311 2311
intro 19280
intro 19281
mp 844 2311 19282
intro 19283
dne 19284
mp 829 19279 19285
intro 19286
mp 845 2311 2311
intro 19288
intro 19289
mp 847 2311 19290
intro 19291
dne 19292
mp 845 19287 19293
intro 19294
mp 790 2311 2311
intro 19296
intro 19297
mp 847 2311 19298
intro 19299
dne 19300
mp 790 19295 19301
intro 19302
mp 848 2311 2311
intro 19304
intro 19305
mp 850 2311 19306
intro 19307
dne 19308
mp 848 19303 19309
intro 19310
mp 788 2311 2311
intro 19312
intro 19313
mp 850 2311 19314
intro 19315
dne 19316
mp 788 19311 19317
intro 19318
mp 851 19319 2311
intro 19320
intro 19321
gen 19322
gen 19323
gen 19324
gen 19325
gen 19326
mp 873 19208 19327
intro 19328
= 244 3650
imp 19330 89
all 19331
imp 19332 89
+ 3655 132
= 17 19334
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
imp 19333 19339
imp 19340 89
imp 19341 89
imp 3647 19342
imp 19343 89
imp 19344 89
imp 377 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
imp 3675 109
imp 19353 19354
all 19355
all 19356
imp 780 19357
all 19358
= 244 364
imp 19360 89
all 19361
imp 19362 89
+ 369 132
= 17 19364
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 19363 19369
imp 19370 89
imp 19371 89
imp 4847 19372
imp 19373 89
imp 19374 89
imp 377 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 4858 109
imp 19383 19384
all 19385
all 19386
ind 780
mp 4858 19073 2311
subst 2142 1 51 19389 3101
spec 19071 5 19072
mp 19383 19391 2311
subst 903 51 1 19390 19392
intro 19393
intro 19394
gen 19395
gen 19396
mp 19387 19388 19397
= 17 3676
imp 19399 89
imp 708 19400
imp 19401 89
imp 19402 89
all 19403
imp 10943 5601
imp 19405 89
imp 19406 89
imp 377 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 1018 3701
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
imp 19415 19420
imp 468 807
all 19422
all 19423
imp 19424 505
imp 19425 89
imp 19426 89
imp 377 19427
imp 19428 89
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
imp 1776 10292
imp 19436 89
imp 19437 89
all 19438
imp 19439 89
imp 19435 19440
all 19441
spec 578 117 2311
spec 19442 17 19443
spec 19421 5 19444
mp 19353 19445 2311
= 17 3699
imp 19447 89
imp 1018 19448
imp 19449 89
imp 19450 89
all 19451
= 244 5587
imp 19453 89
all 19454
imp 19455 89
+ 5592 132
= 17 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 19456 19462
imp 19463 89
imp 19464 89
imp 10943 19465
imp 19466 89
imp 19467 89
imp 377 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 11037 5546
imp 19477 89
imp 19478 89
imp 377 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 2764 10292
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19487 19492
spec 10321 117 10322
spec 19493 5 19494
mp 19476 19495 2311
= 13715 1
mp 19447 2311 2311
intro 19498
intro 19499
mp 19449 2311 19500
intro 19501
dne 19502
subst 643 17 3699 19503 3387
= 13715 5677
imp 2764 903
imp 7328 19506
imp 2838 9852
imp 19508 89
imp 19509 89
imp 377 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 2865 109
imp 19518 19519
all 19520
spec 19521 5 2311
spec 19507 1 19522
= 117 1072
imp 19524 89
imp 2916 19525
mp 2916 2311 2311
intro 19527
intro 19528
mp 19526 2311 19529
intro 19530
dne 19531
mp 2916 19523 19532
mp 1018 2311 2311
intro 19534
intro 19535
mp 19449 2311 19536
intro 19537
dne 19538
mp 1018 19533 19539
refl 1072
law 19541
subst 19505 5 1 19540 19542
subst 19497 3699 17 19504 19543
mp 19524 2311 2311
intro 19545
intro 19546
mp 19526 2311 19547
intro 19548
dne 19549
subst 3999 1072 17 19544 19550
mp 18642 2311 19551
intro 19552
gen 19553
mp 19452 19496 19554
intro 19555
dne 19556
mp 37 2311 19557
intro 19558
gen 19559
mp 19404 19446 19560
intro 19561
dne 19562
intro 19563
intro 19564
gen 19565
gen 19566
intro 19567
gen 19568
mp 19359 19398 19569
gen 19570
mp 782 19329 19571
intro 19572
spec 439 0 2311
subst 587 51 1 19083 19574
mp 587 2311 19575
intro 19576
mp 919 7992 3526
spec 7991 5 19578
spec 7989 1 19579
mp 628 19580 2311
mp 587 2311 19581
intro 19582
mp 742 19577 19583
intro 19584
dne 19585
intro 19586
intro 19587
gen 19588
gen 19589
gen 19590
gen 19591
mp 752 19573 19592
intro 19593
imp 516 587
all 19595
imp 630 19596
all 19597
imp 430 587
all 19599
ind 630
imp 4858 431
spec 433 5 2311
spec 19602 1 19603
mp 430 19604 2311
subst 2142 1 51 19605 3101
spec 97 51 2311
subst 587 51 1 19606 19607
intro 19608
gen 19609
mp 19600 19601 19610
subst 1809 5 568 4289 4278
spec 593 117 17866
imp 708 587
spec 19614 1 2311
mp 567 19615 4297
mp 587 19613 19616
mp 1168 19617 2311
subst 587 568 5 19612 19618
mp 583 2311 19619
intro 19620
gen 19621
mp 574 3712 19622
intro 19623
dne 19624
intro 19625
gen 19626
intro 19627
gen 19628
mp 19598 19611 19629
intro 19630
gen 19631
mp 633 19594 19632
intro 19633
+ 15870 1
= 19635 69
imp 19636 89
all 19637
imp 19638 89
= 435 15870
imp 19640 89
all 19641
imp 19642 89
= 19635 5
imp 19644 89
all 19645
imp 19646 89
imp 19647 587
imp 19643 19648
spec 3520 15870 3521
spec 19649 59 19650
= 51 15870
imp 3374 587
spec 115 51 2311
spec 19653 15870 19654
= 1 15870
refl 15870
law 19657
subst 19656 15870 51 15885 19658
mp 19652 19655 19659
mp 19643 19651 19660
= 19635 153
imp 19662 89
all 19663
imp 19664 89
imp 587 19665
imp 919 19666
= 3423 896
imp 19668 89
all 19669
imp 19670 89
imp 113 19671
imp 1168 19672
all 19673
spec 3507 5 3508
spec 19674 51 19675
spec 19667 1 19676
mp 583 19677 2311
mp 587 19678 2311
mp 19639 19661 19679
intro 19680
intro 19681
gen 19682
gen 19683
mp 595 19634 19684
intro 19685
imp 19404 89
= 117 3699
imp 19688 89
imp 1018 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
s 16846
= 7 19695
imp 19696 89
all 19697
imp 19698 89
* 1 19695
+ 19700 5
= 117 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 19699 19706
imp 19707 89
imp 19708 89
all 19709
imp 11108 89
all 19711
imp 19712 89
all 19713
spec 462 5 2311
spec 19714 1 19715
spec 460 117 19716
= 132 5677
imp 19718 89
imp 2764 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
spec 19722 1 2311
= 132 370
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 368 19730
imp 19731 89
= 382 305
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 303 19737
imp 19738 89
= 382 670
imp 19740 89
all 19741
imp 19742 89
imp 19743 89
imp 669 19744
imp 19745 89
imp 19739 19746
imp 661 19747
all 19748
all 19749
= 174 683
imp 19751 89
all 19752
imp 19753 89
+ 688 17
= 132 19755
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
imp 19754 19760
imp 19761 89
imp 19762 89
imp 19750 19763
imp 19764 89
imp 19765 89
imp 19732 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
spec 1016 17 2311
= 362 5251
imp 19773 89
all 19774
imp 19775 89
+ 11177 51
= 117 19777
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
imp 19776 19782
imp 19783 89
* 386 132
s 19785
= 524 19786
imp 19787 89
all 19788
imp 19789 89
* 1 19786
+ 19791 522
= 245 19792
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
imp 19790 19797
imp 19798 89
imp 1423 19799
imp 520 19800
all 19801
all 19802
imp 19803 19709
imp 19804 89
imp 19805 89
imp 19784 19806
imp 19807 89
spec 19769 5 2311
mp 19784 2311 2311
= 406 2497
imp 19811 89
all 19812
imp 19813 89
* 11216 245
s 19815
= 665 19816
imp 19817 89
all 19818
imp 19819 89
* 1 19816
+ 19821 663
= 382 19822
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 19820 19827
imp 19828 89
imp 11915 19829
imp 19814 19830
* 386 382
s 19832
= 794 19833
imp 19834 89
all 19835
imp 19836 89
* 1 19833
+ 19838 792
= 469 19839
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
imp 19837 19844
imp 19845 89
imp 1299 19846
imp 5526 19847
all 19848
spec 19849 5 2311
spec 19831 1 19850
= 1984 991
imp 19852 89
all 19853
imp 19854 89
imp 12147 5074
imp 12390 19856
spec 12597 382 12598
spec 19857 464 19858
mp 520 19859 2311
spec 107 382 2311
mp 19855 19860 19861
mp 3644 19851 19862
mp 1423 19863 2311
intro 19864
intro 19865
gen 19866
gen 19867
mp 19803 2311 19868
mp 19708 19869 2311
intro 19870
mp 19805 19810 19871
intro 19872
mp 19808 19809 19873
intro 19874
mp 19771 19772 19875
intro 19876
mp 1018 2311 19877
* 3648 17
s 19879
= 385 19880
imp 19881 89
all 19882
imp 19883 89
* 1 19880
+ 19885 383
= 117 19886
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
imp 19884 19891
imp 19892 89
= 244 19880
imp 19894 89
all 19895
imp 19896 89
+ 19885 132
= 117 19898
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
imp 19897 19903
imp 19904 89
* 5585 117
s 19906
= 2092 19907
imp 19908 89
all 19909
imp 19910 89
* 1 19907
+ 19912 245
= 132 19913
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
imp 19911 19918
imp 19919 89
= 7 19907
imp 19921 89
all 19922
imp 19923 89
+ 19912 5
= 132 19925
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
imp 19924 19930
imp 19931 89
imp 19932 3999
imp 19920 19933
* 5530 132
s 19935
= 174 19936
imp 19937 89
all 19938
imp 19939 89
* 1 19936
+ 19941 17
= 245 19942
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
imp 19940 19947
imp 19948 89
= 7 19936
imp 19950 89
all 19951
imp 19952 89
+ 19941 5
= 245 19954
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
imp 19953 19959
imp 19960 89
imp 19961 109
imp 19949 19962
all 19963
imp 11915 109
imp 11903 19965
all 19966
all 19967
= 469 334
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
imp 332 19973
imp 19974 89
= 469 346
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
imp 345 19980
imp 19981 89
imp 19982 109
imp 19975 19983
all 19984
all 19985
all 19986
spec 359 17 2311
spec 19987 5 19988
spec 19968 243 19989
spec 19964 117 19990
spec 19934 3699 19991
mp 19905 19992 2311
= 2092 246
imp 19994 89
all 19995
imp 19996 89
= 1948 464
imp 19998 89
all 19999
imp 20000 89
* 464 117
s 20002
= 7 20003
imp 20004 89
all 20005
imp 20006 89
* 1 20003
+ 20008 5
= 132 20009
imp 20010 89
all 20011
imp 20012 89
imp 20013 89
imp 20007 20014
imp 20015 89
= 472 19907
imp 20017 89
all 20018
imp 20019 89
+ 19912 470
= 132 20021
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 20020 20026
imp 20027 89
imp 20016 20028
imp 20001 20029
imp 3644 19800
all 20031
spec 20032 132 2311
spec 20030 1 20033
spec 97 243 2311
mp 19997 20034 20035
mp 19708 20036 2311
mp 19893 19993 20037
mp 19688 19878 20038
intro 20039
mp 19691 19725 20040
intro 20041
mp 19724 2311 20042
intro 20043
gen 20044
mp 19710 19717 20045
intro 20046
dne 20047
intro 20048
mp 504 2311 2311
intro 20050
intro 20051
mp 506 2311 20052
intro 20053
dne 20054
mp 504 20049 20055
intro 20056
mp 488 2311 2311
intro 20058
intro 20059
mp 506 2311 20060
intro 20061
dne 20062
mp 488 20057 20063
intro 20064
mp 507 2311 2311
intro 20066
intro 20067
mp 509 2311 20068
intro 20069
dne 20070
mp 507 20065 20071
intro 20072
mp 509 2311 11805
intro 20074
dne 20075
mp 377 20073 20076
intro 20077
mp 510 20078 2311
mp 19694 2311 20079
intro 20080
gen 20081
mp 512 2311 20082
intro 20083
dne 20084
mp 19687 2311 20085
intro 20086
gen 20087
mp 515 2311 20088
intro 20089
dne 20090
intro 20091
gen 20092
gen 20093
gen 20094
mp 579 19686 20095
intro 20096
imp 321 89
all 20098
+ 1251 5
= 20100 17
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
imp 345 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
* 198 5
spec 451 20111 2311
spec 20110 17 20112
imp 353 89
all 20114
imp 20115 89
spec 20114 1 2311
= 20100 245
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
imp 345 20122
imp 20123 89
imp 20124 353
* 1181 1
+ 20126 5
= 20127 382
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
imp 10974 20132
imp 20133 89
imp 20134 10983
all 20135
= 314 469
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
imp 303 20141
imp 20142 89
= 469 305
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
imp 303 20148
imp 20149 89
imp 20143 20150
all 20151
all 20152
spec 456 117 2311
spec 20153 17 20154
spec 20136 5 20155
spec 20125 1 20156
mp 321 20157 2311
mp 312 20117 20158
intro 20159
mp 20116 2311 20160
intro 20161
gen 20162
mp 20099 20113 20163
intro 20164
dne 20165
gen 20166
gen 20167
gen 20168
mp 463 20097 20169
intro 20170
mp 303 2311 2311
intro 20172
intro 20173
mp 320 2311 20174
intro 20175
dne 20176
mp 303 2311 20177
mp 318 2311 2311
intro 20179
intro 20180
mp 320 2311 20181
intro 20182
dne 20183
spec 336 1 2311
+ 13305 17
= 20186 42
= 1251 333
spec 66 299 2311
spec 20188 1 20189
refl 314
law 20191
subst 20187 313 304 20190 20192
= 1 20186
subst 20194 314 132 2311 20192
subst 5841 314 305 20193 20195
mp 306 20185 20196
intro 20197
mp 338 2311 20198
intro 20199
gen 20200
mp 317 20184 20201
intro 20202
dne 20203
mp 309 20178 20204
intro 20205
intro 20206
gen 20207
gen 20208
gen 20209
gen 20210
mp 457 20171 20211
intro 20212
= 284 173
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
imp 283 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 450 20223
all 20224
= 4743 0
imp 20226 89
all 20227
imp 20228 89
imp 20229 89
imp 4741 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
ind 450
+ 58 0
= 20237 0
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
imp 439 20242
imp 20243 89
spec 20233 0 2311
* 198 0
+ 20246 0
= 20247 0
spec 20239 0 2311
* 6 0
+ 20250 0
= 20251 1
mul0 198
law 20253
add0 20246
law 20255
subst 20252 20246 0 20254 20256
mp 20248 20249 20257
intro 20258
mp 20241 17798 20259
intro 20260
mp 20244 20245 20261
intro 20262
mp 20235 20236 20263
+ 254 5
= 20265 266
imp 20266 89
all 20267
imp 20268 89
imp 20269 89
imp 4758 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
mp 444 2311 2311
intro 20276
intro 20277
mp 446 2311 20278
intro 20279
dne 20280
+ 16438 5
= 20282 243
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
imp 4773 20287
imp 20288 89
imp 20289 89
all 20290
imp 20291 89
= 6 266
imp 20293 89
= 11211 243
imp 20295 89
all 20296
imp 20297 89
+ 254 173
= 20299 266
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
imp 20298 20304
imp 20305 89
spec 20290 6 2311
imp 4503 89
= 11217 5
imp 20309 89
all 20310
imp 20311 89
imp 20308 20312
imp 5074 20313
spec 215 6 2311
spec 20314 266 20315
mp 12546 20316 2311
mp 20294 20317 2311
mp 20298 2311 20318
+ 271 6
= 20320 173
spec 20301 1 2311
+ 251 173
= 20323 1
s 284
+ 251 17
s 20326
= 20327 198
refl 20325
law 20329
subst 20328 284 17 2311 20330
addS 271 5
law 20332
subst 20324 20325 173 20331 20333
mp 20321 20322 20334
intro 20335
mp 20303 20319 20336
intro 20337
mp 20306 20307 20338
intro 20339
mp 20292 2311 20340
intro 20341
+ 254 0
= 20343 266
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
imp 13398 20348
imp 20349 89
spec 20290 0 2311
spec 439 117 2311
mp 13398 2311 20352
* 266 198
+ 20354 0
= 20355 173
spec 20345 198 2311
* 243 6
+ 20358 0
= 20359 1
+ 271 266
+ 251 243
= 20362 1
+ 64 1
+ 64 173
= 20364 20365
= 1 243
subst 17872 6 266 2311 18086
refl 266
law 20369
subst 20367 266 6 20368 20370
+ 58 6
refl 20372
law 20373
subst 20366 6 266 20371 20374
subst 20363 20320 173 20334 20375
mulS 266 1
law 20377
add0 20354
law 20379
subst 20360 20354 20361 20378 20380
subst 20360 20361 173 20376 20381
mp 20356 20357 20382
intro 20383
mp 20347 20353 20384
intro 20385
mp 20350 20351 20386
intro 20387
mp 20292 2311 20388
intro 20389
mp 20294 20342 20390
intro 20391
dne 20392
mp 20292 2311 20393
intro 20394
gen 20395
mp 443 20281 20396
intro 20397
dne 20398
intro 20399
mp 283 2311 2311
intro 20401
intro 20402
mp 446 2311 20403
intro 20404
dne 20405
mp 283 20400 20406
mp 20275 2311 20407
intro 20408
gen 20409
mp 449 2311 20410
intro 20411
dne 20412
intro 20413
gen 20414
mp 20225 20264 20415
gen 20416
mp 452 20213 20417
intro 20418
gen 18590
mp 440 20419 20420
intro 20421
= 244 5251
imp 20423 89
all 20424
imp 20425 89
+ 11177 132
= 117 20427
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 20426 20432
imp 20433 89
imp 11185 3267
imp 20434 20435
= 174 5317
imp 20437 89
all 20438
imp 20439 89
+ 11142 17
= 132 20441
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
imp 20440 20446
imp 20447 89
= 7 5317
imp 20449 89
all 20450
imp 20451 89
+ 11142 5
= 132 20453
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
imp 20452 20458
imp 20459 89
imp 20460 109
imp 20448 20461
all 20462
= 382 334
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
imp 332 20468
imp 20469 89
= 382 346
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 345 20475
imp 20476 89
imp 20477 109
imp 20470 20478
all 20479
all 20480
all 20481
spec 359 5 2311
spec 20482 1 20483
spec 357 0 20484
spec 20463 17 20485
spec 20436 51 20486
mp 418 20487 2311
mp 377 20488 2311
intro 20489
mp 418 2311 2311
intro 20491
intro 20492
mp 420 2311 20493
intro 20494
dne 20495
mp 418 20490 20496
intro 20497
mp 405 2311 2311
intro 20499
intro 20500
mp 420 2311 20501
intro 20502
dne 20503
mp 405 20498 20504
intro 20505
mp 421 2311 2311
intro 20507
intro 20508
mp 423 2311 20509
intro 20510
dne 20511
mp 421 20506 20512
intro 20513
mp 423 2311 11805
intro 20515
dne 20516
mp 377 20514 20517
intro 20518
mp 424 20519 2311
mp 2316 2311 20520
intro 20521
gen 20522
mp 426 2311 20523
intro 20524
dne 20525
mp 2261 2311 20526
intro 20527
gen 20528
mp 429 2311 20529
intro 20530
dne 20531
intro 20532
gen 20533
gen 20534
mp 434 20422 20535
intro 20536
+ 1251 17
= 20538 245
imp 20539 89
all 20540
imp 20541 89
imp 20542 89
imp 332 20543
imp 20544 89
+ 13440 117
= 20546 382
imp 20547 89
all 20548
imp 20549 89
imp 20550 89
imp 13286 20551
imp 20552 89
= 7 12653
imp 20554 89
all 20555
imp 20556 89
+ 13440 5
= 20558 382
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
imp 20557 20563
imp 20564 89
imp 20565 903
imp 20553 20566
+ 13452 17
= 20568 469
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 12684 20573
imp 20574 89
= 7 12680
imp 20576 89
all 20577
imp 20578 89
+ 13452 5
= 20580 469
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
imp 20579 20585
imp 20586 89
imp 20587 109
imp 20575 20588
all 20589
= 272 521
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
imp 270 20595
imp 20596 89
= 284 521
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
imp 283 20602
imp 20603 89
imp 20604 109
imp 20597 20605
all 20606
all 20607
spec 296 132 2311
spec 20608 298 20609
spec 20590 5 20610
spec 20567 1 20611
+ 12658 5
= 382 20613
imp 20614 89
all 20615
imp 20616 89
imp 20617 89
imp 20557 20618
imp 20619 89
imp 20620 20565
+ 13474 5
= 20622 469
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
imp 1290 20627
imp 20628 89
imp 1299 20629
all 20630
= 521 305
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
imp 303 20636
imp 20637 89
= 314 521
imp 20639 89
all 20640
imp 20641 89
imp 20642 89
imp 303 20643
imp 20644 89
imp 20638 20645
all 20646
all 20647
spec 325 132 2311
spec 20648 117 20649
spec 20631 17 20650
spec 20621 5 20651
mp 341 20652 2311
mp 20545 20612 20653
spec 20621 1 20651
mp 353 20655 2311
mp 20124 20654 20656
intro 20657
intro 20658
gen 20659
gen 20660
gen 20661
gen 20662
gen 20663
mp 360 20537 20664
intro 20665
mp 311 2311 20174
intro 20667
dne 20668
mp 303 2311 20669
spec 20540 1 2311
= 20186 1
subst 20672 305 132 13229 20193
mp 315 20671 20673
intro 20674
mp 20542 2311 20675
intro 20676
gen 20677
mp 308 13220 20678
intro 20679
dne 20680
mp 318 20670 20681
intro 20682
intro 20683
gen 20684
gen 20685
gen 20686
gen 20687
mp 326 20666 20688
intro 20689
imp 256 89
all 20691
= 252 20326
= 3773 3822
imp 20694 18662
spec 18980 17 18981
spec 20695 251 20696
+ 16846 132
= 20698 1
= 382 1
+ 16438 117
+ 16846 117
= 20701 20702
= 406 246
imp 20704 89
all 20705
imp 20706 89
= 244 464
imp 20708 89
all 20709
imp 20710 89
+ 541 117
= 20712 382
+ 16438 132
= 20714 382
imp 20715 209
imp 20713 20716
imp 20711 20717
= 2092 991
imp 20719 89
all 20720
imp 20721 89
+ 682 132
= 20723 469
* 464 1
+ 20725 245
= 20726 469
imp 20727 209
imp 20724 20728
imp 20722 20729
all 20730
= 1948 2497
imp 20732 89
all 20733
imp 20734 89
+ 992 245
= 20736 521
* 991 1
+ 20738 17
= 20739 521
imp 20740 209
imp 20737 20741
imp 20735 20742
all 20743
all 20744
= 244 2552
imp 20746 89
all 20747
imp 20748 89
+ 2738 117
= 20750 662
* 2497 1
+ 20752 17
= 20753 662
imp 20754 209
imp 20751 20755
imp 20749 20756
all 20757
all 20758
all 20759
all 18912
spec 264 245 2311
spec 20761 132 20762
spec 20760 17 20763
spec 20745 117 20764
spec 20731 1 20765
spec 20718 5 20766
mp 20707 20767 2311
mp 256 20768 2311
mp 253 20769 2311
mp 113 8050 20770
= 2092 464
imp 20772 89
all 20773
imp 20774 89
= 20698 382
= 20701 382
imp 20777 1130
imp 20776 20778
imp 20775 20779
= 1948 991
imp 20781 89
all 20782
imp 20783 89
+ 682 245
= 20785 469
+ 20725 132
= 20787 469
imp 20788 209
imp 20786 20789
imp 20784 20790
all 20791
= 2366 2497
imp 20793 89
all 20794
imp 20795 89
+ 992 382
= 20797 521
imp 20798 20741
imp 20796 20799
all 20800
all 20801
spec 20760 117 20763
spec 20802 17 20803
spec 20792 5 20804
spec 20780 1 20805
mp 250 20806 2311
mp 253 20807 2311
mp 256 20808 2311
mp 209 20771 20809
subst 1809 5 1 20810 4278
subst 2142 1 5 20811 3101
refl 20326
law 20813
subst 20703 5 1 20812 20814
= 1 20712
refl 255
law 20817
subst 20816 255 245 2311 20818
subst 20700 255 20326 20815 20819
subst 20699 245 20326 20820 2311
mp 20693 20697 20821
mp 18642 2311 20822
intro 20823
gen 20824
mp 20692 2311 20825
intro 20826
dne 20827
mp 37 2311 20828
intro 20829
gen 20830
mp 275 2311 20831
intro 20832
dne 20833
intro 20834
mp 288 2311 2311
intro 20836
intro 20837
mp 290 2311 20838
intro 20839
dne 20840
mp 288 20835 20841
intro 20842
mp 290 2311 20403
intro 20844
dne 20845
mp 283 20843 20846
intro 20847
mp 291 20848 2311
intro 20849
mp 276 2311 2311
intro 20851
intro 20852
mp 278 2311 20853
intro 20854
dne 20855
mp 276 20850 20856
intro 20857
intro 4789
intro 20859
mp 278 2311 20860
intro 20861
dne 20862
mp 270 20858 20863
intro 20864
mp 279 20865 2311
intro 20866
intro 20867
gen 20868
gen 20869
gen 20870
gen 20871
mp 297 20690 20872
intro 20873
s 20698
+ 20875 1
= 20876 20698
imp 20877 89
all 20878
imp 20879 89
spec 186 252 2311
+ 20712 1
= 20882 20698
imp 20883 89
all 20884
imp 20885 89
= 20876 20712
imp 20887 89
all 20888
imp 20889 89
+ 20002 245
s 20891
+ 20892 1
+ 6361 132
= 20893 20894
imp 20895 89
all 20896
imp 20897 89
+ 20894 1
= 20899 5
imp 20900 89
all 20901
imp 20902 89
= 20893 5
imp 20904 89
all 20905
imp 20906 89
imp 20903 20907
imp 20898 20908
* 991 132
+ 20910 382
s 20911
+ 20912 1
= 20913 17
imp 20914 89
all 20915
imp 20916 89
= 20913 5
imp 20918 89
all 20919
imp 20920 89
imp 113 20921
imp 20917 20922
all 20923
s 252
spec 130 20925 2311
spec 20924 255 20926
spec 20909 252 20927
+ 16846 246
+ 20929 1
= 20930 20712
imp 20931 89
all 20932
imp 20933 89
= 20876 20929
imp 20935 89
all 20936
imp 20937 89
+ 20002 464
= 20893 20939
imp 20940 89
all 20941
imp 20942 89
+ 20939 1
= 20944 5
imp 20945 89
all 20946
imp 20947 89
imp 20948 20907
imp 20943 20949
spec 20924 20362 20926
spec 20950 255 20951
+ 16846 243
+ 20953 1
= 20954 20929
imp 20955 89
all 20956
imp 20957 89
= 20876 20953
imp 20959 89
all 20960
imp 20961 89
+ 20002 246
= 20893 20963
imp 20964 89
all 20965
imp 20966 89
+ 20963 1
= 20968 5
imp 20969 89
all 20970
imp 20971 89
imp 20972 20907
imp 20967 20973
+ 251 266
spec 20924 20975 20926
spec 20974 20362 20976
= 20925 20975
= 20875 1
imp 20979 20907
spec 115 20925 2311
spec 20980 20975 20981
= 1 20953
addS 251 117
law 20984
refl 20975
law 20986
subst 20983 20975 20925 20985 20987
mp 20978 20982 20988
mp 20962 20977 20989
+ 16846 1
= 20991 16846
imp 20992 89
all 20993
imp 20994 89
+ 20002 1
= 20996 20002
imp 20997 89
all 20998
imp 20999 89
+ 20002 5
= 20968 21001
imp 21002 89
all 21003
imp 21004 89
imp 19041 21005
imp 21000 21006
+ 20910 1
= 21008 20910
imp 21009 89
all 21010
imp 21011 89
+ 20910 17
+ 21013 1
+ 20910 5
= 21014 21015
imp 21016 89
all 21017
imp 21018 89
imp 113 21019
imp 21012 21020
all 21021
+ 11667 1
= 21023 117
imp 21024 89
all 21025
imp 21026 89
+ 11667 17
+ 21028 1
= 21029 140
imp 21030 89
all 21031
imp 21032 89
imp 113 21033
imp 21027 21034
all 21035
all 21036
spec 149 251 2311
spec 21037 251 21038
spec 21022 266 21039
spec 21007 243 21040
spec 97 251 2311
mp 20995 21041 21042
mp 250 21043 2311
mp 20958 20990 21044
mp 20938 20952 21045
+ 541 1
= 21047 20712
imp 21048 89
all 21049
imp 21050 89
= 20930 541
imp 21052 89
all 21053
imp 21054 89
= 20944 6361
imp 21056 89
all 21057
imp 21058 89
= 6362 5
imp 21060 89
all 21061
imp 21062 89
imp 21063 20948
imp 21059 21064
+ 20910 991
+ 21066 1
= 21067 17
imp 21068 89
all 21069
imp 21070 89
= 21067 5
imp 21072 89
all 21073
imp 21074 89
imp 113 21075
imp 21071 21076
all 21077
spec 130 20362 2311
spec 21078 254 21079
spec 21065 255 21080
* 246 173
+ 21082 1
= 21083 541
imp 21084 89
all 21085
imp 21086 89
= 20930 21082
imp 21088 89
all 21089
imp 21090 89
* 464 266
= 20944 21092
imp 21093 89
all 21094
imp 21095 89
+ 21092 1
= 21097 5
imp 21098 89
all 21099
imp 21100 89
imp 21101 20948
imp 21096 21102
spec 21078 20358 21079
spec 21103 254 21104
= 20362 20358
= 20929 1
imp 21107 20948
spec 115 20362 2311
spec 21108 20358 21109
= 1 21082
mulS 243 5
law 21112
refl 20358
law 21114
subst 21111 20358 20362 21113 21115
mp 21106 21110 21116
mp 21091 21105 21117
= 21097 682
imp 21119 89
all 21120
imp 21121 89
imp 5074 21122
imp 20001 21123
= 2366 991
imp 21125 89
all 21126
imp 21127 89
= 6375 992
imp 21129 89
all 21130
imp 21131 89
imp 113 21132
imp 21128 21133
all 21134
= 2498 117
imp 21136 89
all 21137
imp 21138 89
* 2497 17
+ 21140 1
= 21141 153
imp 21142 89
all 21143
imp 21144 89
imp 113 21145
imp 21139 21146
all 21147
all 21148
spec 162 243 2311
spec 21149 243 21150
spec 21135 6 21151
spec 21124 1 21152
mp 19997 21153 20035
mp 191 21154 2311
mp 21087 21118 21155
mp 21055 21081 21156
= 255 255
spec 21049 17 2311
mp 21158 21159 20818
intro 21160
mp 21051 21157 21161
mp 20934 21046 21162
mp 20890 20928 21163
= 255 252
= 20712 1
imp 21166 20903
spec 115 255 2311
spec 21167 252 21168
= 1 20698
refl 252
law 21171
subst 21170 252 245 2311 21172
subst 21166 245 252 21173 2311
mp 21165 21169 21174
mp 20886 21164 21175
mp 20880 20881 21176
intro 21177
imp 209 89
spec 241 1 2311
spec 240 5 21180
mp 21179 21181 2311
mp 191 21178 21182
intro 21183
dne 21184
intro 21185
intro 21186
intro 21187
gen 21188
gen 21189
gen 21190
gen 21191
gen 21192
gen 21193
mp 265 20874 21194
intro 21195
imp 2142 89
spec 214 5 15587
imp 1138 1130
spec 211 5 2311
spec 21199 1 21200
mp 205 21201 2311
mp 209 21198 21202
spec 3447 1 3448
subst 2142 1 5 2311 3101
mp 109 21204 21205
mp 113 2311 21206
intro 21207
mp 21197 21203 21208
intro 21209
gen 21210
gen 21211
mp 242 21196 21212
intro 21213
imp 122 89
= 226 225
= 225 7267
= 17 117
imp 21217 21218
imp 16275 21219
imp 1608 7269
all 21221
spec 231 5 2311
spec 21222 17 21223
spec 21220 1 21224
imp 17829 1172
spec 211 17 2311
spec 21226 5 21227
mp 21215 21228 2311
mp 1179 21225 21229
* 117 6
= 1 21231
refl 225
law 21233
subst 21232 225 226 2311 21234
mp 21216 21230 21235
subst 1809 5 17 21236 4278
mp 37 2311 21237
intro 21238
= 7267 225
imp 21240 18642
imp 137 21241
* 132 198
= 21243 226
imp 21244 8315
imp 3231 21245
all 21246
spec 231 17 2311
spec 21247 5 21248
spec 21242 1 21249
mp 122 21250 2311
mp 227 21251 2311
mp 37 2311 21252
intro 21253
mp 21215 21239 21254
intro 21255
dne 21256
intro 21257
gen 21258
gen 21259
gen 21260
mp 235 21214 21261
intro 21262
= 17437 0
= 132 133
= 1 6315
refl 3831
law 21267
subst 21266 3831 117 6319 21268
subst 21265 0 1 4711 21269
subst 3999 118 17 2311 21270
intro 21271
= 20364 0
= 14488 0
imp 21274 196
spec 223 64 2311
spec 21275 1 21276
+ 5780 5
= 21278 1
= 1 17838
mulS 1 5
law 21281
refl 17437
law 21283
subst 21280 17437 20364 21282 21284
subst 21279 17437 0 2311 21285
mp 21273 21277 21286
mp 196 21272 21287
intro 21288
+ 21231 17437
+ 21231 0
= 21290 21291
+ 1 17838
= 21293 5278
= 17838 0
imp 21294 21295
+ 1 17843
= 21297 13
= 17843 5
imp 21298 21299
all 21300
spec 46 17437 2311
spec 21301 0 21302
spec 21296 21231 21303
* 132 173
+ 21305 17838
= 21306 1
* 118 6
* 10532 173
= 21309 1
* 17 6
= 3558 1
+ 21305 0
= 1 21313
add0 21231
law 21315
refl 21291
law 21317
subst 21314 21291 21231 21316 21318
= 1 21305
refl 21231
law 21321
subst 21320 21231 21311 2311 21322
subst 21312 21231 21291 21319 21323
* 1 173
= 21309 21325
refl 21308
law 21327
subst 21326 118 17 2311 21328
subst 21310 21311 21291 21324 21329
+ 6130 117
+ 64 21331
+ 1 21332
= 1 21309
* 3822 4499
+ 5 132
* 21336 3782
= 21337 1
+ 1 64
+ 21339 21331
+ 16533 1
+ 5 14488
= 21341 21342
spec 22 64 13812
spec 21343 21331 21344
* 1 4499
* 117 4499
+ 21346 21347
* 5 3782
* 132 3782
+ 21349 21350
= 21351 1
+ 21339 21347
+ 16533 21350
= 21354 21341
= 21350 1
+ 117 6130
spec 3788 6130 3789
+ 3242 153
+ 3252 151
= 21360 1
+ 117 153
+ 132 151
= 21363 133
refl 21362
law 21365
subst 21364 153 6130 6142 21366
= 21360 6292
refl 21359
law 21369
subst 21368 3242 117 3802 21370
subst 21361 21362 21357 21367 21371
spec 3809 5 3815
subst 21356 21359 21357 21372 21373
subst 21356 21357 21331 21358 21374
refl 21353
law 21376
subst 21355 21347 21331 21375 21377
+ 1 21350
= 21351 21379
= 21349 1
+ 52 64
+ 3105 5780
+ 1 5780
= 21383 21384
refl 21382
law 21386
subst 21385 52 1 4148 21387
spec 4160 5 4162
subst 21381 21382 21339 21388 21389
refl 21348
law 21391
subst 21380 21346 21339 21390 21392
subst 21352 21353 21340 21378 21393
* 21336 1
+ 59 721
= 21395 21396
spec 79 117 13934
spec 21397 4499 21398
subst 21338 21348 21340 21394 21399
subst 21338 21340 21333 21345 21400
* 3822 6
* 21336 173
= 21403 21395
refl 21402
law 21405
subst 21404 6 4499 4524 21406
spec 3788 1 3789
subst 21326 118 3822 21408 21328
subst 21310 21402 21335 21407 21409
subst 21310 21335 21333 21401 21410
subst 21334 21308 21333 21411 21328
+ 21331 21339
+ 6135 132
+ 21414 16533
= 21415 1
+ 64 117
+ 1 21417
+ 6130 21418
+ 5780 132
+ 5 21420
+ 6135 21421
= 21422 1
+ 6130 21417
+ 1 21424
+ 6135 21420
+ 5 21426
= 21427 8
+ 6135 14488
+ 5780 6136
= 21429 21430
spec 16701 64 16702
spec 21431 117 21432
refl 21425
law 21434
subst 21428 21424 21332 21433 21435
spec 16701 1 16702
spec 15740 21417 21437
subst 21423 21425 21333 21436 21438
+ 117 21339
+ 6130 21440
+ 132 16533
+ 6135 21442
= 21443 6136
= 21442 1
+ 117 64
+ 1 21446
+ 132 5780
+ 5 21448
= 21449 8
spec 3788 64 3789
refl 21447
law 21452
subst 21450 21446 21417 21451 21453
spec 10516 64 14259
subst 21445 21447 21418 21454 21455
refl 21441
law 21457
subst 21444 21440 21418 21456 21458
+ 21414 1
+ 6135 133
= 21460 21461
+ 1434 5
+ 21463 1
= 21464 16697
all 21465
spec 23 6130 2311
spec 21466 117 21467
spec 21462 21339 21468
subst 21416 21441 21419 21459 21469
subst 21416 21419 21333 21439 21470
+ 21331 17437
+ 21414 17838
= 21473 21460
= 17838 1
= 17838 59
subst 21476 6 4499 4524 21284
subst 21475 21346 21339 21390 21477
refl 21472
law 21479
subst 21474 17437 21339 21478 21480
= 21306 21293
= 21305 1
= 21305 721
subst 21484 6 4499 4524 21322
subst 21483 21347 21331 21375 21485
refl 21290
law 21487
subst 21482 21231 21331 21486 21488
subst 21307 21472 21413 21481 21489
subst 21307 21413 21333 21471 21490
subst 21307 21333 21308 21412 21491
subst 21307 21308 21291 21330 21492
mp 21292 21304 21493
mp 21264 21289 21494
mp 18642 2311 21495
intro 21496
gen 21497
mp 121 2311 21498
intro 21499
dne 21500
intro 21501
intro 21502
gen 21503
gen 21504
gen 21505
mp 232 21263 21506
intro 21507
+ 5 198
= 21509 0
= 198 0
imp 21510 21511
imp 222 21512
all 21513
= 5278 0
imp 21515 1664
ind 222
mp 21516 21517 4705
= 9 0
nz 8
law 21520
s 18
= 21522 1
+ 17 6
= 1 21524
addS 5 1
law 21526
refl 21509
law 21528
subst 21525 21509 9 21527 21529
subst 21523 21509 0 2311 21530
mp 21519 21521 21531
intro 21532
dne 21533
intro 21534
intro 21535
gen 21536
mp 21514 21518 21537
gen 21538
mp 224 21508 21539
intro 21540
spec 12597 1 12598
spec 5076 5 21542
spec 11495 1 11496
mp 113 21544 2311
mp 192 21545 2311
mp 191 21543 21546
mp 209 21547 2311
mp 12579 12580 21548
intro 21549
dne 21550
intro 21551
intro 21552
gen 21553
gen 21554
mp 220 21541 21555
intro 21556
mp 197 19065 2311
spec 2164 1 2311
+ 243 5
= 21560 1
= 1 138
refl 140
law 21563
subst 21562 140 17 2311 21564
subst 643 17 140 21565 3387
= 21560 133
+ 51 3822
+ 117 198
+ 132 6
= 1 21570
= 21570 1
+ 132 4499
= 21573 1
+ 51 10532
= 21575 435
refl 10512
law 21577
subst 21576 118 3822 21408 21578
+ 132 435
+ 51 133
= 21580 21581
spec 14251 51 14252
spec 21582 1 21583
subst 21574 10512 21568 21579 21584
= 21570 133
refl 21569
law 21587
subst 21586 198 435 5299 21588
subst 21572 10511 21568 21585 21589
subst 21571 21569 21568 21590 21588
+ 3784 1
+ 6280 5
= 21593 1
+ 6280 1
= 21595 21581
spec 15753 117 15754
spec 21596 1 21597
subst 21594 10512 21568 21579 21598
= 21560 13
refl 406
law 21601
subst 21600 266 3784 6329 21602
subst 21561 21592 21568 21599 21603
subst 21561 21568 21569 21591 21604
subst 21567 198 5 4737 21605
subst 21561 140 17 21566 21606
mp 5067 21559 21607
intro 21608
mp 2166 2311 21609
intro 21610
gen 21611
mp 201 21558 21612
intro 21613
dne 21614
mp 5070 2311 21615
intro 21616
= 117 118
subst 21618 0 1 4711 10271
subst 3267 25 5 2311 21619
mp 37 2311 21620
intro 21621
dne 21622
mp 5070 2311 21623
intro 21624
mp 197 21617 21625
intro 21626
dne 21627
mp 5070 2311 21628
intro 21629
gen 21630
mp 112 2311 21631
intro 21632
dne 21633
intro 21634
intro 21635
gen 21636
gen 21637
mp 216 21557 21638
intro 21639
imp 191 89
= 8 173
imp 21642 89
all 21643
imp 21644 89
imp 21641 21645
all 21646
imp 211 21647
all 21648
imp 102 89
imp 21650 17771
all 21651
ind 211
mp 102 2311 3629
intro 21654
dne 21655
intro 21656
gen 21657
mp 21652 21653 21658
= 25 266
imp 21660 89
all 21661
imp 21662 89
spec 180 1 2311
spec 179 17 21664
spec 21226 1 2311
imp 1332 18857
spec 180 17 2311
spec 21667 1 21668
mp 126 21669 2311
subst 12594 198 5 4737 21670
mp 5070 2311 21671
intro 21672
mp 1138 21666 21673
mp 1130 21665 21674
subst 17825 198 5 4737 21675
mp 21663 2311 21676
intro 21677
gen 21678
mp 201 21558 21679
intro 21680
dne 21681
mp 21645 2311 21682
intro 21683
spec 102 6 2311
subst 17755 0 1 4711 21685
mp 21645 2311 21686
intro 21687
mp 197 21684 21688
intro 21689
dne 21690
intro 21691
gen 21692
intro 21693
gen 21694
mp 21649 21659 21695
mp 212 21640 21696
intro 21697
imp 21511 89
= 6 198
imp 21700 89
all 21701
imp 21702 89
imp 21699 21703
imp 203 21704
all 21705
= 0 198
imp 21707 89
all 21708
imp 21709 89
imp 1673 21710
ind 203
dne 8943
intro 21713
mp 21711 21712 21714
= 198 198
spec 21701 1 2311
refl 198
law 21718
mp 21716 21717 21719
intro 21720
intro 21721
intro 21722
gen 21723
mp 21706 21715 21724
mp 204 21698 21725
intro 21726
mp 191 21543 2311
spec 114 5 3632
subst 1809 5 1 2311 4278
mp 2142 21729 21730
mp 209 21728 21731
mp 12579 12580 21732
intro 21733
intro 21734
gen 21735
gen 21736
mp 195 21727 21737
intro 21738
nz 1
law 21740
= 21509 4510
+ 1 6
= 21743 5278
= 6 0
imp 21744 21745
+ 1 173
= 21747 13
= 173 5
imp 21748 21749
all 21750
spec 46 198 2311
spec 21751 0 21752
spec 21746 5 21753
= 21524 1
= 1 3829
refl 4510
law 21757
subst 21756 4510 5 4514 21758
subst 16288 5 4510 21759 2311
+ 17 4499
= 21761 1
+ 17 435
= 21763 16297
spec 14095 51 14096
spec 21764 1 21765
subst 21762 15258 16285 16295 21766
= 21524 25
subst 21768 198 435 5299 21529
subst 21755 15257 16285 21767 21769
subst 21755 16285 7 16307 21770
subst 21755 7 4510 21760 21771
mp 21742 21754 21772
mp 21511 21741 21773
mp 89 2311 21774
intro 21775
gen 21776
mp 184 2311 21777
intro 21778
dne 21779
intro 21780
gen 21781
mp 187 21739 21782
intro 21783
spec 18096 1 2311
+ 266 5
= 21786 198
= 1 140
refl 25
law 21789
subst 21788 25 5 2311 21790
subst 1809 5 25 21791 4278
= 21786 1
+ 51 42
s 25
s 140
= 1 21796
= 21796 1
+ 42 51
+ 5 117
+ 21800 51
= 21801 1
+ 1 3782
spec 15259 17 15261
+ 1 3821
+ 5 3826
= 21806 8
refl 21805
law 21808
subst 21807 3821 3782 3825 21809
+ 21800 1
= 21811 14093
spec 22 17 13812
spec 21812 51 21813
subst 21802 21805 21803 21810 21814
subst 21802 21803 21794 21804 21815
s 42
= 1 21801
+ 42 0
s 21819
+ 21800 0
s 21821
= 21822 198
add0 42
law 21824
refl 21820
law 21826
subst 21823 21819 42 21825 21827
addS 42 0
law 21829
subst 21802 21820 21817 21828 21830
refl 21799
law 21832
subst 21818 21799 21817 21831 21833
= 21796 198
spec 3823 1 3824
refl 21795
law 21837
subst 21835 25 42 21836 21838
subst 21798 21817 21799 21834 21839
subst 21798 21799 21794 21816 21840
subst 21797 21795 21794 21841 21838
+ 3784 5
= 21843 1
+ 51 140
= 21845 435
refl 16297
law 21847
subst 21846 25 42 21836 21848
= 21592 10512
spec 15753 17 15754
spec 21850 1 21851
subst 21844 16297 21794 21849 21852
= 21786 13
refl 174
law 21855
subst 21854 173 3782 3845 21856
subst 21793 16296 21794 21853 21857
subst 21793 21794 21795 21842 21858
subst 21787 25 5 21792 21859
mp 175 21785 21860
intro 21861
mp 18098 2311 21862
intro 21863
gen 21864
mp 112 2311 21865
intro 21866
dne 21867
intro 21868
gen 21869
gen 21870
mp 181 21784 21871
intro 21872
spec 135 1 2311
+ 118 5
= 21875 18
= 10533 118
= 10532 117
imp 21877 21878
= 12071 8
= 12070 5
imp 21880 21881
all 21882
spec 40 118 2311
spec 21883 17 21884
spec 21879 5 21885
+ 10532 17
= 21887 1
+ 1 21800
+ 138 5
= 1 21890
= 21890 1
+ 10471 5
= 21893 1
+ 5 3822
spec 32 117 14111
+ 17 10532
= 21897 25
refl 14093
law 21899
subst 21898 118 3822 21408 21900
+ 10471 1
+ 17 133
= 21902 21903
spec 13770 117 13771
spec 21904 1 21905
subst 21894 14093 21895 21901 21906
subst 21894 21895 21889 21896 21907
= 21890 13
spec 3788 5 3789
refl 164
law 21911
subst 21909 140 21800 21910 21912
subst 21892 21811 21889 21908 21913
subst 21891 164 21889 21914 21912
+ 3822 5
+ 21336 17
= 21917 1
+ 1 140
+ 5 138
= 21920 8
refl 21919
law 21922
subst 21921 140 21800 21910 21923
+ 21336 1
= 21925 10515
spec 22 117 13812
spec 21926 5 21927
subst 21918 21919 21889 21924 21928
= 21887 42
refl 21875
law 21931
subst 21930 118 3822 21408 21932
subst 21888 21916 21889 21929 21933
subst 21888 21889 164 21915 21934
subst 21888 164 18 2311 21935
mp 21876 21886 21936
mp 119 21874 21937
intro 21938
mp 137 2311 21939
intro 21940
gen 21941
mp 167 2311 21942
intro 21943
dne 21944
intro 21945
gen 21946
gen 21947
gen 21948
mp 172 21873 21949
intro 21950
= 6220 151
imp 21952 89
all 21953
imp 21954 89
= 6232 1505
imp 21956 89
all 21957
imp 21958 89
+ 6130 721
+ 1505 21960
= 21961 151
spec 21957 21960 2311
+ 6135 64
+ 6082 21964
= 21965 568
= 1 13658
refl 1256
law 21968
subst 21967 1256 132 2311 21969
subst 2624 132 1256 21970 13228
* 13658 5
+ 6135 21972
+ 6082 21973
* 13658 1
= 21974 21975
= 1 10532
refl 118
law 21978
subst 21977 118 17 2311 21979
subst 643 17 118 21980 3387
= 21974 1
+ 6130 1434
+ 3699 21983
+ 64 21984
* 1256 118
* 13658 10532
= 1 21987
= 21987 1
+ 5 245
* 21990 3822
+ 17 382
* 21992 21336
= 21993 1
+ 64 6130
+ 3699 1434
+ 21995 21996
+ 5780 6135
+ 383 10914
+ 21998 21999
= 22000 1
+ 6130 21996
+ 64 22002
+ 6135 21999
+ 5780 22004
= 22005 14488
+ 6135 13740
+ 383 6136
= 22007 22008
spec 16701 3699 16702
spec 22009 1434 22010
refl 22003
law 22012
subst 22006 22002 21984 22011 22013
+ 21998 1
= 22015 21430
spec 14598 6130 14599
spec 22016 21996 22017
subst 22001 22003 21985 22014 22018
* 5 3822
* 245 3822
+ 22020 22021
* 17 21336
* 382 21336
+ 22023 22024
= 22025 1
+ 21995 22021
+ 21998 22024
= 22028 22015
= 22024 1
+ 835 1505
+ 4045 6082
= 22032 1
+ 3699 1505
+ 383 6082
= 22035 13740
spec 14320 117 14321
refl 22034
law 22038
subst 22036 1505 1434 22037 22039
+ 1 6082
= 22032 22041
refl 22031
law 22043
subst 22042 835 3699 14322 22044
subst 22033 22034 21996 22040 22045
* 382 8
+ 4045 1744
= 22047 22048
* 469 8
+ 5808 2030
= 22050 22051
all 22052
spec 74 245 2311
spec 22053 1 22054
spec 22049 117 22055
subst 22030 22031 21996 22046 22056
refl 22027
law 22058
subst 22029 22021 21996 22057 22059
+ 1 22024
= 22025 22061
= 22023 1
+ 59 6130
+ 69 6135
= 22065 6137
refl 22064
law 22067
subst 22066 59 64 15798 22068
spec 13878 1 13879
spec 72 117 22070
subst 22063 22064 21995 22069 22071
refl 22022
law 22073
subst 22062 22020 21995 22072 22074
subst 22026 22027 21997 22060 22075
* 21992 1
+ 70 1744
= 22077 22078
* 140 1
+ 1104 59
= 22080 22081
all 22082
spec 80 5 2311
spec 22083 245 22084
spec 22079 3822 22085
subst 21994 22022 21997 22076 22086
subst 21994 21997 21985 22019 22087
* 21990 118
* 21992 10532
= 22090 22077
refl 22089
law 22092
subst 22091 118 3822 21408 22093
* 1 10532
= 21987 22095
spec 13964 5 13965
refl 21986
law 22098
subst 22096 1256 21990 22097 22099
subst 21989 22089 21991 22094 22100
subst 21989 21991 21985 22088 22101
subst 21988 21986 21985 22102 22099
+ 3699 6130
+ 64 22104
+ 1434 22105
+ 383 6135
+ 5780 22107
+ 10914 22108
= 22109 1
+ 1434 22104
+ 64 22111
+ 10914 22107
+ 5780 22113
= 22114 14488
= 22113 1
+ 1434 6130
+ 3699 22117
+ 10914 6135
+ 383 22119
= 22120 13740
+ 10914 1
+ 1 10914
= 22122 22123
spec 15 1434 2311
spec 22124 6130 22125
refl 22118
law 22127
subst 22121 22117 21983 22126 22128
+ 10914 13740
+ 383 22122
= 22130 22131
+ 10944 8
+ 10944 1
+ 5 22134
= 22133 22135
all 22136
spec 34 1434 2311
spec 22137 3699 22138
spec 22132 6130 22139
subst 22116 22118 21984 22129 22140
refl 22112
law 22142
subst 22115 22111 21984 22141 22143
+ 10914 14488
+ 5780 22122
= 22145 22146
spec 22137 64 22138
spec 22147 22104 22148
subst 22110 22112 21985 22144 22149
* 1256 1
+ 6130 22151
+ 1434 22152
+ 10914 21973
= 22154 22122
= 21973 1
+ 64 3699
+ 6130 22157
+ 5780 383
+ 6135 22159
= 22160 1
+ 6130 3699
+ 64 22162
+ 6135 383
+ 5780 22164
= 22165 14488
spec 6138 3699 6139
refl 22163
law 22168
subst 22166 22162 22104 22167 22169
spec 21431 3699 21432
subst 22161 22163 22105 22170 22171
= 21973 6136
= 21972 1
* 21990 1
* 21992 5
= 22176 1
+ 59 835
+ 69 4045
= 22179 1
+ 64 835
+ 5780 4045
= 22182 14488
refl 22181
law 22184
subst 22183 835 3699 14322 22185
= 22179 14326
refl 22178
law 22188
subst 22187 59 64 15798 22189
subst 22180 22181 22157 22186 22190
spec 22079 1 22085
subst 22177 22178 22157 22191 22192
= 21972 64
refl 22151
law 22195
subst 22194 1256 21990 22097 22196
subst 22174 22175 22157 22193 22197
refl 22152
law 22199
subst 22173 22151 22157 22198 22200
subst 22156 22158 22105 22172 22201
refl 22153
law 22203
subst 22155 22152 22105 22202 22204
+ 1 21973
= 21974 22206
+ 1505 22152
refl 22208
law 22209
subst 22207 1505 1434 22037 22210
subst 21982 22153 22106 22205 22211
subst 21982 22106 21985 22150 22212
subst 21982 21985 21986 22103 22213
subst 21976 118 17 21981 22214
subst 21966 1256 132 21971 22215
mp 21962 21963 22216
intro 22217
mp 21959 2311 22218
intro 22219
gen 22220
mp 121 2311 22221
intro 22222
dne 22223
mp 21955 2311 22224
intro 22225
gen 22226
mp 136 2311 22227
intro 22228
dne 22229
intro 22230
intro 22231
gen 22232
gen 22233
gen 22234
gen 22235
mp 163 21951 22236
intro 22237
+ 10468 1
= 22239 138
imp 22240 89
all 22241
imp 22242 89
+ 1508 1
= 22244 10468
imp 22245 89
all 22246
imp 22247 89
+ 10468 8
= 22249 138
spec 22246 8 2311
+ 1508 18
= 22252 3822
+ 13658 1
= 22252 22254
= 22252 1
+ 5 10507
+ 1 22257
+ 1256 118
+ 13658 10532
= 1 22260
= 22260 1
+ 21990 3822
+ 21992 21336
= 22264 1
+ 1 10507
+ 5 22266
spec 32 10507 14111
+ 245 3822
+ 5 22269
+ 382 21336
+ 17 22271
= 22272 25
= 22271 1
+ 1 10468
+ 5 1508
= 22276 8
spec 13964 117 13965
refl 22275
law 22279
subst 22277 10468 10507 22278 22280
+ 469 8
+ 5 1984
= 22282 22283
all 22284
spec 34 245 2311
spec 22285 1 22286
spec 10494 117 22287
subst 22274 22275 22266 22281 22288
refl 22270
law 22290
subst 22273 22269 22266 22289 22291
+ 21992 1
+ 17 1695
= 22293 22294
spec 13770 245 13771
spec 22295 3822 22296
subst 22265 22270 22267 22292 22297
subst 22265 22267 22258 22268 22298
+ 21990 118
+ 21992 10532
= 22301 22293
refl 22300
law 22303
subst 22302 118 3822 21408 22304
+ 1 10532
= 22260 22306
refl 22259
law 22308
subst 22307 1256 21990 22097 22309
subst 22262 22300 22263 22305 22310
subst 22262 22263 22258 22299 22311
subst 22261 22259 22258 22312 22309
+ 10507 13
+ 132 382
+ 22315 13821
= 22316 1
+ 1 21990
+ 117 22318
+ 5 21992
+ 132 22320
= 22321 1
+ 117 21990
+ 1 22323
+ 132 21992
+ 5 22325
= 22326 8
+ 132 25
= 22328 21903
spec 14251 5 14252
spec 22329 245 22330
refl 22324
law 22332
subst 22327 22323 22257 22331 22333
spec 10516 21990 14259
subst 22322 22324 22258 22334 22335
+ 245 13
+ 117 22337
+ 382 13821
+ 132 22339
= 22340 133
= 22339 1
+ 1 1256
+ 5 13658
= 22344 8
refl 22343
law 22346
subst 22345 1256 21990 22097 22347
spec 10494 5 22287
subst 22342 22343 22318 22348 22349
refl 22338
law 22351
subst 22341 22337 22318 22350 22352
+ 22315 1
+ 132 1695
= 22354 22355
+ 1256 1
= 22357 14248
all 22358
spec 23 117 2311
spec 22359 245 22360
spec 22356 13 22361
subst 22317 22338 22319 22353 22362
subst 22317 22319 22258 22336 22363
+ 10507 8
+ 22315 18
= 22366 22354
refl 22365
law 22368
subst 22367 8 13 14053 22369
+ 1 18
= 22252 22371
refl 22249
law 22373
subst 22372 10468 10507 22278 22374
subst 22256 22365 22314 22370 22375
subst 22256 22314 22258 22364 22376
subst 22256 22258 22259 22313 22377
subst 22255 118 17 21981 22378
subst 22253 1256 132 21971 22379
mp 22250 22251 22380
intro 22381
mp 22248 2311 22382
intro 22383
gen 22384
mp 121 2311 22385
intro 22386
dne 22387
mp 22243 2311 22388
intro 22389
gen 22390
mp 136 2311 22391
intro 22392
dne 22393
intro 22394
intro 22395
gen 22396
gen 22397
gen 22398
gen 22399
mp 150 22238 22400
intro 22401
= 10514 17
spec 8450 8 2311
+ 245 18
= 22405 1
= 22405 13
= 1 12070
subst 22408 10532 117 2311 12192
subst 974 117 10532 22409 5844
+ 1 21336
+ 12070 5
= 1 22412
= 22412 1
+ 12355 5
= 22415 1
+ 5 3773
spec 32 132 14111
+ 17 1256
= 22419 25
spec 10483 1 10484
refl 10515
law 22422
subst 22420 133 3773 22421 22423
+ 12355 1
+ 17 783
= 22425 22426
spec 13770 132 13771
spec 22427 1 22428
subst 22416 10515 22417 22424 22429
subst 22416 22417 22411 22418 22430
= 22412 13
spec 10483 5 10484
refl 10533
law 22434
subst 22432 10532 21336 22433 22435
subst 22414 21925 22411 22431 22436
subst 22413 10533 22411 22437 22435
+ 132 13
+ 245 13821
= 22440 1
+ 5 12070
= 22442 8
refl 22306
law 22444
subst 22443 10532 21336 22433 22445
spec 10495 1 10496
spec 14250 5 22447
subst 22441 22306 22411 22446 22448
= 22405 783
refl 10514
law 22451
subst 22450 8 13 14053 22452
subst 22406 22439 22411 22449 22453
subst 22406 22411 10533 22438 22454
subst 22407 10532 117 22410 22455
subst 22406 118 17 21981 22456
mp 22403 22404 22457
intro 22458
mp 8452 2311 22459
intro 22460
gen 22461
mp 121 2311 22462
intro 22463
dne 22464
mp 1608 2311 22465
intro 22466
gen 22467
mp 121 2311 22468
intro 22469
dne 22470
intro 22471
intro 22472
gen 22473
gen 22474
gen 22475
mp 131 22402 22476
intro 22477
= 4510 1
spec 111 0 2311
= 3829 1
subst 22481 5 1 2311 4514
mp 22479 22480 22482
intro 22483
intro 22484
gen 22485
gen 22486
mp 116 22478 22487
intro 22488
= 5273 198
spec 105 51 2311
= 1 6
subst 22492 198 435 5299 21719
subst 5277 435 198 22493 5275
mp 22490 22491 22494
intro 22495
gen 22496
mp 108 22489 22497
intro 22498
spec 100 1 2311
spec 3 1 2311
mp 3 22500 22501
intro 22502
gen 22503
mp 103 22499 22504
intro 22505
= 5278 1
spec 95 0 2311
mp 22507 22508 5282
intro 22509
gen 22510
mp 98 22506 22511
intro 22512
spec 90 1 2311
mp 56 22514 4561
intro 22515
gen 22516
mp 93 22513 22517
intro 22518
* 69 198
* 17 226
= 22520 22521
imp 84 22522
all 22523
* 59 0
* 1 0
* 5 22526
= 22525 22527
ind 84
* 69 0
= 22530 1
= 3568 70
= 1 3606
mul0 1
law 22534
refl 22526
law 22536
subst 22533 22526 0 22535 22537
refl 3606
law 22539
subst 22532 0 22526 22538 22540
= 1 3568
subst 22542 3606 0 3616 22540
subst 2662 3606 22527 22541 22543
mul0 59
law 22545
subst 22531 0 22527 22544 22546
mp 22528 22529 22547
* 924 6
= 22549 1
+ 82 69
* 924 5
+ 22552 924
= 22553 1
+ 83 69
+ 16917 924
= 22556 1
+ 59 5
* 17 22558
+ 69 17
* 117 22560
= 22561 1104
= 1 21311
mulS 5 1
law 22564
refl 226
law 22566
subst 22563 226 22558 22565 22567
refl 22559
law 22569
subst 22562 22558 226 22568 22570
= 1 22561
* 117 960
+ 16917 1104
= 22573 22574
spec 14662 59 14663
spec 22575 5 22576
subst 22572 22559 22555 22577 22570
subst 22557 22559 22521 22571 22578
= 22553 16091
refl 22551
law 22581
subst 22580 82 83 2311 22582
subst 22554 22555 22521 22579 22583
mulS 69 1
law 22585
subst 22550 22551 22521 22584 22586
intro 22587
gen 22588
mp 22524 22548 22589
gen 22590
gen 22591
mp 87 22519 22592
intro 22593
+ 117 17
* 22595 5
= 22596 1
* 1 18
* 5 22595
= 22599 1
+ 822 64
+ 6130 5780
= 22602 1
+ 70 64
+ 153 5780
= 22605 938
spec 66 1 2311
spec 65 5 22607
refl 22604
law 22609
subst 22606 64 59 22608 22610
= 22602 21384
spec 65 17 22607
refl 22601
law 22614
subst 22612 822 70 22613 22615
subst 22603 22604 77 22611 22616
* 5 118
+ 6130 59
= 22618 22619
spec 73 17 4161
spec 22620 5 22621
subst 22600 22601 77 22617 22622
* 22595 1
* 1 22595
= 22624 22625
spec 66 18 2311
spec 22626 1 22627
subst 22597 22598 77 22623 22628
gen 22629
gen 22630
gen 22631
mp 81 22594 22632
intro 22633
* 17 21509
+ 69 225
= 22635 22636
imp 72 22637
all 22638
* 5 5278
+ 59 3606
= 22640 22641
ind 72
* 17 4510
= 22644 1
= 69 1
+ 59 0
+ 69 0
= 22648 960
refl 22647
law 22650
subst 22649 0 3606 22543 22651
= 1 22648
add0 59
law 22654
subst 22653 22647 59 22655 22651
subst 22646 22647 22641 22652 22656
= 22644 70
refl 22640
law 22659
subst 22658 5278 1 5282 22660
subst 22645 59 22641 22657 22661
mp 22642 22643 22662
* 117 21524
= 22664 1
* 17 9
* 117 21522
= 22667 1
+ 68 17
* 117 18
+ 22670 117
= 22671 1
+ 71 17
+ 924 153
+ 22674 117
= 22675 1
+ 70 17
+ 69 22677
+ 153 117
+ 924 22679
= 22680 925
mulS 17 1
law 22682
subst 21232 225 22677 22683 21234
refl 22678
law 22685
subst 22681 22677 225 22684 22686
+ 22674 1
+ 924 938
= 22688 22689
+ 18644 1
+ 886 8
= 22691 22692
all 22693
spec 23 69 2311
spec 22694 70 22695
spec 22690 17 22696
subst 22676 22678 22636 22687 22697
= 22671 3822
refl 22669
law 22700
subst 22699 68 71 2311 22701
subst 22672 22673 22636 22698 22702
mulS 17 8
law 22704
subst 22668 22669 22636 22703 22705
= 22664 1104
refl 22635
law 22708
subst 22707 21509 9 21527 22709
subst 22665 22666 22636 22706 22710
intro 22711
gen 22712
mp 22639 22663 22713
gen 22714
gen 22715
mp 75 22634 22716
intro 22717
= 226 20111
imp 65 22719
all 22720
= 22526 48
ind 65
= 3606 1
subst 8102 48 0 8100 8104
subst 22724 0 48 22725 22535
mp 22722 22723 22726
= 21311 1
= 22560 1
+ 64 5
* 6 17
= 1 22731
spec 62 1 2311
spec 61 5 22733
refl 20111
law 22735
subst 22732 20111 22730 22734 22736
= 22560 42
refl 22558
law 22739
subst 22738 59 64 2311 22740
subst 22729 22730 20111 22737 22741
subst 22728 22558 20111 22742 22565
intro 22743
gen 22744
mp 22721 22727 22745
gen 22746
mp 67 22718 22747
intro 22748
* 6 198
+ 226 198
= 22750 22751
imp 61 22752
all 22753
+ 22526 0
= 20246 22755
ind 61
= 20250 1
+ 3606 0
= 1 22759
add0 22526
law 22761
refl 22755
law 22763
subst 22760 22755 22526 22762 22764
subst 2662 22526 22755 22765 22538
subst 22758 0 22755 22766 20254
mp 22756 22757 22767
* 173 6
= 22769 1
+ 16520 173
= 22771 1
+ 60 6
+ 69 5
+ 22774 173
= 22775 1
+ 60 5
s 22777
+ 22774 17
s 22779
= 22780 1
+ 22558 1
s 22782
+ 22560 5
s 22784
= 22785 1
+ 22558 198
+ 22560 6
= 22788 21743
refl 22787
law 22790
subst 22789 22558 226 22568 22791
= 1 22788
addS 22558 1
law 22794
subst 22793 22787 22783 22795 22791
subst 22786 22787 22751 22792 22796
= 22780 198
+ 22774 1
+ 960 5
= 22799 22800
+ 1239 1
+ 925 5
= 22802 22803
all 22804
spec 29 59 2311
spec 22805 1 22806
spec 22801 5 22807
refl 22778
law 22809
subst 22798 22777 22782 22808 22810
subst 22781 22783 22751 22797 22811
addS 60 5
law 22813
subst 22776 22778 22751 22812 22814
= 22771 21747
subst 22816 58 60 2311 20374
subst 22772 22773 22751 22815 22817
mulS 6 1
law 22819
subst 22770 20372 22751 22818 22820
intro 22821
gen 22822
mp 22754 22768 22823
gen 22824
mp 63 22749 22825
intro 22826
= 7263 198
imp 56 22828
all 22829
* 51 0
= 22831 0
ind 56
mul0 51
law 22834
mp 22832 22833 22835
* 51 6
= 22837 1
+ 55 51
+ 363 51
= 22840 1
+ 55 0
s 22842
+ 363 0
s 22844
= 22845 1
subst 5292 55 1 2311 5294
= 22845 198
add0 55
law 22849
refl 22843
law 22851
subst 22848 22842 55 22850 22852
subst 22846 5263 198 22847 22853
addS 55 0
law 22855
subst 22841 22843 198 22854 22856
mulS 51 1
law 22858
subst 22838 22839 198 22857 22859
intro 22860
gen 22861
mp 22830 22836 22862
mp 57 22827 22863
intro 22864
= 3105 1
+ 22526 1
+ 3606 5
= 22868 1
= 22868 13
refl 22867
law 22871
subst 22870 22526 0 22535 22872
subst 22869 2 1 22501 22873
mulS 1 0
law 22875
subst 22866 22867 1 22874 22876
gen 22877
mp 54 22865 22878
intro 22879
* 0 198
= 22881 0
imp 49 22882
all 22883
* 0 0
= 22885 0
ind 49
mul0 0
law 22888
mp 22886 22887 22889
= 4490 1
+ 48 0
+ 8101 0
= 22893 1
add0 48
law 22895
subst 22894 48 0 2311 22896
mulS 0 1
law 22898
subst 22891 22892 0 22897 22899
intro 22900
gen 22901
mp 22884 22890 22902
mp 50 22880 22903
intro 22904
= 118 25
imp 22906 18642
= 133 8
imp 22908 8315
all 22909
spec 40 17 2311
spec 22910 5 22911
spec 22907 1 22912
= 140 1
= 21800 1
spec 14 5 5274
subst 22915 13 8 22916 2311
subst 22914 42 8 22917 21836
mp 36 22913 22918
intro 22919
gen 22920
gen 22921
gen 22922
mp 47 22905 22923
intro 22924
+ 17 198
= 22926 21509
imp 22927 37
imp 38 22928
all 22929
= 4510 5278
imp 22931 109
ind 38
subst 22481 5278 1 5282 2311
subst 903 4510 1 22934 21759
intro 22935
mp 22932 22933 22936
= 21795 9
inj 25 8
law 22939
+ 117 6
= 22941 1
subst 22942 21509 9 21527 2311
= 1 22941
addS 17 1
law 22945
refl 22926
law 22947
subst 22944 22926 21795 22946 22948
subst 21798 22926 9 22943 22949
mp 22938 22940 22950
mp 36 2311 22951
intro 22952
intro 22953
gen 22954
mp 22930 22937 22955
gen 22956
gen 22957
mp 41 22925 22958
intro 22959
+ 117 18
= 22961 1
+ 22595 5
= 22963 1
+ 13821 1
+ 17 117
+ 22966 1
= 22967 14515
spec 13770 17 13771
spec 22968 1 22969
= 22963 13
spec 3823 5 3824
refl 19
law 22973
subst 22971 18 13821 22972 22974
subst 22964 22965 31 22970 22975
= 1 22963
+ 22595 1
= 22978 14514
spec 10535 5 10536
spec 22979 1 22980
subst 22977 19 20 22981 22974
subst 22962 19 31 22976 22982
gen 22983
gen 22984
gen 22985
mp 35 22960 22986
intro 22987
+ 17 13
+ 140 17
= 1 22990
spec 10535 1 10536
spec 13769 5 22992
refl 26
law 22994
subst 22991 26 22989 22993 22995
= 22961 118
refl 20
law 22998
subst 22997 8 13 14053 22999
subst 22962 22989 26 22996 23000
subst 22964 20 26 23001 22981
gen 23002
gen 23003
gen 23004
mp 30 22988 23005
intro 23006
+ 18 198
+ 17 21509
= 23008 23009
imp 21 23010
all 23011
+ 8 0
+ 5 5278
= 23013 23014
ind 21
+ 18 0
= 23017 1
= 18 25
= 1 4510
refl 5278
law 23021
subst 23020 5278 1 5282 23022
refl 8
law 23024
subst 23019 1 5278 23023 23025
add0 8
law 23027
subst 23018 8 23014 23026 23028
mp 23015 23016 23029
+ 22595 6
= 23031 1
s 19
s 22963
= 23034 1
s 20
s 22961
= 23037 1
+ 17 9
+ 117 21522
= 23040 118
refl 23039
law 23042
subst 23041 9 21509 21530 23043
= 1 23040
addS 17 8
law 23046
subst 23045 23039 23036 23047 23043
subst 23038 23039 23009 23044 23048
= 23034 198
refl 23033
law 23051
subst 23050 19 20 2311 23052
subst 23035 23036 23009 23049 23053
addS 18 1
law 23055
subst 23032 23033 23009 23054 23056
intro 23057
gen 23058
mp 23012 23030 23059
gen 23060
gen 23061
mp 24 23007 23062
intro 23063
= 21509 16280
imp 14 23065
all 23066
= 5278 2
ind 14
+ 0 5
= 1 23070
refl 2
law 23072
subst 23071 2 1 22501 23073
subst 22479 1 2 23074 5282
mp 23068 23069 23075
s 13
= 1 16283
spec 11 1 2311
spec 10 5 23079
subst 23078 16280 23077 23080 16313
= 21522 198
refl 9
law 23083
subst 23082 8 13 2311 23084
subst 21523 23077 16280 23081 23085
subst 21755 9 16280 23086 21527
intro 23087
gen 23088
mp 23067 23076 23089
gen 23090
mp 16 23064 23091
intro 23092
+ 6 198
s 21509
= 23094 23095
imp 10 23096
all 23097
+ 198 0
= 23099 5279
ind 10
+ 6 0
= 23102 1
subst 21700 1 5278 23023 21719
add0 198
law 23105
subst 23103 198 5279 23104 23106
mp 23100 23101 23107
+ 173 6
= 23109 1
s 7
s 16286
= 23112 1
s 9
s 21522
= 23115 198
refl 23114
law 23117
subst 23116 9 21509 21530 23118
= 23112 198
refl 23111
law 23121
subst 23120 7 9 2311 23122
subst 23113 23114 23095 23119 23123
addS 6 1
law 23125
subst 23110 23111 23095 23124 23126
intro 23127
gen 23128
mp 23098 23108 23129
gen 23130
mp 12 23093 23131
intro 23132
+ 0 198
= 23134 198
imp 3 23135
all 23136
+ 0 0
= 23138 0
ind 3
add0 0
law 23141
mp 23139 23140 23142
+ 0 6
= 23144 1
s 2
s 23070
= 23147 198
refl 23146
law 23149
subst 23148 2 1 2311 23150
addS 0 1
law 23152
subst 23145 23146 198 23151 23153
intro 23154
gen 23155
mp 23137 23143 23156
mp 4 23133 23157"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 12
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 12 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (Nat.succ 0)))))))) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (Nat.succ 0)))))))) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (n4 = (Nat.succ 0))))))))))) ∧ ((∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (n4 = (Nat.succ 0)))))))))) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))))))) :=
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
