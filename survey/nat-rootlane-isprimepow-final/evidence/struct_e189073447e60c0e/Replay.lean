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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
s 15
+ 16 1
= 17 3
imp 18 5
all 19
imp 20 5
* 0 1
= 22 9
imp 23 5
all 24
imp 25 5
= 1 15
imp 27 5
= 1 3
imp 28 29
imp 26 30
all 31
imp 32 5
imp 21 33
imp 34 5
+ 15 1
= 36 0
imp 37 5
all 38
imp 39 5
* 15 0
s 41
= 17 42
imp 43 5
all 44
imp 45 5
* 1 42
+ 47 15
= 3 48
imp 49 5
all 50
imp 51 5
imp 52 5
imp 46 53
imp 54 5
s 3
+ 56 1
v n5
= 57 58
imp 59 5
all 60
imp 61 5
s 0
+ 63 1
* 56 9
s 65
= 64 66
imp 67 5
all 68
imp 69 5
v n4
* 1 66
+ 72 0
= 71 73
imp 74 5
all 75
imp 76 5
imp 77 5
imp 70 78
imp 79 5
v n6
* 0 81
s 82
+ 83 1
s 56
* 85 9
s 86
= 84 87
imp 88 5
all 89
imp 90 5
* 1 87
+ 92 82
= 71 93
imp 94 5
all 95
imp 96 5
imp 97 5
imp 91 98
imp 99 5
imp 80 100
imp 62 101
all 102
all 103
s 58
+ 105 1
s 9
* 107 0
s 108
= 106 109
imp 110 5
all 111
imp 112 5
* 1 109
+ 114 58
= 3 115
imp 116 5
all 117
imp 118 5
imp 119 5
imp 113 120
imp 121 5
imp 122 5
imp 104 123
imp 124 5
imp 125 5
imp 55 126
imp 127 5
imp 128 5
all 129
imp 130 5
imp 131 5
all 132
imp 133 5
imp 134 5
imp 40 135
imp 136 5
imp 137 5
imp 35 138
imp 139 5
imp 140 5
imp 13 141
imp 142 5
imp 143 5
all 144
imp 145 5
imp 146 5
imp 8 147
imp 148 5
imp 149 5
all 150
imp 151 5
= 17 0
imp 153 5
all 154
imp 155 5
= 22 3
imp 157 5
all 158
imp 159 5
= 1 0
imp 28 161
imp 160 162
all 163
imp 164 5
imp 156 165
imp 166 5
= 17 71
imp 168 5
all 169
imp 170 5
= 22 58
imp 172 5
all 173
imp 174 5
= 1 71
imp 28 176
imp 175 177
all 178
imp 179 5
imp 171 180
imp 181 5
+ 58 1
= 183 15
imp 184 5
all 185
imp 186 5
= 9 14
imp 187 188
= 58 14
imp 190 188
v n9
= 57 192
imp 193 5
all 194
imp 195 5
v n10
* 0 197
s 198
+ 199 1
= 200 87
imp 201 5
all 202
imp 203 5
+ 92 198
= 71 205
imp 206 5
all 207
imp 208 5
imp 209 5
imp 204 210
imp 211 5
imp 80 212
imp 196 213
all 214
all 215
+ 107 1
v n7
s 218
* 219 0
s 220
= 217 221
imp 222 5
all 223
imp 224 5
* 1 221
+ 226 9
= 3 227
imp 228 5
all 229
imp 230 5
imp 231 5
imp 225 232
imp 233 5
imp 234 5
imp 216 235
imp 236 5
imp 237 5
imp 55 238
imp 239 5
imp 240 5
all 241
imp 242 5
imp 243 5
all 244
imp 245 5
* 1 0
= 247 81
imp 248 5
imp 246 249
imp 250 5
imp 251 5
all 252
imp 253 5
= 17 58
imp 255 5
all 256
imp 257 5
imp 190 5
* 58 1
= 260 0
imp 261 5
all 262
imp 263 5
imp 264 5
imp 259 265
imp 258 266
imp 267 5
imp 254 268
imp 269 5
imp 270 5
imp 191 271
imp 272 5
imp 273 5
imp 189 274
imp 275 5
imp 276 5
all 277
imp 278 5
imp 182 279
imp 182 5
= 3 14
imp 281 282
imp 283 5
imp 280 284
imp 285 5
= 57 218
imp 287 5
all 288
imp 289 5
v n8
* 0 291
s 292
+ 293 1
= 294 87
imp 295 5
all 296
imp 297 5
+ 92 292
= 71 299
imp 300 5
all 301
imp 302 5
imp 303 5
imp 298 304
imp 305 5
imp 80 306
imp 290 307
all 308
all 309
s 71
+ 311 1
* 105 0
s 313
= 312 314
imp 315 5
all 316
imp 317 5
* 1 314
+ 319 71
= 3 320
imp 321 5
all 322
imp 323 5
imp 324 5
imp 318 325
imp 326 5
imp 327 5
imp 310 328
imp 329 5
imp 330 5
imp 55 331
imp 332 5
imp 333 5
all 334
imp 335 5
imp 336 5
all 337
imp 338 5
= 0 14
= 1 14
imp 340 341
= 36 3
imp 343 5
all 344
imp 345 5
= 64 9
imp 347 5
all 348
imp 349 5
* 3 0
+ 351 1
= 352 58
imp 353 5
imp 350 354
imp 355 5
imp 356 5
all 357
imp 358 5
imp 346 359
imp 360 5
imp 342 361
imp 362 5
imp 363 27
imp 339 364
imp 286 365
all 366
all 367
all 368
imp 369 5
imp 167 370
imp 371 5
imp 372 5
all 373
imp 374 5
imp 152 375
all 376"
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
hyp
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
= 382 0
imp 2149 789
= 64 469
imp 2151 89
imp 1018 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2149 89
imp 2158 1031
imp 833 2159
imp 2160 89
imp 2157 2161
imp 2162 89
imp 2163 89
imp 2150 2164
imp 2165 89
imp 2166 89
imp 981 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 980 2172
imp 2173 1049
imp 2174 89
= 960 382
imp 2176 89
imp 959 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 583 2182
imp 2183 89
imp 1052 2184
imp 2185 89
imp 2186 431
imp 776 2187
imp 2175 2188
all 2189
all 2190
all 2191
imp 2192 89
imp 2148 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
= 469 0
imp 2199 789
= 64 521
imp 2201 89
imp 1018 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2199 89
imp 2208 1031
imp 833 2209
imp 2210 89
imp 2207 2211
imp 2212 89
imp 2213 89
imp 2200 2214
imp 2215 89
imp 2216 89
imp 981 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 980 2222
imp 2223 1049
imp 2224 89
= 960 469
imp 2226 89
imp 959 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 583 2232
imp 2233 89
imp 1052 2234
imp 2235 89
imp 2236 431
imp 776 2237
imp 2225 2238
all 2239
all 2240
all 2241
imp 2242 89
imp 2148 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
= 59 382
imp 2249 89
all 2250
imp 2251 89
= 1 245
imp 642 2253
imp 2252 2254
all 2255
imp 2256 89
imp 833 2257
imp 2258 89
imp 1732 2152
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2158 1786
imp 1743 2265
imp 2266 89
imp 2264 2267
imp 2268 89
imp 2269 89
imp 2150 2270
imp 2271 89
imp 2272 89
imp 1700 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2259 2278
imp 2259 89
imp 2280 654
imp 2281 89
imp 2279 2282
imp 2283 89
imp 854 765
imp 2285 89
imp 2286 89
imp 377 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 2187
imp 2284 2296
all 2297
all 2298
all 2299
imp 2300 89
imp 1902 2301
imp 2302 89
spec 2246 5 2137
mp 1902 2137 2137
s 521
+ 2306 1
= 2307 683
imp 2308 89
all 2309
imp 2310 89
+ 688 521
= 17 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
imp 2319 89
imp 681 2320
imp 2321 89
imp 2322 89
imp 377 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
s 662
+ 2332 1
= 2333 993
imp 2334 89
all 2335
imp 2336 89
+ 998 662
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
imp 2345 89
imp 990 2346
imp 2347 89
imp 2348 89
imp 377 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 1988 656
imp 2199 656
= 174 791
imp 2360 89
all 2361
imp 2362 89
imp 2363 2006
all 2364
all 2365
* 2306 5
s 2367
= 406 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 117
= 17 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
imp 2381 89
imp 2366 2382
imp 2383 89
imp 2384 89
imp 377 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 2202
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2208 2035
imp 2029 2399
imp 2400 89
imp 2398 2401
imp 2402 89
imp 2403 89
imp 2359 2404
imp 2405 89
imp 2406 89
imp 2358 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 1983 2412
imp 2051 789
imp 2414 89
imp 2413 2415
imp 2416 89
= 2092 683
imp 2418 89
all 2419
imp 2420 89
+ 688 245
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2421 2427
imp 2428 89
imp 2429 89
imp 810 2430
imp 2431 89
imp 2432 89
imp 377 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
= 938 469
imp 2442 89
imp 923 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 919 2448
imp 2449 89
imp 937 2450
imp 2451 89
imp 2452 431
imp 2441 2453
imp 2417 2454
imp 2357 2455
imp 2363 1718
all 2457
all 2458
s 791
+ 2460 1
= 2461 2368
imp 2462 89
all 2463
imp 2464 89
+ 2373 791
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 2473 89
imp 2459 2474
imp 2475 89
imp 2476 89
imp 377 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
= 59 521
imp 2486 89
all 2487
imp 2488 89
= 1 469
imp 642 2490
imp 2489 2491
all 2492
imp 2493 89
imp 2029 2494
imp 2495 89
+ 521 1
= 2497 51
imp 2498 89
all 2499
imp 2500 89
imp 2501 982
= 521 0
imp 2503 982
= 174 1702
imp 2505 89
all 2506
imp 2507 89
v n13
* 5 2509
s 2510
+ 2511 1
= 2512 388
imp 2513 89
all 2514
imp 2515 89
+ 393 2510
= 132 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2516 2522
imp 2523 89
imp 312 2524
imp 2508 2525
all 2526
all 2527
* 2332 5
s 2529
= 406 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 117
= 17 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 2543 89
imp 2528 2544
imp 2545 89
imp 2546 89
imp 377 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
= 64 662
imp 2556 89
imp 2555 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
= 362 521
imp 2563 89
all 2564
imp 2565 89
imp 2503 89
* 521 1
= 2568 5
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2566 2574
imp 2575 89
imp 2562 2576
imp 2577 89
imp 2578 89
imp 2504 2579
imp 2580 89
imp 2581 89
imp 2502 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2496 2587
imp 2496 89
imp 2589 656
imp 2590 89
imp 2588 2591
imp 2592 89
= 244 993
imp 2594 89
all 2595
imp 2596 89
+ 998 132
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 1721 2606
imp 2607 89
imp 2608 89
imp 377 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
= 960 521
imp 2618 89
imp 959 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 583 2624
imp 2625 89
imp 1052 2626
imp 2627 89
imp 2628 431
imp 2617 2629
imp 2593 2630
imp 2485 2631
all 2632
imp 2508 2006
all 2634
all 2635
s 1702
+ 2637 1
= 2638 2530
imp 2639 89
all 2640
imp 2641 89
+ 2535 1702
= 17 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 2650 89
imp 2636 2651
imp 2652 89
imp 2653 89
imp 377 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
= 59 662
imp 2663 89
all 2664
imp 2665 89
= 1 521
imp 642 2667
imp 2666 2668
all 2669
imp 2670 89
imp 2566 2671
imp 2672 89
+ 662 1
= 2674 51
imp 2675 89
all 2676
imp 2677 89
imp 2678 789
= 662 0
imp 2680 789
v n14
* 5 2682
s 2683
+ 2684 1
= 2685 388
imp 2686 89
all 2687
imp 2688 89
+ 393 2683
= 132 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2689 2695
imp 2696 89
imp 312 2697
imp 987 2698
all 2699
all 2700
imp 2701 1007
imp 2702 89
imp 2703 89
imp 377 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
= 64 791
imp 2713 89
imp 2712 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
= 362 662
imp 2720 89
all 2721
imp 2722 89
imp 2680 89
* 662 1
= 2725 5
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2723 2731
imp 2732 89
imp 2719 2733
imp 2734 89
imp 2735 89
imp 2681 2736
imp 2737 89
imp 2738 89
imp 2679 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2673 2744
imp 2673 89
imp 2746 654
imp 2747 89
imp 2745 2748
imp 2749 89
imp 520 2006
all 2751
all 2752
imp 2753 765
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
= 960 662
imp 2765 89
imp 959 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 583 2771
imp 2772 89
imp 1052 2773
imp 2774 89
imp 2775 431
imp 2764 2776
imp 2750 2777
imp 2662 2778
all 2779
all 2780
= 174 1990
imp 2782 89
all 2783
imp 2784 89
imp 2785 2525
all 2786
all 2787
* 2460 5
s 2789
= 1948 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 382
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 89
imp 2788 2804
imp 2805 89
imp 2806 89
imp 377 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
= 59 791
imp 2816 89
all 2817
imp 2818 89
= 1 662
imp 642 2820
imp 2819 2821
all 2822
imp 2823 89
imp 2723 2824
imp 2825 89
+ 791 1
= 2827 51
imp 2828 89
all 2829
imp 2830 89
imp 2831 789
v n15
* 5 2833
s 2834
+ 2835 1
= 2836 388
imp 2837 89
all 2838
imp 2839 89
+ 393 2834
= 132 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2840 2846
imp 2847 89
imp 312 2848
imp 987 2849
all 2850
all 2851
imp 2852 1007
imp 2853 89
imp 2854 89
imp 377 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 710
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
= 362 791
imp 2869 89
all 2870
imp 2871 89
* 791 1
= 2873 5
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 720 2878
imp 2872 2879
imp 2880 89
imp 2868 2881
imp 2882 89
imp 2883 89
imp 1701 2884
imp 2885 89
imp 2886 89
imp 2832 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2826 2892
imp 2826 89
imp 2894 654
imp 2895 89
imp 2893 2896
imp 2897 89
imp 520 2525
all 2899
all 2900
imp 2901 765
imp 2902 89
imp 2903 89
imp 377 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 2078
imp 2898 2913
imp 2815 2914
all 2915
all 2916
all 2917
imp 2701 1961
imp 2919 89
imp 2920 89
imp 377 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
= 59 1702
imp 2930 89
all 2931
imp 2932 89
= 1 791
imp 642 2934
imp 2933 2935
all 2936
imp 2937 89
imp 2872 2938
imp 2939 89
+ 1702 1
= 2941 51
imp 2942 89
all 2943
imp 2944 89
imp 2945 789
v n16
* 5 2947
s 2948
+ 2949 1
= 2950 388
imp 2951 89
all 2952
imp 2953 89
+ 393 2948
= 132 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 312 2962
imp 987 2963
all 2964
all 2965
imp 2966 1007
imp 2967 89
imp 2968 89
imp 377 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 710
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
= 362 1702
imp 2983 89
all 2984
imp 2985 89
* 1702 1
= 2987 5
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 720 2992
imp 2986 2993
imp 2994 89
imp 2982 2995
imp 2996 89
imp 2997 89
imp 1701 2998
imp 2999 89
imp 3000 89
imp 2946 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 2940 3006
imp 2940 89
imp 3008 654
imp 3009 89
imp 3007 3010
imp 3011 89
imp 520 2698
all 3013
all 3014
imp 3015 765
imp 3016 89
imp 3017 89
imp 377 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 2078
imp 3012 3027
imp 2929 3028
all 3029
all 3030
all 3031
all 3032
imp 1983 3033
spec 2087 132 2137
spec 3034 117 3035
mp 2259 3036 2137
spec 2918 245 3037
spec 2781 17 3038
spec 2633 5 3039
spec 2456 1 3040
mp 2331 3041 2137
mp 2284 3042 2137
mp 2295 3043 2137
mp 2186 3044 2137
intro 3045
intro 3046
intro 3047
gen 3048
gen 3049
gen 3050
mp 2300 2305 3051
intro 3052
mp 2303 2304 3053
intro 3054
intro 3055
mp 2119 2137 2137
intro 3057
intro 3058
mp 2121 2137 3059
intro 3060
dne 3061
mp 2119 3056 3062
intro 3063
mp 587 2137 2137
intro 3065
intro 3066
mp 2121 2137 3067
intro 3068
dne 3069
mp 587 3064 3070
intro 3071
mp 2122 2137 2137
intro 3073
intro 3074
mp 2124 2137 3075
intro 3076
dne 3077
mp 2122 3072 3078
intro 3079
intro 2305
intro 3081
mp 2124 2137 3082
intro 3083
dne 3084
mp 1902 3080 3085
intro 3086
mp 2125 2137 2137
intro 3088
intro 3089
mp 2127 2137 3090
intro 3091
dne 3092
mp 2125 3087 3093
intro 3094
mp 1130 2137 2137
intro 3096
intro 3097
mp 2127 2137 3098
intro 3099
dne 3100
mp 1130 3095 3101
intro 3102
mp 2128 3103 2137
mp 2248 2137 3104
intro 3105
gen 3106
mp 2130 2137 3107
intro 3108
dne 3109
intro 3110
mp 2131 2137 2137
intro 3112
intro 3113
mp 2133 2137 3114
intro 3115
dne 3116
mp 2131 3111 3117
intro 3118
mp 209 2137 2137
intro 3120
intro 3121
mp 2133 2137 3122
intro 3123
dne 3124
mp 209 3119 3125
intro 3126
mp 2134 3127 2137
mp 2198 2137 3128
intro 3129
gen 3130
mp 2136 2137 3131
intro 3132
dne 3133
intro 3134
gen 3135
intro 3136
= 17 198
imp 3138 89
all 3139
imp 743 89
spec 203 5 2137
= 0 5
= 0 1
imp 3144 89
imp 587 3145
spec 194 0 2137
spec 3146 5 3147
imp 2501 656
imp 982 656
imp 2363 2525
all 3151
all 3152
imp 3153 2382
imp 3154 89
imp 3155 89
imp 377 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 1020
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 1026 2573
imp 2566 3170
imp 3171 89
imp 3169 3172
imp 3173 89
imp 3174 89
imp 3150 3175
imp 3176 89
imp 3177 89
imp 3149 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 2496 3183
imp 2589 789
imp 3185 89
imp 3184 3186
imp 3187 89
imp 661 1718
all 3189
all 3190
imp 3191 697
imp 3192 89
imp 3193 89
imp 377 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 587
imp 3188 3203
imp 2678 654
imp 2149 654
imp 661 2698
all 3207
all 3208
imp 3209 697
imp 3210 89
imp 3211 89
imp 377 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 2152
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 2158 2730
imp 2723 3226
imp 3227 89
imp 3225 3228
imp 3229 89
imp 3230 89
imp 3206 3231
imp 3232 89
imp 3233 89
imp 3205 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 2673 3239
imp 2746 743
imp 3241 89
imp 3240 3242
imp 3243 89
imp 599 2006
all 3245
all 3246
imp 3247 617
imp 3248 89
imp 3249 89
imp 377 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 587
imp 3244 3259
all 3260
imp 2199 654
imp 708 2202
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 2208 726
imp 719 3268
imp 3269 89
imp 3267 3270
imp 3271 89
imp 3272 89
imp 3262 3273
imp 3274 89
imp 3275 89
imp 655 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 649 3281
imp 3282 745
imp 3283 89
imp 3284 629
all 3285
all 3286
spec 751 117 2137
spec 3287 245 3288
spec 3261 17 3289
spec 3204 5 3290
mp 2055 3291 2137
mp 2066 3292 2137
mp 583 3148 3293
refl 5
law 3295
subst 1809 5 0 2137 3296
mp 3143 3294 3297
intro 3298
mp 3141 3142 3299
= 5 51
* 51 198
= 226 3302
= 225 3302
= 17 51
imp 3304 3305
* 117 198
= 3307 226
imp 3308 902
all 3309
spec 234 5 2137
spec 3310 51 3311
spec 3306 1 3312
= 70 55
* 17 117
= 3315 1
* 51 17
= 924 1
= 245 1
* 51 117
= 1 3320
spec 56 17 2137
refl 3317
law 3323
subst 3321 3317 17 3322 3324
+ 991 1
= 3326 2368
imp 3327 89
all 3328
imp 3329 89
+ 2373 469
= 17 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3330 3336
imp 3337 89
imp 3338 89
imp 2459 3339
imp 3340 89
imp 3341 89
imp 377 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
= 2092 2368
imp 3351 89
all 3352
imp 3353 89
+ 2373 245
= 17 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3354 3360
imp 3361 89
imp 3362 89
imp 2459 3363
imp 3364 89
imp 3365 89
imp 377 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
= 1948 2530
imp 3375 89
all 3376
imp 3377 89
+ 2535 382
= 17 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
imp 3386 89
imp 2636 3387
imp 3388 89
imp 3389 89
imp 377 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 2636 2544
imp 3399 89
imp 3400 89
imp 377 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
= 117 1
imp 3409 3410
imp 3398 3411
= 244 2790
imp 3413 89
all 3414
imp 3415 89
+ 2795 132
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
imp 3424 89
imp 2788 3425
imp 3426 89
imp 3427 89
imp 377 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
= 406 2790
imp 3437 89
all 3438
imp 3439 89
+ 2795 117
= 17 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3440 3446
imp 3447 89
imp 3448 89
imp 2788 3449
imp 3450 89
imp 3451 89
imp 377 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 109
imp 3436 3461
all 3462
imp 3015 556
imp 3464 89
imp 3465 89
imp 377 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 109
imp 3026 3475
all 3476
all 3477
spec 781 382 2137
spec 3478 245 3479
spec 3463 17 3480
spec 3412 132 3481
imp 1284 2006
all 3483
all 3484
= 1948 2094
imp 3486 89
all 3487
imp 3488 89
+ 2099 382
= 17 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3489 3495
imp 3496 89
imp 3497 89
imp 3485 3498
imp 3499 89
imp 3500 89
imp 377 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
= 2307 2530
imp 3510 89
all 3511
imp 3512 89
+ 2535 521
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 2636 3522
imp 3523 89
imp 3524 89
imp 377 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 2678 743
imp 2149 743
imp 3474 2152
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 3228
imp 3541 89
imp 3542 89
imp 3535 3543
imp 3544 89
imp 3545 89
imp 3534 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 2673 3551
imp 2746 196
imp 3553 89
imp 3552 3554
imp 3555 89
imp 3556 1977
imp 3533 3557
imp 2831 743
imp 520 2849
all 3560
all 3561
imp 3562 556
imp 3563 89
imp 3564 89
imp 377 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 1624
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 1576 2878
imp 2872 3579
imp 3580 89
imp 3578 3581
imp 3582 89
imp 3583 89
imp 915 3584
imp 3585 89
imp 3586 89
imp 3559 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 2826 3592
imp 2894 196
imp 3594 89
imp 3593 3595
imp 3596 89
imp 3597 2490
imp 3436 3598
all 3599
imp 2945 743
imp 520 2963
all 3602
all 3603
imp 3604 556
imp 3605 89
imp 3606 89
imp 377 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 1624
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 1576 2992
imp 2986 3621
imp 3622 89
imp 3620 3623
imp 3624 89
imp 3625 89
imp 915 3626
imp 3627 89
imp 3628 89
imp 3601 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 2940 3634
imp 3008 196
imp 3636 89
imp 3635 3637
imp 3638 89
imp 3639 1809
imp 3026 3640
all 3641
all 3642
imp 2673 3643
spec 1946 382 2137
spec 3644 245 3645
mp 2496 3646 2137
spec 3600 132 3647
spec 3558 117 3648
mp 3350 3649 2137
mp 3188 3650 2137
subst 3509 117 245 3651 2137
mp 3374 3482 3652
mp 3350 3653 2137
refl 17
law 3655
subst 643 17 132 3654 3656
subst 3319 17 3317 3325 3657
= 925 245
imp 3659 89
imp 923 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 919 3665
imp 3666 89
imp 915 3667
imp 3668 89
imp 3191 2430
imp 3670 89
imp 3671 89
imp 377 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 2678 982
imp 2149 982
imp 2508 2698
all 3683
all 3684
imp 3685 2544
imp 3686 89
imp 3687 89
imp 377 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 2152
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 3228
imp 3702 89
imp 3703 89
imp 3682 3704
imp 3705 89
imp 3706 89
imp 3681 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 2673 3712
imp 2746 656
imp 3714 89
imp 3713 3715
imp 3716 89
imp 2009 1961
imp 3718 89
imp 3719 89
imp 377 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 789 196
= 897 382
imp 3730 89
imp 895 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 1168 3736
imp 3737 89
imp 3729 3738
imp 3739 89
= 1104 245
imp 3740 3741
imp 3728 3742
imp 3717 3743
imp 2831 2149
imp 2199 2149
imp 2785 2849
all 3747
all 3748
imp 3749 3449
imp 3750 89
imp 3751 89
imp 377 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 2202
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 2208 2878
imp 2872 3766
imp 3767 89
imp 3765 3768
imp 3769 89
imp 3770 89
imp 3746 3771
imp 3772 89
imp 3773 89
imp 3745 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 2826 3779
imp 2894 982
imp 3781 89
imp 3780 3782
imp 3783 89
= 244 2368
imp 3785 89
all 3786
imp 3787 89
+ 2373 132
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
imp 3796 89
imp 3153 3797
imp 3798 89
imp 3799 89
imp 377 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 2236 2249
imp 3808 3809
imp 3784 3810
all 3811
imp 2503 789
imp 2977 2557
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 2567 2992
imp 2986 3819
imp 3820 89
imp 3818 3821
imp 3822 89
imp 3823 89
imp 3813 3824
imp 3825 89
imp 3826 89
imp 2946 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 2940 3832
imp 3833 3010
imp 3834 89
imp 2628 1973
imp 3026 3836
imp 3835 3837
all 3838
all 3839
imp 1018 2714
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 2724 1031
imp 833 3846
imp 3847 89
imp 3845 3848
imp 3849 89
imp 3850 89
imp 2681 3851
imp 3852 89
imp 3853 89
imp 981 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 980 3859
imp 3860 1049
imp 3861 89
imp 2775 2486
imp 776 3863
imp 3862 3864
all 3865
all 3866
all 3867
spec 1070 132 2137
spec 3868 382 3869
spec 3840 117 3870
spec 3812 17 3871
spec 3744 5 3872
mp 3188 3873 2137
mp 3680 3874 2137
mp 3669 3875 2137
subst 3318 132 3317 3658 3876
= 1 924
* 5 17
= 1104 568
spec 66 17 2137
spec 3880 5 3881
refl 69
law 3883
subst 3878 69 3879 3882 3884
subst 3316 69 3317 3877 3885
subst 3314 17 198 2137 3886
mp 3303 3313 3887
mp 3301 2137 3888
intro 3889
gen 3890
mp 3140 3300 3891
intro 3892
dne 3893
intro 3894
intro 3895
intro 3896
intro 3897
gen 3898
gen 3899
gen 3900
gen 3901
intro 3902
gen 3903
gen 3904
mp 2088 3137 3905
intro 3906
imp 681 2430
imp 3908 89
imp 3909 89
imp 377 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 1776 1905
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 834 1786
imp 1743 3924
imp 3925 89
imp 3923 3926
imp 3927 89
imp 3928 89
imp 1903 3929
imp 3930 89
imp 3931 89
imp 1761 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 643
imp 3918 3938
imp 990 2606
imp 3940 89
imp 3941 89
imp 377 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 1988 743
imp 2753 556
imp 3952 89
imp 3953 89
imp 377 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 1624
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 1576 2035
imp 2029 3968
imp 3969 89
imp 3967 3970
imp 3971 89
imp 3972 89
imp 915 3973
imp 3974 89
imp 3975 89
imp 3951 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 974
imp 3950 3982
all 3983
imp 1765 765
imp 3985 89
imp 3986 89
imp 377 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 2501 743
imp 2901 556
imp 3997 89
imp 3998 89
imp 377 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 1624
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 1576 2573
imp 2566 4013
imp 4014 89
imp 4012 4015
imp 4016 89
imp 4017 89
imp 915 4018
imp 4019 89
imp 4020 89
imp 3996 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 1809
imp 3995 4027
all 4028
all 4029
imp 833 4030
spec 1895 117 2137
spec 4031 17 4032
mp 719 2137 2137
intro 4034
intro 4035
mp 979 2137 4036
intro 4037
dne 4038
mp 719 4033 4039
spec 3984 5 4040
spec 3939 1 4041
mp 776 4042 2137
imp 2259 3937
imp 2280 196
imp 4045 89
imp 4044 4046
imp 4047 89
imp 4048 3937
imp 2259 4049
imp 567 710
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 720 1674
imp 637 4056
imp 4057 89
imp 4055 4058
imp 4059 89
imp 4060 89
imp 1762 4061
imp 4062 89
imp 4063 89
imp 1663 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 1902 4069
imp 4070 1928
imp 4071 89
imp 4072 4069
imp 1902 4073
all 4074
spec 1934 5 2137
spec 4075 117 4076
spec 4050 1 4077
mp 980 4078 2137
mp 1940 4079 2137
mp 1889 4043 4080
intro 4081
intro 4082
gen 4083
gen 4084
intro 4085
gen 4086
gen 4087
mp 1947 3907 4088
intro 4089
mp 1925 2137 2137
intro 4091
intro 4092
mp 1929 2137 4093
intro 4094
dne 4095
mp 1902 4096 2137
intro 4097
intro 4098
gen 4099
gen 4100
gen 4101
mp 1935 4090 4102
intro 4103
imp 743 654
= 52 17
imp 4106 89
imp 708 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
= 721 51
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 3141 4117
imp 719 4118
imp 4119 89
imp 4112 4120
imp 4121 89
imp 4122 89
imp 4105 4123
imp 4124 89
imp 4125 89
imp 655 4126
imp 4127 89
imp 654 789
imp 1018 1624
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 1878
imp 4135 89
imp 4136 89
imp 4129 4137
imp 4138 89
imp 4139 89
imp 981 4140
imp 4141 89
imp 3962 710
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 2038
imp 4148 89
imp 4149 89
imp 1762 4150
imp 4151 89
imp 4152 89
imp 3951 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 974
all 4159
imp 4142 4160
imp 982 743
imp 4007 1020
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 3172
imp 4168 89
imp 4169 89
imp 4162 4170
imp 4171 89
imp 4172 89
imp 3996 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 1809
all 4179
imp 3934 4180
all 4181
imp 3474 710
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 720 2730
imp 2723 4188
imp 4189 89
imp 4187 4190
imp 4191 89
imp 4192 89
imp 1762 4193
imp 4194 89
imp 4195 89
imp 3534 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 1809
all 4202
imp 3978 4203
all 4204
all 4205
spec 1815 117 2137
spec 4206 5 4207
spec 4182 17 4208
spec 4161 51 4209
imp 196 789
imp 1018 1839
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
= 835 51
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 197 4221
imp 833 4222
imp 4223 89
imp 4216 4224
imp 4225 89
imp 4226 89
imp 4211 4227
imp 4228 89
imp 4229 89
imp 981 4230
imp 4231 89
imp 708 4232
imp 833 4233
imp 599 807
all 4235
all 4236
imp 4237 617
imp 4238 89
imp 4239 89
imp 377 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 1776 1839
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
= 1744 51
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 197 4258
imp 1743 4259
imp 4260 89
imp 4253 4261
imp 4262 89
imp 4263 89
imp 1837 4264
imp 4265 89
imp 4266 89
imp 1761 4267
imp 4268 89
imp 4248 4269
imp 1743 4270
all 4271
spec 1864 117 2137
spec 4272 17 4273
spec 4234 5 4274
mp 719 4275 2137
mp 776 4276 2137
mp 4128 4210 4277
spec 3938 1 4278
mp 1889 4279 2137
intro 4280
intro 4281
gen 4282
gen 4283
intro 4284
gen 4285
gen 4286
mp 1896 4104 4287
intro 4288
= 362 51
imp 4290 89
all 4291
imp 4292 89
spec 186 51 2137
imp 1332 2141
imp 719 4295
imp 113 2141
imp 1869 4297
all 4298
spec 130 361 2137
spec 4299 17 4300
spec 4296 51 4301
mp 637 4302 2137
mp 1662 4303 2137
mp 4293 4294 4304
intro 4305
dne 4306
intro 4307
mp 1663 2137 4308
spec 3146 1 3147
imp 567 587
imp 1496 587
all 4312
spec 632 17 2137
= 435 361
imp 4315 89
all 4316
imp 4317 89
imp 2141 587
imp 4318 4319
imp 113 587
imp 583 4321
all 4322
spec 130 51 2137
spec 4323 361 4324
spec 4320 17 4325
spec 107 51 2137
mp 4318 4326 4327
mp 637 4328 2137
mp 919 4314 4329
spec 4313 5 4330
spec 4311 1 4331
mp 628 4332 2137
mp 587 4310 4333
refl 1
law 4335
subst 2142 1 0 2137 4336
mp 3144 4334 4337
intro 4338
mp 196 4339 2137
intro 4340
dne 4341
intro 4342
mp 1837 2137 4343
imp 53 89
imp 628 4345
imp 4346 89
spec 1842 1 2137
mp 628 2137 2137
spec 53 1 2137
mp 53 4349 4350
intro 4351
mp 4347 4348 4352
intro 4353
mp 1844 2137 4354
= 51 17
= 51 1
imp 4357 89
imp 2141 4358
spec 194 51 2137
spec 4359 17 4360
mp 637 4361 2137
subst 643 17 51 2137 3656
mp 4356 4362 4363
intro 4364
spec 1835 17 2137
mp 1848 4366 2137
mp 3305 4365 4367
intro 4368
intro 4369
intro 4370
mp 1851 4355 4371
intro 4372
mp 1854 4344 4373
intro 4374
mp 1857 4309 4375
intro 4376
intro 4377
intro 4378
gen 4379
gen 4380
gen 4381
mp 1865 4289 4382
intro 4383
spec 1829 1 2137
spec 1828 51 4385
mp 1834 4386 2137
spec 92 1 2137
mp 92 4387 4388
intro 4389
gen 4390
mp 1836 4384 4391
intro 4392
imp 1130 903
imp 126 4394
spec 219 5 2137
spec 4395 1 4396
imp 197 126
imp 1477 4398
spec 1819 5 2137
spec 4399 1 4400
mp 1473 4401 2137
mp 197 4402 2137
mp 113 4397 4403
spec 1819 1 2137
spec 1818 5 4405
mp 1134 4406 2137
mp 3141 4407 2137
mp 209 4404 4408
mp 109 2137 4409
intro 4410
subst 109 0 5 3297 2137
intro 4412
= 48 17
imp 4414 89
all 4415
imp 4416 89
spec 1825 5 2137
subst 1216 1 0 2137 2137
mp 4417 4418 4419
mp 743 4413 4420
subst 2142 1 5 4421 4336
mp 109 2137 4422
intro 4423
mp 197 4411 4424
intro 4425
dne 4426
mp 109 2137 4427
intro 4428
subst 903 0 1 4337 2137
intro 4430
spec 1825 1 2137
subst 1134 5 0 2137 2137
mp 1824 4432 4433
mp 196 4431 4434
mp 109 2137 4435
intro 4436
mp 3141 4429 4437
intro 4438
dne 4439
intro 4440
intro 4441
gen 4442
gen 4443
mp 1830 4393 4444
intro 4445
spec 49 1 2137
* 0 5
= 1 4448
refl 48
law 4450
subst 4449 48 5 2137 4451
subst 903 48 0 4447 4452
mp 743 2137 4453
intro 4454
gen 4455
mp 1823 2137 4456
intro 4457
dne 4458
intro 4459
gen 4460
mp 1826 4446 4461
intro 4462
= 938 17
imp 4464 89
all 4465
imp 4466 89
= 118 153
imp 4468 89
all 4469
imp 4470 89
= 133 151
imp 4472 89
all 4473
imp 4474 89
= 152 5
imp 4476 89
all 4477
imp 4478 89
imp 4479 1332
imp 4475 4480
= 783 17
imp 4482 89
all 4483
imp 4484 89
= 783 5
imp 4486 89
all 4487
imp 4488 89
imp 113 4489
imp 4485 4490
all 4491
spec 130 17 2137
spec 4492 70 4493
spec 4481 5 4494
= 133 896
imp 4496 89
all 4497
imp 4498 89
imp 587 4499
spec 1125 17 2137
spec 4500 1 4501
imp 3145 587
imp 102 4503
spec 215 0 2137
spec 4504 1 4505
spec 102 1 2137
mp 102 4506 4507
refl 0
law 4509
subst 196 0 1 2137 4510
mp 196 2137 4511
intro 4512
mp 3145 4508 4513
mp 587 4502 4514
mp 4471 4495 4515
= 153 1
imp 4517 4479
spec 115 70 2137
spec 4518 5 4519
mp 1470 4520 2137
mp 4467 4516 4521
intro 4522
* 17 0
mul0 17
law 4525
= 153 1104
refl 70
law 4528
subst 4527 1 0 2137 4529
subst 4517 4524 0 4526 4530
= 1 153
subst 4532 70 5 2137 4529
subst 903 70 0 4531 4533
mp 743 2137 4534
intro 4535
mp 197 4523 4536
mp 122 2137 4537
intro 4538
gen 4539
mp 1472 2137 4540
intro 4541
dne 4542
intro 4543
intro 4544
gen 4545
gen 4546
mp 1820 4463 4547
intro 4548
= 5 117
imp 1988 654
imp 982 654
imp 661 2006
all 4553
all 4554
imp 4555 697
imp 4556 89
imp 4557 89
imp 377 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
= 822 382
imp 4567 89
imp 4566 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
= 2030 17
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 1026 4578
imp 2029 4579
imp 4580 89
imp 4573 4581
imp 4582 89
imp 4583 89
imp 4552 4584
imp 4585 89
imp 4586 89
imp 4551 4587
imp 4588 89
imp 2393 1020
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 1026 2035
imp 2029 4595
imp 4596 89
imp 4594 4597
imp 4598 89
imp 4599 89
imp 3150 4600
imp 4601 89
imp 4602 89
imp 2358 4603
imp 4604 89
= 17 132
imp 4605 4606
imp 4589 4607
imp 2501 789
imp 987 2525
all 4610
all 4611
imp 4612 1007
imp 4613 89
imp 4614 89
imp 377 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
= 568 469
imp 4624 89
imp 4623 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
= 2568 117
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 2158 4635
imp 2566 4636
imp 4637 89
imp 4630 4638
imp 4639 89
imp 4640 89
imp 2150 4641
imp 4642 89
imp 4643 89
imp 4609 4644
imp 4645 89
imp 4007 2152
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 2158 2573
imp 2566 4652
imp 4653 89
imp 4651 4654
imp 4655 89
imp 4656 89
imp 3535 4657
imp 4658 89
imp 4659 89
imp 3996 4660
imp 4661 89
imp 4662 902
imp 4646 4663
all 4664
imp 2678 656
imp 2363 2698
all 4667
all 4668
imp 4669 2382
imp 4670 89
imp 4671 89
imp 377 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
= 568 521
imp 4681 89
imp 4680 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
= 2725 117
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 2208 4692
imp 2723 4693
imp 4694 89
imp 4687 4695
imp 4696 89
imp 4697 89
imp 2359 4698
imp 4699 89
imp 4700 89
imp 4666 4701
imp 4702 89
imp 2199 743
imp 3474 2202
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 2208 2730
imp 2723 4710
imp 4711 89
imp 4709 4712
imp 4713 89
imp 4714 89
imp 4704 4715
imp 4716 89
imp 4717 89
imp 3534 4718
imp 4719 89
= 132 5
imp 4720 4721
imp 4703 4722
all 4723
all 4724
= 568 662
imp 4726 89
imp 2863 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
= 2873 117
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 2567 4737
imp 2872 4738
imp 4739 89
imp 4732 4740
imp 4741 89
imp 4742 89
imp 3813 4743
imp 4744 89
imp 4745 89
imp 2832 4746
imp 4747 89
imp 2503 743
imp 3573 2557
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 2567 2878
imp 2872 4755
imp 4756 89
imp 4754 4757
imp 4758 89
imp 4759 89
imp 4749 4760
imp 4761 89
imp 4762 89
imp 3559 4763
imp 4764 89
imp 4765 902
imp 4748 4766
all 4767
all 4768
all 4769
imp 2977 1734
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
= 2987 117
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 720 4780
imp 2986 4781
imp 4782 89
imp 4775 4783
imp 4784 89
imp 4785 89
imp 1701 4786
imp 4787 89
imp 4788 89
imp 2946 4789
imp 4790 89
imp 3615 710
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 2995
imp 4797 89
imp 4798 89
imp 1762 4799
imp 4800 89
imp 4801 89
imp 3601 4802
imp 4803 89
imp 4804 902
imp 4791 4805
all 4806
all 4807
all 4808
all 4809
spec 1804 245 2137
spec 4810 132 4811
spec 4770 5 4812
spec 4725 1 4813
spec 4665 117 4814
spec 4608 17 4815
mp 1797 4816 2137
mp 1760 4817 2137
mp 4550 2137 4818
intro 4819
gen 4820
mp 1807 2137 4821
intro 4822
dne 4823
intro 4824
gen 4825
intro 4826
gen 4827
gen 4828
gen 4829
gen 4830
mp 1816 4549 4831
intro 4832
imp 1699 89
= 25 132
imp 4835 89
all 4836
imp 4837 89
= 8 245
imp 4839 89
all 4840
imp 4841 89
= 132 1
imp 4842 4843
imp 4489 4844
spec 219 117 2137
spec 4845 5 4846
imp 1732 2252
all 4848
imp 4849 1608
imp 1608 4849
imp 4851 89
imp 4850 4852
imp 1776 709
all 4854
imp 4566 1019
all 4856
imp 2393 1976
all 4858
= 783 117
imp 4860 89
all 4861
imp 4862 89
imp 4859 4863
imp 4863 4859
imp 4865 89
imp 4864 4866
imp 4867 89
imp 2035 4868
imp 4857 4869
imp 1026 4870
imp 2029 4871
imp 4007 2151
all 4873
imp 2555 2489
all 4875
= 1695 17
imp 4877 89
all 4878
imp 4879 89
imp 4876 4880
imp 4880 4876
imp 4882 89
imp 4881 4883
imp 4884 89
imp 2573 4885
imp 4874 4886
imp 2158 4887
imp 2566 4888
all 4889
imp 3474 866
all 4891
imp 2785 2698
all 4893
all 4894
imp 4895 3449
imp 4896 89
imp 4897 89
imp 377 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 641
all 4907
= 1984 17
imp 4909 89
all 4910
imp 4911 89
imp 4908 4912
imp 4912 4908
imp 4914 89
imp 4913 4915
imp 4916 89
imp 2730 4917
imp 4892 4918
imp 1576 4919
imp 2723 4920
all 4921
all 4922
imp 3573 866
all 4924
imp 2863 641
all 4926
imp 4927 1608
imp 1608 4927
imp 4929 89
imp 4928 4930
imp 4931 89
imp 2878 4932
imp 4925 4933
imp 1576 4934
imp 2872 4935
all 4936
all 4937
all 4938
spec 1621 245 2137
spec 4939 117 4940
spec 4923 132 4941
spec 4890 5 4942
spec 4872 1 4943
= 1984 5
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
= 7 469
imp 4950 89
all 4951
imp 4952 89
imp 4949 4953
spec 241 245 2137
spec 4954 51 4955
mp 4834 4956 2137
mp 1743 4944 4957
mp 720 4958 2137
imp 4566 1020
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 4597
imp 4965 89
imp 4966 89
imp 4552 4967
imp 4968 89
imp 4969 89
imp 4551 4970
imp 4971 89
imp 4972 4857
imp 4662 4874
all 4974
imp 3474 1624
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 1576 2730
imp 2723 4981
imp 4982 89
imp 4980 4983
imp 4984 89
imp 4985 89
imp 915 4986
imp 4987 89
imp 4988 89
imp 3534 4989
imp 4990 89
imp 4991 4892
all 4992
all 4993
spec 1645 245 2137
spec 4994 132 4995
spec 4975 5 4996
spec 4973 1 4997
mp 1797 4998 2137
mp 4855 4959 4999
imp 4972 4596
imp 4662 4653
all 5002
imp 4991 4982
all 5004
all 5005
spec 1650 245 2137
spec 5006 132 5007
spec 5003 5 5008
spec 5001 1 5009
mp 1797 5010 2137
mp 1743 5011 4957
mp 720 5012 2137
mp 1786 5000 5013
mp 4850 2137 2137
intro 5015
intro 5016
mp 4853 5014 5017
intro 5018
dne 5019
imp 4605 4859
imp 4007 2489
all 5022
imp 4662 5023
all 5024
imp 3474 641
all 5026
imp 4991 5027
all 5028
all 5029
spec 1657 245 2137
spec 5030 132 5031
spec 5025 117 5032
spec 5021 17 5033
mp 1760 5034 2137
mp 4849 5020 5035
mp 1608 4847 5036
imp 1776 2252
all 5038
imp 5039 4838
imp 4838 5039
imp 5041 89
imp 5040 5042
imp 1732 1733
all 5044
imp 2393 1019
all 5046
imp 4566 1976
all 5048
= 118 245
imp 5050 89
all 5051
imp 5052 89
imp 5049 5053
imp 5053 5049
imp 5055 89
imp 5054 5056
imp 5057 89
imp 2035 5058
imp 5047 5059
imp 1026 5060
imp 2029 5061
imp 4623 2489
all 5063
imp 5064 1608
imp 1608 5064
imp 5066 89
imp 5065 5067
imp 5068 89
imp 2573 5069
imp 4874 5070
imp 2158 5071
imp 2566 5072
all 5073
imp 4680 641
all 5075
imp 5076 4485
imp 4485 5076
imp 5078 89
imp 5077 5079
imp 5080 89
imp 2730 5081
imp 4892 5082
imp 1576 5083
imp 2723 5084
all 5085
all 5086
spec 4939 5 4940
spec 5087 132 5088
spec 5074 117 5089
spec 5062 17 5090
mp 1743 5091 4957
mp 720 5092 2137
imp 4605 5047
spec 4975 117 4996
spec 5094 17 5095
mp 1760 5096 2137
mp 5045 5093 5097
imp 4605 4596
spec 5003 117 5008
spec 5099 17 5100
mp 1760 5101 2137
mp 1743 5102 4957
mp 720 5103 2137
mp 1749 5098 5104
mp 5040 2137 2137
intro 5106
intro 5107
mp 5043 5105 5108
intro 5109
dne 5110
imp 4972 5049
spec 5025 5 5032
spec 5112 1 5113
mp 1797 5114 2137
mp 5039 5111 5115
mp 4838 5037 5116
mp 902 2137 5117
intro 5118
imp 1776 1667
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 1673 1786
imp 1743 5125
imp 5126 89
imp 5124 5127
imp 5128 89
imp 5129 89
imp 1665 5130
imp 5131 89
imp 5132 89
imp 1761 5133
imp 5134 89
imp 1664 654
imp 4566 1667
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 1673 2035
imp 2029 5142
imp 5143 89
imp 5141 5144
imp 5145 89
imp 5146 89
imp 5136 5147
imp 5148 89
imp 5149 89
imp 4551 5150
imp 5151 89
imp 5152 654
imp 4007 1667
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 1673 2573
imp 2566 5159
imp 5160 89
imp 5158 5161
imp 5162 89
imp 5163 89
imp 1665 5164
imp 5165 89
imp 5166 89
imp 3996 5167
imp 5168 89
imp 5169 743
all 5170
spec 1688 245 2137
spec 5171 5 5172
spec 5153 1 5173
imp 196 654
= 822 5
imp 5176 89
imp 4566 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 197 4578
imp 2029 5183
imp 5184 89
imp 5182 5185
imp 5186 89
imp 5187 89
imp 5175 5188
imp 5189 89
imp 5190 89
imp 4551 5191
imp 5192 89
subst 5193 132 0 2137 2137
mp 5135 5174 5194
subst 1809 5 0 5195 3296
imp 1664 789
= 568 0
imp 5198 89
imp 1732 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 1673 1749
imp 1743 5205
imp 5206 89
imp 5204 5207
imp 5208 89
imp 5209 89
imp 5197 5210
imp 5211 89
imp 5212 89
imp 1700 5213
imp 5214 89
imp 1664 656
imp 2393 1667
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 5144
imp 5222 89
imp 5223 89
imp 5216 5224
imp 5225 89
imp 5226 89
imp 2358 5227
imp 5228 89
imp 5229 656
spec 5171 117 5172
spec 5230 17 5231
imp 196 656
* 1 132
= 5234 5
imp 5235 89
imp 2393 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
= 2030 132
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 197 5246
imp 2029 5247
imp 5248 89
imp 5241 5249
imp 5250 89
imp 5251 89
imp 5233 5252
imp 5253 89
imp 5254 89
imp 2358 5255
imp 5256 89
subst 5257 132 0 2137 2137
mp 5215 5232 5258
subst 4843 0 5 5196 5259
mp 902 2137 5260
intro 5261
mp 720 5119 5262
intro 5263
dne 5264
mp 902 2137 5265
intro 5266
imp 4972 4551
imp 4662 3996
all 5269
imp 4991 3534
all 5271
all 5272
spec 1693 245 2137
spec 5273 132 5274
spec 5270 5 5275
spec 5268 1 5276
mp 1797 5277 2137
mp 1699 5278 2137
subst 1809 5 0 5279 3296
imp 4605 2358
spec 5270 117 5275
spec 5281 17 5282
mp 1760 5283 2137
mp 1699 5284 2137
subst 4843 0 5 5280 5285
mp 902 2137 5286
intro 5287
mp 4834 5267 5288
intro 5289
dne 5290
intro 5291
intro 5292
gen 5293
gen 5294
gen 5295
gen 5296
gen 5297
gen 5298
mp 1805 4833 5299
intro 5300
mp 653 2137 2137
intro 5302
mp 1631 2137 2137
intro 5304
intro 5305
mp 1633 2137 5306
intro 5307
dne 5308
mp 1631 5303 5309
intro 5310
mp 1629 2137 2137
intro 5312
intro 5313
mp 1633 2137 5314
intro 5315
dne 5316
mp 1629 5311 5317
intro 5318
mp 1634 2137 2137
intro 5320
intro 5321
mp 1636 2137 5322
intro 5323
dne 5324
mp 1634 5319 5325
intro 5326
mp 915 2137 2137
intro 5328
intro 5329
mp 1636 2137 5330
intro 5331
dne 5332
mp 915 5327 5333
intro 5334
mp 1637 2137 2137
intro 5336
intro 5337
mp 1639 2137 5338
intro 5339
dne 5340
mp 1637 5335 5341
intro 5342
mp 1623 2137 2137
intro 5344
intro 5345
mp 1639 2137 5346
intro 5347
dne 5348
mp 1623 5343 5349
intro 5350
mp 1640 5351 2137
intro 5352
intro 5353
gen 5354
gen 5355
gen 5356
gen 5357
mp 1694 5301 5358
intro 5359
mp 1664 2137 4510
intro 5361
mp 1676 2137 2137
intro 5363
intro 5364
mp 1678 2137 5365
intro 5366
dne 5367
mp 1676 5362 5368
intro 5369
mp 1672 2137 2137
intro 5371
intro 5372
mp 1678 2137 5373
intro 5374
dne 5375
mp 1672 5370 5376
intro 5377
mp 1679 2137 2137
intro 5379
intro 5380
mp 1681 2137 5381
intro 5382
dne 5383
mp 1679 5378 5384
intro 5385
mp 1665 2137 2137
intro 5387
intro 5388
mp 1681 2137 5389
intro 5390
dne 5391
mp 1665 5386 5392
intro 5393
mp 1682 2137 2137
intro 5395
intro 5396
mp 1684 2137 5397
intro 5398
dne 5399
mp 1682 5394 5400
intro 5401
mp 1663 2137 2137
intro 5403
intro 5404
mp 1684 2137 5405
intro 5406
dne 5407
mp 1663 5402 5408
intro 5409
mp 1685 5410 2137
intro 5411
gen 5412
gen 5413
gen 5414
mp 1689 5360 5415
intro 5416
spec 639 5 2137
imp 821 823
imp 1760 5419
imp 2393 4568
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 4581
imp 5426 89
imp 5427 89
imp 3150 5428
imp 5429 89
imp 5430 89
imp 2358 5431
imp 5432 89
imp 1732 709
imp 5433 5434
all 5435
imp 2501 654
imp 661 2525
all 5438
all 5439
imp 5440 697
imp 5441 89
imp 5442 89
imp 377 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
= 822 469
imp 5452 89
imp 5451 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
= 2568 17
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 2158 5463
imp 2566 5464
imp 5465 89
imp 5458 5466
imp 5467 89
imp 5468 89
imp 3206 5469
imp 5470 89
imp 5471 89
imp 5437 5472
imp 5473 89
imp 3962 1019
imp 5474 5475
all 5476
all 5477
imp 3220 824
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
= 2725 17
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 834 5488
imp 2723 5489
imp 5490 89
imp 5483 5491
imp 5492 89
imp 5493 89
imp 790 5494
imp 5495 89
imp 5496 89
imp 3205 5497
imp 5498 89
imp 4007 866
imp 5499 5500
all 5501
all 5502
all 5503
spec 872 132 2137
spec 5504 117 5505
spec 5478 17 5506
spec 5436 5 5507
spec 5420 1 5508
mp 851 5509 2137
mp 865 5510 2137
mp 866 5418 5511
intro 5512
intro 5513
gen 5514
intro 5515
gen 5516
gen 5517
gen 5518
gen 5519
mp 1658 5417 5520
intro 5521
mp 1576 4034 2137
intro 5523
mp 1631 5524 5309
intro 5525
mp 1629 5526 5317
intro 5527
mp 1634 5528 5325
intro 5529
mp 915 5530 5333
intro 5531
mp 1637 5532 5341
intro 5533
mp 1623 5534 5349
intro 5535
mp 1640 5536 2137
intro 5537
intro 5538
intro 5539
gen 5540
gen 5541
gen 5542
gen 5543
mp 1651 5522 5544
intro 5545
intro 5511
gen 5547
intro 5548
gen 5549
gen 5550
gen 5551
gen 5552
mp 1646 5546 5553
intro 5554
imp 1600 89
all 5556
imp 599 1718
all 5558
all 5559
imp 5560 617
imp 5561 89
imp 5562 89
imp 377 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
spec 1468 132 2137
spec 5574 5 5575
imp 2459 2382
imp 5577 89
imp 5578 89
imp 377 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 3258 89
all 5590
imp 5591 89
spec 1468 245 2137
spec 5592 132 5593
= 3879 132
* 17 469
* 5596 1
= 5597 245
imp 5598 89
all 5599
imp 5600 89
= 2030 117
imp 5602 89
all 5603
imp 5604 89
= 5597 3315
imp 5606 89
all 5607
imp 5608 89
* 117 521
* 5610 1
= 5611 153
imp 5612 89
all 5613
imp 5614 89
imp 5615 2572
imp 1576 5616
* 151 1
= 5618 896
imp 5619 89
all 5620
imp 5621 89
imp 5622 1473
imp 834 5623
all 5624
spec 1585 5 2137
spec 5625 382 5626
spec 5617 17 5627
spec 49 17 2137
subst 5198 0 5 3297 5629
= 1 3315
refl 3879
law 5632
subst 5631 3879 132 2137 5633
subst 3319 3879 0 5630 5634
mp 656 2137 5635
intro 5636
mp 3141 5628 5637
= 5611 5
imp 5639 89
all 5640
imp 5641 89
subst 5642 132 3879 5634 2137
mp 5609 5638 5643
mp 5605 2137 5644
intro 5645
= 5597 5
imp 5647 89
all 5648
imp 5649 89
= 5611 17
imp 5651 89
all 5652
imp 5653 89
imp 1473 5642
imp 5654 5655
* 132 662
* 5657 1
= 5658 17
imp 5659 89
all 5660
imp 5661 89
= 5658 5
imp 5663 89
all 5664
imp 5665 89
imp 1473 5666
imp 5662 5667
all 5668
spec 1481 383 2137
spec 5669 1 5670
spec 5656 132 5671
= 174 2306
imp 5673 89
all 5674
imp 5675 89
imp 5676 1718
all 5677
all 5678
s 5657
+ 5680 1
s 464
* 5682 5
s 5683
= 5681 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 5657
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5697 89
imp 5679 5698
imp 5699 89
imp 5700 89
imp 377 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
= 244 382
imp 5710 89
all 5711
imp 5712 89
= 2092 469
imp 5714 89
all 5715
imp 5716 89
= 174 2332
imp 5718 89
all 5719
imp 5720 89
imp 5721 2006
all 5722
all 5723
* 245 791
s 5725
+ 5726 1
s 991
* 5728 5
s 5729
= 5727 5730
imp 5731 89
all 5732
imp 5733 89
* 1 5730
+ 5735 5725
= 17 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5734 5741
imp 5742 89
imp 5743 89
imp 5724 5744
imp 5745 89
imp 5746 89
imp 377 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 3409 5642
imp 5755 5756
imp 5717 5757
= 1948 521
imp 5759 89
all 5760
imp 5761 89
= 174 2460
imp 5763 89
all 5764
imp 5765 89
imp 5766 2525
all 5767
all 5768
s 2306
* 5770 5
s 5771
= 244 5772
imp 5773 89
all 5774
imp 5775 89
* 1 5772
+ 5777 132
= 17 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5776 5783
imp 5784 89
imp 5785 89
imp 5769 5786
imp 5787 89
imp 5788 89
imp 377 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 3460 1473
imp 5797 5798
imp 5762 5799
all 5800
= 3326 117
imp 5802 89
all 5803
imp 5804 89
= 174 2637
imp 5806 89
all 5807
imp 5808 89
imp 5809 2698
all 5810
all 5811
s 2332
* 5813 5
s 5814
= 244 5815
imp 5816 89
all 5817
imp 5818 89
* 1 5815
+ 5820 132
= 17 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5819 5826
imp 5827 89
imp 5828 89
imp 5812 5829
imp 5830 89
imp 5831 89
imp 377 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 3474 1473
imp 5840 5841
imp 5805 5842
all 5843
all 5844
imp 661 2849
all 5846
all 5847
imp 5848 1556
imp 5849 89
imp 5850 89
imp 377 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 3573 1473
imp 5859 5860
imp 137 5861
all 5862
all 5863
all 5864
spec 1574 382 2137
spec 5865 266 5866
spec 5845 245 5867
spec 5801 383 5868
spec 5758 1 5869
= 1695 132
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
spec 4954 117 4955
mp 5875 5876 2137
mp 5713 5870 5877
imp 3191 1556
imp 5879 89
imp 5880 89
imp 377 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
* 117 791
s 5890
+ 5891 1
= 5892 5730
imp 5893 89
all 5894
imp 5895 89
+ 5735 5890
= 17 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5896 5902
imp 5903 89
imp 5904 89
imp 5724 5905
imp 5906 89
imp 5907 89
imp 377 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 2020 5916
imp 599 2525
all 5918
all 5919
imp 5920 617
imp 5921 89
imp 5922 89
imp 377 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 468 2525
all 5932
all 5933
* 117 1702
s 5935
+ 5936 1
= 5937 491
imp 5938 89
all 5939
imp 5940 89
+ 496 5935
= 17 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5941 5947
imp 5948 89
imp 5949 89
imp 5934 5950
imp 5951 89
imp 5952 89
imp 377 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5931 5961
all 5962
spec 1463 382 2137
spec 5963 117 5964
spec 5917 5 5965
mp 5889 5966 2137
mp 5709 5878 5967
mp 5587 5968 2137
mp 5650 5672 5969
imp 3409 2252
spec 5971 1 2137
mp 5587 5972 2137
mp 973 5970 5973
mp 5601 5646 5974
intro 5975
imp 2020 1733
spec 5977 5 2137
mp 5889 5978 2137
mp 5595 5976 5979
mp 89 2137 5980
intro 5981
gen 5982
mp 5589 5594 5983
intro 5984
dne 5985
mp 89 2137 5986
intro 5987
gen 5988
mp 5557 5576 5989
intro 5990
dne 5991
intro 5992
dne 5993
intro 5994
mp 1609 2137 5995
imp 3202 89
all 5997
spec 5592 17 5593
= 70 245
imp 6000 89
all 6001
imp 6002 89
= 721 17
imp 6004 89
all 6005
imp 6006 89
imp 1473 725
imp 6007 6008
all 6009
spec 1481 5 2137
spec 6010 1 6011
spec 1479 132 6012
imp 2459 3797
imp 6014 89
imp 6015 89
imp 377 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
= 1984 245
imp 6025 89
all 6026
imp 6027 89
= 2092 2530
imp 6029 89
all 6030
imp 6031 89
+ 2535 245
= 17 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6032 6038
imp 6039 89
imp 6040 89
imp 2636 6041
imp 6042 89
imp 6043 89
imp 377 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 2020 1477
imp 6052 6053
imp 6028 6054
= 2497 382
imp 6056 89
all 6057
imp 6058 89
imp 3164 1473
imp 3436 6060
imp 6059 6061
all 6062
= 2674 117
imp 6064 89
all 6065
imp 6066 89
= 174 2509
imp 6068 89
all 6069
imp 6070 89
imp 6071 2698
all 6072
all 6073
* 2637 5
s 6075
= 244 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 132
= 17 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
imp 6089 89
imp 6074 6090
imp 6091 89
imp 6092 89
imp 377 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 5841
imp 6067 6102
all 6103
all 6104
spec 5865 245 5866
spec 6105 117 6106
spec 6063 5 6107
spec 6055 1 6108
mp 5874 6109 2137
mp 6024 6110 2137
mp 3202 6111 2137
mp 1473 6013 6112
spec 971 17 2137
spec 5977 1 2137
mp 3202 6115 2137
mp 823 6114 6116
intro 6117
mp 973 6113 6118
mp 6003 2137 6119
intro 6120
gen 6121
mp 5998 5999 6122
intro 6123
dne 6124
intro 6125
gen 6126
intro 6127
mp 1610 5996 6128
intro 6129
intro 6130
intro 6131
intro 6132
intro 6133
gen 6134
gen 6135
gen 6136
gen 6137
gen 6138
mp 1622 5555 6139
intro 6140
spec 1106 1 2137
= 132 198
imp 6143 89
all 6144
spec 203 117 2137
mp 834 6146 2137
= 153 17
* 153 198
= 6149 225
* 151 198
= 6151 3307
= 151 117
imp 6152 6153
* 1505 198
= 6155 226
= 1505 5
imp 6156 6157
all 6158
spec 234 153 2137
spec 6159 17 6160
spec 6154 1 6161
= 5618 1104
* 151 245
= 6164 1
* 886 5
* 17 132
* 245 132
* 6168 17
= 6169 1
* 1 245
= 835 6171
spec 66 132 2137
spec 6172 17 6173
subst 6170 151 6167 6174 2137
* 117 132
* 5 6176
= 1 6169
* 6176 5
* 132 245
* 6180 17
= 6181 1
* 5 132
* 117 6183
* 17 245
* 132 6185
= 6186 1
* 5 117
* 6188 132
* 6167 1
* 17 721
= 6190 6191
* 153 1
* 117 59
= 6193 6194
all 6195
spec 86 5 2137
spec 6196 117 6197
spec 6192 132 6198
* 153 132
= 6164 6171
= 721 5234
spec 66 117 2137
spec 6202 5 6203
refl 6200
law 6205
subst 6201 153 6188 6204 6206
= 1 6164
* 132 70
= 5618 6209
* 245 5
* 6211 1
* 245 59
= 6212 6213
all 6214
spec 86 117 2137
spec 6215 5 6216
spec 6210 132 6217
subst 6208 6200 6184 6218 6206
subst 6187 6200 6189 6207 6219
subst 6187 6189 6177 6199 6220
* 117 896
* 245 17
* 132 6223
= 6224 721
spec 6172 5 6173
refl 6222
law 6227
subst 6225 896 6183 6226 6228
* 6180 1
* 132 835
= 6230 6231
spec 6215 132 6216
spec 6232 5 6233
subst 6182 6222 6184 6229 6234
subst 6182 6184 6177 6221 6235
= 6169 822
spec 6172 117 6173
refl 6166
law 6239
subst 6237 886 6176 6238 6240
subst 6170 6179 6177 6236 6241
subst 6178 6166 6177 6242 6240
subst 6165 6189 6177 6199 6207
subst 6165 6177 6166 6243 6244
subst 6165 6166 6167 6175 6245
subst 6163 132 198 2137 6246
mp 6150 6162 6247
mp 6148 2137 6248
intro 6249
gen 6250
mp 6145 6147 6251
intro 6252
dne 6253
mp 1470 6142 6254
intro 6255
mp 1108 2137 6256
intro 6257
gen 6258
mp 1580 2137 6259
intro 6260
dne 6261
intro 6262
intro 6263
gen 6264
gen 6265
gen 6266
mp 1586 6141 6267
intro 6268
spec 5592 1 5593
= 721 117
imp 6271 89
all 6272
imp 6273 89
= 2092 993
imp 6275 89
all 6276
imp 6277 89
+ 998 245
= 17 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6278 6284
imp 6285 89
imp 6286 89
imp 1721 6287
imp 6288 89
imp 6289 89
imp 377 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
* 382 117
s 6299
+ 6300 1
= 6301 993
imp 6302 89
all 6303
imp 6304 89
+ 998 6299
= 17 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 6305 6311
imp 6312 89
imp 6313 89
imp 1721 6314
imp 6315 89
imp 6316 89
imp 377 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
* 469 132
s 6326
+ 6327 1
= 6328 2368
imp 6329 89
all 6330
imp 6331 89
+ 2373 6326
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6332 6338
imp 6339 89
imp 6340 89
imp 2366 6341
imp 6342 89
imp 6343 89
imp 377 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
= 896 1
imp 2393 6353
imp 6352 6354
= 244 2530
imp 6356 89
all 6357
imp 6358 89
+ 2535 132
= 17 6360
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6359 6365
imp 6366 89
imp 6367 89
imp 2528 6368
imp 6369 89
imp 6370 89
imp 377 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 2555 109
imp 6379 6380
all 6381
spec 3478 132 3479
spec 6382 1104 6383
spec 6355 17 6384
= 6328 2094
imp 6386 89
all 6387
imp 6388 89
+ 2099 6326
= 17 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6389 6395
imp 6396 89
imp 6397 89
imp 3485 6398
imp 6399 89
imp 6400 89
imp 377 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
+ 1702 469
= 174 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 2006
all 6415
all 6416
* 469 117
s 6418
+ 6419 1
+ 662 245
s 6421
* 6422 5
s 6423
= 6420 6424
imp 6425 89
all 6426
imp 6427 89
* 1 6424
+ 6429 6418
= 17 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
imp 6437 89
imp 6417 6438
imp 6439 89
imp 6440 89
imp 377 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 3962 6449
+ 1990 382
= 174 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 2525
all 6456
all 6457
* 521 117
s 6459
+ 6460 1
+ 791 132
s 6462
* 6463 5
s 6464
= 6461 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 6459
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
imp 6478 89
imp 6458 6479
imp 6480 89
imp 6481 89
imp 377 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 5931 6490
all 6491
= 1948 2368
imp 6493 89
all 6494
imp 6495 89
+ 2373 382
= 17 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6496 6502
imp 6503 89
imp 6504 89
imp 2459 6505
imp 6506 89
imp 6507 89
imp 377 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 599 2698
all 6517
all 6518
imp 6519 617
imp 6520 89
imp 6521 89
imp 377 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
+ 2509 382
= 174 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 2698
all 6536
all 6537
+ 1702 132
s 6539
* 6540 5
s 6541
= 1507 6542
imp 6543 89
all 6544
imp 6545 89
* 1 6542
+ 6547 1505
= 17 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6546 6553
imp 6554 89
imp 6555 89
imp 6538 6556
imp 6557 89
imp 6558 89
imp 377 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6530 6567
all 6568
all 6569
imp 3409 6570
imp 599 2849
all 6572
all 6573
imp 6574 617
imp 6575 89
imp 6576 89
imp 377 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 1501 2849
all 6586
all 6587
imp 6588 1525
imp 6589 89
imp 6590 89
imp 377 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6585 6599
all 6600
all 6601
imp 5931 6602
all 6603
spec 1542 382 2137
spec 6604 245 6605
spec 6571 117 6606
mp 6516 6607 2137
spec 6492 5 6608
spec 6450 1 6609
mp 5571 6610 2137
subst 6409 1256 132 2137 6611
mp 6325 6385 6612
mp 6298 6613 2137
= 1104 1104
= 721 896
imp 6616 89
spec 6617 1 2137
refl 1104
law 6619
mp 6615 6618 6620
intro 6621
subst 1030 1104 17 6614 6622
mp 6274 2137 6623
intro 6624
gen 6625
mp 5573 6270 6626
intro 6627
dne 6628
mp 1108 2137 6629
intro 6630
gen 6631
mp 136 2137 6632
intro 6633
dne 6634
intro 6635
intro 6636
intro 6637
gen 6638
gen 6639
gen 6640
gen 6641
gen 6642
mp 1575 6269 6643
intro 6644
imp 468 678
all 6646
all 6647
imp 6648 505
imp 6649 89
imp 6650 89
imp 377 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
+ 521 464
= 174 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 678
all 6665
all 6666
+ 382 243
s 6668
* 6669 5
s 6670
= 1507 6671
imp 6672 89
all 6673
imp 6674 89
* 1 6671
+ 6676 1505
= 17 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
imp 6684 89
imp 6667 6685
imp 6686 89
imp 6687 89
imp 377 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6659 6696
all 6697
imp 1538 6698
all 6699
imp 381 537
all 6701
all 6702
imp 6703 419
imp 6704 89
imp 6705 89
imp 377 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
+ 469 0
= 174 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 537
all 6720
all 6721
s 886
+ 6723 1
+ 245 0
s 6725
* 6726 5
s 6727
= 6724 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 886
= 17 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
imp 6741 89
imp 6722 6742
imp 6743 89
imp 6744 89
imp 377 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6714 6753
all 6754
ind 1538
+ 521 0
= 174 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 678
all 6762
all 6763
+ 382 0
s 6765
* 6766 5
s 6767
= 406 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 117
= 17 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
imp 6781 89
imp 6764 6782
imp 6783 89
imp 6784 89
imp 377 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
= 1 69
= 70 17
imp 381 678
all 6796
all 6797
imp 6798 419
imp 6799 89
imp 6800 89
imp 377 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 431
spec 433 117 2137
spec 6810 1 6811
mp 6714 6812 2137
subst 2142 1 51 6813 4336
spec 53 5 2137
subst 6795 51 1 6814 6815
refl 59
law 6817
subst 6794 59 5 6816 6818
imp 1284 678
all 6820
all 6821
imp 6822 2108
imp 6823 89
imp 6824 89
imp 377 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
+ 17 0
+ 117 0
= 1 6835
add0 17
law 6837
refl 6834
law 6839
subst 6836 6834 17 6838 6840
subst 6833 17 6834 6841 2137
subst 6793 5 59 6819 6842
intro 6843
gen 6844
mp 6755 6756 6845
= 5 6171
imp 6847 89
imp 1600 6848
imp 6849 89
imp 6850 89
all 6851
= 174 991
imp 6853 89
all 6854
imp 6855 89
imp 6856 807
all 6857
all 6858
s 246
* 6860 5
s 6861
= 406 6862
imp 6863 89
all 6864
imp 6865 89
* 1 6862
+ 6867 117
= 17 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6866 6873
imp 6874 89
imp 6875 89
imp 6859 6876
imp 6877 89
imp 6878 89
imp 377 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
* 1 382
= 5 6888
imp 6889 89
imp 3202 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6887 6895
imp 468 1718
all 6897
all 6898
imp 6899 505
imp 6900 89
imp 6901 89
imp 377 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
* 1 469
= 5 6911
imp 6912 89
imp 3962 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6910 6918
all 6919
spec 578 132 2137
spec 6920 5 6921
spec 6896 1 6922
mp 6659 6923 2137
+ 662 991
= 174 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 807
all 6930
all 6931
* 382 132
s 6933
+ 6934 1
+ 469 246
s 6936
* 6937 5
s 6938
= 6935 6939
imp 6940 89
all 6941
imp 6942 89
* 1 6939
+ 6944 6933
= 17 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6943 6950
imp 6951 89
imp 6952 89
imp 6932 6953
imp 6954 89
imp 6955 89
imp 377 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
+ 791 2306
= 174 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 1718
all 6970
all 6971
s 6660
* 6973 5
s 6974
= 406 6975
imp 6976 89
all 6977
imp 6978 89
* 1 6975
+ 6980 117
= 17 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6979 6986
imp 6987 89
imp 6988 89
imp 6972 6989
imp 6990 89
imp 6991 89
imp 377 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
* 1104 245
* 896 382
= 7002 1
* 117 6171
* 132 383
= 7005 721
subst 1809 5 6171 2137 3296
refl 7004
law 7008
subst 7006 6171 5 7007 7009
* 1 1434
= 1 7005
= 7005 1
* 568 245
* 6183 1
* 5 721
= 7015 7016
spec 86 1 2137
spec 85 117 7018
spec 7017 245 7019
= 7002 6888
spec 6202 1 6203
refl 7001
law 7023
subst 7021 1104 568 7022 7024
= 1 7002
* 896 1
* 132 59
= 7027 7028
spec 6215 1 6216
spec 7029 245 7030
subst 7026 7001 7004 7031 7024
subst 7013 7001 7014 7025 7032
subst 7013 7014 7011 7020 7033
subst 7012 7004 7011 7034 7009
subst 7003 7014 7011 7020 7025
subst 7003 7011 7004 7035 7036
subst 7003 7004 153 7010 7037
imp 1284 1718
all 7039
all 7040
* 6326 662
s 7042
+ 7043 1
= 7044 2094
imp 7045 89
all 7046
imp 7047 89
+ 2099 7042
= 17 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7048 7054
imp 7055 89
imp 7056 89
imp 7041 7057
imp 7058 89
imp 7059 89
imp 377 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
s 138
+ 132 173
+ 245 117
s 7071
= 7072 1
+ 17 132
+ 51 7074
+ 245 266
= 1 7076
= 7076 1
+ 51 17
+ 132 7079
+ 51 117
+ 245 7081
= 7082 1
+ 51 138
+ 51 7071
= 7085 435
+ 1 245
= 783 7087
spec 15 132 2137
spec 7088 17 7089
refl 7084
law 7091
subst 7086 138 7074 7090 7092
+ 245 435
+ 51 783
= 7094 7095
+ 382 8
+ 5 1695
= 7097 7098
all 7099
spec 34 132 2137
spec 7100 51 7101
spec 7096 17 7102
subst 7083 7084 7075 7093 7103
= 7076 783
= 266 1
+ 17 51
+ 1 117
= 118 7108
spec 15 17 2137
spec 7109 51 7110
+ 117 51
= 1 7112
= 7112 1
s 6834
s 6835
= 7116 198
refl 7115
law 7118
subst 7117 6834 17 6838 7119
addS 17 0
law 7121
subst 7114 7115 173 7120 7122
refl 7107
law 7124
subst 7113 7107 173 7123 7125
subst 7106 7107 7079 7111 7126
refl 7070
law 7128
subst 7105 173 7079 7127 7129
subst 7078 7080 7075 7104 7130
subst 7077 7070 7075 7131 7129
+ 7074 51
+ 117 245
+ 7134 51
= 7135 1
+ 51 132
+ 17 7137
+ 117 435
+ 51 118
= 7139 7140
+ 132 8
+ 5 133
= 7142 7143
all 7144
spec 34 17 2137
spec 7145 51 7146
spec 7141 132 7147
+ 132 51
+ 17 7149
+ 245 51
+ 117 7151
= 7152 118
spec 7088 51 7089
refl 7150
law 7155
subst 7153 7149 7137 7154 7156
+ 7134 1
+ 117 783
= 7158 7159
+ 132 5
+ 7161 1
= 7162 7142
all 7163
spec 23 17 2137
spec 7164 132 7165
spec 7160 51 7166
subst 7136 7150 7138 7157 7167
subst 7136 7138 7075 7148 7168
s 7074
= 1 7135
+ 7074 0
s 7172
+ 7134 0
s 7174
= 7175 198
add0 7074
law 7177
refl 7173
law 7179
subst 7176 7172 7074 7178 7180
addS 7074 0
law 7182
subst 7136 7173 7170 7181 7183
refl 7133
law 7185
subst 7171 7133 7170 7184 7186
= 7072 198
refl 7069
law 7189
subst 7188 138 7074 7090 7190
subst 7073 7170 7133 7187 7191
subst 7073 7133 7075 7169 7192
subst 7073 7075 7070 7132 7193
+ 662 469
= 174 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 807
all 7200
all 7201
+ 469 245
s 7203
* 7204 5
s 7205
= 6301 7206
imp 7207 89
all 7208
imp 7209 89
* 1 7206
+ 7211 6299
= 17 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7210 7217
imp 7218 89
imp 7219 89
imp 7202 7220
imp 7221 89
imp 7222 89
imp 377 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
+ 791 521
= 174 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 1718
all 7237
all 7238
s 1497
* 7240 5
s 7241
= 406 7242
imp 7243 89
all 7244
imp 7245 89
* 1 7242
+ 7247 117
= 17 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7246 7253
imp 7254 89
imp 7255 89
imp 7239 7256
imp 7257 89
imp 7258 89
imp 377 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
s 7232
= 174 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 1718
all 7273
all 7274
* 117 662
s 7276
+ 7277 1
s 7240
* 7279 5
s 7280
= 7278 7281
imp 7282 89
all 7283
imp 7284 89
* 1 7281
+ 7286 7276
= 17 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7285 7292
imp 7293 89
imp 7294 89
imp 7275 7295
imp 7296 89
imp 7297 89
imp 377 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7267 7306
imp 468 2006
all 7308
all 7309
= 5892 491
imp 7311 89
all 7312
imp 7313 89
+ 496 5890
= 17 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7314 7320
imp 7321 89
imp 7322 89
imp 7310 7323
imp 7324 89
imp 7325 89
imp 377 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 3258 7334
all 7335
spec 1463 245 2137
spec 7336 138 7337
spec 7307 1104 7338
= 6420 7242
imp 7340 89
all 7341
imp 7342 89
+ 7247 6418
= 17 7344
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 7343 7349
imp 7350 89
imp 7351 89
imp 7239 7352
imp 7353 89
imp 7354 89
imp 377 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 3202 7363
spec 7364 1 2137
mp 1600 7365 2137
mp 7231 7339 7366
subst 7068 7069 7070 7194 7367
subst 7000 7001 153 7038 7368
intro 7369
mp 6847 2137 2137
intro 7371
intro 7372
mp 6849 2137 7373
intro 7374
dne 7375
mp 6847 7370 7376
intro 7377
mp 1600 2137 2137
intro 7379
intro 7380
mp 6849 2137 7381
intro 7382
dne 7383
mp 1600 7378 7384
intro 7385
mp 6850 7386 2137
mp 6964 2137 7387
intro 7388
gen 7389
mp 6852 6924 7390
intro 7391
dne 7392
intro 7393
gen 7394
intro 7395
gen 7396
mp 6700 6846 7397
intro 7398
gen 7399
gen 7400
gen 7401
mp 1543 6645 7402
intro 7403
= 835 117
imp 7405 89
all 7406
imp 7407 89
= 7028 17
spec 7406 59 2137
* 245 69
= 7411 1
* 6223 5
= 7413 1
= 7413 64
refl 7027
law 7416
subst 7415 896 117 2137 7417
subst 7414 1104 17 2137 7418
= 1 7413
* 6223 1
* 245 70
= 7421 7422
* 382 5
* 7424 1
* 382 59
= 7425 7426
all 7427
spec 86 132 2137
spec 7428 5 7429
spec 7423 1 7430
subst 7420 7027 7028 7431 7417
subst 7412 7027 17 7419 7432
mp 7409 7410 7433
intro 7434
mp 7408 2137 7435
intro 7436
gen 7437
mp 1107 2137 7438
intro 7439
dne 7440
mp 6007 2137 7441
intro 7442
gen 7443
mp 1107 2137 7444
intro 7445
dne 7446
intro 7447
intro 7448
gen 7449
gen 7450
gen 7451
mp 1482 7404 7452
intro 7453
imp 516 89
all 7455
imp 7456 89
imp 1467 7457
all 7458
imp 430 89
all 7460
imp 7461 89
ind 1467
spec 7460 51 2137
spec 1102 1 2137
mp 1102 7464 7465
intro 7466
mp 7462 7463 7467
imp 6856 537
all 7469
all 7470
imp 7471 6876
imp 7472 89
imp 7473 89
imp 377 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
spec 7483 822 2137
* 117 382
s 7487
+ 7488 1
= 7489 6862
imp 7490 89
all 7491
imp 7492 89
+ 6867 7487
= 17 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7493 7499
imp 7500 89
imp 7501 89
imp 7471 7502
imp 7503 89
imp 7504 89
imp 377 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 567 7513
* 117 469
s 7515
+ 7516 1
= 7517 491
imp 7518 89
all 7519
imp 7520 89
+ 496 7515
= 17 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7521 7527
imp 7528 89
imp 7529 89
imp 6648 7530
imp 7531 89
imp 7532 89
imp 377 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 1496 7541
all 7542
spec 1463 17 2137
spec 7543 5 7544
spec 7514 1 7545
mp 628 7546 2137
mp 1460 7486 7547
intro 7548
mp 7485 2137 7549
intro 7550
gen 7551
mp 1466 2137 7552
intro 7553
dne 7554
intro 7555
gen 7556
mp 7459 7468 7557
gen 7558
mp 1469 7454 7559
intro 7560
* 132 382
s 7562
+ 7563 1
= 7564 6862
imp 7565 89
all 7566
imp 7567 89
+ 6867 7562
= 17 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7568 7574
imp 7575 89
imp 7576 89
imp 7471 7577
imp 7578 89
imp 7579 89
imp 377 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 5676 678
all 7589
all 7590
* 245 469
s 7592
+ 7593 1
= 7594 5684
imp 7595 89
all 7596
imp 7597 89
+ 5689 7592
= 17 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7598 7604
imp 7605 89
imp 7606 89
imp 7591 7607
imp 7608 89
imp 7609 89
imp 377 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
= 7 1181
imp 7619 89
all 7620
imp 7621 89
* 1 1181
+ 7623 5
= 382 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7622 7629
imp 7630 89
imp 7631 312
imp 5676 7632
all 7633
all 7634
imp 7635 89
imp 7606 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
= 406 5730
imp 7644 89
all 7645
imp 7646 89
+ 5735 117
= 17 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
imp 1299 312
imp 5721 7656
all 7657
all 7658
imp 7659 89
imp 7655 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
= 662 1369
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 1367 7673
imp 7674 89
imp 7675 312
imp 599 7676
all 7677
all 7678
imp 7679 89
imp 616 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
all 7688
all 7689
spec 1392 5 2137
spec 7690 1 7691
spec 1390 266 7692
spec 7668 6167 7693
imp 5721 807
all 7695
all 7696
* 382 521
s 7698
+ 7699 1
= 7700 5730
imp 7701 89
all 7702
imp 7703 89
+ 5735 7698
= 17 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7704 7710
imp 7711 89
imp 7712 89
imp 7697 7713
imp 7714 89
imp 7715 89
imp 377 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 5766 1718
all 7725
all 7726
* 469 662
s 7728
+ 7729 1
= 7730 5772
imp 7731 89
all 7732
imp 7733 89
+ 5777 7728
= 17 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7734 7740
imp 7741 89
imp 7742 89
imp 7727 7743
imp 7744 89
imp 7745 89
imp 377 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
= 117 370
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 368 7759
imp 7760 89
= 245 305
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 303 7766
imp 7767 89
= 245 799
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 798 7773
imp 7774 89
imp 7768 7775
imp 5721 7776
all 7777
all 7778
= 117 7705
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7704 7784
imp 7785 89
imp 7786 89
imp 7779 7787
imp 7788 89
imp 7789 89
imp 7761 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
spec 7752 5 2137
spec 7793 1 2137
s 3320
= 362 7798
imp 7799 89
all 7800
imp 7801 89
* 1 7798
+ 7803 51
= 132 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7802 7809
imp 7810 89
= 435 464
imp 7812 89
all 7813
imp 7814 89
= 435 991
imp 7816 89
all 7817
imp 7818 89
* 51 132
s 7820
= 7 7821
imp 7822 89
all 7823
imp 7824 89
* 1 7821
+ 7826 5
= 245 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7825 7832
imp 7833 89
s 3317
= 7 7835
imp 7836 89
all 7837
imp 7838 89
* 1 7835
+ 7840 5
= 117 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7839 7846
imp 7847 89
imp 7834 7848
imp 7819 7849
spec 7634 0 2137
spec 7850 51 7851
spec 439 245 2137
mp 7815 7852 7853
mp 7811 7854 2137
mp 377 2137 7855
= 5 469
imp 7857 89
* 386 245
s 7859
= 665 7860
imp 7861 89
all 7862
imp 7863 89
* 1 7860
+ 7865 663
= 382 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7864 7871
imp 7872 89
+ 386 1
= 7874 2306
imp 7875 89
all 7876
imp 7877 89
s 266
+ 7879 1
= 7880 2332
imp 7881 89
all 7882
imp 7883 89
* 7879 382
s 7885
= 7 7886
imp 7887 89
all 7888
imp 7889 89
* 1 7886
+ 7891 5
= 469 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7890 7897
imp 7898 89
* 7879 132
s 7900
= 7 7901
imp 7902 89
all 7903
imp 7904 89
* 1 7901
+ 7906 5
= 245 7907
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 7905 7912
imp 7913 89
imp 7899 7914
imp 7884 7915
* 1 521
imp 1376 7631
imp 5766 7918
all 7919
spec 7920 6 2137
spec 7916 7917 7921
= 406 5
imp 7923 89
all 7924
imp 7925 89
= 7880 6
imp 7927 89
all 7928
imp 7929 89
imp 7926 7930
spec 180 6 2137
spec 7931 469 7932
mp 661 7933 2137
mp 7878 7922 7934
= 406 662
imp 7936 89
all 7937
imp 7938 89
* 266 382
s 7940
= 7 7941
imp 7942 89
all 7943
imp 7944 89
* 1 7941
+ 7946 5
= 469 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7945 7952
imp 7953 89
= 794 7886
imp 7955 89
all 7956
imp 7957 89
+ 7891 792
= 469 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7958 7964
imp 7965 89
imp 7954 7966
imp 7939 7967
* 386 469
s 7969
= 1705 7970
imp 7971 89
all 7972
imp 7973 89
* 1 7970
+ 7975 1703
= 521 7976
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 7974 7981
imp 7982 89
imp 1376 7983
imp 2363 7984
all 7985
spec 7986 5 2137
spec 7968 1 7987
mp 661 7988 2137
all 7920
imp 5809 1409
all 7991
all 7992
= 406 2332
imp 7994 89
all 7995
imp 7996 89
imp 353 7954
imp 7997 7998
imp 7993 7999
s 1990
= 174 8001
imp 8002 89
all 8003
imp 8004 89
* 173 662
s 8006
= 7 8007
imp 8008 89
all 8009
imp 8010 89
* 1 8007
+ 8012 5
= 791 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8011 8018
imp 8019 89
imp 8020 1376
imp 8005 8021
all 8022
all 8023
imp 7631 1376
imp 5766 8025
imp 8024 8026
all 8027
* 173 791
s 8029
= 7 8030
imp 8031 89
all 8032
imp 8033 89
* 1 8030
+ 8035 5
= 1702 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8034 8041
imp 8042 89
imp 8043 1408
imp 1284 8044
all 8045
all 8046
imp 1299 1408
imp 1416 8048
imp 8047 8049
all 8050
all 8051
* 173 1702
s 8053
= 7 8054
imp 8055 89
all 8056
imp 8057 89
* 1 8054
+ 8059 5
= 1990 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8058 8065
imp 8066 89
= 791 1292
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 1290 8072
imp 8073 89
imp 8067 8074
imp 1284 8075
all 8076
all 8077
= 521 1340
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 1338 8083
imp 8084 89
imp 8085 8020
imp 1416 8086
imp 8078 8087
all 8088
all 8089
all 8090
* 173 1990
s 8092
= 7 8093
imp 8094 89
all 8095
imp 8096 89
* 1 8093
+ 8098 5
= 2509 8099
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 8097 8104
imp 8105 89
imp 8106 1299
imp 1284 8107
all 8108
all 8109
imp 1423 8043
imp 1416 8111
imp 8110 8112
all 8113
all 8114
all 8115
all 8116
= 2682 1401
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 1399 8122
imp 8123 89
imp 8124 1299
imp 1284 8125
all 8126
all 8127
= 1990 1292
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 1290 8133
imp 8134 89
imp 1423 8135
imp 1416 8136
imp 8128 8137
all 8138
all 8139
all 8140
all 8141
all 8142
spec 1432 245 2137
spec 8143 132 8144
spec 8117 117 8145
spec 8091 17 8146
spec 8052 991 8147
spec 8028 5 8148
spec 8000 1 8149
mp 7990 8150 2137
mp 5676 8151 2137
mp 312 8152 2137
mp 7631 7989 8153
mp 7873 7935 8154
intro 8155
= 25 521
imp 8157 89
all 8158
imp 8159 89
imp 904 7926
imp 126 8161
spec 215 5 2137
spec 8162 469 8163
= 406 6
imp 8165 89
all 8166
imp 8167 89
imp 8168 126
spec 1118 5 2137
spec 8169 469 8170
mp 5676 8171 2137
mp 8160 8164 8172
mp 7858 8173 2137
mp 661 8156 8174
mp 677 2137 8175
intro 8176
* 17 791
s 8178
+ 8179 1
s 6
* 8181 132
s 8182
= 8180 8183
imp 8184 89
all 8185
imp 8186 89
* 1 8183
+ 8188 8178
= 245 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8187 8194
imp 8195 89
subst 1809 5 469 2137 3296
* 5813 132
s 8198
= 794 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 792
= 245 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
* 2306 117
s 8213
= 7 8214
imp 8215 89
all 8216
imp 8217 89
* 1 8214
+ 8219 5
= 132 8220
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 8218 8225
imp 8226 89
= 3326 8214
imp 8228 89
all 8229
imp 8230 89
+ 8219 469
= 132 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8231 8237
imp 8238 89
* 2332 132
s 8240
= 2307 8241
imp 8242 89
all 8243
imp 8244 89
* 1 8241
+ 8246 521
= 245 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8245 8252
imp 8253 89
= 7 8241
imp 8255 89
all 8256
imp 8257 89
+ 8246 5
= 245 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
= 469 1
imp 8266 8267
imp 8254 8268
* 2460 245
s 8270
= 174 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 17
= 382 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
= 7 8271
imp 8285 89
all 8286
imp 8287 89
+ 8276 5
= 382 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8288 8294
imp 8295 89
imp 8296 109
imp 8284 8297
all 8298
= 174 7941
imp 8300 89
all 8301
imp 8302 89
+ 7946 17
= 469 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8303 8309
imp 8310 89
imp 7954 109
imp 8311 8312
all 8313
all 8314
= 521 334
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 332 8320
imp 8321 89
= 521 346
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 345 8327
imp 8328 89
imp 8329 109
imp 8322 8330
all 8331
all 8332
all 8333
spec 359 117 2137
spec 8334 17 8335
spec 8315 469 8336
spec 8299 382 8337
spec 8269 1 8338
* 2306 245
s 8340
= 3326 8341
imp 8342 89
all 8343
imp 8344 89
* 1 8341
+ 8346 469
= 382 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
= 2307 2306
imp 8355 89
all 8356
imp 8357 89
= 2333 2332
imp 8359 89
all 8360
imp 8361 89
* 2332 382
s 8363
= 7 8364
imp 8365 89
all 8366
imp 8367 89
* 1 8364
+ 8369 5
= 469 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8368 8375
imp 8376 89
imp 8377 8266
imp 8362 8378
spec 7920 469 2137
spec 8379 382 8380
spec 97 991 2137
mp 8358 8381 8382
mp 8354 8383 2137
mp 8239 8339 8384
= 174 1221
imp 8386 89
all 8387
imp 8388 89
* 1 1221
+ 8390 17
= 245 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8389 8396
imp 8397 89
subst 8398 5 469 2137 2137
mp 8227 8385 8399
subst 8212 382 1 8400 2137
subst 8196 469 5 8197 8401
mp 677 2137 8402
intro 8403
mp 7858 8177 8404
intro 8405
dne 8406
intro 8407
intro 8408
gen 8409
gen 8410
mp 7591 2137 8411
mp 7606 8412 2137
intro 8413
mp 7609 7856 8414
intro 8415
mp 7612 7797 8416
intro 8417
mp 7795 7796 8418
intro 8419
intro 8420
mp 7635 2137 2137
intro 8422
intro 8423
mp 7637 2137 8424
intro 8425
dne 8426
mp 7635 8421 8427
intro 8428
mp 7606 2137 2137
intro 8430
intro 8431
mp 7637 2137 8432
intro 8433
dne 8434
mp 7606 8429 8435
intro 8436
mp 7638 8437 2137
mp 7754 2137 8438
intro 8439
gen 8440
mp 7640 2137 8441
intro 8442
dne 8443
mp 7724 2137 8444
intro 8445
gen 8446
mp 7643 7694 8447
intro 8448
dne 8449
intro 8450
mp 616 2137 2137
intro 8452
intro 8453
mp 618 2137 8454
intro 8455
dne 8456
mp 616 8451 8457
intro 8458
mp 602 2137 2137
intro 8460
intro 8461
mp 618 2137 8462
intro 8463
dne 8464
mp 602 8459 8465
intro 8466
mp 619 2137 2137
intro 8468
intro 8469
mp 621 2137 8470
intro 8471
dne 8472
mp 619 8467 8473
intro 8474
mp 377 2137 2137
intro 8476
intro 8477
mp 621 2137 8478
intro 8479
dne 8480
mp 377 8475 8481
intro 8482
mp 622 8483 2137
mp 7618 2137 8484
intro 8485
gen 8486
mp 624 2137 8487
intro 8488
dne 8489
mp 7588 2137 8490
intro 8491
gen 8492
mp 627 2137 8493
intro 8494
dne 8495
intro 8496
gen 8497
gen 8498
gen 8499
mp 1464 7561 8500
intro 8501
* 266 469
s 8503
= 7 8504
imp 8505 89
all 8506
imp 8507 89
* 1 8504
+ 8509 5
= 521 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8508 8515
imp 8516 89
imp 8517 89
all 8518
imp 1408 89
all 8520
imp 8521 89
= 791 305
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 303 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
all 8532
spec 462 382 2137
spec 8533 245 8534
spec 8522 5 8535
= 174 8504
imp 8537 89
all 8538
imp 8539 89
+ 8509 17
= 521 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8540 8546
imp 8547 89
* 243 521
s 8549
= 7 8550
imp 8551 89
all 8552
imp 8553 89
* 1 8550
+ 8555 5
= 662 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8554 8561
imp 8562 89
= 174 1184
imp 8564 89
all 8565
imp 8566 89
* 1 1184
+ 8568 17
= 382 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8567 8574
imp 8575 89
= 7 1184
imp 8577 89
all 8578
imp 8579 89
+ 8568 5
= 382 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
* 243 382
s 8589
= 174 8590
imp 8591 89
all 8592
imp 8593 89
* 1 8590
+ 8595 17
= 469 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8594 8601
imp 8602 89
= 7 8590
imp 8604 89
all 8605
imp 8606 89
+ 8595 5
= 469 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 8607 8613
imp 8614 89
imp 8615 109
imp 8603 8616
* 246 469
s 8618
= 174 8619
imp 8620 89
all 8621
imp 8622 89
* 1 8619
+ 8624 17
= 521 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8623 8630
imp 8631 89
= 7 8619
imp 8633 89
all 8634
imp 8635 89
+ 8624 5
= 521 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8636 8642
imp 8643 89
imp 8644 109
imp 8632 8645
all 8646
* 266 521
s 8648
= 174 8649
imp 8650 89
all 8651
imp 8652 89
* 1 8649
+ 8654 17
= 662 8655
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8653 8660
imp 8661 89
= 7 8649
imp 8663 89
all 8664
imp 8665 89
+ 8654 5
= 662 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 8666 8672
imp 8673 89
imp 8674 109
imp 8662 8675
all 8676
all 8677
= 791 334
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 332 8683
imp 8684 89
= 791 346
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 345 8690
imp 8691 89
imp 8692 109
imp 8685 8693
all 8694
all 8695
all 8696
spec 359 245 2137
spec 8697 132 8698
spec 8678 17 8699
spec 8647 1 8700
spec 8617 5 8701
= 406 132
imp 8703 89
all 8704
imp 8705 89
= 244 245
imp 8707 89
all 8708
imp 8709 89
imp 8563 8615
imp 8710 8711
imp 599 8021
all 8713
spec 8714 17 2137
spec 8712 1 8715
mp 8706 8716 2137
mp 8517 8717 2137
mp 8588 8702 8718
mp 8576 8719 2137
subst 8563 1 5 8720 2137
mp 8548 2137 8721
intro 8722
gen 8723
mp 8519 8536 8724
intro 8725
dne 8726
intro 8727
intro 8728
intro 8729
gen 8730
gen 8731
gen 8732
gen 8733
gen 8734
gen 8735
gen 8736
mp 1433 8502 8737
intro 8738
imp 1172 1134
imp 587 8740
all 8741
+ 245 17
+ 8743 1
= 8744 5
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8742 8749
imp 8750 89
imp 8751 89
imp 587 8752
imp 8753 89
imp 8754 89
all 8755
+ 382 117
+ 8757 1
= 8758 5
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 1137 8763
imp 8764 89
imp 8765 89
imp 587 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
spec 1147 118 2137
spec 8771 5 8772
imp 1408 312
imp 520 8774
all 8775
all 8776
imp 8777 89
imp 764 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 1376 1347
imp 599 8787
all 8788
all 8789
imp 8790 89
all 8791
imp 4842 1134
imp 587 8793
all 8794
= 1695 5
imp 8796 89
all 8797
imp 8798 89
imp 1408 1347
imp 520 8800
all 8801
all 8802
imp 8803 89
all 8804
imp 8805 89
imp 8799 8806
imp 8795 8807
imp 587 8808
imp 8020 1347
imp 1284 8810
all 8811
all 8812
imp 8813 89
all 8814
imp 8815 89
imp 4948 8816
imp 1137 8817
imp 587 8818
all 8819
= 2497 5
imp 8821 89
all 8822
imp 8823 89
= 1702 1292
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 1290 8829
imp 8830 89
imp 8831 1347
imp 1284 8832
all 8833
all 8834
imp 8835 89
all 8836
imp 8837 89
imp 8824 8838
imp 1137 8839
imp 587 8840
all 8841
all 8842
spec 1360 132 2137
spec 8843 117 8844
spec 8820 17 8845
spec 8809 1 8846
mp 587 8847 2137
mp 8742 8848 2137
= 783 8743
imp 8850 89
all 8851
imp 8852 89
= 1695 8757
imp 8854 89
all 8855
imp 8856 89
imp 8762 8799
imp 8857 8858
imp 113 4948
imp 4912 8860
all 8861
spec 130 132 2137
spec 8862 7161 8863
spec 8859 1 8864
= 7161 7161
spec 8851 5 2137
refl 7161
law 8868
mp 8866 8867 8869
intro 8870
mp 8853 8865 8871
mp 8748 8872 2137
mp 4489 8849 8873
imp 8020 312
imp 661 8875
all 8876
all 8877
imp 8878 89
imp 2429 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
* 246 117
s 8888
= 244 8889
imp 8890 89
all 8891
imp 8892 89
* 1 8889
+ 8894 132
= 5 8895
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 8893 8900
imp 8901 89
= 132 7624
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 7622 8907
imp 8908 89
= 117 7624
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
imp 7622 8914
imp 8915 89
imp 8909 8916
imp 520 8917
all 8918
all 8919
imp 8920 89
imp 8902 8921
imp 8922 89
imp 8923 89
all 8924
imp 4842 1216
imp 587 8926
all 8927
= 8 382
imp 8929 89
all 8930
imp 8931 89
imp 8932 641
imp 587 8933
all 8934
* 464 132
s 8936
= 174 8937
imp 8938 89
all 8939
imp 8940 89
* 1 8937
+ 8942 17
= 5 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
= 245 1292
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 1290 8955
imp 8956 89
imp 8957 1306
imp 661 8958
all 8959
all 8960
imp 8961 89
imp 8950 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 1130 8967
imp 8935 8968
imp 919 8969
imp 1130 973
imp 587 8971
all 8972
= 5 8569
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8567 8978
imp 8979 89
= 382 1369
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 1367 8985
imp 8986 89
= 117 1369
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 1367 8992
imp 8993 89
imp 8987 8994
imp 1284 8995
all 8996
all 8997
imp 8998 89
imp 8980 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 1172 9004
imp 8973 9005
imp 1168 9006
all 9007
spec 1322 1 2137
spec 1321 5 9009
spec 9008 117 9010
spec 8970 17 9011
mp 583 9012 2137
mp 8928 9013 2137
= 8758 17
imp 9015 89
all 9016
imp 9017 89
= 118 8757
imp 9019 89
all 9020
imp 9021 89
+ 469 132
= 133 9023
imp 9024 89
all 9025
imp 9026 89
+ 9023 1
= 9028 5
imp 9029 89
all 9030
imp 9031 89
imp 9032 1332
imp 9027 9033
spec 4492 8743 4493
spec 9034 5 9035
+ 17 245
= 9037 8743
spec 9020 245 2137
spec 7109 245 7110
mp 9038 9039 9040
intro 9041
mp 9022 9036 9042
mp 9018 9043 2137
mp 122 9014 9044
imp 8043 312
imp 987 9046
all 9047
all 9048
imp 9049 89
imp 1960 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
spec 9056 1 2137
imp 1408 8916
imp 520 9060
all 9061
all 9062
imp 9063 89
imp 8902 9064
imp 9065 89
spec 8882 17 2137
mp 8902 2137 2137
= 406 521
imp 9069 89
all 9070
imp 9071 89
= 245 7947
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 7945 9077
imp 9078 89
= 132 7947
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 7945 9084
imp 9085 89
imp 9079 9086
imp 9072 9087
= 245 1369
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 1367 9093
imp 9094 89
imp 8987 9095
imp 987 9096
all 9097
spec 9098 5 2137
spec 9088 1 9099
mp 520 9100 2137
* 266 662
s 9102
= 7 9103
imp 9104 89
all 9105
imp 9106 89
* 1 9103
+ 9108 5
= 791 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9107 9114
imp 9115 89
imp 9116 9079
imp 9072 9117
imp 8043 8987
imp 987 9119
all 9120
spec 9121 5 2137
spec 9118 1 9122
mp 520 9123 2137
mp 1408 9124 2137
mp 8909 9101 9125
intro 9126
intro 9127
gen 9128
gen 9129
mp 9063 9068 9130
intro 9131
mp 9066 9067 9132
intro 9133
mp 8884 9059 9134
intro 9135
intro 9136
mp 8920 2137 2137
intro 9138
intro 9139
mp 8922 2137 9140
intro 9141
dne 9142
mp 8920 9137 9143
intro 9144
intro 9068
intro 9146
mp 8922 2137 9147
intro 9148
dne 9149
mp 8902 9145 9150
intro 9151
mp 8923 9152 2137
mp 9058 2137 9153
intro 9154
gen 9155
mp 8925 9045 9156
intro 9157
dne 9158
mp 8887 2137 9159
intro 9160
gen 9161
mp 8792 8874 9162
intro 9163
dne 9164
intro 9165
mp 8748 2137 2137
intro 9167
intro 9168
mp 8750 2137 9169
intro 9170
dne 9171
mp 8748 9166 9172
intro 9173
mp 8742 2137 2137
intro 9175
intro 9176
mp 8750 2137 9177
intro 9178
dne 9179
mp 8742 9174 9180
intro 9181
mp 8751 2137 2137
intro 9183
intro 9184
mp 8753 2137 9185
intro 9186
dne 9187
mp 8751 9182 9188
intro 9189
mp 8753 2137 3067
intro 9191
dne 9192
mp 587 9190 9193
intro 9194
mp 8754 9195 2137
mp 8786 2137 9196
intro 9197
gen 9198
mp 8756 8773 9199
intro 9200
dne 9201
gen 9202
gen 9203
gen 9204
gen 9205
mp 1393 8739 9206
intro 9207
= 174 132
imp 9209 89
all 9210
imp 9211 89
imp 1376 8916
imp 9212 9213
all 9214
all 9215
imp 9216 89
all 9217
imp 9218 89
imp 1130 9219
all 9220
= 25 17
imp 9222 89
all 9223
imp 9224 89
spec 9220 5 2137
spec 97 5 2137
mp 9225 9226 9227
intro 9228
= 174 243
imp 9230 89
all 9231
imp 9232 89
imp 9233 9213
all 9234
all 9235
imp 9236 89
all 9237
imp 9238 89
imp 959 9239
imp 9220 9240
all 9241
= 2 17
imp 9243 89
all 9244
imp 9245 89
imp 381 1348
all 9247
all 9248
imp 9249 89
all 9250
imp 9251 89
imp 9246 9252
ind 9220
= 0 305
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 303 9259
imp 9260 89
imp 7631 9261
imp 381 9262
all 9263
all 9264
spec 9250 0 2137
= 174 17
imp 9267 89
all 9268
imp 9269 89
spec 186 5 2137
= 406 0
imp 9272 89
all 9273
imp 9274 89
imp 102 7926
imp 9275 9276
= 244 17
imp 9278 89
all 9279
imp 9280 89
= 244 5
imp 9282 89
all 9283
imp 9284 89
imp 113 9285
imp 9281 9286
all 9287
spec 130 6 2137
spec 9288 0 9289
spec 9277 5 9290
mp 381 9291 2137
spec 102 5 2137
mp 9246 9292 9293
mp 9270 9271 9294
intro 9295
dne 9296
intro 9297
intro 9298
gen 9299
gen 9300
mp 9265 9266 9301
intro 9302
intro 9303
mp 9253 9254 9304
= 174 246
imp 9306 89
all 9307
imp 9308 89
imp 1408 1306
imp 9309 9310
all 9311
all 9312
imp 9313 89
all 9314
imp 9315 89
imp 7954 89
all 9317
imp 1376 89
all 9319
imp 9320 89
= 662 305
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 303 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
all 9331
spec 462 245 2137
spec 9332 132 9333
spec 9321 5 9334
imp 8020 8994
imp 468 9336
all 9337
all 9338
imp 9339 89
all 9340
imp 9341 89
* 243 245
s 9343
= 174 9344
imp 9345 89
all 9346
imp 9347 89
* 1 9344
+ 9349 17
= 5 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9348 9355
imp 9356 89
imp 9095 8994
imp 599 9358
all 9359
all 9360
imp 9361 89
imp 9357 9362
imp 9363 89
imp 9364 89
all 9365
= 435 245
imp 9367 89
all 9368
imp 9369 89
imp 4842 2252
imp 587 9371
all 9372
* 246 382
s 9374
= 174 9375
imp 9376 89
all 9377
imp 9378 89
* 1 9375
+ 9380 17
= 5 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9379 9386
imp 9387 89
= 382 1401
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 1399 9393
imp 9394 89
= 117 1401
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 1399 9400
imp 9401 89
imp 9395 9402
imp 520 9403
all 9404
all 9405
imp 9406 89
imp 9388 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 4842 9412
imp 9373 9413
imp 9370 9414
= 435 382
imp 9416 89
all 9417
imp 9418 89
imp 1130 1976
imp 587 9420
all 9421
= 5 8541
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 8540 9427
imp 9428 89
= 469 8013
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 8011 9434
imp 9435 89
= 117 8013
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 8011 9441
imp 9442 89
imp 9436 9443
imp 1284 9444
all 9445
all 9446
imp 9447 89
imp 9429 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 8932 9453
imp 9422 9454
imp 9419 9455
all 9456
= 521 1292
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 1290 9462
imp 9463 89
imp 9464 1306
imp 1284 9465
all 9466
all 9467
imp 9468 89
imp 1280 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 1130 9474
imp 1273 9475
imp 919 9476
all 9477
all 9478
spec 1322 5 2137
spec 9479 117 9480
spec 9457 17 9481
spec 9415 1 9482
mp 1168 9483 2137
= 8 469
imp 9485 89
all 9486
imp 9487 89
imp 9488 2252
imp 587 9489
spec 9490 1 2137
mp 587 9491 2137
= 133 382
imp 9493 89
all 9494
imp 9495 89
= 25 245
imp 9497 89
all 9498
imp 9499 89
imp 4489 113
imp 9500 9501
spec 130 1 2137
spec 129 117 9503
spec 9502 245 9504
mp 1172 9505 2137
mp 9496 9506 2137
mp 8932 9492 9507
intro 9508
intro 9509
gen 9510
mp 1175 9484 9511
= 1984 132
imp 9513 89
all 9514
imp 9515 89
imp 8824 113
imp 8160 9517
spec 129 382 9503
spec 9518 117 9519
* 243 469
s 9521
= 7 9522
imp 9523 89
all 9524
imp 9525 89
* 1 9522
+ 9527 5
= 521 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 9526 9533
imp 9534 89
= 8 521
imp 9536 89
all 9537
imp 9538 89
imp 9535 9539
= 8 662
imp 9541 89
all 9542
imp 9543 89
imp 1408 9544
all 9545
= 8 791
imp 9547 89
all 9548
imp 9549 89
imp 8529 9550
all 9551
all 9552
spec 1327 382 2137
spec 9553 245 9554
spec 9546 17 9555
spec 9540 1 9556
mp 7954 9557 2137
mp 9488 9520 9558
mp 9516 9559 2137
mp 1172 9512 9560
imp 8043 9402
imp 6856 9562
all 9563
all 9564
imp 9565 89
all 9566
imp 9567 89
spec 9566 1 2137
= 5 245
imp 9570 89
= 406 469
imp 9572 89
all 9573
imp 9574 89
= 382 8667
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 8666 9580
imp 9581 89
= 132 8667
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 8666 9587
imp 9588 89
imp 9582 9589
imp 9575 9590
= 245 8013
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
imp 8011 9596
imp 9597 89
imp 9436 9598
imp 661 9599
all 9600
spec 9601 5 2137
spec 9591 1 9602
mp 599 9603 2137
* 266 791
s 9605
= 7 9606
imp 9607 89
all 9608
imp 9609 89
* 1 9606
+ 9611 5
= 1702 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9610 9617
imp 9618 89
imp 9619 9582
imp 9575 9620
imp 8067 9436
imp 661 9622
all 9623
spec 9624 5 2137
spec 9621 1 9625
mp 599 9626 2137
mp 8020 9627 2137
mp 9095 9604 9628
intro 9629
= 25 382
imp 9631 89
all 9632
imp 9633 89
spec 8162 245 8163
spec 8169 245 8170
mp 468 9636 2137
mp 9634 9635 9637
mp 9571 9638 2137
mp 599 9630 9639
mp 8994 2137 9640
intro 9641
* 6 521
s 9643
= 174 9644
imp 9645 89
all 9646
imp 9647 89
* 1 9644
+ 9649 17
= 132 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9648 9655
imp 9656 89
subst 1809 5 245 2137 3296
* 464 662
s 9659
= 7 9660
imp 9661 89
all 9662
imp 9663 89
* 1 9660
+ 9665 5
= 791 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9664 9671
imp 9672 89
* 991 521
s 9674
= 7 9675
imp 9676 89
all 9677
imp 9678 89
* 1 9675
+ 9680 5
= 132 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9679 9686
imp 9687 89
= 244 9660
imp 9689 89
all 9690
imp 9691 89
+ 9665 132
= 791 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9692 9698
imp 9699 89
* 991 791
s 9701
= 2092 9702
imp 9703 89
all 9704
imp 9705 89
* 1 9702
+ 9707 245
= 1702 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
= 7 9702
imp 9716 89
all 9717
imp 9718 89
+ 9707 5
= 1702 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9719 9725
imp 9726 89
imp 9727 4843
imp 9715 9728
* 2306 1702
s 9730
= 174 9731
imp 9732 89
all 9733
imp 9734 89
* 1 9731
+ 9736 17
= 1990 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9735 9742
imp 9743 89
= 7 9731
imp 9745 89
all 9746
imp 9747 89
+ 9736 5
= 1990 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
imp 9756 109
imp 9744 9757
all 9758
* 266 1990
s 9760
= 174 9761
imp 9762 89
all 9763
imp 9764 89
* 1 9761
+ 9766 17
= 2509 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9765 9772
imp 9773 89
= 7 9761
imp 9775 89
all 9776
imp 9777 89
+ 9766 5
= 2509 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
imp 9786 109
imp 9774 9787
all 9788
all 9789
= 2682 334
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 332 9795
imp 9796 89
= 2682 346
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 345 9802
imp 9803 89
imp 9804 109
imp 9797 9805
all 9806
all 9807
all 9808
spec 359 662 2137
spec 9809 521 9810
spec 9790 245 9811
spec 9759 117 9812
spec 9729 1 9813
mp 9700 9814 2137
mp 9673 9815 2137
subst 9688 117 1 9816 2137
intro 9817
* 6 791
s 9819
= 174 9820
imp 9821 89
all 9822
imp 9823 89
* 1 9820
+ 9825 17
= 1702 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9824 9831
imp 9832 89
refl 245
law 9834
subst 1977 245 5 9658 9835
subst 9833 5 245 9836 2137
mp 9673 9818 9837
subst 9657 245 5 9658 9838
mp 8994 2137 9839
intro 9840
mp 9571 9642 9841
intro 9842
dne 9843
intro 9844
intro 9845
gen 9846
gen 9847
mp 9339 9569 9848
intro 9849
intro 9850
mp 9361 2137 2137
intro 9852
intro 9853
mp 9363 2137 9854
intro 9855
dne 9856
mp 9361 9851 9857
intro 9858
mp 9357 2137 2137
intro 9860
intro 9861
mp 9363 2137 9862
intro 9863
dne 9864
mp 9357 9859 9865
intro 9866
mp 9364 9867 2137
mp 9568 2137 9868
intro 9869
gen 9870
mp 9366 9561 9871
intro 9872
dne 9873
mp 9342 2137 9874
intro 9875
gen 9876
mp 9318 9335 9877
intro 9878
dne 9879
mp 9316 2137 9880
intro 9881
gen 9882
mp 9218 3096 9883
intro 9884
dne 9885
intro 9886
= 25 173
imp 9888 89
all 9889
imp 9890 89
imp 191 113
imp 9891 9892
spec 129 198 9503
spec 9893 17 9894
spec 107 1 2137
mp 107 9895 9896
mp 959 9897 2137
mp 1130 9887 9898
intro 9899
intro 9900
gen 9901
mp 9242 9305 9902
mp 9221 9229 9903
intro 9904
intro 9905
intro 9906
gen 9907
gen 9908
gen 9909
gen 9910
mp 1361 9208 9911
intro 9912
mp 309 2137 2137
intro 9914
intro 9915
mp 311 2137 9916
intro 9917
dne 9918
+ 5 304
= 9920 132
spec 9498 304 2137
* 5 328
+ 17 9923
= 9924 1
refl 132
law 9926
subst 2253 132 305 2137 9927
= 25 42
spec 15 5 2137
spec 9929 304 9930
subst 9925 305 132 9928 9931
mp 9921 9922 9932
intro 9933
mp 9500 2137 9934
intro 9935
gen 9936
mp 308 9919 9937
intro 9938
dne 9939
intro 9940
gen 9941
gen 9942
gen 9943
gen 9944
mp 1328 9913 9945
intro 9946
* 6 245
s 9948
* 9949 1
* 9344 17
s 9951
= 9950 9952
imp 9953 89
all 9954
imp 9955 89
imp 923 9956
all 9957
imp 9958 89
all 9959
imp 209 973
imp 587 9961
all 9962
* 6 382
s 9964
* 9965 1
* 7941 17
s 9967
= 9966 9968
imp 9969 89
all 9970
imp 9971 89
imp 959 9972
all 9973
imp 9974 89
all 9975
imp 9976 89
imp 9963 9977
imp 1168 9978
spec 1236 17 2137
spec 9979 5 9980
mp 919 9981 2137
mp 1273 9982 2137
= 406 9344
imp 9984 89
all 9985
imp 9986 89
+ 9349 117
= 5 9988
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9987 9993
imp 9994 89
imp 1376 8994
imp 599 9996
all 9997
all 9998
imp 9999 89
imp 9995 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
* 328 5
s 10006
* 327 245
+ 10008 17
* 10007 10009
+ 245 10010
= 10011 334
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 332 10016
imp 10017 89
* 9375 117
s 10019
* 9374 469
+ 10021 132
* 10020 10022
+ 469 10023
= 10024 1292
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 1290 10029
imp 10030 89
imp 1299 10031
imp 1284 10032
all 10033
all 10034
imp 10035 89
imp 10018 10036
imp 10037 89
s 313
* 298 132
+ 10040 5
* 10039 10041
+ 132 10042
spec 10003 10043 2137
= 25 327
imp 10045 89
all 10046
imp 10047 89
imp 126 8168
spec 180 5 2137
spec 10049 298 10050
= 133 327
imp 10052 89
all 10053
imp 10054 89
imp 4489 126
imp 5053 10056
imp 113 1332
imp 1608 10058
all 10059
spec 130 5 2137
spec 10060 117 10061
spec 10057 298 10062
mp 4838 10063 2137
+ 7820 1
= 10065 327
imp 10066 89
all 10067
imp 10068 89
= 133 7820
imp 10070 89
all 10071
imp 10072 89
* 51 245
= 783 10074
imp 10075 89
all 10076
imp 10077 89
+ 10074 1
= 10079 5
imp 10080 89
all 10081
imp 10082 89
imp 10083 4489
imp 10078 10084
imp 113 8799
imp 4880 10086
all 10087
spec 130 117 2137
spec 10088 3320 10089
spec 10085 298 10090
= 117 3320
imp 4843 4489
spec 115 117 2137
spec 10093 3320 10094
= 1 7820
spec 56 117 2137
refl 3320
law 10098
subst 10096 3320 117 10097 10099
mp 10092 10095 10100
mp 10073 10091 10101
= 133 132
imp 10103 89
all 10104
imp 10105 89
= 435 266
imp 10107 89
all 10108
imp 10109 89
= 435 243
imp 10111 89
all 10112
imp 10113 89
= 10079 251
imp 10115 89
all 10116
imp 10117 89
imp 4489 10118
imp 10114 10119
= 435 246
imp 10121 89
all 10122
imp 10123 89
+ 3317 1
= 10125 541
imp 10126 89
all 10127
imp 10128 89
imp 113 10129
imp 10124 10130
all 10131
= 10125 153
imp 10133 89
all 10134
imp 10135 89
imp 113 10136
imp 919 10137
all 10138
all 10139
spec 162 51 2137
spec 10140 173 10141
spec 10132 117 10142
spec 10120 117 10143
spec 439 17 2137
mp 10110 10144 10145
spec 97 117 2137
mp 10106 10146 10147
mp 10069 10102 10148
mp 10055 10064 10149
mp 10048 10051 10150
mp 332 2137 10151
* 1 10041
+ 10153 132
* 10154 299
+ 10155 5
= 10043 10156
spec 10013 10154 2137
s 1251
* 10159 10009
+ 245 10160
* 1 10009
+ 10162 245
* 10163 328
+ 10164 17
= 10161 10165
* 9344 1
s 10167
* 9343 382
+ 10169 5
* 10168 10170
+ 382 10171
* 1 10170
+ 10173 382
* 10174 9344
+ 10175 5
= 10172 10176
all 10177
* 9375 1
s 10179
* 9374 17
+ 10181 5
* 10180 10182
+ 17 10183
* 1 10182
+ 10185 17
* 10186 9375
+ 10187 5
= 10184 10188
all 10189
all 10190
spec 1249 298 2137
spec 10191 132 10192
spec 10178 5 10193
spec 10166 1 10194
mp 10157 10158 10195
intro 10196
mp 10015 10152 10197
intro 10198
mp 10018 2137 10199
* 1286 1
= 10201 10023
imp 10202 89
all 10203
imp 10204 89
* 8504 1
= 10206 5
imp 10207 89
all 10208
imp 10209 89
+ 521 5
= 10211 8541
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 8540 10216
imp 10217 89
imp 10210 10218
imp 8548 10219
+ 10169 117
* 9952 10221
= 174 8550
imp 10223 89
all 10224
imp 10225 89
+ 8555 17
= 662 10227
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 10226 10232
imp 10233 89
* 8550 1
= 10235 5
imp 10236 89
all 10237
imp 10238 89
+ 662 5
= 10240 10227
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10226 10245
imp 10246 89
imp 10239 10247
imp 10234 10248
all 10249
= 174 9103
imp 10251 89
all 10252
imp 10253 89
+ 9108 17
= 791 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10254 10260
imp 10261 89
* 9103 1
= 10263 5
imp 10264 89
all 10265
imp 10266 89
+ 791 5
= 10268 10255
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 10254 10273
imp 10274 89
imp 10267 10275
imp 10262 10276
all 10277
all 10278
= 1702 334
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 332 10284
imp 10285 89
+ 1702 5
= 10287 334
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 332 10292
imp 10293 89
imp 1255 10294
imp 10286 10295
all 10296
all 10297
all 10298
spec 1269 382 2137
spec 10299 245 10300
spec 10279 5 10301
spec 10250 1 10302
spec 10220 10222 10303
mp 1299 10304 2137
= 10201 10020
imp 10306 89
all 10307
imp 10308 89
* 464 469
s 10310
* 10311 132
s 10312
= 10206 10313
imp 10314 89
all 10315
imp 10316 89
* 10313 5
= 10206 10318
imp 10319 89
all 10320
imp 10321 89
imp 10317 10322
= 10235 17
imp 10324 89
all 10325
imp 10326 89
= 10235 69
imp 10328 89
all 10329
imp 10330 89
imp 10327 10331
all 10332
spec 1115 9949 2137
spec 10333 9952 10334
spec 10323 10221 10335
= 7 382
imp 10337 89
all 10338
imp 10339 89
* 6 469
s 10341
* 10342 1
= 10343 10313
imp 10344 89
all 10345
imp 10346 89
imp 10340 10347
spec 10348 5 2137
mp 1284 10349 2137
mp 10309 10336 10350
mp 10205 10305 10351
intro 10352
intro 10353
gen 10354
gen 10355
mp 10035 10200 10356
intro 10357
mp 10038 10044 10358
intro 10359
mp 10005 2137 10360
intro 10361
gen 10362
mp 9960 9983 10363
intro 10364
dne 10365
intro 10366
intro 10367
intro 10368
gen 10369
gen 10370
gen 10371
gen 10372
mp 1323 9947 10373
intro 10374
mp 332 2137 2137
intro 10376
intro 10377
mp 340 2137 10378
intro 10379
dne 10380
mp 332 2137 10381
mp 338 2137 2137
intro 10383
intro 10384
mp 340 2137 10385
intro 10386
dne 10387
+ 382 17
= 10389 9988
imp 10390 89
all 10391
imp 10392 89
= 10167 17
imp 10394 89
all 10395
+ 469 117
+ 9380 132
= 10397 10398
imp 10399 89
all 10400
imp 10401 89
* 8 9344
+ 10403 117
= 10389 10404
spec 10400 8 2137
* 18 9375
+ 10407 132
= 7108 10408
* 5 9344
+ 10410 117
refl 382
law 10412
subst 2490 382 10411 2137 10413
* 17 9375
+ 10415 132
+ 10416 1
= 10417 10408
* 9375 5
= 1 10419
refl 10167
law 10421
subst 10420 10167 17 2137 10422
subst 643 17 10167 10423 3656
+ 10416 10419
= 10425 1
* 1 6180
* 5 6180
+ 1072 117
+ 10428 10429
+ 5 10430
+ 6171 10431
+ 10427 10432
+ 1 10433
= 1 10408
= 10408 1
+ 10428 1072
+ 5 10437
+ 6171 10438
+ 10427 10439
+ 1 10440
+ 10441 117
* 245 382
* 5 10443
* 17 10443
* 17 382
+ 10445 10446
+ 17 10447
+ 383 10448
+ 10444 10449
+ 5 10450
+ 10451 132
= 10452 1
+ 10440 117
+ 1 10454
+ 10450 132
+ 5 10456
= 10457 8
= 10456 1
+ 10439 117
+ 10427 10460
+ 10449 132
+ 10444 10462
+ 10444 1
= 10463 10464
= 10462 1
+ 10438 117
+ 6171 10467
+ 10448 132
+ 383 10469
+ 383 1
= 10470 10471
= 10469 1
+ 10437 117
+ 5 10474
+ 10447 132
+ 17 10476
= 10477 25
+ 10447 1
+ 10446 1
+ 10445 10480
= 10479 10481
* 382 469
* 117 10483
+ 10484 5
+ 10485 1
+ 10484 8
= 10486 10487
all 10488
spec 23 10428 2137
spec 10489 1072 10490
spec 10482 117 10491
refl 10475
law 10493
subst 10478 10474 10430 10492 10494
+ 10448 1
+ 17 10479
= 10496 10497
+ 117 8
= 164 10499
all 10500
spec 23 5 2137
spec 10501 10437 10502
spec 10498 117 10503
subst 10473 10475 10431 10495 10504
refl 10468
law 10506
subst 10472 10467 10431 10505 10507
+ 10449 1
+ 383 10496
= 10509 10510
+ 5596 5
+ 10512 1
+ 5596 8
= 10513 10514
all 10515
spec 23 6171 2137
spec 10516 10438 10517
spec 10511 117 10518
subst 10466 10468 10432 10508 10519
refl 10461
law 10521
subst 10465 10460 10432 10520 10522
+ 10450 1
+ 10444 10509
= 10524 10525
* 17 10483
+ 10527 5
+ 10528 1
+ 10527 8
= 10529 10530
all 10531
spec 23 10427 2137
spec 10532 10439 10533
spec 10526 117 10534
subst 10459 10461 10433 10523 10535
refl 10455
law 10537
subst 10458 10454 10433 10536 10538
+ 10451 1
+ 5 10524
= 10540 10541
spec 23 1 2137
spec 22 10440 10543
spec 10542 117 10544
subst 10453 10455 10434 10539 10545
+ 1 132
= 10408 10547
= 10407 1
+ 6180 245
+ 51 10550
* 13 10551
+ 5 17
+ 10443 382
+ 51 10554
* 10553 10555
= 10556 1
+ 10427 6171
+ 1 10558
+ 10559 10438
+ 10444 383
+ 5 10561
+ 10562 10448
= 10563 1
+ 10558 10438
+ 1 10565
+ 10561 10448
+ 5 10567
= 10568 8
+ 10561 1
+ 10444 10471
= 10570 10571
spec 10532 6171 10533
spec 10572 10438 10573
refl 10566
law 10575
subst 10569 10565 10440 10574 10576
+ 10562 1
+ 5 10570
= 10578 10579
spec 22 10558 10543
spec 10580 10438 10581
subst 10564 10566 10441 10577 10582
* 1 10551
* 5 10551
+ 10584 10585
* 5 10555
* 17 10555
+ 10587 10588
= 10589 1
+ 10559 10585
+ 10562 10588
= 10592 10578
= 10588 1
* 5 51
* 5 10550
+ 10595 10596
* 17 51
* 17 10554
+ 10598 10599
= 10600 1
+ 5 10596
+ 17 10599
= 10603 25
+ 10443 1
* 17 10605
+ 10445 70
= 10606 10607
* 117 8
+ 153 1104
= 10609 10610
all 10611
spec 74 5 2137
spec 10612 6180 10613
spec 10608 245 10614
refl 10602
law 10616
subst 10604 10596 10437 10615 10617
+ 1 10599
= 10600 10619
refl 10597
law 10621
subst 10620 10595 5 6815 10622
subst 10601 10602 10438 10618 10623
* 17 435
+ 10598 70
= 10625 10626
spec 10612 51 10613
spec 10627 10550 10628
subst 10594 10597 10438 10624 10629
refl 10591
law 10631
subst 10593 10585 10438 10630 10632
+ 1 10588
= 10589 10634
= 10587 1
* 1 10550
+ 52 10637
* 5 10554
+ 10595 10639
= 10640 1
+ 1 10637
+ 5 10639
= 10643 8
* 5 10605
+ 10444 59
= 10645 10646
spec 74 1 2137
spec 73 6180 10648
spec 10647 245 10649
refl 10642
law 10651
subst 10644 10637 10558 10650 10652
+ 1 10639
= 10640 10654
refl 10638
law 10656
subst 10655 52 1 4350 10657
subst 10641 10642 10559 10653 10658
* 5 435
+ 10595 59
= 10660 10661
spec 73 51 10648
spec 10662 10550 10663
subst 10636 10638 10559 10659 10664
refl 10586
law 10666
subst 10635 10584 10559 10665 10667
subst 10590 10591 10560 10633 10668
* 10553 1
+ 59 70
= 10670 10671
spec 80 1 2137
spec 79 5 10673
spec 10672 10551 10674
subst 10557 10586 10560 10669 10675
subst 10557 10560 10441 10583 10676
* 13 9344
* 10553 9375
= 10679 10670
= 9375 1
+ 10550 51
+ 10554 51
= 10683 1
+ 51 245
+ 6180 10685
+ 10443 435
+ 51 10605
= 10687 10688
+ 10483 8
+ 10483 1
+ 5 10691
= 10690 10692
all 10693
spec 34 6180 2137
spec 10694 51 10695
spec 10689 245 10696
+ 6180 7151
+ 382 51
+ 10443 10699
= 10700 10605
+ 1 382
= 1695 10702
spec 15 245 2137
spec 10703 51 10704
refl 10698
law 10706
subst 10701 7151 10685 10705 10707
+ 10554 1
+ 10443 1695
= 10709 10710
+ 10483 5
+ 10712 1
= 10713 10690
all 10714
spec 23 6180 2137
spec 10715 245 10716
spec 10711 51 10717
subst 10684 10698 10686 10708 10718
subst 10684 10686 10551 10697 10719
s 10550
= 1 10683
+ 10550 0
s 10723
+ 10554 0
s 10725
= 10726 198
add0 10550
law 10728
refl 10724
law 10730
subst 10727 10723 10550 10729 10731
addS 10550 0
law 10733
subst 10684 10724 10721 10732 10734
refl 10682
law 10736
subst 10722 10682 10721 10735 10737
= 9375 198
= 9374 1
* 7137 245
* 10685 382
= 10742 1
+ 245 6180
spec 10703 6180 10704
+ 10074 6180
* 51 382
+ 10747 10443
+ 1 10443
= 10748 10749
spec 56 245 2137
refl 10746
law 10752
subst 10750 10074 245 10751 10753
* 10685 1
+ 55 835
= 10755 10756
+ 51 5
* 10758 1
+ 55 59
= 10759 10760
all 10761
spec 80 51 2137
spec 10762 132 10763
spec 10757 245 10764
subst 10743 10746 10744 10754 10765
subst 10743 10744 10550 10745 10766
= 9374 6888
= 246 1
= 1 7151
= 7151 1
+ 132 0
s 10772
= 6726 198
add0 132
law 10775
refl 10773
law 10777
subst 10774 10772 132 10776 10778
addS 132 0
law 10780
subst 10771 10773 243 10779 10781
refl 7149
law 10783
subst 10770 7149 243 10782 10784
subst 10769 7149 7137 7154 10785
refl 9343
law 10787
subst 10768 243 7137 10786 10788
subst 10740 10741 10550 10767 10789
refl 9344
law 10791
subst 10739 9343 10550 10790 10792
subst 10681 10721 10682 10738 10793
subst 10681 10682 10551 10720 10794
refl 10678
law 10796
subst 10680 9344 10551 10795 10797
= 10407 9380
spec 9929 1 9930
refl 10403
law 10801
subst 10799 8 13 10800 10802
subst 10549 10678 10552 10798 10803
subst 10549 10552 10441 10677 10804
refl 10404
law 10806
subst 10548 10403 10441 10805 10807
subst 10436 10442 10434 10546 10808
subst 10435 10404 10434 10809 10807
+ 10431 10559
+ 10446 132
+ 10445 10812
+ 17 10813
+ 10814 10562
= 10815 1
+ 6171 10430
+ 10427 10817
+ 1 10818
+ 5 10819
+ 383 10813
+ 10444 10821
+ 5 10822
+ 17 10823
= 10824 1
+ 5 10818
+ 1 10826
+ 17 10822
+ 5 10828
= 10829 8
= 10828 1
+ 5 10817
+ 10427 10832
+ 17 10821
+ 10444 10834
= 10835 10464
+ 17 10471
+ 383 25
= 10837 10838
+ 5 118
= 10499 10840
all 10841
spec 34 5 2137
spec 10842 6171 10843
spec 10839 10430 10844
refl 10833
law 10846
subst 10836 10832 10432 10845 10847
+ 17 10464
+ 10444 25
= 10849 10850
spec 10842 10427 10843
spec 10851 10817 10852
subst 10831 10833 10433 10848 10853
refl 10827
law 10855
subst 10830 10826 10433 10854 10856
spec 10842 1 10843
spec 32 10818 10858
subst 10825 10827 10434 10857 10859
+ 10430 10559
+ 5 10861
+ 10813 10562
+ 17 10863
= 10864 25
= 10863 1
+ 6171 10429
+ 10427 10867
+ 1 10868
+ 10428 10869
+ 383 10812
+ 10444 10871
+ 5 10872
+ 10445 10873
= 10874 1
+ 10428 10868
+ 1 10876
+ 10445 10872
+ 5 10878
= 10879 8
= 10878 1
+ 10428 10867
+ 10427 10882
+ 10445 10871
+ 10444 10884
= 10885 10464
+ 10445 10471
+ 10445 1
+ 383 10888
= 10887 10889
+ 10484 1
+ 5 10891
= 10487 10892
all 10893
spec 34 10428 2137
spec 10894 6171 10895
spec 10890 10429 10896
refl 10883
law 10898
subst 10886 10882 10817 10897 10899
+ 10445 10464
+ 10444 10888
= 10901 10902
spec 10894 10427 10895
spec 10903 10867 10904
subst 10881 10883 10818 10900 10905
refl 10877
law 10907
subst 10880 10876 10818 10906 10908
+ 10445 8
+ 5 10888
= 10910 10911
spec 10894 1 10895
spec 10912 10868 10913
subst 10875 10877 10819 10909 10914
+ 10429 10559
+ 10428 10916
+ 10812 10562
+ 10445 10918
= 10919 10888
= 10918 1
+ 6171 117
+ 10427 10922
+ 1 10923
+ 1072 10924
+ 383 132
+ 10444 10926
+ 5 10927
+ 10446 10928
= 10929 1
+ 1072 10923
+ 1 10931
+ 10446 10927
+ 5 10933
= 10934 8
= 10933 1
+ 1072 10922
+ 10427 10937
+ 10446 10926
+ 10444 10939
= 10940 10464
+ 10446 10471
+ 383 10480
= 10942 10943
+ 7515 8
+ 7515 1
+ 5 10946
= 10945 10947
all 10948
spec 34 1072 2137
spec 10949 6171 10950
spec 10944 117 10951
refl 10938
law 10953
subst 10941 10937 10867 10952 10954
+ 10446 10464
+ 10444 10480
= 10956 10957
spec 10949 10427 10950
spec 10958 10922 10959
subst 10936 10938 10868 10955 10960
refl 10932
law 10962
subst 10935 10931 10868 10961 10963
+ 10446 8
+ 5 10480
= 10965 10966
spec 10949 1 10950
spec 10967 10923 10968
subst 10930 10932 10869 10964 10969
+ 117 10559
+ 1072 10971
+ 132 10562
+ 10446 10973
= 10974 10480
= 10973 1
+ 117 10558
+ 1 10977
+ 132 10561
+ 5 10979
= 10980 8
= 10979 1
+ 117 6171
+ 10427 10983
+ 132 383
+ 10444 10985
= 10986 10464
= 133 10547
spec 15 117 2137
spec 10988 6171 10989
refl 10984
law 10991
subst 10987 10983 10922 10990 10992
+ 132 10464
+ 10444 133
= 10994 10995
+ 245 8
+ 5 783
= 10997 10998
all 10999
spec 34 117 2137
spec 11000 10427 11001
spec 10996 6171 11002
subst 10982 10984 10923 10993 11003
refl 10978
law 11005
subst 10981 10977 10923 11004 11006
spec 11000 1 11001
spec 7144 10558 11008
subst 10976 10978 10924 11007 11009
refl 10972
law 11011
subst 10975 10971 10924 11010 11012
+ 10812 1
+ 10446 133
= 11014 11015
+ 7515 5
+ 11017 1
= 11018 10945
all 11019
spec 23 1072 2137
spec 11020 117 11021
spec 11016 10559 11022
subst 10921 10972 10925 11013 11023
subst 10921 10925 10869 10970 11024
refl 10917
law 11026
subst 10920 10916 10869 11025 11027
+ 10813 1
+ 10445 11014
= 11029 11030
spec 10489 10429 10490
spec 11031 10559 11032
subst 10866 10917 10870 11028 11033
subst 10866 10870 10819 10915 11034
refl 10862
law 11036
subst 10865 10861 10819 11035 11037
+ 10814 1
+ 17 11029
= 11039 11040
spec 10501 10430 10502
spec 11041 10559 11042
subst 10816 10862 10820 11038 11043
subst 10816 10820 10434 10860 11044
+ 10431 10167
+ 10814 10419
= 11047 11039
= 10419 1
* 10551 1
* 10555 5
= 11051 1
* 10550 1
+ 55 11053
* 10554 5
+ 363 11055
= 11056 1
+ 1 11053
+ 5 11055
= 11059 8
= 11055 1
+ 6230 835
* 10443 5
+ 11063 7424
= 11064 1
+ 10427 835
+ 10444 7424
= 11067 10464
= 1744 6888
spec 66 245 2137
spec 11069 1 11070
refl 11066
law 11072
subst 11068 835 6171 11071 11073
+ 1 7424
= 11064 11075
= 11063 1
* 132 6171
* 245 383
= 11079 1
* 5234 245
* 1072 1
* 5 835
= 11082 11083
spec 85 132 7018
spec 11084 245 11085
* 721 245
* 6211 382
= 11088 6888
spec 6172 1 6173
refl 11087
law 11091
subst 11089 721 5234 11090 11092
= 1 11088
spec 7428 1 7429
spec 6214 245 11095
subst 11094 11087 11078 11096 11092
subst 11080 11087 11081 11093 11097
subst 11080 11081 10427 11086 11098
* 245 7424
= 11100 835
refl 6231
law 11102
subst 11101 835 6171 11071 11103
* 10443 1
* 245 1744
= 11105 11106
spec 7428 245 7429
spec 11107 1 11108
subst 11077 6231 11078 11104 11109
subst 11077 11078 10427 11099 11110
refl 11062
law 11112
subst 11076 6230 10427 11111 11113
subst 11065 11066 10558 11074 11114
* 10554 1
+ 11105 1744
= 11116 11117
* 10712 1
* 10483 1
+ 11120 59
= 11119 11121
all 11122
spec 80 6180 2137
spec 11123 245 11124
spec 11118 1 11125
subst 11061 11062 10558 11115 11126
refl 11058
law 11128
subst 11060 11053 10558 11127 11129
+ 1 11055
= 11056 11131
spec 56 1 2137
refl 11054
law 11134
subst 11132 55 1 11133 11135
subst 11057 11058 10559 11130 11136
* 10555 1
+ 55 11116
= 11138 11139
spec 10762 10550 10763
spec 11140 1 11141
subst 11052 11054 10559 11137 11142
= 10419 64
subst 11144 9344 10551 10795 10422
subst 11049 11050 10559 11143 11145
refl 11046
law 11147
subst 11048 10167 10559 11146 11148
+ 1 10419
= 10425 11150
= 10416 1
= 10416 10547
= 10415 1
= 10415 70
refl 10410
law 11156
subst 11155 9344 10551 10795 11157
subst 11154 10585 10438 10630 11158
refl 10411
law 11160
subst 11153 10410 10438 11159 11161
subst 11152 10467 10431 10505 11162
+ 10411 10167
refl 11164
law 11165
subst 11151 10411 10431 11163 11166
subst 10426 11046 10811 11149 11167
subst 10426 10811 10434 11045 11168
subst 10426 10434 10404 10810 11169
subst 10418 10167 17 10424 11170
subst 10409 10411 382 10414 11171
mp 10405 10406 11172
intro 11173
mp 10402 2137 11174
intro 11175
gen 11176
mp 10396 2137 11177
intro 11178
dne 11179
mp 10393 2137 11180
intro 11181
gen 11182
mp 337 10388 11183
intro 11184
dne 11185
mp 1260 10382 11186
intro 11187
intro 11188
intro 11189
gen 11190
gen 11191
gen 11192
gen 11193
gen 11194
mp 1270 10375 11195
intro 11196
* 603 887
+ 117 11198
= 11199 1
* 1 6188
* 1 3315
* 117 117
* 17 11203
* 1 11204
+ 17 3315
+ 5 11206
+ 11205 11207
+ 11202 11208
+ 11201 11209
+ 64 11210
* 5 887
+ 11212 117
* 11213 243
+ 11214 17
= 1 11215
= 11215 1
+ 11205 11206
+ 11202 11218
+ 11201 11219
+ 64 11220
+ 11221 5
* 5 6167
* 132 132
* 117 11224
* 5 11225
+ 117 6176
+ 11226 11227
+ 6177 11228
+ 11223 11229
+ 3879 11230
+ 11231 17
= 11232 1
+ 11220 5
+ 64 11234
+ 11230 17
+ 3879 11236
+ 3879 1
= 11237 11238
= 11236 1
+ 11219 5
+ 11201 11241
+ 11229 17
+ 11223 11243
+ 11223 1
= 11244 11245
= 11243 1
+ 11218 5
+ 11202 11248
+ 11228 17
+ 6177 11250
+ 6177 1
= 11251 11252
= 11250 1
+ 11206 5
+ 11205 11255
+ 11227 17
+ 11226 11257
+ 11226 1
= 11258 11259
= 11257 1
+ 5 3315
+ 17 11262
+ 117 25
+ 17 118
= 11264 11265
spec 7145 5 7146
spec 11266 3315 11267
+ 3315 5
+ 17 11269
+ 6176 17
+ 117 11271
= 11272 118
+ 6176 1
+ 1 6176
= 11274 11275
spec 15 3315 2137
spec 11276 5 11277
refl 11270
law 11279
subst 11273 11269 11262 11278 11280
+ 11227 1
+ 117 11274
= 11282 11283
spec 7164 3315 7165
spec 11284 5 11285
subst 11261 11270 11263 11281 11286
subst 11261 11263 11207 11268 11287
refl 11256
law 11289
subst 11260 11255 11207 11288 11290
+ 11228 1
+ 11226 11282
= 11292 11293
* 245 245
* 132 11295
* 17 11296
+ 11297 5
+ 11298 1
+ 11297 8
= 11299 11300
all 11301
spec 23 11205 2137
spec 11302 11206 11303
spec 11294 5 11304
subst 11254 11256 11208 11291 11305
refl 11249
law 11307
subst 11253 11248 11208 11306 11308
+ 11229 1
+ 6177 11292
= 11310 11311
* 17 6180
+ 11313 5
+ 11314 1
+ 11313 8
= 11315 11316
all 11317
spec 23 11202 2137
spec 11318 11218 11319
spec 11312 5 11320
subst 11247 11249 11209 11309 11321
refl 11242
law 11323
subst 11246 11241 11209 11322 11324
+ 11230 1
+ 11223 11310
= 11326 11327
* 17 1434
+ 11329 5
+ 11330 1
+ 11329 8
= 11331 11332
all 11333
spec 23 11201 2137
spec 11334 11219 11335
spec 11328 5 11336
subst 11240 11242 11210 11325 11337
refl 11235
law 11339
subst 11239 11234 11210 11338 11340
+ 11231 1
+ 3879 11326
= 11342 11343
+ 11269 1
+ 3315 8
= 11345 11346
all 11347
spec 23 64 2137
spec 11348 11220 11349
spec 11344 5 11350
subst 11233 11235 11211 11341 11351
= 11215 42
= 11214 1
+ 11202 17
+ 64 11355
* 11356 7081
+ 6177 117
+ 3879 11358
* 11359 7137
= 11360 1
+ 64 11201
+ 11362 11219
+ 3879 11223
+ 11364 1
+ 3879 11245
= 11365 11366
spec 11348 11201 11349
spec 11367 11219 11368
* 64 7081
* 11355 7081
+ 11370 11371
* 3879 7137
* 11358 7137
+ 11373 11374
= 11375 1
+ 11362 11371
+ 11364 11374
= 11378 11365
= 11374 1
+ 11202 11205
+ 11381 11206
+ 6177 11226
+ 11383 1
+ 6177 11259
= 11384 11385
spec 11318 11205 11319
spec 11386 11206 11387
* 11202 7081
* 17 7081
+ 11389 11390
* 6177 7137
* 117 7137
+ 11392 11393
= 11394 1
+ 11381 11390
+ 11383 11393
= 11397 11384
= 11393 1
+ 10598 3315
* 117 51
+ 11401 6176
= 11402 11275
spec 53 17 2137
refl 11400
law 11405
subst 11403 10598 17 11404 11406
* 117 435
+ 11401 1104
= 11408 11409
* 132 8
+ 896 721
= 11411 11412
all 11413
spec 74 17 2137
spec 11414 51 11415
spec 11410 117 11416
subst 11399 11400 11206 11407 11417
refl 11396
law 11419
subst 11398 11390 11206 11418 11420
+ 1 11393
= 11394 11422
= 11392 1
* 11202 51
* 11202 117
+ 11425 11426
* 6177 51
* 6177 132
+ 11428 11429
= 11430 1
+ 11202 11426
+ 6177 11429
= 11433 11252
= 11429 1
* 3315 117
* 1 11436
* 6176 132
* 5 11438
= 11439 59
* 6176 1
* 117 721
= 11441 11442
all 7029
spec 86 17 2137
spec 11444 117 11445
spec 11443 117 11446
refl 11437
law 11448
subst 11440 11436 11204 11447 11449
* 6177 1
* 5 11441
= 11451 11452
spec 85 3315 7018
spec 11453 117 11454
subst 11435 11437 11205 11450 11455
refl 11432
law 11457
subst 11434 11426 11205 11456 11458
+ 1 11429
= 11430 11460
spec 53 11202 2137
refl 11427
law 11463
subst 11461 11425 11202 11462 11464
subst 11431 11432 11381 11459 11465
* 6177 435
+ 11428 11451
= 11467 11468
* 11313 8
* 11313 5
* 11313 1
+ 11471 11472
= 11470 11473
all 11474
spec 74 11202 2137
spec 11475 51 11476
spec 11469 117 11477
subst 11424 11427 11381 11466 11478
refl 11391
law 11480
subst 11423 11389 11381 11479 11481
subst 11395 11396 11382 11421 11482
* 11358 1
+ 11451 1104
= 11484 11485
* 11314 1
+ 11472 59
= 11487 11488
all 11489
spec 80 11202 2137
spec 11490 17 11491
spec 11486 7081 11492
subst 11380 11391 11382 11483 11493
subst 11380 11382 11219 11388 11494
refl 11377
law 11496
subst 11379 11371 11219 11495 11497
+ 1 11374
= 11375 11499
= 11373 1
* 64 51
* 64 117
+ 11502 11503
* 3879 51
* 3879 132
+ 11505 11506
= 11507 1
+ 64 11503
+ 3879 11506
= 11510 11238
* 3879 1
* 5 70
= 11512 11513
spec 85 5 7018
spec 11514 117 11515
refl 11509
law 11517
subst 11511 11503 11201 11516 11518
+ 1 11506
= 11507 11520
spec 53 64 2137
refl 11504
law 11523
subst 11521 11502 64 11522 11524
subst 11508 11509 11362 11519 11525
* 3879 435
+ 11505 11512
= 11527 11528
* 3315 8
* 3315 5
* 3315 1
+ 11531 11532
= 11530 11533
all 11534
spec 74 64 2137
spec 11535 51 11536
spec 11529 117 11537
subst 11501 11504 11362 11526 11538
refl 11372
law 11540
subst 11500 11370 11362 11539 11541
subst 11376 11377 11363 11498 11542
* 11359 1
+ 11512 11484
= 11544 11545
* 11269 1
+ 11532 59
= 11547 11548
all 11549
spec 80 64 2137
spec 11550 11355 11551
spec 11546 7081 11552
subst 11361 11372 11363 11543 11553
subst 11361 11363 11221 11369 11554
* 11356 266
* 11359 243
= 11557 11544
= 243 1
spec 10988 51 10989
= 1 7149
= 7149 1
= 10773 198
add0 117
law 11564
refl 7116
law 11566
subst 11563 6835 117 11565 11567
addS 117 0
law 11569
subst 11562 7116 266 11568 11570
refl 7112
law 11572
subst 11561 7112 266 11571 11573
subst 11559 7112 7081 11560 11574
refl 11556
law 11576
subst 11558 266 7081 11575 11577
* 1 243
= 11214 11579
= 11213 1
+ 64 11202
+ 11582 17
+ 3879 6177
+ 11584 1
+ 3879 11252
= 11585 11586
spec 11348 11202 11349
spec 11587 17 11588
= 11213 7108
= 11212 1
* 1 11262
* 5 25
+ 3879 59
= 11593 11594
spec 73 5 10648
spec 11595 3315 11596
= 11212 59
= 887 1
= 887 42
spec 6202 17 6203
refl 1239
law 11602
subst 11600 924 3315 11601 11603
subst 11599 11269 11262 11278 11604
refl 1242
law 11606
subst 11598 1239 11262 11605 11607
subst 11591 11592 11582 11597 11608
refl 1243
law 11610
subst 11590 1242 11582 11609 11611
subst 11581 11583 11356 11589 11612
refl 1244
law 11614
subst 11580 1243 11356 11613 11615
subst 11354 11556 11357 11578 11616
subst 11354 11357 11221 11555 11617
refl 1245
law 11619
subst 11353 1244 11221 11618 11620
subst 11217 11222 11211 11352 11621
subst 11216 1245 11211 11622 11620
+ 11205 11262
+ 11202 11624
+ 11201 11625
+ 64 11626
+ 17 11627
+ 17 6176
+ 11226 11629
+ 6177 11630
+ 11223 11631
+ 3879 11632
+ 117 11633
= 11634 1
+ 17 11626
+ 64 11636
+ 117 11632
+ 3879 11638
= 11639 11238
= 11638 1
+ 17 11625
+ 11201 11642
+ 117 11631
+ 11223 11644
= 11645 11245
= 11644 1
+ 17 11624
+ 11202 11648
+ 117 11630
+ 6177 11650
= 11651 11252
= 11650 1
+ 11205 11263
+ 117 11629
+ 11226 11655
= 11656 11259
refl 11654
law 11658
subst 11657 11263 11207 11268 11659
+ 117 11259
+ 11226 118
= 11661 11662
spec 7145 11205 7146
spec 11663 11262 11664
subst 11653 11654 11208 11660 11665
refl 11649
law 11667
subst 11652 11648 11208 11666 11668
+ 117 11252
+ 6177 118
= 11670 11671
spec 7145 11202 7146
spec 11672 11624 11673
subst 11647 11649 11209 11669 11674
refl 11643
law 11676
subst 11646 11642 11209 11675 11677
+ 117 11245
+ 11223 118
= 11679 11680
spec 7145 11201 7146
spec 11681 11625 11682
subst 11641 11643 11210 11678 11683
refl 11637
law 11685
subst 11640 11636 11210 11684 11686
+ 117 11238
+ 3879 118
= 11688 11689
spec 7145 64 7146
spec 11690 11626 11691
subst 11635 11637 11211 11687 11692
= 11199 118
= 11198 1
+ 1 568
+ 51 11696
* 11697 11262
+ 5 6183
+ 51 11699
* 11700 11629
= 11701 1
+ 11201 11381
+ 64 11703
+ 11262 11704
+ 11223 11383
+ 3879 11706
+ 11629 11707
= 11708 1
+ 11205 3315
+ 11202 11710
+ 11201 11711
+ 64 11712
+ 5 11713
+ 11226 6176
+ 6177 11715
+ 11223 11716
+ 3879 11717
+ 17 11718
= 11719 1
+ 5 11712
+ 64 11721
+ 17 11717
+ 3879 11723
= 11724 11238
= 11723 1
+ 5 11711
+ 11201 11727
+ 17 11716
+ 11223 11729
= 11730 11245
= 11729 1
+ 5 11710
+ 11202 11733
+ 17 11715
+ 6177 11735
= 11736 11252
+ 17 11259
+ 11226 25
= 11738 11739
spec 10842 11205 10843
spec 11740 3315 11741
refl 11734
law 11743
subst 11737 11733 11624 11742 11744
+ 17 11252
+ 6177 25
= 11746 11747
spec 10842 11202 10843
spec 11748 11710 11749
subst 11732 11734 11625 11745 11750
refl 11728
law 11752
subst 11731 11727 11625 11751 11753
+ 17 11245
+ 11223 25
= 11755 11756
spec 10842 11201 10843
spec 11757 11711 11758
subst 11726 11728 11626 11754 11759
refl 11722
law 11761
subst 11725 11721 11626 11760 11762
+ 17 11238
+ 3879 25
= 11764 11765
spec 10842 64 10843
spec 11766 11712 11767
subst 11720 11722 11627 11763 11768
+ 3315 11704
+ 5 11770
+ 6176 11707
+ 17 11772
= 11773 25
= 11772 1
+ 3315 11703
+ 64 11776
+ 6176 11706
+ 3879 11778
= 11779 11238
= 11778 1
+ 3315 11381
+ 11201 11782
+ 6176 11383
+ 11223 11784
= 11785 11245
= 11784 1
+ 3315 11205
+ 11202 11788
+ 6176 11226
+ 6177 11790
= 11791 11252
spec 11276 11205 11277
refl 11789
law 11794
subst 11792 11788 11710 11793 11795
+ 6176 11252
+ 6177 11274
= 11797 11798
+ 6180 8
+ 6180 1
+ 5 11801
= 11800 11802
all 11803
spec 34 3315 2137
spec 11804 11202 11805
spec 11799 11205 11806
subst 11787 11789 11711 11796 11807
refl 11783
law 11809
subst 11786 11782 11711 11808 11810
+ 6176 11245
+ 11223 11274
= 11812 11813
spec 11804 11201 11805
spec 11814 11381 11815
subst 11781 11783 11712 11811 11816
refl 11777
law 11818
subst 11780 11776 11712 11817 11819
+ 6176 11238
+ 3879 11274
= 11821 11822
spec 11804 64 11805
spec 11823 11703 11824
subst 11775 11777 11713 11820 11825
refl 11771
law 11827
subst 11774 11770 11713 11826 11828
+ 11629 1
+ 17 11274
= 11830 11831
spec 10501 3315 10502
spec 11832 11704 11833
subst 11709 11771 11714 11829 11834
subst 11709 11714 11627 11769 11835
* 51 11262
* 11696 11262
+ 11837 11838
* 51 11629
* 11699 11629
+ 11840 11841
= 11842 1
+ 11262 11838
+ 11629 11841
= 11845 11830
= 11841 1
+ 11201 11205
+ 11582 11848
+ 11223 11226
+ 11584 11850
= 11851 1
+ 11202 11848
+ 64 11853
+ 6177 11850
+ 3879 11855
= 11856 11238
+ 6177 11245
+ 11223 11252
= 11858 11859
+ 11313 1
+ 5 11861
= 11316 11862
all 11863
spec 34 11202 2137
spec 11864 11201 11865
spec 11860 11205 11866
refl 11854
law 11868
subst 11857 11853 11703 11867 11869
spec 11587 11848 11588
subst 11852 11854 11704 11870 11871
* 568 11262
+ 11592 11873
* 5 11629
* 6183 11629
+ 11875 11876
= 11877 1
+ 11582 11873
+ 11584 11876
= 11880 11585
= 11876 1
* 568 5
* 568 3315
+ 11883 11884
* 6183 17
* 6183 6176
+ 11886 11887
= 11888 1
+ 11201 11884
+ 11223 11887
= 11891 11245
= 11887 1
* 117 3315
* 1 11894
* 132 6176
* 5 11896
= 11897 59
= 11896 1
* 924 117
* 886 132
= 11901 5234
refl 11900
law 11903
subst 11902 924 3315 11601 11904
= 1 11901
* 886 1
* 132 1104
= 11907 11908
spec 6215 17 6216
spec 11909 117 11910
subst 11906 11900 11894 11911 11904
subst 11899 11900 11436 11905 11912
subst 11899 11436 11204 11447 11913
refl 11895
law 11915
subst 11898 11894 11204 11914 11916
spec 7017 3315 7019
subst 11893 11895 11205 11917 11918
refl 11890
law 11920
subst 11892 11884 11205 11919 11921
+ 1 11887
= 11888 11923
= 11886 1
* 1 153
* 5 151
= 11927 59
refl 11926
law 11929
subst 11928 153 6188 6204 11930
spec 7017 5 7019
subst 11925 11926 11201 11931 11932
refl 11885
law 11934
subst 11924 11883 11201 11933 11935
subst 11889 11890 11848 11922 11936
* 6183 25
+ 11886 7015
= 11938 11939
* 6185 8
* 6185 5
* 6185 1
+ 11942 11943
= 11941 11944
all 11945
spec 74 568 2137
spec 11946 5 11947
spec 11940 3315 11948
subst 11882 11885 11848 11937 11949
refl 11879
law 11951
subst 11881 11873 11848 11950 11952
+ 1 11876
= 11877 11954
refl 11874
law 11956
subst 11955 11592 11582 11597 11957
subst 11878 11879 11849 11953 11958
* 11699 1
+ 59 7015
= 11960 11961
spec 79 568 10673
spec 11962 11262 11963
subst 11847 11874 11849 11959 11964
subst 11847 11849 11704 11872 11965
refl 11844
law 11967
subst 11846 11838 11704 11966 11968
+ 1 11841
= 11842 11970
= 11840 1
* 51 3315
+ 363 11973
* 51 6176
+ 3317 11975
= 11976 1
+ 5 11973
+ 17 11975
= 11979 25
spec 56 3315 2137
refl 11978
law 11982
subst 11980 11973 3315 11981 11983
+ 1 11975
= 11976 11985
spec 56 5 2137
refl 11974
law 11988
subst 11986 363 5 11987 11989
subst 11977 11978 11262 11984 11990
* 51 25
+ 3317 55
= 11992 11993
* 51 8
+ 363 55
= 11995 11996
all 11997
spec 74 51 2137
spec 11998 5 11999
spec 11994 3315 12000
subst 11972 11974 11262 11991 12001
refl 11839
law 12003
subst 11971 11837 11262 12002 12004
subst 11843 11844 11705 11969 12005
* 11700 1
+ 55 11960
= 12007 12008
spec 10762 11696 10763
spec 12009 11262 12010
subst 11702 11839 11705 12006 12011
subst 11702 11705 11627 11836 12012
* 11697 1239
* 11700 887
= 12015 12007
refl 12014
law 12017
subst 12016 1239 11262 11605 12018
* 1 887
= 11198 12020
= 603 1
+ 11696 51
+ 11699 51
= 12024 1
+ 51 568
+ 1 12026
+ 5 435
+ 51 8
= 12028 12029
spec 34 1 2137
spec 33 51 12031
spec 12030 568 12032
+ 568 51
+ 1 12034
+ 6183 51
+ 5 12036
= 12037 8
+ 6183 1
+ 1 6183
= 12039 12040
spec 15 568 2137
spec 12041 51 12042
refl 12035
law 12044
subst 12038 12034 12026 12043 12045
+ 11699 1
+ 5 12039
= 12047 12048
spec 22 568 10543
spec 12049 51 12050
subst 12025 12035 12027 12046 12051
subst 12025 12027 11697 12033 12052
s 11696
= 1 12024
+ 11696 0
s 12056
+ 11699 0
s 12058
= 12059 198
add0 11696
law 12061
refl 12057
law 12063
subst 12060 12056 11696 12062 12064
addS 11696 0
law 12066
subst 12025 12057 12054 12065 12067
refl 12023
law 12069
subst 12055 12023 12054 12068 12070
= 603 198
= 251 1
* 7081 1
* 7137 5
= 12075 1
+ 55 1104
+ 363 896
= 12078 1
+ 1 1104
+ 5 896
= 12081 8
refl 12080
law 12083
subst 12082 1104 568 7022 12084
+ 1 896
= 12078 12086
refl 12077
law 12088
subst 12087 55 1 11133 12089
subst 12079 12080 11696 12085 12090
* 7137 1
+ 55 721
= 12092 12093
spec 10762 117 10763
spec 12094 1 12095
subst 12076 12077 11696 12091 12096
= 251 64
refl 271
law 12099
subst 12098 266 7081 11575 12100
subst 12073 12074 11696 12097 12101
refl 1238
law 12103
subst 12072 271 11696 12102 12104
subst 12022 12054 12023 12071 12105
subst 12022 12023 11697 12053 12106
refl 1240
law 12108
subst 12021 1238 11697 12107 12109
subst 11695 12014 11698 12019 12110
subst 11695 11698 11627 12013 12111
refl 1241
law 12113
subst 11694 1240 11627 12112 12114
subst 11200 11628 11211 11693 12115
subst 11200 11211 1245 11623 12116
gen 12117
gen 12118
gen 12119
gen 12120
mp 1250 11197 12121
intro 12122
imp 959 9956
all 12124
imp 12125 89
all 12126
imp 12127 89
imp 209 12128
all 12129
spec 12129 1 2137
spec 97 1 2137
mp 97 12131 12132
intro 12133
imp 283 9956
all 12135
imp 12136 89
all 12137
imp 12138 89
imp 239 12139
imp 12129 12140
all 12141
= 7 0
imp 12143 89
all 12144
imp 12145 89
imp 12146 1228
all 12147
imp 12148 89
all 12149
imp 12150 89
imp 102 12151
ind 12129
* 6 117
s 12154
* 12155 1
* 299 0
s 12157
= 12156 12158
imp 12159 89
all 12160
imp 12161 89
imp 12146 12162
all 12163
spec 12149 0 2137
spec 186 1 2137
imp 102 191
imp 381 12167
= 406 17
imp 12169 89
all 12170
imp 12171 89
imp 113 7926
imp 12172 12173
all 12174
spec 130 198 2137
spec 12175 0 12176
spec 12168 1 12177
mp 12146 12178 2137
mp 102 12179 4507
mp 185 12166 12180
intro 12181
dne 12182
intro 12183
gen 12184
mp 12164 12165 12185
intro 12186
intro 12187
mp 12152 12153 12188
spec 9893 5 9894
mp 107 12190 9896
mp 239 12191 2137
mp 209 2137 12192
= 7 243
imp 12194 89
all 12195
imp 12196 89
* 9375 17
s 12198
= 9966 12199
imp 12200 89
all 12201
imp 12202 89
imp 12197 12203
all 12204
imp 12205 89
all 12206
imp 12207 89
* 1184 5
= 12209 10168
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
= 118 117
imp 12216 89
all 12217
imp 12218 89
* 1286 5
= 12220 10180
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 923 12227
imp 10106 12228
imp 9373 12229
imp 9370 12230
imp 8932 1976
imp 587 12232
all 12233
* 1363 5
s 10206
= 12235 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 239 12243
imp 9500 12244
imp 12234 12245
imp 9419 12246
all 12247
= 435 469
imp 12249 89
all 12250
imp 12251 89
imp 1172 2489
imp 587 12253
all 12254
* 1395 5
* 8649 1
s 12257
= 12256 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 239 12265
imp 1179 12266
imp 12255 12267
imp 12252 12268
all 12269
all 12270
spec 1200 117 2137
spec 12271 17 12272
spec 12248 17 12273
spec 12231 5 12274
mp 1168 12275 2137
mp 1175 12276 2137
spec 97 17 2137
mp 12219 12277 12278
mp 1416 12279 2137
= 7 246
imp 12281 89
all 12282
imp 12283 89
* 10311 17
s 12285
= 10343 12286
imp 12287 89
all 12288
imp 12289 89
imp 12284 12290
all 12291
imp 12292 89
all 12293
imp 12294 89
= 7 464
imp 12296 89
all 12297
imp 12298 89
* 9644 1
* 9675 17
s 12301
= 12300 12302
imp 12303 89
all 12304
imp 12305 89
imp 12299 12306
all 12307
imp 12308 89
all 12309
imp 12310 89
* 132 12286
+ 12312 17
* 10311 12313
s 12314
= 10343 12315
imp 12316 89
all 12317
imp 12318 89
imp 12284 12319
all 12320
* 17 10168
+ 12322 1
spec 12309 12323 2137
* 1395 1
= 12325 5
imp 12326 89
all 12327
imp 12328 89
s 10419
* 10020 12330
* 117 12330
+ 12332 5
* 9375 12333
s 12334
= 1 12315
* 10311 1
s 12337
* 132 12338
+ 12339 1
* 10311 12340
s 12341
* 10313 12338
= 12342 12343
* 9675 1
s 12345
* 5 12346
+ 12347 1
* 9675 12348
s 12349
* 9675 5
s 12351
* 12352 12346
= 12350 12353
all 12354
spec 1211 9375 2137
spec 12355 117 12356
spec 12344 5 12357
refl 12335
law 12359
subst 12336 12335 12331 12358 12360
imp 974 89
* 10313 12286
= 10343 12363
imp 12364 89
all 12365
imp 12366 89
* 9675 245
s 12368
= 12325 12369
imp 12370 89
all 12371
imp 12372 89
* 12369 5
= 12325 12374
imp 12375 89
all 12376
imp 12377 89
imp 12373 12378
= 10263 17
imp 12380 89
all 12381
imp 12382 89
= 10263 69
imp 12384 89
all 12385
imp 12386 89
imp 12383 12387
all 12388
* 198 382
s 12390
spec 1115 12391 2137
spec 12389 10020 12392
spec 12379 12330 12393
= 12300 12369
imp 12395 89
all 12396
imp 12397 89
imp 10340 12398
spec 12399 1 2137
spec 215 1 2137
spec 214 132 12401
spec 1118 1 2137
spec 1117 132 12403
mp 12284 12404 2137
mp 4842 12402 12405
mp 12362 12406 2137
mp 895 12400 12407
mp 10347 12394 12408
mp 12367 2137 12409
intro 12410
* 9675 117
s 12412
* 12369 12413
= 12300 12414
imp 12415 89
all 12416
imp 12417 89
subst 2142 1 132 2137 4336
* 464 521
s 12420
* 12421 1
= 12422 5
imp 12423 89
all 12424
imp 12425 89
* 12330 10020
= 1 12363
* 10313 1
* 1 10313
= 12429 12430
spec 66 10020 2137
spec 12431 12330 12432
refl 12331
law 12434
subst 12428 12331 12427 12433 12435
* 8619 1
= 12437 12286
imp 12438 89
all 12439
imp 12440 89
= 12422 12413
imp 12442 89
all 12443
imp 12444 89
* 12413 5
= 12422 12446
imp 12447 89
all 12448
imp 12449 89
imp 12445 12450
* 991 662
s 12452
* 12453 1
= 12454 17
imp 12455 89
all 12456
imp 12457 89
= 12454 69
imp 12459 89
all 12460
imp 12461 89
imp 12458 12462
all 12463
spec 1115 8590 2137
spec 12464 12330 12465
spec 12451 10020 12466
* 8590 17
= 12468 12330
spec 12439 17 2137
mp 12469 12470 2137
intro 12471
mp 12441 12467 12472
subst 12426 12427 12331 12436 12473
subst 12418 132 1 12419 12474
mp 12367 2137 12475
intro 12476
mp 12362 12411 12477
intro 12478
dne 12479
subst 12329 12331 12335 12361 12480
intro 12481
gen 12482
mp 12321 12324 12483
intro 12484
mp 12311 2137 12485
intro 12486
gen 12487
mp 12212 2137 12488
intro 12489
dne 12490
mp 12295 2137 12491
intro 12492
gen 12493
mp 12215 12280 12494
intro 12495
dne 12496
mp 12208 2137 12497
intro 12498
gen 12499
mp 12127 12193 12500
intro 12501
dne 12502
intro 12503
intro 12504
gen 12505
mp 12142 12189 12506
mp 12130 12134 12507
intro 12508
intro 12509
gen 12510
gen 12511
mp 1237 12123 12512
intro 12513
s 153
* 17 12515
+ 12516 5
* 117 12517
s 12518
= 12519 1
* 17 17
* 5 12521
* 1 12522
+ 822 3879
+ 12523 12524
+ 51 12525
s 924
* 12527 12515
= 1 12528
= 12528 1
+ 51 3879
+ 51 822
* 12531 12532
+ 51 3315
+ 51 6188
* 12534 12535
= 12536 1
+ 12523 3879
+ 12532 12538
* 5 11204
+ 12540 3315
+ 12535 12541
= 12542 1
+ 822 12538
+ 51 12544
+ 6188 12541
+ 51 12546
= 12547 435
+ 12540 1
+ 6188 12549
+ 6188 1
+ 12540 12551
= 12550 12552
+ 6167 8
+ 6167 1
+ 5 12555
= 12554 12556
all 12557
spec 34 822 2137
spec 12558 12523 12559
spec 12553 3879 12560
refl 12545
law 12562
subst 12548 12544 12525 12561 12563
+ 12535 1
+ 51 12551
= 12565 12566
+ 10758 1
= 12568 12029
all 12569
spec 23 51 2137
spec 12570 822 12571
spec 12567 12538 12572
subst 12543 12545 12526 12564 12573
* 51 12532
* 3879 12532
+ 12575 12576
* 51 12535
* 3315 12535
+ 12578 12579
= 12580 1
+ 12532 12576
+ 12535 12579
= 12583 12565
= 12579 1
+ 3879 12523
+ 3315 1
+ 1 3315
= 12587 12588
spec 15 3879 2137
spec 12589 12523 12590
* 3879 822
+ 11505 12592
* 3315 51
* 3315 6188
+ 12594 12595
= 12596 1
+ 3879 12592
+ 3315 12595
= 12599 12587
= 12595 1
* 1 12521
* 5 12602
* 5 11203
* 17 12604
= 12605 1
* 64 12521
spec 11514 12521 11515
* 59 12521
* 69 11203
* 1 11203
= 12610 12611
= 70 822
spec 66 5 2137
spec 12613 1 12614
refl 12609
law 12616
subst 12612 59 64 12615 12617
= 1 12610
spec 6196 1 6197
spec 84 12521 12620
subst 12619 12609 12603 12621 12617
subst 12606 12609 12607 12618 12622
subst 12606 12607 12523 12608 12623
* 17 822
* 5 12625
* 117 6188
* 17 12627
= 12628 70
= 12627 1
* 822 17
* 6188 1
* 5 1104
= 12632 12633
spec 85 17 7018
spec 12634 17 12635
* 70 17
* 153 117
= 12638 568
spec 3880 1 3881
refl 12637
law 12641
subst 12639 70 822 12640 12642
= 1 12638
spec 11444 1 11445
spec 6195 17 12645
subst 12644 12637 12625 12646 12642
subst 12630 12637 12631 12643 12647
subst 12630 12631 12602 12636 12648
refl 12626
law 12650
subst 12629 12625 12602 12649 12651
* 17 1104
= 11532 12653
spec 6196 17 6197
spec 12654 822 12655
subst 12601 12626 12603 12652 12656
subst 12601 12603 12523 12624 12657
refl 12598
law 12659
subst 12600 12592 12523 12658 12660
+ 1 12595
= 12596 12662
spec 53 3879 2137
refl 12593
law 12665
subst 12663 11505 3879 12664 12666
subst 12597 12598 12586 12661 12667
* 3315 435
+ 12594 11532
= 12669 12670
* 6176 8
+ 6179 11441
= 12672 12673
all 12674
spec 74 3879 2137
spec 12675 51 12676
spec 12671 822 12677
subst 12585 12593 12586 12668 12678
subst 12585 12586 12538 12591 12679
refl 12582
law 12681
subst 12584 12576 12538 12680 12682
+ 1 12579
= 12580 12684
= 12578 1
* 51 51
* 51 822
+ 12687 12688
* 51 6188
+ 12687 12690
= 12691 1
+ 51 12688
+ 51 12690
= 12694 435
spec 56 822 2137
refl 12693
law 12697
subst 12695 12688 822 12696 12698
+ 1 12690
= 12691 12700
spec 56 51 2137
refl 12689
law 12703
subst 12701 12687 51 12702 12704
subst 12692 12693 12532 12699 12705
* 51 435
+ 12687 55
= 12707 12708
spec 11998 51 11999
spec 12709 822 12710
subst 12686 12689 12532 12706 12711
refl 12577
law 12713
subst 12685 12575 12532 12712 12714
subst 12581 12582 12539 12683 12715
* 12534 1
+ 55 11532
= 12717 12718
spec 10762 3879 10763
spec 12719 12532 12720
subst 12537 12577 12539 12716 12721
subst 12537 12539 12526 12574 12722
* 12531 1202
* 12534 12515
= 12725 12717
= 12515 1
+ 822 51
+ 1 6188
= 12551 12729
spec 15 822 2137
spec 12730 51 12731
s 822
+ 6188 51
= 1 12734
= 12734 1
+ 822 0
s 12737
+ 6188 0
s 12739
= 12740 198
add0 822
law 12742
refl 12738
law 12744
subst 12741 12737 822 12743 12745
addS 822 0
law 12747
subst 12736 12738 12733 12746 12748
refl 12728
law 12750
subst 12735 12728 12733 12749 12751
= 12515 198
refl 1202
law 12754
subst 12753 70 822 12640 12755
subst 12727 12733 12728 12752 12756
subst 12727 12728 12532 12732 12757
refl 12724
law 12759
subst 12726 1202 12532 12758 12760
* 1 12515
= 12528 12762
= 12527 1
+ 3879 51
spec 12589 51 12590
s 3879
+ 3315 51
= 1 12768
= 12768 1
+ 3879 0
s 12771
+ 3315 0
s 12773
= 12774 198
add0 3879
law 12776
refl 12772
law 12778
subst 12775 12771 3879 12777 12779
addS 3879 0
law 12781
subst 12770 12772 12767 12780 12782
refl 12765
law 12784
subst 12769 12765 12767 12783 12785
= 12527 198
refl 1207
law 12788
subst 12787 69 3879 3882 12789
subst 12764 12767 12765 12786 12790
subst 12764 12765 12531 12766 12791
refl 1208
law 12793
subst 12763 1207 12531 12792 12794
subst 12530 12724 12533 12761 12795
subst 12530 12533 12526 12723 12796
subst 12529 1208 12526 12797 12794
+ 12525 51
+ 6188 3315
+ 12540 12800
+ 12801 51
= 12802 1
+ 51 12524
+ 12523 12804
+ 12540 435
+ 51 12549
= 12806 12807
* 17 11225
+ 12809 8
+ 12809 1
+ 5 12811
= 12810 12812
all 12813
spec 34 12523 2137
spec 12814 51 12815
spec 12808 12524 12816
+ 12524 51
+ 12523 12818
+ 12800 51
+ 12540 12820
= 12821 12549
= 12820 1
+ 822 12531
+ 6188 435
= 12825 12566
spec 12558 51 12559
spec 12826 3879 12827
+ 822 12765
+ 6188 12768
= 12830 12551
refl 12829
law 12832
subst 12831 12765 12531 12766 12833
+ 12800 1
+ 6188 12587
= 12835 12836
+ 6167 5
+ 12838 1
= 12839 12554
all 12840
spec 23 822 2137
spec 12841 3879 12842
spec 12837 51 12843
subst 12823 12829 12824 12834 12844
subst 12823 12824 12804 12828 12845
refl 12819
law 12847
subst 12822 12818 12804 12846 12848
+ 12801 1
+ 12540 12835
= 12850 12851
+ 12809 5
+ 12853 1
= 12854 12810
all 12855
spec 23 12523 2137
spec 12856 12524 12857
spec 12852 51 12858
subst 12803 12819 12805 12849 12859
subst 12803 12805 12526 12817 12860
s 12525
= 1 12802
+ 12525 0
s 12864
+ 12801 0
s 12866
= 12867 198
add0 12525
law 12869
refl 12865
law 12871
subst 12868 12864 12525 12870 12872
addS 12525 0
law 12874
subst 12803 12865 12862 12873 12875
refl 12799
law 12877
subst 12863 12799 12862 12876 12878
= 12519 198
= 12518 1
* 1 3879
+ 12882 5
+ 1 12883
* 17 12884
* 5 3315
+ 12886 17
+ 5 12887
* 117 12888
= 12889 1
* 17 12883
+ 70 12891
* 117 12887
+ 153 12893
= 12894 1
+ 822 12891
+ 6188 12893
= 12897 12551
= 12893 1
* 17 12882
+ 12900 69
* 117 12886
+ 12902 924
= 12903 1
+ 12523 69
+ 12540 924
= 12906 12549
refl 12905
law 12908
subst 12907 69 3879 3882 12909
+ 1 924
= 12903 12911
= 12902 1
* 17 3879
* 1 12914
* 5 11894
= 12916 59
= 11894 1
* 3879 17
spec 12654 17 12655
* 69 17
= 11900 568
refl 12921
law 12923
subst 12922 69 3879 3882 12924
= 1 11900
* 117 70
= 1577 12927
spec 11444 5 11445
spec 12928 17 12929
subst 12926 12921 12914 12930 12924
subst 12918 12921 12919 12925 12931
subst 12918 12919 12522 12920 12932
refl 12915
law 12934
subst 12917 12914 12522 12933 12935
* 822 3879
spec 12634 3879 12635
* 70 3879
* 153 3315
= 12940 11202
refl 12939
law 12942
subst 12941 70 822 12640 12943
= 1 12940
spec 6195 3879 12645
subst 12945 12939 12900 12946 12943
subst 12913 12939 12937 12944 12947
subst 12913 12937 12915 12938 12948
subst 12913 12915 12523 12936 12949
refl 12901
law 12951
subst 12912 12900 12523 12950 12952
subst 12904 12905 12538 12910 12953
+ 12886 1
* 117 12955
+ 12902 1104
= 12956 12957
spec 11414 12882 11415
spec 12958 5 12959
subst 12899 12901 12538 12954 12960
refl 12896
law 12962
subst 12898 12891 12538 12961 12963
+ 1 12893
= 12894 12965
refl 12892
law 12967
subst 12966 70 822 12640 12968
subst 12895 12896 12544 12964 12969
spec 11414 1 11415
spec 10611 12883 12971
subst 12890 12892 12544 12970 12972
subst 12890 12544 12525 12561 12973
= 12518 1104
= 12517 1
+ 12883 1
+ 12887 5
= 12978 1
+ 12882 13
+ 12886 8
+ 5 12955
= 12981 12982
* 17 6176
+ 12984 8
+ 12984 1
+ 5 12986
= 12985 12987
all 12988
spec 34 12882 2137
spec 12989 1 12990
spec 12983 5 12991
+ 12882 8
+ 12886 18
= 12994 12955
refl 12993
law 12996
subst 12995 8 13 10800 12997
+ 12887 1
+ 12886 25
= 12999 13000
+ 12984 5
+ 13002 1
= 13003 12985
all 13004
spec 23 12882 2137
spec 13005 5 13006
spec 13001 1 13007
subst 12979 12993 12980 12998 13008
subst 12979 12980 12884 12992 13009
= 12517 13
= 12516 1
* 5 12532
* 17 12535
= 13014 1
+ 5 12882
spec 9929 12882 9930
* 5 822
+ 10595 13018
* 17 6188
+ 10598 13020
= 13021 1
+ 5 13018
+ 17 13020
= 13024 25
= 13020 1
* 64 17
spec 11514 17 11515
* 59 17
* 69 117
= 13030 568
refl 13029
law 13032
subst 13031 59 64 12615 13033
= 1 13030
spec 84 17 12620
subst 13035 13029 13018 13036 13033
subst 13026 13029 13027 13034 13037
subst 13026 13027 12882 13028 13038
refl 13023
law 13040
subst 13025 13018 12882 13039 13041
+ 1 13020
= 13021 13043
refl 13019
law 13045
subst 13044 10595 5 6815 13046
subst 13022 13023 13016 13042 13047
spec 10627 822 10628
subst 13015 13019 13016 13048 13049
subst 13015 13016 12883 13017 13050
= 12516 70
refl 1203
law 13053
subst 13052 1202 12532 12758 13054
subst 13012 13013 12883 13051 13055
refl 1204
law 13057
subst 13011 1203 12883 13056 13058
subst 12976 12977 12884 13010 13059
refl 1205
law 13061
subst 12975 1204 12884 13060 13062
subst 12881 12885 12525 12974 13063
refl 1206
law 13065
subst 12880 1205 12525 13064 13066
subst 12520 12862 12799 12879 13067
subst 12520 12799 12526 12861 13068
subst 12520 12526 1208 12798 13069
gen 13070
gen 13071
gen 13072
mp 1212 12514 13073
intro 13074
* 7941 5
* 8590 1
s 13077
= 13076 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
= 58 245
imp 13086 89
all 13087
spec 9372 198 2137
spec 439 1 2137
mp 439 13089 13090
= 118 132
imp 13092 89
all 13093
imp 13094 89
imp 1332 191
imp 9212 13096
spec 12175 17 12176
spec 13097 117 13098
+ 198 5
= 13100 17
spec 957 5 2137
+ 6 17
= 13103 1
+ 51 13
+ 173 5
= 1 13106
= 13106 1
+ 7079 5
= 13109 1
+ 51 18
= 13111 435
refl 12029
law 13113
subst 13112 8 13 10800 13114
+ 7079 1
+ 51 25
= 13116 13117
spec 12570 5 12571
spec 13118 1 13119
subst 13110 12029 13105 13115 13120
= 13106 13
= 173 1
+ 5 51
spec 9929 51 9930
= 1 7107
= 7107 1
+ 5 0
s 13128
= 7115 198
add0 5
law 13131
refl 13129
law 13133
subst 13130 13128 5 13132 13134
addS 5 0
law 13136
subst 13127 13129 6 13135 13137
refl 13124
law 13139
subst 13126 13124 6 13138 13140
subst 13123 13124 10758 13125 13141
refl 7
law 13143
subst 13122 6 10758 13142 13144
subst 13108 12568 13105 13121 13145
subst 13107 7 13105 13146 13144
+ 435 5
spec 12570 1 12571
spec 12569 5 13149
= 13103 42
= 6 1
+ 1 51
spec 15 1 2137
spec 14 51 13154
= 1 13124
= 13124 1
+ 1 0
s 13158
= 13129 198
add0 1
law 13161
refl 13159
law 13163
subst 13160 13158 1 13162 13164
addS 1 0
law 13166
subst 13157 13159 198 13165 13167
refl 13153
law 13169
subst 13156 13153 198 13168 13170
subst 13152 13153 435 13155 13171
refl 13100
law 13173
subst 13151 198 435 13172 13174
subst 13104 13148 13105 13150 13175
subst 13104 13105 7 13147 13176
subst 13104 7 17 2137 13177
mp 13101 13102 13178
intro 13179
mp 959 13099 13180
mp 13095 13181 2137
mp 923 13091 13182
* 9522 5
s 12437
= 13184 13185
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
* 7941 1
* 7940 7940
* 7940 13194
s 13195
= 13193 13196
imp 13197 89
all 13198
= 435 7940
imp 13200 89
all 13201
imp 13202 89
spec 1156 1180 2137
= 435 251
imp 13205 89
all 13206
imp 13207 89
imp 587 13208
imp 10114 13209
spec 594 173 2137
spec 13210 245 13211
mp 10110 13212 10145
mp 9419 13213 2137
mp 13203 13204 13214
* 246 521
s 13216
* 13217 5
s 12422
= 13218 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
* 243 17
* 243 9521
* 13227 13228
+ 13229 5
* 9522 13230
= 13231 13185
imp 13232 89
all 13233
imp 13234 89
* 266 7940
* 2093 13236
+ 13237 1
spec 13224 13238 2137
* 7941 13238
* 8590 13237
s 13241
= 13240 13242
spec 13233 13237 2137
= 13231 1
* 7941 13237
+ 13246 13193
* 9522 13229
+ 13248 13184
= 13249 1
+ 13246 13196
* 9521 9521
* 9521 13252
s 13253
+ 13248 13254
= 13255 1
* 1285 13237
s 13257
+ 13246 13258
* 8503 13229
s 13260
+ 13248 13261
= 13262 1
+ 7941 1285
* 13264 13237
s 13265
+ 9522 8503
* 13267 13229
s 13268
* 1 13229
s 13270
= 13269 13271
= 1 8619
= 8619 1
+ 266 173
* 13275 382
s 13276
+ 243 266
* 13278 469
s 13279
= 13280 1
+ 7940 1285
s 13282
= 1 13267
+ 9522 1
+ 9521 1
s 13286
= 13285 13287
spec 11 7940 2137
spec 13288 1285 13289
refl 13264
law 13291
subst 13284 13264 13283 13290 13292
= 13280 198
* 13278 1
+ 254 271
= 13295 13296
+ 246 5
* 13298 1
* 246 1
+ 13300 59
= 13299 13301
all 13302
spec 80 266 2137
spec 13303 173 13304
spec 13297 382 13305
refl 13277
law 13307
subst 13294 13276 13282 13306 13308
subst 13281 13283 13264 13293 13309
s 6911
= 8619 13311
+ 266 17
s 13313
= 1 13278
addS 266 17
law 13316
refl 13275
law 13318
subst 13315 13275 13314 13317 13319
= 246 198
+ 243 117
= 1 13322
refl 13313
law 13324
subst 13323 13313 132 2137 13325
refl 243
law 13327
subst 13321 132 13313 13326 13328
subst 10769 13314 13275 13320 13329
refl 8590
law 13331
subst 13312 243 13275 13330 13332
subst 13274 13277 13264 13310 13333
subst 13273 8590 13264 13334 13332
refl 13266
law 13336
subst 13272 13264 8590 13335 13337
+ 13246 13257
s 13339
+ 13248 13260
s 13341
= 13342 198
= 1 13268
* 13267 1
* 9522 1
* 8503 1
+ 13346 13347
= 13345 13348
+ 13217 5
* 13350 1
* 13217 1
+ 13352 59
= 13351 13353
all 13354
spec 80 7941 2137
spec 13355 1285 13356
spec 13349 13237 13357
refl 13265
law 13359
subst 13344 13265 13339 13358 13360
refl 13340
law 13362
subst 13343 13339 13265 13361 13363
addS 13246 13257
law 13365
subst 13263 13340 13266 13364 13366
subst 13263 13266 13242 13338 13367
+ 13248 198
= 13255 13369
= 1 13260
= 13260 1
* 173 2093
* 382 13236
* 13373 13374
* 469 13228
* 1 13376
= 13377 13253
* 266 13227
= 1 13379
= 13379 1
* 173 5
* 266 13382
* 266 17
* 243 13384
= 13385 254
refl 13383
law 13387
subst 13386 13382 382 2137 13388
+ 12886 6188
+ 3879 13390
+ 5 13391
= 1 13385
= 13385 1
+ 5 3879
* 7081 13395
* 7137 11206
= 13397 1
+ 13395 13390
+ 11206 1
+ 17 12587
= 13400 13401
spec 10501 3879 10502
spec 13402 13390 13403
* 51 13395
* 117 13395
+ 13405 13406
* 51 11206
* 132 11206
+ 13408 13409
= 13410 1
+ 13395 13406
+ 11206 13409
= 13413 13400
= 13409 1
+ 6188 12886
+ 1 6167
= 12555 13417
spec 15 6188 2137
spec 13418 12886 13419
* 117 3879
+ 153 13421
* 132 3315
+ 151 13423
= 13424 1
+ 6188 13421
+ 6167 13423
= 13427 12555
= 13423 1
* 5 924
* 17 886
= 13431 70
refl 13430
law 13433
subst 13432 924 3315 11601 13434
* 6188 17
spec 6192 17 6198
* 153 17
* 151 117
= 13439 568
refl 13438
law 13441
subst 13440 153 6188 6204 13442
= 1 13439
spec 6210 17 6217
subst 13444 13438 13421 13445 13442
subst 13429 13438 13436 13443 13446
subst 13429 13436 13430 13437 13447
subst 13429 13430 12886 13435 13448
refl 13426
law 13450
subst 13428 13421 12886 13449 13451
+ 1 13423
= 13424 13453
refl 13422
law 13455
subst 13454 153 6188 6204 13456
subst 13425 13426 13416 13452 13457
* 132 25
+ 151 721
= 13459 13460
* 245 8
+ 6211 835
= 13462 13463
all 13464
spec 74 117 2137
spec 13465 5 13466
spec 13461 3879 13467
subst 13415 13422 13416 13458 13468
subst 13415 13416 13390 13420 13469
refl 13412
law 13471
subst 13414 13406 13390 13470 13472
+ 1 13409
= 13410 13474
= 13408 1
* 51 3879
+ 363 13477
+ 3317 11973
= 13479 1
+ 5 13477
+ 17 11973
= 13482 25
spec 56 3879 2137
refl 13481
law 13485
subst 13483 13477 3879 13484 13486
+ 1 11973
= 13479 13488
refl 13478
law 13490
subst 13489 363 5 11987 13491
subst 13480 13481 13395 13487 13492
spec 11994 3879 12000
subst 13476 13478 13395 13493 13494
refl 13407
law 13496
subst 13475 13405 13395 13495 13497
subst 13411 13412 13399 13473 13498
spec 12094 13395 12095
subst 13398 13407 13399 13499 13500
subst 13398 13399 13392 13404 13501
* 7081 13382
* 7137 13384
= 13504 12092
= 13384 1
* 7079 5
* 7081 17
= 13508 1
+ 363 69
+ 3317 924
= 13511 1
+ 5 69
+ 17 924
= 13514 25
refl 13513
law 13516
subst 13515 69 3879 3882 13517
= 13511 12911
refl 13510
law 13520
subst 13519 363 5 11987 13521
subst 13512 13513 13395 13518 13522
= 12074 12077
spec 10762 17 10763
spec 13524 5 13525
subst 13509 13510 13395 13523 13526
= 13384 822
refl 13382
law 13529
subst 13528 173 7079 7127 13530
subst 13506 13507 13395 13527 13531
refl 13503
law 13533
subst 13505 13382 13395 13532 13534
* 1 13384
= 13385 13536
subst 13537 266 7081 11575 13388
subst 13394 13503 13396 13535 13538
subst 13394 13396 13392 13502 13539
subst 13393 13383 13392 13540 13388
+ 5 6188
* 7079 13542
+ 17 6167
* 7081 13544
= 13545 1
+ 3879 12886
+ 13542 13547
+ 3315 12984
+ 13544 13549
= 13550 1
+ 6188 13547
+ 5 13552
+ 6167 13549
+ 17 13554
= 13555 25
= 13554 1
+ 3879 13416
+ 6167 12984
+ 3315 13559
= 13560 12587
refl 13558
law 13562
subst 13561 13416 13390 13420 13563
+ 6167 12587
+ 3315 12555
= 13565 13566
+ 1434 8
+ 1434 1
+ 5 13569
= 13568 13570
all 13571
spec 34 6188 2137
spec 13572 3879 13573
spec 13567 12886 13574
subst 13557 13558 13391 13564 13575
refl 13553
law 13577
subst 13556 13552 13391 13576 13578
+ 13544 1
+ 17 12555
= 13580 13581
spec 10501 6188 10502
spec 13582 13547 13583
subst 13551 13553 13392 13579 13584
* 51 13542
* 17 13542
+ 13586 13587
* 51 13544
* 117 13544
+ 13589 13590
= 13591 1
+ 13542 13587
+ 13544 13590
= 13594 13580
= 13590 1
+ 69 13020
* 117 6167
+ 924 13598
= 13599 1
+ 3879 13020
+ 3315 13598
= 13602 12587
= 13598 1
* 3879 117
spec 12654 117 12655
* 924 132
= 13607 5234
refl 13030
law 13609
subst 13608 69 3879 3882 13610
= 1 13607
spec 12928 117 12929
subst 13612 13030 13020 13613 13610
subst 13604 13030 13605 13611 13614
subst 13604 13605 12886 13606 13615
refl 13601
law 13617
subst 13603 13020 12886 13616 13618
+ 1 13598
= 13599 13620
refl 13597
law 13622
subst 13621 69 3879 3882 13623
subst 13600 13601 13547 13619 13624
* 117 25
+ 924 1104
= 13626 13627
spec 11414 5 11415
spec 13628 6188 13629
subst 13596 13597 13547 13625 13630
refl 13593
law 13632
subst 13595 13587 13547 13631 13633
+ 1 13590
= 13591 13635
= 13589 1
+ 363 12690
* 51 6167
+ 3317 13639
= 13640 1
+ 5 12690
+ 17 13639
= 13643 25
spec 56 6188 2137
refl 13642
law 13646
subst 13644 12690 6188 13645 13647
+ 1 13639
= 13640 13649
refl 13638
law 13651
subst 13650 363 5 11987 13652
subst 13641 13642 13542 13648 13653
spec 11994 6188 12000
subst 13637 13638 13542 13654 13655
refl 13588
law 13657
subst 13636 13586 13542 13656 13658
subst 13592 13593 13548 13634 13659
spec 13524 13542 13525
subst 13546 13588 13548 13660 13661
subst 13546 13548 13392 13585 13662
* 7079 2093
* 7081 13227
= 13665 12074
= 13227 1
* 7081 5
* 7137 17
= 13669 1
+ 363 153
+ 3317 151
= 13672 1
+ 5 153
+ 17 151
= 13675 25
refl 13674
law 13677
subst 13676 153 6188 6204 13678
+ 1 151
= 13672 13680
refl 13671
law 13682
subst 13681 363 5 11987 13683
subst 13673 13674 13542 13679 13684
spec 12094 5 12095
subst 13670 13671 13542 13685 13686
= 13227 822
refl 2093
law 13689
subst 13688 266 7081 11575 13690
subst 13667 13668 13542 13687 13691
refl 13664
law 13693
subst 13666 2093 13542 13692 13694
* 1 13227
= 13379 13696
refl 13373
law 13698
subst 13697 173 7079 7127 13699
subst 13381 13664 13543 13695 13700
subst 13381 13543 13392 13663 13701
subst 13381 13392 13383 13541 13702
subst 13381 13383 7940 13389 13703
subst 13380 13373 7940 13704 13699
* 9521 1
= 13706 13253
= 1 13376
= 13376 1
* 382 266
* 13710 7940
* 469 243
* 13712 9521
* 1 9521
= 13713 13714
= 2030 6911
spec 66 382 2137
spec 13716 266 13717
refl 13711
law 13719
subst 13715 13710 7940 13718 13720
= 1 13713
* 13712 1
* 469 254
= 13723 13724
* 521 5
* 13726 1
* 521 59
= 13727 13728
all 13729
spec 86 382 2137
spec 13730 266 13731
spec 13725 7940 13732
subst 13722 13711 13374 13733 13720
subst 13709 13711 13194 13721 13734
refl 13374
law 13736
subst 13708 13374 13194 13735 13737
refl 13195
law 13739
subst 13707 13194 13374 13738 13740
subst 13378 7940 13373 13705 13741
* 13227 1
* 8503 13743
* 13379 2030
= 13744 13745
* 8549 59
* 251 2568
= 13747 13748
all 13749
* 246 17
* 13751 59
* 541 70
= 13752 13753
all 13754
all 13755
spec 1163 173 2137
spec 13756 382 13757
spec 13750 2093 13758
spec 13746 13236 13759
subst 13372 13375 13195 13742 13760
refl 13257
law 13762
subst 13371 13257 13195 13761 13763
refl 13251
law 13765
subst 13370 13195 13257 13764 13766
subst 13256 13259 13242 13368 13767
+ 13248 1
= 13249 13769
refl 13247
law 13771
subst 13770 13193 13196 2137 13772
subst 13250 13251 13242 13768 13773
+ 13229 1
* 9522 13775
+ 13248 13346
= 13776 13777
* 13217 8
+ 13218 13352
= 13779 13780
all 13781
spec 74 7941 2137
spec 13782 13237 13783
spec 13778 1 13784
subst 13245 13247 13242 13774 13785
mp 13243 13244 13786
intro 13787
mp 13235 13239 13788
intro 13789
mp 13226 2137 13790
intro 13791
gen 13792
mp 13199 13215 13793
intro 13794
dne 13795
mp 13192 2137 13796
intro 13797
gen 13798
mp 13088 13183 13799
intro 13800
dne 13801
mp 13085 2137 13802
intro 13803
gen 13804
mp 238 2137 13805
intro 13806
dne 13807
intro 13808
intro 13809
intro 13810
intro 13811
gen 13812
gen 13813
gen 13814
gen 13815
mp 1201 13075 13816
intro 13817
* 886 69
= 13819 1
* 117 83
* 117 69
* 132 13822
= 13823 1
* 117 11513
* 151 153
= 1 13826
spec 6210 70 6217
refl 1159
law 13829
subst 13827 1159 13825 13828 13830
= 13823 721
= 13822 1
* 17 153
= 1 13834
= 13834 1
= 13834 70
refl 11513
law 13838
subst 13837 70 822 12640 13839
subst 13836 13018 12882 13039 13840
subst 13835 11513 12882 13841 13839
* 17 64
= 13421 1
* 1 69
= 13430 59
refl 13845
law 13847
subst 13846 69 3879 3882 13848
* 822 5
spec 12634 5 12635
* 70 5
= 13438 822
refl 13852
law 13854
subst 13853 70 822 12640 13855
= 1 13438
spec 6195 5 12645
subst 13857 13852 13843 13858 13855
subst 13844 13852 13850 13856 13859
subst 13844 13850 13845 13851 13860
subst 13844 13845 12882 13849 13861
= 13822 1104
refl 83
law 13864
subst 13863 59 64 12615 13865
subst 13833 13843 12882 13862 13866
subst 13833 12882 11513 13842 13867
refl 13821
law 13869
subst 13832 83 11513 13868 13870
subst 13824 13825 1159 13831 13871
spec 11909 59 11910
subst 13820 13821 1159 13872 13873
gen 13874
gen 13875
gen 13876
gen 13877
mp 1164 13818 13878
intro 13879
spec 880 1 2137
mp 587 13881 2137
* 173 1
* 17 12521
s 13884
= 13883 13885
imp 13886 89
all 13887
imp 13888 89
s 59
* 6 13890
= 13891 1151
spec 13887 13890 2137
s 64
* 198 13894
* 1 1
* 1 13896
s 13897
= 13895 13898
subst 1809 5 198 2137 3296
* 6 5
s 13901
* 8181 13902
= 13903 1
+ 13896 13897
+ 13896 13905
+ 13896 13906
+ 1 13907
+ 1 13908
+ 1 13909
+ 51 13910
+ 51 13911
* 198 198
* 198 13913
s 13914
* 6 6
* 6 13916
s 13917
= 1 13918
= 13918 1
+ 13911 51
+ 1149 1150
+ 1149 13922
+ 1149 13923
+ 5 13924
+ 5 13925
+ 5 13926
+ 51 13927
+ 13928 51
= 13929 1
+ 13910 51
+ 51 13931
+ 13927 51
+ 51 13933
= 13934 435
= 13933 1
+ 51 13909
+ 1 13937
spec 12030 13909 12032
+ 13909 51
+ 1 13940
+ 13926 51
+ 5 13942
= 13943 8
= 13942 1
+ 51 13908
+ 1 13946
spec 12030 13908 12032
+ 13908 51
+ 1 13949
+ 13925 51
+ 5 13951
= 13952 8
= 13951 1
+ 51 13907
+ 1 13955
spec 12030 13907 12032
+ 13907 51
+ 1 13958
+ 13924 51
+ 5 13960
= 13961 8
= 13960 1
+ 51 13906
+ 13896 13964
+ 1149 435
+ 1149 1
+ 51 13967
= 13966 13968
+ 12521 8
+ 12521 1
+ 5 13971
= 13970 13972
all 13973
spec 34 13896 2137
spec 13974 51 13975
spec 13969 13906 13976
+ 13906 51
+ 13896 13978
+ 13923 51
+ 1149 13980
= 13981 13967
= 13980 1
+ 51 13905
+ 13896 13984
spec 13969 13905 13976
+ 13905 51
+ 13896 13987
+ 13922 51
+ 1149 13989
= 13990 13967
= 13989 1
+ 51 13897
+ 13896 13993
spec 13969 13897 13976
+ 13897 51
+ 13896 13996
+ 1150 51
+ 1149 13998
= 13999 13967
+ 1150 1
+ 1 1150
= 14001 14002
spec 15 13897 2137
spec 14003 51 14004
refl 13997
law 14006
subst 14000 13996 13993 14005 14007
+ 13922 1
+ 1149 14001
= 14009 14010
+ 12521 5
+ 14012 1
= 14013 13970
all 14014
spec 23 13896 2137
spec 14015 13897 14016
spec 14011 51 14017
subst 13992 13997 13994 14008 14018
subst 13992 13994 13984 13995 14019
refl 13988
law 14021
subst 13991 13987 13984 14020 14022
+ 13923 1
+ 1149 14009
= 14024 14025
spec 14015 13905 14016
spec 14026 51 14027
subst 13983 13988 13985 14023 14028
subst 13983 13985 13964 13986 14029
refl 13979
law 14031
subst 13982 13978 13964 14030 14032
+ 13924 1
+ 1149 14024
= 14034 14035
spec 14015 13906 14016
spec 14036 51 14037
subst 13963 13979 13965 14033 14038
subst 13963 13965 13955 13977 14039
refl 13959
law 14041
subst 13962 13958 13955 14040 14042
+ 13925 1
+ 5 14034
= 14044 14045
spec 22 13907 10543
spec 14046 51 14047
subst 13954 13959 13956 14043 14048
subst 13954 13956 13946 13957 14049
refl 13950
law 14051
subst 13953 13949 13946 14050 14052
+ 13926 1
+ 5 14044
= 14054 14055
spec 22 13908 10543
spec 14056 51 14057
subst 13945 13950 13947 14053 14058
subst 13945 13947 13937 13948 14059
refl 13941
law 14061
subst 13944 13940 13937 14060 14062
+ 13927 1
+ 5 14054
= 14064 14065
spec 22 13909 10543
spec 14066 51 14067
subst 13936 13941 13938 14063 14068
subst 13936 13938 13911 13939 14069
refl 13932
law 14071
subst 13935 13931 13911 14070 14072
+ 13928 1
+ 51 14064
= 14074 14075
spec 12570 13910 12571
spec 14076 51 14077
subst 13930 13932 13912 14073 14078
s 13911
= 1 13929
+ 13911 0
s 14082
+ 13928 0
s 14084
= 14085 198
add0 13911
law 14087
refl 14083
law 14089
subst 14086 14082 13911 14088 14090
addS 13911 0
law 14092
subst 13930 14083 14080 14091 14093
refl 13921
law 14095
subst 14081 13921 14080 14094 14096
= 13918 198
= 13917 1
+ 1 13896
+ 1 14100
+ 51 14101
* 435 14102
+ 5 1149
+ 5 14104
+ 51 14105
* 10758 14106
= 14107 1
+ 1 13906
+ 14102 14109
+ 5 13923
+ 14106 14111
= 14112 1
+ 14101 14109
+ 51 14114
+ 14105 14111
+ 51 14116
= 14117 435
= 14116 1
+ 14100 14109
+ 1 14120
+ 14104 14111
+ 5 14122
= 14123 8
= 14122 1
+ 13896 14109
+ 1 14126
+ 1149 14111
+ 5 14128
= 14129 8
+ 1149 8
+ 5 13967
= 14131 14132
spec 13974 1 13975
spec 14133 13906 14134
refl 14127
law 14136
subst 14130 14126 13908 14135 14137
+ 14104 1
= 14139 14132
spec 22 13896 10543
spec 14140 14109 14141
subst 14125 14127 13909 14138 14142
refl 14121
law 14144
subst 14124 14120 13909 14143 14145
+ 14105 1
+ 5 14139
= 14147 14148
spec 22 14100 10543
spec 14149 14109 14150
subst 14119 14121 13910 14146 14151
refl 14115
law 14153
subst 14118 14114 13910 14152 14154
+ 14106 1
+ 51 14147
= 14156 14157
spec 12570 14101 12571
spec 14158 14109 14159
subst 14113 14115 13911 14155 14160
* 51 14102
* 1 14102
+ 14162 14163
* 51 14106
* 5 14106
+ 14165 14166
= 14167 1
+ 14102 14163
+ 14106 14166
= 14170 14156
= 14166 1
* 1 14101
+ 52 14173
* 5 14105
+ 10595 14175
= 14176 1
+ 1 14173
+ 5 14175
= 14179 8
= 14175 1
* 1 14100
+ 13896 14182
* 5 14104
+ 1149 14184
= 14185 13967
* 5 8
+ 1149 59
= 14187 14188
spec 73 1 10648
spec 14189 13896 14190
refl 14183
law 14192
subst 14186 14182 13905 14191 14193
spec 14189 14100 14190
subst 14181 14183 13906 14194 14195
refl 14178
law 14197
subst 14180 14173 13906 14196 14198
+ 1 14175
= 14176 14200
refl 14174
law 14202
subst 14201 52 1 4350 14203
subst 14177 14178 14109 14199 14204
spec 10662 14101 10663
subst 14172 14174 14109 14205 14206
refl 14169
law 14208
subst 14171 14163 14109 14207 14209
+ 1 14166
= 14167 14211
= 14165 1
* 51 14101
+ 12687 14214
* 51 14105
+ 12687 14216
= 14217 1
+ 51 14214
+ 51 14216
= 14220 435
= 14216 1
* 51 14100
+ 55 14223
* 51 14104
+ 363 14225
= 14226 1
+ 1 14223
+ 5 14225
= 14229 8
= 14225 1
* 51 13896
+ 55 14232
* 51 1149
+ 363 14234
= 14235 1
+ 1 14232
+ 5 14234
= 14238 8
spec 56 13896 2137
refl 14237
law 14241
subst 14239 14232 13896 14240 14242
+ 1 14234
= 14235 14244
refl 14233
law 14246
subst 14245 55 1 11133 14247
subst 14236 14237 14100 14243 14248
spec 11998 1 11999
spec 11997 13896 14250
subst 14231 14233 14100 14249 14251
refl 14228
law 14253
subst 14230 14223 14100 14252 14254
+ 1 14225
= 14226 14256
refl 14224
law 14258
subst 14257 55 1 11133 14259
subst 14227 14228 14101 14255 14260
spec 11997 14100 14250
subst 14222 14224 14101 14261 14262
refl 14219
law 14264
subst 14221 14214 14101 14263 14265
+ 1 14216
= 14217 14267
refl 14215
law 14269
subst 14268 12687 51 12702 14270
subst 14218 14219 14102 14266 14271
spec 12709 14101 12710
subst 14213 14215 14102 14272 14273
refl 14164
law 14275
subst 14212 14162 14102 14274 14276
subst 14168 14169 14110 14210 14277
spec 10762 1 10763
spec 10761 14102 14279
subst 14108 14164 14110 14278 14280
subst 14108 14110 13911 14161 14281
* 435 13913
* 10758 13916
= 14284 10759
= 13916 1
* 435 435
* 10758 10758
= 14288 1
+ 435 14100
spec 12569 14100 13149
* 1 435
+ 12707 14292
* 51 10758
* 5 10758
+ 14294 14295
= 14296 1
+ 435 14292
+ 10758 14295
= 14299 12568
= 14295 1
+ 52 13896
+ 10595 1149
+ 1 1149
= 14303 14304
refl 14302
law 14306
subst 14305 52 1 4350 14307
spec 10662 1 10663
subst 14301 14302 14100 14308 14309
refl 14298
law 14311
subst 14300 14292 14100 14310 14312
+ 1 14295
= 14296 14314
= 14294 1
+ 12687 363
= 14317 1
+ 51 55
+ 51 363
= 14320 435
refl 14319
law 14322
subst 14321 55 1 11133 14323
+ 1 363
= 14317 14325
refl 12708
law 14327
subst 14326 12687 51 12702 14328
subst 14318 14319 435 14324 14329
spec 12709 1 12710
subst 14316 12708 435 14330 14331
refl 14293
law 14333
subst 14315 12707 435 14332 14334
subst 14297 14298 14290 14313 14335
spec 10761 435 14279
subst 14289 14293 14290 14336 14337
subst 14289 14290 14102 14291 14338
* 435 198
* 10758 6
= 14341 10759
refl 14340
law 14343
subst 14342 198 435 13172 14344
* 1 6
= 13916 14346
refl 13913
law 14348
subst 14347 198 435 13172 14349
subst 14286 14340 14287 14345 14350
subst 14286 14287 14102 14339 14351
refl 14283
law 14353
subst 14285 13913 14102 14352 14354
* 1 13916
= 13917 14356
refl 13914
law 14358
subst 14357 198 435 13172 14359
subst 14099 14283 14103 14355 14360
subst 14099 14103 13911 14282 14361
refl 13915
law 14363
subst 14098 13914 13911 14362 14364
subst 13920 14080 13921 14097 14365
subst 13920 13921 13912 14079 14366
subst 13919 13915 13912 14367 14364
+ 51 435
+ 51 14100
* 14369 14370
+ 51 10758
+ 51 14104
* 14372 14373
= 14374 1
+ 1 14109
+ 51 14376
+ 14370 14377
+ 5 14111
+ 51 14379
+ 14373 14380
= 14381 1
+ 14100 14377
+ 51 14383
+ 14104 14380
+ 51 14385
= 14386 435
= 14385 1
+ 13896 14377
+ 1 14389
+ 1149 14380
+ 5 14391
= 14392 8
= 14391 1
+ 13896 14376
+ 51 14395
+ 1149 14379
+ 51 14397
= 14398 435
= 14397 1
spec 14133 14109 14134
subst 14400 14127 13909 14138 14401
refl 14396
law 14403
subst 14399 14395 13909 14402 14404
spec 13969 14376 13976
subst 14394 14396 13937 14405 14406
refl 14390
law 14408
subst 14393 14389 13937 14407 14409
spec 14140 14377 14141
subst 14388 14390 13938 14410 14411
subst 14388 13938 13911 13939 14412
refl 14384
law 14414
subst 14387 14383 13911 14413 14415
+ 14373 1
+ 51 14139
= 14417 14418
spec 12570 14100 12571
spec 14419 14377 14420
subst 14382 14384 13912 14416 14421
* 51 14370
* 435 14370
+ 14423 14424
* 51 14373
* 10758 14373
+ 14426 14427
= 14428 1
+ 14370 14424
+ 14373 14427
= 14431 14417
= 14427 1
+ 1 13905
+ 14370 14434
+ 5 13922
+ 14373 14436
= 14437 1
+ 14100 14434
+ 51 14439
+ 14104 14436
+ 51 14441
= 14442 435
= 14441 1
+ 13896 14434
+ 1 14445
+ 1149 14436
+ 5 14447
= 14448 8
spec 14133 13905 14134
refl 14446
law 14451
subst 14449 14445 14109 14450 14452
spec 14140 14434 14141
subst 14444 14446 14376 14453 14454
refl 14440
law 14456
subst 14443 14439 14376 14455 14457
spec 14419 14434 14420
subst 14438 14440 14377 14458 14459
* 1 14370
+ 14423 14461
* 5 14373
+ 14426 14463
= 14464 1
+ 14370 14461
+ 14373 14463
= 14467 14417
= 14463 1
+ 52 14182
+ 10595 14184
= 14471 1
+ 1 14182
+ 5 14184
= 14474 8
refl 14473
law 14476
subst 14475 14182 13905 14191 14477
+ 1 14184
= 14471 14479
refl 14470
law 14481
subst 14480 52 1 4350 14482
subst 14472 14473 14434 14478 14483
spec 10662 14100 10663
subst 14469 14470 14434 14484 14485
refl 14466
law 14487
subst 14468 14461 14434 14486 14488
+ 1 14463
= 14464 14490
= 14426 1
+ 12687 14223
+ 12687 14225
= 14494 1
+ 51 14223
+ 51 14225
= 14497 435
refl 14496
law 14499
subst 14498 14223 14100 14252 14500
= 14494 14256
refl 14493
law 14503
subst 14502 12687 51 12702 14504
subst 14495 14496 14370 14501 14505
spec 12709 14100 12710
subst 14492 14493 14370 14506 14507
refl 14462
law 14509
subst 14491 14423 14370 14508 14510
subst 14465 14466 14435 14489 14511
spec 10761 14370 14279
subst 14433 14462 14435 14512 14513
subst 14433 14435 14377 14460 14514
refl 14430
law 14516
subst 14432 14424 14377 14515 14517
+ 1 14427
= 14428 14519
refl 14425
law 14521
subst 14520 14423 14370 14508 14522
subst 14429 14430 14378 14518 14523
* 14372 1
+ 55 10759
= 14525 14526
spec 10762 435 10763
spec 14527 14370 14528
subst 14375 14425 14378 14524 14529
subst 14375 14378 13912 14422 14530
* 198 1
s 14532
* 14369 14533
* 14372 13902
= 14535 14525
= 13902 1
+ 14100 51
+ 14104 51
= 14539 1
+ 51 13896
+ 1 14541
spec 12030 13896 12032
+ 13896 51
+ 1 14544
+ 1149 51
+ 5 14546
= 14547 8
= 13967 14304
spec 15 13896 2137
spec 14549 51 14550
refl 14545
law 14552
subst 14548 14544 14541 14551 14553
spec 14140 51 14141
subst 14540 14545 14542 14554 14555
subst 14540 14542 14370 14543 14556
s 14100
= 1 14539
+ 14100 0
s 14560
+ 14104 0
s 14562
= 14563 198
add0 14100
law 14565
refl 14561
law 14567
subst 14564 14560 14100 14566 14568
addS 14100 0
law 14570
subst 14540 14561 14558 14569 14571
refl 14538
law 14573
subst 14559 14538 14558 14572 14574
= 13902 198
= 13901 1
* 435 1
* 10758 5
= 14579 1
+ 55 13896
+ 363 1149
= 14582 14304
refl 14581
law 14584
subst 14583 55 1 11133 14585
spec 10761 1 14279
subst 14580 14581 14100 14586 14587
= 13901 64
refl 14532
law 14590
subst 14589 198 435 13172 14591
subst 14577 14578 14100 14588 14592
refl 14533
law 14594
subst 14576 14532 14100 14593 14595
subst 14537 14558 14538 14575 14596
subst 14537 14538 14370 14557 14597
refl 14534
law 14599
subst 14536 14533 14370 14598 14600
* 1 13902
= 13903 14602
s 198
= 8181 1
+ 435 51
+ 10758 51
= 14607 1
+ 51 13153
+ 51 13124
= 14610 435
refl 14609
law 14612
subst 14611 13153 435 13155 14613
spec 12569 51 13149
subst 14608 14609 14369 14614 14615
s 435
= 1 14607
+ 435 0
s 14619
+ 10758 0
s 14621
= 14622 198
add0 435
law 14624
refl 14620
law 14626
subst 14623 14619 435 14625 14627
addS 435 0
law 14629
subst 14608 14620 14617 14628 14630
refl 14606
law 14632
subst 14618 14606 14617 14631 14633
= 8181 198
refl 14604
law 14636
subst 14635 198 435 13172 14637
subst 14605 14617 14606 14634 14638
subst 14605 14606 14369 14616 14639
* 14604 14533
refl 14641
law 14642
subst 14603 14604 14369 14640 14643
subst 13904 14534 14371 14601 14644
subst 13904 14371 13912 14531 14645
subst 13904 13912 13915 14368 14646
subst 13899 198 5 13900 14647
mp 13892 13893 14648
intro 14649
mp 13889 2137 14650
intro 14651
gen 14652
mp 201 13882 14653
intro 14654
dne 14655
intro 14656
gen 14657
mp 1157 13880 14658
intro 14659
= 8 266
imp 14661 89
all 14662
imp 14663 89
imp 14664 1134
imp 587 14665
all 14666
imp 14667 1138
imp 14668 89
imp 14669 89
imp 587 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 1146 14675
all 14676
imp 221 89
all 14678
imp 14679 89
imp 14680 1134
imp 587 14681
all 14682
imp 14683 205
imp 14684 89
imp 14685 89
imp 587 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
ind 1146
= 59 173
imp 14693 89
all 14694
imp 14695 89
imp 14680 14696
imp 587 14697
all 14698
imp 107 89
imp 14699 14700
imp 14701 89
imp 14702 89
imp 439 14703
imp 14704 89
spec 14689 198 2137
mp 439 2137 13090
= 435 0
imp 14708 89
all 14709
imp 14710 89
spec 186 0 2137
spec 4323 1 4324
spec 4322 0 14713
mp 587 14714 2137
mp 14680 14715 2137
mp 14711 14712 14716
intro 14717
dne 14718
intro 14719
intro 14720
gen 14721
mp 14699 2137 14722
mp 107 14723 9896
intro 14724
mp 14702 14707 14725
intro 14726
mp 14705 14706 14727
intro 14728
mp 14691 14692 14729
= 8 243
imp 14731 89
all 14732
imp 14733 89
imp 14734 1134
imp 587 14735
all 14736
imp 1332 89
imp 14737 14738
imp 14739 89
imp 14740 89
imp 587 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
* 5 173
= 435 14747
imp 14748 89
all 14749
imp 14750 89
* 17 266
= 59 14752
imp 14753 89
all 14754
imp 14755 89
imp 14664 14756
imp 587 14757
all 14758
= 118 14747
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 14759 14764
imp 14765 89
imp 14766 89
imp 14751 14767
imp 14768 89
spec 14744 14346 2137
= 435 173
imp 14771 89
all 14772
imp 14773 89
spec 594 1 2137
spec 593 6 14775
mp 587 14776 2137
spec 439 5 2137
mp 14774 14777 14778
mp 14751 2137 14779
= 1 173
imp 14781 89
= 70 117
imp 14783 89
all 14784
imp 14785 89
= 70 153
imp 14787 89
all 14788
imp 14789 89
imp 14786 14790
spec 1115 1 2137
spec 1114 5 14792
spec 14791 173 14793
imp 1172 1216
imp 587 14795
spec 14796 1 2137
mp 587 14797 2137
spec 1117 17 12403
spec 214 173 12401
mp 14664 14800 2137
mp 14782 14801 2137
mp 283 14799 14802
mp 1130 14798 14803
mp 1134 14794 14804
mp 14756 2137 14805
intro 14806
= 64 14747
spec 14754 5 2137
= 822 14752
subst 2142 1 173 2137 4336
* 1 266
= 271 14812
spec 66 173 2137
spec 14813 5 14814
subst 14810 173 1 14811 14815
mp 14808 14809 14816
intro 14817
mp 14756 2137 14818
intro 14819
mp 14782 14807 14820
intro 14821
dne 14822
intro 14823
intro 14824
gen 14825
mp 14759 2137 14826
= 8 14747
imp 14828 89
all 14829
imp 14830 89
spec 4492 1 4493
spec 10059 14346 14832
mp 126 14833 2137
spec 1125 1 2137
spec 1124 6 14835
mp 14774 14836 14778
mp 14831 14834 14837
mp 14763 14827 14838
intro 14839
mp 14766 14780 14840
intro 14841
mp 14769 14770 14842
intro 14843
intro 14844
mp 126 2137 2137
intro 14846
intro 14847
mp 1139 2137 14848
intro 14849
dne 14850
mp 126 14845 14851
intro 14852
mp 1137 2137 2137
intro 14854
intro 14855
mp 1139 2137 14856
intro 14857
dne 14858
mp 1137 14853 14859
intro 14860
mp 1140 2137 2137
intro 14862
intro 14863
mp 1142 2137 14864
intro 14865
dne 14866
mp 1140 14861 14867
intro 14868
mp 1142 2137 3067
intro 14870
dne 14871
mp 587 14869 14872
intro 14873
mp 1143 14874 2137
mp 14746 2137 14875
intro 14876
gen 14877
mp 1145 2137 14878
intro 14879
dne 14880
intro 14881
gen 14882
mp 14677 14730 14883
gen 14884
mp 1148 14660 14885
intro 14886
+ 10598 1
= 14888 69
imp 14889 89
all 14890
imp 14891 89
= 25 10598
imp 14893 89
all 14894
imp 14895 89
= 118 11401
imp 14897 89
all 14898
imp 14899 89
+ 11401 1
= 14901 5
imp 14902 89
all 14903
imp 14904 89
imp 14905 126
imp 14900 14906
spec 10060 10595 10061
spec 14907 59 14908
= 5 10595
imp 903 126
spec 115 5 2137
spec 14911 10595 14912
= 1 10598
refl 10595
law 14915
subst 14914 10595 5 6815 14916
mp 14910 14913 14917
mp 14896 14909 14918
= 14901 153
imp 14920 89
all 14921
imp 14922 89
imp 587 14923
imp 12219 14924
= 152 896
imp 14926 89
all 14927
imp 14928 89
imp 113 14929
imp 10106 14930
all 14931
+ 6223 1
= 14933 153
imp 14934 89
all 14935
imp 14936 89
imp 113 14937
imp 4863 14938
all 14939
all 14940
spec 162 5 2137
spec 14941 5 14942
spec 14932 51 14943
spec 14925 1 14944
mp 9225 14945 9227
mp 587 14946 2137
mp 14892 14919 14947
intro 14948
gen 14949
gen 14950
mp 1126 14887 14951
intro 14952
+ 7107 1
= 14954 13124
imp 14955 89
all 14956
imp 14957 89
= 7162 18
imp 14959 89
all 14960
imp 14961 89
imp 14962 1608
all 14963
spec 171 5 2137
spec 14964 1 14965
spec 169 51 14966
= 174 13124
imp 14968 89
all 14969
imp 14970 89
= 14954 173
imp 14972 89
all 14973
imp 14974 89
+ 7112 1
= 14976 266
imp 14977 89
all 14978
imp 14979 89
= 14976 5
imp 14981 89
all 14982
imp 14983 89
imp 7926 14984
imp 14980 14985
+ 7149 1
= 14987 17
imp 14988 89
all 14989
imp 14990 89
= 14987 5
imp 14992 89
all 14993
imp 14994 89
imp 113 14995
imp 14991 14996
all 14997
spec 130 13124 2137
spec 14998 6 14999
spec 14986 13153 15000
= 13124 6
imp 13127 14984
spec 115 13124 2137
spec 15003 6 15004
refl 6
law 15006
subst 14781 6 10758 13142 15007
subst 13127 10758 6 15008 13125
mp 15002 15005 15009
mp 14975 15001 15010
= 7 13124
imp 15012 89
all 15013
imp 15014 89
= 406 173
imp 15016 89
all 15017
imp 15018 89
imp 191 7926
imp 15019 15020
spec 9288 198 9289
spec 15021 13153 15022
mp 178 15023 2137
= 198 13153
imp 13152 191
spec 115 198 2137
spec 15026 13153 15027
subst 13156 13153 435 13155 13170
subst 13152 435 13153 15029 13172
mp 15025 15028 15030
mp 15015 15024 15031
mp 14971 15011 15032
mp 14958 14967 15033
intro 15034
gen 15035
gen 15036
mp 1119 14953 15037
intro 15038
= 721 924
imp 15040 89
all 15041
imp 15042 89
* 117 64
= 15044 69
spec 15041 64 2137
* 132 3879
= 15047 1
* 1104 5
* 896 17
= 15050 822
refl 15049
law 15052
subst 15051 1104 17 2137 15053
= 1 15050
spec 7029 5 7030
subst 15055 15049 15044 15056 15053
subst 15048 15049 69 15054 15057
mp 15045 15046 15058
intro 15059
mp 15043 2137 15060
intro 15061
gen 15062
mp 1107 2137 15063
intro 15064
dne 15065
intro 15066
gen 15067
gen 15068
gen 15069
mp 1116 15039 15070
intro 15071
= 51 370
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 368 15077
imp 15078 89
= 51 305
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 303 15084
imp 15085 89
s 6183
+ 15087 1
= 15088 388
imp 15089 89
all 15090
imp 15091 89
+ 393 6183
= 51 15093
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 15092 15098
imp 15099 89
imp 15086 15100
imp 381 15101
all 15102
all 15103
imp 15079 89
imp 15104 15105
imp 15106 89
imp 15107 89
imp 15079 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
spec 1100 51 2137
s 12687
= 362 15115
imp 15116 89
all 15117
imp 15118 89
* 1 15115
+ 15120 51
= 51 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15119 15126
imp 15127 89
* 173 51
s 15129
= 7 15130
imp 15131 89
all 15132
imp 15133 89
* 1 15130
+ 15135 5
= 51 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15134 15141
imp 15142 89
s 6188
+ 15144 1
* 386 51
s 15146
= 15145 15147
imp 15148 89
all 15149
imp 15150 89
* 1 15147
+ 15152 6188
= 51 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15151 15158
imp 15159 89
imp 15143 15160
imp 381 15161
all 15162
all 15163
imp 15128 89
imp 15164 15165
imp 15166 89
imp 15167 89
imp 15128 15168
imp 15169 89
spec 15111 51 2137
+ 361 0
= 15172 15115
spec 15117 0 2137
= 15172 1
+ 51 51
= 1 15115
= 15115 1
= 1 15176
= 15176 1
+ 51 0
s 15181
= 15182 198
add0 51
law 15184
refl 15182
law 15186
subst 15183 15181 51 15185 15187
addS 51 0
law 15189
subst 15180 15182 361 15188 15190
refl 15176
law 15192
subst 15179 15176 361 15191 15193
= 15115 198
refl 15115
law 15196
subst 15195 12687 51 12702 15197
subst 15178 361 15176 15194 15198
subst 15177 15115 15176 15199 15197
+ 15176 0
add0 15176
law 15202
= 15172 13158
refl 15172
law 15205
subst 15204 361 15176 15194 15206
subst 15175 15201 15176 15203 15207
subst 15175 15176 15115 15200 15208
mp 15173 15174 15209
intro 15210
mp 15119 2137 15211
* 0 15115
+ 15213 51
= 51 15214
spec 15123 0 2137
= 1 15214
= 15214 1
+ 0 51
spec 3 51 2137
= 15214 13153
= 15213 1
* 0 15176
spec 49 15176 2137
= 15213 48
refl 15213
law 15226
subst 15225 15115 15176 15199 15227
subst 15222 15223 0 15224 15228
refl 15214
law 15230
subst 15221 15213 0 15229 15231
subst 15218 15219 51 15220 15232
subst 15217 15214 51 15233 15231
mp 15215 15216 15234
intro 15235
mp 15125 15212 15236
intro 15237
mp 15128 2137 15238
mp 15164 2137 9301
mp 15128 15240 15238
intro 15241
mp 15167 15239 15242
intro 15243
mp 15170 15171 15244
intro 15245
mp 15113 15114 15246
intro 15247
gen 15248
mp 1103 15072 15249
intro 15250
imp 1699 656
imp 2149 656
imp 5587 2152
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15258 2267
imp 15259 89
imp 15260 89
imp 15253 15261
imp 15262 89
imp 15263 89
imp 15252 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 2259 15269
imp 2280 789
imp 15271 89
imp 15270 15272
imp 15273 89
imp 708 2252
imp 15274 15275
imp 4566 2202
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15281 2401
imp 15282 89
imp 15283 89
imp 3262 15284
imp 15285 89
imp 15286 89
imp 4551 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 1983 15292
imp 2051 743
imp 15294 89
imp 15293 15295
imp 15296 89
imp 4248 1976
imp 15297 15298
all 15299
imp 2503 654
imp 708 2557
imp 15302 89
imp 15303 89
all 15304
imp 15305 89
imp 2567 726
imp 719 15307
imp 15308 89
imp 15306 15309
imp 15310 89
imp 15311 89
imp 15301 15312
imp 15313 89
imp 15314 89
imp 655 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 649 15320
imp 15321 745
imp 15322 89
imp 628 2489
imp 15323 15324
all 15325
all 15326
spec 878 132 2137
spec 15327 117 15328
spec 15300 17 15329
spec 15276 5 15330
mp 1051 15331 2137
mp 776 15332 2137
= 69 245
= 1104 382
= 938 382
imp 15336 89
imp 923 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 919 15342
imp 15343 89
imp 937 15344
imp 15345 89
= 925 382
imp 15347 89
imp 923 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 919 15353
imp 15354 89
imp 915 15355
imp 15356 89
+ 886 1
= 15358 469
imp 15359 89
imp 895 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 1168 15365
imp 15366 89
imp 790 15367
imp 15368 89
= 897 469
imp 15370 89
imp 895 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 1168 15376
imp 15377 89
imp 3729 15378
imp 15379 89
imp 15380 903
imp 15369 15381
= 14933 521
imp 15383 89
imp 10340 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 9370 15389
imp 15390 89
imp 1762 15391
imp 15392 89
imp 656 196
+ 6211 1
= 15395 521
imp 15396 89
imp 10340 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 9370 15402
imp 15403 89
imp 15394 15404
imp 15405 89
imp 15406 109
imp 15393 15407
all 15408
= 925 662
imp 15410 89
imp 923 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 919 15416
imp 15417 89
imp 915 15418
imp 15419 89
= 938 662
imp 15421 89
imp 923 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 919 15427
imp 15428 89
imp 937 15429
imp 15430 89
imp 15431 109
imp 15420 15432
all 15433
all 15434
spec 954 245 2137
spec 15435 17 15436
spec 15409 5 15437
spec 15382 1 15438
mp 15357 15439 2137
+ 70 0
= 15441 245
imp 15442 89
imp 919 15443
imp 15444 89
= 152 469
imp 15446 89
imp 895 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 1168 15452
imp 15453 89
imp 1903 15454
imp 15455 89
imp 15339 15456
imp 15373 15393
all 15458
imp 2621 15420
all 15460
all 15461
spec 968 245 2137
spec 15462 17 15463
spec 15459 1 15464
spec 15457 0 15465
imp 1988 982
imp 2199 982
imp 3409 2202
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15473 2401
imp 15474 89
imp 15475 89
imp 15468 15476
imp 15477 89
imp 15478 89
imp 15467 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 1983 15484
imp 2051 656
imp 15486 89
imp 15485 15487
imp 15488 89
imp 1018 587
imp 15489 15490
imp 5451 2557
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 15496 2576
imp 15497 89
imp 15498 89
imp 15301 15499
imp 15500 89
imp 15501 89
imp 5437 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 2496 15507
imp 2589 743
imp 15509 89
imp 15508 15510
imp 15511 89
imp 5571 587
imp 15512 15513
all 15514
imp 2680 654
imp 708 2714
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 2724 726
imp 719 15522
imp 15523 89
imp 15521 15524
imp 15525 89
imp 15526 89
imp 15516 15527
imp 15528 89
imp 15529 89
imp 655 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 649 15535
imp 15536 745
imp 15537 89
imp 15538 629
all 15539
all 15540
spec 751 245 2137
spec 15541 132 15542
spec 15515 117 15543
spec 15491 17 15544
mp 15274 15545 2137
mp 3918 15546 2137
mp 919 2137 15547
+ 153 0
= 15549 1
subst 4532 70 822 12640 4529
= 15549 13158
refl 15441
law 15553
subst 15552 70 822 12640 15554
subst 15550 12737 822 12743 15555
subst 15550 822 70 15551 15556
subst 15550 70 245 2137 15557
mp 15442 15548 15558
intro 15559
mp 15445 15466 15560
mp 15346 15440 15561
subst 1809 5 1 15562 3296
subst 15335 1 5 15563 2137
mp 15334 2137 15564
intro 15565
gen 15566
mp 6002 15333 15567
intro 15568
dne 15569
intro 15570
intro 15571
intro 15572
gen 15573
gen 15574
gen 15575
gen 15576
gen 15577
mp 1071 15251 15578
intro 15579
= 0 17
spec 3146 17 3147
imp 191 587
imp 14774 15583
spec 4323 198 4324
spec 15584 17 15585
imp 102 439
spec 180 0 2137
spec 15587 1 15588
mp 102 15589 4507
mp 439 15586 15590
mp 959 2137 2137
intro 15592
intro 15593
mp 963 2137 15594
intro 15595
dne 15596
mp 959 15591 15597
mp 919 15582 15598
subst 643 17 0 2137 3656
mp 15581 15599 15600
intro 15601
dne 15602
intro 15603
mp 915 2137 15604
spec 930 1 2137
mp 964 15606 2137
intro 15607
intro 15608
mp 933 15605 15609
intro 15610
intro 15611
gen 15612
gen 15613
gen 15614
gen 15615
mp 969 15580 15616
intro 15617
mp 933 2137 2137
intro 15619
intro 15620
mp 935 2137 15621
intro 15622
dne 15623
imp 15581 89
= 2 117
imp 15626 89
all 15627
imp 15628 89
spec 4504 17 4505
spec 102 17 2137
mp 15629 15630 15631
subst 196 0 17 2137 4510
mp 654 2137 15633
intro 15634
mp 15625 15632 15635
mp 919 15624 15636
= 152 245
imp 15638 89
imp 895 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 1168 15644
imp 15645 89
imp 1903 15646
mp 15645 2137 2137
intro 15648
intro 15649
mp 15647 2137 15650
intro 15651
dne 15652
= 0 117
imp 15654 89
= 2 132
imp 15656 89
all 15657
imp 15658 89
spec 4504 117 4505
spec 102 117 2137
mp 15659 15660 15661
subst 196 0 117 2137 4510
mp 789 2137 15663
intro 15664
mp 15655 15662 15665
mp 1168 15653 15666
= 117 17
imp 15668 192
+ 886 5
= 15670 245
imp 15671 89
imp 1284 15672
imp 15673 89
= 406 382
imp 15675 89
all 15676
imp 15677 89
+ 6168 17
= 15679 382
imp 15680 89
imp 15678 15681
imp 15682 89
+ 1505 1
= 15684 382
imp 15685 89
imp 10340 15686
imp 15687 89
= 132 117
imp 15689 904
imp 15690 89
imp 15688 15691
imp 15683 15692
= 244 469
imp 15694 89
all 15695
imp 15696 89
* 382 245
+ 15698 117
= 15699 469
imp 15700 89
imp 15697 15701
imp 15702 89
+ 7424 1
= 15704 469
imp 15705 89
imp 4953 15706
imp 15707 89
= 245 5
imp 3410 89
imp 15709 15710
imp 15711 89
imp 15708 15712
imp 15703 15713
all 15714
* 469 382
+ 15716 17
= 15717 521
imp 15718 89
imp 9072 15719
imp 15720 89
= 7 521
imp 15722 89
all 15723
imp 15724 89
* 469 5
+ 15726 1
= 15727 521
imp 15728 89
imp 15725 15729
imp 15730 89
= 382 5
imp 15732 904
imp 15733 89
imp 15731 15734
imp 15721 15735
all 15736
all 15737
+ 6459 17
= 15739 662
imp 15740 89
imp 7939 15741
imp 15742 89
= 7 662
imp 15744 89
all 15745
imp 15746 89
+ 13726 1
= 15748 662
imp 15749 89
imp 15747 15750
imp 15751 89
imp 15752 906
imp 15743 15753
all 15754
all 15755
all 15756
= 887 791
imp 15758 89
imp 885 15759
imp 15760 89
= 897 791
imp 15762 89
imp 895 15763
imp 15764 89
imp 15765 906
imp 15761 15766
all 15767
all 15768
all 15769
all 15770
spec 913 245 2137
spec 15771 132 15772
spec 15757 117 15773
spec 15738 5 15774
spec 15715 17 15775
spec 15693 1 15776
mp 15674 15777 2137
mp 15641 15778 2137
mp 15668 2137 2137
intro 15780
intro 15781
mp 15669 15779 15782
intro 15783
dne 15784
intro 15785
mp 15638 2137 2137
intro 15787
intro 15788
mp 15640 2137 15789
intro 15790
dne 15791
mp 15638 15786 15792
intro 15793
mp 895 2137 2137
intro 15795
intro 15796
mp 15640 2137 15797
intro 15798
dne 15799
mp 895 15794 15800
intro 15801
mp 15641 15802 2137
mp 15668 2137 15803
intro 15804
gen 15805
mp 15643 15667 15806
intro 15807
dne 15808
intro 15809
mp 926 2137 2137
intro 15811
intro 15812
mp 928 2137 15813
intro 15814
dne 15815
mp 926 15810 15816
intro 15817
mp 923 2137 2137
intro 15819
intro 15820
mp 928 2137 15821
intro 15822
dne 15823
mp 923 15818 15824
intro 15825
mp 929 15826 2137
mp 37 2137 15827
intro 15828
gen 15829
mp 931 15637 15830
intro 15831
dne 15832
mp 109 2137 15833
intro 15834
mp 937 2137 2137
intro 15836
intro 15837
mp 948 2137 15838
intro 15839
dne 15840
mp 654 15841 2137
subst 2142 1 0 15842 4336
mp 935 2137 5330
intro 15844
dne 15845
mp 654 15846 2137
subst 903 0 1 15843 15847
mp 109 2137 15848
intro 15849
mp 1576 15835 15850
intro 15851
dne 15852
intro 15853
intro 15854
gen 15855
gen 15856
gen 15857
gen 15858
mp 955 15618 15859
intro 15860
= 245 198
imp 15862 89
all 15863
spec 880 132 2137
imp 9285 587
imp 10114 15866
spec 4323 173 4324
spec 15867 132 15868
spec 15587 17 15588
mp 15629 15870 15631
mp 10110 15869 15871
mp 885 2137 2137
intro 15873
intro 15874
mp 890 2137 15875
intro 15876
dne 15877
mp 885 15872 15878
mp 9370 15865 15879
= 132 17
imp 902 89
imp 15881 15882
imp 15883 89
= 244 6
imp 15885 89
all 15886
imp 15887 89
* 198 132
+ 15889 117
= 15890 382
imp 15891 89
imp 15888 15892
imp 15893 89
* 198 17
+ 15895 5
= 15896 382
imp 15897 89
imp 178 15898
imp 15899 89
imp 8932 3319
imp 8799 15901
spec 219 132 2137
spec 15902 17 15903
+ 12154 17
= 15905 469
+ 58 132
= 15907 469
imp 15908 1172
imp 15906 15909
imp 15019 15910
= 244 266
imp 15912 89
all 15913
imp 15914 89
+ 13382 117
= 15916 521
+ 13883 245
= 15918 521
imp 15919 209
imp 15917 15920
imp 15915 15921
all 15922
= 2092 243
imp 15924 89
all 15925
imp 15926 89
+ 2093 132
= 15928 662
= 272 662
imp 15930 209
imp 15929 15931
imp 15927 15932
all 15933
all 15934
= 252 791
= 255 791
imp 15937 209
imp 15936 15938
imp 250 15939
all 15940
all 15941
all 15942
= 252 1702
= 255 1702
imp 15945 209
imp 15944 15946
imp 250 15947
all 15948
all 15949
all 15950
all 15951
spec 264 382 2137
spec 15952 1 15953
spec 15943 5 15954
spec 15935 117 15955
spec 15923 17 15956
spec 15911 132 15957
mp 178 15958 2137
mp 15897 15959 2137
mp 15891 15960 2137
mp 4863 15904 15961
= 2092 173
imp 15963 89
all 15964
imp 15965 89
+ 9948 132
= 15967 469
+ 58 17
= 15969 469
imp 15970 8932
imp 15968 15971
imp 15966 15972
= 1948 266
imp 15974 89
all 15975
imp 15976 89
+ 13382 245
= 15978 521
+ 13883 117
= 15980 521
imp 15981 209
imp 15979 15982
imp 15977 15983
all 15984
= 3326 243
imp 15986 89
all 15987
imp 15988 89
+ 2093 382
= 15990 662
imp 15991 15931
imp 15989 15992
all 15993
all 15994
spec 15943 117 15954
spec 15995 5 15996
spec 15985 132 15997
spec 15973 17 15998
mp 15888 15999 2137
mp 15891 16000 2137
mp 15897 16001 2137
mp 5053 15962 16002
mp 15881 2137 16003
+ 15889 5
= 15890 16005
= 10547 42
imp 16007 15881
= 7087 13
imp 16009 15709
all 16010
spec 46 117 2137
spec 16011 5 16012
spec 16008 15889 16013
= 15967 1
= 15905 15969
subst 2253 132 17 16003 9927
refl 15896
law 16018
subst 16016 17 132 16017 16019
= 1 15905
subst 16021 15896 382 2137 16019
subst 8267 15896 16005 16020 16022
subst 16015 382 16005 16023 2137
mp 16006 16014 16024
mp 902 16004 16025
intro 16026
intro 16027
mp 15897 2137 2137
intro 16029
intro 16030
mp 15899 2137 16031
intro 16032
dne 16033
mp 15897 16028 16034
intro 16035
mp 178 2137 2137
intro 16037
intro 16038
mp 15899 2137 16039
intro 16040
dne 16041
mp 178 16036 16042
intro 16043
+ 568 17
= 16045 469
imp 16046 89
imp 7926 16047
imp 16048 89
subst 16049 245 198 2137 2137
mp 15900 16044 16050
intro 16051
mp 15891 2137 2137
intro 16053
intro 16054
mp 15893 2137 16055
intro 16056
dne 16057
mp 15891 16052 16058
intro 16059
mp 15888 2137 2137
intro 16061
intro 16062
mp 15893 2137 16063
intro 16064
dne 16065
mp 15888 16060 16066
intro 16067
= 2092 5
imp 16069 89
all 16070
imp 16071 89
+ 6171 132
= 16073 469
imp 16074 89
imp 16072 16075
imp 16076 89
subst 16077 245 198 2137 2137
mp 15894 16068 16078
mp 15884 2137 16079
intro 16080
gen 16081
mp 15864 15880 16082
intro 16083
dne 16084
intro 16085
intro 16086
gen 16087
gen 16088
gen 16089
gen 16090
gen 16091
gen 16092
mp 914 15861 16093
intro 16094
spec 203 1 2137
mp 587 4310 2137
mp 3144 16097 4337
intro 16098
mp 197 16096 16099
intro 16100
gen 16101
mp 881 16095 16102
intro 16103
imp 381 485
all 16105
all 16106
imp 16107 419
imp 16108 89
imp 16109 89
imp 377 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 6714 431
spec 433 17 2137
spec 16119 1 16120
imp 1284 537
all 16122
all 16123
= 244 2094
imp 16125 89
all 16126
imp 16127 89
+ 2099 132
= 17 16129
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 16128 16134
imp 16135 89
imp 16136 89
imp 16124 16137
imp 16138 89
imp 16139 89
imp 377 16140
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
all 16146
imp 16147 89
mp 744 2137 2137
intro 16149
intro 16150
mp 746 2137 16151
intro 16152
dne 16153
mp 742 16154 2137
subst 16148 5 0 16155 2137
mp 16118 16121 16156
subst 2142 1 51 16157 4336
spec 92 117 2137
subst 973 51 1 16158 16159
mp 641 2137 16160
intro 16161
mp 741 2137 2137
intro 16163
intro 16164
mp 746 2137 16165
intro 16166
dne 16167
mp 649 16168 2137
spec 6001 1 2137
imp 1018 4568
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 1026 840
imp 833 16176
imp 16177 89
imp 16175 16178
imp 16179 89
imp 16180 89
imp 983 16181
imp 16182 89
imp 16183 89
imp 981 16184
imp 16185 89
imp 708 709
imp 16186 16187
imp 5587 5453
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
= 1744 17
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 2158 16198
imp 1743 16199
imp 16200 89
imp 16193 16201
imp 16202 89
imp 16203 89
imp 15253 16204
imp 16205 89
imp 16206 89
imp 15252 16207
imp 16208 89
imp 1018 1019
imp 16209 16210
all 16211
= 822 521
imp 16213 89
imp 4566 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
imp 2208 4578
imp 2029 16220
imp 16221 89
imp 16219 16222
imp 16223 89
imp 16224 89
imp 3262 16225
imp 16226 89
imp 16227 89
imp 4551 16228
imp 16229 89
imp 1776 2151
imp 16230 16231
all 16232
all 16233
imp 5451 824
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 834 5463
imp 2566 16240
imp 16241 89
imp 16239 16242
imp 16243 89
imp 16244 89
imp 790 16245
imp 16246 89
imp 16247 89
imp 5437 16248
imp 16249 89
imp 3962 866
imp 16250 16251
all 16252
all 16253
all 16254
spec 872 117 2137
spec 16255 132 16256
spec 16234 17 16257
spec 16212 1 16258
spec 16188 5 16259
mp 737 16260 2137
mp 776 16261 2137
mp 638 16170 16262
intro 16263
mp 6003 2137 16264
intro 16265
gen 16266
mp 739 16169 16267
intro 16268
dne 16269
mp 641 2137 16270
intro 16271
mp 742 16162 16272
intro 16273
dne 16274
intro 16275
intro 16276
gen 16277
gen 16278
gen 16279
gen 16280
mp 879 16104 16281
intro 16282
imp 810 1556
imp 16284 89
imp 16285 89
imp 377 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 1732 109
imp 2617 16295
imp 2366 3797
imp 16297 89
imp 16298 89
imp 377 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 2393 109
imp 16307 16308
all 16309
imp 4007 109
imp 2912 16311
all 16312
all 16313
spec 781 245 2137
spec 16314 117 16315
spec 16310 1 16316
spec 16296 5 16317
mp 821 16318 2137
mp 16294 16319 2137
subst 1733 1 5 16320 2137
intro 16321
mp 823 2137 2137
intro 16323
intro 16324
mp 825 2137 16325
intro 16326
dne 16327
mp 823 16322 16328
intro 16329
mp 821 2137 2137
intro 16331
intro 16332
mp 825 2137 16333
intro 16334
dne 16335
mp 821 16330 16336
intro 16337
mp 826 16338 2137
mp 5595 2137 16339
intro 16340
gen 16341
mp 828 2137 16342
intro 16343
dne 16344
intro 16345
mp 842 2137 2137
intro 16347
intro 16348
mp 844 2137 16349
intro 16350
dne 16351
mp 842 16346 16352
intro 16353
mp 829 2137 2137
intro 16355
intro 16356
mp 844 2137 16357
intro 16358
dne 16359
mp 829 16354 16360
intro 16361
mp 845 2137 2137
intro 16363
intro 16364
mp 847 2137 16365
intro 16366
dne 16367
mp 845 16362 16368
intro 16369
mp 790 2137 2137
intro 16371
intro 16372
mp 847 2137 16373
intro 16374
dne 16375
mp 790 16370 16376
intro 16377
mp 848 2137 2137
intro 16379
intro 16380
mp 850 2137 16381
intro 16382
dne 16383
mp 848 16378 16384
intro 16385
mp 788 2137 2137
intro 16387
intro 16388
mp 850 2137 16389
intro 16390
dne 16391
mp 788 16386 16392
intro 16393
mp 851 16394 2137
intro 16395
intro 16396
gen 16397
gen 16398
gen 16399
gen 16400
gen 16401
mp 873 16283 16402
intro 16403
= 244 6862
imp 16405 89
all 16406
imp 16407 89
+ 6867 132
= 17 16409
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 16408 16414
imp 16415 89
imp 16416 89
imp 7471 16417
imp 16418 89
imp 16419 89
imp 377 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 7482 109
imp 16428 16429
all 16430
all 16431
imp 780 16432
all 16433
= 244 364
imp 16435 89
all 16436
imp 16437 89
+ 369 132
= 17 16439
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
imp 16438 16444
imp 16445 89
imp 16446 89
imp 16107 16447
imp 16448 89
imp 16449 89
imp 377 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
imp 16118 109
imp 16458 16459
all 16460
all 16461
ind 780
mp 16118 16121 2137
subst 2142 1 51 16464 4336
spec 16119 5 16120
mp 16458 16466 2137
subst 903 51 1 16465 16467
intro 16468
intro 16469
gen 16470
gen 16471
mp 16462 16463 16472
= 17 5234
imp 16474 89
imp 708 16475
imp 16476 89
imp 16477 89
all 16478
= 406 5684
imp 16480 89
all 16481
imp 16482 89
+ 5689 117
= 17 16484
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
imp 16483 16489
imp 16490 89
imp 16491 89
imp 7591 16492
imp 16493 89
imp 16494 89
imp 377 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 1018 6848
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16503 16508
imp 468 807
all 16510
all 16511
imp 16512 505
imp 16513 89
imp 16514 89
imp 377 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 1776 6890
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 16523 16528
all 16529
spec 578 117 2137
spec 16530 17 16531
spec 16509 5 16532
mp 16428 16533 2137
= 17 6171
imp 16535 89
imp 1018 16536
imp 16537 89
imp 16538 89
all 16539
= 244 5684
imp 16541 89
all 16542
imp 16543 89
+ 5689 132
= 17 16545
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 16544 16550
imp 16551 89
imp 16552 89
imp 7591 16553
imp 16554 89
imp 16555 89
imp 377 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
all 16562
imp 16563 89
imp 7655 89
imp 7697 16565
imp 16566 89
imp 16567 89
imp 377 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
imp 5587 6890
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16576 16581
spec 6920 117 6921
spec 16582 5 16583
mp 16564 16584 2137
= 10446 1
mp 16535 2137 2137
intro 16587
intro 16588
mp 16537 2137 16589
intro 16590
dne 16591
subst 643 17 6171 16592 3656
= 10446 6888
imp 5587 903
imp 3374 16595
imp 2636 6368
imp 16597 89
imp 16598 89
imp 377 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 3409 109
imp 16607 16608
all 16609
spec 16610 5 2137
spec 16596 1 16611
= 117 1072
imp 16613 89
imp 3950 16614
mp 3950 2137 2137
intro 16616
intro 16617
mp 16615 2137 16618
intro 16619
dne 16620
mp 3950 16612 16621
mp 1018 2137 2137
intro 16623
intro 16624
mp 16537 2137 16625
intro 16626
dne 16627
mp 1018 16622 16628
refl 1072
law 16630
subst 16594 5 1 16629 16631
subst 16586 6171 17 16593 16632
mp 16613 2137 2137
intro 16634
intro 16635
mp 16615 2137 16636
intro 16637
dne 16638
subst 4843 1072 17 16633 16639
mp 15668 2137 16640
intro 16641
gen 16642
mp 16540 16585 16643
intro 16644
dne 16645
mp 37 2137 16646
intro 16647
gen 16648
mp 16479 16534 16649
intro 16650
dne 16651
intro 16652
intro 16653
gen 16654
gen 16655
intro 16656
gen 16657
mp 16434 16473 16658
gen 16659
mp 782 16404 16660
intro 16661
spec 439 0 2137
subst 587 51 1 16158 16663
mp 587 2137 16664
intro 16665
mp 637 2137 2137
intro 16667
intro 16668
mp 648 2137 16669
intro 16670
dne 16671
mp 637 4328 16672
mp 919 4314 16673
spec 4313 5 16674
spec 4311 1 16675
mp 628 16676 2137
mp 587 2137 16677
intro 16678
mp 742 16666 16679
intro 16680
dne 16681
intro 16682
intro 16683
gen 16684
gen 16685
gen 16686
gen 16687
mp 752 16662 16688
intro 16689
imp 516 587
all 16691
imp 630 16692
all 16693
imp 430 587
all 16695
ind 630
imp 16118 431
spec 433 5 2137
spec 16698 1 16699
mp 430 16700 2137
subst 2142 1 51 16701 4336
spec 97 51 2137
subst 587 51 1 16702 16703
intro 16704
gen 16705
mp 16696 16697 16706
= 5 5234
imp 16708 89
imp 708 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 7482 16714
imp 6852 89
imp 6659 16716
all 16717
spec 578 17 2137
spec 16718 5 16719
spec 16715 1 16720
mp 516 16721 2137
mp 569 2137 2137
intro 16723
intro 16724
mp 571 2137 16725
intro 16726
dne 16727
subst 1809 5 568 16728 3296
spec 593 117 14775
imp 708 587
spec 16731 1 2137
mp 567 2137 2137
intro 16733
intro 16734
mp 571 2137 16735
intro 16736
dne 16737
mp 567 16732 16738
mp 587 16730 16739
mp 1168 16740 2137
subst 587 568 5 16729 16741
mp 583 2137 16742
intro 16743
gen 16744
mp 574 16722 16745
intro 16746
dne 16747
intro 16748
gen 16749
intro 16750
gen 16751
mp 16694 16707 16752
intro 16753
gen 16754
mp 633 16690 16755
intro 16756
+ 12687 1
= 16758 69
imp 16759 89
all 16760
imp 16761 89
= 435 12687
imp 16763 89
all 16764
imp 16765 89
= 16758 5
imp 16767 89
all 16768
imp 16769 89
imp 16770 587
imp 16766 16771
spec 4323 12687 4324
spec 16772 59 16773
= 51 12687
imp 4357 587
spec 115 51 2137
spec 16776 12687 16777
= 1 12687
refl 12687
law 16780
subst 16779 12687 51 12702 16781
mp 16775 16778 16782
mp 16766 16774 16783
= 16758 153
imp 16785 89
all 16786
imp 16787 89
imp 587 16788
imp 919 16789
= 10125 896
imp 16791 89
all 16792
imp 16793 89
imp 113 16794
imp 1168 16795
all 16796
spec 10140 5 10141
spec 16797 51 16798
spec 16790 1 16799
mp 583 16800 2137
mp 587 16801 2137
mp 16762 16784 16802
intro 16803
intro 16804
gen 16805
gen 16806
mp 595 16757 16807
intro 16808
imp 16479 89
= 117 6171
imp 16811 89
imp 1018 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
s 13751
= 7 16818
imp 16819 89
all 16820
imp 16821 89
* 1 16818
+ 16823 5
= 117 16824
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
imp 16822 16829
imp 16830 89
imp 16831 89
all 16832
imp 7768 89
all 16834
imp 16835 89
all 16836
spec 462 5 2137
spec 16837 1 16838
spec 460 117 16839
= 132 6888
imp 16841 89
imp 5587 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
spec 16845 1 2137
= 132 370
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 368 16853
imp 16854 89
= 382 305
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 303 16860
imp 16861 89
= 382 670
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
imp 669 16867
imp 16868 89
imp 16862 16869
imp 661 16870
all 16871
all 16872
= 174 683
imp 16874 89
all 16875
imp 16876 89
+ 688 17
= 132 16878
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 16877 16883
imp 16884 89
imp 16885 89
imp 16873 16886
imp 16887 89
imp 16888 89
imp 16855 16889
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
spec 1016 17 2137
= 362 7835
imp 16896 89
all 16897
imp 16898 89
+ 7840 51
= 117 16900
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
imp 16899 16905
imp 16906 89
* 386 132
s 16908
= 524 16909
imp 16910 89
all 16911
imp 16912 89
* 1 16909
+ 16914 522
= 245 16915
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
imp 16913 16920
imp 16921 89
imp 1423 16922
imp 520 16923
all 16924
all 16925
imp 16926 16832
imp 16927 89
imp 16928 89
imp 16907 16929
imp 16930 89
spec 16892 5 2137
mp 16907 2137 2137
= 406 2306
imp 16934 89
all 16935
imp 16936 89
* 7879 245
s 16938
= 665 16939
imp 16940 89
all 16941
imp 16942 89
* 1 16939
+ 16944 663
= 382 16945
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 16943 16950
imp 16951 89
imp 8588 16952
imp 16937 16953
* 386 382
s 16955
= 794 16956
imp 16957 89
all 16958
imp 16959 89
* 1 16956
+ 16961 792
= 469 16962
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
imp 16960 16967
imp 16968 89
imp 1299 16969
imp 5721 16970
all 16971
spec 16972 5 2137
spec 16954 1 16973
= 1984 991
imp 16975 89
all 16976
imp 16977 89
imp 8824 7926
imp 9072 16979
spec 9288 382 9289
spec 16980 464 16981
mp 520 16982 2137
spec 107 382 2137
mp 16978 16983 16984
mp 6856 16974 16985
mp 1423 16986 2137
intro 16987
intro 16988
gen 16989
gen 16990
mp 16926 2137 16991
mp 16831 16992 2137
intro 16993
mp 16928 16933 16994
intro 16995
mp 16931 16932 16996
intro 16997
mp 16894 16895 16998
intro 16999
mp 1018 2137 17000
* 6860 17
s 17002
= 385 17003
imp 17004 89
all 17005
imp 17006 89
* 1 17003
+ 17008 383
= 117 17009
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 17007 17014
imp 17015 89
= 244 17003
imp 17017 89
all 17018
imp 17019 89
+ 17008 132
= 117 17021
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
imp 17020 17026
imp 17027 89
* 5682 117
s 17029
= 2092 17030
imp 17031 89
all 17032
imp 17033 89
* 1 17030
+ 17035 245
= 132 17036
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
imp 17034 17041
imp 17042 89
= 7 17030
imp 17044 89
all 17045
imp 17046 89
+ 17035 5
= 132 17048
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
imp 17047 17053
imp 17054 89
imp 17055 4843
imp 17043 17056
* 5728 132
s 17058
= 174 17059
imp 17060 89
all 17061
imp 17062 89
* 1 17059
+ 17064 17
= 245 17065
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
imp 17063 17070
imp 17071 89
= 7 17059
imp 17073 89
all 17074
imp 17075 89
+ 17064 5
= 245 17077
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17076 17082
imp 17083 89
imp 17084 109
imp 17072 17085
all 17086
imp 8588 109
imp 8576 17088
all 17089
all 17090
= 469 334
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 332 17096
imp 17097 89
= 469 346
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
imp 345 17103
imp 17104 89
imp 17105 109
imp 17098 17106
all 17107
all 17108
all 17109
spec 359 17 2137
spec 17110 5 17111
spec 17091 243 17112
spec 17087 117 17113
spec 17057 6171 17114
mp 17028 17115 2137
= 2092 246
imp 17117 89
all 17118
imp 17119 89
= 1948 464
imp 17121 89
all 17122
imp 17123 89
* 464 117
s 17125
= 7 17126
imp 17127 89
all 17128
imp 17129 89
* 1 17126
+ 17131 5
= 132 17132
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
imp 17130 17137
imp 17138 89
= 472 17030
imp 17140 89
all 17141
imp 17142 89
+ 17035 470
= 132 17144
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 17143 17149
imp 17150 89
imp 17139 17151
imp 17124 17152
imp 6856 16923
all 17154
spec 17155 132 2137
spec 17153 1 17156
spec 97 243 2137
mp 17120 17157 17158
mp 16831 17159 2137
mp 17016 17116 17160
mp 16811 17001 17161
intro 17162
mp 16814 16848 17163
intro 17164
mp 16847 2137 17165
intro 17166
gen 17167
mp 16833 16840 17168
intro 17169
dne 17170
intro 17171
mp 504 2137 2137
intro 17173
intro 17174
mp 506 2137 17175
intro 17176
dne 17177
mp 504 17172 17178
intro 17179
mp 488 2137 2137
intro 17181
intro 17182
mp 506 2137 17183
intro 17184
dne 17185
mp 488 17180 17186
intro 17187
mp 507 2137 2137
intro 17189
intro 17190
mp 509 2137 17191
intro 17192
dne 17193
mp 507 17188 17194
intro 17195
mp 509 2137 8478
intro 17197
dne 17198
mp 377 17196 17199
intro 17200
mp 510 17201 2137
mp 16817 2137 17202
intro 17203
gen 17204
mp 512 2137 17205
intro 17206
dne 17207
mp 16810 2137 17208
intro 17209
gen 17210
mp 515 2137 17211
intro 17212
dne 17213
intro 17214
gen 17215
gen 17216
gen 17217
mp 579 16809 17218
intro 17219
imp 321 89
all 17221
+ 1251 5
= 17223 17
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
imp 345 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
* 198 5
spec 451 17234 2137
spec 17233 17 17235
imp 353 89
all 17237
imp 17238 89
spec 17237 1 2137
= 17223 245
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
imp 345 17245
imp 17246 89
imp 17247 353
* 1181 1
+ 17249 5
= 17250 382
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
imp 7622 17255
imp 17256 89
imp 17257 7631
all 17258
= 314 469
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
imp 303 17264
imp 17265 89
= 469 305
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
imp 303 17271
imp 17272 89
imp 17266 17273
all 17274
all 17275
spec 456 117 2137
spec 17276 17 17277
spec 17259 5 17278
spec 17248 1 17279
mp 321 17280 2137
mp 312 17240 17281
intro 17282
mp 17239 2137 17283
intro 17284
gen 17285
mp 17222 17236 17286
intro 17287
dne 17288
gen 17289
gen 17290
gen 17291
mp 463 17220 17292
intro 17293
mp 303 2137 2137
intro 17295
intro 17296
mp 320 2137 17297
intro 17298
dne 17299
mp 303 2137 17300
mp 318 2137 2137
intro 17302
intro 17303
mp 320 2137 17304
intro 17305
dne 17306
spec 336 1 2137
+ 10006 17
= 17309 42
= 1251 333
spec 66 299 2137
spec 17311 1 17312
refl 314
law 17314
subst 17310 313 304 17313 17315
= 1 17309
subst 17317 314 132 2137 17315
subst 3319 314 305 17316 17318
mp 306 17308 17319
intro 17320
mp 338 2137 17321
intro 17322
gen 17323
mp 317 17307 17324
intro 17325
dne 17326
mp 309 17301 17327
intro 17328
intro 17329
gen 17330
gen 17331
gen 17332
gen 17333
mp 457 17294 17334
intro 17335
= 284 173
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
imp 283 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 450 17346
all 17347
= 7 173
imp 17349 89
all 17350
imp 17351 89
+ 13883 5
= 17353 0
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
imp 17352 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
ind 450
+ 58 0
= 17365 0
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
imp 439 17370
imp 17371 89
spec 17361 0 2137
* 198 0
+ 17374 0
= 17375 0
spec 17367 0 2137
* 6 0
+ 17378 0
= 17379 1
mul0 198
law 17381
add0 17374
law 17383
subst 17380 17374 0 17382 17384
mp 17376 17377 17385
intro 17386
mp 17369 14707 17387
intro 17388
mp 17372 17373 17389
intro 17390
mp 17363 17364 17391
+ 254 5
= 17393 266
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 12197 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
mp 444 2137 2137
intro 17404
intro 17405
mp 446 2137 17406
intro 17407
dne 17408
+ 13300 5
= 17410 243
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
imp 12284 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
= 6 266
imp 17421 89
= 7874 243
imp 17423 89
all 17424
imp 17425 89
+ 254 173
= 17427 266
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
imp 17426 17432
imp 17433 89
spec 17418 6 2137
imp 13123 89
= 7880 5
imp 17437 89
all 17438
imp 17439 89
imp 17436 17440
imp 7926 17441
spec 215 6 2137
spec 17442 266 17443
mp 9233 17444 2137
mp 17422 17445 2137
mp 17426 2137 17446
+ 271 6
= 17448 173
spec 17429 1 2137
+ 251 173
= 17451 1
s 284
+ 251 17
s 17454
= 17455 198
refl 17453
law 17457
subst 17456 284 17 2137 17458
addS 271 5
law 17460
subst 17452 17453 173 17459 17461
mp 17449 17450 17462
intro 17463
mp 17431 17447 17464
intro 17465
mp 17434 17435 17466
intro 17467
mp 17420 2137 17468
intro 17469
+ 254 0
= 17471 266
imp 17472 89
all 17473
imp 17474 89
imp 17475 89
imp 10114 17476
imp 17477 89
spec 17418 0 2137
spec 439 117 2137
mp 10114 2137 17480
* 266 198
+ 17482 0
= 17483 173
spec 17473 198 2137
* 243 6
+ 17486 0
= 17487 1
+ 271 266
+ 251 243
= 17490 1
+ 64 1
+ 64 173
= 17492 17493
= 1 243
subst 14781 6 266 2137 15007
refl 266
law 17497
subst 17495 266 6 17496 17498
+ 58 6
refl 17500
law 17501
subst 17494 6 266 17499 17502
subst 17491 17448 173 17462 17503
mulS 266 1
law 17505
add0 17482
law 17507
subst 17488 17482 17489 17506 17508
subst 17488 17489 173 17504 17509
mp 17484 17485 17510
intro 17511
mp 17475 17481 17512
intro 17513
mp 17478 17479 17514
intro 17515
mp 17420 2137 17516
intro 17517
mp 17422 17470 17518
intro 17519
dne 17520
mp 17420 2137 17521
intro 17522
gen 17523
mp 443 17409 17524
intro 17525
dne 17526
intro 17527
mp 283 2137 2137
intro 17529
intro 17530
mp 446 2137 17531
intro 17532
dne 17533
mp 283 17528 17534
mp 17403 2137 17535
intro 17536
gen 17537
mp 449 2137 17538
intro 17539
dne 17540
intro 17541
gen 17542
mp 17348 17392 17543
gen 17544
mp 452 17336 17545
intro 17546
gen 15590
mp 440 17547 17548
intro 17549
= 244 7835
imp 17551 89
all 17552
imp 17553 89
+ 7840 132
= 117 17555
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
imp 17554 17560
imp 17561 89
imp 7848 3410
imp 17562 17563
= 174 7798
imp 17565 89
all 17566
imp 17567 89
+ 7803 17
= 132 17569
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
imp 17568 17574
imp 17575 89
= 7 7798
imp 17577 89
all 17578
imp 17579 89
+ 7803 5
= 132 17581
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
imp 17580 17586
imp 17587 89
imp 17588 109
imp 17576 17589
all 17590
= 382 334
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
imp 332 17596
imp 17597 89
= 382 346
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 345 17603
imp 17604 89
imp 17605 109
imp 17598 17606
all 17607
all 17608
all 17609
spec 359 5 2137
spec 17610 1 17611
spec 357 0 17612
spec 17591 17 17613
spec 17564 51 17614
mp 418 17615 2137
mp 377 17616 2137
intro 17617
mp 418 2137 2137
intro 17619
intro 17620
mp 420 2137 17621
intro 17622
dne 17623
mp 418 17618 17624
intro 17625
mp 405 2137 2137
intro 17627
intro 17628
mp 420 2137 17629
intro 17630
dne 17631
mp 405 17626 17632
intro 17633
mp 421 2137 2137
intro 17635
intro 17636
mp 423 2137 17637
intro 17638
dne 17639
mp 421 17634 17640
intro 17641
mp 423 2137 8478
intro 17643
dne 17644
mp 377 17642 17645
intro 17646
mp 424 17647 2137
mp 3305 2137 17648
intro 17649
gen 17650
mp 426 2137 17651
intro 17652
dne 17653
mp 3301 2137 17654
intro 17655
gen 17656
mp 429 2137 17657
intro 17658
dne 17659
intro 17660
gen 17661
gen 17662
mp 434 17550 17663
intro 17664
+ 1251 17
= 17666 245
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 332 17671
imp 17672 89
+ 10167 117
= 17674 382
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
imp 9987 17679
imp 17680 89
= 7 9344
imp 17682 89
all 17683
imp 17684 89
+ 10167 5
= 17686 382
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 17685 17691
imp 17692 89
imp 17693 903
imp 17681 17694
+ 10179 17
= 17696 469
imp 17697 89
all 17698
imp 17699 89
imp 17700 89
imp 9379 17701
imp 17702 89
= 7 9375
imp 17704 89
all 17705
imp 17706 89
+ 10179 5
= 17708 469
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 17707 17713
imp 17714 89
imp 17715 109
imp 17703 17716
all 17717
= 272 521
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 270 17723
imp 17724 89
= 284 521
imp 17726 89
all 17727
imp 17728 89
imp 17729 89
imp 283 17730
imp 17731 89
imp 17732 109
imp 17725 17733
all 17734
all 17735
spec 296 132 2137
spec 17736 298 17737
spec 17718 5 17738
spec 17695 1 17739
+ 9349 5
= 382 17741
imp 17742 89
all 17743
imp 17744 89
imp 17745 89
imp 17685 17746
imp 17747 89
imp 17748 17693
+ 10201 5
= 17750 469
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 1290 17755
imp 17756 89
imp 1299 17757
all 17758
= 521 305
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
imp 303 17764
imp 17765 89
= 314 521
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 303 17771
imp 17772 89
imp 17766 17773
all 17774
all 17775
spec 325 132 2137
spec 17776 117 17777
spec 17759 17 17778
spec 17749 5 17779
mp 341 17780 2137
mp 17673 17740 17781
spec 17749 1 17779
mp 353 17783 2137
mp 17247 17782 17784
intro 17785
intro 17786
gen 17787
gen 17788
gen 17789
gen 17790
gen 17791
mp 360 17665 17792
intro 17793
mp 311 2137 17297
intro 17795
dne 17796
mp 303 2137 17797
spec 17668 1 2137
= 17309 1
subst 17800 305 132 9928 17316
mp 315 17799 17801
intro 17802
mp 17670 2137 17803
intro 17804
gen 17805
mp 308 9919 17806
intro 17807
dne 17808
mp 318 17798 17809
intro 17810
intro 17811
gen 17812
gen 17813
gen 17814
gen 17815
mp 326 17794 17816
intro 17817
imp 256 89
all 17819
= 252 17454
= 10547 7108
imp 17822 15689
spec 16011 17 16012
spec 17823 251 17824
+ 13751 132
= 17826 1
= 382 1
+ 13300 117
+ 13751 117
= 17829 17830
= 406 246
imp 17832 89
all 17833
imp 17834 89
= 244 464
imp 17836 89
all 17837
imp 17838 89
+ 541 117
= 17840 382
+ 13300 132
= 17842 382
imp 17843 209
imp 17841 17844
imp 17839 17845
= 2092 991
imp 17847 89
all 17848
imp 17849 89
+ 682 132
= 17851 469
* 464 1
+ 17853 245
= 17854 469
imp 17855 209
imp 17852 17856
imp 17850 17857
all 17858
= 1948 2306
imp 17860 89
all 17861
imp 17862 89
+ 992 245
= 17864 521
* 991 1
+ 17866 17
= 17867 521
imp 17868 209
imp 17865 17869
imp 17863 17870
all 17871
all 17872
= 244 2332
imp 17874 89
all 17875
imp 17876 89
+ 2367 117
= 17878 662
* 2306 1
+ 17880 17
= 17881 662
imp 17882 209
imp 17879 17883
imp 17877 17884
all 17885
all 17886
all 17887
all 15943
spec 264 245 2137
spec 17889 132 17890
spec 17888 17 17891
spec 17873 117 17892
spec 17859 1 17893
spec 17846 5 17894
mp 17835 17895 2137
mp 256 17896 2137
mp 253 17897 2137
mp 113 4397 17898
= 2092 464
imp 17900 89
all 17901
imp 17902 89
= 17826 382
= 17829 382
imp 17905 1130
imp 17904 17906
imp 17903 17907
= 1948 991
imp 17909 89
all 17910
imp 17911 89
+ 682 245
= 17913 469
+ 17853 132
= 17915 469
imp 17916 209
imp 17914 17917
imp 17912 17918
all 17919
= 3326 2306
imp 17921 89
all 17922
imp 17923 89
+ 992 382
= 17925 521
imp 17926 17869
imp 17924 17927
all 17928
all 17929
spec 17888 117 17891
spec 17930 17 17931
spec 17920 5 17932
spec 17908 1 17933
mp 250 17934 2137
mp 253 17935 2137
mp 256 17936 2137
mp 209 17899 17937
subst 1809 5 1 17938 3296
subst 2142 1 5 17939 4336
refl 17454
law 17941
subst 17831 5 1 17940 17942
= 1 17840
refl 255
law 17945
subst 17944 255 245 2137 17946
subst 17828 255 17454 17943 17947
subst 17827 245 17454 17948 2137
mp 17821 17825 17949
mp 15668 2137 17950
intro 17951
gen 17952
mp 17820 2137 17953
intro 17954
dne 17955
mp 37 2137 17956
intro 17957
gen 17958
mp 275 2137 17959
intro 17960
dne 17961
intro 17962
mp 288 2137 2137
intro 17964
intro 17965
mp 290 2137 17966
intro 17967
dne 17968
mp 288 17963 17969
intro 17970
mp 290 2137 17531
intro 17972
dne 17973
mp 283 17971 17974
intro 17975
mp 291 17976 2137
intro 17977
mp 276 2137 2137
intro 17979
intro 17980
mp 278 2137 17981
intro 17982
dne 17983
mp 276 17978 17984
intro 17985
mp 270 2137 2137
intro 17987
intro 17988
mp 278 2137 17989
intro 17990
dne 17991
mp 270 17986 17992
intro 17993
mp 279 17994 2137
intro 17995
intro 17996
gen 17997
gen 17998
gen 17999
gen 18000
mp 297 17818 18001
intro 18002
s 17826
+ 18004 1
= 18005 17826
imp 18006 89
all 18007
imp 18008 89
spec 186 252 2137
+ 17840 1
= 18011 17826
imp 18012 89
all 18013
imp 18014 89
= 18005 17840
imp 18016 89
all 18017
imp 18018 89
+ 17125 245
s 18020
+ 18021 1
* 464 17
+ 18023 132
= 18022 18024
imp 18025 89
all 18026
imp 18027 89
+ 18024 1
= 18029 5
imp 18030 89
all 18031
imp 18032 89
= 18022 5
imp 18034 89
all 18035
imp 18036 89
imp 18033 18037
imp 18028 18038
* 991 132
+ 18040 382
s 18041
+ 18042 1
= 18043 17
imp 18044 89
all 18045
imp 18046 89
= 18043 5
imp 18048 89
all 18049
imp 18050 89
imp 113 18051
imp 18047 18052
all 18053
s 252
spec 130 18055 2137
spec 18054 255 18056
spec 18039 252 18057
+ 13751 246
+ 18059 1
= 18060 17840
imp 18061 89
all 18062
imp 18063 89
= 18005 18059
imp 18065 89
all 18066
imp 18067 89
+ 17125 464
= 18022 18069
imp 18070 89
all 18071
imp 18072 89
+ 18069 1
= 18074 5
imp 18075 89
all 18076
imp 18077 89
imp 18078 18037
imp 18073 18079
spec 18054 17490 18056
spec 18080 255 18081
+ 13751 243
+ 18083 1
= 18084 18059
imp 18085 89
all 18086
imp 18087 89
= 18005 18083
imp 18089 89
all 18090
imp 18091 89
+ 17125 246
= 18022 18093
imp 18094 89
all 18095
imp 18096 89
+ 18093 1
= 18098 5
imp 18099 89
all 18100
imp 18101 89
imp 18102 18037
imp 18097 18103
+ 251 266
spec 18054 18105 18056
spec 18104 17490 18106
= 18055 18105
= 18004 1
imp 18109 18037
spec 115 18055 2137
spec 18110 18105 18111
= 1 18083
addS 251 117
law 18114
refl 18105
law 18116
subst 18113 18105 18055 18115 18117
mp 18108 18112 18118
mp 18092 18107 18119
+ 13751 1
= 18121 13751
imp 18122 89
all 18123
imp 18124 89
+ 17125 1
= 18126 17125
imp 18127 89
all 18128
imp 18129 89
+ 17125 5
= 18098 18131
imp 18132 89
all 18133
imp 18134 89
imp 16072 18135
imp 18130 18136
+ 18040 1
= 18138 18040
imp 18139 89
all 18140
imp 18141 89
+ 18040 17
+ 18143 1
+ 18040 5
= 18144 18145
imp 18146 89
all 18147
imp 18148 89
imp 113 18149
imp 18142 18150
all 18151
+ 8340 1
= 18153 117
imp 18154 89
all 18155
imp 18156 89
+ 8340 17
+ 18158 1
= 18159 140
imp 18160 89
all 18161
imp 18162 89
imp 113 18163
imp 18157 18164
all 18165
all 18166
spec 149 251 2137
spec 18167 251 18168
spec 18152 266 18169
spec 18137 243 18170
spec 97 251 2137
mp 18125 18171 18172
mp 250 18173 2137
mp 18088 18120 18174
mp 18068 18082 18175
+ 541 1
= 18177 17840
imp 18178 89
all 18179
imp 18180 89
= 18060 541
imp 18182 89
all 18183
imp 18184 89
= 18074 18023
imp 18186 89
all 18187
imp 18188 89
+ 18023 1
= 18190 5
imp 18191 89
all 18192
imp 18193 89
imp 18194 18078
imp 18189 18195
+ 18040 991
+ 18197 1
= 18198 17
imp 18199 89
all 18200
imp 18201 89
= 18198 5
imp 18203 89
all 18204
imp 18205 89
imp 113 18206
imp 18202 18207
all 18208
spec 130 17490 2137
spec 18209 254 18210
spec 18196 255 18211
* 246 173
+ 18213 1
= 18214 541
imp 18215 89
all 18216
imp 18217 89
= 18060 18213
imp 18219 89
all 18220
imp 18221 89
* 464 266
= 18074 18223
imp 18224 89
all 18225
imp 18226 89
+ 18223 1
= 18228 5
imp 18229 89
all 18230
imp 18231 89
imp 18232 18078
imp 18227 18233
spec 18209 17486 18210
spec 18234 254 18235
= 17490 17486
= 18059 1
imp 18238 18078
spec 115 17490 2137
spec 18239 17486 18240
= 1 18213
mulS 243 5
law 18243
refl 17486
law 18245
subst 18242 17486 17490 18244 18246
mp 18237 18241 18247
mp 18222 18236 18248
= 18228 682
imp 18250 89
all 18251
imp 18252 89
imp 7926 18253
imp 17124 18254
= 3326 991
imp 18256 89
all 18257
imp 18258 89
* 991 17
+ 18260 1
= 18261 992
imp 18262 89
all 18263
imp 18264 89
imp 113 18265
imp 18259 18266
all 18267
= 2307 117
imp 18269 89
all 18270
imp 18271 89
* 2306 17
+ 18273 1
= 18274 153
imp 18275 89
all 18276
imp 18277 89
imp 113 18278
imp 18272 18279
all 18280
all 18281
spec 162 243 2137
spec 18282 243 18283
spec 18268 6 18284
spec 18255 1 18285
mp 17120 18286 17158
mp 191 18287 2137
mp 18218 18249 18288
mp 18185 18212 18289
= 255 255
spec 18179 17 2137
mp 18291 18292 17946
intro 18293
mp 18181 18290 18294
mp 18064 18176 18295
mp 18019 18058 18296
= 255 252
= 17840 1
imp 18299 18033
spec 115 255 2137
spec 18300 252 18301
= 1 17826
refl 252
law 18304
subst 18303 252 245 2137 18305
subst 18299 245 252 18306 2137
mp 18298 18302 18307
mp 18015 18297 18308
mp 18009 18010 18309
intro 18310
imp 209 89
spec 241 1 2137
spec 240 5 18313
mp 18312 18314 2137
mp 191 18311 18315
intro 18316
dne 18317
intro 18318
intro 18319
intro 18320
gen 18321
gen 18322
gen 18323
gen 18324
gen 18325
gen 18326
mp 265 18003 18327
intro 18328
imp 2142 89
spec 214 5 12401
imp 1138 1130
spec 211 5 2137
spec 18332 1 18333
mp 205 18334 2137
mp 209 18331 18335
spec 14911 1 14912
subst 2142 1 5 2137 4336
mp 109 18337 18338
mp 113 2137 18339
intro 18340
mp 18330 18336 18341
intro 18342
gen 18343
gen 18344
mp 242 18329 18345
intro 18346
imp 122 89
= 226 225
= 225 3307
= 17 117
imp 18350 18351
imp 13095 18352
imp 1608 3309
all 18354
spec 231 5 2137
spec 18355 17 18356
spec 18353 1 18357
imp 14738 1172
spec 211 17 2137
spec 18359 5 18360
mp 18348 18361 2137
mp 1179 18358 18362
* 117 6
= 1 18364
refl 225
law 18366
subst 18365 225 226 2137 18367
mp 18349 18363 18368
subst 1809 5 17 18369 3296
mp 37 2137 18370
intro 18371
= 3307 225
imp 18373 15668
imp 137 18374
* 132 198
= 18376 226
imp 18377 4721
imp 4485 18378
all 18379
spec 231 17 2137
spec 18380 5 18381
spec 18375 1 18382
mp 122 18383 2137
mp 227 18384 2137
mp 37 2137 18385
intro 18386
mp 18348 18372 18387
intro 18388
dne 18389
intro 18390
gen 18391
gen 18392
gen 18393
mp 235 18347 18394
intro 18395
= 14346 0
= 132 133
= 1 10772
refl 6835
law 18400
subst 18399 6835 117 11565 18401
subst 18398 0 1 4337 18402
subst 4843 118 17 2137 18403
intro 18404
= 17492 0
= 11238 0
imp 18407 196
spec 223 64 2137
spec 18408 1 18409
+ 3879 5
= 18411 1
= 1 14747
mulS 1 5
law 18414
refl 14346
law 18416
subst 18413 14346 17492 18415 18417
subst 18412 14346 0 2137 18418
mp 18406 18410 18419
mp 196 18405 18420
intro 18421
+ 18364 14346
+ 18364 0
= 18423 18424
+ 1 14747
= 18426 13158
= 14747 0
imp 18427 18428
+ 1 14752
= 18430 13
= 14752 5
imp 18431 18432
all 18433
spec 46 14346 2137
spec 18434 0 18435
spec 18429 18364 18436
* 132 173
+ 18438 14747
= 18439 1
* 118 6
* 7161 173
= 18442 1
* 17 6
* 117 173
= 18445 1
+ 18438 0
= 1 18447
add0 18364
law 18449
refl 18424
law 18451
subst 18448 18424 18364 18450 18452
= 1 18438
refl 18364
law 18455
subst 18454 18364 18444 2137 18456
subst 18446 18364 18424 18453 18457
* 1 173
= 18442 18459
refl 18441
law 18461
subst 18460 118 17 2137 18462
subst 18443 18444 18424 18458 18463
+ 6188 117
+ 64 18465
+ 1 18466
= 1 18442
* 7108 10758
+ 5 132
* 18470 7079
= 18471 1
+ 1 64
+ 18473 18465
+ 13395 1
+ 5 11238
= 18475 18476
spec 22 64 10543
spec 18477 18465 18478
* 1 10758
* 117 10758
+ 18480 18481
* 5 7079
* 132 7079
+ 18483 18484
= 18485 1
+ 18473 18481
+ 13395 18484
= 18488 18475
= 18484 1
+ 117 6188
spec 10988 6188 10989
+ 11401 153
* 132 51
+ 18494 151
= 18495 1
+ 117 153
+ 132 151
= 18498 133
refl 18497
law 18500
subst 18499 153 6188 6204 18501
= 18495 13680
spec 53 117 2137
refl 18493
law 18505
subst 18503 11401 117 18504 18506
subst 18496 18497 18491 18502 18507
* 132 435
+ 18494 721
= 18509 18510
spec 13465 51 13466
spec 18511 5 18512
subst 18490 18493 18491 18508 18513
subst 18490 18491 18465 18492 18514
refl 18487
law 18516
subst 18489 18481 18465 18515 18517
+ 1 18484
= 18485 18519
= 18483 1
+ 52 64
+ 10595 3879
+ 1 3879
= 18523 18524
refl 18522
law 18526
subst 18525 52 1 4350 18527
spec 10662 5 10663
subst 18521 18522 18473 18528 18529
refl 18482
law 18531
subst 18520 18480 18473 18530 18532
subst 18486 18487 18474 18518 18533
* 18470 1
+ 59 721
= 18535 18536
spec 79 117 10673
spec 18537 10758 18538
subst 18472 18482 18474 18534 18539
subst 18472 18474 18467 18479 18540
* 7108 6
* 18470 173
= 18543 18535
refl 18542
law 18545
subst 18544 6 10758 13142 18546
spec 10988 1 10989
subst 18460 118 7108 18548 18462
subst 18443 18542 18469 18547 18549
subst 18443 18469 18467 18541 18550
subst 18468 18441 18467 18551 18462
+ 18465 18473
+ 6167 132
+ 18554 13395
= 18555 1
+ 64 117
+ 1 18557
+ 6188 18558
+ 3879 132
+ 5 18560
+ 6167 18561
= 18562 1
+ 6188 18557
+ 1 18564
+ 6167 18560
+ 5 18566
= 18567 8
+ 6167 11238
+ 3879 12555
= 18569 18570
spec 13572 64 13573
spec 18571 117 18572
refl 18565
law 18574
subst 18568 18564 18466 18573 18575
spec 13572 1 13573
spec 12557 18557 18577
subst 18563 18565 18467 18576 18578
+ 117 18473
+ 6188 18580
+ 132 13395
+ 6167 18582
= 18583 12555
= 18582 1
+ 117 64
+ 1 18586
+ 132 3879
+ 5 18588
= 18589 8
spec 10988 64 10989
refl 18587
law 18592
subst 18590 18586 18557 18591 18593
spec 7144 64 11008
subst 18585 18587 18558 18594 18595
refl 18581
law 18597
subst 18584 18580 18558 18596 18598
+ 18554 1
+ 6167 133
= 18600 18601
+ 1434 5
+ 18603 1
= 18604 13568
all 18605
spec 23 6188 2137
spec 18606 117 18607
spec 18602 18473 18608
subst 18556 18581 18559 18599 18609
subst 18556 18559 18467 18579 18610
+ 18465 14346
+ 18554 14747
= 18613 18600
= 14747 1
= 14747 59
subst 18616 6 10758 13142 18417
subst 18615 18480 18473 18530 18617
refl 18612
law 18619
subst 18614 14346 18473 18618 18620
= 18439 18426
= 18438 1
= 18438 721
subst 18624 6 10758 13142 18456
subst 18623 18481 18465 18515 18625
refl 18423
law 18627
subst 18622 18364 18465 18626 18628
subst 18440 18612 18553 18621 18629
subst 18440 18553 18467 18611 18630
subst 18440 18467 18441 18552 18631
subst 18440 18441 18424 18464 18632
mp 18425 18437 18633
mp 18397 18422 18634
mp 15668 2137 18635
intro 18636
gen 18637
mp 121 2137 18638
intro 18639
dne 18640
intro 18641
intro 18642
gen 18643
gen 18644
gen 18645
mp 232 18396 18646
intro 18647
+ 5 198
= 18649 0
= 198 0
imp 18650 18651
imp 222 18652
all 18653
= 13158 0
imp 18655 1664
ind 222
intro 4510
mp 18656 18657 18658
= 9 0
nz 8
law 18661
s 18
= 18663 1
+ 17 6
= 1 18665
addS 5 1
law 18667
refl 18649
law 18669
subst 18666 18649 9 18668 18670
subst 18664 18649 0 2137 18671
mp 18660 18662 18672
intro 18673
dne 18674
intro 18675
intro 18676
gen 18677
mp 18654 18659 18678
gen 18679
mp 224 18648 18680
intro 18681
spec 9288 1 9289
spec 12174 5 18683
spec 8162 1 8163
mp 113 18685 2137
mp 192 18686 2137
mp 191 18684 18687
mp 209 18688 2137
mp 9270 9271 18689
intro 18690
dne 18691
intro 18692
intro 18693
gen 18694
gen 18695
mp 220 18682 18696
intro 18697
mp 197 16096 2137
= 244 117
imp 18700 89
all 18701
imp 18702 89
spec 18701 1 2137
+ 243 5
= 18705 1
= 1 138
refl 140
law 18708
subst 18707 140 17 2137 18709
subst 643 17 140 18710 3656
= 18705 133
+ 51 7108
+ 117 198
+ 132 6
= 1 18715
= 18715 1
+ 132 10758
= 18718 1
+ 51 7161
= 18720 435
refl 7140
law 18722
subst 18721 118 7108 18548 18723
+ 132 435
+ 51 133
= 18725 18726
spec 11000 51 11001
spec 18727 1 18728
subst 18719 7140 18713 18724 18729
= 18715 133
refl 18714
law 18732
subst 18731 198 435 13172 18733
subst 18717 7139 18713 18730 18734
subst 18716 18714 18713 18735 18733
+ 7081 1
+ 7137 5
= 18738 1
+ 7137 1
= 18740 18726
spec 12570 117 12571
spec 18741 1 18742
subst 18739 7140 18713 18724 18743
= 18705 13
refl 406
law 18746
subst 18745 266 7081 11575 18747
subst 18706 18737 18713 18744 18748
subst 18706 18713 18714 18736 18749
subst 18712 198 5 13900 18750
subst 18706 140 17 18711 18751
mp 12169 18704 18752
intro 18753
mp 18703 2137 18754
intro 18755
gen 18756
mp 201 18699 18757
intro 18758
dne 18759
mp 12172 2137 18760
intro 18761
= 117 118
subst 18763 0 1 4337 6841
subst 3410 25 5 2137 18764
mp 37 2137 18765
intro 18766
dne 18767
mp 12172 2137 18768
intro 18769
mp 197 18762 18770
intro 18771
dne 18772
mp 12172 2137 18773
intro 18774
gen 18775
mp 112 2137 18776
intro 18777
dne 18778
intro 18779
intro 18780
gen 18781
gen 18782
mp 216 18698 18783
intro 18784
imp 191 89
= 8 173
imp 18787 89
all 18788
imp 18789 89
imp 18786 18790
all 18791
imp 211 18792
all 18793
imp 102 89
imp 18795 14680
all 18796
ind 211
mp 102 2137 4507
intro 18799
dne 18800
intro 18801
gen 18802
mp 18797 18798 18803
= 25 266
imp 18805 89
all 18806
imp 18807 89
spec 180 1 2137
spec 179 17 18809
spec 18359 1 2137
imp 1332 15888
spec 180 17 2137
spec 18812 1 18813
mp 126 18814 2137
subst 9285 198 5 13900 18815
mp 12172 2137 18816
intro 18817
mp 1138 18811 18818
mp 1130 18810 18819
subst 14734 198 5 13900 18820
mp 18808 2137 18821
intro 18822
gen 18823
mp 201 18699 18824
intro 18825
dne 18826
mp 18790 2137 18827
intro 18828
spec 102 6 2137
subst 14664 0 1 4337 18830
mp 18790 2137 18831
intro 18832
mp 197 18829 18833
intro 18834
dne 18835
intro 18836
gen 18837
intro 18838
gen 18839
mp 18794 18804 18840
mp 212 18785 18841
intro 18842
imp 18651 89
= 6 198
imp 18845 89
all 18846
imp 18847 89
imp 18844 18848
imp 203 18849
all 18850
= 0 198
imp 18852 89
all 18853
imp 18854 89
imp 1673 18855
ind 203
dne 5362
intro 18858
mp 18856 18857 18859
= 198 198
spec 18846 1 2137
refl 198
law 18863
mp 18861 18862 18864
intro 18865
intro 18866
intro 18867
gen 18868
mp 18851 18860 18869
mp 204 18843 18870
intro 18871
mp 191 18684 2137
spec 115 1 2137
spec 114 5 18874
subst 1809 5 1 2137 3296
mp 2142 18875 18876
mp 209 18873 18877
mp 9270 9271 18878
intro 18879
intro 18880
gen 18881
gen 18882
mp 195 18872 18883
intro 18884
nz 1
law 18886
= 18649 13128
+ 1 6
= 18889 13158
= 6 0
imp 18890 18891
+ 1 173
= 18893 13
= 173 5
imp 18894 18895
all 18896
spec 46 198 2137
spec 18897 0 18898
spec 18892 5 18899
= 18665 1
= 1 6834
refl 13128
law 18903
subst 18902 13128 5 13132 18904
subst 13108 5 13128 18905 2137
+ 17 10758
= 18907 1
+ 17 435
= 18909 13117
spec 10842 51 10843
spec 18910 1 18911
subst 18908 12029 13105 13115 18912
= 18665 25
subst 18914 198 435 13172 18670
subst 18901 12028 13105 18913 18915
subst 18901 13105 7 13147 18916
subst 18901 7 13128 18906 18917
mp 18888 18900 18918
mp 18651 18887 18919
mp 89 2137 18920
intro 18921
gen 18922
mp 184 2137 18923
intro 18924
dne 18925
intro 18926
gen 18927
mp 187 18885 18928
intro 18929
spec 15017 1 2137
+ 266 5
= 18932 198
= 1 140
refl 25
law 18935
subst 18934 25 5 2137 18936
subst 1809 5 25 18937 3296
= 18932 1
+ 51 42
s 25
s 140
= 1 18942
= 18942 1
+ 42 51
+ 5 117
+ 18946 51
= 18947 1
+ 1 7079
spec 12030 17 12032
+ 1 7107
+ 5 7112
= 18952 8
refl 18951
law 18954
subst 18953 7107 7079 7111 18955
+ 18946 1
= 18957 10840
spec 22 17 10543
spec 18958 51 18959
subst 18948 18951 18949 18956 18960
subst 18948 18949 18940 18950 18961
s 42
= 1 18947
+ 42 0
s 18965
+ 18946 0
s 18967
= 18968 198
add0 42
law 18970
refl 18966
law 18972
subst 18969 18965 42 18971 18973
addS 42 0
law 18975
subst 18948 18966 18963 18974 18976
refl 18945
law 18978
subst 18964 18945 18963 18977 18979
= 18942 198
spec 7109 1 7110
refl 18941
law 18983
subst 18981 25 42 18982 18984
subst 18944 18963 18945 18980 18985
subst 18944 18945 18940 18962 18986
subst 18943 18941 18940 18987 18984
+ 7081 5
= 18989 1
+ 51 140
= 18991 435
refl 13117
law 18993
subst 18992 25 42 18982 18994
= 18737 7140
spec 12570 17 12571
spec 18996 1 18997
subst 18990 13117 18940 18995 18998
= 18932 13
refl 174
law 19001
subst 19000 173 7079 7127 19002
subst 18939 13116 18940 18999 19003
subst 18939 18940 18941 18988 19004
subst 18933 25 5 18938 19005
mp 175 18931 19006
intro 19007
mp 15019 2137 19008
intro 19009
gen 19010
mp 112 2137 19011
intro 19012
dne 19013
intro 19014
gen 19015
gen 19016
mp 181 18930 19017
intro 19018
spec 135 1 2137
+ 118 5
= 19021 18
= 7162 118
= 7161 117
imp 19023 19024
= 8744 8
= 8743 5
imp 19026 19027
all 19028
spec 40 118 2137
spec 19029 17 19030
spec 19025 5 19031
+ 7161 17
= 19033 1
+ 1 18946
+ 138 5
= 1 19036
= 19036 1
+ 7074 5
= 19039 1
+ 5 7108
spec 32 117 10858
+ 17 7161
= 19043 25
refl 10840
law 19045
subst 19044 118 7108 18548 19046
+ 7074 1
+ 17 133
= 19048 19049
spec 10501 117 10502
spec 19050 1 19051
subst 19040 10840 19041 19047 19052
subst 19040 19041 19035 19042 19053
= 19036 13
spec 10988 5 10989
refl 164
law 19057
subst 19055 140 18946 19056 19058
subst 19038 18957 19035 19054 19059
subst 19037 164 19035 19060 19058
+ 7108 5
+ 18470 17
= 19063 1
+ 1 140
+ 5 138
= 19066 8
refl 19065
law 19068
subst 19067 140 18946 19056 19069
+ 18470 1
= 19071 7143
spec 22 117 10543
spec 19072 5 19073
subst 19064 19065 19035 19070 19074
= 19033 42
refl 19021
law 19077
subst 19076 118 7108 18548 19078
subst 19034 19062 19035 19075 19079
subst 19034 19035 164 19061 19080
subst 19034 164 18 2137 19081
mp 19022 19032 19082
mp 119 19020 19083
intro 19084
mp 137 2137 19085
intro 19086
gen 19087
mp 167 2137 19088
intro 19089
dne 19090
intro 19091
gen 19092
gen 19093
gen 19094
mp 172 19019 19095
intro 19096
= 15684 151
imp 19098 89
all 19099
imp 19100 89
+ 6933 1
= 19102 1505
imp 19103 89
all 19104
imp 19105 89
+ 6188 721
+ 1505 19107
= 19108 151
spec 19104 19107 2137
+ 6167 64
+ 6933 19111
= 19112 568
= 1 10389
refl 1256
law 19115
subst 19114 1256 132 2137 19116
subst 2253 132 1256 19117 9927
* 10389 5
+ 6167 19119
+ 6933 19120
* 10389 1
= 19121 19122
= 1 7161
refl 118
law 19125
subst 19124 118 17 2137 19126
subst 643 17 118 19127 3656
= 19121 1
+ 6188 1434
+ 6171 19130
+ 64 19131
* 1256 118
* 10389 7161
= 1 19134
= 19134 1
+ 5 245
* 19137 7108
+ 17 382
* 19139 18470
= 19140 1
+ 64 6188
+ 6171 1434
+ 19142 19143
+ 3879 6167
+ 383 7562
+ 19145 19146
= 19147 1
+ 6188 19143
+ 64 19149
+ 6167 19146
+ 3879 19151
= 19152 11238
+ 6167 10471
+ 383 12555
= 19154 19155
spec 13572 6171 13573
spec 19156 1434 19157
refl 19150
law 19159
subst 19153 19149 19131 19158 19160
+ 19145 1
= 19162 18570
spec 11348 6188 11349
spec 19163 19143 19164
subst 19148 19150 19132 19161 19165
* 5 7108
* 245 7108
+ 19167 19168
* 17 18470
* 382 18470
+ 19170 19171
= 19172 1
+ 19142 19168
+ 19145 19171
= 19175 19162
= 19171 1
+ 835 1505
+ 7424 6933
= 19179 1
+ 6171 1505
+ 383 6933
= 19182 10471
spec 11069 117 11070
refl 19181
law 19185
subst 19183 1505 1434 19184 19186
+ 1 6933
= 19179 19188
refl 19178
law 19190
subst 19189 835 6171 11071 19191
subst 19180 19181 19143 19187 19192
* 382 8
+ 7424 1744
= 19194 19195
* 469 8
+ 15726 2030
= 19197 19198
all 19199
spec 74 245 2137
spec 19200 1 19201
spec 19196 117 19202
subst 19177 19178 19143 19193 19203
refl 19174
law 19205
subst 19176 19168 19143 19204 19206
+ 1 19171
= 19172 19208
= 19170 1
+ 59 6188
+ 69 6167
= 19212 13417
refl 19211
law 19214
subst 19213 59 64 12615 19215
spec 10612 1 10613
spec 72 117 19217
subst 19210 19211 19142 19216 19218
refl 19169
law 19220
subst 19209 19167 19142 19219 19221
subst 19173 19174 19144 19207 19222
* 19139 1
+ 70 1744
= 19224 19225
* 140 1
+ 1104 59
= 19227 19228
all 19229
spec 80 5 2137
spec 19230 245 19231
spec 19226 7108 19232
subst 19141 19169 19144 19223 19233
subst 19141 19144 19132 19166 19234
* 19137 118
* 19139 7161
= 19237 19224
refl 19236
law 19239
subst 19238 118 7108 18548 19240
* 1 7161
= 19134 19242
spec 10703 5 10704
refl 19133
law 19245
subst 19243 1256 19137 19244 19246
subst 19136 19236 19138 19241 19247
subst 19136 19138 19132 19235 19248
subst 19135 19133 19132 19249 19246
+ 6171 6188
+ 64 19251
+ 1434 19252
+ 383 6167
+ 3879 19254
+ 7562 19255
= 19256 1
+ 1434 19251
+ 64 19258
+ 7562 19254
+ 3879 19260
= 19261 11238
= 19260 1
+ 1434 6188
+ 6171 19264
+ 7562 6167
+ 383 19266
= 19267 10471
+ 7562 1
+ 1 7562
= 19269 19270
spec 15 1434 2137
spec 19271 6188 19272
refl 19265
law 19274
subst 19268 19264 19130 19273 19275
+ 7562 10471
+ 383 19269
= 19277 19278
+ 7592 8
+ 7592 1
+ 5 19281
= 19280 19282
all 19283
spec 34 1434 2137
spec 19284 6171 19285
spec 19279 6188 19286
subst 19263 19265 19131 19276 19287
refl 19259
law 19289
subst 19262 19258 19131 19288 19290
+ 7562 11238
+ 3879 19269
= 19292 19293
spec 19284 64 19285
spec 19294 19251 19295
subst 19257 19259 19132 19291 19296
* 1256 1
+ 6188 19298
+ 1434 19299
+ 7562 19120
= 19301 19269
= 19120 1
+ 64 6171
+ 6188 19304
+ 3879 383
+ 6167 19306
= 19307 1
+ 6188 6171
+ 64 19309
+ 6167 383
+ 3879 19311
= 19312 11238
spec 13418 6171 13419
refl 19310
law 19315
subst 19313 19309 19251 19314 19316
spec 18571 6171 18572
subst 19308 19310 19252 19317 19318
= 19120 12555
= 19119 1
* 19137 1
* 19139 5
= 19323 1
+ 59 835
+ 69 7424
= 19326 1
+ 64 835
+ 3879 7424
= 19329 11238
refl 19328
law 19331
subst 19330 835 6171 11071 19332
= 19326 11075
refl 19325
law 19335
subst 19334 59 64 12615 19336
subst 19327 19328 19304 19333 19337
spec 19226 1 19232
subst 19324 19325 19304 19338 19339
= 19119 64
refl 19298
law 19342
subst 19341 1256 19137 19244 19343
subst 19321 19322 19304 19340 19344
refl 19299
law 19346
subst 19320 19298 19304 19345 19347
subst 19303 19305 19252 19319 19348
refl 19300
law 19350
subst 19302 19299 19252 19349 19351
+ 1 19120
= 19121 19353
+ 1505 19299
refl 19355
law 19356
subst 19354 1505 1434 19184 19357
subst 19129 19300 19253 19352 19358
subst 19129 19253 19132 19297 19359
subst 19129 19132 19133 19250 19360
subst 19123 118 17 19128 19361
subst 19113 1256 132 19118 19362
mp 19109 19110 19363
intro 19364
mp 19106 2137 19365
intro 19366
gen 19367
mp 121 2137 19368
intro 19369
dne 19370
mp 19101 2137 19371
intro 19372
gen 19373
mp 136 2137 19374
intro 19375
dne 19376
intro 19377
intro 19378
gen 19379
gen 19380
gen 19381
gen 19382
mp 163 19097 19383
intro 19384
+ 7071 1
= 19386 138
imp 19387 89
all 19388
imp 19389 89
+ 1508 1
= 19391 7071
imp 19392 89
all 19393
imp 19394 89
+ 7071 8
= 19396 138
spec 19393 8 2137
+ 1508 18
= 19399 7108
+ 10389 1
= 19399 19401
= 19399 1
+ 5 7134
+ 1 19404
+ 1256 118
+ 10389 7161
= 1 19407
= 19407 1
+ 19137 7108
+ 19139 18470
= 19411 1
+ 1 7134
+ 5 19413
spec 32 7134 10858
+ 245 7108
+ 5 19416
+ 382 18470
+ 17 19418
= 19419 25
= 19418 1
+ 1 7071
+ 5 1508
= 19423 8
spec 10703 117 10704
refl 19422
law 19426
subst 19424 7071 7134 19425 19427
+ 469 8
+ 5 1984
= 19429 19430
all 19431
spec 34 245 2137
spec 19432 1 19433
spec 7099 117 19434
subst 19421 19422 19413 19428 19435
refl 19417
law 19437
subst 19420 19416 19413 19436 19438
+ 19139 1
+ 17 1695
= 19440 19441
spec 10501 245 10502
spec 19442 7108 19443
subst 19412 19417 19414 19439 19444
subst 19412 19414 19405 19415 19445
+ 19137 118
+ 19139 7161
= 19448 19440
refl 19447
law 19450
subst 19449 118 7108 18548 19451
+ 1 7161
= 19407 19453
refl 19406
law 19455
subst 19454 1256 19137 19244 19456
subst 19409 19447 19410 19452 19457
subst 19409 19410 19405 19446 19458
subst 19408 19406 19405 19459 19456
+ 7134 13
+ 132 382
+ 19462 10553
= 19463 1
+ 1 19137
+ 117 19465
+ 5 19139
+ 132 19467
= 19468 1
+ 117 19137
+ 1 19470
+ 132 19139
+ 5 19472
= 19473 8
+ 132 25
= 19475 19049
spec 11000 5 11001
spec 19476 245 19477
refl 19471
law 19479
subst 19474 19470 19404 19478 19480
spec 7144 19137 11008
subst 19469 19471 19405 19481 19482
+ 245 13
+ 117 19484
+ 382 10553
+ 132 19486
= 19487 133
= 19486 1
+ 1 1256
+ 5 10389
= 19491 8
refl 19490
law 19493
subst 19492 1256 19137 19244 19494
spec 7099 5 19434
subst 19489 19490 19465 19495 19496
refl 19485
law 19498
subst 19488 19484 19465 19497 19499
+ 19462 1
+ 132 1695
= 19501 19502
+ 1256 1
= 19504 10997
all 19505
spec 23 117 2137
spec 19506 245 19507
spec 19503 13 19508
subst 19464 19485 19466 19500 19509
subst 19464 19466 19405 19483 19510
+ 7134 8
+ 19462 18
= 19513 19501
refl 19512
law 19515
subst 19514 8 13 10800 19516
+ 1 18
= 19399 19518
refl 19396
law 19520
subst 19519 7071 7134 19425 19521
subst 19403 19512 19461 19517 19522
subst 19403 19461 19405 19511 19523
subst 19403 19405 19406 19460 19524
subst 19402 118 17 19128 19525
subst 19400 1256 132 19118 19526
mp 19397 19398 19527
intro 19528
mp 19395 2137 19529
intro 19530
gen 19531
mp 121 2137 19532
intro 19533
dne 19534
mp 19390 2137 19535
intro 19536
gen 19537
mp 136 2137 19538
intro 19539
dne 19540
intro 19541
intro 19542
gen 19543
gen 19544
gen 19545
gen 19546
mp 150 19385 19547
intro 19548
= 7142 17
spec 4861 8 2137
+ 245 18
= 19552 1
= 19552 13
= 1 8743
subst 19555 7161 117 2137 8869
refl 117
law 19557
subst 974 117 7161 19556 19558
+ 1 18470
+ 8743 5
= 1 19561
= 19561 1
+ 9037 5
= 19564 1
+ 5 10547
spec 32 132 10858
+ 17 1256
= 19568 25
spec 7088 1 7089
refl 7143
law 19571
subst 19569 133 10547 19570 19572
+ 9037 1
+ 17 783
= 19574 19575
spec 10501 132 10502
spec 19576 1 19577
subst 19565 7143 19566 19573 19578
subst 19565 19566 19560 19567 19579
= 19561 13
spec 7088 5 7089
refl 7162
law 19583
subst 19581 7161 18470 19582 19584
subst 19563 19071 19560 19580 19585
subst 19562 7162 19560 19586 19584
+ 132 13
+ 245 10553
= 19589 1
+ 5 8743
= 19591 8
refl 19453
law 19593
subst 19592 7161 18470 19582 19594
spec 7100 1 7101
spec 10999 5 19596
subst 19590 19453 19560 19595 19597
= 19552 783
refl 7142
law 19600
subst 19599 8 13 10800 19601
subst 19553 19588 19560 19598 19602
subst 19553 19560 7162 19587 19603
subst 19554 7161 117 19559 19604
subst 19553 118 17 19128 19605
mp 19550 19551 19606
intro 19607
mp 4863 2137 19608
intro 19609
gen 19610
mp 121 2137 19611
intro 19612
dne 19613
mp 1608 2137 19614
intro 19615
gen 19616
mp 121 2137 19617
intro 19618
dne 19619
intro 19620
intro 19621
gen 19622
gen 19623
gen 19624
mp 131 19549 19625
intro 19626
= 13128 1
spec 111 0 2137
= 6834 1
subst 19630 5 1 2137 13132
mp 19628 19629 19631
intro 19632
intro 19633
gen 19634
gen 19635
mp 116 19627 19636
intro 19637
= 13153 198
spec 105 51 2137
= 1 6
subst 19641 198 435 13172 18864
subst 13157 435 198 19642 13155
mp 19639 19640 19643
intro 19644
gen 19645
mp 108 19638 19646
intro 19647
spec 100 1 2137
spec 3 1 2137
mp 3 19649 19650
intro 19651
gen 19652
mp 103 19648 19653
intro 19654
= 13158 1
spec 95 0 2137
mp 19656 19657 13162
intro 19658
gen 19659
mp 98 19655 19660
intro 19661
spec 90 1 2137
mp 56 19663 11133
intro 19664
gen 19665
mp 93 19662 19666
intro 19667
* 69 198
* 17 226
= 19669 19670
imp 84 19671
all 19672
* 59 0
* 1 0
* 5 19675
= 19674 19676
ind 84
* 69 0
= 19679 1
* 5 0
= 4524 70
= 1 19681
mul0 1
law 19684
refl 19675
law 19686
subst 19683 19675 0 19685 19687
refl 19681
law 19689
subst 19682 0 19675 19688 19690
= 1 4524
mul0 5
law 19693
subst 19692 19681 0 19694 19690
subst 3144 19681 19676 19691 19695
mul0 59
law 19697
subst 19680 0 19676 19696 19698
mp 19677 19678 19699
* 924 6
= 19701 1
+ 82 69
* 924 5
+ 19704 924
= 19705 1
+ 83 69
+ 13822 924
= 19708 1
+ 59 5
* 17 19710
+ 69 17
* 117 19712
= 19713 1104
= 1 18444
mulS 5 1
law 19716
refl 226
law 19718
subst 19715 226 19710 19717 19719
refl 19711
law 19721
subst 19714 19710 226 19720 19722
= 1 19713
* 117 960
+ 13822 1104
= 19725 19726
spec 11414 59 11415
spec 19727 5 19728
subst 19724 19711 19707 19729 19722
subst 19709 19711 19670 19723 19730
= 19705 12911
refl 19703
law 19733
subst 19732 82 83 2137 19734
subst 19706 19707 19670 19731 19735
mulS 69 1
law 19737
subst 19702 19703 19670 19736 19738
intro 19739
gen 19740
mp 19673 19700 19741
gen 19742
gen 19743
mp 87 19668 19744
intro 19745
+ 117 17
* 19747 5
= 19748 1
* 1 18
* 5 19747
= 19751 1
+ 822 64
+ 6188 3879
= 19754 1
+ 70 64
+ 153 3879
= 19757 938
spec 66 1 2137
spec 65 5 19759
refl 19756
law 19761
subst 19758 64 59 19760 19762
= 19754 18524
spec 65 17 19759
refl 19753
law 19766
subst 19764 822 70 19765 19767
subst 19755 19756 77 19763 19768
* 5 118
+ 6188 59
= 19770 19771
spec 73 17 10648
spec 19772 5 19773
subst 19752 19753 77 19769 19774
* 19747 1
* 1 19747
= 19776 19777
spec 66 18 2137
spec 19778 1 19779
subst 19749 19750 77 19775 19780
gen 19781
gen 19782
gen 19783
mp 81 19746 19784
intro 19785
* 17 18649
+ 69 225
= 19787 19788
imp 72 19789
all 19790
* 5 13158
+ 59 19681
= 19792 19793
ind 72
* 17 13128
= 19796 1
= 69 1
+ 59 0
+ 69 0
= 19800 960
refl 19799
law 19802
subst 19801 0 19681 19695 19803
= 1 19800
add0 59
law 19806
subst 19805 19799 59 19807 19803
subst 19798 19799 19793 19804 19808
= 19796 70
refl 19792
law 19811
subst 19810 13158 1 13162 19812
subst 19797 59 19793 19809 19813
mp 19794 19795 19814
* 117 18665
= 19816 1
* 17 9
* 117 18663
= 19819 1
+ 68 17
* 117 18
+ 19822 117
= 19823 1
+ 71 17
+ 924 153
+ 19826 117
= 19827 1
+ 70 17
+ 69 19829
+ 153 117
+ 924 19831
= 19832 925
mulS 17 1
law 19834
subst 18365 225 19829 19835 18367
refl 19830
law 19837
subst 19833 19829 225 19836 19838
+ 19826 1
+ 924 938
= 19840 19841
+ 15670 1
+ 886 8
= 19843 19844
all 19845
spec 23 69 2137
spec 19846 70 19847
spec 19842 17 19848
subst 19828 19830 19788 19839 19849
= 19823 7108
refl 19821
law 19852
subst 19851 68 71 2137 19853
subst 19824 19825 19788 19850 19854
mulS 17 8
law 19856
subst 19820 19821 19788 19855 19857
= 19816 1104
refl 19787
law 19860
subst 19859 18649 9 18668 19861
subst 19817 19818 19788 19858 19862
intro 19863
gen 19864
mp 19791 19815 19865
gen 19866
gen 19867
mp 75 19786 19868
intro 19869
= 226 17234
imp 65 19871
all 19872
= 19675 48
ind 65
= 19681 1
subst 4449 48 0 4447 4451
subst 19876 0 48 19877 19685
mp 19874 19875 19878
= 18444 1
= 19712 1
+ 64 5
* 6 17
= 1 19883
spec 62 1 2137
spec 61 5 19885
refl 17234
law 19887
subst 19884 17234 19882 19886 19888
= 19712 42
refl 19710
law 19891
subst 19890 59 64 2137 19892
subst 19881 19882 17234 19889 19893
subst 19880 19710 17234 19894 19717
intro 19895
gen 19896
mp 19873 19879 19897
gen 19898
mp 67 19870 19899
intro 19900
* 6 198
+ 226 198
= 19902 19903
imp 61 19904
all 19905
+ 19675 0
= 17374 19907
ind 61
= 17378 1
+ 19681 0
= 1 19911
add0 19675
law 19913
refl 19907
law 19915
subst 19912 19907 19675 19914 19916
subst 3144 19675 19907 19917 19688
subst 19910 0 19907 19918 17382
mp 19908 19909 19919
* 173 6
= 19921 1
+ 13382 173
= 19923 1
+ 60 6
+ 69 5
+ 19926 173
= 19927 1
+ 60 5
s 19929
+ 19926 17
s 19931
= 19932 1
+ 19710 1
s 19934
+ 19712 5
s 19936
= 19937 1
+ 19710 198
+ 19712 6
= 19940 18889
refl 19939
law 19942
subst 19941 19710 226 19720 19943
= 1 19940
addS 19710 1
law 19946
subst 19945 19939 19935 19947 19943
subst 19938 19939 19903 19944 19948
= 19932 198
+ 19926 1
+ 960 5
= 19951 19952
+ 1239 1
+ 925 5
= 19954 19955
all 19956
spec 29 59 2137
spec 19957 1 19958
spec 19953 5 19959
refl 19930
law 19961
subst 19950 19929 19934 19960 19962
subst 19933 19935 19903 19949 19963
addS 60 5
law 19965
subst 19928 19930 19903 19964 19966
= 19923 18893
subst 19968 58 60 2137 17502
subst 19924 19925 19903 19967 19969
mulS 6 1
law 19971
subst 19922 17500 19903 19970 19972
intro 19973
gen 19974
mp 19906 19920 19975
gen 19976
mp 63 19901 19977
intro 19978
= 3302 198
imp 56 19980
all 19981
* 51 0
= 19983 0
ind 56
mul0 51
law 19986
mp 19984 19985 19987
* 51 6
= 19989 1
+ 55 51
+ 363 51
= 19992 1
+ 55 0
s 19994
+ 363 0
s 19996
= 19997 1
s 55
= 364 198
refl 19999
law 20001
subst 20000 55 1 2137 20002
= 19997 198
add0 55
law 20005
refl 19995
law 20007
subst 20004 19994 55 20006 20008
subst 19998 19999 198 20003 20009
addS 55 0
law 20011
subst 19993 19995 198 20010 20012
mulS 51 1
law 20014
subst 19990 19991 198 20013 20015
intro 20016
gen 20017
mp 19982 19988 20018
mp 57 19979 20019
intro 20020
= 10595 1
+ 19675 1
+ 19681 5
= 20024 1
= 20024 13
refl 20023
law 20027
subst 20026 19675 0 19685 20028
subst 20025 2 1 19650 20029
mulS 1 0
law 20031
subst 20022 20023 1 20030 20032
gen 20033
mp 54 20021 20034
intro 20035
* 0 198
= 20037 0
imp 49 20038
all 20039
* 0 0
= 20041 0
ind 49
mul0 0
law 20044
mp 20042 20043 20045
* 0 6
= 20047 1
+ 48 0
+ 4448 0
= 20050 1
add0 48
law 20052
subst 20051 48 0 2137 20053
mulS 0 1
law 20055
subst 20048 20049 0 20054 20056
intro 20057
gen 20058
mp 20040 20046 20059
mp 50 20036 20060
intro 20061
= 118 25
imp 20063 15668
= 133 8
imp 20065 4721
all 20066
spec 40 17 2137
spec 20067 5 20068
spec 20064 1 20069
= 140 1
= 18946 1
spec 14 5 13154
subst 20072 13 8 20073 2137
subst 20071 42 8 20074 18982
mp 36 20070 20075
intro 20076
gen 20077
gen 20078
gen 20079
mp 47 20062 20080
intro 20081
+ 17 198
= 20083 18649
imp 20084 37
imp 38 20085
all 20086
= 13128 13158
imp 20088 109
ind 38
subst 19630 13158 1 13162 2137
subst 903 13128 1 20091 18905
intro 20092
mp 20089 20090 20093
= 18941 9
inj 25 8
law 20096
+ 117 6
= 20098 1
subst 20099 18649 9 18668 2137
= 1 20098
addS 17 1
law 20102
refl 20083
law 20104
subst 20101 20083 18941 20103 20105
subst 18944 20083 9 20100 20106
mp 20095 20097 20107
mp 36 2137 20108
intro 20109
intro 20110
gen 20111
mp 20087 20094 20112
gen 20113
gen 20114
mp 41 20082 20115
intro 20116
+ 117 18
= 20118 1
+ 19747 5
= 20120 1
+ 10553 1
+ 17 117
+ 20123 1
= 20124 11265
spec 10501 17 10502
spec 20125 1 20126
= 20120 13
spec 7109 5 7110
refl 19
law 20130
subst 20128 18 10553 20129 20131
subst 20121 20122 31 20127 20132
= 1 20120
+ 19747 1
= 20135 11264
spec 7164 5 7165
spec 20136 1 20137
subst 20134 19 20 20138 20131
subst 20119 19 31 20133 20139
gen 20140
gen 20141
gen 20142
mp 35 20117 20143
intro 20144
+ 17 13
+ 140 17
= 1 20147
spec 7164 1 7165
spec 10500 5 20149
refl 26
law 20151
subst 20148 26 20146 20150 20152
= 20118 118
refl 20
law 20155
subst 20154 8 13 10800 20156
subst 20119 20146 26 20153 20157
subst 20121 20 26 20158 20138
gen 20159
gen 20160
gen 20161
mp 30 20145 20162
intro 20163
+ 18 198
+ 17 18649
= 20165 20166
imp 21 20167
all 20168
+ 8 0
+ 5 13158
= 20170 20171
ind 21
+ 18 0
= 20174 1
= 18 25
= 1 13128
refl 13158
law 20178
subst 20177 13158 1 13162 20179
refl 8
law 20181
subst 20176 1 13158 20180 20182
add0 8
law 20184
subst 20175 8 20171 20183 20185
mp 20172 20173 20186
+ 19747 6
= 20188 1
s 19
s 20120
= 20191 1
s 20
s 20118
= 20194 1
+ 17 9
+ 117 18663
= 20197 118
refl 20196
law 20199
subst 20198 9 18649 18671 20200
= 1 20197
addS 17 8
law 20203
subst 20202 20196 20193 20204 20200
subst 20195 20196 20166 20201 20205
= 20191 198
refl 20190
law 20208
subst 20207 19 20 2137 20209
subst 20192 20193 20166 20206 20210
addS 18 1
law 20212
subst 20189 20190 20166 20211 20213
intro 20214
gen 20215
mp 20169 20187 20216
gen 20217
gen 20218
mp 24 20164 20219
intro 20220
= 18649 13100
imp 14 20222
all 20223
= 13158 2
ind 14
+ 0 5
= 1 20227
refl 2
law 20229
subst 20228 2 1 19650 20230
subst 19628 1 2 20231 13162
mp 20225 20226 20232
s 13
= 1 13103
spec 11 1 2137
spec 10 5 20236
subst 20235 13100 20234 20237 13174
= 18663 198
refl 9
law 20240
subst 20239 8 13 2137 20241
subst 18664 20234 13100 20238 20242
subst 18901 9 13100 20243 18668
intro 20244
gen 20245
mp 20224 20233 20246
gen 20247
mp 16 20221 20248
intro 20249
+ 6 198
s 18649
= 20251 20252
imp 10 20253
all 20254
+ 198 0
= 20256 13159
ind 10
+ 6 0
= 20259 1
subst 18845 1 13158 20180 18864
add0 198
law 20262
subst 20260 198 13159 20261 20263
mp 20257 20258 20264
+ 173 6
= 20266 1
s 7
s 13106
= 20269 1
s 9
s 18663
= 20272 198
refl 20271
law 20274
subst 20273 9 18649 18671 20275
= 20269 198
refl 20268
law 20278
subst 20277 7 9 2137 20279
subst 20270 20271 20252 20276 20280
addS 6 1
law 20282
subst 20267 20268 20252 20281 20283
intro 20284
gen 20285
mp 20255 20265 20286
gen 20287
mp 12 20250 20288
intro 20289
+ 0 198
= 20291 198
imp 3 20292
all 20293
+ 0 0
= 20295 0
ind 3
add0 0
law 20298
mp 20296 20297 20299
+ 0 6
= 20301 1
s 2
s 20227
= 20304 198
refl 20303
law 20306
subst 20305 2 1 2137 20307
addS 0 1
law 20309
subst 20302 20303 198 20308 20310
intro 20311
gen 20312
mp 20294 20300 20313
mp 4 20290 20314"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 11 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (Nat.succ 0)))))))) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (n4 = (Nat.succ 0)))))))))))) :=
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
