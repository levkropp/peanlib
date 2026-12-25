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
= 71 15
= 9 15
imp 153 154
imp 153 5
= 17 71
imp 157 5
all 158
imp 159 5
* 71 1
= 161 58
imp 162 5
all 163
imp 164 5
= 17 0
imp 166 5
all 167
imp 168 5
= 64 58
imp 170 5
all 171
imp 172 5
= 22 81
imp 174 5
all 175
imp 176 5
imp 177 5
imp 173 178
imp 169 179
all 180
imp 181 5
imp 165 182
imp 183 5
imp 184 5
imp 160 185
imp 186 5
imp 156 187
imp 188 5
imp 155 189
imp 190 5
= 3 15
imp 153 192
= 17 9
imp 194 5
all 195
imp 196 5
* 9 1
= 198 58
imp 199 5
all 200
imp 201 5
= 64 71
imp 203 5
all 204
imp 205 5
imp 206 178
imp 169 207
all 208
imp 209 5
imp 202 210
imp 211 5
imp 212 5
imp 197 213
imp 214 5
imp 156 215
imp 216 5
imp 193 217
imp 218 5
= 22 71
imp 220 5
all 221
imp 222 5
= 1 9
imp 28 224
imp 223 225
all 226
imp 227 5
imp 197 228
imp 229 5
+ 71 1
= 231 15
imp 232 5
all 233
imp 234 5
= 3 14
imp 235 236
= 58 14
imp 238 236
v n8
= 57 240
imp 241 5
all 242
imp 243 5
v n9
* 0 245
s 246
+ 247 1
= 248 87
imp 249 5
all 250
imp 251 5
+ 92 246
= 71 253
imp 254 5
all 255
imp 256 5
imp 257 5
imp 252 258
imp 259 5
imp 80 260
imp 244 261
all 262
all 263
+ 107 1
s 81
* 266 0
s 267
= 265 268
imp 269 5
all 270
imp 271 5
* 1 268
+ 273 9
= 3 274
imp 275 5
all 276
imp 277 5
imp 278 5
imp 272 279
imp 280 5
imp 281 5
imp 264 282
imp 283 5
imp 284 5
imp 55 285
imp 286 5
imp 287 5
all 288
imp 289 5
imp 290 5
all 291
imp 292 5
* 1 0
= 294 81
imp 295 5
imp 293 296
imp 297 5
imp 298 5
all 299
imp 300 5
imp 238 5
= 161 0
imp 303 5
all 304
imp 305 5
imp 306 5
imp 302 307
imp 160 308
imp 309 5
imp 301 310
imp 311 5
imp 312 5
imp 239 313
imp 314 5
imp 315 5
imp 237 316
imp 317 5
imp 318 5
all 319
imp 320 5
imp 230 321
imp 230 5
= 0 14
imp 323 324
imp 325 5
imp 322 326
imp 327 5
= 57 81
imp 329 5
all 330
imp 331 5
* 0 240
s 333
+ 334 1
= 335 87
imp 336 5
all 337
imp 338 5
+ 92 333
= 71 340
imp 341 5
all 342
imp 343 5
imp 344 5
imp 339 345
imp 346 5
imp 80 347
imp 332 348
all 349
all 350
s 71
* 352 0
s 353
= 265 354
imp 355 5
all 356
imp 357 5
* 1 354
+ 359 9
= 3 360
imp 361 5
all 362
imp 363 5
imp 364 5
imp 358 365
imp 366 5
imp 367 5
imp 351 368
imp 369 5
imp 370 5
imp 55 371
imp 372 5
imp 373 5
all 374
imp 375 5
imp 376 5
all 377
imp 378 5
= 1 71
imp 379 380
imp 328 381
imp 219 382
imp 191 383
all 384
all 385
all 386
all 387
imp 152 388
all 389"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
= 184 0
imp 388 89
all 389
imp 390 89
v n6
* 5 392
s 393
+ 394 1
s 183
* 396 127
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 393
= 142 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 322 411
imp 391 412
all 413
all 414
+ 276 1
= 416 374
imp 417 89
all 418
imp 419 89
+ 379 127
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 428 89
imp 415 429
imp 430 89
imp 431 89
imp 387 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 1 51
imp 440 441
all 442
all 443
+ 51 1
= 445 6
imp 446 89
all 447
imp 448 89
all 449
= 294 17
imp 451 89
all 452
imp 453 89
imp 454 89
imp 293 455
imp 456 89
imp 457 89
all 458
imp 459 89
all 460
all 461
imp 331 322
all 463
all 464
all 465
all 466
imp 322 89
all 468
imp 469 89
all 470
all 471
all 472
s 392
= 184 474
imp 475 89
all 476
imp 477 89
v n7
* 5 479
s 480
+ 481 1
= 482 398
imp 483 89
all 484
imp 485 89
+ 403 480
= 142 487
imp 488 89
all 489
imp 490 89
imp 491 89
imp 486 492
imp 493 89
imp 322 494
imp 478 495
all 496
all 497
s 253
* 499 5
s 500
= 416 501
imp 502 89
all 503
imp 504 89
* 1 501
+ 506 127
= 17 507
imp 508 89
all 509
imp 510 89
imp 511 89
imp 505 512
imp 513 89
imp 514 89
imp 498 515
imp 516 89
imp 517 89
imp 387 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
= 184 479
imp 527 89
all 528
imp 529 89
v n8
* 5 531
s 532
+ 533 1
= 534 398
imp 535 89
all 536
imp 537 89
+ 403 532
= 142 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 538 544
imp 545 89
imp 322 546
imp 530 547
all 548
all 549
* 256 5
s 551
= 416 552
imp 553 89
all 554
imp 555 89
* 1 552
+ 557 127
= 17 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
imp 565 89
imp 550 566
imp 567 89
imp 568 89
imp 387 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
* 1 127
= 5 578
imp 579 89
imp 577 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 526 585
all 586
all 587
all 588
= 254 552
imp 590 89
all 591
imp 592 89
+ 557 142
= 17 594
imp 595 89
all 596
imp 597 89
imp 598 89
imp 593 599
imp 600 89
imp 601 89
imp 550 602
imp 603 89
imp 604 89
imp 387 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 577 119
imp 613 614
all 615
all 616
all 617
all 618
imp 188 123
all 620
all 621
imp 201 89
imp 623 219
all 624
all 625
= 372 5
imp 627 89
all 628
imp 629 89
= 59 17
imp 631 89
all 632
imp 633 89
= 59 127
imp 635 89
all 636
imp 637 89
imp 638 89
imp 249 639
imp 630 640
all 641
imp 642 89
imp 634 643
imp 644 89
imp 645 89
imp 630 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 651 89
all 642
imp 652 653
all 654
= 59 142
imp 656 89
all 657
imp 658 89
imp 659 89
imp 249 660
imp 630 661
all 662
imp 663 89
imp 638 664
imp 665 89
imp 666 89
imp 630 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 634 672
imp 630 673
all 674
all 675
= 5 51
imp 677 441
imp 677 89
imp 679 648
imp 680 89
imp 678 681
imp 682 89
imp 683 89
all 684
imp 685 89
all 686
= 17 51
imp 688 441
imp 688 89
imp 690 669
imp 691 89
imp 689 692
imp 693 89
imp 694 219
all 695
imp 634 696
imp 630 697
all 698
all 699
= 70 5
imp 701 89
all 702
imp 703 89
imp 441 89
= 1 5
imp 705 706
imp 634 707
all 708
imp 709 89
imp 630 710
imp 711 89
imp 712 89
imp 202 713
imp 679 714
imp 704 715
all 716
all 717
= 372 17
imp 719 89
all 720
imp 721 89
imp 201 713
imp 722 723
imp 704 724
all 725
all 726
imp 706 89
imp 728 89
imp 705 729
imp 730 89
imp 731 89
imp 634 732
imp 733 89
imp 734 89
all 735
imp 736 89
imp 713 737
imp 630 738
all 739
= 48 5
imp 741 89
all 742
imp 743 89
imp 744 206
all 745
= 5 0
imp 747 89
imp 207 748
imp 704 749
all 750
all 751
= 445 5
imp 753 89
all 754
imp 755 89
= 25 69
imp 757 89
all 758
imp 759 89
imp 756 760
all 761
all 762
imp 207 123
imp 704 764
all 765
all 766
imp 249 89
imp 630 768
imp 769 89
imp 770 89
imp 634 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 713 776
imp 630 777
all 778
imp 634 89
imp 249 780
imp 630 781
all 782
imp 783 89
imp 630 784
imp 785 89
imp 712 786
imp 786 712
imp 788 89
imp 787 789
imp 790 89
all 791
* 127 1
= 793 17
imp 794 89
all 795
imp 796 89
= 793 5
imp 798 89
all 799
imp 800 89
imp 704 801
imp 797 802
all 803
all 804
all 805
imp 648 712
all 807
all 808
imp 683 712
all 810
imp 705 811
all 812
imp 683 634
all 814
all 815
* 5 255
s 817
+ 818 1
= 819 398
imp 820 89
all 821
imp 822 89
+ 403 817
= 142 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 823 829
imp 830 89
imp 322 831
imp 391 832
all 833
all 834
imp 387 89
imp 835 836
imp 837 89
imp 838 89
imp 387 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
all 847
= 445 17
imp 849 89
all 850
imp 851 89
= 445 69
imp 853 89
all 854
imp 855 89
imp 756 856
imp 852 857
all 858
all 859
= 793 69
imp 861 89
all 862
imp 863 89
imp 797 864
all 865
all 866
all 867
= 8 127
imp 869 89
all 870
imp 871 89
imp 872 634
imp 756 873
all 874
imp 136 89
imp 875 876
imp 877 89
imp 878 89
imp 756 879
imp 880 89
imp 881 89
all 882
imp 883 89
all 884
all 885
imp 756 212
all 887
* 5 5
* 5 889
s 890
= 58 891
imp 892 89
all 893
imp 894 89
imp 756 895
all 896
* 127 17
* 898 59
* 163 70
= 899 900
all 901
all 902
all 903
all 904
= 445 142
imp 906 89
all 907
imp 908 89
= 8 142
imp 910 89
all 911
imp 912 89
= 59 255
imp 914 89
all 915
imp 916 89
imp 913 917
imp 756 918
all 919
= 25 127
imp 921 89
all 922
imp 923 89
* 183 255
s 925
* 926 5
* 276 255
s 928
* 929 1
s 930
= 927 931
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 249 938
imp 924 939
imp 920 940
imp 909 941
all 942
all 943
all 944
all 945
s 70
* 5 947
+ 948 1
* 17 949
s 950
s 69
* 952 947
= 951 953
all 954
all 955
all 956
imp 219 638
imp 756 958
all 959
= 7 127
imp 961 89
all 962
imp 963 89
* 6 142
s 965
* 966 1
* 338 17
s 968
= 967 969
imp 970 89
all 971
imp 972 89
imp 964 973
all 974
imp 975 89
all 976
imp 977 89
imp 960 978
imp 852 979
all 980
all 981
s 281
+ 898 5
* 983 984
+ 17 985
* 1 984
+ 987 17
* 988 276
+ 989 5
= 986 990
all 991
all 992
all 993
all 994
* 338 1
= 996 5
imp 997 89
all 998
imp 999 89
+ 255 5
= 1001 344
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 342 1006
imp 1007 89
imp 1000 1008
imp 351 1009
all 1010
all 1011
all 1012
all 1013
all 1014
= 445 127
imp 1016 89
all 1017
imp 1018 89
imp 872 659
imp 756 1020
all 1021
= 5 344
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 342 1027
imp 1028 89
= 184 255
imp 1030 89
all 1031
imp 1032 89
* 183 392
s 1034
= 7 1035
imp 1036 89
all 1037
imp 1038 89
* 1 1035
+ 1040 5
= 479 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1039 1046
imp 1047 89
= 127 1041
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1039 1053
imp 1054 89
imp 1048 1055
imp 1033 1056
all 1057
all 1058
imp 1059 89
imp 1029 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 872 1065
imp 1022 1066
imp 1019 1067
all 1068
all 1069
all 1070
all 1071
imp 322 913
all 1073
all 1074
all 1075
all 1076
= 143 5
imp 1078 89
all 1079
imp 1080 89
* 183 142
s 1082
= 7 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 5
= 127 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1048 1096
imp 1033 1097
all 1098
all 1099
imp 1100 89
all 1101
imp 1102 89
imp 1081 1103
imp 875 1104
imp 756 1105
all 1106
all 1107
all 1108
all 1109
s 261
= 416 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 127
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
= 184 392
imp 1125 89
all 1126
imp 1127 89
* 183 479
s 1129
= 7 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 5
= 531 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1143 322
imp 1128 1144
all 1145
all 1146
imp 1147 89
imp 1124 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
all 1156
all 1157
all 1158
all 1159
* 183 531
s 1161
= 7 1162
imp 1163 89
all 1164
imp 1165 89
v n9
* 1 1162
+ 1168 5
= 1167 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1166 1174
imp 1175 89
imp 1176 1048
imp 1033 1177
all 1178
all 1179
= 184 127
imp 1181 89
all 1182
imp 1183 89
= 255 1089
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1087 1189
imp 1190 89
imp 1191 1048
imp 1184 1192
imp 1180 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
all 1200
imp 1128 495
all 1202
all 1203
imp 1124 89
imp 1204 1205
imp 1206 89
imp 1207 89
imp 387 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
* 127 255
s 1217
+ 1218 1
= 1219 501
imp 1220 89
all 1221
imp 1222 89
+ 506 1217
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 1231 89
imp 498 1232
imp 1233 89
imp 1234 89
imp 387 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1216 1243
all 1244
all 1245
all 1246
imp 1216 89
all 1248
imp 1249 89
all 1250
all 1251
* 5 1167
s 1253
+ 1254 1
= 1255 398
imp 1256 89
all 1257
imp 1258 89
+ 403 1253
= 142 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 322 1267
imp 1128 1268
all 1269
all 1270
imp 1271 1205
imp 1272 89
imp 1273 89
imp 387 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
+ 531 392
= 184 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 1268
all 1288
all 1289
* 255 127
s 1291
+ 1292 1
+ 392 142
s 1294
* 1295 5
s 1296
= 1293 1297
imp 1298 89
all 1299
imp 1300 89
* 1 1297
+ 1302 1291
= 17 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1301 1308
imp 1309 89
imp 1310 89
imp 1290 1311
imp 1312 89
imp 1313 89
imp 387 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1282 1322
all 1323
all 1324
imp 1216 1325
all 1326
all 1327
all 1328
= 184 531
imp 1330 89
all 1331
imp 1332 89
imp 1333 1268
all 1334
all 1335
* 474 5
s 1337
= 254 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 142
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 89
imp 1336 1352
imp 1353 89
imp 1354 89
imp 387 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 530 1268
all 1364
all 1365
imp 1366 566
imp 1367 89
imp 1368 89
imp 387 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 704
imp 1363 1378
imp 147 1379
all 1380
all 1381
all 1382
all 1383
all 1384
= 184 51
imp 1386 89
all 1387
imp 1388 89
imp 1389 832
all 1390
all 1391
* 371 5
s 1393
= 416 1394
imp 1395 89
all 1396
imp 1397 89
* 1 1394
+ 1399 127
= 17 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1398 1405
imp 1406 89
imp 1407 89
imp 1392 1408
imp 1409 89
imp 1410 89
imp 387 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
all 1419
imp 634 119
imp 704 1421
all 1422
all 1423
= 59 51
imp 1425 89
all 1426
imp 1427 89
imp 1428 441
all 1429
imp 231 89
all 1431
imp 1432 89
imp 1433 206
all 1434
imp 634 634
imp 102 1436
all 1437
imp 1438 89
imp 92 1439
imp 1440 89
imp 1441 89
imp 102 1442
imp 1443 89
all 1444
+ 69 1
= 1446 127
imp 1447 89
imp 964 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 756 1456
all 1457
all 1458
= 17 0
= 1 127
imp 1460 1461
+ 793 5
= 1463 142
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 964 1468
imp 1469 89
imp 1019 1470
imp 1471 89
imp 1462 1472
imp 1473 89
imp 1450 1474
all 1475
all 1476
all 1477
all 1478
= 1 17
imp 747 1480
+ 70 5
= 1482 127
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 249 1487
imp 1488 89
imp 852 1489
imp 1490 89
imp 1481 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
all 1496
all 1497
imp 638 634
imp 659 1499
all 1500
imp 1501 89
imp 634 1502
imp 1503 89
imp 1504 89
imp 638 1505
imp 1506 89
imp 659 634
imp 638 1508
all 1509
imp 1510 89
imp 638 1511
imp 1512 89
imp 1513 89
imp 634 1514
imp 1515 89
imp 1507 1516
all 1517
all 1518
all 1519
= 793 18
imp 1521 89
all 1522
imp 1523 89
imp 1524 801
imp 797 1525
all 1526
all 1527
all 1528
imp 1524 797
imp 801 1530
all 1531
all 1532
all 1533
+ 17 163
+ 0 793
= 1535 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 704
all 1544
all 1545
* 255 5
+ 142 1547
* 255 1
+ 127 1549
= 1548 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
+ 127 1547
+ 17 1549
= 1558 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 1548 1559
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1566 1573
imp 1557 1574
all 1575
all 1576
all 1577
all 1578
* 142 5
+ 127 1580
* 142 1
+ 17 1582
= 1581 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
+ 17 1580
+ 127 1582
= 1591 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1590 1599
all 1600
all 1601
all 1602
= 1582 127
imp 1604 89
all 1605
imp 1606 89
imp 1590 1566
imp 1607 1608
all 1609
all 1610
all 1611
all 1612
imp 704 1543
all 1614
all 1615
imp 917 634
imp 659 1617
all 1618
imp 1619 89
imp 659 1620
imp 1621 89
imp 1622 89
imp 638 1623
imp 1624 89
imp 638 1617
all 1626
imp 1627 89
imp 659 1628
imp 1629 89
imp 1630 89
imp 634 1631
imp 1632 89
imp 1625 1633
imp 1557 1634
all 1635
all 1636
all 1637
all 1638
imp 1460 747
= 7 142
imp 1641 89
all 1642
imp 1643 89
+ 898 1
= 1645 142
imp 1646 89
imp 1644 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1019 1652
imp 1653 89
imp 1640 1654
imp 1655 89
imp 1450 1656
all 1657
all 1658
all 1659
all 1660
imp 747 206
imp 852 1453
imp 1663 89
imp 1662 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
all 1669
all 1670
= 416 255
imp 1672 89
all 1673
imp 1674 89
* 142 127
+ 1676 17
= 1677 255
imp 1678 89
imp 1675 1679
imp 1680 89
= 7 255
imp 1682 89
all 1683
imp 1684 89
+ 1580 1
= 1686 255
imp 1687 89
imp 1685 1688
imp 1689 89
= 127 5
= 17 1
imp 1692 89
imp 1691 1693
imp 1694 89
imp 1690 1695
imp 1681 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
imp 1474 1450
imp 1656 1704
imp 1019 1705
all 1706
all 1707
all 1708
all 1709
imp 1474 1447
imp 1656 1711
all 1712
all 1713
all 1714
all 1715
+ 142 793
= 1535 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1493 1724
all 1725
all 1726
all 1727
= 127 0
= 5 17
imp 1729 1730
= 184 142
imp 1732 89
all 1733
imp 1734 89
+ 1582 17
= 1736 127
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 909 1743
imp 1744 89
imp 1731 1745
imp 1746 89
imp 917 1508
all 1748
imp 1749 89
imp 638 1750
imp 1751 89
imp 1752 89
imp 659 1753
imp 1754 89
imp 1633 1755
imp 1747 1756
all 1757
all 1758
all 1759
all 1760
imp 1507 89
all 1762
imp 1763 89
imp 924 1764
all 1765
all 1766
all 1767
all 1764
all 1769
* 898 1
= 1771 163
imp 1772 89
all 1773
imp 1774 89
imp 704 1775
all 1776
all 1777
all 1778
imp 1460 89
imp 1775 704
imp 1780 1781
all 1782
all 1783
all 1784
= 793 255
imp 1786 89
all 1787
imp 1788 89
= 793 142
imp 1790 89
all 1791
imp 1792 89
= 59 392
imp 1794 89
all 1795
imp 1796 89
imp 917 659
imp 1797 1798
all 1799
imp 1800 89
imp 1793 1801
imp 1802 89
imp 1803 89
imp 1789 1804
imp 1805 89
* 17 255
= 59 1807
imp 1808 89
all 1809
imp 1810 89
* 17 142
= 59 1812
imp 1813 89
all 1814
imp 1815 89
* 17 127
= 59 1817
imp 1818 89
all 1819
imp 1820 89
imp 1816 1821
imp 1811 1822
imp 1806 1823
all 1824
all 1825
all 1826
all 1827
all 1828
imp 119 704
all 1830
all 1831
imp 634 441
imp 638 1833
all 1834
= 55 17
imp 1836 89
all 1837
imp 1838 89
imp 634 1428
imp 638 1840
all 1841
imp 1842 89
imp 97 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1835 1848
all 1849
all 1850
imp 638 441
imp 634 1852
all 1853
= 59 898
imp 1855 89
all 1856
imp 1857 89
imp 1858 638
imp 638 1858
imp 1860 89
imp 1859 1861
imp 1862 89
imp 1854 1863
all 1864
all 1865
all 1866
imp 659 441
imp 634 1868
all 1869
imp 1858 634
imp 634 1858
imp 1872 89
imp 1871 1873
imp 1874 89
imp 1870 1875
all 1876
all 1877
all 1878
= 372 127
imp 1880 89
all 1881
imp 1882 89
imp 705 1461
imp 659 1884
all 1885
imp 1886 89
imp 1883 1887
imp 1888 89
imp 797 89
imp 1890 801
imp 864 1891
imp 1891 864
imp 1893 89
imp 1892 1894
imp 1895 89
imp 1889 1896
all 1897
all 1898
all 1899
s 479
= 184 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 547
all 1906
all 1907
s 256
* 1909 5
s 1910
= 416 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 127
= 17 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
imp 1924 89
imp 1908 1925
imp 1926 89
imp 1927 89
imp 387 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
* 5 127
= 1 1937
imp 1936 1938
imp 613 1939
all 1940
all 1941
all 1942
all 1943
imp 705 1480
imp 638 1945
all 1946
imp 1947 89
imp 722 1948
imp 1949 89
= 1582 5
imp 1951 89
all 1952
imp 1953 89
imp 1954 1607
imp 1216 1955
all 1956
all 1957
imp 1950 1958
all 1959
all 1960
* 5 51
s 1962
+ 1963 1
= 1964 398
imp 1965 89
all 1966
imp 1967 89
+ 403 1962
= 142 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
imp 322 1976
imp 1033 1977
all 1978
all 1979
* 276 5
s 1981
= 372 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 51
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 89
imp 1980 1996
imp 1997 89
imp 1998 89
imp 387 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
all 2007
+ 256 1
= 2009 1338
imp 2010 89
all 2011
imp 2012 89
+ 1343 255
= 17 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
imp 2021 89
imp 1336 2022
imp 2023 89
imp 2024 89
imp 387 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 688 677
= 70 127
imp 2035 89
all 2036
imp 2037 89
imp 964 660
imp 630 2039
all 2040
imp 2041 89
imp 2038 2042
imp 2043 89
imp 2044 89
imp 722 2045
imp 2046 89
imp 690 2047
imp 2048 89
imp 2034 2049
imp 2050 89
= 142 51
imp 2052 441
imp 2052 89
imp 1797 89
imp 249 2055
imp 630 2056
all 2057
imp 2058 89
imp 917 2059
imp 2060 89
imp 2061 89
imp 630 2062
imp 2063 89
imp 2054 2064
imp 2065 89
imp 2053 2066
imp 2067 89
imp 2068 119
imp 2051 2069
imp 2033 2070
all 2071
all 2072
all 2073
imp 207 2074
all 2075
all 2076
imp 683 706
all 2078
imp 712 2079
all 2080
imp 683 1461
imp 613 2082
all 2083
all 2084
imp 207 2085
imp 1950 2086
all 2087
all 2088
= 372 255
imp 2090 89
all 2091
imp 2092 89
v n10
* 5 2094
s 2095
+ 2096 1
= 2097 398
imp 2098 89
all 2099
imp 2100 89
+ 403 2095
= 142 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2101 2107
imp 2108 89
imp 322 2109
imp 530 2110
all 2111
all 2112
imp 2113 566
imp 2114 89
imp 2115 89
imp 387 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
= 64 127
imp 2124 2125
all 2126
= 1549 5
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
= 184 1167
imp 2133 89
all 2134
imp 2135 89
imp 2136 2110
all 2137
all 2138
* 1901 5
s 2140
= 416 2141
imp 2142 89
all 2143
imp 2144 89
* 1 2141
+ 2146 127
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2145 2152
imp 2153 89
imp 2154 89
imp 2139 2155
imp 2156 89
imp 2157 89
imp 387 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 659
all 2167
= 143 17
imp 2169 89
all 2170
imp 2171 89
imp 2168 2172
imp 2172 2168
imp 2174 89
imp 2173 2175
imp 2176 89
imp 2132 2177
imp 2127 2178
imp 1780 2179
imp 2093 2180
all 2181
all 2182
all 2183
all 2184
all 2185
+ 255 1
= 2187 51
imp 2188 89
all 2189
imp 2190 89
imp 2191 1460
imp 1729 1460
imp 1333 2110
all 2194
all 2195
= 416 1338
imp 2197 89
all 2198
imp 2199 89
+ 1343 127
= 17 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 2208 89
imp 2196 2209
imp 2210 89
imp 2211 89
imp 387 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
* 1 17
= 2221 142
imp 2222 89
imp 2220 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 1729 89
= 1549 17
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2229 2234
imp 2093 2235
imp 2236 89
imp 2228 2237
imp 2238 89
imp 2239 89
imp 2193 2240
imp 2241 89
imp 2242 89
imp 2192 2243
imp 2244 89
imp 1377 2125
imp 2245 2246
all 2247
all 2248
all 2249
all 2250
all 2251
= 143 51
imp 2253 89
all 2254
imp 2255 89
imp 2256 747
imp 2125 89
imp 1377 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
= 372 142
imp 2264 89
all 2265
imp 2266 89
imp 1954 89
imp 1780 2268
imp 2267 2269
imp 2270 89
imp 2263 2271
imp 2272 89
imp 2273 89
imp 1640 2274
imp 2275 89
imp 2276 89
imp 2257 2277
imp 2278 89
all 2246
imp 2279 2280
all 2281
all 2282
all 2283
all 2284
imp 2279 2270
all 2286
all 2287
all 2288
all 2289
imp 1377 659
all 2291
imp 2279 2292
all 2293
all 2294
all 2295
all 2296
= 128 51
imp 2298 89
all 2299
imp 2300 89
imp 2301 747
= 0 0
imp 2303 747
= 64 0
imp 2305 89
imp 577 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2303 89
imp 801 89
imp 2312 2313
imp 1883 2314
imp 2315 89
imp 2311 2316
imp 2317 89
imp 2318 89
imp 2304 2319
imp 2320 89
imp 2321 89
imp 2302 2322
imp 2323 89
imp 2324 747
all 2325
all 2326
all 2327
imp 2279 2257
all 2329
all 2330
all 2331
all 2332
+ 392 1
= 2334 51
imp 2335 89
all 2336
imp 2337 89
imp 2338 1729
= 142 0
imp 2340 1729
v n11
* 5 2342
s 2343
+ 2344 1
= 2345 398
imp 2346 89
all 2347
imp 2348 89
+ 403 2343
= 142 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2349 2355
imp 2356 89
imp 322 2357
imp 2136 2358
all 2359
all 2360
imp 2361 2155
imp 2362 89
imp 2363 89
imp 387 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
= 578 255
imp 2373 89
imp 2372 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
= 372 392
imp 2380 89
all 2381
imp 2382 89
imp 2340 89
* 392 1
= 2385 127
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2383 2391
imp 2392 89
imp 2379 2393
imp 2394 89
imp 2395 89
imp 2341 2396
imp 2397 89
imp 2398 89
imp 2339 2399
imp 2400 89
imp 2338 747
imp 2340 747
imp 530 2358
all 2404
all 2405
imp 2406 566
imp 2407 89
imp 2408 89
imp 387 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
= 64 255
imp 2418 89
imp 2417 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
= 2385 5
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2384 2429
imp 2383 2430
imp 2431 89
imp 2424 2432
imp 2433 89
imp 2434 89
imp 2403 2435
imp 2436 89
imp 2437 89
imp 2402 2438
imp 2439 89
imp 2440 1691
imp 2401 2441
all 2442
all 2443
all 2444
all 2445
all 2446
all 2447
imp 2440 89
all 2449
imp 2450 89
imp 2451 1480
all 2452
imp 2279 2453
all 2454
all 2455
all 2456
all 2457
imp 1216 756
all 2459
all 2460
imp 756 2461
all 2462
imp 206 747
= 52 5
imp 2465 89
imp 577 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
= 793 51
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 207 2476
imp 1883 2477
imp 2478 89
imp 2471 2479
imp 2480 89
imp 2481 89
imp 2464 2482
imp 2483 89
imp 2484 89
imp 2302 2485
imp 2486 89
imp 1216 2487
imp 1883 2488
all 2489
all 2490
all 2491
imp 2191 747
imp 2124 2258
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 1780 2132
imp 2093 2499
imp 2500 89
imp 2498 2501
imp 2502 89
imp 2503 89
imp 1640 2504
imp 2505 89
imp 2506 89
imp 2493 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 1480
imp 613 2513
all 2514
all 2515
imp 722 2516
all 2517
all 2518
imp 1729 747
= 64 142
imp 2521 89
imp 577 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2229 2313
imp 1883 2528
imp 2529 89
imp 2527 2530
imp 2531 89
imp 2532 89
imp 2520 2533
imp 2534 89
imp 2535 89
imp 2302 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 1950 2541
imp 1950 89
imp 2543 206
imp 2544 89
imp 2542 2545
imp 2546 89
imp 2547 2541
imp 1950 2548
all 2549
all 2550
all 2551
= 1 142
imp 705 2553
imp 917 2554
all 2555
imp 2556 89
imp 2267 2557
imp 2558 89
imp 2559 2512
imp 2559 89
imp 2561 206
imp 2562 89
imp 2560 2563
imp 2564 89
imp 2565 1480
imp 613 2566
all 2567
all 2568
imp 1950 2569
all 2570
all 2571
imp 1033 412
all 2573
all 2574
= 2009 1982
imp 2576 89
all 2577
imp 2578 89
+ 1987 255
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2579 2585
imp 2586 89
imp 2587 89
imp 2575 2588
imp 2589 89
imp 2590 89
imp 387 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 756 2600
imp 2601 89
imp 2602 89
imp 1950 2603
imp 2604 89
imp 2605 89
imp 872 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 219 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
= 127 51
imp 2618 688
imp 2618 89
imp 917 89
imp 1644 2621
imp 630 2622
all 2623
imp 2624 89
imp 1793 2625
imp 2626 89
imp 2627 89
imp 1883 2628
imp 2629 89
imp 2620 2630
imp 2631 89
imp 2619 2632
imp 2633 89
imp 2256 1460
imp 2340 1460
imp 1336 2209
imp 2637 89
imp 2638 89
imp 387 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 2419
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2384 2268
imp 2267 2653
imp 2654 89
imp 2652 2655
imp 2656 89
imp 2657 89
imp 2636 2658
imp 2659 89
imp 2660 89
imp 2635 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 1889 2666
imp 1889 89
imp 2668 747
imp 2669 89
imp 2667 2670
imp 2671 89
imp 1216 1461
imp 2672 2673
imp 2634 2674
all 2675
all 2676
all 2677
imp 2617 2678
all 2679
imp 669 119
imp 2047 2681
all 2682
all 2683
all 2684
imp 694 119
imp 2051 2686
all 2687
all 2688
all 2689
imp 1128 547
all 2691
all 2692
imp 2693 1205
imp 2694 89
imp 2695 89
imp 387 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
= 255 0
imp 2705 1460
= 64 392
imp 2707 89
imp 2220 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2705 89
imp 2714 2132
imp 2093 2715
imp 2716 89
imp 2713 2717
imp 2718 89
imp 2719 89
imp 2706 2720
imp 2721 89
imp 2722 89
imp 2192 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2559 2728
imp 2561 747
imp 2730 89
imp 2729 2731
imp 2732 89
imp 2052 2618
= 1582 255
imp 2735 89
all 2736
imp 2737 89
imp 1685 2055
imp 630 2739
all 2740
imp 2741 89
imp 2738 2742
imp 2743 89
imp 2744 89
imp 2267 2745
imp 2746 89
imp 2054 2747
imp 2748 89
imp 2734 2749
imp 2750 89
= 255 51
imp 2752 2052
imp 2752 89
= 1549 392
imp 2755 89
all 2756
imp 2757 89
= 7 392
imp 2759 89
all 2760
imp 2761 89
= 59 479
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2762 2767
imp 630 2768
all 2769
imp 2770 89
imp 2758 2771
imp 2772 89
imp 2773 89
imp 2093 2774
imp 2775 89
imp 2754 2776
imp 2777 89
imp 2753 2778
imp 2779 89
= 1 255
imp 705 2781
imp 1797 2782
all 2783
imp 2784 89
imp 2093 2785
imp 2786 89
= 392 0
imp 2788 1729
= 64 479
imp 2790 89
imp 2372 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2788 89
imp 2797 2429
imp 2383 2798
imp 2799 89
imp 2796 2800
imp 2801 89
imp 2802 89
imp 2789 2803
imp 2804 89
imp 2805 89
imp 2339 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2787 2811
imp 2787 89
imp 2813 1460
imp 2814 89
imp 2812 2815
imp 2816 89
imp 1377 2781
imp 2817 2818
imp 2780 2819
= 392 51
imp 2821 2752
imp 2821 89
= 2385 479
imp 2824 89
all 2825
imp 2826 89
= 7 479
imp 2828 89
all 2829
imp 2830 89
= 59 531
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2831 2836
imp 630 2837
all 2838
imp 2839 89
imp 2827 2840
imp 2841 89
imp 2842 89
imp 2383 2843
imp 2844 89
imp 2823 2845
imp 2846 89
imp 2822 2847
imp 2848 89
= 1 392
imp 705 2850
imp 2766 2851
all 2852
imp 2853 89
imp 2383 2854
imp 2855 89
+ 479 1
= 2857 51
imp 2858 89
all 2859
imp 2860 89
imp 2861 1460
= 479 0
imp 2863 1460
v n12
* 5 2865
s 2866
+ 2867 1
= 2868 398
imp 2869 89
all 2870
imp 2871 89
+ 403 2866
= 142 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2872 2878
imp 2879 89
imp 322 2880
imp 1333 2881
all 2882
all 2883
imp 2884 2209
imp 2885 89
imp 2886 89
imp 387 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
= 64 531
imp 2896 89
imp 2895 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
= 372 479
imp 2903 89
all 2904
imp 2905 89
imp 2863 89
* 479 1
= 2908 5
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2907 2913
imp 2906 2914
imp 2915 89
imp 2902 2916
imp 2917 89
imp 2918 89
imp 2864 2919
imp 2920 89
imp 2921 89
imp 2862 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2856 2927
imp 2856 89
imp 2929 747
imp 2930 89
imp 2928 2931
imp 2932 89
imp 1128 2110
all 2934
all 2935
imp 2936 1205
imp 2937 89
imp 2938 89
imp 387 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 2850
imp 2933 2948
imp 2849 2949
all 2950
= 479 51
imp 2952 688
imp 2952 89
= 793 531
imp 2955 89
all 2956
imp 2957 89
= 59 1167
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 1644 2963
imp 630 2964
all 2965
imp 2966 89
imp 2958 2967
imp 2968 89
imp 2969 89
imp 1883 2970
imp 2971 89
imp 2954 2972
imp 2973 89
imp 2953 2974
imp 2975 89
= 531 0
imp 2977 1460
= 64 1167
imp 2979 89
imp 2647 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2977 89
imp 2986 2268
imp 2267 2987
imp 2988 89
imp 2985 2989
imp 2990 89
imp 2991 89
imp 2978 2992
imp 2993 89
imp 2994 89
imp 2635 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 1889 3000
imp 3001 2670
imp 3002 89
= 1 479
imp 1216 3004
imp 3003 3005
imp 2976 3006
all 3007
all 3008
= 8 392
imp 3010 89
all 3011
imp 3012 89
= 8 479
imp 3014 89
all 3015
imp 3016 89
s 1167
+ 3018 1
= 3019 1982
imp 3020 89
all 3021
imp 3022 89
+ 1987 1167
= 17 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 89
imp 2575 3032
imp 3033 89
imp 3034 89
imp 387 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 756 3044
imp 3045 89
imp 3046 89
imp 1950 3047
imp 3048 89
imp 3049 89
imp 3017 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3013 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
hyp
spec 2679 142 3062
mp 3061 3063 3062
spec 3009 127 3064
spec 2951 5 3065
spec 2820 1 3066
mp 2751 3067 3062
= 25 51
imp 3069 89
all 3070
imp 3071 89
imp 3072 1729
imp 2136 495
all 3074
all 3075
imp 3076 2155
imp 3077 89
imp 3078 89
imp 387 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 2791
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 704 89
imp 2797 3093
imp 722 3094
imp 3095 89
imp 3092 3096
imp 3097 89
imp 3098 89
imp 2789 3099
imp 3100 89
imp 3101 89
imp 3073 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 712 3107
imp 713 1460
imp 3109 89
imp 3108 3110
imp 3111 89
imp 2052 688
imp 1644 2055
imp 630 3114
all 3115
imp 3116 89
imp 1789 3117
imp 3118 89
imp 3119 89
imp 1883 3120
imp 3121 89
imp 2054 3122
imp 3123 89
imp 3113 3124
imp 3125 89
imp 2752 2618
= 1582 392
imp 3128 89
all 3129
imp 3130 89
imp 1685 2767
imp 630 3132
all 3133
imp 3134 89
imp 3131 3135
imp 3136 89
imp 3137 89
imp 2267 3138
imp 3139 89
imp 2754 3140
imp 3141 89
imp 3127 3142
imp 3143 89
imp 2752 441
imp 249 2767
imp 630 3146
all 3147
imp 3148 89
imp 1797 3149
imp 3150 89
imp 3151 89
imp 630 3152
imp 3153 89
imp 2754 3154
imp 3155 89
imp 3145 3156
imp 3157 89
= 127 1
imp 3158 3159
imp 3144 3160
imp 2821 677
= 70 479
imp 3163 89
all 3164
imp 3165 89
imp 964 2836
imp 630 3167
all 3168
imp 3169 89
imp 3166 3170
imp 3171 89
imp 3172 89
imp 722 3173
imp 3174 89
imp 2823 3175
imp 3176 89
imp 3162 3177
imp 3178 89
imp 2821 441
imp 249 2836
imp 630 3181
all 3182
imp 3183 89
imp 2766 3184
imp 3185 89
imp 3186 89
imp 630 3187
imp 3188 89
imp 2823 3189
imp 3190 89
imp 3180 3191
imp 3192 89
imp 3193 119
imp 3179 3194
all 3195
spec 2689 142 3062
spec 3196 17 3197
spec 3161 127 3198
mp 3126 3199 3062
mp 2751 3200 3062
subst 3112 17 127 3201 3062
mp 2733 3068 3202
mp 2704 3203 3062
intro 3204
intro 3205
intro 3206
intro 3207
gen 3208
gen 3209
gen 3210
gen 3211
intro 3212
gen 3213
intro 3214
imp 249 2621
imp 630 3216
all 3217
imp 3218 89
imp 659 3219
imp 3220 89
imp 3221 89
imp 630 3222
imp 3223 89
imp 3224 1692
imp 2630 3225
= 70 255
imp 3227 89
all 3228
imp 3229 89
imp 964 2055
imp 630 3231
all 3232
imp 3233 89
imp 3230 3234
imp 3235 89
imp 3236 89
imp 722 3237
imp 3238 89
imp 2064 119
imp 3239 3240
all 3241
spec 2684 17 3062
spec 3242 5 3243
spec 3226 1 3244
mp 2048 3062 3062
intro 3246
intro 3247
mp 2050 3062 3248
intro 3249
dne 3250
mp 690 3251 3062
mp 2047 3245 3252
mp 691 3062 3062
intro 3254
intro 3255
mp 693 3062 3256
intro 3257
dne 3258
mp 690 3259 3062
mp 669 3253 3260
mp 119 3062 3261
intro 3262
mp 689 3062 3062
intro 3264
intro 3265
mp 693 3062 3266
intro 3267
dne 3268
mp 688 3269 3062
refl 1
law 3271
subst 706 1 51 3270 3272
mp 2034 3062 3062
intro 3274
intro 3275
mp 2050 3062 3276
intro 3277
dne 3278
mp 688 3279 3062
subst 1692 51 1 3273 3280
mp 119 3062 3281
intro 3282
mp 690 3263 3283
intro 3284
dne 3285
intro 3286
intro 3287
gen 3288
gen 3289
gen 3290
mp 2690 3215 3291
intro 3292
imp 872 1692
imp 136 3294
spec 229 5 3062
spec 3295 1 3296
spec 625 1 3062
spec 624 5 3298
mp 768 3299 3062
mp 123 3297 3300
= 416 5
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3306 872
spec 625 5 3062
spec 3307 1 3308
mp 623 3309 3062
mp 219 3301 3310
mp 119 3062 3311
intro 3312
mp 2044 3062 3062
intro 3314
intro 3315
mp 2046 3062 3316
intro 3317
dne 3318
mp 2041 3062 3062
intro 3320
intro 3321
mp 2043 3319 3322
intro 3323
dne 3324
spec 2040 1 3325
mp 630 3062 3062
intro 3327
intro 3328
mp 668 3062 3329
intro 3330
dne 3331
mp 630 3326 3332
mp 249 3333 3062
mp 666 3062 3062
intro 3335
intro 3336
mp 668 3062 3337
intro 3338
dne 3339
mp 638 3062 3062
intro 3341
intro 3342
mp 665 3340 3343
intro 3344
dne 3345
mp 638 3334 3346
intro 3347
dne 3348
mp 119 3062 3349
intro 3350
mp 768 3313 3351
intro 3352
dne 3353
mp 119 3062 3354
intro 3355
mp 663 3062 3062
intro 3357
intro 3358
mp 665 3340 3359
intro 3360
dne 3361
spec 662 5 3362
mp 722 3062 3062
intro 3364
intro 3365
mp 2046 3062 3366
intro 3367
dne 3368
mp 722 3363 3369
mp 201 3370 3062
mp 2038 3062 3062
intro 3372
intro 3373
mp 2043 3319 3374
intro 3375
dne 3376
mp 2038 3371 3377
intro 3378
dne 3379
mp 119 3062 3380
intro 3381
mp 623 3356 3382
intro 3383
dne 3384
intro 3385
intro 3386
gen 3387
gen 3388
gen 3389
mp 2685 3293 3390
intro 3391
= 8 255
imp 3393 89
all 3394
imp 3395 89
s 531
+ 3397 1
= 3398 1982
imp 3399 89
all 3400
imp 3401 89
+ 1987 531
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3402 3408
imp 3409 89
imp 3410 89
imp 2575 3411
imp 3412 89
imp 3413 89
imp 387 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 756 3423
imp 3424 89
imp 3425 89
imp 1950 3426
imp 3427 89
imp 3428 89
imp 3013 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3396 3435
imp 3436 89
imp 3437 89
all 3438
= 5 142
= 17 255
= 3398 1338
imp 3442 89
all 3443
imp 3444 89
+ 1343 531
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3445 3451
imp 3452 89
imp 3453 89
imp 1336 3454
imp 3455 89
imp 3456 89
imp 387 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
+ 474 1
= 3466 2141
imp 3467 89
all 3468
imp 3469 89
+ 2146 392
= 17 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 3478 89
imp 2139 3479
imp 3480 89
imp 3481 89
imp 387 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 2166 3159
imp 3490 3491
= 184 2094
imp 3493 89
all 3494
imp 3495 89
imp 3496 2358
all 3497
all 3498
* 3397 5
s 3500
= 254 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 142
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
imp 3514 89
imp 3499 3515
imp 3516 89
imp 3517 89
imp 387 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
= 416 3501
imp 3527 89
all 3528
imp 3529 89
+ 3506 127
= 17 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3530 3536
imp 3537 89
imp 3538 89
imp 3499 3539
imp 3540 89
imp 3541 89
imp 387 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 119
imp 3526 3551
all 3552
imp 530 2881
all 3554
all 3555
imp 3556 602
imp 3557 89
imp 3558 89
imp 387 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3556 566
imp 3568 89
imp 3569 89
imp 387 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 119
imp 3567 3579
all 3580
all 3581
spec 618 142 3062
spec 3582 127 3583
spec 3553 17 3584
spec 3492 255 3585
mp 2033 3586 3062
imp 2136 832
all 3588
all 3589
= 3019 2141
imp 3591 89
all 3592
imp 3593 89
+ 2146 1167
= 17 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3594 3600
imp 3601 89
imp 3602 89
imp 3590 3603
imp 3604 89
imp 3605 89
imp 387 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
= 3019 1111
imp 3615 89
all 3616
imp 3617 89
+ 1116 1167
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3618 3624
imp 3625 89
imp 3626 89
imp 1204 3627
imp 3628 89
imp 3629 89
imp 387 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3193 1480
imp 3638 3639
imp 1366 602
imp 3641 89
imp 3642 89
imp 387 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 683 2553
imp 3651 3652
all 3653
all 3654
imp 207 3655
imp 1889 3656
spec 2088 5 3062
spec 3657 1 3658
mp 1950 3659 3062
= 0 1
imp 3661 89
imp 756 3662
spec 204 0 3062
spec 3663 1 3664
mp 756 3665 3062
subst 706 1 0 3062 3272
mp 3661 3666 3667
intro 3668
mp 207 3660 3669
spec 2084 255 3670
spec 3640 142 3671
mp 3422 3672 3062
mp 2780 3673 3062
refl 142
law 3675
subst 2781 142 5 3674 3676
imp 1033 495
all 3678
all 3679
imp 3680 3032
imp 3681 89
imp 3682 89
imp 387 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 2301 2340
imp 2788 2340
imp 3496 547
all 3694
all 3695
imp 3696 3539
imp 3697 89
imp 3698 89
imp 387 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 2791
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 2797 2313
imp 1883 3713
imp 3714 89
imp 3712 3715
imp 3716 89
imp 3717 89
imp 3693 3718
imp 3719 89
imp 3720 89
imp 3692 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 1950 3726
imp 2543 1729
imp 3728 89
imp 3727 3729
imp 3730 89
imp 2863 747
imp 1377 2897
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 2907 2268
imp 2267 3738
imp 3739 89
imp 3737 3740
imp 3741 89
imp 3742 89
imp 3732 3743
imp 3744 89
imp 3745 89
imp 2257 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 1889 3751
imp 2668 206
imp 3753 89
imp 3752 3754
imp 3755 89
imp 3756 706
imp 3638 3757
imp 2417 2258
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 1780 2429
imp 2383 3764
imp 3765 89
imp 3763 3766
imp 3767 89
imp 3768 89
imp 1640 3769
imp 3770 89
imp 3771 89
imp 2402 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 2787 3777
imp 2813 206
imp 3779 89
imp 3778 3780
imp 3781 89
imp 3782 1480
imp 3651 3783
all 3784
all 3785
imp 1889 3786
spec 2571 5 3062
spec 3787 1 3788
mp 1950 3789 3062
spec 2568 255 3790
spec 3758 127 3791
mp 3422 3792 3062
imp 3072 2705
imp 2863 2705
= 184 2342
imp 3796 89
all 3797
imp 3798 89
imp 3799 495
all 3800
all 3801
* 3018 5
s 3803
= 416 3804
imp 3805 89
all 3806
imp 3807 89
* 1 3804
+ 3809 127
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3808 3815
imp 3816 89
imp 3817 89
imp 3802 3818
imp 3819 89
imp 3820 89
imp 387 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 2897
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 2907 3093
imp 722 3835
imp 3836 89
imp 3834 3837
imp 3838 89
imp 3839 89
imp 3795 3840
imp 3841 89
imp 3842 89
imp 3794 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 712 3848
imp 713 2340
imp 3850 89
imp 3849 3851
imp 3852 89
subst 3853 142 5 3674 3062
mp 3731 3793 3854
refl 127
law 3856
subst 2553 127 1 3855 3857
subst 3691 1 127 3858 3062
subst 3614 5 142 3677 3859
mp 3465 3587 3860
intro 3861
mp 3422 3062 3062
intro 3863
intro 3864
mp 3424 3062 3865
intro 3866
dne 3867
mp 3422 3862 3868
intro 3869
mp 756 3062 3062
intro 3871
intro 3872
mp 3424 3062 3873
intro 3874
dne 3875
mp 756 3870 3876
intro 3877
mp 3425 3062 3062
intro 3879
intro 3880
mp 3427 3062 3881
intro 3882
dne 3883
mp 3425 3878 3884
intro 3885
mp 1950 3062 3062
intro 3887
intro 3888
mp 3427 3062 3889
intro 3890
dne 3891
mp 1950 3886 3892
intro 3893
mp 3428 3062 3062
intro 3895
intro 3896
mp 3430 3062 3897
intro 3898
dne 3899
mp 3428 3894 3900
intro 3901
mp 3013 3062 3062
intro 3903
intro 3904
mp 3430 3062 3905
intro 3906
dne 3907
mp 3013 3902 3908
intro 3909
mp 3431 3910 3062
mp 3441 3062 3911
intro 3912
gen 3913
mp 3433 3062 3914
intro 3915
dne 3916
intro 3917
mp 3434 3062 3062
intro 3919
intro 3920
mp 3436 3062 3921
intro 3922
dne 3923
mp 3434 3918 3924
intro 3925
mp 3396 3062 3062
intro 3927
intro 3928
mp 3436 3062 3929
intro 3930
dne 3931
mp 3396 3926 3932
intro 3933
mp 3437 3934 3062
mp 3440 3062 3935
intro 3936
gen 3937
mp 3439 3062 3938
intro 3939
dne 3940
intro 3941
intro 3942
intro 3943
gen 3944
gen 3945
gen 3946
intro 3947
gen 3948
mp 2680 3392 3949
intro 3950
imp 2417 2522
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 2229 2429
imp 2383 3957
imp 3958 89
imp 3956 3959
imp 3960 89
imp 3961 89
imp 2520 3962
imp 3963 89
imp 3964 89
imp 2402 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 1461
imp 2033 3971
= 254 2141
imp 3973 89
all 3974
imp 3975 89
+ 2146 142
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 3984 89
imp 2139 3985
imp 3986 89
imp 3987 89
imp 387 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 2861 747
imp 3578 2258
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 1780 2913
imp 2906 4003
imp 4004 89
imp 4002 4005
imp 4006 89
imp 4007 89
imp 1640 4008
imp 4009 89
imp 4010 89
imp 3997 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 2553
imp 3996 4017
all 4018
imp 2406 602
imp 4020 89
imp 4021 89
imp 387 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
+ 531 1
= 4031 51
imp 4032 89
all 4033
imp 4034 89
imp 4035 747
v n13
* 5 4037
s 4038
+ 4039 1
= 4040 398
imp 4041 89
all 4042
imp 4043 89
+ 403 4038
= 142 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 322 4052
imp 530 4053
all 4054
all 4055
imp 4056 566
imp 4057 89
imp 4058 89
imp 387 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 2258
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
= 372 531
imp 4073 89
all 4074
imp 4075 89
* 531 1
= 4077 5
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 1780 4082
imp 4076 4083
imp 4084 89
imp 4072 4085
imp 4086 89
imp 4087 89
imp 1640 4088
imp 4089 89
imp 4090 89
imp 4036 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 1480
imp 4030 4097
all 4098
all 4099
imp 2093 4100
spec 2518 127 3062
spec 4101 17 4102
mp 2267 3062 3062
intro 4104
intro 4105
mp 2558 3062 4106
intro 4107
dne 4108
mp 2267 4103 4109
spec 4019 5 4110
spec 3972 1 4111
mp 613 4112 3062
imp 2787 3970
imp 4114 3780
imp 4115 89
imp 4116 3970
imp 2787 4117
imp 577 2419
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 2384 2313
imp 1883 4124
imp 4125 89
imp 4123 4126
imp 4127 89
imp 4128 89
imp 2403 4129
imp 4130 89
imp 4131 89
imp 2302 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 1950 4137
imp 4138 2545
imp 4139 89
imp 4140 4137
imp 1950 4141
all 4142
spec 2551 5 3062
spec 4143 127 4144
spec 4118 1 4145
mp 2559 4146 3062
mp 2565 4147 3062
mp 2512 4113 4148
intro 4149
intro 4150
gen 4151
gen 4152
intro 4153
gen 4154
gen 4155
mp 2572 3951 4156
intro 4157
mp 2542 3062 3062
intro 4159
intro 4160
mp 2546 3062 4161
intro 4162
dne 4163
mp 1950 4164 3062
intro 4165
intro 4166
gen 4167
gen 4168
gen 4169
mp 2552 4158 4170
intro 4171
imp 747 1460
= 52 17
imp 4174 89
imp 2647 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
= 1582 51
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 748 4185
imp 2267 4186
imp 4187 89
imp 4180 4188
imp 4189 89
imp 4190 89
imp 4173 4191
imp 4192 89
imp 4193 89
imp 2635 4194
imp 4195 89
imp 2191 1729
imp 1460 1729
imp 2166 2258
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 2501
imp 4204 89
imp 4205 89
imp 4198 4206
imp 4207 89
imp 4208 89
imp 4197 4209
imp 4210 89
imp 3578 2419
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 2384 2913
imp 2906 4217
imp 4218 89
imp 4216 4219
imp 4220 89
imp 4221 89
imp 2403 4222
imp 4223 89
imp 4224 89
imp 3997 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 2553
all 4231
imp 4211 4232
imp 2705 747
imp 4067 2708
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 2714 4082
imp 4076 4240
imp 4241 89
imp 4239 4242
imp 4243 89
imp 4244 89
imp 4234 4245
imp 4246 89
imp 4247 89
imp 4036 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 1480
all 4254
imp 3967 4255
all 4256
+ 1167 1
= 4258 51
imp 4259 89
all 4260
imp 4261 89
imp 4262 747
v n14
* 5 4264
s 4265
+ 4266 1
= 4267 398
imp 4268 89
all 4269
imp 4270 89
+ 403 4265
= 142 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4271 4277
imp 4278 89
imp 322 4279
imp 530 4280
all 4281
all 4282
imp 4283 566
imp 4284 89
imp 4285 89
imp 387 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 2419
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
= 372 1167
imp 4300 89
all 4301
imp 4302 89
* 1167 1
= 4304 5
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 2384 4309
imp 4303 4310
imp 4311 89
imp 4299 4312
imp 4313 89
imp 4314 89
imp 2403 4315
imp 4316 89
imp 4317 89
imp 4263 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 1480
all 4324
imp 4013 4325
all 4326
all 4327
spec 2457 127 3062
spec 4328 5 4329
spec 4257 17 4330
spec 4233 51 4331
imp 206 1729
imp 2166 2466
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
= 1549 51
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 207 4343
imp 2093 4344
imp 4345 89
imp 4338 4346
imp 4347 89
imp 4348 89
imp 4333 4349
imp 4350 89
imp 4351 89
imp 4197 4352
imp 4353 89
imp 2647 4354
imp 2093 4355
imp 2417 2466
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
= 2385 51
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 207 4366
imp 2383 4367
imp 4368 89
imp 4361 4369
imp 4370 89
imp 4371 89
imp 2464 4372
imp 4373 89
imp 4374 89
imp 2402 4375
imp 4376 89
imp 2947 4377
imp 2383 4378
all 4379
spec 2491 127 3062
spec 4380 17 4381
spec 4356 5 4382
mp 2267 4383 3062
mp 613 4384 3062
mp 4196 4332 4385
spec 3971 1 4386
mp 2512 4387 3062
intro 4388
intro 4389
gen 4390
gen 4391
intro 4392
gen 4393
gen 4394
mp 2519 4172 4395
intro 4396
= 372 51
imp 4398 89
all 4399
imp 4400 89
spec 196 51 3062
imp 1081 630
imp 2267 4403
imp 123 630
imp 722 4405
all 4406
spec 140 371 3062
spec 4407 17 4408
spec 4404 51 4409
mp 1883 4410 3062
mp 2301 4411 3062
mp 4401 4402 4412
intro 4413
dne 4414
intro 4415
mp 2302 3062 4416
imp 577 756
imp 1282 756
all 4419
spec 2462 17 3062
= 445 371
imp 4422 89
all 4423
imp 4424 89
imp 630 756
imp 4425 4426
imp 123 756
imp 852 4428
all 4429
spec 140 51 3062
spec 4430 371 4431
spec 4427 17 4432
spec 117 51 3062
mp 4425 4433 4434
mp 1883 4435 3062
mp 1019 4421 4436
spec 4420 5 4437
spec 4418 1 4438
mp 1216 4439 3062
mp 756 3665 4440
mp 3661 4441 3667
intro 4442
mp 206 4443 3062
intro 4444
dne 4445
intro 4446
mp 2464 3062 4447
imp 53 89
imp 1216 4449
imp 4450 89
spec 2469 1 3062
mp 1216 3062 3062
spec 53 1 3062
mp 53 4453 4454
intro 4455
mp 4451 4452 4456
intro 4457
mp 2471 3062 4458
= 51 17
= 51 1
imp 4461 89
imp 630 4462
spec 204 51 3062
spec 4463 17 4464
mp 1883 4465 3062
refl 17
law 4467
subst 1461 17 51 3062 4468
mp 4460 4466 4469
intro 4470
spec 1429 17 3062
mp 2475 4472 3062
mp 688 4471 4473
intro 4474
intro 4475
intro 4476
mp 2478 4459 4477
intro 4478
mp 2481 4448 4479
intro 4480
mp 2484 4417 4481
intro 4482
intro 4483
intro 4484
gen 4485
gen 4486
gen 4487
mp 2492 4397 4488
intro 4489
imp 526 756
all 4491
imp 2460 4492
all 4493
imp 440 756
all 4495
ind 2460
imp 391 495
all 4498
all 4499
imp 4500 429
imp 4501 89
imp 4502 89
imp 387 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 441
spec 443 5 3062
spec 4512 1 4513
mp 440 4514 3062
subst 706 1 51 4515 3272
spec 107 51 3062
subst 756 51 1 4516 4517
intro 4518
gen 4519
mp 4496 4497 4520
* 1 142
= 5 4522
imp 4523 89
imp 2647 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 1936 4529
imp 478 1268
all 4531
all 4532
imp 4533 515
imp 4534 89
imp 4535 89
imp 387 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
* 1 255
= 5 4545
imp 4546 89
imp 2124 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4544 4552
all 4553
spec 588 17 3062
spec 4554 5 4555
spec 4530 1 4556
mp 526 4557 3062
mp 579 3062 3062
intro 4559
intro 4560
mp 581 3062 4561
intro 4562
dne 4563
refl 5
law 4565
subst 1480 5 578 4564 4566
spec 859 1 3062
spec 858 127 4568
imp 2647 756
spec 4570 1 3062
mp 577 3062 3062
intro 4572
intro 4573
mp 581 3062 4574
intro 4575
dne 4576
mp 577 4571 4577
mp 756 4569 4578
mp 909 4579 3062
subst 756 578 5 4567 4580
mp 852 3062 4581
intro 4582
gen 4583
mp 584 4558 4584
intro 4585
dne 4586
intro 4587
gen 4588
intro 4589
gen 4590
mp 4494 4521 4591
intro 4592
gen 4593
mp 2463 4490 4594
intro 4595
= 5 127
= 2221 392
imp 4598 89
imp 2895 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
= 2908 17
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 2714 4609
imp 2906 4610
imp 4611 89
imp 4604 4612
imp 4613 89
imp 4614 89
imp 2706 4615
imp 4616 89
imp 4617 89
imp 2862 4618
imp 4619 89
imp 2861 2340
imp 2705 2340
imp 3496 2881
all 4623
all 4624
imp 4625 3539
imp 4626 89
imp 4627 89
imp 387 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 2708
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 2714 2913
imp 2906 4642
imp 4643 89
imp 4641 4644
imp 4645 89
imp 4646 89
imp 4622 4647
imp 4648 89
imp 4649 89
imp 4621 4650
imp 4651 89
= 17 142
imp 4652 4653
imp 4620 4654
imp 4035 1729
imp 2136 4053
all 4657
all 4658
imp 4659 2155
imp 4660 89
imp 4661 89
imp 387 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
= 578 479
imp 4671 89
imp 4670 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
= 4077 127
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 2797 4682
imp 4076 4683
imp 4684 89
imp 4677 4685
imp 4686 89
imp 4687 89
imp 2789 4688
imp 4689 89
imp 4690 89
imp 4656 4691
imp 4692 89
imp 2788 747
imp 4067 2791
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 2797 4082
imp 4076 4700
imp 4701 89
imp 4699 4702
imp 4703 89
imp 4704 89
imp 4694 4705
imp 4706 89
imp 4707 89
imp 4036 4708
imp 4709 89
imp 4710 1691
imp 4693 4711
all 4712
imp 4262 2340
imp 2863 2340
imp 3496 4280
all 4716
all 4717
imp 4718 3539
imp 4719 89
imp 4720 89
imp 387 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
= 578 531
imp 4730 89
imp 4729 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
= 4304 127
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 2907 4741
imp 4303 4742
imp 4743 89
imp 4736 4744
imp 4745 89
imp 4746 89
imp 4715 4747
imp 4748 89
imp 4749 89
imp 4714 4750
imp 4751 89
imp 4294 2897
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 2907 4309
imp 4303 4758
imp 4759 89
imp 4757 4760
imp 4761 89
imp 4762 89
imp 3732 4763
imp 4764 89
imp 4765 89
imp 4263 4766
imp 4767 89
= 142 5
imp 4768 4769
imp 4752 4770
all 4771
all 4772
+ 2094 1
= 4774 51
imp 4775 89
all 4776
imp 4777 89
imp 4778 1729
imp 2977 1729
v n15
* 5 4781
s 4782
+ 4783 1
= 4784 398
imp 4785 89
all 4786
imp 4787 89
+ 403 4782
= 142 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
imp 322 4796
imp 2136 4797
all 4798
all 4799
imp 4800 2155
imp 4801 89
imp 4802 89
imp 387 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
= 578 1167
imp 4812 89
imp 4811 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
= 372 2094
imp 4819 89
all 4820
imp 4821 89
* 2094 1
= 4823 127
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 2986 4828
imp 4822 4829
imp 4830 89
imp 4818 4831
imp 4832 89
imp 4833 89
imp 4780 4834
imp 4835 89
imp 4836 89
imp 4779 4837
imp 4838 89
imp 4778 747
imp 2977 747
imp 530 4797
all 4842
all 4843
imp 4844 566
imp 4845 89
imp 4846 89
imp 387 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 2980
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
= 4823 5
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 2986 4865
imp 4822 4866
imp 4867 89
imp 4860 4868
imp 4869 89
imp 4870 89
imp 4841 4871
imp 4872 89
imp 4873 89
imp 4840 4874
imp 4875 89
imp 4876 1691
imp 4839 4877
all 4878
all 4879
all 4880
+ 2342 1
= 4882 51
imp 4883 89
all 4884
imp 4885 89
imp 4886 1729
v n16
* 5 4888
s 4889
+ 4890 1
= 4891 398
imp 4892 89
all 4893
imp 4894 89
+ 403 4889
= 142 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 322 4903
imp 2136 4904
all 4905
all 4906
imp 4907 2155
imp 4908 89
imp 4909 89
imp 387 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 2374
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
= 372 2342
imp 4924 89
all 4925
imp 4926 89
* 2342 1
= 4928 127
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 2384 4933
imp 4927 4934
imp 4935 89
imp 4923 4936
imp 4937 89
imp 4938 89
imp 2341 4939
imp 4940 89
imp 4941 89
imp 4887 4942
imp 4943 89
imp 4886 747
imp 530 4904
all 4946
all 4947
imp 4948 566
imp 4949 89
imp 4950 89
imp 387 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 2419
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
= 4928 5
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 2384 4969
imp 4927 4970
imp 4971 89
imp 4964 4972
imp 4973 89
imp 4974 89
imp 2403 4975
imp 4976 89
imp 4977 89
imp 4945 4978
imp 4979 89
imp 4980 1691
imp 4944 4981
all 4982
all 4983
all 4984
all 4985
spec 2447 255 3062
spec 4986 142 4987
spec 4881 5 4988
spec 4773 1 4989
spec 4713 127 4990
spec 4655 17 4991
mp 2440 4992 3062
mp 2401 4993 3062
mp 4597 3062 4994
intro 4995
gen 4996
mp 2450 3062 4997
intro 4998
dne 4999
intro 5000
gen 5001
intro 5002
gen 5003
gen 5004
gen 5005
gen 5006
mp 2458 4596 5007
intro 5008
imp 2338 89
= 25 142
imp 5011 89
all 5012
imp 5013 89
= 2187 5
imp 5015 89
all 5016
imp 5017 89
= 142 1
imp 3396 5019
imp 5018 5020
spec 229 127 3062
spec 5021 5 5022
imp 2372 1797
all 5024
imp 5025 2172
imp 2172 5025
imp 5027 89
imp 5026 5028
imp 2417 2418
all 5030
imp 2895 2707
all 5032
imp 4636 2766
all 5034
= 2187 127
imp 5036 89
all 5037
imp 5038 89
imp 5035 5039
imp 5039 5035
imp 5041 89
imp 5040 5042
imp 5043 89
imp 2913 5044
imp 5033 5045
imp 2714 5046
imp 2906 5047
imp 4067 2790
all 5049
imp 3799 4053
all 5051
all 5052
imp 5053 3818
imp 5054 89
imp 5055 89
imp 387 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 2835
all 5065
= 2334 17
imp 5067 89
all 5068
imp 5069 89
imp 5066 5070
imp 5070 5066
imp 5072 89
imp 5071 5073
imp 5074 89
imp 4082 5075
imp 5050 5076
imp 2797 5077
imp 4076 5078
all 5079
imp 4294 2125
all 5081
= 184 2865
imp 5083 89
all 5084
imp 5085 89
imp 5086 4280
all 5087
all 5088
s 2094
* 5090 5
s 5091
= 416 5092
imp 5093 89
all 5094
imp 5095 89
* 1 5092
+ 5097 127
= 17 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
imp 5105 89
imp 5089 5106
imp 5107 89
imp 5108 89
imp 387 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 659
all 5118
= 2857 17
imp 5120 89
all 5121
imp 5122 89
imp 5119 5123
imp 5123 5119
imp 5125 89
imp 5124 5126
imp 5127 89
imp 4309 5128
imp 5082 5129
imp 1780 5130
imp 4303 5131
all 5132
all 5133
imp 4855 2125
all 5135
imp 4811 659
all 5137
imp 5138 2172
imp 2172 5138
imp 5140 89
imp 5139 5141
imp 5142 89
imp 4865 5143
imp 5136 5144
imp 1780 5145
imp 4822 5146
all 5147
all 5148
all 5149
spec 2185 255 3062
spec 5150 127 5151
spec 5134 142 5152
spec 5080 5 5153
spec 5048 1 5154
= 2857 5
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5160 2831
spec 251 255 3062
spec 5161 51 5162
mp 5010 5163 3062
mp 2383 5155 5164
mp 2384 5165 3062
imp 2895 2708
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 4644
imp 5172 89
imp 5173 89
imp 2706 5174
imp 5175 89
imp 5176 89
imp 2862 5177
imp 5178 89
imp 5179 5033
imp 4710 5050
all 5181
imp 4294 2258
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 1780 4309
imp 4303 5188
imp 5189 89
imp 5187 5190
imp 5191 89
imp 5192 89
imp 1640 5193
imp 5194 89
imp 5195 89
imp 4263 5196
imp 5197 89
imp 5198 5082
all 5199
all 5200
spec 2284 255 3062
spec 5201 142 5202
spec 5182 5 5203
spec 5180 1 5204
mp 2440 5205 3062
mp 5031 5166 5206
imp 5179 4643
imp 4710 4701
all 5209
imp 5198 5189
all 5211
all 5212
spec 2289 255 3062
spec 5213 142 5214
spec 5210 5 5215
spec 5208 1 5216
mp 2440 5217 3062
mp 2383 5218 5164
mp 2384 5219 3062
mp 2429 5207 5220
mp 5026 3062 3062
intro 5222
intro 5223
mp 5029 5221 5224
intro 5225
dne 5226
imp 4652 5035
imp 4067 2835
all 5229
imp 4710 5230
all 5231
imp 4294 659
all 5233
imp 5198 5234
all 5235
all 5236
spec 2296 255 3062
spec 5237 142 5238
spec 5232 127 5239
spec 5228 17 5240
mp 2401 5241 3062
mp 5025 5227 5242
mp 2172 5023 5243
imp 2417 1797
all 5245
imp 5246 5014
imp 5014 5246
imp 5248 89
imp 5247 5249
imp 2372 2373
all 5251
imp 4636 2707
all 5253
imp 2895 2766
all 5255
= 128 255
imp 5257 89
all 5258
imp 5259 89
imp 5256 5260
imp 5260 5256
imp 5262 89
imp 5261 5263
imp 5264 89
imp 2913 5265
imp 5254 5266
imp 2714 5267
imp 2906 5268
imp 4670 2835
all 5270
imp 5271 2172
imp 2172 5271
imp 5273 89
imp 5272 5274
imp 5275 89
imp 4082 5276
imp 5050 5277
imp 2797 5278
imp 4076 5279
all 5280
imp 4729 659
all 5282
= 2187 17
imp 5284 89
all 5285
imp 5286 89
imp 5283 5287
imp 5287 5283
imp 5289 89
imp 5288 5290
imp 5291 89
imp 4309 5292
imp 5082 5293
imp 1780 5294
imp 4303 5295
all 5296
all 5297
spec 5150 5 5151
spec 5298 142 5299
spec 5281 127 5300
spec 5269 17 5301
mp 2383 5302 5164
mp 2384 5303 3062
imp 4652 5254
spec 5182 127 5203
spec 5305 17 5306
mp 2401 5307 3062
mp 5252 5304 5308
imp 4652 4643
spec 5210 127 5215
spec 5310 17 5311
mp 2401 5312 3062
mp 2383 5313 5164
mp 2384 5314 3062
mp 2390 5309 5315
mp 5247 3062 3062
intro 5317
intro 5318
mp 5250 5316 5319
intro 5320
dne 5321
imp 5179 5256
spec 5232 5 5239
spec 5323 1 5324
mp 2440 5325 3062
mp 5246 5322 5326
mp 5014 5244 5327
mp 1691 3062 5328
intro 5329
imp 2417 2306
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 2312 2429
imp 2383 5336
imp 5337 89
imp 5335 5338
imp 5339 89
imp 5340 89
imp 2304 5341
imp 5342 89
imp 5343 89
imp 2402 5344
imp 5345 89
imp 2303 1460
imp 2895 2306
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 2312 2913
imp 2906 5353
imp 5354 89
imp 5352 5355
imp 5356 89
imp 5357 89
imp 5347 5358
imp 5359 89
imp 5360 89
imp 2862 5361
imp 5362 89
imp 5363 1460
imp 4067 2306
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 2312 4082
imp 4076 5370
imp 5371 89
imp 5369 5372
imp 5373 89
imp 5374 89
imp 2304 5375
imp 5376 89
imp 5377 89
imp 4036 5378
imp 5379 89
imp 5380 747
all 5381
spec 2327 255 3062
spec 5382 5 5383
spec 5364 1 5384
imp 206 1460
= 2221 5
imp 5387 89
imp 2895 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 207 4609
imp 2906 5394
imp 5395 89
imp 5393 5396
imp 5397 89
imp 5398 89
imp 5386 5399
imp 5400 89
imp 5401 89
imp 2862 5402
imp 5403 89
subst 5404 142 0 3062 3062
mp 5346 5385 5405
subst 1480 5 0 5406 4566
imp 2303 1729
= 578 0
imp 5409 89
imp 2372 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 2312 2390
imp 2383 5416
imp 5417 89
imp 5415 5418
imp 5419 89
imp 5420 89
imp 5408 5421
imp 5422 89
imp 5423 89
imp 2339 5424
imp 5425 89
imp 2303 2340
imp 4636 2306
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 5355
imp 5433 89
imp 5434 89
imp 5427 5435
imp 5436 89
imp 5437 89
imp 4621 5438
imp 5439 89
imp 5440 2340
spec 5382 127 5383
spec 5441 17 5442
imp 206 2340
= 4522 5
imp 5445 89
imp 4636 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
= 2908 142
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 207 5456
imp 2906 5457
imp 5458 89
imp 5451 5459
imp 5460 89
imp 5461 89
imp 5444 5462
imp 5463 89
imp 5464 89
imp 4621 5465
imp 5466 89
subst 5467 142 0 3062 3062
mp 5426 5443 5468
subst 5019 0 5 5407 5469
mp 1691 3062 5470
intro 5471
mp 2384 5330 5472
intro 5473
dne 5474
mp 1691 3062 5475
intro 5476
imp 5179 2862
imp 4710 4036
all 5479
imp 5198 4263
all 5481
all 5482
spec 2332 255 3062
spec 5483 142 5484
spec 5480 5 5485
spec 5478 1 5486
mp 2440 5487 3062
mp 2338 5488 3062
subst 1480 5 0 5489 4566
imp 4652 4621
spec 5480 127 5485
spec 5491 17 5492
mp 2401 5493 3062
mp 2338 5494 3062
subst 5019 0 5 5490 5495
mp 1691 3062 5496
intro 5497
mp 5010 5477 5498
intro 5499
dne 5500
intro 5501
intro 5502
gen 5503
gen 5504
gen 5505
gen 5506
gen 5507
gen 5508
mp 2448 5009 5509
intro 5510
mp 2256 3062 3062
intro 5512
mp 2270 3062 3062
intro 5514
intro 5515
mp 2272 3062 5516
intro 5517
dne 5518
mp 2270 5513 5519
intro 5520
mp 2263 3062 3062
intro 5522
intro 5523
mp 2272 3062 5524
intro 5525
dne 5526
mp 2263 5521 5527
intro 5528
mp 2273 3062 3062
intro 5530
intro 5531
mp 2275 3062 5532
intro 5533
dne 5534
mp 2273 5529 5535
intro 5536
mp 1640 3062 3062
intro 5538
intro 5539
mp 2275 3062 5540
intro 5541
dne 5542
mp 1640 5537 5543
intro 5544
mp 2276 3062 3062
intro 5546
intro 5547
mp 2278 3062 5548
intro 5549
dne 5550
mp 2276 5545 5551
intro 5552
mp 2257 3062 3062
intro 5554
intro 5555
mp 2278 3062 5556
intro 5557
dne 5558
mp 2257 5553 5559
intro 5560
mp 2279 5561 3062
intro 5562
intro 5563
gen 5564
gen 5565
gen 5566
gen 5567
mp 2333 5511 5568
intro 5569
refl 0
law 5571
mp 2303 3062 5572
intro 5573
mp 2315 3062 3062
intro 5575
intro 5576
mp 2317 3062 5577
intro 5578
dne 5579
mp 2315 5574 5580
intro 5581
mp 2311 3062 3062
intro 5583
intro 5584
mp 2317 3062 5585
intro 5586
dne 5587
mp 2311 5582 5588
intro 5589
mp 2318 3062 3062
intro 5591
intro 5592
mp 2320 3062 5593
intro 5594
dne 5595
mp 2318 5590 5596
intro 5597
mp 2304 3062 3062
intro 5599
intro 5600
mp 2320 3062 5601
intro 5602
dne 5603
mp 2304 5598 5604
intro 5605
mp 2321 3062 3062
intro 5607
intro 5608
mp 2323 3062 5609
intro 5610
dne 5611
mp 2321 5606 5612
intro 5613
mp 2302 3062 3062
intro 5615
intro 5616
mp 2323 3062 5617
intro 5618
dne 5619
mp 2302 5614 5620
intro 5621
mp 2324 5622 3062
intro 5623
gen 5624
gen 5625
gen 5626
mp 2328 5570 5627
intro 5628
spec 657 5 3062
imp 2220 2222
imp 2401 5631
imp 4636 4599
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 4612
imp 5638 89
imp 5639 89
imp 4622 5640
imp 5641 89
imp 5642 89
imp 4621 5643
imp 5644 89
imp 2372 2418
imp 5645 5646
all 5647
imp 4035 1460
imp 2788 1460
imp 1333 4053
all 5651
all 5652
imp 5653 2209
imp 5654 89
imp 5655 89
imp 387 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
= 2221 479
imp 5665 89
imp 5664 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
= 4077 17
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 2797 5676
imp 4076 5677
imp 5678 89
imp 5671 5679
imp 5680 89
imp 5681 89
imp 5650 5682
imp 5683 89
imp 5684 89
imp 5649 5685
imp 5686 89
imp 3578 2707
imp 5687 5688
all 5689
all 5690
imp 4262 1460
imp 1333 4280
all 5693
all 5694
imp 5695 2209
imp 5696 89
imp 5697 89
imp 387 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 2223
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
= 4304 17
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 2229 5716
imp 4303 5717
imp 5718 89
imp 5711 5719
imp 5720 89
imp 5721 89
imp 2193 5722
imp 5723 89
imp 5724 89
imp 5692 5725
imp 5726 89
imp 4067 2125
imp 5727 5728
all 5729
all 5730
all 5731
spec 2251 142 3062
spec 5732 127 5733
spec 5691 17 5734
spec 5648 5 5735
spec 5632 1 5736
mp 2245 5737 3062
mp 1377 5738 3062
mp 2125 5630 5739
intro 5740
intro 5741
gen 5742
intro 5743
gen 5744
gen 5745
gen 5746
gen 5747
mp 2297 5629 5748
intro 5749
mp 1780 4104 3062
intro 5751
mp 2270 5752 5519
intro 5753
mp 2263 5754 5527
intro 5755
mp 2273 5756 5535
intro 5757
mp 1640 5758 5543
intro 5759
mp 2276 5760 5551
intro 5761
mp 2257 5762 5559
intro 5763
mp 2279 5764 3062
intro 5765
intro 5766
intro 5767
gen 5768
gen 5769
gen 5770
gen 5771
mp 2290 5750 5772
intro 5773
intro 5739
gen 5775
intro 5776
gen 5777
gen 5778
gen 5779
gen 5780
mp 2285 5774 5781
intro 5782
* 5 17
= 5784 142
imp 2196 1352
imp 5786 89
imp 5787 89
imp 387 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 2361 3985
imp 5797 89
imp 5798 89
imp 387 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 2372 119
imp 5807 5808
imp 4625 3515
imp 5810 89
imp 5811 89
imp 387 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 4636 119
imp 5820 5821
all 5822
imp 4056 602
imp 5824 89
imp 5825 89
imp 387 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 4067 119
imp 5834 5835
all 5836
all 5837
spec 618 255 3062
spec 5838 127 5839
spec 5823 1 5840
spec 5809 5 5841
mp 2220 5842 3062
mp 5796 5843 3062
subst 2373 1 5 5844 3062
intro 5845
mp 2222 3062 3062
intro 5847
intro 5848
mp 2224 3062 5849
intro 5850
dne 5851
mp 2222 5846 5852
intro 5853
mp 2220 3062 3062
intro 5855
intro 5856
mp 2224 3062 5857
intro 5858
dne 5859
mp 2220 5854 5860
intro 5861
mp 2225 5862 3062
mp 5785 3062 5863
intro 5864
gen 5865
mp 2227 3062 5866
intro 5867
dne 5868
intro 5869
mp 2236 3062 3062
intro 5871
intro 5872
mp 2238 3062 5873
intro 5874
dne 5875
mp 2236 5870 5876
intro 5877
mp 2228 3062 3062
intro 5879
intro 5880
mp 2238 3062 5881
intro 5882
dne 5883
mp 2228 5878 5884
intro 5885
mp 2239 3062 3062
intro 5887
intro 5888
mp 2241 3062 5889
intro 5890
dne 5891
mp 2239 5886 5892
intro 5893
mp 2193 3062 3062
intro 5895
intro 5896
mp 2241 3062 5897
intro 5898
dne 5899
mp 2193 5894 5900
intro 5901
mp 2242 3062 3062
intro 5903
intro 5904
mp 2244 3062 5905
intro 5906
dne 5907
mp 2242 5902 5908
intro 5909
mp 2192 3062 3062
intro 5911
intro 5912
mp 2244 3062 5913
intro 5914
dne 5915
mp 2192 5910 5916
intro 5917
mp 2245 5918 3062
intro 5919
intro 5920
gen 5921
gen 5922
gen 5923
gen 5924
gen 5925
mp 2252 5783 5926
intro 5927
imp 2124 89
all 5929
imp 1128 2358
all 5931
all 5932
imp 5933 1205
imp 5934 89
imp 5935 89
imp 387 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
spec 1251 142 3062
spec 5947 5 5948
imp 3550 89
all 5950
imp 1128 2881
all 5952
all 5953
imp 5954 1205
imp 5955 89
imp 5956 89
imp 387 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
spec 1251 255 3062
spec 5968 142 5969
* 17 479
* 5971 1
= 5972 255
imp 5973 89
all 5974
imp 5975 89
= 2908 127
imp 5977 89
all 5978
imp 5979 89
= 5972 1817
imp 5981 89
all 5982
imp 5983 89
* 127 531
* 5985 1
= 5986 163
imp 5987 89
all 5988
imp 5989 89
imp 5990 4081
imp 1780 5991
* 161 1
= 5993 1580
imp 5994 89
all 5995
imp 5996 89
imp 5997 704
imp 2229 5998
all 5999
spec 1784 5 3062
spec 6000 392 6001
spec 5992 17 6002
= 255 1
subst 1480 5 0 3062 4566
spec 49 17 3062
subst 5409 0 5 6005 6006
= 1 1817
refl 5784
law 6009
subst 6008 5784 142 3062 6010
subst 6004 5784 0 6007 6011
mp 2340 3062 6012
intro 6013
mp 748 6003 6014
= 5986 5
imp 6016 89
all 6017
imp 6018 89
subst 6019 142 5784 6011 3062
mp 5984 6015 6020
mp 5980 3062 6021
intro 6022
= 5972 5
imp 6024 89
all 6025
imp 6026 89
= 5986 17
imp 6028 89
all 6029
imp 6030 89
imp 704 6019
imp 6031 6032
* 142 1167
* 6034 1
= 6035 17
imp 6036 89
all 6037
imp 6038 89
= 6035 5
imp 6040 89
all 6041
imp 6042 89
imp 704 6043
imp 6039 6044
all 6045
spec 805 393 3062
spec 6046 1 6047
spec 6033 142 6048
= 184 3397
imp 6050 89
all 6051
imp 6052 89
imp 6053 2358
all 6054
all 6055
s 6034
+ 6057 1
s 474
* 6059 5
s 6060
= 6058 6061
imp 6062 89
all 6063
imp 6064 89
* 1 6061
+ 6066 6034
= 17 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
imp 6074 89
imp 6056 6075
imp 6076 89
imp 6077 89
imp 387 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
= 254 392
imp 6087 89
all 6088
imp 6089 89
= 2009 479
imp 6091 89
all 6092
imp 6093 89
= 184 3018
imp 6095 89
all 6096
imp 6097 89
imp 6098 2881
all 6099
all 6100
* 255 2094
s 6102
+ 6103 1
s 1901
* 6105 5
s 6106
= 6104 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 6102
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
imp 6120 89
imp 6101 6121
imp 6122 89
imp 6123 89
imp 387 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 3799 2881
all 6133
all 6134
imp 6135 3818
imp 6136 89
imp 6137 89
imp 387 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 6019
imp 6132 6147
imp 6094 6148
= 3466 531
imp 6150 89
all 6151
imp 6152 89
= 184 5090
imp 6154 89
all 6155
imp 6156 89
imp 6157 4053
all 6158
all 6159
s 3397
* 6161 5
s 6162
= 254 6163
imp 6164 89
all 6165
imp 6166 89
* 1 6163
+ 6168 142
= 17 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6167 6174
imp 6175 89
imp 6176 89
imp 6160 6177
imp 6178 89
imp 6179 89
imp 387 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 5086 4053
all 6189
all 6190
imp 6191 5106
imp 6192 89
imp 6193 89
imp 387 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 704
imp 6188 6203
imp 6153 6204
all 6205
+ 1901 1
= 6207 127
imp 6208 89
all 6209
imp 6210 89
s 2342
= 184 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 4280
all 6217
all 6218
s 3018
* 6220 5
s 6221
= 254 6222
imp 6223 89
all 6224
imp 6225 89
* 1 6222
+ 6227 142
= 17 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6226 6233
imp 6234 89
imp 6235 89
imp 6219 6236
imp 6237 89
imp 6238 89
imp 387 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 4294 704
imp 6247 6248
imp 6211 6249
all 6250
all 6251
imp 1333 4797
all 6253
all 6254
imp 6255 1352
imp 6256 89
imp 6257 89
imp 387 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 4855 704
imp 6266 6267
imp 147 6268
all 6269
all 6270
all 6271
spec 1384 392 3062
spec 6272 276 6273
spec 6252 255 6274
spec 6206 393 6275
spec 6149 1 6276
= 2334 142
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
spec 5161 127 5162
mp 6282 6283 3062
mp 6090 6277 6284
imp 1333 2358
all 6286
all 6287
imp 6288 1352
imp 6289 89
imp 6290 89
imp 387 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 2136 2881
all 6300
all 6301
imp 6302 2155
imp 6303 89
imp 6304 89
imp 387 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
* 127 2094
s 6314
+ 6315 1
= 6316 6107
imp 6317 89
all 6318
imp 6319 89
+ 6112 6314
= 17 6321
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 6320 6326
imp 6327 89
imp 6328 89
imp 6101 6329
imp 6330 89
imp 6331 89
imp 387 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6313 6340
imp 1128 4053
all 6342
all 6343
imp 6344 1205
imp 6345 89
imp 6346 89
imp 387 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 478 4053
all 6356
all 6357
* 127 2342
s 6359
+ 6360 1
= 6361 501
imp 6362 89
all 6363
imp 6364 89
+ 506 6359
= 17 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6365 6371
imp 6372 89
imp 6373 89
imp 6358 6374
imp 6375 89
imp 6376 89
imp 387 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6355 6385
all 6386
spec 1246 392 3062
spec 6387 127 6388
spec 6341 5 6389
mp 6299 6390 3062
mp 6086 6285 6391
mp 3550 6392 3062
mp 6027 6049 6393
imp 6146 1797
spec 6395 1 3062
mp 3550 6396 3062
mp 917 6394 6397
mp 5976 6023 6398
intro 6399
imp 6313 2373
spec 6401 5 3062
mp 6299 6402 3062
mp 5785 6400 6403
mp 89 3062 6404
intro 6405
gen 6406
mp 5951 5970 6407
intro 6408
dne 6409
mp 89 3062 6410
intro 6411
gen 6412
mp 5930 5949 6413
intro 6414
dne 6415
intro 6416
dne 6417
intro 6418
mp 2173 3062 6419
imp 6288 2209
imp 6421 89
imp 6422 89
imp 387 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
spec 5968 17 5969
= 1582 17
imp 6435 89
all 6436
imp 6437 89
imp 704 1954
imp 6438 6439
all 6440
spec 805 5 3062
spec 6441 1 6442
spec 803 142 6443
= 2857 255
imp 6445 89
all 6446
imp 6447 89
= 2009 3804
imp 6449 89
all 6450
imp 6451 89
+ 3809 255
= 17 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6452 6458
imp 6459 89
imp 6460 89
imp 6135 6461
imp 6462 89
imp 6463 89
imp 387 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6313 801
imp 6472 6473
imp 6448 6474
= 4031 392
imp 6476 89
all 6477
imp 6478 89
= 254 5092
imp 6480 89
all 6481
imp 6482 89
+ 5097 142
= 17 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6483 6489
imp 6490 89
imp 6491 89
imp 6191 6492
imp 6493 89
imp 6494 89
imp 387 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 3496 4053
all 6504
all 6505
imp 6506 3539
imp 6507 89
imp 6508 89
imp 387 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 704
imp 6503 6518
imp 6479 6519
all 6520
= 4258 127
imp 6522 89
all 6523
imp 6524 89
= 184 4037
imp 6526 89
all 6527
imp 6528 89
imp 6529 4280
all 6530
all 6531
* 6212 5
s 6533
= 254 6534
imp 6535 89
all 6536
imp 6537 89
* 1 6534
+ 6539 142
= 17 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6538 6545
imp 6546 89
imp 6547 89
imp 6532 6548
imp 6549 89
imp 6550 89
imp 387 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 6248
imp 6525 6560
all 6561
all 6562
spec 6272 255 6273
spec 6563 127 6564
spec 6521 5 6565
spec 6475 1 6566
mp 6281 6567 3062
mp 3526 6568 3062
mp 6431 6569 3062
mp 704 6444 6570
spec 915 17 3062
spec 6401 1 3062
mp 6431 6573 3062
mp 2222 6572 6574
intro 6575
mp 917 6571 6576
mp 3230 3062 6577
intro 6578
gen 6579
mp 6433 6434 6580
intro 6581
dne 6582
intro 6583
gen 6584
intro 6585
mp 2174 6420 6586
intro 6587
intro 6588
intro 6589
intro 6590
intro 6591
gen 6592
gen 6593
gen 6594
gen 6595
gen 6596
mp 2186 5928 6597
intro 6598
imp 2068 89
all 6600
spec 686 127 3062
imp 3158 2781
spec 2080 142 3062
mp 2787 6604 3062
spec 6603 1 6605
mp 2068 6606 3062
imp 3158 1692
imp 2634 6608
imp 3490 6609
= 6207 3501
imp 6611 89
all 6612
imp 6613 89
+ 3506 479
= 17 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
imp 6622 89
imp 3499 6623
imp 6624 89
imp 6625 89
imp 387 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 2052 677
imp 2054 3239
imp 6636 89
imp 6635 6637
imp 6638 89
imp 6639 3194
imp 6634 6640
all 6641
imp 2952 441
imp 249 2963
imp 630 6644
all 6645
imp 6646 89
imp 2835 6647
imp 6648 89
imp 6649 89
imp 630 6650
imp 6651 89
imp 2954 6652
imp 6653 89
imp 6643 6654
imp 6655 89
imp 6656 119
imp 2051 6657
imp 6472 6658
all 6659
all 6660
imp 5653 2022
imp 6662 89
imp 6663 89
imp 387 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
= 531 51
imp 6673 441
imp 6673 89
= 59 2094
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 249 6680
imp 630 6681
all 6682
imp 6683 89
imp 2962 6684
imp 6685 89
imp 6686 89
imp 630 6687
imp 6688 89
imp 6675 6689
imp 6690 89
imp 6674 6691
imp 6692 89
imp 6693 119
imp 2051 6694
imp 6672 6695
all 6696
all 6697
all 6698
imp 207 6699
spec 2076 142 3062
spec 6700 127 6701
mp 2229 6702 3062
spec 6661 17 6703
spec 6642 5 6704
spec 6610 1 6705
mp 2033 6706 3062
mp 2051 6707 3062
mp 2068 6708 3062
subst 1692 1 142 6607 6709
mp 3440 3062 6710
intro 6711
gen 6712
mp 6601 6602 6713
intro 6714
dne 6715
intro 6716
intro 6717
gen 6718
gen 6719
intro 6720
intro 6721
gen 6722
gen 6723
mp 2089 6599 6724
intro 6725
spec 229 1 3062
spec 228 5 6727
imp 694 872
= 70 17
imp 6730 89
all 6731
imp 6732 89
imp 2618 441
imp 2620 3224
imp 6735 89
imp 6734 6736
imp 6737 89
imp 6738 219
all 6739
imp 638 6740
imp 630 6741
spec 699 5 3062
spec 6742 5 6743
mp 1949 3062 3366
intro 6745
dne 6746
mp 722 6744 6747
spec 92 5 3062
mp 6733 6748 6749
spec 6729 1 6750
mp 683 6751 3062
mp 219 6728 6752
spec 726 1 3062
spec 725 5 6754
imp 694 638
spec 815 5 3062
spec 6756 1 6757
mp 683 6758 3062
mp 634 6755 6759
mp 680 3062 3062
intro 6761
intro 6762
mp 682 3062 6763
intro 6764
dne 6765
subst 630 5 51 3062 6747
mp 4401 4402 6767
intro 6768
mp 679 6766 6769
mp 647 6770 3329
intro 6771
dne 6772
mp 630 6760 6773
mp 249 6774 3062
mp 1950 6775 3062
intro 6776
mp 768 3299 6777
mp 123 6753 6778
intro 6779
gen 6780
intro 6781
gen 6782
mp 2081 6726 6783
intro 6784
imp 2068 219
all 6786
imp 659 6787
imp 630 6788
spec 699 17 3062
spec 6789 1 6790
imp 3158 712
spec 812 142 3062
mp 2054 6793 3062
spec 6792 1 6794
mp 2068 6795 3062
mp 711 6796 3329
intro 6797
dne 6798
mp 630 6791 6799
= 1549 127
imp 6801 89
all 6802
imp 6803 89
= 70 392
imp 6805 89
all 6806
imp 6807 89
imp 2428 704
imp 6808 6809
spec 805 1 3062
spec 804 142 6811
spec 6810 17 6812
imp 3158 1797
spec 815 142 3062
spec 6814 1 6815
mp 2068 6816 3062
mp 917 6813 6817
imp 1389 1268
all 6819
all 6820
= 6207 1394
imp 6822 89
all 6823
imp 6824 89
+ 1399 479
= 17 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6825 6831
imp 6832 89
imp 6833 89
imp 6821 6834
imp 6835 89
imp 6836 89
imp 387 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
= 445 255
imp 6846 89
all 6847
imp 6848 89
imp 1389 2110
all 6850
all 6851
= 3398 1394
imp 6853 89
all 6854
imp 6855 89
+ 1399 531
= 17 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6856 6862
imp 6863 89
imp 6864 89
imp 6852 6865
imp 6866 89
imp 6867 89
imp 387 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 2166 2428
imp 6876 6877
imp 6849 6878
= 445 392
imp 6880 89
all 6881
imp 6882 89
imp 1389 2358
all 6884
all 6885
= 254 1394
imp 6887 89
all 6888
imp 6889 89
+ 1399 142
= 17 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6890 6896
imp 6897 89
imp 6898 89
imp 6886 6899
imp 6900 89
imp 6901 89
imp 387 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 3550 704
imp 6910 6911
imp 6883 6912
all 6913
imp 1389 2881
all 6915
all 6916
imp 6917 6899
imp 6918 89
imp 6919 89
imp 387 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 3578 704
imp 6928 6929
imp 1019 6930
all 6931
all 6932
imp 5653 1352
imp 6934 89
imp 6935 89
imp 387 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 4067 704
imp 6944 6945
imp 147 6946
all 6947
all 6948
all 6949
spec 1384 142 3062
spec 6950 51 6951
spec 6933 127 6952
spec 6914 142 6953
spec 6879 17 6954
= 0 127
imp 6956 89
= 2 142
imp 6958 89
all 6959
imp 6960 89
imp 3662 756
imp 112 6962
spec 225 0 3062
spec 6963 127 6964
spec 112 127 3062
mp 6961 6965 6966
subst 206 0 127 3062 5572
mp 1729 3062 6968
intro 6969
mp 6957 6967 6970
mp 909 6955 6971
spec 1419 142 3062
mp 6845 6972 6973
mp 2033 6974 3062
mp 6804 6818 6975
mp 638 6800 6976
spec 6739 5 6977
mp 2051 6978 3062
mp 123 3297 6979
imp 3158 872
imp 3193 219
all 6982
imp 1797 6983
imp 630 6984
spec 699 142 3062
spec 6985 5 6986
imp 6738 712
spec 812 17 3062
spec 1429 142 3062
subst 2428 17 51 3062 6975
mp 4342 6990 6991
mp 2052 3062 6992
intro 6993
mp 690 6989 6994
spec 6988 5 6995
mp 2051 6996 3062
mp 1949 6997 3366
intro 6998
dne 6999
mp 722 6987 7000
= 793 392
imp 7002 89
all 7003
imp 7004 89
imp 801 7005
imp 2166 7006
= 1582 479
imp 7008 89
all 7009
imp 7010 89
imp 1954 7011
imp 5944 7012
all 7013
imp 2131 6804
imp 1216 7015
all 7016
all 7017
imp 1889 7018
spec 1960 5 3062
spec 7019 142 7020
mp 1950 7021 6997
spec 7014 127 7022
spec 7007 17 7023
mp 2033 7024 3062
imp 6738 659
spec 815 17 3062
spec 7026 5 7027
mp 2051 7028 3062
mp 2038 7025 7029
mp 3230 7001 7030
spec 6981 1 7031
mp 2068 7032 3062
mp 219 6980 7033
mp 119 3062 7034
intro 7035
imp 1333 1977
all 7037
all 7038
= 372 1338
imp 7040 89
all 7041
imp 7042 89
+ 1343 51
= 17 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7043 7049
imp 7050 89
imp 7051 89
imp 7039 7052
imp 7053 89
imp 7054 89
imp 387 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7039 2022
imp 7064 89
imp 7065 89
imp 387 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 2136 1977
all 7075
all 7076
imp 7077 3479
imp 7078 89
imp 7079 89
imp 387 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7077 2155
imp 7089 89
imp 7090 89
imp 387 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 3159
imp 7088 7100
imp 3496 1977
all 7102
all 7103
imp 7104 3515
imp 7105 89
imp 7106 89
imp 387 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7104 3539
imp 7116 89
imp 7117 89
imp 387 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 119
imp 7115 7127
all 7128
imp 530 1977
all 7130
all 7131
imp 7132 602
imp 7133 89
imp 7134 89
imp 387 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7132 566
imp 7144 89
imp 7145 89
imp 387 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 119
imp 7143 7155
all 7156
all 7157
spec 618 51 3062
spec 7158 127 7159
spec 7129 17 7160
spec 7101 51 7161
imp 3590 3479
imp 7163 89
imp 7164 89
imp 387 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
subst 7173 142 51 3062 3062
mp 7074 7162 7174
spec 2007 127 3062
mp 7063 7175 7176
mp 688 3279 7177
subst 1480 5 51 7178 4566
mp 2053 3062 3062
intro 7180
intro 7181
mp 2067 3062 7182
intro 7183
dne 7184
mp 2052 7185 3062
subst 119 51 5 7179 7186
subst 706 1 5 7187 3272
mp 119 3062 7188
intro 7189
mp 2054 7036 7190
intro 7191
dne 7192
intro 7193
intro 7194
intro 7195
gen 7196
gen 7197
gen 7198
intro 7199
gen 7200
gen 7201
mp 2077 6785 7202
intro 7203
= 184 256
imp 7205 89
all 7206
imp 7207 89
imp 7208 1977
all 7209
all 7210
s 276
* 7212 5
s 7213
= 372 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 51
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7227 89
imp 7211 7228
imp 7229 89
imp 7230 89
imp 387 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 2007 7239
all 7240
imp 391 1977
all 7242
all 7243
imp 7244 836
imp 7245 89
imp 7246 89
imp 387 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
ind 2007
spec 847 51 3062
mp 7255 7256 7257
imp 478 1977
all 7259
all 7260
imp 7261 515
imp 7262 89
imp 7263 89
imp 387 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
* 51 51
spec 56 51 3062
imp 1128 1977
all 7275
all 7276
imp 7277 1205
imp 7278 89
imp 7279 89
imp 387 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
* 127 51
s 7289
+ 7290 1
= 7291 501
imp 7292 89
all 7293
imp 7294 89
+ 506 7289
= 17 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7295 7301
imp 7302 89
imp 7303 89
imp 7261 7304
imp 7305 89
imp 7306 89
imp 387 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7288 7315
all 7316
spec 1246 51 3062
spec 7317 1 7318
spec 7316 51 7319
mp 2007 7320 3062
subst 7272 7273 51 7274 7321
intro 7322
gen 7323
mp 7241 7258 7324
mp 2008 7204 7325
intro 7326
imp 526 1955
all 7328
imp 1957 7329
all 7330
imp 801 797
imp 440 7332
all 7333
ind 1957
mp 1883 3062 3062
intro 7336
intro 7337
mp 1888 3062 7338
intro 7339
dne 7340
subst 630 17 51 3062 7341
mp 4401 4402 7342
intro 7343
subst 1954 1 51 4515 3062
mp 2475 4472 7345
mp 688 7344 7346
intro 7347
dne 7348
intro 7349
intro 7350
gen 7351
mp 7334 7335 7352
imp 577 89
all 7354
imp 1282 89
all 7356
imp 7357 89
spec 1251 17 3062
spec 7358 5 7359
= 1549 142
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
* 5 142
= 1549 7366
imp 7367 89
all 7368
imp 7369 89
imp 2132 7364
imp 7370 7371
imp 7371 7370
imp 7373 89
imp 7372 7374
= 2385 69
imp 7376 89
all 7377
imp 7378 89
= 2385 17
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7384 2428
imp 7379 7385
imp 7385 7379
imp 7387 89
imp 7386 7388
imp 7389 89
imp 2856 7390
imp 705 3004
imp 2835 7392
all 7393
imp 7394 89
imp 2906 7395
imp 7396 89
= 2908 69
imp 7398 89
all 7399
imp 7400 89
imp 4609 2912
imp 7401 7402
imp 7402 7401
imp 7404 89
imp 7403 7405
imp 7406 89
imp 7397 7407
all 7408
spec 1899 142 3062
spec 7409 1 7410
spec 7391 127 7411
mp 2787 7412 3062
mp 7372 3062 3062
intro 7414
intro 7415
mp 7375 7413 7416
intro 7417
dne 7418
= 254 1911
imp 7420 89
all 7421
imp 7422 89
+ 1916 142
= 17 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
imp 7431 89
imp 1908 7432
imp 7433 89
imp 7434 89
imp 387 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 6053 1268
all 7444
all 7445
= 416 6061
imp 7447 89
all 7448
imp 7449 89
+ 6066 127
= 17 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7450 7456
imp 7457 89
imp 7458 89
imp 7446 7459
imp 7460 89
imp 7461 89
imp 387 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
= 1 7366
imp 7470 7471
imp 1363 7472
imp 6098 2110
all 7474
all 7475
= 416 6107
imp 7477 89
all 7478
imp 7479 89
+ 6112 127
= 17 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7480 7486
imp 7487 89
imp 7488 89
imp 7476 7489
imp 7490 89
imp 7491 89
imp 387 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
= 1 817
imp 7500 7501
imp 3996 7502
all 7503
imp 1905 2358
all 7505
all 7506
imp 7507 1925
imp 7508 89
imp 7509 89
imp 387 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
= 1 393
imp 7518 7519
imp 4030 7520
all 7521
all 7522
spec 1943 127 3062
spec 7523 17 7524
spec 7504 1 7525
spec 7473 5 7526
mp 577 7527 3062
mp 7443 7528 3062
subst 2428 5 578 7529 3062
mp 7370 7419 7530
= 2385 255
imp 7532 89
all 7533
imp 7534 89
imp 2428 7535
imp 2647 7536
spec 7537 1 3062
mp 577 7538 3062
mp 2131 7539 3062
mp 7364 3062 7540
intro 7541
mp 2132 7531 7542
mp 7364 3062 7543
intro 7544
mp 7364 3062 3062
intro 7546
mp 7365 7545 7547
intro 7548
dne 7549
mp 7364 3062 7550
intro 7551
gen 7552
mp 7355 7360 7553
intro 7554
dne 7555
intro 7556
intro 7557
gen 7558
intro 7559
gen 7560
mp 7331 7353 7561
intro 7562
gen 7563
gen 7564
mp 1961 7327 7565
intro 7566
* 142 392
s 7568
+ 7569 1
= 7570 1911
imp 7571 89
all 7572
imp 7573 89
+ 1916 7568
= 17 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 7574 7580
imp 7581 89
imp 7582 89
imp 1908 7583
imp 7584 89
imp 7585 89
imp 387 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
= 254 6061
imp 7595 89
all 7596
imp 7597 89
+ 6066 142
= 17 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7598 7604
imp 7605 89
imp 7606 89
imp 7446 7607
imp 7608 89
imp 7609 89
imp 387 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7470 119
imp 7618 7619
= 254 6107
imp 7621 89
all 7622
imp 7623 89
+ 6112 142
= 17 7625
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 7624 7630
imp 7631 89
imp 7632 89
imp 7476 7633
imp 7634 89
imp 7635 89
imp 387 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7500 119
imp 7644 7645
all 7646
imp 2417 119
imp 4030 7648
all 7649
all 7650
spec 618 127 3062
spec 7651 183 7652
spec 7647 1 7653
spec 7620 1937 7654
mp 1936 7655 3062
* 127 479
s 7657
+ 7658 1
= 7659 6061
imp 7660 89
all 7661
imp 7662 89
+ 6066 7657
= 17 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7663 7669
imp 7670 89
imp 7671 89
imp 7446 7672
imp 7673 89
imp 7674 89
imp 387 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 2647 7683
imp 478 2110
all 7685
all 7686
s 5985
+ 7688 1
= 7689 501
imp 7690 89
all 7691
imp 7692 89
+ 506 5985
= 17 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7693 7699
imp 7700 89
imp 7701 89
imp 7687 7702
imp 7703 89
imp 7704 89
imp 387 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 2947 7713
all 7714
spec 1246 127 3062
spec 7715 17 7716
spec 7684 5 7717
mp 613 7718 3062
mp 7594 7656 7719
intro 7720
intro 7721
gen 7722
gen 7723
gen 7724
gen 7725
mp 1944 7567 7726
intro 7727
imp 864 801
imp 801 864
imp 7730 89
imp 7729 7731
imp 659 1852
all 7733
imp 917 441
imp 634 7735
all 7736
= 59 161
imp 7738 89
all 7739
imp 7740 89
imp 7741 634
imp 634 7741
imp 7743 89
imp 7742 7744
imp 7745 89
imp 7737 7746
all 7747
spec 1878 5 3062
spec 7748 1 7749
spec 1876 17 7750
mp 2556 3062 3062
intro 7752
intro 7753
mp 2558 3062 7754
intro 7755
dne 7756
spec 2555 1 7757
mp 659 7758 3062
mp 705 7759 3062
subst 659 1 127 7760 3062
mp 1607 3062 7761
intro 7762
dne 7763
intro 7764
intro 7765
gen 7766
mp 7734 7751 7767
mp 7729 3062 3062
intro 7769
intro 7770
mp 7732 7768 7771
intro 7772
dne 7773
mp 864 7774 3062
intro 7775
intro 7776
mp 1892 3062 7777
= 1 69
= 70 2221
spec 66 5 3062
spec 7780 1 7781
refl 59
law 7783
subst 7779 59 64 7782 7784
= 1582 69
imp 7786 89
all 7787
imp 7788 89
imp 6438 7789
= 1549 69
imp 7791 89
all 7792
imp 7793 89
imp 2233 7794
all 7795
spec 867 17 3062
spec 7796 1 7797
spec 7790 5 7798
mp 1890 3062 3062
mp 801 7799 7800
subst 1954 64 59 7785 7801
mp 864 3062 7802
intro 7803
= 1582 163
imp 7805 89
all 7806
imp 7807 89
imp 1607 7808
spec 7796 5 7797
spec 7809 1 7810
mp 797 7811 3062
mp 864 3062 7812
intro 7813
mp 1890 7804 7814
intro 7815
dne 7816
intro 7817
mp 1893 7778 7818
intro 7819
intro 7820
gen 7821
gen 7822
gen 7823
mp 1900 7728 7824
intro 7825
imp 1821 634
imp 634 1821
imp 7828 89
imp 7827 7829
* 127 142
= 59 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 638
imp 638 7835
imp 7837 89
imp 7836 7838
imp 7839 89
imp 7737 7840
imp 7741 659
imp 659 7741
imp 7843 89
imp 7842 7844
imp 7845 89
imp 1854 7846
all 7847
spec 1866 5 3062
spec 7848 17 7849
spec 7841 1 7850
mp 1870 7851 3062
mp 7827 3062 3062
intro 7853
intro 7854
mp 7830 7852 7855
intro 7856
dne 7857
= 793 578
spec 66 17 3062
spec 7859 5 7860
subst 704 69 5784 7861 3062
mp 1821 7858 7862
intro 7863
mp 1871 3062 7864
= 1 898
refl 69
law 7867
subst 7866 69 5784 7861 7868
= 70 163
imp 7870 89
all 7871
imp 7872 89
imp 2038 7873
spec 867 1 3062
spec 866 5 7875
spec 7874 17 7876
mp 634 7877 3062
subst 704 5784 69 7869 7878
intro 7879
mp 1872 7865 7880
intro 7881
intro 7882
gen 7883
gen 7884
gen 7885
mp 1879 7826 7886
intro 7887
* 17 51
spec 53 17 3062
= 59 163
imp 7891 89
all 7892
imp 7893 89
imp 638 1428
imp 634 7895
all 7896
imp 7897 89
imp 1839 7898
imp 7899 89
imp 7900 89
imp 97 7901
imp 7902 89
= 55 127
imp 7904 89
all 7905
imp 7906 89
imp 659 1428
imp 638 7908
all 7909
imp 7910 89
imp 7907 7911
imp 7912 89
imp 7913 89
imp 1839 7914
imp 7915 89
= 59 1676
imp 7917 89
all 7918
imp 7919 89
* 142 51
= 59 7921
imp 7922 89
all 7923
imp 7924 89
imp 7920 7925
imp 7741 7926
imp 7916 7927
= 55 142
imp 7929 89
all 7930
imp 7931 89
imp 917 1428
imp 659 7933
all 7934
imp 7935 89
imp 7932 7936
imp 7937 89
imp 7938 89
imp 7907 7939
imp 7940 89
= 59 7889
imp 7942 89
all 7943
imp 7944 89
imp 1816 7945
imp 1821 7946
imp 7941 7947
all 7948
imp 1797 659
imp 917 7950
all 7951
imp 7952 89
imp 1789 7953
imp 7954 89
imp 7955 89
imp 1793 7956
imp 7957 89
imp 1811 1821
imp 1816 7959
imp 7958 7960
all 7961
all 7962
spec 1828 1 3062
spec 1827 5 7964
spec 7963 51 7965
spec 7949 17 7966
spec 7928 1 7967
spec 1850 1 3062
spec 1849 5 7969
mp 1854 7970 3062
mp 7903 7968 7971
= 2221 70
spec 7892 17 3062
= 1 163
spec 7859 1 7860
refl 70
law 7977
subst 7975 70 2221 7976 7978
mp 7973 7974 7979
intro 7980
mp 7894 7972 7981
mp 1858 7982 3062
subst 704 7889 17 7890 7983
intro 7984
mp 1859 3062 7985
= 70 142
imp 7987 89
all 7988
imp 7989 89
= 70 1580
imp 7991 89
all 7992
imp 7993 89
imp 7990 7994
spec 866 17 7875
spec 7995 5 7996
mp 638 7997 3062
intro 7998
mp 1860 7986 7999
intro 8000
intro 8001
gen 8002
gen 8003
gen 8004
mp 1867 7888 8005
intro 8006
spec 97 5 3062
mp 1839 3062 8008
spec 97 1 3062
mp 97 3062 8010
spec 1831 1 3062
spec 1830 51 8012
spec 7733 1 3062
mp 638 8014 3062
mp 634 8015 3062
mp 441 8013 8016
intro 8017
intro 8018
gen 8019
mp 1842 8011 8020
intro 8021
mp 1845 8009 8022
intro 8023
intro 8024
gen 8025
gen 8026
mp 1851 8007 8027
intro 8028
subst 801 5 1 3062 6749
intro 8030
gen 8031
gen 8032
mp 1832 8029 8033
intro 8034
* 127 392
= 59 8036
imp 8037 89
all 8038
imp 8039 89
= 59 1217
imp 8041 89
all 8042
imp 8043 89
* 142 479
= 59 8045
imp 8046 89
all 8047
imp 8048 89
= 59 7568
imp 8050 89
all 8051
imp 8052 89
imp 8053 634
imp 8049 8054
all 8055
imp 8056 89
imp 8044 8057
imp 8058 89
imp 8059 89
imp 8040 8060
imp 8061 89
imp 8062 89
all 8063
* 255 531
= 59 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 1499
all 8070
imp 8071 89
imp 634 8072
imp 8073 89
imp 8074 89
imp 8049 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
spec 1769 7366 3062
spec 8080 1937 8081
= 70 7831
imp 8083 89
all 8084
imp 8085 89
= 793 1217
imp 8087 89
all 8088
imp 8089 89
= 793 8036
imp 8091 89
all 8092
imp 8093 89
mp 8059 3062 3062
intro 8095
intro 8096
mp 8061 3062 8097
intro 8098
dne 8099
mp 8056 3062 3062
intro 8101
intro 8102
mp 8058 8100 8103
intro 8104
dne 8105
spec 8055 17 8106
= 1807 1807
spec 8092 255 3062
refl 1807
law 8110
mp 8108 8109 8111
intro 8112
mp 8094 8107 8113
= 1812 1812
spec 8088 142 3062
refl 1812
law 8117
mp 8115 8116 8118
intro 8119
mp 8090 8114 8120
* 142 255
= 793 8122
imp 8123 89
all 8124
imp 8125 89
= 70 8122
imp 8127 89
all 8128
imp 8129 89
imp 801 1954
imp 1607 8131
imp 704 2131
imp 2233 8133
all 8134
spec 805 17 3062
spec 8135 5 8136
spec 8132 7831 8137
= 793 7568
imp 8139 89
all 8140
imp 8141 89
= 793 8045
imp 8143 89
all 8144
imp 8145 89
* 255 479
= 59 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 638
imp 8069 8152
= 70 7568
imp 8154 89
all 8155
imp 8156 89
all 8153
imp 8158 89
imp 8157 8159
= 70 8045
imp 8161 89
all 8162
imp 8163 89
imp 8160 89
imp 8165 89
imp 8164 8166
mp 8165 3062 3062
intro 8168
intro 8169
mp 8167 3062 8170
intro 8171
dne 8172
mp 8158 3062 3062
intro 8174
intro 8175
mp 8160 8173 8176
intro 8177
dne 8178
spec 8153 17 8179
mp 8146 8180 3062
mp 8142 8181 3062
mp 797 8138 8182
* 255 392
= 59 8184
imp 8185 89
all 8186
imp 8187 89
* 255 17
* 8189 1
= 8190 1547
imp 8191 89
all 8192
imp 8193 89
imp 704 8194
* 392 17
* 8196 1
* 392 5
= 8197 8198
imp 8199 89
all 8200
imp 8201 89
imp 704 8202
all 8203
spec 1778 127 3062
spec 8204 1 8205
spec 8195 142 8206
imp 2766 1797
imp 2835 8208
all 8209
imp 8210 89
imp 2758 8211
= 1549 479
imp 8213 89
all 8214
imp 8215 89
imp 8212 89
imp 8217 89
imp 8216 8218
mp 8217 3062 3062
intro 8220
intro 8221
mp 8219 3062 8222
intro 8223
dne 8224
mp 8210 3062 3062
intro 8226
intro 8227
mp 8212 8225 8228
intro 8229
dne 8230
spec 8209 1 8231
* 1580 1
= 8233 8045
imp 8234 89
all 8235
imp 8236 89
imp 8194 704
imp 2384 8238
imp 8202 704
imp 2714 8240
all 8241
spec 1784 127 3062
spec 8242 1 8243
spec 8239 392 8244
mp 2229 8245 3062
= 1 1580
refl 793
law 8248
subst 8247 793 5 3062 8249
mp 8164 3062 3062
intro 8251
intro 8252
mp 8167 3062 8253
intro 8254
dne 8255
subst 8069 5 793 8250 8256
mp 8237 8246 8257
mp 2766 8232 8258
= 8233 7568
imp 8260 89
all 8261
imp 8262 89
spec 8239 255 8244
mp 2229 8264 3062
mp 8157 3062 3062
intro 8266
intro 8267
mp 8160 8173 8268
intro 8269
dne 8270
subst 8151 5 793 8250 8271
mp 8263 8265 8272
mp 1797 8259 8273
mp 917 8207 8274
subst 8188 793 5 3062 8275
mp 8130 8183 8276
mp 8126 3062 8277
intro 8278
gen 8279
mp 800 8121 8280
intro 8281
dne 8282
mp 8086 3062 8283
intro 8284
gen 8285
mp 8064 8082 8286
intro 8287
dne 8288
mp 1821 3062 8289
intro 8290
subst 6008 5784 0 6007 6010
spec 102 1 3062
subst 704 0 5784 8292 8293
mp 1821 3062 8294
intro 8295
mp 748 8291 8296
intro 8297
dne 8298
intro 8299
intro 8300
intro 8301
gen 8302
gen 8303
gen 8304
gen 8305
gen 8306
mp 1829 8035 8307
intro 8308
spec 795 1 3062
= 142 208
imp 8311 89
all 8312
spec 213 127 3062
mp 2229 8314 3062
= 163 17
* 163 208
= 8317 235
* 161 208
* 127 208
= 8319 8320
= 161 127
imp 8321 8322
* 1291 208
= 8324 236
= 1291 5
imp 8325 8326
all 8327
spec 244 163 3062
spec 8328 17 8329
spec 8323 1 8330
= 5993 793
* 161 255
= 8333 1
* 1676 5
* 255 142
* 8336 17
= 8337 1
= 1549 4545
spec 66 142 3062
spec 8339 17 8340
subst 8338 161 1812 8341 3062
* 5 7831
= 1 8337
* 7831 5
* 8122 17
= 8346 1
* 127 7366
* 142 1807
= 8349 1
* 1937 142
* 1812 1
* 17 1582
= 8352 8353
* 163 1
* 127 59
= 8355 8356
all 8357
spec 86 5 3062
spec 8358 127 8359
spec 8354 142 8360
* 163 142
= 8333 4545
= 1582 4522
spec 66 127 3062
spec 8364 5 8365
refl 8362
law 8367
subst 8363 163 1937 8366 8368
= 1 8333
* 142 70
= 5993 8371
* 1547 1
* 255 59
= 8373 8374
all 8375
spec 86 127 3062
spec 8376 5 8377
spec 8372 142 8378
subst 8370 8362 8348 8379 8368
subst 8350 8362 8351 8369 8380
subst 8350 8351 8343 8361 8381
* 127 1580
* 142 8189
= 8384 1582
spec 8339 5 8340
refl 8383
law 8387
subst 8385 1580 7366 8386 8388
* 8122 1
* 142 1549
= 8390 8391
spec 8376 142 8377
spec 8392 5 8393
subst 8347 8383 8348 8389 8394
subst 8347 8348 8343 8382 8395
= 8337 2221
spec 8339 127 8340
refl 8335
law 8399
subst 8397 1676 7831 8398 8400
subst 8338 8345 8343 8396 8401
subst 8344 8335 8343 8402 8400
subst 8334 8351 8343 8361 8369
subst 8334 8343 8335 8403 8404
subst 8334 8335 1812 8342 8405
subst 8332 142 208 3062 8406
mp 8318 8331 8407
mp 8316 3062 8408
intro 8409
gen 8410
mp 8313 8315 8411
intro 8412
dne 8413
mp 701 8310 8414
intro 8415
mp 797 3062 8416
intro 8417
gen 8418
mp 1774 3062 8419
intro 8420
dne 8421
intro 8422
intro 8423
gen 8424
gen 8425
gen 8426
mp 1785 8309 8427
intro 8428
* 1676 1
= 8430 161
imp 8431 89
all 8432
imp 8433 89
spec 8432 1 3062
= 8335 1
* 127 70
* 142 163
= 8438 1582
refl 8437
law 8440
subst 8439 70 5 3062 8441
* 1 1817
= 1 8438
= 8438 1
* 127 2221
* 142 1937
= 8447 1
* 1 898
* 5 1676
= 8450 59
spec 8364 17 8365
refl 8449
law 8453
subst 8451 898 1817 8452 8454
* 578 17
* 7366 1
* 5 1582
= 8457 8458
spec 86 1 3062
spec 85 127 8460
spec 8459 17 8461
* 793 17
* 1580 127
= 8464 578
spec 8364 1 8365
refl 8463
law 8467
subst 8465 793 578 8466 8468
= 1 8464
* 142 59
= 8233 8471
spec 8376 1 8377
spec 8472 17 8473
subst 8470 8463 8446 8474 8468
subst 8448 8463 8456 8469 8475
subst 8448 8456 8449 8462 8476
subst 8448 8449 8443 8455 8477
subst 8439 70 2221 7976 8441
subst 8445 8446 8443 8478 8479
subst 8444 8437 8443 8480 8441
* 1817 1
= 8345 1
* 17 578
= 8348 1
* 2221 127
* 1937 1
* 5 793
= 8487 8488
spec 85 17 8460
spec 8489 127 8490
* 70 127
= 8362 4522
refl 8492
law 8494
subst 8493 70 2221 7976 8495
= 1 8362
all 8472
spec 86 17 3062
spec 8498 1 8499
spec 8357 127 8500
subst 8497 8492 8484 8501 8495
subst 8485 8492 8486 8496 8502
subst 8485 8486 8443 8491 8503
* 17 793
= 8383 793
refl 8505
law 8507
subst 8506 793 578 8466 8508
* 7831 1
* 127 1582
= 8510 8511
spec 8498 127 8499
spec 8512 1 8513
subst 8483 8505 8484 8509 8514
subst 8483 8484 8443 8504 8515
= 8335 64
refl 1771
law 8518
subst 8517 898 1817 8452 8519
subst 8436 8482 8443 8516 8520
subst 8436 8443 8437 8481 8521
subst 8436 8437 163 8442 8522
mp 1772 8435 8523
intro 8524
mp 8434 3062 8525
intro 8526
gen 8527
mp 703 3062 8528
intro 8529
dne 8530
intro 8531
gen 8532
gen 8533
gen 8534
mp 1779 8429 8535
intro 8536
= 25 17
imp 8538 89
all 8539
imp 8540 89
= 128 127
imp 8542 89
all 8543
imp 8544 89
imp 917 1499
all 8546
imp 8547 89
imp 634 8548
imp 8549 89
imp 8550 89
imp 659 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8545 8556
imp 5014 1764
all 8558
spec 1767 5 3062
spec 8559 5 8560
spec 8557 1 8561
spec 107 5 3062
mp 8541 8562 8563
gen 8564
gen 8565
mp 1770 8537 8566
intro 8567
= 25 276
imp 8569 89
all 8570
imp 8571 89
imp 8572 1764
all 8573
all 8574
imp 1767 8575
all 8576
= 25 0
imp 8578 89
all 8579
imp 8580 89
imp 8581 1764
all 8582
all 8583
ind 1767
imp 638 1436
all 8586
imp 8587 89
imp 92 8588
imp 8589 89
imp 8590 89
imp 634 8591
imp 8592 89
spec 1762 1 3062
imp 638 638
imp 634 8595
all 8596
imp 8597 89
imp 6733 8598
imp 8599 89
imp 8600 89
imp 704 8601
imp 8602 89
spec 1434 5 3062
mp 8581 8604 3062
subst 1480 5 0 8605 4566
spec 1444 1 3062
subst 8603 0 5 8606 8607
mp 8593 8594 8608
intro 8609
intro 8610
gen 8611
gen 8612
mp 8584 8585 8613
imp 1460 706
= 1463 17
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 964 8620
imp 8621 89
imp 1019 8622
imp 8623 89
imp 8615 8624
imp 8625 89
imp 8626 89
all 8627
spec 1497 1 3062
spec 1496 5 8629
imp 1755 89
all 8631
imp 8632 89
imp 1633 89
all 8634
= 25 255
imp 8636 89
all 8637
imp 8638 89
imp 8639 1764
= 25 392
imp 8641 89
all 8642
imp 8643 89
imp 8644 1764
all 8645
spec 8646 1 3062
spec 8640 17 8647
= 7 253
imp 8649 89
all 8650
imp 8651 89
spec 621 1 3062
spec 620 127 8653
= 128 253
imp 8655 89
all 8656
imp 8657 89
imp 1081 201
imp 1735 8659
= 416 17
imp 8661 89
all 8662
imp 8663 89
imp 123 3305
imp 8664 8665
all 8666
spec 140 208 3062
spec 8667 17 8668
spec 8660 276 8669
mp 8623 3062 3062
intro 8671
intro 8672
mp 8625 3062 8673
intro 8674
dne 8675
= 0 17
imp 8677 89
= 2 127
imp 8679 89
all 8680
imp 8681 89
spec 6963 17 6964
spec 112 17 3062
mp 8682 8683 8684
subst 206 0 17 3062 5572
mp 1460 3062 8686
intro 8687
mp 8678 8685 8688
mp 1019 8676 8689
mp 964 3062 3062
intro 8691
intro 8692
mp 8621 8690 8693
intro 8694
dne 8695
mp 964 8670 8696
mp 8658 8697 3062
mp 8652 8654 8698
mp 913 8648 8699
imp 1797 1617
all 8701
imp 8702 89
imp 659 8703
imp 8704 89
imp 8705 89
imp 917 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
spec 8709 1 3062
= 17 127
imp 2340 8713
+ 1549 127
= 8715 142
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 1675 8720
imp 8721 89
imp 6849 8722
imp 8723 89
imp 8714 8724
imp 8725 89
imp 1797 634
imp 659 8727
all 8728
imp 8729 89
imp 917 8730
imp 8731 89
imp 8732 89
imp 638 8733
imp 8734 89
imp 8735 8708
imp 8726 8736
imp 2705 3440
+ 2385 17
= 8739 255
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 1128 8744
imp 8745 89
imp 6883 8746
imp 8747 89
imp 8738 8748
imp 8749 89
imp 2766 634
imp 638 8751
all 8752
imp 8753 89
imp 1797 8754
imp 8755 89
imp 8756 89
imp 634 8757
imp 8758 89
imp 2766 8727
all 8760
imp 8761 89
imp 917 8762
imp 8763 89
imp 8764 89
imp 1797 8765
imp 8766 89
imp 8759 8767
imp 8750 8768
all 8769
imp 2788 1730
= 445 479
imp 8772 89
all 8773
imp 8774 89
+ 2908 17
= 8776 127
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 530 8781
imp 8782 89
imp 8775 8783
imp 8784 89
imp 8771 8785
imp 8786 89
imp 2835 634
imp 638 8788
all 8789
imp 8790 89
imp 2766 8791
imp 8792 89
imp 8793 89
imp 634 8794
imp 8795 89
imp 2835 1508
all 8797
imp 8798 89
imp 638 8799
imp 8800 89
imp 8801 89
imp 2766 8802
imp 8803 89
imp 8796 8804
imp 8787 8805
all 8806
all 8807
spec 1760 127 3062
spec 8808 17 8809
spec 8770 5 8810
spec 8737 1 8811
mp 1747 8812 3062
mp 1633 8813 3062
mp 1755 8712 8814
intro 8815
mp 8711 3062 8816
intro 8817
gen 8818
mp 8635 8700 8819
intro 8820
dne 8821
mp 8633 3062 8822
intro 8823
gen 8824
mp 8628 8630 8825
intro 8826
dne 8827
mp 1764 3062 8828
intro 8829
subst 8603 0 5 6005 8607
mp 8593 8594 8831
intro 8832
mp 1764 3062 8833
intro 8834
mp 748 8830 8835
intro 8836
dne 8837
intro 8838
gen 8839
gen 8840
intro 8841
gen 8842
mp 8577 8614 8843
mp 1768 8568 8844
intro 8845
imp 917 8727
all 8847
imp 8848 89
imp 917 8849
imp 8850 89
imp 8851 89
imp 659 8852
imp 8853 89
imp 8854 8708
imp 1797 1499
all 8856
imp 8857 89
imp 634 8858
imp 8859 89
imp 8860 89
imp 917 8861
imp 8862 89
imp 638 8727
all 8864
imp 8865 89
imp 917 8866
imp 8867 89
imp 8868 89
imp 634 8869
imp 8870 89
imp 8863 8871
all 8872
spec 1519 17 3062
spec 8873 127 8874
spec 8855 1 8875
+ 142 1549
= 1558 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
+ 142 8198
+ 255 2385
= 8885 8886
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8735 8854
imp 8893 8894
* 479 5
+ 255 8896
+ 127 2908
= 8897 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 917 8751
all 8906
imp 8907 89
imp 1797 8908
imp 8909 89
imp 8910 89
imp 659 8911
imp 8912 89
imp 8913 8759
imp 8905 8914
all 8915
* 531 5
+ 142 8917
+ 127 4077
= 8918 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 659 8788
all 8927
imp 8928 89
imp 2766 8929
imp 8930 89
imp 8931 89
imp 638 8932
imp 8933 89
imp 8934 8796
imp 8926 8935
all 8936
all 8937
spec 1638 127 3062
spec 8938 5 8939
spec 8916 17 8940
spec 8895 1 8941
imp 2340 1461
+ 1549 5
= 8944 142
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 1685 8949
imp 8950 89
imp 6849 8951
imp 8952 89
imp 8943 8953
imp 8954 89
+ 17 8198
= 8956 8886
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8955 8963
imp 747 2553
= 1482 255
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 249 8970
imp 8971 89
imp 852 8972
imp 8973 89
imp 8965 8974
imp 8975 89
+ 392 793
= 1535 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8976 8984
all 8985
spec 1727 17 3062
spec 8986 127 8987
spec 8964 5 8988
mp 1747 8989 3062
mp 8884 8942 8990
mp 1633 8991 3062
mp 1625 8876 8992
intro 8993
intro 8994
gen 8995
gen 8996
gen 8997
gen 8998
mp 1761 8846 8999
intro 9000
imp 1460 206
+ 163 1
= 9003 142
imp 9004 89
imp 1644 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 1019 9010
imp 9011 89
imp 9002 9012
imp 9013 89
imp 9014 89
all 9015
= 1446 255
imp 9017 89
imp 964 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 852 9023
imp 9024 89
imp 1662 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
spec 1670 17 3062
spec 9030 5 9031
+ 255 1582
= 1581 9033
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
spec 9038 1 3062
+ 5 70
* 17 0
+ 127 9043
= 9042 9044
spec 1719 0 3062
= 1535 1
+ 163 17
= 9048 1
* 127 0
+ 142 9050
= 1 9051
= 9051 1
+ 127 0
add0 127
law 9055
= 9051 143
mul0 17
law 9058
refl 9044
law 9060
subst 9057 9043 0 9059 9061
subst 9053 9054 127 9056 9062
subst 9052 9044 127 9063 9061
imp 1460 4597
+ 793 17
= 9066 142
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 1184 9071
imp 9072 89
imp 1019 9073
imp 9074 89
imp 9065 9075
imp 9076 89
= 162 255
imp 9078 89
imp 1685 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 909 9084
imp 9085 89
imp 2520 9086
imp 9087 89
imp 1729 2553
+ 1582 5
= 9090 255
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 1644 9095
imp 9096 89
imp 909 9097
imp 9098 89
imp 9089 9099
imp 9100 89
imp 9101 9004
imp 9088 9102
+ 8189 1
= 9104 392
imp 9105 89
imp 2762 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 6849 9111
imp 9112 89
imp 2403 9113
imp 9114 89
imp 2340 2781
= 8944 392
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 1685 9121
imp 9122 89
imp 6849 9123
imp 9124 89
imp 9116 9125
imp 9126 89
imp 9127 1687
imp 9115 9128
all 9129
= 1645 479
imp 9131 89
imp 1644 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 1019 9137
imp 9138 89
imp 1640 9139
imp 9140 89
imp 1460 2850
= 1463 479
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 964 9147
imp 9148 89
imp 1019 9149
imp 9150 89
imp 9142 9151
imp 9152 89
= 1446 392
imp 9153 9154
imp 9141 9155
all 9156
all 9157
spec 1715 127 3062
spec 9158 17 9159
spec 9130 1 9160
spec 9103 5 9161
mp 9014 9162 3062
mp 9077 9163 3062
subst 9049 127 9044 9064 9164
+ 2221 5
= 1 9048
= 9048 42
refl 1482
law 9169
subst 9168 70 2221 7976 9170
subst 9167 1482 9166 9171 9170
+ 5 2221
= 25 42
spec 15 5 3062
spec 9174 2221 9175
= 1535 25
refl 9042
law 9178
subst 9177 70 2221 7976 9179
subst 9047 9173 9166 9176 9180
subst 9047 9166 1482 9172 9181
subst 9047 1482 9044 9165 9182
mp 9045 9046 9183
intro 9184
mp 1721 9041 9185
intro 9186
mp 9040 3062 9187
intro 9188
gen 9189
mp 9016 9032 9190
intro 9191
dne 9192
intro 9193
gen 9194
gen 9195
gen 9196
mp 1728 9001 9197
intro 9198
+ 1676 1
= 9200 255
imp 9201 89
imp 1685 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 909 9207
imp 9208 89
imp 2193 9209
imp 9210 89
imp 9101 1649
imp 9211 9212
imp 909 9213
imp 9127 1690
imp 9115 9215
imp 6849 9216
all 9217
imp 9154 89
imp 964 9219
imp 9220 89
imp 9153 9221
imp 9141 9222
imp 1019 9223
all 9224
all 9225
spec 1709 127 3062
spec 9226 17 9227
spec 9218 5 9228
spec 9214 1 9229
mp 1019 9230 8689
mp 1656 9231 3062
mp 1474 9232 3062
mp 1447 3062 3062
intro 9234
intro 9235
mp 1449 9233 9236
intro 9237
dne 9238
mp 1447 3062 9239
intro 9240
= 984 1
mp 1462 3062 3062
intro 9243
intro 9244
mp 1473 3062 9245
intro 9246
dne 9247
mp 1460 9248 3062
spec 3 1 3062
= 984 13
= 898 1
* 0 5
spec 49 5 3062
= 898 2221
subst 9255 17 0 3062 7868
subst 9252 9253 0 9254 9256
refl 1446
law 9258
subst 9251 69 0 9257 9259
subst 9242 2 1 9250 9260
subst 9242 1 127 9249 9261
mp 1447 3062 9262
intro 9263
mp 1780 9241 9264
intro 9265
dne 9266
intro 9267
intro 9268
gen 9269
gen 9270
gen 9271
gen 9272
mp 1716 9199 9273
intro 9274
mp 1653 3062 3062
intro 9276
intro 9277
mp 1655 3062 9278
intro 9279
dne 9280
mp 1019 9281 3062
= 984 142
imp 9283 89
imp 1735 9284
imp 9285 89
= 1736 255
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 1735 9291
imp 9292 89
imp 1675 9288
imp 9294 89
+ 8336 1
= 9296 392
imp 9297 89
imp 2762 9298
imp 9299 89
imp 1730 89
imp 3159 9301
+ 1676 5
= 9303 255
imp 9304 89
imp 1033 9305
imp 9306 89
= 416 392
imp 9308 89
all 9309
imp 9310 89
+ 8336 17
= 9312 392
imp 9313 89
imp 9311 9314
imp 9315 89
+ 1547 1
= 9317 392
imp 9318 89
imp 2762 9319
imp 9320 89
imp 4769 1693
imp 9322 89
imp 9321 9323
imp 9316 9324
= 254 479
imp 9326 89
all 9327
imp 9328 89
* 392 255
+ 9330 127
= 9331 479
imp 9332 89
imp 9329 9333
imp 9334 89
+ 8198 1
= 9336 479
imp 9337 89
imp 2831 9338
imp 9339 89
= 255 5
imp 3159 89
imp 9341 9342
imp 9343 89
imp 9340 9344
imp 9335 9345
all 9346
= 416 531
imp 9348 89
all 9349
imp 9350 89
* 479 392
+ 9352 17
= 9353 531
imp 9354 89
imp 9351 9355
imp 9356 89
= 7 531
imp 9358 89
all 9359
imp 9360 89
+ 8896 1
= 9362 531
imp 9363 89
imp 9361 9364
imp 9365 89
= 392 5
imp 9367 1693
imp 9368 89
imp 9366 9369
imp 9357 9370
all 9371
all 9372
= 416 1167
imp 9374 89
all 9375
imp 9376 89
* 531 127
+ 9378 17
= 9379 1167
imp 9380 89
imp 9377 9381
imp 9382 89
= 7 1167
imp 9384 89
all 9385
imp 9386 89
+ 8917 1
= 9388 1167
imp 9389 89
imp 9387 9390
imp 9391 89
imp 9392 1695
imp 9383 9393
all 9394
all 9395
all 9396
= 1677 2094
imp 9398 89
imp 1675 9399
imp 9400 89
= 1686 2094
imp 9402 89
imp 1685 9403
imp 9404 89
imp 9405 1695
imp 9401 9406
all 9407
all 9408
all 9409
all 9410
spec 1702 255 3062
spec 9411 142 9412
spec 9397 127 9413
spec 9373 5 9414
spec 9347 1 9415
spec 9325 17 9416
mp 9307 9417 3062
mp 9295 9418 3062
mp 1730 3062 3062
intro 9420
intro 9421
mp 9302 9419 9422
intro 9423
dne 9424
subst 9300 5 17 9425 3062
intro 9426
mp 1675 3062 3062
mp 9287 9428 3062
intro 9429
mp 9295 9427 9430
mp 1681 3062 9431
intro 9432
gen 9433
mp 9289 3062 9434
intro 9435
dne 9436
intro 9437
mp 9290 3062 3062
intro 9439
intro 9440
mp 9292 3062 9441
intro 9442
dne 9443
mp 9290 9438 9444
intro 9445
mp 1735 3062 3062
intro 9447
intro 9448
mp 9292 3062 9449
intro 9450
dne 9451
mp 1735 9446 9452
intro 9453
imp 1729 3440
imp 909 9293
imp 9456 89
imp 9455 9457
mp 9456 3062 3062
intro 9459
intro 9460
mp 9458 3062 9461
intro 9462
dne 9463
mp 909 9464 3062
mp 9293 9454 9465
intro 9466
mp 1646 3062 3062
intro 9468
intro 9469
mp 1648 3062 9470
intro 9471
dne 9472
mp 1646 9467 9473
intro 9474
mp 1644 3062 3062
intro 9476
intro 9477
mp 1648 3062 9478
intro 9479
dne 9480
mp 1644 9475 9481
intro 9482
mp 1649 9483 3062
mp 9286 3062 9484
intro 9485
gen 9486
mp 1651 9282 9487
intro 9488
dne 9489
intro 9490
intro 9491
intro 9492
gen 9493
gen 9494
gen 9495
gen 9496
mp 1710 9275 9497
intro 9498
= 255 208
imp 9500 89
all 9501
spec 887 142 3062
= 445 276
imp 9504 89
all 9505
imp 9506 89
= 445 253
imp 9508 89
all 9509
imp 9510 89
= 254 5
imp 9512 89
all 9513
imp 9514 89
imp 9515 756
imp 9511 9516
spec 4430 183 4431
spec 9517 142 9518
imp 112 449
spec 190 0 3062
spec 9520 17 9521
mp 8682 9522 8684
mp 9507 9519 9523
intro 9428
intro 9525
mp 1680 3062 9526
intro 9527
dne 9528
mp 1675 9524 9529
mp 6849 9503 9530
= 142 17
imp 1691 89
imp 9532 9533
imp 9534 89
= 254 6
imp 9536 89
all 9537
imp 9538 89
* 208 142
+ 9540 127
= 9541 392
imp 9542 89
imp 9539 9543
imp 9544 89
* 208 17
+ 9546 5
= 9547 392
imp 9548 89
imp 188 9549
imp 9550 89
= 2334 5
imp 9552 89
all 9553
imp 9554 89
imp 3013 6004
imp 9555 9556
spec 229 142 3062
spec 9557 17 9558
= 416 183
imp 9560 89
all 9561
imp 9562 89
* 6 127
+ 9564 17
= 9565 479
+ 58 142
= 9567 479
imp 9568 913
imp 9566 9569
imp 9563 9570
= 254 276
imp 9572 89
all 9573
imp 9574 89
* 183 5
+ 9576 127
= 9577 531
* 183 1
+ 9579 255
= 9580 531
imp 9581 219
imp 9578 9582
imp 9575 9583
all 9584
= 2009 253
imp 9586 89
all 9587
imp 9588 89
+ 1981 142
= 9590 1167
= 282 1167
imp 9592 219
imp 9591 9593
imp 9589 9594
all 9595
all 9596
= 262 2094
= 265 2094
imp 9599 219
imp 9598 9600
imp 260 9601
all 9602
all 9603
all 9604
= 262 2342
= 265 2342
imp 9607 219
imp 9606 9608
imp 260 9609
all 9610
all 9611
all 9612
all 9613
spec 274 392 3062
spec 9614 1 9615
spec 9605 5 9616
spec 9597 127 9617
spec 9585 17 9618
spec 9571 142 9619
mp 188 9620 3062
mp 9548 9621 3062
mp 9542 9622 3062
mp 5039 9559 9623
= 2009 183
imp 9625 89
all 9626
imp 9627 89
* 6 255
+ 9629 142
= 9630 479
+ 58 17
= 9632 479
imp 9633 3013
imp 9631 9634
imp 9628 9635
= 3466 276
imp 9637 89
all 9638
imp 9639 89
+ 9576 255
= 9641 531
+ 9579 127
= 9643 531
imp 9644 219
imp 9642 9645
imp 9640 9646
all 9647
= 6207 253
imp 9649 89
all 9650
imp 9651 89
+ 1981 392
= 9653 1167
imp 9654 9593
imp 9652 9655
all 9656
all 9657
spec 9605 127 9616
spec 9658 5 9659
spec 9648 142 9660
spec 9636 17 9661
mp 9539 9662 3062
mp 9542 9663 3062
mp 9548 9664 3062
mp 5260 9624 9665
mp 9532 3062 9666
+ 9540 5
= 9541 9668
+ 1 142
= 9670 42
imp 9671 9532
+ 1 255
= 9673 13
imp 9674 9341
all 9675
spec 46 127 3062
spec 9676 5 9677
spec 9672 9540 9678
= 9630 1
= 479 1
= 9565 9632
subst 2781 142 17 9666 3676
refl 9547
law 9684
subst 9682 17 142 9683 9685
= 1 9565
subst 9687 9547 392 3062 9685
subst 9681 9547 9668 9686 9688
subst 9680 392 9668 9689 3062
mp 9669 9679 9690
mp 1691 9667 9691
intro 9692
intro 9693
mp 9548 3062 3062
intro 9695
intro 9696
mp 9550 3062 9697
intro 9698
dne 9699
mp 9548 9694 9700
intro 9701
mp 188 3062 3062
intro 9703
intro 9704
mp 9550 3062 9705
intro 9706
dne 9707
mp 188 9702 9708
intro 9709
+ 578 17
= 9711 479
imp 9712 89
imp 3305 9713
imp 9714 89
subst 9715 255 208 3062 3062
mp 9551 9710 9716
intro 9717
mp 9542 3062 3062
intro 9719
intro 9720
mp 9544 3062 9721
intro 9722
dne 9723
mp 9542 9718 9724
intro 9725
mp 9539 3062 3062
intro 9727
intro 9728
mp 9544 3062 9729
intro 9730
dne 9731
mp 9539 9726 9732
intro 9733
= 2009 5
imp 9735 89
all 9736
imp 9737 89
+ 4545 142
= 9739 479
imp 9740 89
imp 9738 9741
imp 9742 89
subst 9743 255 208 3062 3062
mp 9545 9734 9744
mp 9535 3062 9745
intro 9746
gen 9747
mp 9502 9531 9748
intro 9749
dne 9750
intro 9751
intro 9752
gen 9753
gen 9754
gen 9755
gen 9756
gen 9757
gen 9758
mp 1703 9499 9759
intro 9760
= 1446 142
imp 9762 89
imp 964 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 756 9771
spec 1458 5 3062
spec 9772 1 9773
spec 6963 1 6964
spec 112 1 3062
mp 112 9775 9776
subst 206 0 1 3062 5572
mp 206 3062 9778
intro 9779
mp 3662 9777 9780
mp 756 9774 9781
imp 9016 89
imp 1729 206
imp 1690 89
all 9785
imp 9786 89
imp 909 9787
imp 9788 89
imp 9784 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
spec 9792 5 3062
imp 1649 9211
imp 1690 9115
all 9797
imp 9221 9141
all 9799
all 9800
spec 1660 127 3062
spec 9801 17 9802
spec 9798 5 9803
spec 9796 1 9804
mp 1450 9805 3062
mp 1656 9795 9806
intro 9807
mp 9794 3062 9808
intro 9809
gen 9810
mp 1452 3062 9811
intro 9812
dne 9813
mp 9783 3062 9814
intro 9815
gen 9816
mp 1455 9782 9817
intro 9818
dne 9819
mp 1669 3062 9820
intro 9821
imp 206 2303
* 5 0
+ 9824 1
= 9825 17
imp 9826 89
imp 249 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 756 9832
imp 9833 89
imp 9823 9834
imp 9835 89
spec 1667 0 3062
intro 5572
mp 9823 3062 9838
dne 3669
intro 9840
mp 9833 9839 9841
intro 9842
mp 9836 9837 9843
intro 9844
mp 1669 3062 9845
intro 9846
mp 207 9822 9847
intro 9848
dne 9849
gen 9850
gen 9851
mp 1671 9761 9852
intro 9853
spec 3663 17 3664
= 445 183
imp 9856 89
all 9857
imp 9858 89
imp 201 756
imp 9859 9860
spec 4430 208 4431
spec 9861 17 9862
spec 9520 1 9521
mp 112 9864 9776
mp 449 9863 9865
mp 1449 3062 8693
intro 9867
dne 9868
mp 964 9866 9869
mp 1019 9855 9870
subst 1461 17 0 3062 4468
mp 8677 9871 9872
intro 9873
dne 9874
intro 9875
mp 1640 3062 9876
spec 1650 1 3062
mp 1450 9878 3062
intro 9879
intro 9880
mp 1653 9877 9881
intro 9882
intro 9883
gen 9884
gen 9885
gen 9886
gen 9887
mp 1661 9854 9888
intro 9889
+ 127 69
+ 0 70
= 9891 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
spec 1545 1 3062
spec 1544 5 9900
+ 142 69
= 9902 9892
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
+ 142 70
= 9891 9910
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
+ 142 163
+ 255 793
= 9918 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
+ 255 163
+ 17 793
= 9927 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
= 9918 9928
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9935 9942
imp 9926 9943
+ 255 1580
= 9945 1592
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
= 9945 1583
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 1590 9959
imp 9952 9960
all 9961
spec 1578 1 3062
spec 1577 5 9963
spec 9962 17 9964
spec 9944 0 9965
+ 127 70
= 9902 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
= 1535 9919
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9935 9981
spec 1602 1 3062
spec 1601 17 9983
spec 9982 5 9984
+ 255 8198
+ 17 2385
= 9986 9987
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9994 9935
imp 3230 9995
+ 127 8896
+ 17 2908
= 9997 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 1590
imp 7005 10006
all 10007
spec 1612 1 3062
spec 1611 127 10009
spec 10008 17 10010
spec 9996 5 10011
mp 1622 3062 3062
intro 10013
intro 10014
mp 1624 3062 10015
intro 10016
dne 10017
mp 659 3062 3062
intro 10019
intro 10020
mp 1621 10018 10021
intro 10022
dne 10023
mp 659 10012 10024
mp 1557 10025 3062
mp 9974 9985 10026
mp 9917 9966 10027
spec 1615 1 3062
spec 1614 17 10029
mp 1624 3062 3343
intro 10031
dne 10032
mp 638 10030 10033
mp 9909 10028 10034
mp 9899 9901 10035
mp 634 3062 10036
mp 659 3062 10024
imp 1797 638
imp 917 10039
all 10040
imp 10041 89
imp 3230 10042
imp 10043 89
imp 10044 89
imp 7990 10045
mp 10044 3062 3062
intro 10047
intro 10048
mp 10046 3062 10049
intro 10050
dne 10051
mp 10041 3062 3062
intro 10053
intro 10054
mp 10043 10052 10055
intro 10056
dne 10057
spec 10040 1 10058
+ 255 69
= 10060 9892
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
spec 1544 127 9900
= 10060 9910
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
+ 392 163
= 10076 9919
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
= 10076 9928
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 9935 10090
imp 10083 10091
+ 479 1580
= 10093 1592
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
= 10093 1583
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 1590 10107
imp 10100 10108
all 10109
spec 1577 127 9963
spec 10110 17 10111
spec 10092 0 10112
+ 255 70
= 9902 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
spec 9982 127 9984
= 8897 9998
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 9935
imp 6808 10130
= 793 479
imp 10132 89
all 10133
imp 10134 89
+ 127 8917
+ 17 4077
= 10136 10137
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 1590
imp 10135 10145
all 10146
spec 1611 142 10009
spec 10147 17 10148
spec 10131 127 10149
mp 917 10150 3062
+ 142 2385
= 9986 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
+ 392 8896
= 10160 9998
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
+ 17 8896
+ 392 2908
= 10168 10169
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10167 10176
+ 17 8917
= 10178 8919
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10144 10185
all 10186
spec 1602 142 3062
spec 10187 127 10188
spec 10177 17 10189
mp 10159 10190 3062
mp 8893 10151 10191
mp 10121 10122 10192
mp 10075 10113 10193
mp 638 10030 3062
mp 9909 10194 10195
mp 10067 10068 10196
mp 659 10059 10197
mp 917 10198 3062
intro 10199
intro 10200
gen 10201
mp 1627 10038 10202
intro 10203
mp 1630 10037 10204
intro 10205
intro 10206
intro 10207
gen 10208
gen 10209
gen 10210
gen 10211
mp 1639 9890 10212
intro 10213
+ 0 1582
= 1581 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
+ 17 9050
= 10223 1536
imp 10224 89
all 10225
imp 10226 89
spec 10220 0 3062
+ 5 9043
= 10229 9892
spec 10225 1 3062
= 10223 1
= 163 1
+ 0 163
= 1 10234
= 10234 1
+ 0 2221
spec 3 2221 3062
= 10234 2
refl 9892
law 10240
subst 10239 70 2221 7976 10241
subst 10236 10237 2221 10238 10242
subst 10235 9892 2221 10243 10241
subst 10233 2221 9892 10244 7976
subst 7975 70 5 3062 7978
subst 1692 70 9892 10245 10246
+ 5 0
add0 5
law 10249
= 10223 25
refl 10229
law 10252
subst 10251 9043 0 9059 10253
subst 10232 10248 5 10250 10254
subst 10232 5 9892 10247 10255
mp 10230 10231 10256
intro 10257
mp 10227 10228 10258
intro 10259
mp 10222 3062 10260
intro 10261
gen 10262
mp 703 3062 10263
intro 10264
dne 10265
intro 10266
gen 10267
gen 10268
mp 1616 10214 10269
intro 10270
+ 127 2385
= 8885 10272
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
+ 142 2908
= 8897 10280
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
+ 392 8917
+ 255 4077
= 10288 10289
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
* 479 898
+ 255 10297
= 10298 10280
imp 10299 89
all 10300
imp 10301 89
spec 10294 69 3062
* 392 69
+ 142 10304
* 392 70
+ 127 10306
= 10305 10307
spec 10300 70 3062
= 10298 1
* 8196 5
+ 142 10311
* 479 127
* 10313 17
+ 255 10314
= 10315 1
+ 255 8196
= 10317 1
= 8885 1
+ 127 8197
* 10313 5
+ 142 10321
= 10322 1
* 17 392
* 1 10324
+ 10325 127
* 479 163
+ 142 10327
= 1 10328
= 10328 1
+ 127 10325
= 143 9670
spec 15 127 3062
spec 10332 10325 10333
= 10328 143
= 10327 1
* 392 2221
* 479 1937
= 10338 1
* 1 8196
* 5 10313
= 10341 59
* 1 479
= 2908 10343
spec 66 392 3062
spec 10344 17 10345
refl 10340
law 10347
subst 10342 8196 10324 10346 10348
* 1 392
* 10350 17
* 480 1
* 5 2908
= 10352 10353
spec 85 392 8460
spec 10354 17 10355
* 2385 17
* 8896 127
= 10358 578
spec 10344 1 10345
refl 10357
law 10361
subst 10359 2385 10350 10360 10362
= 1 10358
* 8896 1
* 479 59
= 10365 10366
* 8917 1
* 531 59
= 10368 10369
all 10370
spec 86 392 3062
spec 10371 1 10372
spec 10367 17 10373
subst 10364 10357 10337 10374 10362
subst 10339 10357 10351 10363 10375
subst 10339 10351 10340 10356 10376
subst 10339 10340 10325 10349 10377
= 10327 2908
refl 10306
law 10380
subst 10379 70 2221 7976 10381
subst 10336 10337 10325 10378 10382
refl 10307
law 10384
subst 10335 10306 10325 10383 10385
subst 10330 10331 10326 10334 10386
subst 10329 10307 10326 10387 10385
= 10322 143
= 10321 1
* 10324 1
* 7657 5
= 10392 1
* 17 10350
* 127 480
= 10395 1
* 2221 392
spec 8489 392 8490
* 70 392
* 163 479
= 10400 10343
refl 10399
law 10402
subst 10401 70 2221 7976 10403
= 1 10400
spec 8357 392 8500
subst 10405 10399 10394 10406 10403
subst 10396 10399 10397 10404 10407
subst 10396 10397 10325 10398 10408
* 17 2385
* 127 8896
= 10411 793
refl 10410
law 10413
subst 10412 2385 10350 10360 10414
* 7657 1
* 127 2908
= 10416 10417
spec 8498 392 8499
spec 10418 1 10419
subst 10393 10410 10394 10415 10420
subst 10393 10394 10325 10409 10421
= 10321 64
refl 8197
law 10424
subst 10423 8196 10324 10346 10425
subst 10390 10391 10325 10422 10426
refl 10320
law 10428
subst 10389 8197 10325 10427 10429
subst 10323 10331 10326 10334 10430
subst 10323 10326 10307 10388 10431
+ 142 64
= 8885 10433
= 1 10313
refl 8196
law 10436
subst 10435 8196 255 3062 10437
refl 1550
law 10439
subst 10434 255 8196 10438 10440
subst 10319 10320 10307 10432 10441
subst 10318 1550 10307 10442 3062
+ 255 2221
= 10315 10444
refl 10312
law 10446
subst 10445 8196 255 3062 10447
subst 10316 1548 10307 10443 10448
* 5 10324
+ 10450 142
= 1 10315
+ 142 10450
= 2187 9673
spec 15 142 3062
spec 10454 10450 10455
= 10315 2187
= 10314 1
* 10324 5
* 7657 17
= 10460 1
* 17 393
* 127 5971
= 10463 1
* 5784 392
= 8482 8505
spec 8358 17 8359
spec 10466 392 10467
* 69 392
* 898 479
= 10470 10343
refl 10469
law 10472
subst 10471 69 5784 7861 10473
= 1 10470
= 1771 8437
spec 8498 5 8499
spec 10476 392 10477
subst 10475 10469 10462 10478 10473
subst 10464 10469 10465 10474 10479
subst 10464 10465 10450 10468 10480
* 17 8198
* 479 17
* 127 10483
= 10484 793
spec 10344 5 10345
refl 10482
law 10487
subst 10485 8198 393 10486 10488
spec 10418 5 10419
subst 10461 10482 10462 10489 10490
subst 10461 10462 10450 10481 10491
= 10314 2221
refl 10311
law 10494
subst 10493 8196 10324 10346 10495
subst 10458 10459 10450 10492 10496
subst 10457 10311 10450 10497 10447
subst 10316 10453 10451 10456 10498
subst 10452 10312 10451 10499 10447
= 10298 2187
= 10297 1
* 392 5784
* 479 1817
= 10504 1
* 5 8196
* 17 10313
= 10507 70
refl 10506
law 10509
subst 10508 8196 10324 10346 10510
* 393 17
* 17 2908
= 5972 10513
spec 8358 392 8359
spec 10514 17 10515
* 8198 17
* 10483 127
= 10518 578
refl 10517
law 10520
subst 10519 8198 393 10486 10521
= 1 10518
* 10483 1
* 479 70
= 10524 10525
spec 10371 5 10372
spec 10526 17 10527
subst 10523 10517 10503 10528 10521
subst 10505 10517 10512 10522 10529
subst 10505 10512 10506 10516 10530
subst 10505 10506 10450 10511 10531
= 10297 2908
refl 10304
law 10534
subst 10533 69 5784 7861 10535
subst 10502 10503 10450 10532 10536
refl 10305
law 10538
subst 10501 10304 10450 10537 10539
subst 10310 10453 10451 10456 10540
subst 10310 10451 10312 10500 10541
subst 10310 10312 10307 10449 10542
mp 10308 10309 10543
intro 10544
mp 10302 10303 10545
intro 10546
mp 10296 3062 10547
intro 10548
gen 10549
mp 1553 3062 10550
intro 10551
dne 10552
mp 10287 3062 10553
intro 10554
gen 10555
mp 1556 3062 10556
intro 10557
dne 10558
mp 10279 3062 10559
intro 10560
gen 10561
mp 1606 3062 10562
intro 10563
dne 10564
intro 10565
intro 10566
gen 10567
gen 10568
gen 10569
gen 10570
mp 1613 10271 10571
intro 10572
spec 8891 1 3062
= 1583 1581
spec 8879 5 3062
+ 142 8189
= 1 10577
refl 1581
law 10579
subst 10578 1581 1583 3062 10580
mp 10575 10576 10581
intro 10582
mp 8881 10574 10583
intro 10584
mp 8893 3062 10585
intro 10586
gen 10587
mp 1586 3062 10588
intro 10589
dne 10590
mp 8884 3062 10591
intro 10592
gen 10593
mp 1589 3062 10594
intro 10595
dne 10596
intro 10597
gen 10598
gen 10599
gen 10600
mp 1603 10573 10601
intro 10602
= 9986 10272
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
= 10160 10280
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
+ 479 8917
= 10618 10289
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
* 1167 5
+ 531 10626
+ 392 4304
= 10627 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
* 531 148
+ 479 10636
= 10637 10289
imp 10638 89
all 10639
imp 10640 89
spec 10633 150 3062
* 479 150
+ 392 10643
* 479 25
+ 142 10645
= 10644 10646
spec 10639 25 3062
= 10637 1
+ 392 10313
+ 10650 8896
* 531 142
+ 479 10652
* 531 17
+ 10653 10654
= 10655 1
+ 255 10483
+ 10657 8896
+ 392 9378
+ 10659 10654
= 10660 1
+ 8897 10483
+ 392 10654
+ 10663 9378
= 10664 1
+ 10280 10483
+ 255 8917
+ 10667 9378
= 10668 1
+ 5971 142
+ 10343 10670
* 531 150
+ 255 10672
= 1 10673
= 10673 1
+ 10343 5971
+ 142 10676
+ 532 5985
+ 255 10678
= 10679 1
+ 142 5971
+ 10343 10681
+ 255 5985
+ 532 10683
+ 532 1
= 10684 10685
spec 10454 5971 10455
refl 10682
law 10688
subst 10686 10681 10670 10687 10689
+ 255 10685
+ 532 2187
= 10691 10692
+ 392 8
+ 5 2334
= 10694 10695
all 10696
spec 34 142 3062
spec 10697 10343 10698
spec 10693 5971 10699
subst 10680 10682 10671 10690 10700
= 10673 2187
= 10672 1
* 479 42
+ 5 127
* 531 10705
= 10706 1
+ 2908 10483
+ 8917 9378
= 10709 1
+ 10343 10483
+ 532 9378
= 10712 10685
* 1 531
= 4077 10714
spec 66 479 3062
spec 10715 17 10716
refl 10711
law 10718
subst 10713 10483 5971 10717 10719
+ 1 9378
= 10709 10721
spec 10715 1 10716
refl 10708
law 10724
subst 10722 2908 10343 10723 10725
subst 10710 10711 10676 10720 10726
* 531 8
+ 8917 4077
= 10728 10729
* 1167 8
+ 10626 4304
= 10731 10732
all 10733
spec 74 479 3062
spec 10734 1 10735
spec 10730 17 10736
subst 10707 10708 10676 10727 10737
= 10672 4077
+ 1 127
= 128 10740
spec 15 17 3062
spec 10741 1 10742
refl 10645
law 10744
subst 10739 25 42 10743 10745
subst 10703 10704 10676 10738 10746
refl 10646
law 10748
subst 10702 10645 10676 10747 10749
subst 10675 10677 10671 10701 10750
subst 10674 10646 10671 10751 10749
+ 10343 142
+ 10753 5971
+ 532 255
+ 10755 5985
= 10756 1
+ 10755 1
= 10758 10692
* 17 1167
+ 10760 5
+ 10761 1
+ 10760 8
= 10762 10763
all 10764
spec 23 10343 3062
spec 10765 142 10766
spec 10759 5971 10767
subst 10757 10682 10671 10690 10768
+ 10753 10483
+ 10755 9378
= 10771 10758
refl 10770
law 10773
subst 10772 10483 5971 10717 10774
= 10668 10721
= 10667 1
+ 142 10343
spec 10454 10343 10455
= 10667 2187
refl 10280
law 10781
subst 10780 2908 10343 10723 10782
subst 10777 10778 10753 10779 10783
refl 10666
law 10785
subst 10776 10280 10753 10784 10786
subst 10669 10770 10754 10775 10787
subst 10669 10754 10671 10769 10788
subst 10669 10671 10646 10752 10789
= 10664 10721
refl 10662
law 10792
subst 10791 8897 10280 3062 10793
subst 10665 10666 10646 10790 10794
+ 5971 255
+ 480 10796
= 1 10664
+ 480 255
+ 10799 5971
* 17 531
+ 10801 392
+ 10802 5985
= 10803 1
+ 255 5971
+ 480 10805
+ 392 5985
+ 10801 10807
+ 10801 1
= 10808 10809
+ 1 392
= 2334 10811
spec 15 255 3062
spec 10812 5971 10813
refl 10806
law 10815
subst 10810 10805 10796 10814 10816
+ 10802 1
+ 10801 2334
= 10818 10819
* 127 1167
+ 10821 5
+ 10822 1
+ 10821 8
= 10823 10824
all 10825
spec 23 480 3062
spec 10826 255 10827
spec 10820 5971 10828
subst 10804 10806 10797 10817 10829
+ 10799 10483
+ 10802 9378
= 10832 10818
refl 10831
law 10834
subst 10833 10483 5971 10717 10835
= 10663 1
+ 255 480
spec 10812 480 10813
= 10663 2334
spec 10715 5 10716
refl 8897
law 10842
subst 10840 8896 480 10841 10843
subst 10837 10838 10799 10839 10844
subst 10791 8897 10799 10845 10793
subst 10665 10831 10800 10836 10846
subst 10665 10800 10797 10830 10847
subst 10798 10662 10797 10848 10793
+ 10796 480
+ 5985 392
+ 10851 10801
= 10852 1
+ 5971 10799
+ 5985 10809
+ 5985 1
+ 10801 10856
= 10855 10857
+ 6034 8
+ 6034 1
+ 5 10860
= 10859 10861
all 10862
spec 34 5971 3062
spec 10863 480 10864
spec 10858 255 10865
+ 5971 10838
+ 392 10801
+ 5985 10868
= 10869 10856
refl 10867
law 10871
subst 10870 10838 10799 10839 10872
+ 10851 1
+ 5985 2334
= 10874 10875
+ 6034 5
+ 10877 1
= 10878 10859
all 10879
spec 23 5971 3062
spec 10880 255 10881
spec 10876 480 10882
subst 10853 10867 10854 10873 10883
subst 10853 10854 10797 10866 10884
+ 10796 8896
+ 10851 10654
= 10887 10874
refl 10886
law 10889
subst 10888 8896 480 10841 10890
+ 1 10654
= 10660 10892
= 10659 1
= 10659 2334
refl 10657
law 10896
subst 10895 10483 5971 10717 10897
subst 10894 10805 10796 10814 10898
refl 10658
law 10900
subst 10893 10657 10796 10899 10901
subst 10661 10886 10850 10891 10902
subst 10661 10850 10797 10885 10903
subst 10661 10797 10662 10849 10904
subst 10661 10662 10646 10795 10905
= 10655 10892
refl 10651
law 10908
subst 10907 10650 10657 3062 10909
subst 10656 10658 10646 10906 10910
+ 7657 392
+ 480 10912
= 1 10655
+ 10912 480
* 142 531
+ 10916 479
+ 10917 10801
= 10918 1
+ 480 392
+ 7657 10920
+ 10916 10809
+ 10916 1
+ 10801 10923
= 10922 10924
* 255 1167
+ 10926 8
+ 10926 1
+ 5 10928
= 10927 10929
all 10930
spec 34 7657 3062
spec 10931 480 10932
spec 10925 392 10933
+ 392 480
+ 7657 10935
+ 479 10801
+ 10916 10937
= 10938 10923
+ 1 479
= 2857 10940
spec 15 392 3062
spec 10941 480 10942
refl 10936
law 10944
subst 10939 10935 10920 10943 10945
+ 10917 1
+ 10916 2857
= 10947 10948
+ 10926 5
+ 10950 1
= 10951 10927
all 10952
spec 23 7657 3062
spec 10953 392 10954
spec 10949 480 10955
subst 10919 10936 10921 10946 10956
subst 10919 10921 10913 10934 10957
+ 10912 8896
+ 10917 10654
= 10960 10947
refl 10959
law 10962
subst 10961 8896 480 10841 10963
= 10653 1
+ 392 7657
spec 10941 7657 10942
= 10653 2857
spec 10715 127 10716
refl 10650
law 10970
subst 10968 10313 7657 10969 10971
subst 10965 10966 10912 10967 10972
subst 10907 10650 10912 10973 10909
subst 10656 10959 10915 10964 10974
subst 10656 10915 10913 10958 10975
subst 10914 10651 10913 10976 10909
+ 480 7657
+ 392 10978
+ 10801 10916
+ 479 10980
= 10981 1
+ 480 10966
+ 479 10916
+ 10801 10984
= 10985 10809
refl 10983
law 10987
subst 10986 10966 10912 10967 10988
+ 479 10809
+ 10801 2857
= 10990 10991
+ 531 8
+ 5 4031
= 10993 10994
all 10995
spec 34 392 3062
spec 10996 480 10997
spec 10992 7657 10998
subst 10982 10983 10913 10989 10999
= 10637 2857
= 10636 1
* 479 10705
+ 17 142
* 531 11004
= 11005 1
+ 8896 10313
+ 10654 10652
= 11008 1
+ 480 10313
+ 10801 10652
= 11011 10809
refl 11010
law 11013
subst 11012 10313 7657 10969 11014
+ 1 10652
= 11008 11016
refl 11007
law 11018
subst 11017 8896 480 10841 11019
subst 11009 11010 10978 11015 11020
* 531 25
+ 10654 4077
= 11022 11023
spec 10734 5 10735
spec 11024 127 11025
subst 11006 11007 10978 11021 11026
= 10636 4077
spec 10332 5 10333
refl 10643
law 11030
subst 11028 150 10705 11029 11031
subst 11002 11003 10978 11027 11032
refl 10644
law 11034
subst 11001 10643 10978 11033 11035
subst 10649 10979 10913 11000 11036
subst 10649 10913 10651 10977 11037
subst 10649 10651 10646 10911 11038
mp 10647 10648 11039
intro 11040
mp 10641 10642 11041
intro 11042
mp 10635 3062 11043
intro 11044
gen 11045
mp 10283 3062 11046
intro 11047
dne 11048
mp 10625 3062 11049
intro 11050
gen 11051
mp 10286 3062 11052
intro 11053
dne 11054
mp 10617 3062 11055
intro 11056
gen 11057
mp 1553 3062 11058
intro 11059
dne 11060
mp 10610 3062 11061
intro 11062
gen 11063
mp 1556 3062 11064
intro 11065
dne 11066
intro 11067
intro 11068
gen 11069
gen 11070
gen 11071
gen 11072
mp 1579 10603 11073
intro 11074
+ 127 161
= 1582 11076
imp 11077 89
all 11078
imp 11079 89
= 1582 161
imp 11081 89
all 11082
imp 11083 89
+ 142 5
= 1549 11085
imp 11086 89
all 11087
imp 11088 89
imp 11089 7364
imp 2131 11090
= 2385 18
imp 11092 89
all 11093
imp 11094 89
imp 11095 7383
imp 2428 11096
all 11097
spec 1533 127 3062
spec 11098 17 11099
spec 11091 163 11100
= 163 163
spec 11082 5 3062
refl 163
law 11104
mp 11102 11103 11105
intro 11106
mp 11084 11101 11107
= 793 1535
spec 11078 1 3062
= 1580 1
= 1 11076
refl 1535
law 11113
subst 11112 1535 1536 3062 11114
+ 0 1580
= 1 11116
= 11116 1
+ 0 578
spec 3 578 3062
= 11116 2
refl 1536
law 11122
subst 11121 793 578 8466 11123
subst 11118 11119 578 11120 11124
subst 11117 1536 578 11125 11123
subst 11111 578 1536 11126 8466
subst 11111 1536 1535 11115 11127
mp 11109 11110 11128
intro 11129
mp 11080 11108 11130
mp 1607 3062 11131
intro 11132
gen 11133
mp 1539 3062 11134
intro 11135
dne 11136
mp 797 3062 11137
intro 11138
gen 11139
mp 1542 3062 11140
intro 11141
dne 11142
intro 11143
gen 11144
gen 11145
mp 1546 11075 11146
intro 11147
+ 5 17
= 793 11149
imp 11150 89
all 11151
imp 11152 89
= 1582 18
imp 11154 89
all 11155
imp 11156 89
imp 11157 1954
imp 6438 11158
= 1549 18
imp 11160 89
all 11161
imp 11162 89
imp 11163 2131
imp 2233 11164
all 11165
spec 1528 17 3062
spec 11166 1 11167
spec 11159 5 11168
mp 801 11169 3062
spec 9174 1 9175
subst 1954 8 13 11171 3062
mp 11153 11170 11172
intro 11173
intro 11174
gen 11175
gen 11176
gen 11177
mp 1534 11148 11178
intro 11179
+ 127 17
= 1582 11181
imp 11182 89
all 11183
+ 142 127
+ 11185 1
= 11186 142
imp 11187 89
all 11188
imp 11189 89
spec 102 142 3062
subst 2428 0 17 9872 11191
intro 11192
= 128 0
imp 11194 89
all 11195
imp 11196 89
spec 1434 17 3062
+ 127 142
+ 11199 1
+ 0 142
= 11200 11201
imp 11202 89
all 11203
imp 11204 89
+ 11085 1
+ 0 5
= 11206 11207
imp 11208 89
all 11209
imp 11210 89
= 143 0
imp 11212 89
all 11213
imp 11214 89
imp 11211 11215
+ 1001 1
= 11217 18
imp 11218 89
all 11219
imp 11220 89
imp 11221 5287
all 11222
spec 181 17 3062
spec 11223 0 11224
spec 11216 127 11225
= 11186 11201
imp 11227 89
all 11228
imp 11229 89
= 11200 11185
imp 11231 89
all 11232
imp 11233 89
+ 142 255
+ 11235 1
+ 255 142
= 11236 11237
imp 11238 89
all 11239
imp 11240 89
+ 11237 1
= 11242 5
imp 11243 89
all 11244
imp 11245 89
= 11236 5
imp 11247 89
all 11248
imp 11249 89
imp 11246 11250
imp 11241 11251
+ 0 127
+ 255 392
+ 11254 1
= 11255 17
imp 11256 89
all 11257
imp 11258 89
= 11255 5
imp 11260 89
all 11261
imp 11262 89
imp 123 11263
imp 11259 11264
all 11265
+ 17 127
spec 140 11267 3062
spec 11266 11181 11268
spec 11252 11253 11269
= 11267 11181
= 11199 1
imp 11272 11250
spec 125 11267 3062
spec 11273 11181 11274
= 1 11185
spec 10332 17 10333
refl 11181
law 11278
subst 11276 11181 11267 11277 11279
mp 11271 11275 11280
mp 11234 11270 11281
= 143 11201
imp 11283 89
all 11284
imp 11285 89
= 11242 255
imp 11287 89
all 11288
imp 11289 89
imp 5018 11246
imp 11290 11291
+ 392 255
+ 11293 1
= 11294 17
imp 11295 89
all 11296
imp 11297 89
= 11294 5
imp 11299 89
all 11300
imp 11301 89
imp 123 11302
imp 11298 11303
all 11304
spec 140 11181 3062
spec 11305 127 11306
spec 11292 11253 11307
mp 11190 11308 3062
= 127 11253
imp 5019 5018
spec 125 127 3062
spec 11311 11253 11312
= 1 11201
spec 3 127 3062
refl 11253
law 11316
subst 11314 11253 127 11315 11317
mp 11310 11313 11318
mp 11286 11309 11319
mp 11230 11282 11320
mp 11205 11226 11321
mp 11197 11198 11322
mp 1460 11193 11323
intro 11324
= 9317 142
imp 11326 89
all 11327
imp 11328 89
= 11186 1547
imp 11330 89
all 11331
imp 11332 89
= 11242 8196
imp 11334 89
all 11335
imp 11336 89
+ 8196 1
= 11338 5
imp 11339 89
all 11340
imp 11341 89
imp 11342 11246
imp 11337 11343
spec 11305 1582 11306
spec 11344 127 11345
= 11181 1582
= 11185 1
imp 11348 11246
spec 125 11181 3062
spec 11349 1582 11350
= 1 1547
refl 1582
law 11353
subst 11352 1582 11181 3062 11354
mp 11347 11351 11355
mp 11333 11346 11356
= 9104 142
imp 11358 89
all 11359
imp 11360 89
= 9317 8189
imp 11362 89
all 11363
imp 11364 89
* 392 127
= 11338 11366
imp 11367 89
all 11368
imp 11369 89
+ 11366 1
= 11371 5
imp 11372 89
all 11373
imp 11374 89
imp 11375 11342
imp 11370 11376
+ 10313 1
= 11378 17
imp 11379 89
all 11380
imp 11381 89
= 11378 5
imp 11383 89
all 11384
imp 11385 89
imp 123 11386
imp 11382 11387
all 11388
spec 140 1582 3062
spec 11389 1580 11390
spec 11377 127 11391
= 2187 255
imp 11393 89
all 11394
imp 11395 89
= 2334 392
imp 11397 89
all 11398
imp 11399 89
= 11338 8198
imp 11401 89
all 11402
imp 11403 89
imp 123 11404
imp 11400 11405
= 2857 479
imp 11407 89
all 11408
imp 11409 89
+ 10483 1
= 11411 8896
imp 11412 89
all 11413
imp 11414 89
imp 123 11415
imp 11410 11416
all 11417
= 4031 127
imp 11419 89
all 11420
imp 11421 89
+ 10654 1
= 11423 163
imp 11424 89
all 11425
imp 11426 89
imp 123 11427
imp 11422 11428
all 11429
all 11430
spec 172 142 3062
spec 11431 142 11432
spec 11418 1 11433
spec 11406 5 11434
spec 107 142 3062
mp 11396 11435 11436
imp 876 872
spec 221 5 3062
spec 11438 1 11439
mp 215 11440 3062
mp 219 11437 11441
mp 11365 11392 11442
= 1580 127
= 8189 1
imp 11445 11375
spec 125 1580 3062
spec 11446 127 11447
mp 11444 11448 3062
mp 11361 11443 11449
mp 11329 11357 11450
mp 11190 11325 11451
mp 6804 3062 11452
intro 11453
= 2385 142
imp 11455 89
all 11456
imp 11457 89
spec 11456 1 3062
= 8877 11185
+ 1 8198
= 11461 9670
= 8198 142
imp 11462 11463
+ 1 10483
= 11465 13
= 10483 5
imp 11466 11467
all 11468
spec 46 1549 3062
spec 11469 127 11470
spec 11464 142 11471
= 9986 1
+ 8189 1549
+ 11366 8198
= 11475 1
* 255 25
* 392 150
= 11478 1
= 11478 2385
refl 11477
law 11481
subst 11480 25 5 3062 11482
subst 11479 1547 11185 3062 11483
= 1 11478
* 392 128
+ 11366 2385
= 11486 11487
* 479 8
+ 8896 2908
= 11489 11490
all 11491
spec 74 255 3062
spec 11492 17 11493
spec 11488 1 11494
subst 11485 11477 11474 11495 11482
subst 11476 11477 11185 11484 11496
= 9986 11461
= 1 11366
refl 8189
law 11500
subst 11499 8189 142 3062 11501
refl 8877
law 11503
subst 11498 142 8189 11502 11504
subst 11473 11474 11185 11497 11505
mp 11460 11472 11506
mp 6801 11459 11507
intro 11508
mp 11458 3062 11509
intro 11510
gen 11511
mp 122 3062 11512
intro 11513
dne 11514
mp 6804 3062 11515
intro 11516
mp 215 11454 11517
intro 11518
dne 11519
mp 6804 3062 11520
intro 11521
gen 11522
mp 11184 3062 11523
intro 11524
dne 11525
mp 6438 3062 11526
intro 11527
gen 11528
mp 796 3062 11529
intro 11530
dne 11531
intro 11532
intro 11533
gen 11534
gen 11535
gen 11536
mp 1529 11180 11537
intro 11538
mp 1504 3062 3062
intro 11540
intro 11541
mp 1506 3062 11542
intro 11543
dne 11544
mp 634 3062 3062
intro 11546
intro 11547
mp 1503 11545 11548
intro 11549
dne 11550
mp 634 3062 11551
mp 1506 3062 3343
intro 11553
dne 11554
mp 638 3062 11555
imp 659 638
imp 917 11557
all 11558
imp 11559 89
imp 2038 11560
imp 11561 89
imp 11562 89
imp 7990 11563
mp 11562 3062 3062
intro 11565
intro 11566
mp 11564 3062 11567
intro 11568
dne 11569
mp 11559 3062 3062
intro 11571
intro 11572
mp 11561 11570 11573
intro 11574
dne 11575
spec 11558 1 11576
mp 659 11577 3062
mp 638 11578 3062
intro 11579
intro 11580
gen 11581
mp 1510 11556 11582
intro 11583
mp 1513 11552 11584
intro 11585
intro 11586
gen 11587
gen 11588
gen 11589
mp 1520 11539 11590
intro 11591
imp 1474 89
all 11593
imp 11594 89
imp 9101 89
all 11596
imp 11597 89
spec 11596 1 3062
imp 1649 9101
imp 1690 9127
all 11601
imp 9221 9153
all 11603
all 11604
spec 1478 127 3062
spec 11605 17 11606
spec 11602 5 11607
spec 11600 1 11608
mp 1450 11609 3062
mp 1474 11599 11610
intro 11611
mp 11598 3062 11612
intro 11613
gen 11614
mp 1452 3062 11615
intro 11616
dne 11617
mp 11595 3062 11618
intro 11619
gen 11620
mp 1455 9782 11621
intro 11622
dne 11623
mp 1496 3062 11624
intro 11625
= 5 5
imp 206 11627
+ 59 17
= 11629 17
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 201 11634
imp 11635 89
imp 756 11636
imp 11637 89
imp 11628 11638
imp 11639 89
spec 1494 5 3062
intro 4566
mp 11628 3062 11642
mp 11637 11643 9841
intro 11644
mp 11640 11641 11645
intro 11646
mp 1496 3062 11647
intro 11648
mp 207 11626 11649
intro 11650
dne 11651
gen 11652
gen 11653
mp 1498 11592 11654
intro 11655
mp 1462 3062 9876
mp 964 3062 9869
spec 1465 5 3062
mp 1449 3062 9236
intro 11660
dne 11661
mp 1447 11659 11662
intro 11663
mp 1467 11658 11664
intro 11665
intro 11666
mp 1471 11657 11667
intro 11668
intro 11669
gen 11670
gen 11671
gen 11672
gen 11673
mp 1479 11656 11674
intro 11675
spec 887 1 3062
mp 756 11677 3062
imp 9010 89
all 11679
imp 11680 89
imp 9023 89
all 11682
imp 11683 89
subst 1480 5 208 3062 4566
= 7 183
imp 11686 89
all 11687
imp 11688 89
+ 9579 5
= 11690 142
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 11689 11695
imp 11696 89
imp 11697 89
all 11698
spec 461 1 3062
spec 460 17 11700
+ 1981 1
= 11702 255
imp 11703 89
imp 8652 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
= 7 256
imp 11713 89
all 11714
imp 11715 89
+ 261 1
= 11717 392
imp 11718 89
imp 11716 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
spec 11725 1 3062
imp 280 11692
imp 11729 89
spec 11707 5 3062
mp 280 3062 3062
mp 11691 11732 3062
intro 11733
mp 11730 11731 11734
intro 11735
mp 11709 11728 11736
intro 11737
mp 11727 3062 11738
intro 11739
gen 11740
mp 11693 3062 11741
intro 11742
dne 11743
intro 11744
mp 11694 3062 3062
intro 11746
intro 11747
mp 11696 3062 11748
intro 11749
dne 11750
mp 11694 11745 11751
intro 11752
mp 11689 3062 3062
intro 11754
intro 11755
mp 11696 3062 11756
intro 11757
dne 11758
mp 11689 11753 11759
intro 11760
mp 11697 11761 3062
mp 11712 3062 11762
intro 11763
gen 11764
mp 11699 11701 11765
intro 11766
dne 11767
subst 11684 208 5 11685 11768
mp 11681 3062 11769
intro 11770
gen 11771
mp 211 11678 11772
intro 11773
dne 11774
intro 11775
gen 11776
gen 11777
mp 1459 11676 11778
intro 11779
mp 102 3062 8293
spec 92 1 3062
mp 92 3062 11782
intro 3062
intro 11784
gen 11785
mp 1438 11783 11786
intro 11787
mp 1441 11781 11788
intro 11789
gen 11790
mp 1445 11780 11791
intro 11792
spec 228 0 6727
mp 1433 11794 3062
mp 112 11795 9776
intro 11796
gen 11797
mp 1435 11793 11798
intro 11799
spec 1423 1 3062
spec 1422 51 11801
mp 1428 11802 3062
mp 97 11803 8010
intro 11804
gen 11805
mp 1430 11800 11806
intro 11807
imp 207 136
imp 801 11809
spec 766 5 3062
spec 11810 1 11811
mp 704 11812 3062
mp 207 11813 3062
mp 123 3297 11814
spec 766 1 3062
spec 765 5 11816
mp 634 11817 3062
mp 748 11818 3062
mp 219 11815 11819
mp 119 3062 11820
intro 11821
subst 119 0 5 6005 3062
intro 11823
= 48 17
imp 11825 89
all 11826
imp 11827 89
spec 745 5 3062
subst 638 1 0 3062 3062
mp 11828 11829 11830
mp 747 11824 11831
subst 706 1 5 11832 3272
mp 119 3062 11833
intro 11834
mp 207 11822 11835
intro 11836
dne 11837
mp 119 3062 11838
intro 11839
subst 1692 0 1 3667 3062
intro 11841
spec 745 1 3062
subst 634 5 0 3062 3062
mp 744 11843 11844
mp 206 11842 11845
mp 119 3062 11846
intro 11847
mp 748 11840 11848
intro 11849
dne 11850
intro 11851
intro 11852
gen 11853
gen 11854
mp 1424 11808 11855
intro 11856
imp 1389 412
all 11858
all 11859
imp 11860 1408
imp 11861 89
imp 11862 89
imp 387 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
spec 56 1 3062
s 7831
+ 11873 1
= 11874 1394
imp 11875 89
all 11876
imp 11877 89
+ 1399 7831
= 17 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 11878 11884
imp 11885 89
imp 11886 89
imp 11860 11887
imp 11888 89
imp 11889 89
imp 387 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 440 11898
spec 1246 1 3062
spec 1245 0 11900
spec 11899 51 11901
spec 847 1 3062
mp 847 11902 11903
subst 11871 55 1 11872 11904
gen 11905
mp 1420 11857 11906
intro 11907
spec 5968 1 5969
= 2009 2141
imp 11910 89
all 11911
imp 11912 89
+ 2146 255
= 17 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11913 11919
imp 11920 89
imp 11921 89
imp 2361 11922
imp 11923 89
imp 11924 89
imp 387 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
s 11366
+ 11934 1
= 11935 2141
imp 11936 89
all 11937
imp 11938 89
+ 2146 11366
= 17 11940
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 11939 11945
imp 11946 89
imp 11947 89
imp 2361 11948
imp 11949 89
imp 11950 89
imp 387 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
* 479 142
s 11960
+ 11961 1
= 11962 3501
imp 11963 89
all 11964
imp 11965 89
+ 3506 11960
= 17 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 11966 11972
imp 11973 89
imp 11974 89
imp 4625 11975
imp 11976 89
imp 11977 89
imp 387 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 4636 11111
imp 11986 11987
= 254 3804
imp 11989 89
all 11990
imp 11991 89
+ 3809 142
= 17 11993
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
imp 11992 11998
imp 11999 89
imp 12000 89
imp 5053 12001
imp 12002 89
imp 12003 89
imp 387 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 5064 119
imp 12012 12013
all 12014
imp 4283 602
imp 12016 89
imp 12017 89
imp 387 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 4294 119
imp 12026 12027
all 12028
all 12029
spec 618 392 3062
spec 12030 142 12031
spec 12015 793 12032
spec 11988 17 12033
imp 1033 2881
all 12035
all 12036
= 11962 1982
imp 12038 89
all 12039
imp 12040 89
+ 1987 11960
= 17 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 12041 12047
imp 12048 89
imp 12049 89
imp 12037 12050
imp 12051 89
imp 12052 89
imp 387 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
+ 2342 479
= 184 12062
imp 12063 89
all 12064
imp 12065 89
imp 12066 2881
all 12067
all 12068
s 10313
+ 12070 1
+ 1167 255
s 12072
* 12073 5
s 12074
= 12071 12075
imp 12076 89
all 12077
imp 12078 89
* 1 12075
+ 12080 10313
= 17 12081
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 12079 12086
imp 12087 89
imp 12088 89
imp 12069 12089
imp 12090 89
imp 12091 89
imp 387 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 3578 12100
+ 2865 392
= 184 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 4053
all 12107
all 12108
s 9378
+ 12110 1
+ 2094 142
s 12112
* 12113 5
s 12114
= 12111 12115
imp 12116 89
all 12117
imp 12118 89
* 1 12115
+ 12120 9378
= 17 12121
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 12119 12126
imp 12127 89
imp 12128 89
imp 12109 12129
imp 12130 89
imp 12131 89
imp 387 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 6355 12140
all 12141
= 3466 3501
imp 12143 89
all 12144
imp 12145 89
+ 3506 392
= 17 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12146 12152
imp 12153 89
imp 12154 89
imp 3499 12155
imp 12156 89
imp 12157 89
imp 387 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 1128 4280
all 12167
all 12168
imp 12169 1205
imp 12170 89
imp 12171 89
imp 387 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
+ 4037 392
= 184 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 4280
all 12186
all 12187
+ 2342 142
s 12189
* 12190 5
s 12191
= 1293 12192
imp 12193 89
all 12194
imp 12195 89
* 1 12192
+ 12197 1291
= 17 12198
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 12196 12203
imp 12204 89
imp 12205 89
imp 12188 12206
imp 12207 89
imp 12208 89
imp 387 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12180 12217
all 12218
all 12219
imp 6146 12220
imp 1128 4797
all 12222
all 12223
imp 12224 1205
imp 12225 89
imp 12226 89
imp 387 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 1287 4797
all 12236
all 12237
imp 12238 1311
imp 12239 89
imp 12240 89
imp 387 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12235 12249
all 12250
all 12251
imp 6355 12252
all 12253
spec 1328 392 3062
spec 12254 255 12255
spec 12221 127 12256
mp 12166 12257 3062
spec 12142 5 12258
spec 12101 1 12259
mp 5944 12260 3062
subst 12061 1001 142 3062 12261
mp 11959 12034 12262
mp 11933 12263 3062
= 793 793
= 1582 1580
imp 12266 89
spec 12267 1 3062
mp 12265 12268 8249
intro 12269
subst 2131 793 17 12264 12270
mp 1607 3062 12271
intro 12272
gen 12273
mp 5946 11909 12274
intro 12275
dne 12276
mp 797 3062 12277
intro 12278
gen 12279
mp 146 3062 12280
intro 12281
dne 12282
intro 12283
intro 12284
intro 12285
gen 12286
gen 12287
gen 12288
gen 12289
gen 12290
mp 1385 11908 12291
intro 12292
+ 531 474
= 184 12294
imp 12295 89
all 12296
imp 12297 89
imp 12298 1268
all 12299
all 12300
+ 392 253
s 12302
* 12303 5
s 12304
= 1293 12305
imp 12306 89
all 12307
imp 12308 89
* 1 12305
+ 12310 1291
= 17 12311
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
imp 12309 12316
imp 12317 89
imp 12318 89
imp 12301 12319
imp 12320 89
imp 12321 89
imp 387 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 4544 12330
all 12331
imp 1324 12332
all 12333
imp 391 547
all 12335
all 12336
imp 12337 429
imp 12338 89
imp 12339 89
imp 387 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
+ 479 0
= 184 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 547
all 12354
all 12355
s 1676
+ 12357 1
+ 255 0
s 12359
* 12360 5
s 12361
= 12358 12362
imp 12363 89
all 12364
imp 12365 89
* 1 12362
+ 12367 1676
= 17 12368
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 12366 12373
imp 12374 89
imp 12375 89
imp 12356 12376
imp 12377 89
imp 12378 89
imp 387 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 12348 12387
all 12388
ind 1324
+ 531 0
= 184 12391
imp 12392 89
all 12393
imp 12394 89
imp 12395 1268
all 12396
all 12397
+ 392 0
s 12399
* 12400 5
s 12401
= 416 12402
imp 12403 89
all 12404
imp 12405 89
* 1 12402
+ 12407 127
= 17 12408
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
imp 12406 12413
imp 12414 89
imp 12415 89
imp 12398 12416
imp 12417 89
imp 12418 89
imp 387 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 391 1268
all 12428
all 12429
imp 12430 429
imp 12431 89
imp 12432 89
imp 387 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 441
spec 443 127 3062
spec 12442 1 12443
mp 12348 12444 3062
subst 706 1 51 12445 3272
spec 53 5 3062
subst 6730 51 1 12446 12447
subst 7779 59 5 12448 7784
imp 1033 1268
all 12450
all 12451
imp 12452 2588
imp 12453 89
imp 12454 89
imp 387 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
all 12461
imp 12462 89
+ 17 0
= 1 9054
add0 17
law 12466
refl 12464
law 12468
subst 12465 12464 17 12467 12469
subst 12463 17 12464 12470 3062
subst 12427 5 59 12449 12471
intro 12472
gen 12473
mp 12389 12390 12474
imp 1905 2110
all 12476
all 12477
imp 12478 1925
imp 12479 89
imp 12480 89
imp 387 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
= 5 10350
imp 12490 89
imp 6431 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12489 12496
imp 478 2358
all 12498
all 12499
imp 12500 515
imp 12501 89
imp 12502 89
imp 387 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
= 5 10343
imp 12512 89
imp 3578 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12511 12518
all 12519
spec 588 142 3062
spec 12520 5 12521
spec 12497 1 12522
mp 4544 12523 3062
+ 1167 1901
= 184 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 2110
all 12530
all 12531
* 392 142
s 12533
+ 12534 1
+ 479 256
s 12536
* 12537 5
s 12538
= 12535 12539
imp 12540 89
all 12541
imp 12542 89
* 1 12539
+ 12544 12533
= 17 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12543 12550
imp 12551 89
imp 12552 89
imp 12532 12553
imp 12554 89
imp 12555 89
imp 387 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
+ 2094 3397
= 184 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 2358
all 12570
all 12571
s 12294
* 12573 5
s 12574
= 416 12575
imp 12576 89
all 12577
imp 12578 89
* 1 12575
+ 12580 127
= 17 12581
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 12579 12586
imp 12587 89
imp 12588 89
imp 12572 12589
imp 12590 89
imp 12591 89
imp 387 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
* 793 255
* 1580 392
= 12602 1
* 127 4545
* 142 393
= 12605 1582
subst 1480 5 4545 3062 4566
refl 12604
law 12608
subst 12606 4545 5 12607 12609
* 1 1217
= 1 12605
= 12605 1
* 578 255
spec 8459 255 8461
= 12602 10350
refl 12601
law 12617
subst 12616 793 578 8466 12618
= 1 12602
spec 8472 255 8473
subst 12620 12601 12604 12621 12618
subst 12613 12601 12614 12619 12622
subst 12613 12614 12611 12615 12623
subst 12612 12604 12611 12624 12609
subst 12603 12614 12611 12615 12619
subst 12603 12611 12604 12625 12626
subst 12603 12604 163 12610 12627
imp 1033 2358
all 12629
all 12630
* 11960 1167
s 12632
+ 12633 1
= 12634 1982
imp 12635 89
all 12636
imp 12637 89
+ 1987 12632
= 17 12639
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 12638 12644
imp 12645 89
imp 12646 89
imp 12631 12647
imp 12648 89
imp 12649 89
imp 387 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
s 148
+ 142 183
+ 255 127
s 12661
= 12662 1
+ 51 11004
+ 255 276
= 1 12665
= 12665 1
+ 51 17
+ 142 12668
+ 51 127
+ 255 12670
= 12671 1
+ 51 148
+ 51 12661
= 12674 445
spec 10454 17 10455
refl 12673
law 12677
subst 12675 148 11004 12676 12678
+ 255 445
+ 51 2187
= 12680 12681
spec 10697 51 10698
spec 12682 17 12683
subst 12672 12673 12664 12679 12684
= 12665 2187
= 276 1
+ 17 51
spec 10741 51 10742
+ 127 51
= 1 12690
= 12690 1
s 12464
s 9054
= 12694 208
refl 12693
law 12696
subst 12695 12464 17 12467 12697
addS 17 0
law 12699
subst 12692 12693 183 12698 12700
refl 12688
law 12702
subst 12691 12688 183 12701 12703
subst 12687 12688 12668 12689 12704
refl 12660
law 12706
subst 12686 183 12668 12705 12707
subst 12667 12669 12664 12685 12708
subst 12666 12660 12664 12709 12707
+ 11004 51
+ 127 255
+ 12712 51
= 12713 1
+ 51 142
+ 17 12715
+ 127 445
+ 51 128
= 12717 12718
+ 142 8
+ 5 143
= 12720 12721
all 12722
spec 34 17 3062
spec 12723 51 12724
spec 12719 142 12725
+ 142 51
+ 17 12727
+ 255 51
+ 127 12729
= 12730 128
spec 10454 51 10455
refl 12728
law 12733
subst 12731 12727 12715 12732 12734
+ 12712 1
+ 127 2187
= 12736 12737
= 11206 12720
all 12739
spec 23 17 3062
spec 12740 142 12741
spec 12738 51 12742
subst 12714 12728 12716 12735 12743
subst 12714 12716 12664 12726 12744
s 11004
= 1 12713
+ 11004 0
s 12748
+ 12712 0
s 12750
= 12751 208
add0 11004
law 12753
refl 12749
law 12755
subst 12752 12748 11004 12754 12756
addS 11004 0
law 12758
subst 12714 12749 12746 12757 12759
refl 12711
law 12761
subst 12747 12711 12746 12760 12762
= 12662 208
refl 12659
law 12765
subst 12764 148 11004 12676 12766
subst 12663 12746 12711 12763 12767
subst 12663 12711 12664 12745 12768
subst 12663 12664 12660 12710 12769
+ 1167 479
= 184 12771
imp 12772 89
all 12773
imp 12774 89
imp 12775 2110
all 12776
all 12777
+ 479 255
s 12779
* 12780 5
s 12781
= 11935 12782
imp 12783 89
all 12784
imp 12785 89
* 1 12782
+ 12787 11366
= 17 12788
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 12786 12793
imp 12794 89
imp 12795 89
imp 12778 12796
imp 12797 89
imp 12798 89
imp 387 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
+ 2094 531
= 184 12808
imp 12809 89
all 12810
imp 12811 89
imp 12812 2358
all 12813
all 12814
s 1283
* 12816 5
s 12817
= 416 12818
imp 12819 89
all 12820
imp 12821 89
* 1 12818
+ 12823 127
= 17 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 12822 12829
imp 12830 89
imp 12831 89
imp 12815 12832
imp 12833 89
imp 12834 89
imp 387 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
s 12808
= 184 12844
imp 12845 89
all 12846
imp 12847 89
imp 12848 2358
all 12849
all 12850
s 10821
+ 12852 1
s 12816
* 12854 5
s 12855
= 12853 12856
imp 12857 89
all 12858
imp 12859 89
* 1 12856
+ 12861 10821
= 17 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12860 12867
imp 12868 89
imp 12869 89
imp 12851 12870
imp 12871 89
imp 12872 89
imp 387 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12843 12881
imp 478 2881
all 12883
all 12884
= 6316 501
imp 12886 89
all 12887
imp 12888 89
+ 506 6314
= 17 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12889 12895
imp 12896 89
imp 12897 89
imp 12885 12898
imp 12899 89
imp 12900 89
imp 387 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 5965 12909
all 12910
spec 1246 255 3062
spec 12911 148 12912
spec 12882 793 12913
= 12071 12818
imp 12915 89
all 12916
imp 12917 89
+ 12823 10313
= 17 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12918 12924
imp 12925 89
imp 12926 89
imp 12815 12927
imp 12928 89
imp 12929 89
imp 387 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 6431 12938
spec 12939 1 3062
mp 2124 12940 3062
mp 12807 12914 12941
subst 12658 12659 12660 12770 12942
subst 12600 12601 163 12628 12943
intro 12944
mp 4546 3062 3062
intro 12946
intro 12947
mp 4548 3062 12948
intro 12949
dne 12950
mp 4546 12945 12951
intro 12952
mp 2124 3062 3062
intro 12954
intro 12955
mp 4548 3062 12956
intro 12957
dne 12958
mp 2124 12953 12959
intro 12960
mp 4549 12961 3062
mp 12564 3062 12962
intro 12963
gen 12964
mp 4551 12524 12965
intro 12966
dne 12967
intro 12968
gen 12969
intro 12970
gen 12971
mp 12334 12475 12972
intro 12973
gen 12974
gen 12975
gen 12976
mp 1329 12293 12977
intro 12978
imp 526 89
all 12980
imp 12981 89
imp 1250 12982
all 12983
imp 440 89
all 12985
imp 12986 89
ind 1250
spec 12985 51 3062
mp 847 12989 11903
intro 12990
mp 12987 12988 12991
imp 1936 89
all 12993
imp 12994 89
spec 12993 2221 3062
s 8036
+ 12997 1
= 12998 1911
imp 12999 89
all 13000
imp 13001 89
+ 1916 8036
= 17 13003
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 13002 13008
imp 13009 89
imp 13010 89
imp 1908 13011
imp 13012 89
imp 13013 89
imp 387 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 577 13022
= 7659 501
imp 13024 89
all 13025
imp 13026 89
+ 506 7657
= 17 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 13027 13033
imp 13034 89
imp 13035 89
imp 4533 13036
imp 13037 89
imp 13038 89
imp 387 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 1282 13047
all 13048
spec 1246 17 3062
spec 13049 5 13050
spec 13023 1 13051
mp 1216 13052 3062
mp 1243 12996 13053
intro 13054
mp 12995 3062 13055
intro 13056
gen 13057
mp 1249 3062 13058
intro 13059
dne 13060
intro 13061
gen 13062
mp 12984 12992 13063
gen 13064
mp 1252 12979 13065
intro 13066
s 8147
+ 13068 1
= 13069 6061
imp 13070 89
all 13071
imp 13072 89
+ 6066 8147
= 17 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 13073 13079
imp 13080 89
imp 13081 89
imp 7446 13082
imp 13083 89
imp 13084 89
imp 387 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
= 7 926
imp 13094 89
all 13095
imp 13096 89
* 1 926
+ 13098 5
= 392 13099
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 13097 13104
imp 13105 89
imp 13106 322
imp 6053 13107
all 13108
all 13109
imp 13110 89
imp 13081 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 1048 322
imp 6098 13119
all 13120
all 13121
imp 13122 89
imp 7488 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
= 1167 1136
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
imp 1134 13136
imp 13137 89
imp 13138 322
imp 1128 13139
all 13140
all 13141
imp 13142 89
imp 1124 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
all 13151
all 13152
spec 1159 5 3062
spec 13153 1 13154
spec 1157 276 13155
spec 13131 1812 13156
* 392 531
s 13158
+ 13159 1
= 13160 6107
imp 13161 89
all 13162
imp 13163 89
+ 6112 13158
= 17 13165
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
imp 13164 13170
imp 13171 89
imp 13172 89
imp 7476 13173
imp 13174 89
imp 13175 89
imp 387 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 6157 2358
all 13185
all 13186
* 479 1167
s 13188
+ 13189 1
= 13190 6163
imp 13191 89
all 13192
imp 13193 89
+ 6168 13188
= 17 13195
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
imp 13194 13200
imp 13201 89
imp 13202 89
imp 13187 13203
imp 13204 89
imp 13205 89
imp 387 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
= 127 380
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 378 13219
imp 13220 89
= 255 315
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 313 13226
imp 13227 89
= 255 2102
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 2101 13233
imp 13234 89
imp 13228 13235
imp 6098 13236
all 13237
all 13238
= 127 13165
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13164 13244
imp 13245 89
imp 13246 89
imp 13239 13247
imp 13248 89
imp 13249 89
imp 13221 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
spec 13212 5 3062
spec 13253 1 3062
* 51 127
s 13258
= 372 13259
imp 13260 89
all 13261
imp 13262 89
* 1 13259
+ 13264 51
= 142 13265
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13263 13270
imp 13271 89
= 445 474
imp 13273 89
all 13274
imp 13275 89
= 445 1901
imp 13277 89
all 13278
imp 13279 89
* 51 142
s 13281
= 7 13282
imp 13283 89
all 13284
imp 13285 89
* 1 13282
+ 13287 5
= 255 13288
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
imp 13286 13293
imp 13294 89
* 51 17
s 13296
= 7 13297
imp 13298 89
all 13299
imp 13300 89
* 1 13297
+ 13302 5
= 127 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13301 13308
imp 13309 89
imp 13295 13310
imp 13280 13311
spec 13109 0 3062
spec 13312 51 13313
spec 449 255 3062
mp 13276 13314 13315
mp 13272 13316 3062
mp 387 3062 13317
= 5 479
imp 13319 89
* 396 255
s 13321
= 1255 13322
imp 13323 89
all 13324
imp 13325 89
* 1 13322
+ 13327 1253
= 392 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 13326 13333
imp 13334 89
+ 396 1
= 13336 3397
imp 13337 89
all 13338
imp 13339 89
+ 7212 1
= 13341 3018
imp 13342 89
all 13343
imp 13344 89
* 7212 392
s 13346
= 7 13347
imp 13348 89
all 13349
imp 13350 89
* 1 13347
+ 13352 5
= 479 13353
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 13351 13358
imp 13359 89
* 7212 142
s 13361
= 7 13362
imp 13363 89
all 13364
imp 13365 89
* 1 13362
+ 13367 5
= 255 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13366 13373
imp 13374 89
imp 13360 13375
imp 13345 13376
imp 1143 13106
imp 6157 13378
all 13379
spec 13380 6 3062
spec 13377 10714 13381
= 13341 6
imp 13383 89
all 13384
imp 13385 89
imp 3305 13386
spec 190 6 3062
spec 13387 479 13388
mp 1333 13389 3062
mp 13340 13382 13390
* 276 392
s 13392
= 7 13393
imp 13394 89
all 13395
imp 13396 89
* 1 13393
+ 13398 5
= 479 13399
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
imp 13397 13404
imp 13405 89
= 2097 13347
imp 13407 89
all 13408
imp 13409 89
+ 13352 2095
= 479 13411
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 13410 13416
imp 13417 89
imp 13406 13418
imp 9377 13419
* 396 479
s 13421
= 2345 13422
imp 13423 89
all 13424
imp 13425 89
* 1 13422
+ 13427 2343
= 531 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13426 13433
imp 13434 89
imp 1143 13435
imp 3496 13436
all 13437
spec 13438 5 3062
spec 13420 1 13439
mp 1333 13440 3062
all 13380
imp 6216 1177
all 13443
all 13444
= 416 3018
imp 13446 89
all 13447
imp 13448 89
imp 363 13406
imp 13449 13450
imp 13445 13451
s 2865
= 184 13453
imp 13454 89
all 13455
imp 13456 89
* 183 1167
s 13458
= 7 13459
imp 13460 89
all 13461
imp 13462 89
* 1 13459
+ 13464 5
= 2094 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13463 13470
imp 13471 89
imp 13472 1143
imp 13457 13473
all 13474
all 13475
imp 13106 1143
imp 6157 13477
imp 13476 13478
all 13479
* 183 2094
s 13481
= 7 13482
imp 13483 89
all 13484
imp 13485 89
* 1 13482
+ 13487 5
= 2342 13488
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 13486 13493
imp 13494 89
imp 13495 1176
imp 1033 13496
all 13497
all 13498
imp 1048 1176
imp 1184 13500
imp 13499 13501
all 13502
all 13503
* 183 2342
s 13505
= 7 13506
imp 13507 89
all 13508
imp 13509 89
* 1 13506
+ 13511 5
= 2865 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13510 13517
imp 13518 89
= 2094 1041
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 1039 13524
imp 13525 89
imp 13519 13526
imp 1033 13527
all 13528
all 13529
= 531 1089
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 1087 13535
imp 13536 89
imp 13537 13472
imp 1184 13538
imp 13530 13539
all 13540
all 13541
all 13542
* 183 2865
s 13544
= 7 13545
imp 13546 89
all 13547
imp 13548 89
* 1 13545
+ 13550 5
= 4037 13551
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 13549 13556
imp 13557 89
imp 13558 1048
imp 1033 13559
all 13560
all 13561
imp 1191 13495
imp 1184 13563
imp 13562 13564
all 13565
all 13566
all 13567
all 13568
= 4264 1169
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
imp 1166 13574
imp 13575 89
imp 13576 1048
imp 1033 13577
all 13578
all 13579
= 2865 1041
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
imp 1039 13585
imp 13586 89
imp 1191 13587
imp 1184 13588
imp 13580 13589
all 13590
all 13591
all 13592
all 13593
all 13594
spec 1200 255 3062
spec 13595 142 13596
spec 13569 127 13597
spec 13543 17 13598
spec 13504 1901 13599
spec 13480 5 13600
spec 13452 1 13601
mp 13442 13602 3062
mp 6053 13603 3062
mp 322 13604 3062
mp 13106 13441 13605
mp 13335 13391 13606
intro 13607
= 25 531
imp 13609 89
all 13610
imp 13611 89
imp 1693 3305
imp 136 13613
spec 225 5 3062
spec 13614 479 13615
= 416 6
imp 13617 89
all 13618
imp 13619 89
imp 13620 136
spec 621 5 3062
spec 13621 479 13622
mp 6053 13623 3062
mp 13612 13616 13624
mp 13320 13625 3062
mp 1333 13608 13626
mp 1267 3062 13627
intro 13628
* 17 2094
s 13630
+ 13631 1
s 6
* 13633 142
s 13634
= 13632 13635
imp 13636 89
all 13637
imp 13638 89
* 1 13635
+ 13640 13630
= 255 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13639 13646
imp 13647 89
subst 1480 5 479 3062 4566
* 6220 142
s 13650
= 2097 13651
imp 13652 89
all 13653
imp 13654 89
* 1 13651
+ 13656 2095
= 255 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 13655 13662
imp 13663 89
* 3397 127
s 13665
= 7 13666
imp 13667 89
all 13668
imp 13669 89
* 1 13666
+ 13671 5
= 142 13672
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 13670 13677
imp 13678 89
= 6207 13666
imp 13680 89
all 13681
imp 13682 89
+ 13671 479
= 142 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13683 13689
imp 13690 89
* 3018 142
s 13692
= 3398 13693
imp 13694 89
all 13695
imp 13696 89
* 1 13693
+ 13698 531
= 255 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13697 13704
imp 13705 89
= 7 13693
imp 13707 89
all 13708
imp 13709 89
+ 13698 5
= 255 13711
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 13710 13716
imp 13717 89
imp 13718 9681
imp 13706 13719
* 5090 255
s 13721
= 184 13722
imp 13723 89
all 13724
imp 13725 89
* 1 13722
+ 13727 17
= 392 13728
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 13726 13733
imp 13734 89
= 7 13722
imp 13736 89
all 13737
imp 13738 89
+ 13727 5
= 392 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13739 13745
imp 13746 89
imp 13747 119
imp 13735 13748
all 13749
= 184 13393
imp 13751 89
all 13752
imp 13753 89
+ 13398 17
= 479 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13754 13760
imp 13761 89
imp 13406 119
imp 13762 13763
all 13764
all 13765
= 531 344
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 342 13771
imp 13772 89
= 531 356
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 355 13778
imp 13779 89
imp 13780 119
imp 13773 13781
all 13782
all 13783
all 13784
spec 369 127 3062
spec 13785 17 13786
spec 13766 479 13787
spec 13750 392 13788
spec 13720 1 13789
* 3397 255
s 13791
= 6207 13792
imp 13793 89
all 13794
imp 13795 89
* 1 13792
+ 13797 479
= 392 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13796 13803
imp 13804 89
= 3398 3397
imp 13806 89
all 13807
imp 13808 89
= 3019 3018
imp 13810 89
all 13811
imp 13812 89
* 3018 392
s 13814
= 7 13815
imp 13816 89
all 13817
imp 13818 89
* 1 13815
+ 13820 5
= 479 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13819 13826
imp 13827 89
imp 13828 13718
imp 13813 13829
spec 13380 479 3062
spec 13830 392 13831
spec 107 1901 3062
mp 13809 13832 13833
mp 13805 13834 3062
mp 13691 13790 13835
= 184 966
imp 13837 89
all 13838
imp 13839 89
* 1 966
+ 13841 17
= 255 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13840 13847
imp 13848 89
subst 13849 5 479 3062 3062
mp 13679 13836 13850
subst 13664 392 1 13851 3062
subst 13648 479 5 13649 13852
mp 1267 3062 13853
intro 13854
mp 13320 13629 13855
intro 13856
dne 13857
intro 13858
intro 13859
gen 13860
gen 13861
mp 7446 3062 13862
mp 13081 13863 3062
intro 13864
mp 13084 13318 13865
intro 13866
mp 13087 13257 13867
intro 13868
mp 13255 13256 13869
intro 13870
intro 13871
mp 13110 3062 3062
intro 13873
intro 13874
mp 13112 3062 13875
intro 13876
dne 13877
mp 13110 13872 13878
intro 13879
mp 13081 3062 3062
intro 13881
intro 13882
mp 13112 3062 13883
intro 13884
dne 13885
mp 13081 13880 13886
intro 13887
mp 13113 13888 3062
mp 13214 3062 13889
intro 13890
gen 13891
mp 13115 3062 13892
intro 13893
dne 13894
mp 13184 3062 13895
intro 13896
gen 13897
mp 13118 13157 13898
intro 13899
dne 13900
intro 13901
mp 1124 3062 3062
intro 13903
intro 13904
mp 1206 3062 13905
intro 13906
dne 13907
mp 1124 13902 13908
intro 13909
mp 1204 3062 3062
intro 13911
intro 13912
mp 1206 3062 13913
intro 13914
dne 13915
mp 1204 13910 13916
intro 13917
mp 1207 3062 3062
intro 13919
intro 13920
mp 1209 3062 13921
intro 13922
dne 13923
mp 1207 13918 13924
intro 13925
mp 387 3062 3062
intro 13927
intro 13928
mp 1209 3062 13929
intro 13930
dne 13931
mp 387 13926 13932
intro 13933
mp 1210 13934 3062
mp 13093 3062 13935
intro 13936
gen 13937
mp 1212 3062 13938
intro 13939
dne 13940
mp 7594 3062 13941
intro 13942
gen 13943
mp 1215 3062 13944
intro 13945
dne 13946
intro 13947
gen 13948
gen 13949
gen 13950
mp 1247 13067 13951
intro 13952
* 276 479
s 13954
= 7 13955
imp 13956 89
all 13957
imp 13958 89
* 1 13955
+ 13960 5
= 531 13961
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 13959 13966
imp 13967 89
imp 13968 89
all 13969
imp 1176 89
all 13971
imp 13972 89
= 2094 315
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 313 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
all 13983
spec 472 392 3062
spec 13984 255 13985
spec 13973 5 13986
= 184 13955
imp 13988 89
all 13989
imp 13990 89
+ 13960 17
= 531 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
imp 13991 13997
imp 13998 89
* 253 531
s 14000
= 7 14001
imp 14002 89
all 14003
imp 14004 89
* 1 14001
+ 14006 5
= 1167 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14005 14012
imp 14013 89
= 184 929
imp 14015 89
all 14016
imp 14017 89
* 1 929
+ 14019 17
= 392 14020
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 14018 14025
imp 14026 89
= 7 929
imp 14028 89
all 14029
imp 14030 89
+ 14019 5
= 392 14032
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 14031 14037
imp 14038 89
* 253 392
s 14040
= 184 14041
imp 14042 89
all 14043
imp 14044 89
* 1 14041
+ 14046 17
= 479 14047
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 14045 14052
imp 14053 89
= 7 14041
imp 14055 89
all 14056
imp 14057 89
+ 14046 5
= 479 14059
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 14058 14064
imp 14065 89
imp 14066 119
imp 14054 14067
* 256 479
s 14069
= 184 14070
imp 14071 89
all 14072
imp 14073 89
* 1 14070
+ 14075 17
= 531 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14074 14081
imp 14082 89
= 7 14070
imp 14084 89
all 14085
imp 14086 89
+ 14075 5
= 531 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14087 14093
imp 14094 89
imp 14095 119
imp 14083 14096
all 14097
* 276 531
s 14099
= 184 14100
imp 14101 89
all 14102
imp 14103 89
* 1 14100
+ 14105 17
= 1167 14106
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14104 14111
imp 14112 89
= 7 14100
imp 14114 89
all 14115
imp 14116 89
+ 14105 5
= 1167 14118
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
imp 14117 14123
imp 14124 89
imp 14125 119
imp 14113 14126
all 14127
all 14128
= 2094 344
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 342 14134
imp 14135 89
= 2094 356
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 355 14141
imp 14142 89
imp 14143 119
imp 14136 14144
all 14145
all 14146
all 14147
spec 369 255 3062
spec 14148 142 14149
spec 14129 17 14150
spec 14098 1 14151
spec 14068 5 14152
= 416 142
imp 14154 89
all 14155
imp 14156 89
= 254 255
imp 14158 89
all 14159
imp 14160 89
imp 14014 14066
imp 14161 14162
imp 1128 13473
all 14164
spec 14165 17 3062
spec 14163 1 14166
mp 14157 14167 3062
mp 13968 14168 3062
mp 14039 14153 14169
mp 14027 14170 3062
subst 14014 1 5 14171 3062
mp 13999 3062 14172
intro 14173
gen 14174
mp 13970 13987 14175
intro 14176
dne 14177
intro 14178
intro 14179
intro 14180
gen 14181
gen 14182
gen 14183
gen 14184
gen 14185
gen 14186
gen 14187
mp 1201 13953 14188
intro 14189
imp 913 634
imp 756 14191
all 14192
+ 255 17
+ 14194 1
= 14195 5
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 14193 14200
imp 14201 89
imp 14202 89
imp 756 14203
imp 14204 89
imp 14205 89
all 14206
+ 392 127
+ 14208 1
= 14209 5
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 875 14214
imp 14215 89
imp 14216 89
imp 756 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
spec 885 128 3062
spec 14222 5 14223
imp 1176 322
imp 530 14225
all 14226
all 14227
imp 14228 89
imp 601 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 1143 1096
imp 1128 14238
all 14239
all 14240
imp 14241 89
all 14242
imp 3396 634
imp 756 14244
all 14245
imp 1176 1096
imp 530 14247
all 14248
all 14249
imp 14250 89
all 14251
imp 14252 89
imp 9555 14253
imp 14246 14254
imp 756 14255
imp 13472 1096
imp 1033 14257
all 14258
all 14259
imp 14260 89
all 14261
imp 14262 89
imp 5159 14263
imp 875 14264
imp 756 14265
all 14266
= 4031 5
imp 14268 89
all 14269
imp 14270 89
= 2342 1041
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
imp 1039 14276
imp 14277 89
imp 14278 1096
imp 1033 14279
all 14280
all 14281
imp 14282 89
all 14283
imp 14284 89
imp 14271 14285
imp 875 14286
imp 756 14287
all 14288
all 14289
spec 1109 142 3062
spec 14290 127 14291
spec 14267 17 14292
spec 14256 1 14293
mp 756 14294 3062
mp 14193 14295 3062
= 2187 14194
imp 14297 89
all 14298
imp 14299 89
= 2334 14208
imp 14301 89
all 14302
imp 14303 89
imp 14213 9555
imp 14304 14305
imp 123 5159
imp 5123 14307
all 14308
spec 140 142 3062
spec 14309 11085 14310
spec 14306 1 14311
= 11085 11085
spec 14298 5 3062
refl 11085
law 14315
mp 14313 14314 14316
intro 14317
mp 14300 14312 14318
mp 14199 14319 3062
mp 5018 14296 14320
imp 13472 322
imp 1333 14322
all 14323
all 14324
imp 14325 89
imp 2021 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
* 256 127
s 14335
= 254 14336
imp 14337 89
all 14338
imp 14339 89
* 1 14336
+ 14341 142
= 5 14342
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
imp 14340 14347
imp 14348 89
= 142 13099
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 13097 14354
imp 14355 89
= 127 13099
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 13097 14361
imp 14362 89
imp 14356 14363
imp 530 14364
all 14365
all 14366
imp 14367 89
imp 14349 14368
imp 14369 89
imp 14370 89
all 14371
imp 3396 638
imp 756 14373
all 14374
imp 3013 659
imp 756 14376
all 14377
* 474 142
s 14379
= 184 14380
imp 14381 89
all 14382
imp 14383 89
* 1 14380
+ 14385 17
= 5 14386
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 14384 14391
imp 14392 89
= 255 1041
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 1039 14398
imp 14399 89
imp 14400 1055
imp 1333 14401
all 14402
all 14403
imp 14404 89
imp 14393 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 872 14410
imp 14378 14411
imp 1019 14412
imp 872 917
imp 756 14414
all 14415
= 5 14020
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 14018 14421
imp 14422 89
= 392 1136
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 1134 14428
imp 14429 89
= 127 1136
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 1134 14435
imp 14436 89
imp 14430 14437
imp 1033 14438
all 14439
all 14440
imp 14441 89
imp 14423 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 913 14447
imp 14416 14448
imp 909 14449
all 14450
spec 1071 1 3062
spec 1070 5 14452
spec 14451 127 14453
spec 14413 17 14454
mp 852 14455 3062
mp 14375 14456 3062
= 14209 17
imp 14458 89
all 14459
imp 14460 89
= 128 14208
imp 14462 89
all 14463
imp 14464 89
+ 479 142
= 143 14466
imp 14467 89
all 14468
imp 14469 89
+ 14466 1
= 14471 5
imp 14472 89
all 14473
imp 14474 89
imp 14475 1081
imp 14470 14476
imp 123 5018
imp 5287 14478
all 14479
spec 140 17 3062
spec 14480 14194 14481
spec 14477 5 14482
+ 17 255
= 14484 14194
spec 14463 255 3062
spec 10741 255 10742
mp 14485 14486 14487
intro 14488
mp 14465 14483 14489
mp 14461 14490 3062
mp 132 14457 14491
imp 13495 322
imp 2136 14493
all 14494
all 14495
imp 14496 89
imp 3478 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
spec 14503 1 3062
imp 1176 14363
imp 530 14507
all 14508
all 14509
imp 14510 89
imp 14349 14511
imp 14512 89
spec 14329 17 3062
mp 14349 3062 3062
= 255 13399
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 13397 14520
imp 14521 89
= 142 13399
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 13397 14527
imp 14528 89
imp 14522 14529
imp 9351 14530
= 255 1136
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
imp 1134 14536
imp 14537 89
imp 14430 14538
imp 2136 14539
all 14540
spec 14541 5 3062
spec 14531 1 14542
mp 530 14543 3062
* 276 1167
s 14545
= 7 14546
imp 14547 89
all 14548
imp 14549 89
* 1 14546
+ 14551 5
= 2094 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14550 14557
imp 14558 89
imp 14559 14522
imp 9351 14560
imp 13495 14430
imp 2136 14562
all 14563
spec 14564 5 3062
spec 14561 1 14565
mp 530 14566 3062
mp 1176 14567 3062
mp 14356 14544 14568
intro 14569
intro 14570
gen 14571
gen 14572
mp 14510 14515 14573
intro 14574
mp 14513 14514 14575
intro 14576
mp 14331 14506 14577
intro 14578
intro 14579
mp 14367 3062 3062
intro 14581
intro 14582
mp 14369 3062 14583
intro 14584
dne 14585
mp 14367 14580 14586
intro 14587
intro 14515
intro 14589
mp 14369 3062 14590
intro 14591
dne 14592
mp 14349 14588 14593
intro 14594
mp 14370 14595 3062
mp 14505 3062 14596
intro 14597
gen 14598
mp 14372 14492 14599
intro 14600
dne 14601
mp 14334 3062 14602
intro 14603
gen 14604
mp 14243 14321 14605
intro 14606
dne 14607
intro 14608
mp 14199 3062 3062
intro 14610
intro 14611
mp 14201 3062 14612
intro 14613
dne 14614
mp 14199 14609 14615
intro 14616
mp 14193 3062 3062
intro 14618
intro 14619
mp 14201 3062 14620
intro 14621
dne 14622
mp 14193 14617 14623
intro 14624
mp 14202 3062 3062
intro 14626
intro 14627
mp 14204 3062 14628
intro 14629
dne 14630
mp 14202 14625 14631
intro 14632
mp 14204 3062 3873
intro 14634
dne 14635
mp 756 14633 14636
intro 14637
mp 14205 14638 3062
mp 14237 3062 14639
intro 14640
gen 14641
mp 14207 14224 14642
intro 14643
dne 14644
gen 14645
gen 14646
gen 14647
gen 14648
mp 1160 14190 14649
intro 14650
imp 1143 14363
imp 1735 14652
all 14653
all 14654
imp 14655 89
all 14656
imp 14657 89
imp 872 14658
all 14659
spec 14659 5 3062
mp 8541 14661 8563
intro 14662
= 184 253
imp 14664 89
all 14665
imp 14666 89
imp 14667 14652
all 14668
all 14669
imp 14670 89
all 14671
imp 14672 89
imp 964 14673
imp 14659 14674
all 14675
= 2 17
imp 14677 89
all 14678
imp 14679 89
imp 391 1097
all 14681
all 14682
imp 14683 89
all 14684
imp 14685 89
imp 14680 14686
ind 14659
= 0 315
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
imp 313 14693
imp 14694 89
imp 13106 14695
imp 391 14696
all 14697
all 14698
spec 14684 0 3062
= 184 17
imp 14701 89
all 14702
imp 14703 89
spec 196 5 3062
= 416 0
imp 14706 89
all 14707
imp 14708 89
imp 112 3305
imp 14709 14710
= 254 17
imp 14712 89
all 14713
imp 14714 89
imp 123 9515
imp 14715 14716
all 14717
spec 140 6 3062
spec 14718 0 14719
spec 14711 5 14720
mp 391 14721 3062
spec 112 5 3062
mp 14680 14722 14723
mp 14704 14705 14724
intro 14725
dne 14726
intro 14727
intro 14728
gen 14729
gen 14730
mp 14699 14700 14731
intro 14732
intro 14733
mp 14687 14688 14734
mp 872 3062 3062
imp 1176 1055
imp 7208 14737
all 14738
all 14739
imp 14740 89
all 14741
imp 14742 89
imp 13406 89
all 14744
imp 1143 89
all 14746
imp 14747 89
= 1167 315
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 313 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
all 14758
spec 472 255 3062
spec 14759 142 14760
spec 14748 5 14761
imp 13472 14437
imp 478 14763
all 14764
all 14765
imp 14766 89
all 14767
imp 14768 89
* 253 255
s 14770
= 184 14771
imp 14772 89
all 14773
imp 14774 89
* 1 14771
+ 14776 17
= 5 14777
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
imp 14775 14782
imp 14783 89
imp 14538 14437
imp 1128 14785
all 14786
all 14787
imp 14788 89
imp 14784 14789
imp 14790 89
imp 14791 89
all 14792
imp 3396 1797
imp 756 14794
all 14795
* 256 392
s 14797
= 184 14798
imp 14799 89
all 14800
imp 14801 89
* 1 14798
+ 14803 17
= 5 14804
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 14802 14809
imp 14810 89
= 392 1169
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 1166 14816
imp 14817 89
= 127 1169
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 1166 14823
imp 14824 89
imp 14818 14825
imp 530 14826
all 14827
all 14828
imp 14829 89
imp 14811 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 3396 14835
imp 14796 14836
imp 6849 14837
imp 872 2766
imp 756 14839
all 14840
= 5 13992
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 13991 14846
imp 14847 89
= 479 13465
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
imp 13463 14853
imp 14854 89
= 127 13465
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 13463 14860
imp 14861 89
imp 14855 14862
imp 1033 14863
all 14864
all 14865
imp 14866 89
imp 14848 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
imp 3013 14872
imp 14841 14873
imp 6883 14874
all 14875
= 531 1041
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
imp 1039 14881
imp 14882 89
imp 14883 1055
imp 1033 14884
all 14885
all 14886
imp 14887 89
imp 1029 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 872 14893
imp 1022 14894
imp 1019 14895
all 14896
all 14897
spec 1071 5 3062
spec 14898 127 14899
spec 14876 17 14900
spec 14838 1 14901
mp 909 14902 3062
imp 3017 1797
imp 756 14904
spec 14905 1 3062
mp 756 14906 3062
= 143 392
imp 14908 89
all 14909
imp 14910 89
imp 5018 123
imp 8639 14912
spec 140 1 3062
spec 139 127 14914
spec 14913 255 14915
mp 913 14916 3062
mp 14911 14917 3062
mp 3013 14907 14918
intro 14919
intro 14920
gen 14921
mp 920 14903 14922
= 2857 142
imp 14924 89
all 14925
imp 14926 89
imp 14271 123
imp 13612 14928
spec 139 392 14914
spec 14929 127 14930
* 253 479
s 14932
= 7 14933
imp 14934 89
all 14935
imp 14936 89
* 1 14933
+ 14938 5
= 531 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14937 14944
imp 14945 89
= 8 531
imp 14947 89
all 14948
imp 14949 89
imp 14946 14950
= 8 1167
imp 14952 89
all 14953
imp 14954 89
imp 1176 14955
all 14956
= 8 2094
imp 14958 89
all 14959
imp 14960 89
imp 13980 14961
all 14962
all 14963
spec 1076 392 3062
spec 14964 255 14965
spec 14957 17 14966
spec 14951 1 14967
mp 13406 14968 3062
mp 3017 14931 14969
mp 14927 14970 3062
mp 913 14923 14971
imp 13495 14825
imp 1905 14973
all 14974
all 14975
imp 14976 89
all 14977
imp 14978 89
spec 14977 1 3062
= 5 255
imp 14981 89
= 416 479
imp 14983 89
all 14984
imp 14985 89
= 392 14118
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14117 14991
imp 14992 89
= 142 14118
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14117 14998
imp 14999 89
imp 14993 15000
imp 14986 15001
= 255 13465
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
imp 13463 15007
imp 15008 89
imp 14855 15009
imp 1333 15010
all 15011
spec 15012 5 3062
spec 15002 1 15013
mp 1128 15014 3062
* 276 2094
s 15016
= 7 15017
imp 15018 89
all 15019
imp 15020 89
* 1 15017
+ 15022 5
= 2342 15023
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 15021 15028
imp 15029 89
imp 15030 14993
imp 14986 15031
imp 13519 14855
imp 1333 15033
all 15034
spec 15035 5 3062
spec 15032 1 15036
mp 1128 15037 3062
mp 13472 15038 3062
mp 14538 15015 15039
intro 15040
spec 13614 255 13615
spec 13621 255 13622
mp 478 15043 3062
mp 8644 15042 15044
mp 14982 15045 3062
mp 1128 15041 15046
mp 14437 3062 15047
intro 15048
* 6 531
s 15050
= 184 15051
imp 15052 89
all 15053
imp 15054 89
* 1 15051
+ 15056 17
= 142 15057
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 15055 15062
imp 15063 89
subst 1480 5 255 3062 4566
* 474 1167
s 15066
= 7 15067
imp 15068 89
all 15069
imp 15070 89
* 1 15067
+ 15072 5
= 2094 15073
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 15071 15078
imp 15079 89
* 1901 531
s 15081
= 7 15082
imp 15083 89
all 15084
imp 15085 89
* 1 15082
+ 15087 5
= 142 15088
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
imp 15086 15093
imp 15094 89
= 254 15067
imp 15096 89
all 15097
imp 15098 89
+ 15072 142
= 2094 15100
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 15099 15105
imp 15106 89
* 1901 2094
s 15108
= 2009 15109
imp 15110 89
all 15111
imp 15112 89
* 1 15109
+ 15114 255
= 2342 15115
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 15113 15120
imp 15121 89
= 7 15109
imp 15123 89
all 15124
imp 15125 89
+ 15114 5
= 2342 15127
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 15126 15132
imp 15133 89
imp 15134 5019
imp 15122 15135
* 3397 2342
s 15137
= 184 15138
imp 15139 89
all 15140
imp 15141 89
* 1 15138
+ 15143 17
= 2865 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 15142 15149
imp 15150 89
= 7 15138
imp 15152 89
all 15153
imp 15154 89
+ 15143 5
= 2865 15156
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
imp 15155 15161
imp 15162 89
imp 15163 119
imp 15151 15164
all 15165
* 276 2865
s 15167
= 184 15168
imp 15169 89
all 15170
imp 15171 89
* 1 15168
+ 15173 17
= 4037 15174
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 15172 15179
imp 15180 89
= 7 15168
imp 15182 89
all 15183
imp 15184 89
+ 15173 5
= 4037 15186
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 15185 15191
imp 15192 89
imp 15193 119
imp 15181 15194
all 15195
all 15196
= 4264 344
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 342 15202
imp 15203 89
= 4264 356
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 355 15209
imp 15210 89
imp 15211 119
imp 15204 15212
all 15213
all 15214
all 15215
spec 369 1167 3062
spec 15216 531 15217
spec 15197 255 15218
spec 15166 127 15219
spec 15136 1 15220
mp 15107 15221 3062
mp 15080 15222 3062
subst 15095 127 1 15223 3062
intro 15224
* 6 2094
s 15226
= 184 15227
imp 15228 89
all 15229
imp 15230 89
* 1 15227
+ 15232 17
= 2342 15233
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 15231 15238
imp 15239 89
refl 255
law 15241
subst 2850 255 5 15065 15242
subst 15240 5 255 15243 3062
mp 15080 15225 15244
subst 15064 255 5 15065 15245
mp 14437 3062 15246
intro 15247
mp 14982 15049 15248
intro 15249
dne 15250
intro 15251
intro 15252
gen 15253
gen 15254
mp 14766 14980 15255
intro 15256
intro 15257
mp 14788 3062 3062
intro 15259
intro 15260
mp 14790 3062 15261
intro 15262
dne 15263
mp 14788 15258 15264
intro 15265
mp 14784 3062 3062
intro 15267
intro 15268
mp 14790 3062 15269
intro 15270
dne 15271
mp 14784 15266 15272
intro 15273
mp 14791 15274 3062
mp 14979 3062 15275
intro 15276
gen 15277
mp 14793 14972 15278
intro 15279
dne 15280
mp 14769 3062 15281
intro 15282
gen 15283
mp 14745 14762 15284
intro 15285
dne 15286
mp 14743 3062 15287
intro 15288
gen 15289
mp 14657 14736 15290
intro 15291
dne 15292
intro 15293
= 25 183
imp 15295 89
all 15296
imp 15297 89
imp 201 123
imp 15298 15299
spec 139 208 14914
spec 15300 17 15301
spec 117 1 3062
mp 117 15302 15303
mp 964 15304 3062
mp 872 15294 15305
intro 15306
intro 15307
gen 15308
mp 14676 14735 15309
mp 14660 14663 15310
intro 15311
intro 15312
intro 15313
gen 15314
gen 15315
gen 15316
gen 15317
mp 1110 14651 15318
intro 15319
mp 319 3062 3062
intro 15321
intro 15322
mp 321 3062 15323
intro 15324
dne 15325
+ 5 314
= 15327 142
spec 8637 314 3062
* 5 338
+ 17 15330
= 15331 1
subst 2781 142 315 3062 3676
spec 9174 314 9175
subst 15332 315 142 15333 15334
mp 15328 15329 15335
intro 15336
mp 8639 3062 15337
intro 15338
gen 15339
mp 318 15326 15340
intro 15341
dne 15342
intro 15343
gen 15344
gen 15345
gen 15346
gen 15347
mp 1077 15320 15348
intro 15349
s 9629
* 15351 1
* 14771 17
s 15353
= 15352 15354
imp 15355 89
all 15356
imp 15357 89
imp 1644 15358
all 15359
imp 15360 89
all 15361
imp 219 917
imp 756 15363
all 15364
* 6 392
s 15366
* 15367 1
* 13393 17
s 15369
= 15368 15370
imp 15371 89
all 15372
imp 15373 89
imp 964 15374
all 15375
imp 15376 89
all 15377
imp 15378 89
imp 15365 15379
imp 909 15380
spec 981 17 3062
spec 15381 5 15382
mp 1019 15383 3062
mp 1022 15384 3062
= 416 14771
imp 15386 89
all 15387
imp 15388 89
+ 14776 127
= 5 15390
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 15389 15395
imp 15396 89
imp 1143 14437
imp 1128 15398
all 15399
all 15400
imp 15401 89
imp 15397 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
* 338 5
s 15408
* 337 255
+ 15410 17
* 15409 15411
+ 255 15412
= 15413 344
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 342 15418
imp 15419 89
* 14798 127
s 15421
* 14797 479
+ 15423 142
* 15422 15424
+ 479 15425
= 15426 1041
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 1039 15431
imp 15432 89
imp 1048 15433
imp 1033 15434
all 15435
all 15436
imp 15437 89
imp 15420 15438
imp 15439 89
s 323
* 308 142
+ 15442 5
* 15441 15443
+ 142 15444
spec 15405 15445 3062
= 25 337
imp 15447 89
all 15448
imp 15449 89
imp 136 13620
spec 190 5 3062
spec 15451 308 15452
= 143 337
imp 15454 89
all 15455
imp 15456 89
imp 5018 136
imp 5260 15458
imp 123 1081
imp 2172 15460
all 15461
spec 140 5 3062
spec 15462 127 15463
spec 15459 308 15464
mp 5014 15465 3062
+ 13281 1
= 15467 337
imp 15468 89
all 15469
imp 15470 89
= 143 13281
imp 15472 89
all 15473
imp 15474 89
* 51 255
= 2187 15476
imp 15477 89
all 15478
imp 15479 89
+ 15476 1
= 15481 5
imp 15482 89
all 15483
imp 15484 89
imp 15485 5018
imp 15480 15486
imp 123 9555
imp 5070 15488
all 15489
spec 140 127 3062
spec 15490 13258 15491
spec 15487 308 15492
= 127 13258
spec 11311 13258 11312
= 1 13281
spec 56 127 3062
refl 13258
law 15498
subst 15496 13258 127 15497 15499
mp 15494 15495 15500
mp 15475 15493 15501
= 143 142
imp 15503 89
all 15504
imp 15505 89
= 15481 261
imp 15507 89
all 15508
imp 15509 89
imp 5018 15510
imp 9511 15511
= 445 256
imp 15513 89
all 15514
imp 15515 89
+ 13296 1
= 15517 551
imp 15518 89
all 15519
imp 15520 89
imp 123 15521
imp 15516 15522
all 15523
= 15517 163
imp 15525 89
all 15526
imp 15527 89
imp 123 15528
imp 1019 15529
all 15530
all 15531
spec 172 51 3062
spec 15532 183 15533
spec 15524 127 15534
spec 15512 127 15535
spec 449 17 3062
mp 9507 15536 15537
spec 107 127 3062
mp 15506 15538 15539
mp 15471 15502 15540
mp 15457 15466 15541
mp 15450 15453 15542
mp 342 3062 15543
* 1 15443
+ 15545 142
* 15546 309
+ 15547 5
= 15445 15548
spec 15415 15546 3062
s 996
* 15551 15411
+ 255 15552
* 1 15411
+ 15554 255
* 15555 338
+ 15556 17
= 15553 15557
* 14771 1
s 15559
* 14770 392
+ 15561 5
* 15560 15562
+ 392 15563
* 1 15562
+ 15565 392
* 15566 14771
+ 15567 5
= 15564 15568
all 15569
* 14798 1
s 15571
* 14797 17
+ 15573 5
* 15572 15574
+ 17 15575
* 1 15574
+ 15577 17
* 15578 14798
+ 15579 5
= 15576 15580
all 15581
all 15582
spec 994 308 3062
spec 15583 142 15584
spec 15570 5 15585
spec 15558 1 15586
mp 15549 15550 15587
intro 15588
mp 15417 15544 15589
intro 15590
mp 15420 3062 15591
* 1035 1
= 15593 15425
imp 15594 89
all 15595
imp 15596 89
* 13955 1
= 15598 5
imp 15599 89
all 15600
imp 15601 89
+ 531 5
= 15603 13992
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 13991 15608
imp 15609 89
imp 15602 15610
imp 13999 15611
+ 15561 127
* 15354 15613
= 184 14001
imp 15615 89
all 15616
imp 15617 89
+ 14006 17
= 1167 15619
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
imp 15618 15624
imp 15625 89
* 14001 1
= 15627 5
imp 15628 89
all 15629
imp 15630 89
+ 1167 5
= 15632 15619
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 15618 15637
imp 15638 89
imp 15631 15639
imp 15626 15640
all 15641
= 184 14546
imp 15643 89
all 15644
imp 15645 89
+ 14551 17
= 2094 15647
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
imp 15646 15652
imp 15653 89
* 14546 1
= 15655 5
imp 15656 89
all 15657
imp 15658 89
+ 2094 5
= 15660 15647
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 15646 15665
imp 15666 89
imp 15659 15667
imp 15654 15668
all 15669
all 15670
= 2342 344
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 342 15676
imp 15677 89
+ 2342 5
= 15679 344
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
imp 342 15684
imp 15685 89
imp 1000 15686
imp 15678 15687
all 15688
all 15689
all 15690
spec 1014 392 3062
spec 15691 255 15692
spec 15671 5 15693
spec 15642 1 15694
spec 15612 15614 15695
mp 1048 15696 3062
= 15593 15422
imp 15698 89
all 15699
imp 15700 89
* 474 479
s 15702
* 15703 142
s 15704
= 15598 15705
imp 15706 89
all 15707
imp 15708 89
* 15705 5
= 15598 15710
imp 15711 89
all 15712
imp 15713 89
imp 15709 15714
= 15627 17
imp 15716 89
all 15717
imp 15718 89
= 15627 69
imp 15720 89
all 15721
imp 15722 89
imp 15719 15723
all 15724
spec 867 15351 3062
spec 15725 15354 15726
spec 15715 15613 15727
* 6 479
s 15729
* 15730 1
= 15731 15705
imp 15732 89
all 15733
imp 15734 89
imp 2762 15735
spec 15736 5 3062
mp 1033 15737 3062
mp 15701 15728 15738
mp 15597 15697 15739
intro 15740
intro 15741
gen 15742
gen 15743
mp 15437 15592 15744
intro 15745
mp 15440 15446 15746
intro 15747
mp 15407 3062 15748
intro 15749
gen 15750
mp 15362 15385 15751
intro 15752
dne 15753
intro 15754
intro 15755
intro 15756
gen 15757
gen 15758
gen 15759
gen 15760
mp 1072 15350 15761
intro 15762
mp 342 3062 3062
intro 15764
intro 15765
mp 350 3062 15766
intro 15767
dne 15768
mp 342 3062 15769
mp 348 3062 3062
intro 15771
intro 15772
mp 350 3062 15773
intro 15774
dne 15775
+ 392 17
= 15777 15390
imp 15778 89
all 15779
imp 15780 89
= 15559 17
imp 15782 89
all 15783
+ 479 127
+ 14803 142
= 15785 15786
imp 15787 89
all 15788
imp 15789 89
* 8 14771
+ 15791 127
= 15777 15792
spec 15788 8 3062
* 18 14798
+ 15795 142
= 10740 15796
* 5 14771
+ 15798 127
refl 392
law 15800
subst 3004 392 15799 3062 15801
* 17 14798
+ 15803 142
+ 15804 1
= 15805 15796
* 14798 5
= 1 15807
refl 15559
law 15809
subst 15808 15559 17 3062 15810
subst 1461 17 15559 15811 4468
+ 15804 15807
= 15813 1
* 1 8122
* 5 8122
+ 817 127
+ 15816 15817
+ 5 15818
+ 4545 15819
+ 15815 15820
+ 1 15821
= 1 15796
= 15796 1
+ 15816 817
+ 5 15825
+ 4545 15826
+ 15815 15827
+ 1 15828
+ 15829 127
* 5 8184
* 17 8184
+ 15832 10324
+ 17 15833
+ 393 15834
+ 15831 15835
+ 5 15836
+ 15837 142
= 15838 1
+ 15828 127
+ 1 15840
+ 15836 142
+ 5 15842
= 15843 8
= 15842 1
+ 15827 127
+ 15815 15846
+ 15835 142
+ 15831 15848
+ 15831 1
= 15849 15850
= 15848 1
+ 15826 127
+ 4545 15853
+ 15834 142
+ 393 15855
+ 393 1
= 15856 15857
= 15855 1
+ 15825 127
+ 5 15860
+ 15833 142
+ 17 15862
= 15863 25
+ 15833 1
+ 10324 1
+ 15832 15866
= 15865 15867
* 392 479
* 127 15869
+ 15870 5
+ 15871 1
+ 15870 8
= 15872 15873
all 15874
spec 23 15816 3062
spec 15875 817 15876
spec 15868 127 15877
refl 15861
law 15879
subst 15864 15860 15818 15878 15880
+ 15834 1
+ 17 15865
= 15882 15883
+ 127 8
= 174 15885
all 15886
spec 23 5 3062
spec 15887 15825 15888
spec 15884 127 15889
subst 15859 15861 15819 15881 15890
refl 15854
law 15892
subst 15858 15853 15819 15891 15893
+ 15835 1
+ 393 15882
= 15895 15896
+ 5971 5
+ 15898 1
+ 5971 8
= 15899 15900
all 15901
spec 23 4545 3062
spec 15902 15826 15903
spec 15897 127 15904
subst 15852 15854 15820 15894 15905
refl 15847
law 15907
subst 15851 15846 15820 15906 15908
+ 15836 1
+ 15831 15895
= 15910 15911
* 17 15869
+ 15913 5
+ 15914 1
+ 15913 8
= 15915 15916
all 15917
spec 23 15815 3062
spec 15918 15827 15919
spec 15912 127 15920
subst 15845 15847 15821 15909 15921
refl 15841
law 15923
subst 15844 15840 15821 15922 15924
+ 15837 1
+ 5 15910
= 15926 15927
spec 23 1 3062
spec 22 15828 15929
spec 15928 127 15930
subst 15839 15841 15822 15925 15931
= 15796 9670
= 15795 1
+ 8122 255
+ 51 15935
* 13 15936
+ 8184 392
+ 51 15938
* 11149 15939
= 15940 1
+ 15815 4545
+ 1 15942
+ 15943 15826
+ 15831 393
+ 5 15945
+ 15946 15834
= 15947 1
+ 15942 15826
+ 1 15949
+ 15945 15834
+ 5 15951
= 15952 8
+ 15945 1
+ 15831 15857
= 15954 15955
spec 15918 4545 15919
spec 15956 15826 15957
refl 15950
law 15959
subst 15953 15949 15828 15958 15960
+ 15946 1
+ 5 15954
= 15962 15963
spec 22 15942 15929
spec 15964 15826 15965
subst 15948 15950 15829 15961 15966
* 1 15936
* 5 15936
+ 15968 15969
* 5 15939
* 17 15939
+ 15971 15972
= 15973 1
+ 15943 15969
+ 15946 15972
= 15976 15962
= 15972 1
* 5 15935
+ 1962 15979
* 17 15938
+ 7889 15981
= 15982 1
+ 5 15979
+ 17 15981
= 15985 25
+ 8184 1
* 17 15987
+ 15832 70
= 15988 15989
* 127 8
+ 163 793
= 15991 15992
all 15993
spec 74 5 3062
spec 15994 8122 15995
spec 15990 255 15996
refl 15984
law 15998
subst 15986 15979 15825 15997 15999
+ 1 15981
= 15982 16001
refl 15980
law 16003
subst 16002 1962 5 12447 16004
subst 15983 15984 15826 16000 16005
* 17 445
+ 7889 70
= 16007 16008
spec 15994 51 15995
spec 16009 15935 16010
subst 15978 15980 15826 16006 16011
refl 15975
law 16013
subst 15977 15969 15826 16012 16014
+ 1 15972
= 15973 16016
= 15971 1
* 1 15935
+ 52 16019
* 5 15938
+ 1962 16021
= 16022 1
+ 1 16019
+ 5 16021
= 16025 8
* 5 15987
+ 15831 59
= 16027 16028
spec 74 1 3062
spec 73 8122 16030
spec 16029 255 16031
refl 16024
law 16033
subst 16026 16019 15942 16032 16034
+ 1 16021
= 16022 16036
refl 16020
law 16038
subst 16037 52 1 4454 16039
subst 16023 16024 15943 16035 16040
* 5 445
+ 1962 59
= 16042 16043
spec 73 51 16030
spec 16044 15935 16045
subst 16018 16020 15943 16041 16046
refl 15970
law 16048
subst 16017 15968 15943 16047 16049
subst 15974 15975 15944 16015 16050
* 11149 1
+ 59 70
= 16052 16053
spec 80 1 3062
spec 79 5 16055
spec 16054 15936 16056
subst 15941 15970 15944 16051 16057
subst 15941 15944 15829 15967 16058
* 13 14771
* 11149 14798
= 16061 16052
= 14798 1
+ 15935 51
+ 15938 51
= 16065 1
+ 51 255
+ 8122 16067
+ 8184 445
+ 51 15987
= 16069 16070
+ 15869 8
+ 15869 1
+ 5 16073
= 16072 16074
all 16075
spec 34 8122 3062
spec 16076 51 16077
spec 16071 255 16078
+ 8122 12729
+ 392 51
+ 8184 16081
= 16082 15987
spec 10812 51 10813
refl 16080
law 16085
subst 16083 12729 16067 16084 16086
+ 15938 1
+ 8184 2334
= 16088 16089
+ 15869 5
+ 16091 1
= 16092 16072
all 16093
spec 23 8122 3062
spec 16094 255 16095
spec 16090 51 16096
subst 16066 16080 16068 16087 16097
subst 16066 16068 15936 16079 16098
s 15935
= 1 16065
+ 15935 0
s 16102
+ 15938 0
s 16104
= 16105 208
add0 15935
law 16107
refl 16103
law 16109
subst 16106 16102 15935 16108 16110
addS 15935 0
law 16112
subst 16066 16103 16100 16111 16113
refl 16064
law 16115
subst 16101 16064 16100 16114 16116
= 14798 208
= 14797 1
* 12715 255
* 16067 392
= 16121 1
+ 255 8122
spec 10812 8122 10813
+ 15476 8122
* 51 392
+ 16126 8184
+ 1 8184
= 16127 16128
spec 56 255 3062
refl 16125
law 16131
subst 16129 15476 255 16130 16132
* 16067 1
+ 55 1549
= 16134 16135
+ 51 5
* 16137 1
+ 55 59
= 16138 16139
all 16140
spec 80 51 3062
spec 16141 142 16142
spec 16136 255 16143
subst 16122 16125 16123 16133 16144
subst 16122 16123 15935 16124 16145
= 14797 10350
= 256 1
= 1 12729
= 12729 1
+ 142 0
s 16151
= 12360 208
add0 142
law 16154
refl 16152
law 16156
subst 16153 16151 142 16155 16157
addS 142 0
law 16159
subst 16150 16152 253 16158 16160
refl 12727
law 16162
subst 16149 12727 253 16161 16163
subst 16148 12727 12715 12732 16164
refl 14770
law 16166
subst 16147 253 12715 16165 16167
subst 16119 16120 15935 16146 16168
refl 14771
law 16170
subst 16118 14770 15935 16169 16171
subst 16063 16100 16064 16117 16172
subst 16063 16064 15936 16099 16173
refl 16060
law 16175
subst 16062 14771 15936 16174 16176
= 15795 14803
refl 15791
law 16179
subst 16178 8 13 11171 16180
subst 15934 16060 15937 16177 16181
subst 15934 15937 15829 16059 16182
refl 15792
law 16184
subst 15933 15791 15829 16183 16185
subst 15824 15830 15822 15932 16186
subst 15823 15792 15822 16187 16185
+ 15819 15943
+ 10324 142
+ 15832 16190
+ 17 16191
+ 16192 15946
= 16193 1
+ 4545 15818
+ 15815 16195
+ 1 16196
+ 5 16197
+ 393 16191
+ 15831 16199
+ 5 16200
+ 17 16201
= 16202 1
+ 5 16196
+ 1 16204
+ 17 16200
+ 5 16206
= 16207 8
= 16206 1
+ 5 16195
+ 15815 16210
+ 17 16199
+ 15831 16212
= 16213 15850
+ 17 15857
+ 393 25
= 16215 16216
+ 5 128
= 15885 16218
all 16219
spec 34 5 3062
spec 16220 4545 16221
spec 16217 15818 16222
refl 16211
law 16224
subst 16214 16210 15820 16223 16225
+ 17 15850
+ 15831 25
= 16227 16228
spec 16220 15815 16221
spec 16229 16195 16230
subst 16209 16211 15821 16226 16231
refl 16205
law 16233
subst 16208 16204 15821 16232 16234
spec 16220 1 16221
spec 32 16196 16236
subst 16203 16205 15822 16235 16237
+ 15818 15943
+ 5 16239
+ 16191 15946
+ 17 16241
= 16242 25
= 16241 1
+ 4545 15817
+ 15815 16245
+ 1 16246
+ 15816 16247
+ 393 16190
+ 15831 16249
+ 5 16250
+ 15832 16251
= 16252 1
+ 15816 16246
+ 1 16254
+ 15832 16250
+ 5 16256
= 16257 8
= 16256 1
+ 15816 16245
+ 15815 16260
+ 15832 16249
+ 15831 16262
= 16263 15850
+ 15832 15857
+ 15832 1
+ 393 16266
= 16265 16267
+ 15870 1
+ 5 16269
= 15873 16270
all 16271
spec 34 15816 3062
spec 16272 4545 16273
spec 16268 15817 16274
refl 16261
law 16276
subst 16264 16260 16195 16275 16277
+ 15832 15850
+ 15831 16266
= 16279 16280
spec 16272 15815 16273
spec 16281 16245 16282
subst 16259 16261 16196 16278 16283
refl 16255
law 16285
subst 16258 16254 16196 16284 16286
+ 15832 8
+ 5 16266
= 16288 16289
spec 16272 1 16273
spec 16290 16246 16291
subst 16253 16255 16197 16287 16292
+ 15817 15943
+ 15816 16294
+ 16190 15946
+ 15832 16296
= 16297 16266
= 16296 1
+ 4545 127
+ 15815 16300
+ 1 16301
+ 817 16302
+ 393 142
+ 15831 16304
+ 5 16305
+ 10324 16306
= 16307 1
+ 817 16301
+ 1 16309
+ 10324 16305
+ 5 16311
= 16312 8
= 16311 1
+ 817 16300
+ 15815 16315
+ 10324 16304
+ 15831 16317
= 16318 15850
+ 10324 15857
+ 393 15866
= 16320 16321
+ 7657 8
+ 7657 1
+ 5 16324
= 16323 16325
all 16326
spec 34 817 3062
spec 16327 4545 16328
spec 16322 127 16329
refl 16316
law 16331
subst 16319 16315 16245 16330 16332
+ 10324 15850
+ 15831 15866
= 16334 16335
spec 16327 15815 16328
spec 16336 16300 16337
subst 16314 16316 16246 16333 16338
refl 16310
law 16340
subst 16313 16309 16246 16339 16341
+ 10324 8
+ 5 15866
= 16343 16344
spec 16327 1 16328
spec 16345 16301 16346
subst 16308 16310 16247 16342 16347
+ 127 15943
+ 817 16349
+ 142 15946
+ 10324 16351
= 16352 15866
= 16351 1
+ 127 15942
+ 1 16355
+ 142 15945
+ 5 16357
= 16358 8
= 16357 1
+ 127 4545
+ 15815 16361
+ 142 393
+ 15831 16363
= 16364 15850
spec 10332 4545 10333
refl 16362
law 16367
subst 16365 16361 16300 16366 16368
+ 142 15850
+ 15831 143
= 16370 16371
+ 255 8
+ 5 2187
= 16373 16374
all 16375
spec 34 127 3062
spec 16376 15815 16377
spec 16372 4545 16378
subst 16360 16362 16301 16369 16379
refl 16356
law 16381
subst 16359 16355 16301 16380 16382
spec 16376 1 16377
spec 12722 15942 16384
subst 16354 16356 16302 16383 16385
refl 16350
law 16387
subst 16353 16349 16302 16386 16388
+ 16190 1
+ 10324 143
= 16390 16391
+ 7657 5
+ 16393 1
= 16394 16323
all 16395
spec 23 817 3062
spec 16396 127 16397
spec 16392 15943 16398
subst 16299 16350 16303 16389 16399
subst 16299 16303 16247 16348 16400
refl 16295
law 16402
subst 16298 16294 16247 16401 16403
+ 16191 1
+ 15832 16390
= 16405 16406
spec 15875 15817 15876
spec 16407 15943 16408
subst 16244 16295 16248 16404 16409
subst 16244 16248 16197 16293 16410
refl 16240
law 16412
subst 16243 16239 16197 16411 16413
+ 16192 1
+ 17 16405
= 16415 16416
spec 15887 15818 15888
spec 16417 15943 16418
subst 16194 16240 16198 16414 16419
subst 16194 16198 15822 16238 16420
+ 15819 15559
+ 16192 15807
= 16423 16415
= 15807 1
* 15936 1
* 15939 5
= 16427 1
* 15935 1
+ 55 16429
* 15938 5
+ 373 16431
= 16432 1
+ 1 16429
+ 5 16431
= 16435 8
= 16431 1
+ 8390 1549
* 8184 5
+ 16439 8198
= 16440 1
+ 15815 1549
+ 15831 8198
= 16443 15850
= 2385 10350
spec 66 255 3062
spec 16445 1 16446
refl 16442
law 16448
subst 16444 1549 4545 16447 16449
= 16440 11461
= 16439 1
* 142 4545
* 255 393
= 16454 1
* 4522 255
* 817 1
* 5 1549
= 16457 16458
spec 85 142 8460
spec 16459 255 16460
* 1582 255
* 1547 392
= 16463 10350
spec 8339 1 8340
refl 16462
law 16466
subst 16464 1582 4522 16465 16467
= 1 16463
* 8198 1
* 392 59
= 16470 16471
all 16472
spec 86 142 3062
spec 16473 1 16474
spec 8375 255 16475
subst 16469 16462 16453 16476 16467
subst 16455 16462 16456 16468 16477
subst 16455 16456 15815 16461 16478
* 255 8198
= 16480 1549
refl 8391
law 16482
subst 16481 1549 4545 16447 16483
* 8184 1
* 255 2385
= 16485 16486
spec 16473 255 16474
spec 16487 1 16488
subst 16452 8391 16453 16484 16489
subst 16452 16453 15815 16479 16490
refl 16438
law 16492
subst 16451 8390 15815 16491 16493
subst 16441 16442 15942 16450 16494
* 15938 1
+ 16485 2385
= 16496 16497
* 16091 1
* 15869 1
+ 16500 59
= 16499 16501
all 16502
spec 80 8122 3062
spec 16503 255 16504
spec 16498 1 16505
subst 16437 16438 15942 16495 16506
refl 16434
law 16508
subst 16436 16429 15942 16507 16509
+ 1 16431
= 16432 16511
refl 16430
law 16513
subst 16512 55 1 11872 16514
subst 16433 16434 15943 16510 16515
* 15939 1
+ 55 16496
= 16517 16518
spec 16141 15935 16142
spec 16519 1 16520
subst 16428 16430 15943 16516 16521
= 15807 64
subst 16523 14771 15936 16174 15810
subst 16425 16426 15943 16522 16524
refl 16422
law 16526
subst 16424 15559 15943 16525 16527
+ 1 15807
= 15813 16529
= 15804 1
= 15804 9670
= 15803 1
= 15803 70
refl 15798
law 16535
subst 16534 14771 15936 16174 16536
subst 16533 15969 15826 16012 16537
refl 15799
law 16539
subst 16532 15798 15826 16538 16540
subst 16531 15853 15819 15891 16541
+ 15799 15559
refl 16543
law 16544
subst 16530 15799 15819 16542 16545
subst 15814 16422 16189 16528 16546
subst 15814 16189 15822 16421 16547
subst 15814 15822 15792 16188 16548
subst 15806 15559 17 15812 16549
subst 15797 15799 392 15802 16550
mp 15793 15794 16551
intro 16552
mp 15790 3062 16553
intro 16554
gen 16555
mp 15784 3062 16556
intro 16557
dne 16558
mp 15781 3062 16559
intro 16560
gen 16561
mp 347 15776 16562
intro 16563
dne 16564
mp 1005 15770 16565
intro 16566
intro 16567
intro 16568
gen 16569
gen 16570
gen 16571
gen 16572
gen 16573
mp 1015 15763 16574
intro 16575
* 1111 1677
+ 127 16577
= 16578 1
* 1 1937
* 127 127
* 17 16581
* 1 16582
+ 17 1817
+ 5 16584
+ 16583 16585
+ 8443 16586
+ 16580 16587
+ 64 16588
* 5 1677
+ 16590 127
* 16591 253
+ 16592 17
= 1 16593
= 16593 1
+ 16583 16584
+ 8443 16596
+ 16580 16597
+ 64 16598
+ 16599 5
* 5 1812
* 142 142
* 127 16602
* 5 16603
+ 127 7831
+ 16604 16605
+ 8343 16606
+ 16601 16607
+ 5784 16608
+ 16609 17
= 16610 1
+ 16598 5
+ 64 16612
+ 16608 17
+ 5784 16614
+ 5784 1
= 16615 16616
= 16614 1
+ 16597 5
+ 16580 16619
+ 16607 17
+ 16601 16621
+ 16601 1
= 16622 16623
= 16621 1
+ 16596 5
+ 8443 16626
+ 16606 17
+ 8343 16628
+ 8343 1
= 16629 16630
= 16628 1
+ 16584 5
+ 16583 16633
+ 16605 17
+ 16604 16635
+ 16604 1
= 16636 16637
= 16635 1
+ 5 1817
+ 17 16640
+ 127 25
+ 17 128
= 16642 16643
spec 12723 5 12724
spec 16644 1817 16645
+ 1817 5
+ 17 16647
+ 7831 17
+ 127 16649
= 16650 128
+ 7831 1
+ 1 7831
= 16652 16653
spec 15 1817 3062
spec 16654 5 16655
refl 16648
law 16657
subst 16651 16647 16640 16656 16658
+ 16605 1
+ 127 16652
= 16660 16661
spec 12740 1817 12741
spec 16662 5 16663
subst 16639 16648 16641 16659 16664
subst 16639 16641 16585 16646 16665
refl 16634
law 16667
subst 16638 16633 16585 16666 16668
+ 16606 1
+ 16604 16660
= 16670 16671
* 255 255
* 142 16673
* 17 16674
+ 16675 5
+ 16676 1
+ 16675 8
= 16677 16678
all 16679
spec 23 16583 3062
spec 16680 16584 16681
spec 16672 5 16682
subst 16632 16634 16586 16669 16683
refl 16627
law 16685
subst 16631 16626 16586 16684 16686
+ 16607 1
+ 8343 16670
= 16688 16689
* 17 8122
+ 16691 5
+ 16692 1
+ 16691 8
= 16693 16694
all 16695
spec 23 8443 3062
spec 16696 16596 16697
spec 16690 5 16698
subst 16625 16627 16587 16687 16699
refl 16620
law 16701
subst 16624 16619 16587 16700 16702
+ 16608 1
+ 16601 16688
= 16704 16705
* 17 1217
+ 16707 5
+ 16708 1
+ 16707 8
= 16709 16710
all 16711
spec 23 16580 3062
spec 16712 16597 16713
spec 16706 5 16714
subst 16618 16620 16588 16703 16715
refl 16613
law 16717
subst 16617 16612 16588 16716 16718
+ 16609 1
+ 5784 16704
= 16720 16721
+ 16647 1
+ 1817 8
= 16723 16724
all 16725
spec 23 64 3062
spec 16726 16598 16727
spec 16722 5 16728
subst 16611 16613 16589 16719 16729
= 16593 42
= 16592 1
+ 8443 17
+ 64 16733
* 16734 12670
+ 8343 127
+ 5784 16736
* 16737 12715
= 16738 1
+ 64 16580
+ 16740 16597
+ 5784 16601
+ 16742 1
+ 5784 16623
= 16743 16744
spec 16726 16580 16727
spec 16745 16597 16746
* 64 12670
* 16733 12670
+ 16748 16749
* 5784 12715
* 16736 12715
+ 16751 16752
= 16753 1
+ 16740 16749
+ 16742 16752
= 16756 16743
= 16752 1
+ 8443 16583
+ 16759 16584
+ 8343 16604
+ 16761 1
+ 8343 16637
= 16762 16763
spec 16696 16583 16697
spec 16764 16584 16765
* 8443 12670
* 17 12670
+ 16767 16768
* 8343 12715
* 127 12715
+ 16770 16771
= 16772 1
+ 16759 16768
+ 16761 16771
= 16775 16762
= 16771 1
+ 7889 1817
+ 7289 7831
= 16779 16653
refl 16778
law 16781
subst 16780 7889 17 7890 16782
* 127 445
+ 7289 793
= 16784 16785
* 142 8
+ 1580 1582
= 16787 16788
all 16789
spec 74 17 3062
spec 16790 51 16791
spec 16786 127 16792
subst 16777 16778 16584 16783 16793
refl 16774
law 16795
subst 16776 16768 16584 16794 16796
+ 1 16771
= 16772 16798
= 16770 1
* 8443 51
* 8443 127
+ 16801 16802
* 8343 51
* 8343 142
+ 16804 16805
= 16806 1
+ 8443 16802
+ 8343 16805
= 16809 16630
= 16805 1
* 1817 127
* 1 16812
* 7831 142
* 5 16814
= 16815 59
spec 8512 127 8513
refl 16813
law 16818
subst 16816 16812 16582 16817 16819
* 8343 1
* 5 8510
= 16821 16822
spec 85 1817 8460
spec 16823 127 16824
subst 16811 16813 16583 16820 16825
refl 16808
law 16827
subst 16810 16802 16583 16826 16828
+ 1 16805
= 16806 16830
spec 53 8443 3062
refl 16803
law 16833
subst 16831 16801 8443 16832 16834
subst 16807 16808 16759 16829 16835
* 8343 445
+ 16804 16821
= 16837 16838
* 16691 8
* 16691 5
* 16691 1
+ 16841 16842
= 16840 16843
all 16844
spec 74 8443 3062
spec 16845 51 16846
spec 16839 127 16847
subst 16800 16803 16759 16836 16848
refl 16769
law 16850
subst 16799 16767 16759 16849 16851
subst 16773 16774 16760 16797 16852
* 16736 1
+ 16821 793
= 16854 16855
* 16692 1
+ 16842 59
= 16857 16858
all 16859
spec 80 8443 3062
spec 16860 17 16861
spec 16856 12670 16862
subst 16758 16769 16760 16853 16863
subst 16758 16760 16597 16766 16864
refl 16755
law 16866
subst 16757 16749 16597 16865 16867
+ 1 16752
= 16753 16869
= 16751 1
* 64 51
* 64 127
+ 16872 16873
* 5784 51
* 5784 142
+ 16875 16876
= 16877 1
+ 64 16873
+ 5784 16876
= 16880 16616
* 5784 1
* 5 70
= 16882 16883
spec 85 5 8460
spec 16884 127 16885
refl 16879
law 16887
subst 16881 16873 16580 16886 16888
+ 1 16876
= 16877 16890
spec 53 64 3062
refl 16874
law 16893
subst 16891 16872 64 16892 16894
subst 16878 16879 16740 16889 16895
* 5784 445
+ 16875 16882
= 16897 16898
* 1817 8
* 1817 5
+ 16901 8482
= 16900 16902
all 16903
spec 74 64 3062
spec 16904 51 16905
spec 16899 127 16906
subst 16871 16874 16740 16896 16907
refl 16750
law 16909
subst 16870 16748 16740 16908 16910
subst 16754 16755 16741 16868 16911
* 16737 1
+ 16882 16854
= 16913 16914
* 16647 1
+ 8482 59
= 16916 16917
all 16918
spec 80 64 3062
spec 16919 16733 16920
spec 16915 12670 16921
subst 16739 16750 16741 16912 16922
subst 16739 16741 16599 16747 16923
* 16734 276
* 16737 253
= 16926 16913
= 253 1
spec 10332 51 10333
= 1 12727
= 12727 1
= 16152 208
refl 12694
law 16933
subst 16932 9054 127 9056 16934
addS 127 0
law 16936
subst 16931 12694 276 16935 16937
refl 12690
law 16939
subst 16930 12690 276 16938 16940
subst 16928 12690 12670 16929 16941
refl 16925
law 16943
subst 16927 276 12670 16942 16944
* 1 253
= 16592 16946
= 16591 1
+ 64 8443
+ 16949 17
+ 5784 8343
+ 16951 1
+ 5784 16630
= 16952 16953
spec 16726 8443 16727
spec 16954 17 16955
= 16591 10740
= 16590 1
* 1 16640
* 5 25
+ 5784 59
= 16960 16961
spec 73 5 16030
spec 16962 1817 16963
= 16590 59
= 1677 1
= 1677 42
refl 984
law 16968
subst 16967 898 1817 8452 16969
subst 16966 16647 16640 16656 16970
refl 987
law 16972
subst 16965 984 16640 16971 16973
subst 16958 16959 16949 16964 16974
refl 988
law 16976
subst 16957 987 16949 16975 16977
subst 16948 16950 16734 16956 16978
refl 989
law 16980
subst 16947 988 16734 16979 16981
subst 16732 16925 16735 16945 16982
subst 16732 16735 16599 16924 16983
refl 990
law 16985
subst 16731 989 16599 16984 16986
subst 16595 16600 16589 16730 16987
subst 16594 990 16589 16988 16986
+ 16583 16640
+ 8443 16990
+ 16580 16991
+ 64 16992
+ 17 16993
+ 17 7831
+ 16604 16995
+ 8343 16996
+ 16601 16997
+ 5784 16998
+ 127 16999
= 17000 1
+ 17 16992
+ 64 17002
+ 127 16998
+ 5784 17004
= 17005 16616
= 17004 1
+ 17 16991
+ 16580 17008
+ 127 16997
+ 16601 17010
= 17011 16623
= 17010 1
+ 17 16990
+ 8443 17014
+ 127 16996
+ 8343 17016
= 17017 16630
= 17016 1
+ 16583 16641
+ 127 16995
+ 16604 17021
= 17022 16637
refl 17020
law 17024
subst 17023 16641 16585 16646 17025
+ 127 16637
+ 16604 128
= 17027 17028
spec 12723 16583 12724
spec 17029 16640 17030
subst 17019 17020 16586 17026 17031
refl 17015
law 17033
subst 17018 17014 16586 17032 17034
+ 127 16630
+ 8343 128
= 17036 17037
spec 12723 8443 12724
spec 17038 16990 17039
subst 17013 17015 16587 17035 17040
refl 17009
law 17042
subst 17012 17008 16587 17041 17043
+ 127 16623
+ 16601 128
= 17045 17046
spec 12723 16580 12724
spec 17047 16991 17048
subst 17007 17009 16588 17044 17049
refl 17003
law 17051
subst 17006 17002 16588 17050 17052
+ 127 16616
+ 5784 128
= 17054 17055
spec 12723 64 12724
spec 17056 16992 17057
subst 17001 17003 16589 17053 17058
= 16578 128
= 16577 1
+ 1 578
+ 51 17062
* 17063 16640
+ 5 7366
+ 51 17065
* 17066 16995
= 17067 1
+ 16580 16759
+ 64 17069
+ 16640 17070
+ 16601 16761
+ 5784 17072
+ 16995 17073
= 17074 1
+ 16583 1817
+ 8443 17076
+ 16580 17077
+ 64 17078
+ 5 17079
+ 16604 7831
+ 8343 17081
+ 16601 17082
+ 5784 17083
+ 17 17084
= 17085 1
+ 5 17078
+ 64 17087
+ 17 17083
+ 5784 17089
= 17090 16616
= 17089 1
+ 5 17077
+ 16580 17093
+ 17 17082
+ 16601 17095
= 17096 16623
= 17095 1
+ 5 17076
+ 8443 17099
+ 17 17081
+ 8343 17101
= 17102 16630
+ 17 16637
+ 16604 25
= 17104 17105
spec 16220 16583 16221
spec 17106 1817 17107
refl 17100
law 17109
subst 17103 17099 16990 17108 17110
+ 17 16630
+ 8343 25
= 17112 17113
spec 16220 8443 16221
spec 17114 17076 17115
subst 17098 17100 16991 17111 17116
refl 17094
law 17118
subst 17097 17093 16991 17117 17119
+ 17 16623
+ 16601 25
= 17121 17122
spec 16220 16580 16221
spec 17123 17077 17124
subst 17092 17094 16992 17120 17125
refl 17088
law 17127
subst 17091 17087 16992 17126 17128
+ 17 16616
+ 5784 25
= 17130 17131
spec 16220 64 16221
spec 17132 17078 17133
subst 17086 17088 16993 17129 17134
+ 1817 17070
+ 5 17136
+ 7831 17073
+ 17 17138
= 17139 25
= 17138 1
+ 1817 17069
+ 64 17142
+ 7831 17072
+ 5784 17144
= 17145 16616
= 17144 1
+ 1817 16759
+ 16580 17148
+ 7831 16761
+ 16601 17150
= 17151 16623
= 17150 1
+ 1817 16583
+ 8443 17154
+ 7831 16604
+ 8343 17156
= 17157 16630
spec 16654 16583 16655
refl 17155
law 17160
subst 17158 17154 17076 17159 17161
+ 7831 16630
+ 8343 16652
= 17163 17164
+ 8122 8
+ 8122 1
+ 5 17167
= 17166 17168
all 17169
spec 34 1817 3062
spec 17170 8443 17171
spec 17165 16583 17172
subst 17153 17155 17077 17162 17173
refl 17149
law 17175
subst 17152 17148 17077 17174 17176
+ 7831 16623
+ 16601 16652
= 17178 17179
spec 17170 16580 17171
spec 17180 16759 17181
subst 17147 17149 17078 17177 17182
refl 17143
law 17184
subst 17146 17142 17078 17183 17185
+ 7831 16616
+ 5784 16652
= 17187 17188
spec 17170 64 17171
spec 17189 17069 17190
subst 17141 17143 17079 17186 17191
refl 17137
law 17193
subst 17140 17136 17079 17192 17194
+ 16995 1
+ 17 16652
= 17196 17197
spec 15887 1817 15888
spec 17198 17070 17199
subst 17075 17137 17080 17195 17200
subst 17075 17080 16993 17135 17201
* 51 16640
* 17062 16640
+ 17203 17204
* 51 16995
* 17065 16995
+ 17206 17207
= 17208 1
+ 16640 17204
+ 16995 17207
= 17211 17196
= 17207 1
+ 16580 16583
+ 16949 17214
+ 16601 16604
+ 16951 17216
= 17217 1
+ 8443 17214
+ 64 17219
+ 8343 17216
+ 5784 17221
= 17222 16616
+ 8343 16623
+ 16601 16630
= 17224 17225
+ 16691 1
+ 5 17227
= 16694 17228
all 17229
spec 34 8443 3062
spec 17230 16580 17231
spec 17226 16583 17232
refl 17220
law 17234
subst 17223 17219 17069 17233 17235
spec 16954 17214 16955
subst 17218 17220 17070 17236 17237
* 578 16640
+ 16959 17239
* 5 16995
* 7366 16995
+ 17241 17242
= 17243 1
+ 16949 17239
+ 16951 17242
= 17246 16952
= 17242 1
* 578 5
* 578 1817
+ 17249 17250
* 7366 17
* 7366 7831
+ 17252 17253
= 17254 1
+ 16580 17250
+ 16601 17253
= 17257 16623
= 17253 1
* 127 1817
* 1 17260
* 142 7831
* 5 17262
= 17263 59
= 17262 1
* 898 127
* 1676 142
= 17267 4522
refl 17266
law 17269
subst 17268 898 1817 8452 17270
= 1 17267
* 142 793
= 8430 17273
spec 8376 17 8377
spec 17274 127 17275
subst 17272 17266 17260 17276 17270
subst 17265 17266 16812 17271 17277
subst 17265 16812 16582 16817 17278
refl 17261
law 17280
subst 17264 17260 16582 17279 17281
spec 8459 1817 8461
subst 17259 17261 16583 17282 17283
refl 17256
law 17285
subst 17258 17250 16583 17284 17286
+ 1 17253
= 17254 17288
= 17252 1
* 1 163
* 5 161
= 17292 59
refl 17291
law 17294
subst 17293 163 1937 8366 17295
spec 8459 5 8461
subst 17290 17291 16580 17296 17297
refl 17251
law 17299
subst 17289 17249 16580 17298 17300
subst 17255 17256 17214 17287 17301
* 7366 25
+ 17252 8457
= 17303 17304
* 1807 8
* 1807 5
* 1807 1
+ 17307 17308
= 17306 17309
all 17310
spec 74 578 3062
spec 17311 5 17312
spec 17305 1817 17313
subst 17248 17251 17214 17302 17314
refl 17245
law 17316
subst 17247 17239 17214 17315 17317
+ 1 17242
= 17243 17319
refl 17240
law 17321
subst 17320 16959 16949 16964 17322
subst 17244 17245 17215 17318 17323
* 17065 1
+ 59 8457
= 17325 17326
spec 79 578 16055
spec 17327 16640 17328
subst 17213 17240 17215 17324 17329
subst 17213 17215 17070 17238 17330
refl 17210
law 17332
subst 17212 17204 17070 17331 17333
+ 1 17207
= 17208 17335
= 17206 1
* 51 1817
+ 373 17338
* 51 7831
+ 13296 17340
= 17341 1
+ 5 17338
+ 17 17340
= 17344 25
spec 56 1817 3062
refl 17343
law 17347
subst 17345 17338 1817 17346 17348
+ 1 17340
= 17341 17350
spec 56 5 3062
refl 17339
law 17353
subst 17351 373 5 17352 17354
subst 17342 17343 16640 17349 17355
* 51 25
+ 13296 55
= 17357 17358
* 51 8
+ 373 55
= 17360 17361
all 17362
spec 74 51 3062
spec 17363 5 17364
spec 17359 1817 17365
subst 17337 17339 16640 17356 17366
refl 17205
law 17368
subst 17336 17203 16640 17367 17369
subst 17209 17210 17071 17334 17370
* 17066 1
+ 55 17325
= 17372 17373
spec 16141 17062 16142
spec 17374 16640 17375
subst 17068 17205 17071 17371 17376
subst 17068 17071 16993 17202 17377
* 17063 984
* 17066 1677
= 17380 17372
refl 17379
law 17382
subst 17381 984 16640 16971 17383
* 1 1677
= 16577 17385
= 1111 1
+ 17062 51
+ 17065 51
= 17389 1
+ 51 578
+ 1 17391
+ 5 445
+ 51 8
= 17393 17394
spec 34 1 3062
spec 33 51 17396
spec 17395 578 17397
+ 578 51
+ 1 17399
+ 7366 51
+ 5 17401
= 17402 8
+ 7366 1
+ 1 7366
= 17404 17405
spec 15 578 3062
spec 17406 51 17407
refl 17400
law 17409
subst 17403 17399 17391 17408 17410
+ 17065 1
+ 5 17404
= 17412 17413
spec 22 578 15929
spec 17414 51 17415
subst 17390 17400 17392 17411 17416
subst 17390 17392 17063 17398 17417
s 17062
= 1 17389
+ 17062 0
s 17421
+ 17065 0
s 17423
= 17424 208
add0 17062
law 17426
refl 17422
law 17428
subst 17425 17421 17062 17427 17429
addS 17062 0
law 17431
subst 17390 17422 17419 17430 17432
refl 17388
law 17434
subst 17420 17388 17419 17433 17435
= 1111 208
= 261 1
* 12670 1
* 12715 5
= 17440 1
+ 55 793
+ 373 1580
= 17443 1
+ 1 793
+ 5 1580
= 17446 8
refl 17445
law 17448
subst 17447 793 578 8466 17449
+ 1 1580
= 17443 17451
refl 17442
law 17453
subst 17452 55 1 11872 17454
subst 17444 17445 17062 17450 17455
* 12715 1
+ 55 1582
= 17457 17458
spec 16141 127 16142
spec 17459 1 17460
subst 17441 17442 17062 17456 17461
= 261 64
refl 281
law 17464
subst 17463 276 12670 16942 17465
subst 17438 17439 17062 17462 17466
refl 983
law 17468
subst 17437 281 17062 17467 17469
subst 17387 17419 17388 17436 17470
subst 17387 17388 17063 17418 17471
refl 985
law 17473
subst 17386 983 17063 17472 17474
subst 17061 17379 17064 17384 17475
subst 17061 17064 16993 17378 17476
refl 986
law 17478
subst 17060 985 16993 17477 17479
subst 16579 16994 16589 17059 17480
subst 16579 16589 990 16989 17481
gen 17482
gen 17483
gen 17484
gen 17485
mp 995 16576 17486
intro 17487
imp 964 15358
all 17489
imp 17490 89
all 17491
imp 17492 89
imp 219 17493
all 17494
spec 17494 1 3062
spec 107 1 3062
mp 107 17496 17497
intro 17498
imp 293 15358
all 17500
imp 17501 89
all 17502
imp 17503 89
imp 249 17504
imp 17494 17505
all 17506
= 7 0
imp 17508 89
all 17509
imp 17510 89
imp 17511 973
all 17512
imp 17513 89
all 17514
imp 17515 89
imp 112 17516
ind 17494
s 9564
* 17519 1
* 309 0
s 17521
= 17520 17522
imp 17523 89
all 17524
imp 17525 89
imp 17511 17526
all 17527
spec 17514 0 3062
spec 196 1 3062
imp 112 201
imp 391 17531
spec 8667 0 8668
spec 17532 1 17533
mp 17511 17534 3062
mp 112 17535 9776
mp 195 17530 17536
intro 17537
dne 17538
intro 17539
gen 17540
mp 17528 17529 17541
intro 17542
intro 17543
mp 17517 17518 17544
spec 15300 5 15301
mp 117 17546 15303
mp 249 17547 3062
mp 219 3062 17548
* 14798 17
s 17550
= 15368 17551
imp 17552 89
all 17553
imp 17554 89
imp 8652 17555
all 17556
imp 17557 89
all 17558
imp 17559 89
* 929 5
= 17561 15560
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
* 1035 5
= 17568 15572
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
imp 1644 17575
imp 15506 17576
imp 14796 17577
imp 6849 17578
imp 3013 2766
imp 756 17580
all 17581
* 1130 5
s 15598
= 17583 17584
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 249 17591
imp 8639 17592
imp 17582 17593
imp 6883 17594
all 17595
imp 913 2835
imp 756 17597
all 17598
* 1162 5
* 14100 1
s 17601
= 17600 17602
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 249 17609
imp 924 17610
imp 17599 17611
imp 8775 17612
all 17613
all 17614
spec 945 127 3062
spec 17615 17 17616
spec 17596 17 17617
spec 17579 5 17618
mp 909 17619 3062
mp 920 17620 3062
spec 107 17 3062
mp 8545 17621 17622
mp 1184 17623 3062
* 15703 17
s 17625
= 15731 17626
imp 17627 89
all 17628
imp 17629 89
imp 11716 17630
all 17631
imp 17632 89
all 17633
imp 17634 89
= 7 474
imp 17636 89
all 17637
imp 17638 89
* 15051 1
* 15082 17
s 17641
= 17640 17642
imp 17643 89
all 17644
imp 17645 89
imp 17639 17646
all 17647
imp 17648 89
all 17649
imp 17650 89
* 142 17626
+ 17652 17
* 15703 17653
s 17654
= 15731 17655
imp 17656 89
all 17657
imp 17658 89
imp 11716 17659
all 17660
* 17 15560
+ 17662 1
spec 17649 17663 3062
* 1162 1
= 17665 5
imp 17666 89
all 17667
imp 17668 89
s 15807
* 15422 17670
* 127 17670
+ 17672 5
* 14798 17673
s 17674
= 1 17655
* 15703 1
s 17677
* 142 17678
+ 17679 1
* 15703 17680
s 17681
* 15705 17678
= 17682 17683
* 15082 1
s 17685
* 5 17686
+ 17687 1
* 15082 17688
s 17689
* 15082 5
s 17691
* 17692 17686
= 17690 17693
all 17694
spec 956 14798 3062
spec 17695 127 17696
spec 17684 5 17697
refl 17675
law 17699
subst 17676 17675 17671 17698 17700
imp 2553 89
* 15705 17626
= 15731 17703
imp 17704 89
all 17705
imp 17706 89
* 15082 255
s 17708
= 17665 17709
imp 17710 89
all 17711
imp 17712 89
* 17709 5
= 17665 17714
imp 17715 89
all 17716
imp 17717 89
imp 17713 17718
= 15655 17
imp 17720 89
all 17721
imp 17722 89
= 15655 69
imp 17724 89
all 17725
imp 17726 89
imp 17723 17727
all 17728
* 208 392
s 17730
spec 867 17731 3062
spec 17729 15422 17732
spec 17719 17670 17733
= 17640 17709
imp 17735 89
all 17736
imp 17737 89
imp 2762 17738
spec 17739 1 3062
spec 225 1 3062
spec 224 142 17741
spec 620 142 8653
mp 11716 17743 3062
mp 3396 17742 17744
mp 17702 17745 3062
mp 1685 17740 17746
mp 15735 17734 17747
mp 17707 3062 17748
intro 17749
* 15082 127
s 17751
* 17709 17752
= 17640 17753
imp 17754 89
all 17755
imp 17756 89
subst 706 1 142 3062 3272
* 474 531
s 17759
* 17760 1
= 17761 5
imp 17762 89
all 17763
imp 17764 89
* 17670 15422
= 1 17703
* 15705 1
* 1 15705
= 17768 17769
spec 66 15422 3062
spec 17770 17670 17771
refl 17671
law 17773
subst 17767 17671 17766 17772 17774
* 14070 1
= 17776 17626
imp 17777 89
all 17778
imp 17779 89
= 17761 17752
imp 17781 89
all 17782
imp 17783 89
* 17752 5
= 17761 17785
imp 17786 89
all 17787
imp 17788 89
imp 17784 17789
* 1901 1167
s 17791
* 17792 1
= 17793 17
imp 17794 89
all 17795
imp 17796 89
= 17793 69
imp 17798 89
all 17799
imp 17800 89
imp 17797 17801
all 17802
spec 867 14041 3062
spec 17803 17670 17804
spec 17790 15422 17805
* 14041 17
= 17807 17670
spec 17778 17 3062
mp 17808 17809 3062
intro 17810
mp 17780 17806 17811
subst 17765 17766 17671 17775 17812
subst 17757 142 1 17758 17813
mp 17707 3062 17814
intro 17815
mp 17702 17750 17816
intro 17817
dne 17818
subst 17669 17671 17675 17701 17819
intro 17820
gen 17821
mp 17661 17664 17822
intro 17823
mp 17651 3062 17824
intro 17825
gen 17826
mp 17564 3062 17827
intro 17828
dne 17829
mp 17635 3062 17830
intro 17831
gen 17832
mp 17567 17624 17833
intro 17834
dne 17835
mp 17560 3062 17836
intro 17837
gen 17838
mp 17492 17549 17839
intro 17840
dne 17841
intro 17842
intro 17843
gen 17844
mp 17507 17545 17845
mp 17495 17499 17846
intro 17847
intro 17848
gen 17849
gen 17850
mp 982 17488 17851
intro 17852
s 163
* 17 17854
+ 17855 5
* 127 17856
s 17857
= 17858 1
* 17 17
* 5 17860
* 1 17861
+ 2221 5784
+ 17862 17863
+ 51 17864
s 898
* 17866 17854
= 1 17867
= 17867 1
+ 51 5784
+ 51 2221
* 17870 17871
+ 51 1817
+ 51 1937
* 17873 17874
= 17875 1
+ 17862 5784
+ 17871 17877
* 5 16582
+ 17879 1817
+ 17874 17880
= 17881 1
+ 2221 17877
+ 51 17883
+ 1937 17880
+ 51 17885
= 17886 445
+ 17879 1
+ 1937 17888
+ 1937 1
+ 17879 17890
= 17889 17891
+ 1812 8
+ 1812 1
+ 5 17894
= 17893 17895
all 17896
spec 34 2221 3062
spec 17897 17862 17898
spec 17892 5784 17899
refl 17884
law 17901
subst 17887 17883 17864 17900 17902
+ 17874 1
+ 51 17890
= 17904 17905
+ 16137 1
= 17907 17394
all 17908
spec 23 51 3062
spec 17909 2221 17910
spec 17906 17877 17911
subst 17882 17884 17865 17903 17912
* 51 17871
* 5784 17871
+ 17914 17915
* 51 17874
* 1817 17874
+ 17917 17918
= 17919 1
+ 17871 17915
+ 17874 17918
= 17922 17904
= 17918 1
+ 5784 17862
+ 1817 1
+ 1 1817
= 17926 17927
spec 15 5784 3062
spec 17928 17862 17929
* 5784 2221
+ 16875 17931
* 1817 51
* 1817 1937
+ 17933 17934
= 17935 1
+ 5784 17931
+ 1817 17934
= 17938 17926
= 17934 1
* 1 17860
* 5 17941
* 5 16581
* 17 17943
= 17944 1
* 64 17860
spec 16884 17860 16885
* 59 17860
* 69 16581
* 1 16581
= 17949 17950
refl 17948
law 17952
subst 17951 59 64 7782 17953
= 1 17949
spec 8358 1 8359
spec 84 17860 17956
subst 17955 17948 17942 17957 17953
subst 17945 17948 17946 17954 17958
subst 17945 17946 17862 17947 17959
* 17 2221
* 5 17961
* 127 1937
* 17 17963
= 17964 70
= 17963 1
* 2221 17
spec 8489 17 8490
* 70 17
* 163 127
= 17970 578
refl 17969
law 17972
subst 17971 70 2221 7976 17973
= 1 17970
spec 8357 17 8500
subst 17975 17969 17961 17976 17973
subst 17966 17969 17967 17974 17977
subst 17966 17967 17941 17968 17978
refl 17962
law 17980
subst 17965 17961 17941 17979 17981
spec 10466 2221 10467
subst 17940 17962 17942 17982 17983
subst 17940 17942 17862 17960 17984
refl 17937
law 17986
subst 17939 17931 17862 17985 17987
+ 1 17934
= 17935 17989
spec 53 5784 3062
refl 17932
law 17992
subst 17990 16875 5784 17991 17993
subst 17936 17937 17925 17988 17994
* 1817 445
+ 17933 8482
= 17996 17997
* 7831 8
+ 8345 8510
= 17999 18000
all 18001
spec 74 5784 3062
spec 18002 51 18003
spec 17998 2221 18004
subst 17924 17932 17925 17995 18005
subst 17924 17925 17877 17930 18006
refl 17921
law 18008
subst 17923 17915 17877 18007 18009
+ 1 17918
= 17919 18011
= 17917 1
* 51 2221
+ 7273 18014
* 51 1937
+ 7273 18016
= 18017 1
+ 51 18014
+ 51 18016
= 18020 445
spec 56 2221 3062
refl 18019
law 18023
subst 18021 18014 2221 18022 18024
+ 1 18016
= 18017 18026
refl 18015
law 18028
subst 18027 7273 51 7274 18029
subst 18018 18019 17871 18025 18030
* 51 445
+ 7273 55
= 18032 18033
spec 17363 51 17364
spec 18034 2221 18035
subst 18013 18015 17871 18031 18036
refl 17916
law 18038
subst 18012 17914 17871 18037 18039
subst 17920 17921 17878 18010 18040
* 17873 1
+ 55 8482
= 18042 18043
spec 16141 5784 16142
spec 18044 17871 18045
subst 17876 17916 17878 18041 18046
subst 17876 17878 17865 17913 18047
* 17870 947
* 17873 17854
= 18050 18042
= 17854 1
+ 2221 51
+ 1 1937
= 17890 18054
spec 15 2221 3062
spec 18055 51 18056
s 2221
+ 1937 51
= 1 18059
= 18059 1
+ 2221 0
s 18062
+ 1937 0
s 18064
= 18065 208
add0 2221
law 18067
refl 18063
law 18069
subst 18066 18062 2221 18068 18070
addS 2221 0
law 18072
subst 18061 18063 18058 18071 18073
refl 18053
law 18075
subst 18060 18053 18058 18074 18076
= 17854 208
refl 947
law 18079
subst 18078 70 2221 7976 18080
subst 18052 18058 18053 18077 18081
subst 18052 18053 17871 18057 18082
refl 18049
law 18084
subst 18051 947 17871 18083 18085
* 1 17854
= 17867 18087
= 17866 1
+ 5784 51
spec 17928 51 17929
s 5784
+ 1817 51
= 1 18093
= 18093 1
+ 5784 0
s 18096
+ 1817 0
s 18098
= 18099 208
add0 5784
law 18101
refl 18097
law 18103
subst 18100 18096 5784 18102 18104
addS 5784 0
law 18106
subst 18095 18097 18092 18105 18107
refl 18090
law 18109
subst 18094 18090 18092 18108 18110
= 17866 208
refl 952
law 18113
subst 18112 69 5784 7861 18114
subst 18089 18092 18090 18111 18115
subst 18089 18090 17870 18091 18116
refl 953
law 18118
subst 18088 952 17870 18117 18119
subst 17869 18049 17872 18086 18120
subst 17869 17872 17865 18048 18121
subst 17868 953 17865 18122 18119
+ 17864 51
+ 1937 1817
+ 17879 18125
+ 18126 51
= 18127 1
+ 51 17863
+ 17862 18129
+ 17879 445
+ 51 17888
= 18131 18132
* 17 16603
+ 18134 8
+ 18134 1
+ 5 18136
= 18135 18137
all 18138
spec 34 17862 3062
spec 18139 51 18140
spec 18133 17863 18141
+ 17863 51
+ 17862 18143
+ 18125 51
+ 17879 18145
= 18146 17888
= 18145 1
+ 2221 17870
+ 1937 445
= 18150 17905
spec 17897 51 17898
spec 18151 5784 18152
+ 2221 18090
+ 1937 18093
= 18155 17890
refl 18154
law 18157
subst 18156 18090 17870 18091 18158
+ 18125 1
+ 1937 17926
= 18160 18161
+ 1812 5
+ 18163 1
= 18164 17893
all 18165
spec 23 2221 3062
spec 18166 5784 18167
spec 18162 51 18168
subst 18148 18154 18149 18159 18169
subst 18148 18149 18129 18153 18170
refl 18144
law 18172
subst 18147 18143 18129 18171 18173
+ 18126 1
+ 17879 18160
= 18175 18176
+ 18134 5
+ 18178 1
= 18179 18135
all 18180
spec 23 17862 3062
spec 18181 17863 18182
spec 18177 51 18183
subst 18128 18144 18130 18174 18184
subst 18128 18130 17865 18142 18185
s 17864
= 1 18127
+ 17864 0
s 18189
+ 18126 0
s 18191
= 18192 208
add0 17864
law 18194
refl 18190
law 18196
subst 18193 18189 17864 18195 18197
addS 17864 0
law 18199
subst 18128 18190 18187 18198 18200
refl 18124
law 18202
subst 18188 18124 18187 18201 18203
= 17858 208
= 17857 1
* 1 5784
+ 18207 5
+ 1 18208
* 17 18209
* 5 1817
+ 18211 17
+ 5 18212
* 127 18213
= 18214 1
* 17 18208
+ 70 18216
* 127 18212
+ 163 18218
= 18219 1
+ 2221 18216
+ 1937 18218
= 18222 17890
= 18218 1
* 17 18207
+ 18225 69
* 127 18211
+ 18227 898
= 18228 1
+ 17862 69
+ 17879 898
= 18231 17888
refl 18230
law 18233
subst 18232 69 5784 7861 18234
+ 1 898
= 18228 18236
= 18227 1
* 17 5784
* 1 18239
* 5 17260
= 18241 59
= 17260 1
* 5784 17
spec 10466 17 10467
* 69 17
= 17266 578
refl 18246
law 18248
subst 18247 69 5784 7861 18249
= 1 17266
spec 10476 17 10477
subst 18251 18246 18239 18252 18249
subst 18243 18246 18244 18250 18253
subst 18243 18244 17861 18245 18254
refl 18240
law 18256
subst 18242 18239 17861 18255 18257
* 2221 5784
spec 8489 5784 8490
* 70 5784
* 163 1817
= 18262 8443
refl 18261
law 18264
subst 18263 70 2221 7976 18265
= 1 18262
spec 8357 5784 8500
subst 18267 18261 18225 18268 18265
subst 18238 18261 18259 18266 18269
subst 18238 18259 18240 18260 18270
subst 18238 18240 17862 18258 18271
refl 18226
law 18273
subst 18237 18225 17862 18272 18274
subst 18229 18230 17877 18235 18275
+ 18211 1
* 127 18277
+ 18227 793
= 18278 18279
spec 16790 18207 16791
spec 18280 5 18281
subst 18224 18226 17877 18276 18282
refl 18221
law 18284
subst 18223 18216 17877 18283 18285
+ 1 18218
= 18219 18287
refl 18217
law 18289
subst 18288 70 2221 7976 18290
subst 18220 18221 17883 18286 18291
spec 16790 1 16791
spec 15993 18208 18293
subst 18215 18217 17883 18292 18294
subst 18215 17883 17864 17900 18295
= 17857 793
= 17856 1
+ 18208 1
+ 18212 5
= 18300 1
+ 18207 13
+ 18211 8
+ 5 18277
= 18303 18304
* 17 7831
+ 18306 8
+ 18306 1
+ 5 18308
= 18307 18309
all 18310
spec 34 18207 3062
spec 18311 1 18312
spec 18305 5 18313
+ 18207 8
+ 18211 18
= 18316 18277
refl 18315
law 18318
subst 18317 8 13 11171 18319
+ 18212 1
+ 18211 25
= 18321 18322
+ 18306 5
+ 18324 1
= 18325 18307
all 18326
spec 23 18207 3062
spec 18327 5 18328
spec 18323 1 18329
subst 18301 18315 18302 18320 18330
subst 18301 18302 18209 18314 18331
= 17856 13
= 17855 1
* 5 17871
* 17 17874
= 18336 1
+ 5 18207
spec 9174 18207 9175
* 5 2221
+ 1962 18340
* 17 1937
+ 7889 18342
= 18343 1
+ 5 18340
+ 17 18342
= 18346 25
= 18342 1
* 64 17
spec 16884 17 16885
* 59 17
* 69 127
= 18352 578
refl 18351
law 18354
subst 18353 59 64 7782 18355
= 1 18352
spec 84 17 17956
subst 18357 18351 18340 18358 18355
subst 18348 18351 18349 18356 18359
subst 18348 18349 18207 18350 18360
refl 18345
law 18362
subst 18347 18340 18207 18361 18363
+ 1 18342
= 18343 18365
refl 18341
law 18367
subst 18366 1962 5 12447 18368
subst 18344 18345 18338 18364 18369
spec 16009 2221 16010
subst 18337 18341 18338 18370 18371
subst 18337 18338 18208 18339 18372
= 17855 70
refl 948
law 18375
subst 18374 947 17871 18083 18376
subst 18334 18335 18208 18373 18377
refl 949
law 18379
subst 18333 948 18208 18378 18380
subst 18298 18299 18209 18332 18381
refl 950
law 18383
subst 18297 949 18209 18382 18384
subst 18206 18210 17864 18296 18385
refl 951
law 18387
subst 18205 950 17864 18386 18388
subst 17859 18187 18124 18204 18389
subst 17859 18124 17865 18186 18390
subst 17859 17865 953 18123 18391
gen 18392
gen 18393
gen 18394
mp 957 17853 18395
intro 18396
* 13393 5
* 14041 1
s 18399
= 18398 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
= 58 255
imp 18408 89
all 18409
spec 14795 208 3062
spec 449 1 3062
mp 449 18411 18412
= 128 142
imp 18414 89
all 18415
imp 18416 89
spec 8660 127 8669
+ 208 5
= 18419 17
spec 962 5 3062
+ 6 17
= 18422 1
+ 51 13
+ 183 5
= 1 18425
= 18425 1
+ 12668 5
= 18428 1
+ 51 18
= 18430 445
refl 17394
law 18432
subst 18431 8 13 11171 18433
+ 12668 1
+ 51 25
= 18435 18436
spec 17909 5 17910
spec 18437 1 18438
subst 18429 17394 18424 18434 18439
= 18425 13
= 183 1
+ 5 51
spec 9174 51 9175
= 1 12688
= 12688 1
s 10248
= 12693 208
refl 18447
law 18449
subst 18448 10248 5 10250 18450
addS 5 0
law 18452
subst 18446 18447 6 18451 18453
refl 18443
law 18455
subst 18445 18443 6 18454 18456
subst 18442 18443 16137 18444 18457
refl 7
law 18459
subst 18441 6 16137 18458 18460
subst 18427 17907 18424 18440 18461
subst 18426 7 18424 18462 18460
+ 445 5
spec 17909 1 17910
spec 17908 5 18465
= 18422 42
= 6 1
+ 1 51
spec 15 1 3062
spec 14 51 18470
= 1 18443
= 18443 1
+ 1 0
s 18474
= 18447 208
add0 1
law 18477
refl 18475
law 18479
subst 18476 18474 1 18478 18480
addS 1 0
law 18482
subst 18473 18475 208 18481 18483
refl 18469
law 18485
subst 18472 18469 208 18484 18486
subst 18468 18469 445 18471 18487
refl 18419
law 18489
subst 18467 208 445 18488 18490
subst 18423 18464 18424 18466 18491
subst 18423 18424 7 18463 18492
subst 18423 7 17 3062 18493
mp 18420 18421 18494
intro 18495
mp 964 18418 18496
mp 18417 18497 3062
mp 1644 18413 18498
* 14933 5
s 17776
= 18500 18501
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
* 13393 1
* 13392 13392
* 13392 18510
s 18511
= 18509 18512
imp 18513 89
all 18514
= 445 13392
imp 18516 89
all 18517
imp 18518 89
spec 896 925 3062
= 445 261
imp 18521 89
all 18522
imp 18523 89
imp 756 18524
imp 9511 18525
spec 859 183 3062
spec 18526 255 18527
mp 9507 18528 15537
mp 6883 18529 3062
mp 18519 18520 18530
* 256 531
s 18532
* 18533 5
s 17761
= 18534 18535
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
all 18540
imp 18541 89
* 253 17
* 253 14932
* 18543 18544
+ 18545 5
* 14933 18546
= 18547 18501
imp 18548 89
all 18549
imp 18550 89
* 276 13392
* 1981 18552
+ 18553 1
spec 18540 18554 3062
* 13393 18554
* 14041 18553
s 18557
= 18556 18558
spec 18549 18553 3062
= 18547 1
* 13393 18553
+ 18562 18509
* 14933 18545
+ 18564 18500
= 18565 1
+ 18562 18512
* 14932 14932
* 14932 18568
s 18569
+ 18564 18570
= 18571 1
* 1034 18553
s 18573
+ 18562 18574
* 13954 18545
s 18576
+ 18564 18577
= 18578 1
+ 13393 1034
* 18580 18553
s 18581
+ 14933 13954
* 18583 18545
s 18584
* 1 18545
s 18586
= 18585 18587
= 1 14070
= 14070 1
+ 276 183
* 18591 392
s 18592
+ 253 276
* 18594 479
s 18595
= 18596 1
+ 13392 1034
s 18598
= 1 18583
+ 14933 1
+ 14932 1
s 18602
= 18601 18603
spec 11 13392 3062
spec 18604 1034 18605
refl 18580
law 18607
subst 18600 18580 18599 18606 18608
= 18596 208
* 18594 1
+ 264 281
= 18611 18612
+ 256 5
* 18614 1
* 256 1
+ 18616 59
= 18615 18617
all 18618
spec 80 276 3062
spec 18619 183 18620
spec 18613 392 18621
refl 18593
law 18623
subst 18610 18592 18598 18622 18624
subst 18597 18599 18580 18609 18625
s 10343
= 14070 18627
+ 276 17
s 18629
= 1 18594
addS 276 17
law 18632
refl 18591
law 18634
subst 18631 18591 18630 18633 18635
= 256 208
+ 253 127
= 1 18638
refl 18629
law 18640
subst 18639 18629 142 3062 18641
refl 253
law 18643
subst 18637 142 18629 18642 18644
subst 16148 18630 18591 18636 18645
refl 14041
law 18647
subst 18628 253 18591 18646 18648
subst 18590 18593 18580 18626 18649
subst 18589 14041 18580 18650 18648
refl 18582
law 18652
subst 18588 18580 14041 18651 18653
+ 18562 18573
s 18655
+ 18564 18576
s 18657
= 18658 208
= 1 18584
* 18583 1
* 14933 1
* 13954 1
+ 18662 18663
= 18661 18664
+ 18533 5
* 18666 1
* 18533 1
+ 18668 59
= 18667 18669
all 18670
spec 80 13393 3062
spec 18671 1034 18672
spec 18665 18553 18673
refl 18581
law 18675
subst 18660 18581 18655 18674 18676
refl 18656
law 18678
subst 18659 18655 18581 18677 18679
addS 18562 18573
law 18681
subst 18579 18656 18582 18680 18682
subst 18579 18582 18558 18654 18683
+ 18564 208
= 18571 18685
= 1 18576
= 18576 1
* 183 1981
* 392 18552
* 18689 18690
* 479 18544
* 1 18692
= 18693 18569
* 276 18543
= 1 18695
= 18695 1
* 276 9576
* 276 17
* 253 18699
= 18700 264
refl 18698
law 18702
subst 18701 9576 392 3062 18703
+ 18211 1937
+ 5784 18705
+ 5 18706
= 1 18700
= 18700 1
+ 5 5784
* 12670 18710
* 12715 16584
= 18712 1
+ 18710 18705
+ 16584 1
+ 17 17926
= 18715 18716
spec 15887 5784 15888
spec 18717 18705 18718
* 51 18710
* 127 18710
+ 18720 18721
* 51 16584
* 142 16584
+ 18723 18724
= 18725 1
+ 18710 18721
+ 16584 18724
= 18728 18715
= 18724 1
+ 1937 18211
+ 1 1812
= 17894 18732
spec 15 1937 3062
spec 18733 18211 18734
* 127 5784
+ 163 18736
* 142 1817
+ 161 18738
= 18739 1
+ 1937 18736
+ 1812 18738
= 18742 17894
= 18738 1
* 5 898
* 17 1676
= 18746 70
refl 18745
law 18748
subst 18747 898 1817 8452 18749
* 1937 17
spec 8354 17 8360
* 163 17
* 161 127
= 18754 578
refl 18753
law 18756
subst 18755 163 1937 8366 18757
= 1 18754
spec 8372 17 8378
subst 18759 18753 18736 18760 18757
subst 18744 18753 18751 18758 18761
subst 18744 18751 18745 18752 18762
subst 18744 18745 18211 18750 18763
refl 18741
law 18765
subst 18743 18736 18211 18764 18766
+ 1 18738
= 18739 18768
refl 18737
law 18770
subst 18769 163 1937 8366 18771
subst 18740 18741 18731 18767 18772
* 142 25
+ 161 1582
= 18774 18775
* 255 8
+ 1547 1549
= 18777 18778
all 18779
spec 74 127 3062
spec 18780 5 18781
spec 18776 5784 18782
subst 18730 18737 18731 18773 18783
subst 18730 18731 18705 18735 18784
refl 18727
law 18786
subst 18729 18721 18705 18785 18787
+ 1 18724
= 18725 18789
= 18723 1
* 51 5784
+ 373 18792
+ 13296 17338
= 18794 1
+ 5 18792
+ 17 17338
= 18797 25
spec 56 5784 3062
refl 18796
law 18800
subst 18798 18792 5784 18799 18801
+ 1 17338
= 18794 18803
refl 18793
law 18805
subst 18804 373 5 17352 18806
subst 18795 18796 18710 18802 18807
spec 17359 5784 17365
subst 18791 18793 18710 18808 18809
refl 18722
law 18811
subst 18790 18720 18710 18810 18812
subst 18726 18727 18714 18788 18813
spec 17459 18710 17460
subst 18713 18722 18714 18814 18815
subst 18713 18714 18707 18719 18816
* 12670 9576
* 12715 18699
= 18819 17457
= 18699 1
* 12668 5
* 12670 17
= 18823 1
+ 373 69
+ 13296 898
= 18826 1
+ 5 69
+ 17 898
= 18829 25
refl 18828
law 18831
subst 18830 69 5784 7861 18832
= 18826 18236
refl 18825
law 18835
subst 18834 373 5 17352 18836
subst 18827 18828 18710 18833 18837
= 17439 17442
spec 16141 17 16142
spec 18839 5 18840
subst 18824 18825 18710 18838 18841
= 18699 2221
refl 9576
law 18844
subst 18843 183 12668 12705 18845
subst 18821 18822 18710 18842 18846
refl 18818
law 18848
subst 18820 9576 18710 18847 18849
* 1 18699
= 18700 18851
subst 18852 276 12670 16942 18703
subst 18709 18818 18711 18850 18853
subst 18709 18711 18707 18817 18854
subst 18708 18698 18707 18855 18703
+ 5 1937
* 12668 18857
+ 17 1812
* 12670 18859
= 18860 1
+ 5784 18211
+ 18857 18862
+ 1817 18306
+ 18859 18864
= 18865 1
+ 1937 18862
+ 5 18867
+ 1812 18864
+ 17 18869
= 18870 25
= 18869 1
+ 5784 18731
+ 1812 18306
+ 1817 18874
= 18875 17926
refl 18873
law 18877
subst 18876 18731 18705 18735 18878
+ 1812 17926
+ 1817 17894
= 18880 18881
+ 1217 8
+ 1217 1
+ 5 18884
= 18883 18885
all 18886
spec 34 1937 3062
spec 18887 5784 18888
spec 18882 18211 18889
subst 18872 18873 18706 18879 18890
refl 18868
law 18892
subst 18871 18867 18706 18891 18893
+ 18859 1
+ 17 17894
= 18895 18896
spec 15887 1937 15888
spec 18897 18862 18898
subst 18866 18868 18707 18894 18899
* 51 18857
* 17 18857
+ 18901 18902
* 51 18859
* 127 18859
+ 18904 18905
= 18906 1
+ 18857 18902
+ 18859 18905
= 18909 18895
= 18905 1
+ 69 18342
* 127 1812
+ 898 18913
= 18914 1
+ 5784 18342
+ 1817 18913
= 18917 17926
= 18913 1
* 5784 127
spec 10466 127 10467
* 898 142
= 18922 4522
refl 18352
law 18924
subst 18923 69 5784 7861 18925
= 1 18922
spec 10476 127 10477
subst 18927 18352 18342 18928 18925
subst 18919 18352 18920 18926 18929
subst 18919 18920 18211 18921 18930
refl 18916
law 18932
subst 18918 18342 18211 18931 18933
+ 1 18913
= 18914 18935
refl 18912
law 18937
subst 18936 69 5784 7861 18938
subst 18915 18916 18862 18934 18939
* 127 25
+ 898 793
= 18941 18942
spec 16790 5 16791
spec 18943 1937 18944
subst 18911 18912 18862 18940 18945
refl 18908
law 18947
subst 18910 18902 18862 18946 18948
+ 1 18905
= 18906 18950
= 18904 1
+ 373 18016
* 51 1812
+ 13296 18954
= 18955 1
+ 5 18016
+ 17 18954
= 18958 25
spec 56 1937 3062
refl 18957
law 18961
subst 18959 18016 1937 18960 18962
+ 1 18954
= 18955 18964
refl 18953
law 18966
subst 18965 373 5 17352 18967
subst 18956 18957 18857 18963 18968
spec 17359 1937 17365
subst 18952 18953 18857 18969 18970
refl 18903
law 18972
subst 18951 18901 18857 18971 18973
subst 18907 18908 18863 18949 18974
spec 18839 18857 18840
subst 18861 18903 18863 18975 18976
subst 18861 18863 18707 18900 18977
* 12668 1981
* 12670 18543
= 18980 17439
= 18543 1
* 12670 5
* 12715 17
= 18984 1
+ 373 163
+ 13296 161
= 18987 1
+ 5 163
+ 17 161
= 18990 25
refl 18989
law 18992
subst 18991 163 1937 8366 18993
+ 1 161
= 18987 18995
refl 18986
law 18997
subst 18996 373 5 17352 18998
subst 18988 18989 18857 18994 18999
spec 17459 5 17460
subst 18985 18986 18857 19000 19001
= 18543 2221
refl 1981
law 19004
subst 19003 276 12670 16942 19005
subst 18982 18983 18857 19002 19006
refl 18979
law 19008
subst 18981 1981 18857 19007 19009
* 1 18543
= 18695 19011
refl 18689
law 19013
subst 19012 183 12668 12705 19014
subst 18697 18979 18858 19010 19015
subst 18697 18858 18707 18978 19016
subst 18697 18707 18698 18856 19017
subst 18697 18698 13392 18704 19018
subst 18696 18689 13392 19019 19014
* 14932 1
= 19021 18569
= 1 18692
= 18692 1
* 392 276
* 19025 13392
* 479 253
* 19027 14932
* 1 14932
= 19028 19029
spec 10344 276 10345
refl 19026
law 19032
subst 19030 19025 13392 19031 19033
= 1 19028
* 19027 1
* 479 264
= 19036 19037
spec 10371 276 10372
spec 19038 13392 19039
subst 19035 19026 18690 19040 19033
subst 19024 19026 18510 19034 19041
refl 18690
law 19043
subst 19023 18690 18510 19042 19044
refl 18511
law 19046
subst 19022 18510 18690 19045 19047
subst 18694 13392 18689 19020 19048
* 18543 1
* 13954 19050
* 18695 2908
= 19051 19052
* 14000 59
* 261 4077
= 19054 19055
all 19056
* 256 17
* 19058 59
* 551 70
= 19059 19060
all 19061
all 19062
spec 904 183 3062
spec 19063 392 19064
spec 19057 1981 19065
spec 19053 18552 19066
subst 18688 18691 18511 19049 19067
refl 18573
law 19069
subst 18687 18573 18511 19068 19070
refl 18567
law 19072
subst 18686 18511 18573 19071 19073
subst 18572 18575 18558 18684 19074
+ 18564 1
= 18565 19076
refl 18563
law 19078
subst 19077 18509 18512 3062 19079
subst 18566 18567 18558 19075 19080
+ 18545 1
* 14933 19082
+ 18564 18662
= 19083 19084
* 18533 8
+ 18534 18668
= 19086 19087
all 19088
spec 74 13393 3062
spec 19089 18553 19090
spec 19085 1 19091
subst 18561 18563 18558 19081 19092
mp 18559 18560 19093
intro 19094
mp 18551 18555 19095
intro 19096
mp 18542 3062 19097
intro 19098
gen 19099
mp 18515 18531 19100
intro 19101
dne 19102
mp 18508 3062 19103
intro 19104
gen 19105
mp 18410 18499 19106
intro 19107
dne 19108
mp 18407 3062 19109
intro 19110
gen 19111
mp 248 3062 19112
intro 19113
dne 19114
intro 19115
intro 19116
intro 19117
intro 19118
gen 19119
gen 19120
gen 19121
gen 19122
mp 946 18397 19123
intro 19124
* 1676 69
= 19126 1
* 127 83
* 127 69
* 142 19129
= 19130 1
* 127 16883
* 161 163
= 1 19133
spec 8372 70 8378
refl 900
law 19136
subst 19134 900 19132 19135 19137
= 19130 1582
= 19129 1
* 17 163
= 1 19141
= 19141 1
= 19141 70
refl 16883
law 19145
subst 19144 70 2221 7976 19146
subst 19143 18340 18207 18361 19147
subst 19142 16883 18207 19148 19146
* 17 64
= 18736 1
* 1 69
= 18745 59
refl 19152
law 19154
subst 19153 69 5784 7861 19155
* 2221 5
spec 8489 5 8490
* 70 5
= 18753 2221
refl 19159
law 19161
subst 19160 70 2221 7976 19162
= 1 18753
spec 8357 5 8500
subst 19164 19159 19150 19165 19162
subst 19151 19159 19157 19163 19166
subst 19151 19157 19152 19158 19167
subst 19151 19152 18207 19156 19168
= 19129 793
refl 83
law 19171
subst 19170 59 64 7782 19172
subst 19140 19150 18207 19169 19173
subst 19140 18207 16883 19149 19174
refl 19128
law 19176
subst 19139 83 16883 19175 19177
subst 19131 19132 900 19138 19178
spec 17274 59 17275
subst 19127 19128 900 19179 19180
gen 19181
gen 19182
gen 19183
gen 19184
mp 905 19125 19185
intro 19186
* 17 17860
s 19188
= 9579 19189
imp 19190 89
all 19191
imp 19192 89
s 59
* 6 19194
= 19195 891
spec 19191 19194 3062
s 64
* 208 19198
* 1 1
* 1 19200
s 19201
= 19199 19202
* 6 5
s 19204
* 13633 19205
= 19206 1
+ 19200 19201
+ 19200 19208
+ 19200 19209
+ 1 19210
+ 1 19211
+ 1 19212
+ 51 19213
+ 51 19214
* 208 208
* 208 19216
s 19217
* 6 6
* 6 19219
s 19220
= 1 19221
= 19221 1
+ 19214 51
+ 889 890
+ 889 19225
+ 889 19226
+ 5 19227
+ 5 19228
+ 5 19229
+ 51 19230
+ 19231 51
= 19232 1
+ 19213 51
+ 51 19234
+ 19230 51
+ 51 19236
= 19237 445
= 19236 1
+ 51 19212
+ 1 19240
spec 17395 19212 17397
+ 19212 51
+ 1 19243
+ 19229 51
+ 5 19245
= 19246 8
= 19245 1
+ 51 19211
+ 1 19249
spec 17395 19211 17397
+ 19211 51
+ 1 19252
+ 19228 51
+ 5 19254
= 19255 8
= 19254 1
+ 51 19210
+ 1 19258
spec 17395 19210 17397
+ 19210 51
+ 1 19261
+ 19227 51
+ 5 19263
= 19264 8
= 19263 1
+ 51 19209
+ 19200 19267
+ 889 445
+ 889 1
+ 51 19270
= 19269 19271
+ 17860 8
+ 17860 1
+ 5 19274
= 19273 19275
all 19276
spec 34 19200 3062
spec 19277 51 19278
spec 19272 19209 19279
+ 19209 51
+ 19200 19281
+ 19226 51
+ 889 19283
= 19284 19270
= 19283 1
+ 51 19208
+ 19200 19287
spec 19272 19208 19279
+ 19208 51
+ 19200 19290
+ 19225 51
+ 889 19292
= 19293 19270
= 19292 1
+ 51 19201
+ 19200 19296
spec 19272 19201 19279
+ 19201 51
+ 19200 19299
+ 890 51
+ 889 19301
= 19302 19270
+ 890 1
+ 1 890
= 19304 19305
spec 15 19201 3062
spec 19306 51 19307
refl 19300
law 19309
subst 19303 19299 19296 19308 19310
+ 19225 1
+ 889 19304
= 19312 19313
+ 17860 5
+ 19315 1
= 19316 19273
all 19317
spec 23 19200 3062
spec 19318 19201 19319
spec 19314 51 19320
subst 19295 19300 19297 19311 19321
subst 19295 19297 19287 19298 19322
refl 19291
law 19324
subst 19294 19290 19287 19323 19325
+ 19226 1
+ 889 19312
= 19327 19328
spec 19318 19208 19319
spec 19329 51 19330
subst 19286 19291 19288 19326 19331
subst 19286 19288 19267 19289 19332
refl 19282
law 19334
subst 19285 19281 19267 19333 19335
+ 19227 1
+ 889 19327
= 19337 19338
spec 19318 19209 19319
spec 19339 51 19340
subst 19266 19282 19268 19336 19341
subst 19266 19268 19258 19280 19342
refl 19262
law 19344
subst 19265 19261 19258 19343 19345
+ 19228 1
+ 5 19337
= 19347 19348
spec 22 19210 15929
spec 19349 51 19350
subst 19257 19262 19259 19346 19351
subst 19257 19259 19249 19260 19352
refl 19253
law 19354
subst 19256 19252 19249 19353 19355
+ 19229 1
+ 5 19347
= 19357 19358
spec 22 19211 15929
spec 19359 51 19360
subst 19248 19253 19250 19356 19361
subst 19248 19250 19240 19251 19362
refl 19244
law 19364
subst 19247 19243 19240 19363 19365
+ 19230 1
+ 5 19357
= 19367 19368
spec 22 19212 15929
spec 19369 51 19370
subst 19239 19244 19241 19366 19371
subst 19239 19241 19214 19242 19372
refl 19235
law 19374
subst 19238 19234 19214 19373 19375
+ 19231 1
+ 51 19367
= 19377 19378
spec 17909 19213 17910
spec 19379 51 19380
subst 19233 19235 19215 19376 19381
s 19214
= 1 19232
+ 19214 0
s 19385
+ 19231 0
s 19387
= 19388 208
add0 19214
law 19390
refl 19386
law 19392
subst 19389 19385 19214 19391 19393
addS 19214 0
law 19395
subst 19233 19386 19383 19394 19396
refl 19224
law 19398
subst 19384 19224 19383 19397 19399
= 19221 208
= 19220 1
+ 1 19200
+ 1 19403
+ 51 19404
* 445 19405
+ 5 889
+ 5 19407
+ 51 19408
* 16137 19409
= 19410 1
+ 1 19209
+ 19405 19412
+ 5 19226
+ 19409 19414
= 19415 1
+ 19404 19412
+ 51 19417
+ 19408 19414
+ 51 19419
= 19420 445
= 19419 1
+ 19403 19412
+ 1 19423
+ 19407 19414
+ 5 19425
= 19426 8
= 19425 1
+ 19200 19412
+ 1 19429
+ 889 19414
+ 5 19431
= 19432 8
+ 889 8
+ 5 19270
= 19434 19435
spec 19277 1 19278
spec 19436 19209 19437
refl 19430
law 19439
subst 19433 19429 19211 19438 19440
+ 19407 1
= 19442 19435
spec 22 19200 15929
spec 19443 19412 19444
subst 19428 19430 19212 19441 19445
refl 19424
law 19447
subst 19427 19423 19212 19446 19448
+ 19408 1
+ 5 19442
= 19450 19451
spec 22 19403 15929
spec 19452 19412 19453
subst 19422 19424 19213 19449 19454
refl 19418
law 19456
subst 19421 19417 19213 19455 19457
+ 19409 1
+ 51 19450
= 19459 19460
spec 17909 19404 17910
spec 19461 19412 19462
subst 19416 19418 19214 19458 19463
* 51 19405
* 1 19405
+ 19465 19466
* 51 19409
* 5 19409
+ 19468 19469
= 19470 1
+ 19405 19466
+ 19409 19469
= 19473 19459
= 19469 1
* 1 19404
+ 52 19476
* 5 19408
+ 1962 19478
= 19479 1
+ 1 19476
+ 5 19478
= 19482 8
= 19478 1
* 1 19403
+ 19200 19485
* 5 19407
+ 889 19487
= 19488 19270
* 5 8
+ 889 59
= 19490 19491
spec 73 1 16030
spec 19492 19200 19493
refl 19486
law 19495
subst 19489 19485 19208 19494 19496
spec 19492 19403 19493
subst 19484 19486 19209 19497 19498
refl 19481
law 19500
subst 19483 19476 19209 19499 19501
+ 1 19478
= 19479 19503
refl 19477
law 19505
subst 19504 52 1 4454 19506
subst 19480 19481 19412 19502 19507
spec 16044 19404 16045
subst 19475 19477 19412 19508 19509
refl 19472
law 19511
subst 19474 19466 19412 19510 19512
+ 1 19469
= 19470 19514
= 19468 1
* 51 19404
+ 7273 19517
* 51 19408
+ 7273 19519
= 19520 1
+ 51 19517
+ 51 19519
= 19523 445
= 19519 1
* 51 19403
+ 55 19526
* 51 19407
+ 373 19528
= 19529 1
+ 1 19526
+ 5 19528
= 19532 8
= 19528 1
* 51 19200
+ 55 19535
* 51 889
+ 373 19537
= 19538 1
+ 1 19535
+ 5 19537
= 19541 8
spec 56 19200 3062
refl 19540
law 19544
subst 19542 19535 19200 19543 19545
+ 1 19537
= 19538 19547
refl 19536
law 19549
subst 19548 55 1 11872 19550
subst 19539 19540 19403 19546 19551
spec 17363 1 17364
spec 17362 19200 19553
subst 19534 19536 19403 19552 19554
refl 19531
law 19556
subst 19533 19526 19403 19555 19557
+ 1 19528
= 19529 19559
refl 19527
law 19561
subst 19560 55 1 11872 19562
subst 19530 19531 19404 19558 19563
spec 17362 19403 19553
subst 19525 19527 19404 19564 19565
refl 19522
law 19567
subst 19524 19517 19404 19566 19568
+ 1 19519
= 19520 19570
refl 19518
law 19572
subst 19571 7273 51 7274 19573
subst 19521 19522 19405 19569 19574
spec 18034 19404 18035
subst 19516 19518 19405 19575 19576
refl 19467
law 19578
subst 19515 19465 19405 19577 19579
subst 19471 19472 19413 19513 19580
spec 16141 1 16142
spec 16140 19405 19582
subst 19411 19467 19413 19581 19583
subst 19411 19413 19214 19464 19584
* 445 19216
* 16137 19219
= 19587 16138
= 19219 1
* 445 445
* 16137 16137
= 19591 1
+ 445 19403
spec 17908 19403 18465
* 1 445
+ 18032 19595
* 51 16137
* 5 16137
+ 19597 19598
= 19599 1
+ 445 19595
+ 16137 19598
= 19602 17907
= 19598 1
+ 52 19200
+ 1962 889
+ 1 889
= 19606 19607
refl 19605
law 19609
subst 19608 52 1 4454 19610
spec 16044 1 16045
subst 19604 19605 19403 19611 19612
refl 19601
law 19614
subst 19603 19595 19403 19613 19615
+ 1 19598
= 19599 19617
= 19597 1
+ 7273 373
= 19620 1
+ 51 55
+ 51 373
= 19623 445
refl 19622
law 19625
subst 19624 55 1 11872 19626
+ 1 373
= 19620 19628
refl 18033
law 19630
subst 19629 7273 51 7274 19631
subst 19621 19622 445 19627 19632
spec 18034 1 18035
subst 19619 18033 445 19633 19634
refl 19596
law 19636
subst 19618 18032 445 19635 19637
subst 19600 19601 19593 19616 19638
spec 16140 445 19582
subst 19592 19596 19593 19639 19640
subst 19592 19593 19405 19594 19641
* 445 208
* 16137 6
= 19644 16138
refl 19643
law 19646
subst 19645 208 445 18488 19647
* 1 6
= 19219 19649
refl 19216
law 19651
subst 19650 208 445 18488 19652
subst 19589 19643 19590 19648 19653
subst 19589 19590 19405 19642 19654
refl 19586
law 19656
subst 19588 19216 19405 19655 19657
* 1 19219
= 19220 19659
refl 19217
law 19661
subst 19660 208 445 18488 19662
subst 19402 19586 19406 19658 19663
subst 19402 19406 19214 19585 19664
refl 19218
law 19666
subst 19401 19217 19214 19665 19667
subst 19223 19383 19224 19400 19668
subst 19223 19224 19215 19382 19669
subst 19222 19218 19215 19670 19667
+ 51 445
+ 51 19403
* 19672 19673
+ 51 16137
+ 51 19407
* 19675 19676
= 19677 1
+ 1 19412
+ 51 19679
+ 19673 19680
+ 5 19414
+ 51 19682
+ 19676 19683
= 19684 1
+ 19403 19680
+ 51 19686
+ 19407 19683
+ 51 19688
= 19689 445
= 19688 1
+ 19200 19680
+ 1 19692
+ 889 19683
+ 5 19694
= 19695 8
= 19694 1
+ 19200 19679
+ 51 19698
+ 889 19682
+ 51 19700
= 19701 445
= 19700 1
spec 19436 19412 19437
subst 19703 19430 19212 19441 19704
refl 19699
law 19706
subst 19702 19698 19212 19705 19707
spec 19272 19679 19279
subst 19697 19699 19240 19708 19709
refl 19693
law 19711
subst 19696 19692 19240 19710 19712
spec 19443 19680 19444
subst 19691 19693 19241 19713 19714
subst 19691 19241 19214 19242 19715
refl 19687
law 19717
subst 19690 19686 19214 19716 19718
+ 19676 1
+ 51 19442
= 19720 19721
spec 17909 19403 17910
spec 19722 19680 19723
subst 19685 19687 19215 19719 19724
* 51 19673
* 445 19673
+ 19726 19727
* 51 19676
* 16137 19676
+ 19729 19730
= 19731 1
+ 19673 19727
+ 19676 19730
= 19734 19720
= 19730 1
+ 1 19208
+ 19673 19737
+ 5 19225
+ 19676 19739
= 19740 1
+ 19403 19737
+ 51 19742
+ 19407 19739
+ 51 19744
= 19745 445
= 19744 1
+ 19200 19737
+ 1 19748
+ 889 19739
+ 5 19750
= 19751 8
spec 19436 19208 19437
refl 19749
law 19754
subst 19752 19748 19412 19753 19755
spec 19443 19737 19444
subst 19747 19749 19679 19756 19757
refl 19743
law 19759
subst 19746 19742 19679 19758 19760
spec 19722 19737 19723
subst 19741 19743 19680 19761 19762
* 1 19673
+ 19726 19764
* 5 19676
+ 19729 19766
= 19767 1
+ 19673 19764
+ 19676 19766
= 19770 19720
= 19766 1
+ 52 19485
+ 1962 19487
= 19774 1
+ 1 19485
+ 5 19487
= 19777 8
refl 19776
law 19779
subst 19778 19485 19208 19494 19780
+ 1 19487
= 19774 19782
refl 19773
law 19784
subst 19783 52 1 4454 19785
subst 19775 19776 19737 19781 19786
spec 16044 19403 16045
subst 19772 19773 19737 19787 19788
refl 19769
law 19790
subst 19771 19764 19737 19789 19791
+ 1 19766
= 19767 19793
= 19729 1
+ 7273 19526
+ 7273 19528
= 19797 1
+ 51 19526
+ 51 19528
= 19800 445
refl 19799
law 19802
subst 19801 19526 19403 19555 19803
= 19797 19559
refl 19796
law 19806
subst 19805 7273 51 7274 19807
subst 19798 19799 19673 19804 19808
spec 18034 19403 18035
subst 19795 19796 19673 19809 19810
refl 19765
law 19812
subst 19794 19726 19673 19811 19813
subst 19768 19769 19738 19792 19814
spec 16140 19673 19582
subst 19736 19765 19738 19815 19816
subst 19736 19738 19680 19763 19817
refl 19733
law 19819
subst 19735 19727 19680 19818 19820
+ 1 19730
= 19731 19822
refl 19728
law 19824
subst 19823 19726 19673 19811 19825
subst 19732 19733 19681 19821 19826
* 19675 1
+ 55 16138
= 19828 19829
spec 16141 445 16142
spec 19830 19673 19831
subst 19678 19728 19681 19827 19832
subst 19678 19681 19215 19725 19833
* 208 1
s 19835
* 19672 19836
* 19675 19205
= 19838 19828
= 19205 1
+ 19403 51
+ 19407 51
= 19842 1
+ 51 19200
+ 1 19844
spec 17395 19200 17397
+ 19200 51
+ 1 19847
+ 889 51
+ 5 19849
= 19850 8
= 19270 19607
spec 15 19200 3062
spec 19852 51 19853
refl 19848
law 19855
subst 19851 19847 19844 19854 19856
spec 19443 51 19444
subst 19843 19848 19845 19857 19858
subst 19843 19845 19673 19846 19859
s 19403
= 1 19842
+ 19403 0
s 19863
+ 19407 0
s 19865
= 19866 208
add0 19403
law 19868
refl 19864
law 19870
subst 19867 19863 19403 19869 19871
addS 19403 0
law 19873
subst 19843 19864 19861 19872 19874
refl 19841
law 19876
subst 19862 19841 19861 19875 19877
= 19205 208
= 19204 1
* 445 1
* 16137 5
= 19882 1
+ 55 19200
+ 373 889
= 19885 19607
refl 19884
law 19887
subst 19886 55 1 11872 19888
spec 16140 1 19582
subst 19883 19884 19403 19889 19890
= 19204 64
refl 19835
law 19893
subst 19892 208 445 18488 19894
subst 19880 19881 19403 19891 19895
refl 19836
law 19897
subst 19879 19835 19403 19896 19898
subst 19840 19861 19841 19878 19899
subst 19840 19841 19673 19860 19900
refl 19837
law 19902
subst 19839 19836 19673 19901 19903
* 1 19205
= 19206 19905
s 208
= 13633 1
+ 445 51
+ 16137 51
= 19910 1
+ 51 18469
+ 51 18443
= 19913 445
refl 19912
law 19915
subst 19914 18469 445 18471 19916
spec 17908 51 18465
subst 19911 19912 19672 19917 19918
s 445
= 1 19910
+ 445 0
s 19922
+ 16137 0
s 19924
= 19925 208
add0 445
law 19927
refl 19923
law 19929
subst 19926 19922 445 19928 19930
addS 445 0
law 19932
subst 19911 19923 19920 19931 19933
refl 19909
law 19935
subst 19921 19909 19920 19934 19936
= 13633 208
refl 19907
law 19939
subst 19938 208 445 18488 19940
subst 19908 19920 19909 19937 19941
subst 19908 19909 19672 19919 19942
* 19907 19836
refl 19944
law 19945
subst 19906 19907 19672 19943 19946
subst 19207 19837 19674 19904 19947
subst 19207 19674 19215 19834 19948
subst 19207 19215 19218 19671 19949
subst 19203 208 5 11685 19950
mp 19196 19197 19951
intro 19952
mp 19193 3062 19953
intro 19954
gen 19955
mp 211 11678 19956
intro 19957
dne 19958
intro 19959
gen 19960
mp 897 19187 19961
intro 19962
spec 213 1 3062
mp 207 19964 3669
intro 19965
gen 19966
mp 888 19963 19967
intro 19968
= 8 276
imp 19970 89
all 19971
imp 19972 89
imp 19973 634
imp 756 19974
all 19975
imp 19976 876
imp 19977 89
imp 19978 89
imp 756 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 884 19984
all 19985
imp 1433 634
imp 756 19987
all 19988
imp 19989 215
imp 19990 89
imp 19991 89
imp 756 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
ind 884
= 59 183
imp 19999 89
all 20000
imp 20001 89
imp 1433 20002
imp 756 20003
all 20004
imp 117 89
imp 20005 20006
imp 20007 89
imp 20008 89
imp 449 20009
imp 20010 89
spec 19995 208 3062
mp 449 3062 18412
= 445 0
imp 20014 89
all 20015
imp 20016 89
spec 196 0 3062
spec 4430 1 4431
spec 4429 0 20019
mp 756 20020 3062
mp 1433 20021 3062
mp 20017 20018 20022
intro 20023
dne 20024
intro 20025
intro 20026
gen 20027
mp 20005 3062 20028
mp 117 20029 15303
intro 20030
mp 20008 20013 20031
intro 20032
mp 20011 20012 20033
intro 20034
mp 19997 19998 20035
= 8 253
imp 20037 89
all 20038
imp 20039 89
imp 20040 634
imp 756 20041
all 20042
imp 1081 89
imp 20043 20044
imp 20045 89
imp 20046 89
imp 756 20047
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
* 5 183
= 445 20053
imp 20054 89
all 20055
imp 20056 89
* 17 276
= 59 20058
imp 20059 89
all 20060
imp 20061 89
imp 19973 20062
imp 756 20063
all 20064
= 128 20053
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
imp 20065 20070
imp 20071 89
imp 20072 89
imp 20057 20073
imp 20074 89
spec 20050 19649 3062
spec 858 6 4568
mp 756 20077 3062
spec 449 5 3062
mp 9859 20078 20079
mp 20057 3062 20080
= 1 183
imp 20082 89
spec 7874 183 7876
imp 913 638
imp 756 20085
spec 20086 1 3062
mp 756 20087 3062
spec 620 17 8653
spec 224 183 17741
mp 19973 20090 3062
mp 20083 20091 3062
mp 293 20089 20092
mp 872 20088 20093
mp 634 20084 20094
mp 20062 3062 20095
intro 20096
= 64 20053
spec 20060 5 3062
= 2221 20058
subst 706 1 183 3062 3272
* 1 276
= 281 20102
spec 66 183 3062
spec 20103 5 20104
subst 20100 183 1 20101 20105
mp 20098 20099 20106
intro 20107
mp 20062 3062 20108
intro 20109
mp 20083 20097 20110
intro 20111
dne 20112
intro 20113
intro 20114
gen 20115
mp 20065 3062 20116
= 8 20053
imp 20118 89
all 20119
imp 20120 89
spec 14480 1 14481
spec 15461 19649 20122
mp 136 20123 3062
spec 762 1 3062
spec 761 6 20125
mp 9859 20126 20079
mp 20121 20124 20127
mp 20069 20117 20128
intro 20129
mp 20072 20081 20130
intro 20131
mp 20075 20076 20132
intro 20133
intro 20134
mp 136 3062 3062
intro 20136
intro 20137
mp 877 3062 20138
intro 20139
dne 20140
mp 136 20135 20141
intro 20142
mp 875 3062 3062
intro 20144
intro 20145
mp 877 3062 20146
intro 20147
dne 20148
mp 875 20143 20149
intro 20150
mp 878 3062 3062
intro 20152
intro 20153
mp 880 3062 20154
intro 20155
dne 20156
mp 878 20151 20157
intro 20158
mp 880 3062 3873
intro 20160
dne 20161
mp 756 20159 20162
intro 20163
mp 881 20164 3062
mp 20052 3062 20165
intro 20166
gen 20167
mp 883 3062 20168
intro 20169
dne 20170
intro 20171
gen 20172
mp 19986 20036 20173
gen 20174
mp 886 19969 20175
intro 20176
= 1582 898
imp 20178 89
all 20179
imp 20180 89
* 127 64
= 20182 69
spec 20179 64 3062
* 142 5784
= 20185 1
* 793 5
* 1580 17
= 20188 2221
refl 20187
law 20190
subst 20189 793 17 3062 20191
= 1 20188
spec 8472 5 8473
subst 20193 20187 20182 20194 20191
subst 20186 20187 69 20192 20195
mp 20183 20184 20196
intro 20197
mp 20181 3062 20198
intro 20199
gen 20200
mp 796 3062 20201
intro 20202
dne 20203
intro 20204
gen 20205
gen 20206
gen 20207
mp 868 20177 20208
intro 20209
+ 7273 1
= 20211 69
imp 20212 89
all 20213
imp 20214 89
= 445 7273
imp 20216 89
all 20217
imp 20218 89
= 20211 5
imp 20220 89
all 20221
imp 20222 89
imp 20223 756
imp 20219 20224
spec 4430 7273 4431
spec 20225 59 20226
= 51 7273
imp 4461 756
spec 125 51 3062
spec 20229 7273 20230
= 1 7273
refl 7273
law 20233
subst 20232 7273 51 7274 20234
mp 20228 20231 20235
mp 20219 20227 20236
= 20211 163
imp 20238 89
all 20239
imp 20240 89
imp 756 20241
imp 1019 20242
= 15517 1580
imp 20244 89
all 20245
imp 20246 89
imp 123 20247
imp 909 20248
all 20249
spec 15532 5 15533
spec 20250 51 20251
spec 20243 1 20252
mp 852 20253 3062
mp 756 20254 3062
mp 20215 20237 20255
intro 20256
intro 20257
gen 20258
gen 20259
mp 860 20210 20260
intro 20261
= 51 380
imp 20263 89
all 20264
imp 20265 89
imp 20266 89
imp 378 20267
imp 20268 89
= 51 315
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
imp 313 20274
imp 20275 89
s 7366
+ 20277 1
= 20278 398
imp 20279 89
all 20280
imp 20281 89
+ 403 7366
= 51 20283
imp 20284 89
all 20285
imp 20286 89
imp 20287 89
imp 20282 20288
imp 20289 89
imp 20276 20290
imp 391 20291
all 20292
all 20293
imp 20269 89
imp 20294 20295
imp 20296 89
imp 20297 89
imp 20269 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
spec 845 51 3062
s 7273
= 372 20305
imp 20306 89
all 20307
imp 20308 89
* 1 20305
+ 20310 51
= 51 20311
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 20309 20316
imp 20317 89
* 183 51
s 20319
= 7 20320
imp 20321 89
all 20322
imp 20323 89
* 1 20320
+ 20325 5
= 51 20326
imp 20327 89
all 20328
imp 20329 89
imp 20330 89
imp 20324 20331
imp 20332 89
s 1937
+ 20334 1
* 396 51
s 20336
= 20335 20337
imp 20338 89
all 20339
imp 20340 89
* 1 20337
+ 20342 1937
= 51 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
imp 20341 20348
imp 20349 89
imp 20333 20350
imp 391 20351
all 20352
all 20353
imp 20318 89
imp 20354 20355
imp 20356 89
imp 20357 89
imp 20318 20358
imp 20359 89
spec 20301 51 3062
+ 371 0
= 20362 20305
spec 20307 0 3062
= 20362 1
+ 51 51
= 1 20305
= 20305 1
= 1 20366
= 20366 1
+ 51 0
s 20371
= 20372 208
add0 51
law 20374
refl 20372
law 20376
subst 20373 20371 51 20375 20377
addS 51 0
law 20379
subst 20370 20372 371 20378 20380
refl 20366
law 20382
subst 20369 20366 371 20381 20383
= 20305 208
refl 20305
law 20386
subst 20385 7273 51 7274 20387
subst 20368 371 20366 20384 20388
subst 20367 20305 20366 20389 20387
+ 20366 0
add0 20366
law 20392
= 20362 18474
refl 20362
law 20395
subst 20394 371 20366 20384 20396
subst 20365 20391 20366 20393 20397
subst 20365 20366 20305 20390 20398
mp 20363 20364 20399
intro 20400
mp 20309 3062 20401
* 0 20305
+ 20403 51
= 51 20404
spec 20313 0 3062
= 1 20404
= 20404 1
+ 0 51
spec 3 51 3062
= 20404 18469
= 20403 1
* 0 20366
spec 49 20366 3062
= 20403 48
refl 20403
law 20416
subst 20415 20305 20366 20389 20417
subst 20412 20413 0 20414 20418
refl 20404
law 20420
subst 20411 20403 0 20419 20421
subst 20408 20409 51 20410 20422
subst 20407 20404 51 20423 20421
mp 20405 20406 20424
intro 20425
mp 20315 20402 20426
intro 20427
mp 20318 3062 20428
mp 20354 3062 14731
mp 20318 20430 20428
intro 20431
mp 20357 20429 20432
intro 20433
mp 20360 20361 20434
intro 20435
mp 20303 20304 20436
intro 20437
gen 20438
mp 848 20262 20439
intro 20440
mp 679 6766 3062
mp 645 3062 3062
intro 20443
intro 20444
mp 647 20442 20445
intro 20446
dne 20447
mp 644 20448 11548
intro 20449
dne 20450
mp 634 3062 20451
intro 20452
mp 678 3062 3062
intro 20454
intro 20455
mp 682 3062 20456
intro 20457
dne 20458
mp 677 20459 3062
subst 706 1 51 20460 3272
subst 638 51 1 20461 8008
mp 634 3062 20462
intro 20463
mp 679 20453 20464
intro 20465
dne 20466
intro 20467
gen 20468
gen 20469
mp 816 20441 20470
intro 20471
imp 669 712
spec 808 5 3062
spec 20473 1 20474
mp 648 20475 20442
intro 20476
gen 20477
intro 20478
gen 20479
mp 813 20472 20480
intro 20481
spec 791 1 3062
mp 788 3062 3062
intro 20484
intro 20485
mp 790 20483 20486
intro 20487
dne 20488
mp 630 3326 3062
mp 249 20490 3062
imp 801 704
imp 2038 20492
spec 804 5 6811
spec 20493 17 20494
mp 634 20495 3062
mp 2038 20496 3062
mp 638 20491 20497
intro 20498
intro 20499
intro 20500
gen 20501
mp 783 3327 20502
intro 20503
mp 786 20489 20504
intro 20505
mp 642 3062 3062
intro 20507
intro 20508
mp 644 3062 20509
intro 20510
dne 20511
mp 642 20506 20512
intro 20513
mp 644 3062 11548
intro 20515
dne 20516
mp 634 20514 20517
intro 20518
mp 647 3062 20445
intro 20520
dne 20521
mp 645 20519 20522
intro 20523
mp 647 3062 3329
intro 20525
dne 20526
mp 630 20524 20527
intro 20528
mp 648 20529 3062
intro 20530
gen 20531
gen 20532
mp 809 20482 20533
intro 20534
= 8471 17
spec 6802 59 3062
* 255 69
= 20538 1
* 8189 5
= 20540 1
= 20540 64
refl 8233
law 20543
subst 20542 1580 127 3062 20544
subst 20541 793 17 3062 20545
= 1 20540
* 255 70
= 8190 20548
spec 16473 5 16474
spec 20549 1 20550
subst 20547 8233 8471 20551 20544
subst 20539 8233 17 20546 20552
mp 20536 20537 20553
intro 20554
mp 6804 3062 20555
intro 20556
gen 20557
mp 796 3062 20558
intro 20559
dne 20560
mp 6438 3062 20561
intro 20562
gen 20563
mp 796 3062 20564
intro 20565
dne 20566
intro 20567
intro 20568
gen 20569
gen 20570
gen 20571
mp 806 20535 20572
intro 20573
mp 711 3062 3329
intro 20575
dne 20576
mp 630 3062 20577
mp 634 6755 3062
mp 630 20579 3062
mp 249 20580 3062
mp 1950 20581 3062
intro 20582
intro 20583
intro 20584
gen 20585
mp 783 20578 20586
intro 20587
intro 20588
mp 787 3062 20589
spec 778 1 3062
mp 630 20591 3062
mp 713 20592 3062
imp 964 639
imp 630 20594
spec 20595 1 3062
mp 630 20596 3062
mp 249 20597 3062
mp 634 20598 3062
intro 20599
mp 249 3062 3062
intro 20601
intro 20602
mp 769 3062 20603
intro 20604
dne 20605
mp 249 20600 20606
intro 20607
mp 769 3062 3329
intro 20609
dne 20610
mp 630 20608 20611
intro 20612
mp 770 3062 3062
intro 20614
intro 20615
mp 772 3062 20616
intro 20617
dne 20618
mp 770 20613 20619
intro 20620
mp 772 3062 11548
intro 20622
dne 20623
mp 634 20621 20624
intro 20625
mp 773 20626 3062
mp 89 3062 20627
intro 20628
gen 20629
mp 775 20593 20630
intro 20631
dne 20632
intro 20633
dne 20634
intro 20635
mp 783 3062 3062
intro 20637
intro 20638
mp 785 3062 20639
intro 20640
dne 20641
mp 783 20636 20642
intro 20643
mp 785 3062 3329
intro 20645
dne 20646
mp 630 20644 20647
intro 20648
mp 786 20649 3062
intro 20650
mp 788 20590 20651
intro 20652
gen 20653
mp 792 20574 20654
intro 20655
spec 739 1 3062
mp 630 20657 3062
mp 713 20658 3062
imp 964 89
imp 630 20660
imp 20661 89
imp 20662 89
imp 638 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
spec 20666 1 3062
imp 4462 630
imp 756 20670
spec 225 51 3062
spec 20671 1 20672
spec 751 1 3062
spec 750 5 20674
mp 634 20675 3062
= 0 5
spec 3663 5 3664
spec 4427 5 4432
mp 4425 20679 4434
mp 722 20680 3062
mp 852 20678 20681
mp 20677 20682 6005
intro 20683
mp 748 20676 20684
mp 206 20685 9778
intro 20686
mp 3662 9777 20687
mp 756 20673 20688
refl 51
law 20690
subst 441 51 1 3062 20691
mp 441 3062 20692
intro 20693
mp 4462 20689 20694
mp 630 3062 20695
spec 224 5 17741
mp 748 11818 20684
mp 219 20697 20698
mp 728 20699 3062
mp 249 20696 20700
intro 20701
mp 770 11546 20702
intro 20703
mp 773 20669 20704
intro 20705
intro 20706
mp 728 3062 3062
intro 20708
intro 20709
mp 730 3062 20710
intro 20711
dne 20712
mp 728 20707 20713
intro 20714
mp 705 3062 3062
intro 20716
intro 20717
mp 730 3062 20718
intro 20719
dne 20720
mp 705 20715 20721
intro 20722
mp 731 3062 3062
intro 20724
intro 20725
mp 733 3062 20726
intro 20727
dne 20728
mp 731 20723 20729
intro 20730
mp 733 3062 11548
intro 20732
dne 20733
mp 634 20731 20734
intro 20735
mp 734 20736 3062
mp 20668 3062 20737
intro 20738
gen 20739
mp 736 20659 20740
intro 20741
dne 20742
intro 20743
intro 20744
gen 20745
mp 779 20656 20746
intro 20747
= 9003 17
imp 20749 89
all 20750
imp 20751 89
= 128 163
imp 20753 89
all 20754
imp 20755 89
= 143 161
imp 20757 89
all 20758
imp 20759 89
= 162 5
imp 20761 89
all 20762
imp 20763 89
imp 20764 1081
imp 20760 20765
spec 14480 70 14481
spec 20766 5 20767
= 143 1580
imp 20769 89
all 20770
imp 20771 89
imp 756 20772
spec 762 17 3062
spec 20773 1 20774
mp 756 20775 9781
mp 20756 20768 20776
imp 10233 20764
spec 125 70 3062
spec 20778 5 20779
mp 701 20780 3062
mp 20752 20777 20781
intro 20782
= 163 793
subst 20784 1 0 3062 7978
subst 10233 9043 0 9059 20785
subst 1692 70 0 20786 10246
mp 747 3062 20787
intro 20788
mp 207 20783 20789
mp 132 3062 20790
intro 20791
gen 20792
mp 703 3062 20793
intro 20794
dne 20795
intro 20796
intro 20797
gen 20798
gen 20799
mp 767 20748 20800
intro 20801
+ 7889 1
= 20803 69
imp 20804 89
all 20805
imp 20806 89
= 25 7889
imp 20808 89
all 20809
imp 20810 89
= 128 7289
imp 20812 89
all 20813
imp 20814 89
+ 7289 1
= 20816 5
imp 20817 89
all 20818
imp 20819 89
imp 20820 136
imp 20815 20821
spec 15462 1962 15463
spec 20822 59 20823
= 5 1962
imp 1692 136
spec 125 5 3062
spec 20826 1962 20827
= 1 7889
refl 1962
law 20830
subst 20829 1962 5 12447 20831
mp 20825 20828 20832
mp 20811 20824 20833
= 20816 163
imp 20835 89
all 20836
imp 20837 89
imp 756 20838
imp 8545 20839
= 162 1580
imp 20841 89
all 20842
imp 20843 89
imp 123 20844
imp 15506 20845
all 20846
= 9104 163
imp 20848 89
all 20849
imp 20850 89
imp 123 20851
imp 5039 20852
all 20853
all 20854
spec 172 5 3062
spec 20855 5 20856
spec 20847 51 20857
spec 20840 1 20858
mp 8541 20859 8563
mp 756 20860 3062
mp 20807 20834 20861
intro 20862
gen 20863
gen 20864
mp 763 20802 20865
intro 20866
mp 206 3062 11845
intro 20868
intro 20869
intro 20870
gen 20871
gen 20872
mp 752 20867 20873
intro 20874
spec 49 1 3062
= 1 9253
refl 48
law 20878
subst 20877 48 5 3062 20879
subst 1692 48 0 20876 20880
mp 747 3062 20881
intro 20882
gen 20883
mp 743 3062 20884
intro 20885
dne 20886
intro 20887
gen 20888
mp 746 20875 20889
intro 20890
imp 1480 89
imp 20892 89
imp 705 20893
imp 20894 89
imp 20895 89
imp 638 20896
imp 20897 89
imp 20898 89
all 20899
imp 20900 89
spec 20899 1 3062
mp 728 20716 3062
intro 20903
mp 731 11546 20904
intro 20905
mp 734 20902 20906
intro 20907
mp 20901 3062 20908
intro 20909
dne 20910
intro 20911
intro 20912
gen 20913
mp 709 3327 20914
intro 20915
mp 712 3062 20916
intro 20917
dne 20918
intro 20919
intro 20920
gen 20921
mp 740 20891 20922
intro 20923
imp 1693 713
imp 690 20925
imp 801 20926
spec 717 5 3062
spec 20927 1 20928
mp 704 20929 3062
= 51 5
spec 4463 5 4464
mp 722 20932 3062
subst 1480 5 51 3062 4566
mp 20931 20933 20934
intro 20935
mp 679 20930 20936
imp 3305 1693
spec 204 5 3062
spec 20938 1 20939
mp 201 20940 3062
mp 202 20937 20941
intro 20942
intro 20943
intro 20944
gen 20945
gen 20946
mp 727 20924 20947
intro 20948
mp 709 3062 3062
intro 20950
intro 20951
mp 711 3062 20952
intro 20953
dne 20954
spec 708 5 20955
mp 704 20956 3062
mp 679 20957 3062
mp 119 3062 20958
intro 20959
intro 20960
intro 20961
intro 20962
gen 20963
gen 20964
mp 718 20949 20965
intro 20966
mp 722 3363 3062
mp 201 20968 3062
mp 2038 20969 3062
intro 20970
mp 669 20971 3260
intro 20972
mp 623 3309 20973
mp 219 3062 20974
intro 20975
subst 872 51 1 3273 20681
mp 219 3062 20977
intro 20978
mp 690 20976 20979
intro 20980
dne 20981
intro 20982
gen 20983
intro 20984
intro 20985
gen 20986
gen 20987
mp 700 20967 20988
intro 20989
spec 675 1 3062
spec 674 1 20991
mp 756 20673 9781
mp 4462 20993 20694
mp 630 20992 20994
mp 92 20995 11782
imp 694 89
all 20997
imp 20998 89
spec 20997 1 3062
mp 677 3062 3062
intro 21001
dne 21002
intro 21003
mp 678 3062 21004
mp 680 21005 11784
intro 21006
mp 683 21000 21007
intro 21008
mp 20999 3062 21009
intro 21010
gen 21011
mp 650 20996 21012
intro 21013
dne 21014
mp 686 3062 21015
intro 21016
* 371 1
= 21018 5
imp 21019 89
all 21020
imp 21021 89
= 372 371
imp 21023 89
all 21024
imp 21025 89
spec 674 371 20991
spec 107 371 3062
mp 21026 21027 21028
* 371 0
= 21030 0
= 21018 0
imp 21032 89
spec 21033 0 3062
= 21030 1
* 20366 0
mul0 20366
law 21037
* 1 0
= 21030 21039
refl 21030
law 21041
subst 21040 371 20366 20384 21042
subst 21035 21036 0 21038 21043
mp 21031 21034 21044
intro 21045
subst 21022 0 1 3667 21046
mp 21022 21029 21047
mp 650 21048 21012
intro 21049
dne 21050
mp 686 3062 21051
intro 21052
mp 207 21017 21053
intro 21054
dne 21055
mp 686 3062 21056
intro 21057
= 51 51
imp 441 21059
= 7 51
imp 21061 89
all 21062
imp 21063 89
imp 21064 780
imp 630 21065
all 21066
imp 21067 89
imp 97 21068
imp 21069 89
imp 21070 89
imp 4401 21071
imp 21072 89
imp 705 21073
imp 21074 89
imp 21060 21075
imp 21076 89
spec 684 51 3062
intro 20691
mp 21060 3062 21079
mp 441 3062 3062
intro 21081
dne 21082
intro 21083
mp 21074 21080 21084
intro 21085
mp 21077 21078 21086
intro 21087
mp 686 3062 21088
intro 21089
mp 705 21058 21090
intro 21091
dne 21092
gen 21093
mp 687 20990 21094
intro 21095
= 7 6
imp 21097 89
all 21098
imp 21099 89
imp 11689 639
imp 630 21101
imp 672 89
spec 654 5 3062
mp 21103 21104 3062
spec 663 208 21105
spec 21102 1 21106
mp 630 21107 3062
spec 107 208 3062
mp 21100 21108 21109
mp 634 21110 3062
intro 21111
dne 21112
intro 21113
intro 21114
gen 21115
gen 21116
mp 676 21096 21117
intro 21118
all 21102
imp 642 21120
all 21121
imp 17511 780
imp 630 21123
all 21124
ind 642
intro 17538
intro 21127
gen 21128
mp 21125 21126 21129
imp 3224 89
all 21131
imp 21132 89
spec 21131 5 3062
spec 620 5 8653
mp 11689 21135 3062
mp 219 6728 21136
mp 123 21137 3300
subst 630 1 5 21138 3062
mp 722 3062 21139
subst 659 1 5 21138 3062
mp 2038 3062 21141
mp 2041 21142 3062
intro 21143
mp 2044 21140 21144
intro 21145
mp 2047 21134 21146
intro 21147
mp 21133 3062 21148
mp 89 3062 21149
intro 21150
spec 2040 1 3062
mp 630 21152 3062
mp 249 21153 3062
mp 638 21154 3062
mp 89 3062 21155
intro 21156
mp 768 21151 21157
intro 21158
dne 21159
intro 21160
intro 21161
intro 21162
gen 21163
intro 21164
gen 21165
mp 21122 21130 21166
intro 21167
gen 21168
mp 655 21119 21169
intro 21170
imp 219 89
spec 251 1 3062
spec 250 5 21173
mp 21172 21174 3062
mp 201 3062 21175
intro 21176
dne 21177
intro 21178
gen 21179
gen 21180
mp 626 21171 21181
intro 21182
+ 12688 1
= 21184 18443
imp 21185 89
all 21186
imp 21187 89
= 11206 18
imp 21189 89
all 21190
imp 21191 89
imp 21192 2172
all 21193
spec 181 5 3062
spec 21194 1 21195
spec 179 51 21196
= 184 18443
imp 21198 89
all 21199
imp 21200 89
= 21184 183
imp 21202 89
all 21203
imp 21204 89
+ 12690 1
= 21206 276
imp 21207 89
all 21208
imp 21209 89
= 21206 5
imp 21211 89
all 21212
imp 21213 89
imp 3305 21214
imp 21210 21215
+ 12727 1
= 21217 17
imp 21218 89
all 21219
imp 21220 89
= 21217 5
imp 21222 89
all 21223
imp 21224 89
imp 123 21225
imp 21221 21226
all 21227
spec 140 18443 3062
spec 21228 6 21229
spec 21216 18469 21230
= 18443 6
imp 18446 21214
spec 125 18443 3062
spec 21233 6 21234
refl 6
law 21236
subst 20082 6 16137 18458 21237
subst 18446 16137 6 21238 18444
mp 21232 21235 21239
mp 21205 21231 21240
= 7 18443
imp 21242 89
all 21243
imp 21244 89
imp 201 3305
imp 9563 21246
spec 14718 208 14719
spec 21247 18469 21248
mp 188 21249 3062
= 208 18469
imp 18468 201
spec 125 208 3062
spec 21252 18469 21253
subst 18472 18469 445 18471 18486
subst 18468 445 18469 21255 18488
mp 21251 21254 21256
mp 21245 21250 21257
mp 21201 21241 21258
mp 21188 21197 21259
intro 21260
gen 21261
gen 21262
mp 622 21183 21263
intro 21264
imp 1936 119
imp 7443 21266
all 21267
all 21268
imp 617 21269
all 21270
= 254 374
imp 21272 89
all 21273
imp 21274 89
+ 379 142
= 17 21276
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
imp 21275 21281
imp 21282 89
imp 21283 89
imp 4500 21284
imp 21285 89
imp 21286 89
imp 387 21287
imp 21288 89
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
all 21293
imp 21294 89
imp 4511 119
imp 21295 21296
all 21297
all 21298
ind 617
imp 12348 441
spec 443 17 3062
spec 21301 1 21302
mp 4511 21303 3062
subst 706 1 51 21304 3272
spec 21301 5 21302
mp 21295 21306 3062
subst 1692 51 1 21305 21307
intro 21308
intro 21309
gen 21310
gen 21311
mp 21299 21300 21312
= 17 4522
imp 21314 89
imp 2647 21315
imp 21316 89
imp 21317 89
all 21318
imp 2166 4547
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
imp 7470 21324
imp 7687 515
imp 21326 89
imp 21327 89
imp 387 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
all 21334
imp 21335 89
imp 2417 12491
imp 21337 89
imp 21338 89
all 21339
imp 21340 89
imp 21336 21341
all 21342
spec 588 127 3062
spec 21343 17 21344
spec 21325 5 21345
mp 7443 21346 3062
= 17 4545
imp 21348 89
imp 2166 21349
imp 21350 89
imp 21351 89
all 21352
imp 3550 12491
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
imp 7500 21358
spec 12520 127 12521
spec 21359 5 21360
mp 7618 21361 3062
= 127 17
= 10324 1
mp 21348 3062 3062
intro 21365
intro 21366
mp 21350 3062 21367
intro 21368
dne 21369
subst 1461 17 4545 21370 4468
= 10324 10350
= 2009 3501
imp 21373 89
all 21374
imp 21375 89
+ 3506 255
= 17 21377
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
imp 21376 21382
imp 21383 89
imp 21384 89
imp 3499 21385
imp 21386 89
imp 21387 89
imp 387 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 3550 1692
imp 21396 21397
imp 6135 12001
imp 21399 89
imp 21400 89
imp 387 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
imp 6146 119
imp 21409 21410
all 21411
spec 21412 5 3062
spec 21398 1 21413
= 127 817
imp 21415 89
imp 3996 21416
mp 3996 3062 3062
intro 21418
intro 21419
mp 21417 3062 21420
intro 21421
dne 21422
mp 3996 21414 21423
mp 2166 3062 3062
intro 21425
intro 21426
mp 21350 3062 21427
intro 21428
dne 21429
mp 2166 21424 21430
refl 817
law 21432
subst 21372 5 1 21431 21433
subst 21364 4545 17 21371 21434
mp 21415 3062 3062
intro 21436
intro 21437
mp 21417 3062 21438
intro 21439
dne 21440
subst 5019 817 17 21435 21441
mp 21363 3062 21442
intro 21443
gen 21444
mp 21353 21362 21445
intro 21446
dne 21447
mp 37 3062 21448
intro 21449
gen 21450
mp 21319 21347 21451
intro 21452
dne 21453
intro 21454
intro 21455
gen 21456
gen 21457
intro 21458
gen 21459
mp 21271 21313 21460
gen 21461
mp 619 21265 21462
intro 21463
imp 21319 89
= 127 4545
imp 21466 89
imp 2166 21467
imp 21468 89
imp 21469 89
all 21470
imp 21471 89
s 19058
= 7 21473
imp 21474 89
all 21475
imp 21476 89
* 1 21473
+ 21478 5
= 127 21479
imp 21480 89
all 21481
imp 21482 89
imp 21483 89
imp 21477 21484
imp 21485 89
imp 21486 89
all 21487
imp 13228 89
all 21489
imp 21490 89
all 21491
spec 472 5 3062
spec 21492 1 21493
spec 470 127 21494
= 142 10350
imp 21496 89
imp 3550 21497
imp 21498 89
imp 21499 89
all 21500
imp 21501 89
spec 21500 1 3062
= 142 380
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
imp 378 21508
imp 21509 89
= 392 315
imp 21511 89
all 21512
imp 21513 89
imp 21514 89
imp 313 21515
imp 21516 89
= 392 1260
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
imp 1259 21522
imp 21523 89
imp 21517 21524
imp 1333 21525
all 21526
all 21527
= 184 1338
imp 21529 89
all 21530
imp 21531 89
+ 1343 17
= 142 21533
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
imp 21532 21538
imp 21539 89
imp 21540 89
imp 21528 21541
imp 21542 89
imp 21543 89
imp 21510 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
spec 2164 17 3062
= 372 13297
imp 21551 89
all 21552
imp 21553 89
+ 13302 51
= 127 21555
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
imp 21554 21560
imp 21561 89
* 396 142
s 21563
= 534 21564
imp 21565 89
all 21566
imp 21567 89
* 1 21564
+ 21569 532
= 255 21570
imp 21571 89
all 21572
imp 21573 89
imp 21574 89
imp 21568 21575
imp 21576 89
imp 1191 21577
imp 530 21578
all 21579
all 21580
imp 21581 21487
imp 21582 89
imp 21583 89
imp 21562 21584
imp 21585 89
spec 21547 5 3062
mp 21562 3062 3062
= 416 3397
imp 21589 89
all 21590
imp 21591 89
* 7212 255
s 21593
= 1255 21594
imp 21595 89
all 21596
imp 21597 89
* 1 21594
+ 21599 1253
= 392 21600
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
imp 21598 21605
imp 21606 89
imp 14039 21607
imp 21592 21608
* 396 392
s 21610
= 2097 21611
imp 21612 89
all 21613
imp 21614 89
* 1 21611
+ 21616 2095
= 479 21617
imp 21618 89
all 21619
imp 21620 89
imp 21621 89
imp 21615 21622
imp 21623 89
imp 1048 21624
imp 6098 21625
all 21626
spec 21627 5 3062
spec 21609 1 21628
= 2857 1901
imp 21630 89
all 21631
imp 21632 89
imp 14271 3305
imp 9351 21634
spec 14718 392 14719
spec 21635 474 21636
mp 530 21637 3062
spec 117 392 3062
mp 21633 21638 21639
mp 1905 21629 21640
mp 1191 21641 3062
intro 21642
intro 21643
gen 21644
gen 21645
mp 21581 3062 21646
mp 21486 21647 3062
intro 21648
mp 21583 21588 21649
intro 21650
mp 21586 21587 21651
intro 21652
mp 21549 21550 21653
intro 21654
mp 2166 3062 21655
* 1909 17
s 21657
= 395 21658
imp 21659 89
all 21660
imp 21661 89
* 1 21658
+ 21663 393
= 127 21664
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
imp 21662 21669
imp 21670 89
= 254 21658
imp 21672 89
all 21673
imp 21674 89
+ 21663 142
= 127 21676
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
imp 21675 21681
imp 21682 89
* 6059 127
s 21684
= 2009 21685
imp 21686 89
all 21687
imp 21688 89
* 1 21685
+ 21690 255
= 142 21691
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
imp 21689 21696
imp 21697 89
= 7 21685
imp 21699 89
all 21700
imp 21701 89
+ 21690 5
= 142 21703
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 21702 21708
imp 21709 89
imp 21710 5019
imp 21698 21711
* 6105 142
s 21713
= 184 21714
imp 21715 89
all 21716
imp 21717 89
* 1 21714
+ 21719 17
= 255 21720
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
imp 21718 21725
imp 21726 89
= 7 21714
imp 21728 89
all 21729
imp 21730 89
+ 21719 5
= 255 21732
imp 21733 89
all 21734
imp 21735 89
imp 21736 89
imp 21731 21737
imp 21738 89
imp 21739 119
imp 21727 21740
all 21741
imp 14039 119
imp 14027 21743
all 21744
all 21745
= 479 344
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
imp 342 21751
imp 21752 89
= 479 356
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
imp 355 21758
imp 21759 89
imp 21760 119
imp 21753 21761
all 21762
all 21763
all 21764
spec 369 17 3062
spec 21765 5 21766
spec 21746 253 21767
spec 21742 127 21768
spec 21712 4545 21769
mp 21683 21770 3062
= 2009 256
imp 21772 89
all 21773
imp 21774 89
= 3466 474
imp 21776 89
all 21777
imp 21778 89
* 474 127
s 21780
= 7 21781
imp 21782 89
all 21783
imp 21784 89
* 1 21781
+ 21786 5
= 142 21787
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
imp 21785 21792
imp 21793 89
= 482 21685
imp 21795 89
all 21796
imp 21797 89
+ 21690 480
= 142 21799
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 21798 21804
imp 21805 89
imp 21794 21806
imp 21779 21807
imp 1905 21578
all 21809
spec 21810 142 3062
spec 21808 1 21811
spec 107 253 3062
mp 21775 21812 21813
mp 21486 21814 3062
mp 21671 21771 21815
mp 21466 21656 21816
intro 21817
mp 21469 21503 21818
intro 21819
mp 21502 3062 21820
intro 21821
gen 21822
mp 21488 21495 21823
intro 21824
dne 21825
intro 21826
mp 514 3062 3062
intro 21828
intro 21829
mp 516 3062 21830
intro 21831
dne 21832
mp 514 21827 21833
intro 21834
mp 498 3062 3062
intro 21836
intro 21837
mp 516 3062 21838
intro 21839
dne 21840
mp 498 21835 21841
intro 21842
mp 517 3062 3062
intro 21844
intro 21845
mp 519 3062 21846
intro 21847
dne 21848
mp 517 21843 21849
intro 21850
mp 519 3062 13929
intro 21852
dne 21853
mp 387 21851 21854
intro 21855
mp 520 21856 3062
mp 21472 3062 21857
intro 21858
gen 21859
mp 522 3062 21860
intro 21861
dne 21862
mp 21465 3062 21863
intro 21864
gen 21865
mp 525 3062 21866
intro 21867
dne 21868
intro 21869
gen 21870
gen 21871
gen 21872
mp 589 21464 21873
intro 21874
imp 331 89
all 21876
+ 996 5
= 21878 17
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
imp 355 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
* 208 5
spec 461 21889 3062
spec 21888 17 21890
imp 363 89
all 21892
imp 21893 89
spec 21892 1 3062
= 21878 255
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
imp 355 21900
imp 21901 89
imp 21902 363
* 926 1
+ 21904 5
= 21905 392
imp 21906 89
all 21907
imp 21908 89
imp 21909 89
imp 13097 21910
imp 21911 89
imp 21912 13106
all 21913
= 324 479
imp 21915 89
all 21916
imp 21917 89
imp 21918 89
imp 313 21919
imp 21920 89
= 479 315
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 313 21926
imp 21927 89
imp 21921 21928
all 21929
all 21930
spec 466 127 3062
spec 21931 17 21932
spec 21914 5 21933
spec 21903 1 21934
mp 331 21935 3062
mp 322 21895 21936
intro 21937
mp 21894 3062 21938
intro 21939
gen 21940
mp 21877 21891 21941
intro 21942
dne 21943
gen 21944
gen 21945
gen 21946
mp 473 21875 21947
intro 21948
mp 313 3062 3062
intro 21950
intro 21951
mp 330 3062 21952
intro 21953
dne 21954
mp 313 3062 21955
mp 328 3062 3062
intro 21957
intro 21958
mp 330 3062 21959
intro 21960
dne 21961
spec 346 1 3062
+ 15408 17
= 21964 42
= 996 343
spec 66 309 3062
spec 21966 1 21967
refl 324
law 21969
subst 21965 323 314 21968 21970
= 1 21964
subst 21972 324 142 3062 21970
subst 6004 324 315 21971 21973
mp 316 21963 21974
intro 21975
mp 348 3062 21976
intro 21977
gen 21978
mp 327 21962 21979
intro 21980
dne 21981
mp 319 21956 21982
intro 21983
intro 21984
gen 21985
gen 21986
gen 21987
gen 21988
mp 467 21949 21989
intro 21990
= 294 183
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
imp 293 21996
imp 21997 89
imp 21998 89
all 21999
imp 22000 89
imp 460 22001
all 22002
= 11690 0
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
imp 11689 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
ind 460
+ 58 0
= 22015 0
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
imp 449 22020
imp 22021 89
spec 22011 0 3062
* 208 0
+ 22024 0
= 22025 0
spec 22017 0 3062
* 6 0
+ 22028 0
= 22029 1
mul0 208
law 22031
add0 22024
law 22033
subst 22030 22024 0 22032 22034
mp 22026 22027 22035
intro 22036
mp 22019 20013 22037
intro 22038
mp 22022 22023 22039
intro 22040
mp 22013 22014 22041
+ 264 5
= 22043 276
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
imp 8652 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
mp 454 3062 3062
intro 22054
intro 22055
mp 456 3062 22056
intro 22057
dne 22058
+ 18616 5
= 22060 253
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
imp 11716 22065
imp 22066 89
imp 22067 89
all 22068
imp 22069 89
= 6 276
imp 22071 89
= 13336 253
imp 22073 89
all 22074
imp 22075 89
+ 264 183
= 22077 276
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
imp 22076 22082
imp 22083 89
spec 22068 6 3062
imp 18442 89
= 13341 5
imp 22087 89
all 22088
imp 22089 89
imp 22086 22090
imp 3305 22091
spec 225 6 3062
spec 22092 276 22093
mp 14667 22094 3062
mp 22072 22095 3062
mp 22076 3062 22096
+ 281 6
= 22098 183
spec 22079 1 3062
+ 261 183
= 22101 1
s 294
+ 261 17
s 22104
= 22105 208
refl 22103
law 22107
subst 22106 294 17 3062 22108
addS 281 5
law 22110
subst 22102 22103 183 22109 22111
mp 22099 22100 22112
intro 22113
mp 22081 22097 22114
intro 22115
mp 22084 22085 22116
intro 22117
mp 22070 3062 22118
intro 22119
+ 264 0
= 22121 276
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
imp 9511 22126
imp 22127 89
spec 22068 0 3062
spec 449 127 3062
mp 9511 3062 22130
* 276 208
+ 22132 0
= 22133 183
spec 22123 208 3062
* 253 6
+ 22136 0
= 22137 1
+ 281 276
+ 261 253
= 22140 1
+ 64 1
+ 64 183
= 22142 22143
= 1 253
subst 20082 6 276 3062 21237
refl 276
law 22147
subst 22145 276 6 22146 22148
+ 58 6
refl 22150
law 22151
subst 22144 6 276 22149 22152
subst 22141 22098 183 22112 22153
mulS 276 1
law 22155
add0 22132
law 22157
subst 22138 22132 22139 22156 22158
subst 22138 22139 183 22154 22159
mp 22134 22135 22160
intro 22161
mp 22125 22131 22162
intro 22163
mp 22128 22129 22164
intro 22165
mp 22070 3062 22166
intro 22167
mp 22072 22120 22168
intro 22169
dne 22170
mp 22070 3062 22171
intro 22172
gen 22173
mp 453 22059 22174
intro 22175
dne 22176
intro 22177
mp 293 3062 3062
intro 22179
intro 22180
mp 456 3062 22181
intro 22182
dne 22183
mp 293 22178 22184
mp 22053 3062 22185
intro 22186
gen 22187
mp 459 3062 22188
intro 22189
dne 22190
intro 22191
gen 22192
mp 22003 22042 22193
gen 22194
mp 462 21991 22195
intro 22196
gen 9865
mp 450 22197 22198
intro 22199
= 254 13297
imp 22201 89
all 22202
imp 22203 89
+ 13302 142
= 127 22205
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
imp 22204 22210
imp 22211 89
imp 13310 3159
imp 22212 22213
= 184 13259
imp 22215 89
all 22216
imp 22217 89
+ 13264 17
= 142 22219
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
imp 22218 22224
imp 22225 89
= 7 13259
imp 22227 89
all 22228
imp 22229 89
+ 13264 5
= 142 22231
imp 22232 89
all 22233
imp 22234 89
imp 22235 89
imp 22230 22236
imp 22237 89
imp 22238 119
imp 22226 22239
all 22240
= 392 344
imp 22242 89
all 22243
imp 22244 89
imp 22245 89
imp 342 22246
imp 22247 89
= 392 356
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
imp 355 22253
imp 22254 89
imp 22255 119
imp 22248 22256
all 22257
all 22258
all 22259
spec 369 5 3062
spec 22260 1 22261
spec 367 0 22262
spec 22241 17 22263
spec 22214 51 22264
mp 428 22265 3062
mp 387 22266 3062
intro 22267
mp 428 3062 3062
intro 22269
intro 22270
mp 430 3062 22271
intro 22272
dne 22273
mp 428 22268 22274
intro 22275
mp 415 3062 3062
intro 22277
intro 22278
mp 430 3062 22279
intro 22280
dne 22281
mp 415 22276 22282
intro 22283
mp 431 3062 3062
intro 22285
intro 22286
mp 433 3062 22287
intro 22288
dne 22289
mp 431 22284 22290
intro 22291
mp 433 3062 13929
intro 22293
dne 22294
mp 387 22292 22295
intro 22296
mp 434 22297 3062
mp 688 3062 22298
intro 22299
gen 22300
mp 436 3062 22301
intro 22302
dne 22303
mp 677 3062 22304
intro 22305
gen 22306
mp 439 3062 22307
intro 22308
dne 22309
intro 22310
gen 22311
gen 22312
mp 444 22200 22313
intro 22314
+ 996 17
= 22316 255
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
imp 342 22321
imp 22322 89
+ 15559 127
= 22324 392
imp 22325 89
all 22326
imp 22327 89
imp 22328 89
imp 15389 22329
imp 22330 89
= 7 14771
imp 22332 89
all 22333
imp 22334 89
+ 15559 5
= 22336 392
imp 22337 89
all 22338
imp 22339 89
imp 22340 89
imp 22335 22341
imp 22342 89
imp 22343 1692
imp 22331 22344
+ 15571 17
= 22346 479
imp 22347 89
all 22348
imp 22349 89
imp 22350 89
imp 14802 22351
imp 22352 89
= 7 14798
imp 22354 89
all 22355
imp 22356 89
+ 15571 5
= 22358 479
imp 22359 89
all 22360
imp 22361 89
imp 22362 89
imp 22357 22363
imp 22364 89
imp 22365 119
imp 22353 22366
all 22367
= 282 531
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
imp 280 22373
imp 22374 89
= 294 531
imp 22376 89
all 22377
imp 22378 89
imp 22379 89
imp 293 22380
imp 22381 89
imp 22382 119
imp 22375 22383
all 22384
all 22385
spec 306 142 3062
spec 22386 308 22387
spec 22368 5 22388
spec 22345 1 22389
+ 14776 5
= 392 22391
imp 22392 89
all 22393
imp 22394 89
imp 22395 89
imp 22335 22396
imp 22397 89
imp 22398 22343
+ 15593 5
= 22400 479
imp 22401 89
all 22402
imp 22403 89
imp 22404 89
imp 1039 22405
imp 22406 89
imp 1048 22407
all 22408
= 531 315
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
imp 313 22414
imp 22415 89
= 324 531
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
imp 313 22421
imp 22422 89
imp 22416 22423
all 22424
all 22425
spec 335 142 3062
spec 22426 127 22427
spec 22409 17 22428
spec 22399 5 22429
mp 351 22430 3062
mp 22323 22390 22431
spec 22399 1 22429
mp 363 22433 3062
mp 21902 22432 22434
intro 22435
intro 22436
gen 22437
gen 22438
gen 22439
gen 22440
gen 22441
mp 370 22315 22442
intro 22443
mp 321 3062 21952
intro 22445
dne 22446
mp 313 3062 22447
spec 22318 1 3062
= 21964 1
subst 22450 315 142 15333 21971
mp 325 22449 22451
intro 22452
mp 22320 3062 22453
intro 22454
gen 22455
mp 318 15326 22456
intro 22457
dne 22458
mp 328 22448 22459
intro 22460
intro 22461
gen 22462
gen 22463
gen 22464
gen 22465
mp 336 22444 22466
intro 22467
imp 266 89
all 22469
= 262 22104
= 9670 10740
= 142 127
imp 22472 22473
spec 9676 17 9677
spec 22474 261 22475
+ 19058 142
= 22477 1
= 392 1
+ 18616 127
+ 19058 127
= 22480 22481
= 416 256
imp 22483 89
all 22484
imp 22485 89
= 254 474
imp 22487 89
all 22488
imp 22489 89
+ 551 127
= 22491 392
+ 18616 142
= 22493 392
imp 22494 219
imp 22492 22495
imp 22490 22496
= 2009 1901
imp 22498 89
all 22499
imp 22500 89
+ 1337 142
= 22502 479
* 474 1
+ 22504 255
= 22505 479
imp 22506 219
imp 22503 22507
imp 22501 22508
all 22509
= 3466 3397
imp 22511 89
all 22512
imp 22513 89
+ 2140 255
= 22515 531
* 1901 1
+ 22517 17
= 22518 531
imp 22519 219
imp 22516 22520
imp 22514 22521
all 22522
all 22523
= 254 3018
imp 22525 89
all 22526
imp 22527 89
+ 3500 127
= 22529 1167
* 3397 1
+ 22531 17
= 22532 1167
imp 22533 219
imp 22530 22534
imp 22528 22535
all 22536
all 22537
all 22538
all 9605
spec 274 255 3062
spec 22540 142 22541
spec 22539 17 22542
spec 22524 127 22543
spec 22510 1 22544
spec 22497 5 22545
mp 22486 22546 3062
mp 266 22547 3062
mp 263 22548 3062
mp 123 3297 22549
= 2009 474
imp 22551 89
all 22552
imp 22553 89
= 22477 392
= 22480 392
imp 22556 872
imp 22555 22557
imp 22554 22558
= 3466 1901
imp 22560 89
all 22561
imp 22562 89
+ 1337 255
= 22564 479
+ 22504 142
= 22566 479
imp 22567 219
imp 22565 22568
imp 22563 22569
all 22570
= 6207 3397
imp 22572 89
all 22573
imp 22574 89
+ 2140 392
= 22576 531
imp 22577 22520
imp 22575 22578
all 22579
all 22580
spec 22539 127 22542
spec 22581 17 22582
spec 22571 5 22583
spec 22559 1 22584
mp 260 22585 3062
mp 263 22586 3062
mp 266 22587 3062
mp 219 22550 22588
subst 1480 5 1 22589 4566
subst 706 1 5 22590 3272
refl 22104
law 22592
subst 22482 5 1 22591 22593
= 1 22491
refl 265
law 22596
subst 22595 265 255 3062 22597
subst 22479 265 22104 22594 22598
subst 22478 255 22104 22599 3062
mp 22471 22476 22600
mp 21363 3062 22601
intro 22602
gen 22603
mp 22470 3062 22604
intro 22605
dne 22606
mp 37 3062 22607
intro 22608
gen 22609
mp 285 3062 22610
intro 22611
dne 22612
intro 22613
mp 298 3062 3062
intro 22615
intro 22616
mp 300 3062 22617
intro 22618
dne 22619
mp 298 22614 22620
intro 22621
mp 300 3062 22181
intro 22623
dne 22624
mp 293 22622 22625
intro 22626
mp 301 22627 3062
intro 22628
mp 286 3062 3062
intro 22630
intro 22631
mp 288 3062 22632
intro 22633
dne 22634
mp 286 22629 22635
intro 22636
intro 11732
intro 22638
mp 288 3062 22639
intro 22640
dne 22641
mp 280 22637 22642
intro 22643
mp 289 22644 3062
intro 22645
intro 22646
gen 22647
gen 22648
gen 22649
gen 22650
mp 307 22468 22651
intro 22652
s 22477
+ 22654 1
= 22655 22477
imp 22656 89
all 22657
imp 22658 89
spec 196 262 3062
+ 22491 1
= 22661 22477
imp 22662 89
all 22663
imp 22664 89
= 22655 22491
imp 22666 89
all 22667
imp 22668 89
+ 21780 255
s 22670
+ 22671 1
* 474 17
+ 22673 142
= 22672 22674
imp 22675 89
all 22676
imp 22677 89
+ 22674 1
= 22679 5
imp 22680 89
all 22681
imp 22682 89
= 22672 5
imp 22684 89
all 22685
imp 22686 89
imp 22683 22687
imp 22678 22688
* 1901 142
+ 22690 392
s 22691
+ 22692 1
= 22693 17
imp 22694 89
all 22695
imp 22696 89
= 22693 5
imp 22698 89
all 22699
imp 22700 89
imp 123 22701
imp 22697 22702
all 22703
s 262
spec 140 22705 3062
spec 22704 265 22706
spec 22689 262 22707
+ 19058 256
+ 22709 1
= 22710 22491
imp 22711 89
all 22712
imp 22713 89
= 22655 22709
imp 22715 89
all 22716
imp 22717 89
+ 21780 474
= 22672 22719
imp 22720 89
all 22721
imp 22722 89
+ 22719 1
= 22724 5
imp 22725 89
all 22726
imp 22727 89
imp 22728 22687
imp 22723 22729
spec 22704 22140 22706
spec 22730 265 22731
+ 19058 253
+ 22733 1
= 22734 22709
imp 22735 89
all 22736
imp 22737 89
= 22655 22733
imp 22739 89
all 22740
imp 22741 89
+ 21780 256
= 22672 22743
imp 22744 89
all 22745
imp 22746 89
+ 22743 1
= 22748 5
imp 22749 89
all 22750
imp 22751 89
imp 22752 22687
imp 22747 22753
+ 261 276
spec 22704 22755 22706
spec 22754 22140 22756
= 22705 22755
= 22654 1
imp 22759 22687
spec 125 22705 3062
spec 22760 22755 22761
= 1 22733
addS 261 127
law 22764
refl 22755
law 22766
subst 22763 22755 22705 22765 22767
mp 22758 22762 22768
mp 22742 22757 22769
+ 19058 1
= 22771 19058
imp 22772 89
all 22773
imp 22774 89
+ 21780 1
= 22776 21780
imp 22777 89
all 22778
imp 22779 89
+ 21780 5
= 22748 22781
imp 22782 89
all 22783
imp 22784 89
imp 9738 22785
imp 22780 22786
+ 22690 1
= 22788 22690
imp 22789 89
all 22790
imp 22791 89
+ 22690 17
+ 22793 1
+ 22690 5
= 22794 22795
imp 22796 89
all 22797
imp 22798 89
imp 123 22799
imp 22792 22800
all 22801
+ 13791 1
= 22803 127
imp 22804 89
all 22805
imp 22806 89
+ 13791 17
+ 22808 1
= 22809 150
imp 22810 89
all 22811
imp 22812 89
imp 123 22813
imp 22807 22814
all 22815
all 22816
spec 159 261 3062
spec 22817 261 22818
spec 22802 276 22819
spec 22787 253 22820
spec 107 261 3062
mp 22775 22821 22822
mp 260 22823 3062
mp 22738 22770 22824
mp 22718 22732 22825
+ 551 1
= 22827 22491
imp 22828 89
all 22829
imp 22830 89
= 22710 551
imp 22832 89
all 22833
imp 22834 89
= 22724 22673
imp 22836 89
all 22837
imp 22838 89
+ 22673 1
= 22840 5
imp 22841 89
all 22842
imp 22843 89
imp 22844 22728
imp 22839 22845
+ 22690 1901
+ 22847 1
= 22848 17
imp 22849 89
all 22850
imp 22851 89
= 22848 5
imp 22853 89
all 22854
imp 22855 89
imp 123 22856
imp 22852 22857
all 22858
spec 140 22140 3062
spec 22859 264 22860
spec 22846 265 22861
* 256 183
+ 22863 1
= 22864 551
imp 22865 89
all 22866
imp 22867 89
= 22710 22863
imp 22869 89
all 22870
imp 22871 89
* 474 276
= 22724 22873
imp 22874 89
all 22875
imp 22876 89
+ 22873 1
= 22878 5
imp 22879 89
all 22880
imp 22881 89
imp 22882 22728
imp 22877 22883
spec 22859 22136 22860
spec 22884 264 22885
= 22140 22136
= 22709 1
imp 22888 22728
spec 125 22140 3062
spec 22889 22136 22890
= 1 22863
mulS 253 5
law 22893
refl 22136
law 22895
subst 22892 22136 22140 22894 22896
mp 22887 22891 22897
mp 22872 22886 22898
= 22878 1337
imp 22900 89
all 22901
imp 22902 89
imp 3305 22903
imp 21779 22904
= 6207 1901
imp 22906 89
all 22907
imp 22908 89
* 1901 17
+ 22910 1
= 22911 2140
imp 22912 89
all 22913
imp 22914 89
imp 123 22915
imp 22909 22916
all 22917
= 3398 127
imp 22919 89
all 22920
imp 22921 89
* 3397 17
+ 22923 1
= 22924 163
imp 22925 89
all 22926
imp 22927 89
imp 123 22928
imp 22922 22929
all 22930
all 22931
spec 172 253 3062
spec 22932 253 22933
spec 22918 6 22934
spec 22905 1 22935
mp 21775 22936 21813
mp 201 22937 3062
mp 22868 22899 22938
mp 22835 22862 22939
= 265 265
spec 22829 17 3062
mp 22941 22942 22597
intro 22943
mp 22831 22940 22944
mp 22714 22826 22945
mp 22669 22708 22946
= 265 262
= 22491 1
imp 22949 22683
spec 125 265 3062
spec 22950 262 22951
= 1 22477
refl 262
law 22954
subst 22953 262 255 3062 22955
subst 22949 255 262 22956 3062
mp 22948 22952 22957
mp 22665 22947 22958
mp 22659 22660 22959
intro 22960
mp 201 22961 21175
intro 22962
dne 22963
intro 22964
intro 22965
intro 22966
gen 22967
gen 22968
gen 22969
gen 22970
gen 22971
gen 22972
mp 275 22653 22973
intro 22974
mp 219 20697 11441
spec 20826 1 20827
subst 706 1 5 3062 3272
mp 119 22977 22978
mp 123 3062 22979
intro 22980
mp 728 22976 22981
intro 22982
gen 22983
gen 22984
mp 252 22975 22985
intro 22986
imp 132 89
= 236 235
= 235 8320
imp 22990 8713
imp 18417 22991
= 8320 236
imp 22993 1691
imp 2172 22994
all 22995
spec 241 5 3062
spec 22996 17 22997
spec 22992 1 22998
imp 20044 913
spec 221 17 3062
spec 23000 5 23001
mp 22988 23002 3062
mp 924 22999 23003
* 127 6
= 1 23005
refl 235
law 23007
subst 23006 235 236 3062 23008
mp 22989 23004 23009
subst 1480 5 17 23010 4566
mp 37 3062 23011
intro 23012
= 8320 235
imp 23014 21363
imp 147 23015
* 142 208
= 23017 236
imp 23018 4769
imp 5287 23019
all 23020
spec 241 17 3062
spec 23021 5 23022
spec 23016 1 23023
mp 132 23024 3062
mp 237 23025 3062
mp 37 3062 23026
intro 23027
mp 22988 23013 23028
intro 23029
dne 23030
intro 23031
gen 23032
gen 23033
gen 23034
mp 245 22987 23035
intro 23036
= 19649 0
= 142 143
= 1 16151
refl 9054
law 23041
subst 23040 9054 127 9056 23042
subst 23039 0 1 3667 23043
subst 5019 128 17 3062 23044
intro 23045
= 22142 0
= 16616 0
imp 23048 206
spec 233 64 3062
spec 23049 1 23050
+ 5784 5
= 23052 1
= 1 20053
mulS 1 5
law 23055
refl 19649
law 23057
subst 23054 19649 22142 23056 23058
subst 23053 19649 0 3062 23059
mp 23047 23051 23060
mp 206 23046 23061
intro 23062
+ 23005 19649
+ 23005 0
= 23064 23065
+ 1 20053
= 23067 18474
= 20053 0
imp 23068 23069
+ 1 20058
= 23071 13
= 20058 5
imp 23072 23073
all 23074
spec 46 19649 3062
spec 23075 0 23076
spec 23070 23005 23077
* 142 183
+ 23079 20053
= 23080 1
* 128 6
* 11085 183
= 23083 1
* 17 6
* 127 183
= 23086 1
+ 23079 0
= 1 23088
add0 23005
law 23090
refl 23065
law 23092
subst 23089 23065 23005 23091 23093
= 1 23079
refl 23005
law 23096
subst 23095 23005 23085 3062 23097
subst 23087 23005 23065 23094 23098
* 1 183
= 23083 23100
refl 23082
law 23102
subst 23101 128 17 3062 23103
subst 23084 23085 23065 23099 23104
+ 1937 127
+ 64 23106
+ 1 23107
= 1 23083
* 10740 16137
+ 5 142
* 23111 12668
= 23112 1
+ 1 64
+ 23114 23106
+ 18710 1
+ 5 16616
= 23116 23117
spec 22 64 15929
spec 23118 23106 23119
* 1 16137
* 127 16137
+ 23121 23122
* 5 12668
* 142 12668
+ 23124 23125
= 23126 1
+ 23114 23122
+ 18710 23125
= 23129 23116
= 23125 1
+ 127 1937
spec 10332 1937 10333
+ 7289 163
+ 7921 161
= 23135 1
+ 127 163
+ 142 161
= 23138 143
refl 23137
law 23140
subst 23139 163 1937 8366 23141
= 23135 18995
spec 53 127 3062
refl 23134
law 23145
subst 23143 7289 127 23144 23146
subst 23136 23137 23132 23142 23147
* 142 445
+ 7921 1582
= 23149 23150
spec 18780 51 18781
spec 23151 5 23152
subst 23131 23134 23132 23148 23153
subst 23131 23132 23106 23133 23154
refl 23128
law 23156
subst 23130 23122 23106 23155 23157
+ 1 23125
= 23126 23159
= 23124 1
+ 52 64
+ 1962 5784
+ 1 5784
= 23163 23164
refl 23162
law 23166
subst 23165 52 1 4454 23167
spec 16044 5 16045
subst 23161 23162 23114 23168 23169
refl 23123
law 23171
subst 23160 23121 23114 23170 23172
subst 23127 23128 23115 23158 23173
* 23111 1
+ 59 1582
= 23175 23176
spec 79 127 16055
spec 23177 16137 23178
subst 23113 23123 23115 23174 23179
subst 23113 23115 23108 23120 23180
* 10740 6
* 23111 183
= 23183 23175
refl 23182
law 23185
subst 23184 6 16137 18458 23186
spec 10332 1 10333
subst 23101 128 10740 23188 23103
subst 23084 23182 23110 23187 23189
subst 23084 23110 23108 23181 23190
subst 23109 23082 23108 23191 23103
+ 23106 23114
+ 1812 142
+ 23194 18710
= 23195 1
+ 64 127
+ 1 23197
+ 1937 23198
+ 5784 142
+ 5 23200
+ 1812 23201
= 23202 1
+ 1937 23197
+ 1 23204
+ 1812 23200
+ 5 23206
= 23207 8
+ 1812 16616
+ 5784 17894
= 23209 23210
spec 18887 64 18888
spec 23211 127 23212
refl 23205
law 23214
subst 23208 23204 23107 23213 23215
spec 18887 1 18888
spec 17896 23197 23217
subst 23203 23205 23108 23216 23218
+ 127 23114
+ 1937 23220
+ 142 18710
+ 1812 23222
= 23223 17894
= 23222 1
+ 127 64
+ 1 23226
+ 142 5784
+ 5 23228
= 23229 8
spec 10332 64 10333
refl 23227
law 23232
subst 23230 23226 23197 23231 23233
spec 12722 64 16384
subst 23225 23227 23198 23234 23235
refl 23221
law 23237
subst 23224 23220 23198 23236 23238
+ 23194 1
+ 1812 143
= 23240 23241
+ 1217 5
+ 23243 1
= 23244 18883
all 23245
spec 23 1937 3062
spec 23246 127 23247
spec 23242 23114 23248
subst 23196 23221 23199 23239 23249
subst 23196 23199 23108 23219 23250
+ 23106 19649
+ 23194 20053
= 23253 23240
= 20053 1
= 20053 59
subst 23256 6 16137 18458 23058
subst 23255 23121 23114 23170 23257
refl 23252
law 23259
subst 23254 19649 23114 23258 23260
= 23080 23067
= 23079 1
= 23079 1582
subst 23264 6 16137 18458 23097
subst 23263 23122 23106 23155 23265
refl 23064
law 23267
subst 23262 23005 23106 23266 23268
subst 23081 23252 23193 23261 23269
subst 23081 23193 23108 23251 23270
subst 23081 23108 23082 23192 23271
subst 23081 23082 23065 23105 23272
mp 23066 23078 23273
mp 23038 23063 23274
mp 21363 3062 23275
intro 23276
gen 23277
mp 131 3062 23278
intro 23279
dne 23280
intro 23281
intro 23282
gen 23283
gen 23284
gen 23285
mp 242 23037 23286
intro 23287
+ 5 208
= 23289 0
= 208 0
imp 23290 23291
imp 232 23292
all 23293
= 18474 0
imp 23295 2303
ind 232
mp 23296 23297 9838
= 9 0
nz 8
law 23300
s 18
= 23302 1
+ 17 6
= 1 23304
addS 5 1
law 23306
refl 23289
law 23308
subst 23305 23289 9 23307 23309
subst 23303 23289 0 3062 23310
mp 23299 23301 23311
intro 23312
dne 23313
intro 23314
intro 23315
gen 23316
mp 23294 23298 23317
gen 23318
mp 234 23288 23319
intro 23320
spec 14718 1 14719
spec 8666 5 23322
spec 13614 1 13615
mp 123 23324 3062
mp 202 23325 3062
mp 201 23323 23326
mp 219 23327 3062
mp 14704 14705 23328
intro 23329
dne 23330
intro 23331
intro 23332
gen 23333
gen 23334
mp 230 23321 23335
intro 23336
mp 207 19964 3062
= 254 127
imp 23339 89
all 23340
imp 23341 89
spec 23340 1 3062
+ 253 5
= 23344 1
= 1 148
refl 150
law 23347
subst 23346 150 17 3062 23348
subst 1461 17 150 23349 4468
= 23344 143
+ 51 10740
+ 127 208
+ 142 6
= 1 23354
= 23354 1
+ 142 16137
= 23357 1
+ 51 11085
= 23359 445
refl 12718
law 23361
subst 23360 128 10740 23188 23362
+ 142 445
+ 51 143
= 23364 23365
spec 16376 51 16377
spec 23366 1 23367
subst 23358 12718 23352 23363 23368
= 23354 143
refl 23353
law 23371
subst 23370 208 445 18488 23372
subst 23356 12717 23352 23369 23373
subst 23355 23353 23352 23374 23372
+ 12670 1
+ 12715 5
= 23377 1
+ 12715 1
= 23379 23365
spec 17909 127 17910
spec 23380 1 23381
subst 23378 12718 23352 23363 23382
= 23344 13
refl 416
law 23385
subst 23384 276 12670 16942 23386
subst 23345 23376 23352 23383 23387
subst 23345 23352 23353 23375 23388
subst 23351 208 5 11685 23389
subst 23345 150 17 23350 23390
mp 8661 23343 23391
intro 23392
mp 23342 3062 23393
intro 23394
gen 23395
mp 211 23338 23396
intro 23397
dne 23398
mp 8664 3062 23399
intro 23400
= 127 128
subst 23402 0 1 3667 12470
subst 3159 25 5 3062 23403
mp 37 3062 23404
intro 23405
dne 23406
mp 8664 3062 23407
intro 23408
mp 207 23401 23409
intro 23410
dne 23411
mp 8664 3062 23412
intro 23413
gen 23414
mp 122 3062 23415
intro 23416
dne 23417
intro 23418
intro 23419
gen 23420
gen 23421
mp 226 23337 23422
intro 23423
= 8 183
imp 23425 89
all 23426
imp 23427 89
imp 623 23428
all 23429
imp 221 23430
all 23431
imp 112 89
imp 23433 1433
all 23434
ind 221
mp 112 3062 9776
intro 23437
dne 23438
intro 23439
gen 23440
mp 23435 23436 23441
spec 190 1 3062
spec 189 17 23443
spec 23000 1 3062
imp 1081 9539
spec 190 17 3062
spec 23446 1 23447
mp 136 23448 3062
subst 9515 208 5 11685 23449
mp 8664 3062 23450
intro 23451
mp 876 23445 23452
mp 872 23444 23453
subst 20040 208 5 11685 23454
mp 8572 3062 23455
intro 23456
gen 23457
mp 211 23338 23458
intro 23459
dne 23460
mp 23428 3062 23461
intro 23462
spec 112 6 3062
subst 19973 0 1 3667 23464
mp 23428 3062 23465
intro 23466
mp 207 23463 23467
intro 23468
dne 23469
intro 23470
gen 23471
intro 23472
gen 23473
mp 23432 23442 23474
mp 222 23424 23475
intro 23476
imp 23291 89
= 6 208
imp 23479 89
all 23480
imp 23481 89
imp 23478 23482
imp 213 23483
all 23484
= 0 208
imp 23486 89
all 23487
imp 23488 89
imp 2312 23489
ind 213
dne 5574
intro 23492
mp 23490 23491 23493
= 208 208
spec 23480 1 3062
refl 208
law 23497
mp 23495 23496 23498
intro 23499
intro 23500
intro 23501
gen 23502
mp 23485 23494 23503
mp 214 23477 23504
intro 23505
mp 201 23323 3062
spec 125 1 3062
spec 124 5 23508
subst 1480 5 1 3062 4566
mp 706 23509 23510
mp 219 23507 23511
mp 14704 14705 23512
intro 23513
intro 23514
gen 23515
gen 23516
mp 205 23506 23517
intro 23518
nz 1
law 23520
= 23289 10248
+ 1 6
= 23523 18474
= 6 0
imp 23524 23525
+ 1 183
= 23527 13
= 183 5
imp 23528 23529
all 23530
spec 46 208 3062
spec 23531 0 23532
spec 23526 5 23533
= 23304 1
= 1 12464
refl 10248
law 23537
subst 23536 10248 5 10250 23538
subst 18427 5 10248 23539 3062
+ 17 16137
= 23541 1
+ 17 445
= 23543 18436
spec 16220 51 16221
spec 23544 1 23545
subst 23542 17394 18424 18434 23546
= 23304 25
subst 23548 208 445 18488 23309
subst 23535 17393 18424 23547 23549
subst 23535 18424 7 18463 23550
subst 23535 7 10248 23540 23551
mp 23522 23534 23552
mp 23291 23521 23553
mp 89 3062 23554
intro 23555
gen 23556
mp 194 3062 23557
intro 23558
dne 23559
intro 23560
gen 23561
mp 197 23519 23562
intro 23563
spec 9561 1 3062
+ 276 5
= 23566 208
= 1 150
refl 25
law 23569
subst 23568 25 5 3062 23570
subst 1480 5 25 23571 4566
= 23566 1
+ 51 42
s 25
s 150
= 1 23576
= 23576 1
+ 42 51
+ 10705 51
= 23580 1
+ 1 12668
spec 17395 17 17397
+ 1 12688
+ 5 12690
= 23585 8
refl 23584
law 23587
subst 23586 12688 12668 12689 23588
+ 10705 1
= 23590 16218
spec 22 17 15929
spec 23591 51 23592
subst 23581 23584 23582 23589 23593
subst 23581 23582 23574 23583 23594
s 42
= 1 23580
+ 42 0
s 23598
+ 10705 0
s 23600
= 23601 208
add0 42
law 23603
refl 23599
law 23605
subst 23602 23598 42 23604 23606
addS 42 0
law 23608
subst 23581 23599 23596 23607 23609
refl 23579
law 23611
subst 23597 23579 23596 23610 23612
= 23576 208
refl 23575
law 23615
subst 23614 25 42 10743 23616
subst 23578 23596 23579 23613 23617
subst 23578 23579 23574 23595 23618
subst 23577 23575 23574 23619 23616
+ 12670 5
= 23621 1
+ 51 150
= 23623 445
refl 18436
law 23625
subst 23624 25 42 10743 23626
= 23376 12718
spec 17909 17 17910
spec 23628 1 23629
subst 23622 18436 23574 23627 23630
= 23566 13
refl 184
law 23633
subst 23632 183 12668 12705 23634
subst 23573 18435 23574 23631 23635
subst 23573 23574 23575 23620 23636
subst 23567 25 5 23572 23637
mp 185 23565 23638
intro 23639
mp 9563 3062 23640
intro 23641
gen 23642
mp 122 3062 23643
intro 23644
dne 23645
intro 23646
gen 23647
gen 23648
mp 191 23564 23649
intro 23650
spec 145 1 3062
+ 128 5
= 23653 18
= 11206 128
= 11085 127
imp 23655 23656
= 14195 8
= 14194 5
imp 23658 23659
all 23660
spec 40 128 3062
spec 23661 17 23662
spec 23657 5 23663
+ 11085 17
= 23665 1
+ 1 10705
+ 148 5
= 1 23668
= 23668 1
+ 11004 5
= 23671 1
+ 5 10740
spec 32 127 16236
+ 17 11085
= 23675 25
refl 16218
law 23677
subst 23676 128 10740 23188 23678
+ 11004 1
+ 17 143
= 23680 23681
spec 15887 127 15888
spec 23682 1 23683
subst 23672 16218 23673 23679 23684
subst 23672 23673 23667 23674 23685
= 23668 13
refl 174
law 23688
subst 23687 150 10705 11029 23689
subst 23670 23590 23667 23686 23690
subst 23669 174 23667 23691 23689
+ 10740 5
+ 23111 17
= 23694 1
+ 1 150
+ 5 148
= 23697 8
refl 23696
law 23699
subst 23698 150 10705 11029 23700
+ 23111 1
= 23702 12721
spec 22 127 15929
spec 23703 5 23704
subst 23695 23696 23667 23701 23705
= 23665 42
refl 23653
law 23708
subst 23707 128 10740 23188 23709
subst 23666 23693 23667 23706 23710
subst 23666 23667 174 23692 23711
subst 23666 174 18 3062 23712
mp 23654 23664 23713
mp 129 23652 23714
intro 23715
mp 147 3062 23716
intro 23717
gen 23718
mp 177 3062 23719
intro 23720
dne 23721
intro 23722
gen 23723
gen 23724
gen 23725
mp 182 23651 23726
intro 23727
+ 1291 1
= 23729 161
imp 23730 89
all 23731
imp 23732 89
+ 12533 1
= 23734 1291
imp 23735 89
all 23736
imp 23737 89
+ 1937 1582
+ 1291 23739
= 23740 161
spec 23736 23739 3062
+ 1812 64
+ 12533 23743
= 23744 578
= 1 15777
refl 1001
law 23747
subst 23746 1001 142 3062 23748
subst 2781 142 1001 23749 3676
* 15777 5
+ 1812 23751
+ 12533 23752
* 15777 1
= 23753 23754
= 1 11085
refl 128
law 23757
subst 23756 128 17 3062 23758
subst 1461 17 128 23759 4468
= 23753 1
+ 1937 1217
+ 4545 23762
+ 64 23763
* 1001 128
* 15777 11085
= 1 23766
= 23766 1
+ 5 255
* 23769 10740
+ 17 392
* 23771 23111
= 23772 1
+ 64 1937
+ 4545 1217
+ 23774 23775
+ 5784 1812
+ 393 7568
+ 23777 23778
= 23779 1
+ 1937 23775
+ 64 23781
+ 1812 23778
+ 5784 23783
= 23784 16616
+ 1812 15857
+ 393 17894
= 23786 23787
spec 18887 4545 18888
spec 23788 1217 23789
refl 23782
law 23791
subst 23785 23781 23763 23790 23792
+ 23777 1
= 23794 23210
spec 16726 1937 16727
spec 23795 23775 23796
subst 23780 23782 23764 23793 23797
* 5 10740
* 255 10740
+ 23799 23800
* 17 23111
* 392 23111
+ 23802 23803
= 23804 1
+ 23774 23800
+ 23777 23803
= 23807 23794
= 23803 1
+ 1549 1291
+ 8198 12533
= 23811 1
+ 4545 1291
+ 393 12533
= 23814 15857
spec 16445 127 16446
refl 23813
law 23817
subst 23815 1291 1217 23816 23818
+ 1 12533
= 23811 23820
refl 23810
law 23822
subst 23821 1549 4545 16447 23823
subst 23812 23813 23775 23819 23824
* 392 8
+ 8198 2385
= 23826 23827
spec 11492 1 11493
spec 23828 127 23829
subst 23809 23810 23775 23825 23830
refl 23806
law 23832
subst 23808 23800 23775 23831 23833
+ 1 23803
= 23804 23835
= 23802 1
+ 59 1937
+ 69 1812
= 23839 18732
refl 23838
law 23841
subst 23840 59 64 7782 23842
spec 15994 1 15995
spec 72 127 23844
subst 23837 23838 23774 23843 23845
refl 23801
law 23847
subst 23836 23799 23774 23846 23848
subst 23805 23806 23776 23834 23849
* 23771 1
+ 70 2385
= 23851 23852
* 150 1
+ 793 59
= 23854 23855
all 23856
spec 80 5 3062
spec 23857 255 23858
spec 23853 10740 23859
subst 23773 23801 23776 23850 23860
subst 23773 23776 23764 23798 23861
* 23769 128
* 23771 11085
= 23864 23851
refl 23863
law 23866
subst 23865 128 10740 23188 23867
* 1 11085
= 23766 23869
spec 10812 5 10813
refl 23765
law 23872
subst 23870 1001 23769 23871 23873
subst 23768 23863 23770 23868 23874
subst 23768 23770 23764 23862 23875
subst 23767 23765 23764 23876 23873
+ 4545 1937
+ 64 23878
+ 1217 23879
+ 393 1812
+ 5784 23881
+ 7568 23882
= 23883 1
+ 1217 23878
+ 64 23885
+ 7568 23881
+ 5784 23887
= 23888 16616
= 23887 1
+ 1217 1937
+ 4545 23891
+ 7568 1812
+ 393 23893
= 23894 15857
+ 7568 1
+ 1 7568
= 23896 23897
spec 15 1217 3062
spec 23898 1937 23899
refl 23892
law 23901
subst 23895 23891 23762 23900 23902
+ 7568 15857
+ 393 23896
= 23904 23905
+ 8147 8
+ 8147 1
+ 5 23908
= 23907 23909
all 23910
spec 34 1217 3062
spec 23911 4545 23912
spec 23906 1937 23913
subst 23890 23892 23763 23903 23914
refl 23886
law 23916
subst 23889 23885 23763 23915 23917
+ 7568 16616
+ 5784 23896
= 23919 23920
spec 23911 64 23912
spec 23921 23878 23922
subst 23884 23886 23764 23918 23923
* 1001 1
+ 1937 23925
+ 1217 23926
+ 7568 23752
= 23928 23896
= 23752 1
+ 64 4545
+ 1937 23931
+ 5784 393
+ 1812 23933
= 23934 1
+ 1937 4545
+ 64 23936
+ 1812 393
+ 5784 23938
= 23939 16616
spec 18733 4545 18734
refl 23937
law 23942
subst 23940 23936 23878 23941 23943
spec 23211 4545 23212
subst 23935 23937 23879 23944 23945
= 23752 17894
= 23751 1
* 23769 1
* 23771 5
= 23950 1
+ 59 1549
+ 69 8198
= 23953 1
+ 64 1549
+ 5784 8198
= 23956 16616
refl 23955
law 23958
subst 23957 1549 4545 16447 23959
= 23953 11461
refl 23952
law 23962
subst 23961 59 64 7782 23963
subst 23954 23955 23931 23960 23964
spec 23853 1 23859
subst 23951 23952 23931 23965 23966
= 23751 64
refl 23925
law 23969
subst 23968 1001 23769 23871 23970
subst 23948 23949 23931 23967 23971
refl 23926
law 23973
subst 23947 23925 23931 23972 23974
subst 23930 23932 23879 23946 23975
refl 23927
law 23977
subst 23929 23926 23879 23976 23978
+ 1 23752
= 23753 23980
+ 1291 23926
refl 23982
law 23983
subst 23981 1291 1217 23816 23984
subst 23761 23927 23880 23979 23985
subst 23761 23880 23764 23924 23986
subst 23761 23764 23765 23877 23987
subst 23755 128 17 23760 23988
subst 23745 1001 142 23750 23989
mp 23741 23742 23990
intro 23991
mp 23738 3062 23992
intro 23993
gen 23994
mp 131 3062 23995
intro 23996
dne 23997
mp 23733 3062 23998
intro 23999
gen 24000
mp 146 3062 24001
intro 24002
dne 24003
intro 24004
intro 24005
gen 24006
gen 24007
gen 24008
gen 24009
mp 173 23728 24010
intro 24011
+ 12661 1
= 24013 148
imp 24014 89
all 24015
imp 24016 89
+ 1294 1
= 24018 12661
imp 24019 89
all 24020
imp 24021 89
+ 12661 8
= 24023 148
spec 24020 8 3062
+ 1294 18
= 24026 10740
+ 15777 1
= 24026 24028
= 24026 1
+ 5 12712
+ 1 24031
+ 1001 128
+ 15777 11085
= 1 24034
= 24034 1
+ 23769 10740
+ 23771 23111
= 24038 1
+ 1 12712
+ 5 24040
spec 32 12712 16236
+ 255 10740
+ 5 24043
+ 392 23111
+ 17 24045
= 24046 25
= 24045 1
+ 1 12661
+ 5 1294
= 24050 8
spec 10812 127 10813
refl 24049
law 24053
subst 24051 12661 12712 24052 24054
+ 479 8
+ 5 2857
= 24056 24057
all 24058
spec 34 255 3062
spec 24059 1 24060
spec 10696 127 24061
subst 24048 24049 24040 24055 24062
refl 24044
law 24064
subst 24047 24043 24040 24063 24065
+ 23771 1
+ 17 2334
= 24067 24068
spec 15887 255 15888
spec 24069 10740 24070
subst 24039 24044 24041 24066 24071
subst 24039 24041 24032 24042 24072
+ 23769 128
+ 23771 11085
= 24075 24067
refl 24074
law 24077
subst 24076 128 10740 23188 24078
+ 1 11085
= 24034 24080
refl 24033
law 24082
subst 24081 1001 23769 23871 24083
subst 24036 24074 24037 24079 24084
subst 24036 24037 24032 24073 24085
subst 24035 24033 24032 24086 24083
+ 12712 13
+ 142 392
+ 24089 11149
= 24090 1
+ 1 23769
+ 127 24092
+ 5 23771
+ 142 24094
= 24095 1
+ 127 23769
+ 1 24097
+ 142 23771
+ 5 24099
= 24100 8
+ 142 25
= 24102 23681
spec 16376 5 16377
spec 24103 255 24104
refl 24098
law 24106
subst 24101 24097 24031 24105 24107
spec 12722 23769 16384
subst 24096 24098 24032 24108 24109
+ 255 13
+ 127 24111
+ 392 11149
+ 142 24113
= 24114 143
= 24113 1
+ 1 1001
+ 5 15777
= 24118 8
refl 24117
law 24120
subst 24119 1001 23769 23871 24121
spec 10696 5 24061
subst 24116 24117 24092 24122 24123
refl 24112
law 24125
subst 24115 24111 24092 24124 24126
+ 24089 1
+ 142 2334
= 24128 24129
= 11217 16373
all 24131
spec 23 127 3062
spec 24132 255 24133
spec 24130 13 24134
subst 24091 24112 24093 24127 24135
subst 24091 24093 24032 24110 24136
+ 12712 8
+ 24089 18
= 24139 24128
refl 24138
law 24141
subst 24140 8 13 11171 24142
+ 1 18
= 24026 24144
refl 24023
law 24146
subst 24145 12661 12712 24052 24147
subst 24030 24138 24088 24143 24148
subst 24030 24088 24032 24137 24149
subst 24030 24032 24033 24087 24150
subst 24029 128 17 23760 24151
subst 24027 1001 142 23750 24152
mp 24024 24025 24153
intro 24154
mp 24022 3062 24155
intro 24156
gen 24157
mp 131 3062 24158
intro 24159
dne 24160
mp 24017 3062 24161
intro 24162
gen 24163
mp 146 3062 24164
intro 24165
dne 24166
intro 24167
intro 24168
gen 24169
gen 24170
gen 24171
gen 24172
mp 160 24012 24173
intro 24174
= 12720 17
spec 5037 8 3062
+ 255 18
= 24178 1
= 24178 13
= 1 14194
subst 24181 11085 127 3062 14316
subst 2553 127 11085 24182 3857
+ 1 23111
+ 14194 5
= 1 24185
= 24185 1
+ 14484 5
= 24188 1
+ 5 9670
spec 32 142 16236
+ 17 1001
= 24192 25
spec 10454 1 10455
refl 12721
law 24195
subst 24193 143 9670 24194 24196
+ 14484 1
+ 17 2187
= 24198 24199
spec 15887 142 15888
spec 24200 1 24201
subst 24189 12721 24190 24197 24202
subst 24189 24190 24184 24191 24203
= 24185 13
spec 10454 5 10455
refl 11206
law 24207
subst 24205 11085 23111 24206 24208
subst 24187 23702 24184 24204 24209
subst 24186 11206 24184 24210 24208
+ 142 13
+ 255 11149
= 24213 1
+ 5 14194
= 24215 8
refl 24080
law 24217
subst 24216 11085 23111 24206 24218
spec 10697 1 10698
spec 16375 5 24220
subst 24214 24080 24184 24219 24221
= 24178 2187
refl 12720
law 24224
subst 24223 8 13 11171 24225
subst 24179 24212 24184 24222 24226
subst 24179 24184 11206 24211 24227
subst 24180 11085 127 24183 24228
subst 24179 128 17 23760 24229
mp 24176 24177 24230
intro 24231
mp 5039 3062 24232
intro 24233
gen 24234
mp 131 3062 24235
intro 24236
dne 24237
mp 2172 3062 24238
intro 24239
gen 24240
mp 131 3062 24241
intro 24242
dne 24243
intro 24244
intro 24245
gen 24246
gen 24247
gen 24248
mp 141 24175 24249
intro 24250
= 10248 1
spec 121 0 3062
= 12464 1
subst 24254 5 1 3062 10250
mp 24252 24253 24255
intro 24256
intro 24257
gen 24258
gen 24259
mp 126 24251 24260
intro 24261
= 18469 208
spec 115 51 3062
= 1 6
subst 24265 208 445 18488 23498
subst 18473 445 208 24266 18471
mp 24263 24264 24267
intro 24268
gen 24269
mp 118 24262 24270
intro 24271
spec 110 1 3062
mp 3 24273 9250
intro 24274
gen 24275
mp 113 24272 24276
intro 24277
= 18474 1
spec 105 0 3062
mp 24279 24280 18478
intro 24281
gen 24282
mp 108 24278 24283
intro 24284
= 21039 0
spec 100 0 3062
mul0 1
law 24288
mp 24286 24287 24289
intro 24290
gen 24291
mp 103 24285 24292
intro 24293
spec 95 1 3062
mp 56 24295 11872
intro 24296
gen 24297
mp 98 24294 24298
intro 24299
spec 90 51 3062
mp 53 24301 4454
intro 24302
gen 24303
mp 93 24300 24304
intro 24305
* 69 208
* 17 236
= 24307 24308
imp 84 24309
all 24310
* 59 0
* 5 21039
= 24312 24313
ind 84
* 69 0
= 24316 1
= 9043 70
= 1 9824
refl 21039
law 24320
subst 24319 21039 0 24289 24321
refl 9824
law 24323
subst 24318 0 21039 24322 24324
= 1 9043
mul0 5
law 24327
subst 24326 9824 0 24328 24324
subst 3661 9824 24313 24325 24329
mul0 59
law 24331
subst 24317 0 24313 24330 24332
mp 24314 24315 24333
* 898 6
= 24335 1
+ 82 69
* 898 5
+ 24338 898
= 24339 1
+ 83 69
+ 19129 898
= 24342 1
+ 59 5
* 17 24344
+ 69 17
* 127 24346
= 24347 793
= 1 23085
mulS 5 1
law 24350
refl 236
law 24352
subst 24349 236 24344 24351 24353
refl 24345
law 24355
subst 24348 24344 236 24354 24356
= 1 24347
* 127 1446
+ 19129 793
= 24359 24360
spec 16790 59 16791
spec 24361 5 24362
subst 24358 24345 24341 24363 24356
subst 24343 24345 24308 24357 24364
= 24339 18236
refl 24337
law 24367
subst 24366 82 83 3062 24368
subst 24340 24341 24308 24365 24369
mulS 69 1
law 24371
subst 24336 24337 24308 24370 24372
intro 24373
gen 24374
mp 24311 24334 24375
gen 24376
gen 24377
mp 87 24306 24378
intro 24379
* 11181 5
= 24381 1
* 1 18
* 5 11181
= 24384 1
+ 2221 64
+ 1937 5784
= 24387 1
+ 70 64
+ 163 5784
= 24390 9003
spec 66 1 3062
spec 65 5 24392
refl 24389
law 24394
subst 24391 64 59 24393 24395
= 24387 23164
spec 65 17 24392
refl 24386
law 24399
subst 24397 2221 70 24398 24400
subst 24388 24389 77 24396 24401
* 5 128
+ 1937 59
= 24403 24404
spec 73 17 16030
spec 24405 5 24406
subst 24385 24386 77 24402 24407
* 11181 1
* 1 11181
= 24409 24410
spec 66 18 3062
spec 24411 1 24412
subst 24382 24383 77 24408 24413
gen 24414
gen 24415
gen 24416
mp 81 24380 24417
intro 24418
* 17 23289
+ 69 235
= 24420 24421
imp 72 24422
all 24423
* 5 18474
+ 59 9824
= 24425 24426
ind 72
* 17 10248
= 24429 1
= 69 1
+ 59 0
+ 69 0
= 24433 1446
refl 24432
law 24435
subst 24434 0 9824 24329 24436
= 1 24433
add0 59
law 24439
subst 24438 24432 59 24440 24436
subst 24431 24432 24426 24437 24441
= 24429 70
refl 24425
law 24444
subst 24443 18474 1 18478 24445
subst 24430 59 24426 24442 24446
mp 24427 24428 24447
* 127 23304
= 24449 1
* 17 9
* 127 23302
= 24452 1
+ 68 17
* 127 18
+ 24455 127
= 24456 1
+ 71 17
+ 898 163
+ 24459 127
= 24460 1
+ 70 17
+ 69 24462
+ 163 127
+ 898 24464
= 24465 1645
mulS 17 1
law 24467
subst 23006 235 24462 24468 23008
refl 24463
law 24470
subst 24466 24462 235 24469 24471
+ 24459 1
+ 898 9003
= 24473 24474
+ 9303 1
+ 1676 8
= 24476 24477
all 24478
spec 23 69 3062
spec 24479 70 24480
spec 24475 17 24481
subst 24461 24463 24421 24472 24482
= 24456 10740
refl 24454
law 24485
subst 24484 68 71 3062 24486
subst 24457 24458 24421 24483 24487
mulS 17 8
law 24489
subst 24453 24454 24421 24488 24490
= 24449 793
refl 24420
law 24493
subst 24492 23289 9 23307 24494
subst 24450 24451 24421 24491 24495
intro 24496
gen 24497
mp 24424 24448 24498
gen 24499
gen 24500
mp 75 24419 24501
intro 24502
= 236 21889
imp 65 24504
all 24505
= 21039 48
ind 65
= 9824 1
subst 20877 48 0 20876 20879
subst 24509 0 48 24510 24289
mp 24507 24508 24511
= 23085 1
= 24346 1
+ 64 5
* 6 17
= 1 24516
spec 62 1 3062
spec 61 5 24518
refl 21889
law 24520
subst 24517 21889 24515 24519 24521
= 24346 42
refl 24344
law 24524
subst 24523 59 64 3062 24525
subst 24514 24515 21889 24522 24526
subst 24513 24344 21889 24527 24351
intro 24528
gen 24529
mp 24506 24512 24530
gen 24531
mp 67 24503 24532
intro 24533
* 6 208
+ 236 208
= 24535 24536
imp 61 24537
all 24538
+ 21039 0
= 22024 24540
ind 61
= 22028 1
+ 9824 0
= 1 24544
add0 21039
law 24546
refl 24540
law 24548
subst 24545 24540 21039 24547 24549
subst 3661 21039 24540 24550 24322
subst 24543 0 24540 24551 22032
mp 24541 24542 24552
* 183 6
= 24554 1
+ 9576 183
= 24556 1
+ 60 6
+ 69 5
+ 24559 183
= 24560 1
+ 60 5
s 24562
+ 24559 17
s 24564
= 24565 1
+ 24344 1
s 24567
+ 24346 5
s 24569
= 24570 1
+ 24344 208
+ 24346 6
= 24573 23523
refl 24572
law 24575
subst 24574 24344 236 24354 24576
= 1 24573
addS 24344 1
law 24579
subst 24578 24572 24568 24580 24576
subst 24571 24572 24536 24577 24581
= 24565 208
+ 24559 1
+ 1446 5
= 24584 24585
+ 984 1
+ 1645 5
= 24587 24588
all 24589
spec 29 59 3062
spec 24590 1 24591
spec 24586 5 24592
refl 24563
law 24594
subst 24583 24562 24567 24593 24595
subst 24566 24568 24536 24582 24596
addS 60 5
law 24598
subst 24561 24563 24536 24597 24599
= 24556 23527
subst 24601 58 60 3062 22152
subst 24557 24558 24536 24600 24602
mulS 6 1
law 24604
subst 24555 22150 24536 24603 24605
intro 24606
gen 24607
mp 24539 24553 24608
gen 24609
mp 63 24534 24610
intro 24611
* 51 208
= 24613 208
imp 56 24614
all 24615
* 51 0
= 24617 0
ind 56
mul0 51
law 24620
mp 24618 24619 24621
* 51 6
= 24623 1
+ 55 51
+ 373 51
= 24626 1
+ 55 0
s 24628
+ 373 0
s 24630
= 24631 1
s 55
= 374 208
refl 24633
law 24635
subst 24634 55 1 3062 24636
= 24631 208
add0 55
law 24639
refl 24629
law 24641
subst 24638 24628 55 24640 24642
subst 24632 24633 208 24637 24643
addS 55 0
law 24645
subst 24627 24629 208 24644 24646
mulS 51 1
law 24648
subst 24624 24625 208 24647 24649
intro 24650
gen 24651
mp 24616 24622 24652
mp 57 24612 24653
intro 24654
= 1962 1
+ 21039 1
+ 9824 5
= 24658 1
= 24658 13
refl 24657
law 24661
subst 24660 21039 0 24289 24662
subst 24659 2 1 9250 24663
mulS 1 0
law 24665
subst 24656 24657 1 24664 24666
gen 24667
mp 54 24655 24668
intro 24669
* 0 208
= 24671 0
imp 49 24672
all 24673
* 0 0
= 24675 0
ind 49
mul0 0
law 24678
mp 24676 24677 24679
* 0 6
= 24681 1
+ 48 0
+ 9253 0
= 24684 1
add0 48
law 24686
subst 24685 48 0 3062 24687
mulS 0 1
law 24689
subst 24682 24683 0 24688 24690
intro 24691
gen 24692
mp 24674 24680 24693
mp 50 24670 24694
intro 24695
= 128 25
imp 24697 21363
= 143 8
imp 24699 4769
all 24700
spec 40 17 3062
spec 24701 5 24702
spec 24698 1 24703
= 150 1
= 10705 1
spec 14 5 18470
subst 24706 13 8 24707 3062
subst 24705 42 8 24708 10743
mp 36 24704 24709
intro 24710
gen 24711
gen 24712
gen 24713
mp 47 24696 24714
intro 24715
+ 17 208
= 24717 23289
imp 24718 37
imp 38 24719
all 24720
= 10248 18474
imp 24722 119
ind 38
subst 24254 18474 1 18478 3062
subst 1692 10248 1 24725 23539
intro 24726
mp 24723 24724 24727
= 23575 9
inj 25 8
law 24730
+ 127 6
= 24732 1
subst 24733 23289 9 23307 3062
= 1 24732
addS 17 1
law 24736
refl 24717
law 24738
subst 24735 24717 23575 24737 24739
subst 23578 24717 9 24734 24740
mp 24729 24731 24741
mp 36 3062 24742
intro 24743
intro 24744
gen 24745
mp 24721 24728 24746
gen 24747
gen 24748
mp 41 24716 24749
intro 24750
+ 127 18
= 24752 1
+ 11181 5
= 24754 1
+ 11149 1
+ 11267 1
= 24757 16643
spec 15887 17 15888
spec 24758 1 24759
= 24754 13
spec 10741 5 10742
refl 19
law 24763
subst 24761 18 11149 24762 24764
subst 24755 24756 31 24760 24765
= 1 24754
+ 11181 1
= 24768 16642
spec 12740 5 12741
spec 24769 1 24770
subst 24767 19 20 24771 24764
subst 24753 19 31 24766 24772
gen 24773
gen 24774
gen 24775
mp 35 24751 24776
intro 24777
+ 17 13
+ 150 17
= 1 24780
spec 12740 1 12741
spec 15886 5 24782
refl 26
law 24784
subst 24781 26 24779 24783 24785
= 24752 128
refl 20
law 24788
subst 24787 8 13 11171 24789
subst 24753 24779 26 24786 24790
subst 24755 20 26 24791 24771
gen 24792
gen 24793
gen 24794
mp 30 24778 24795
intro 24796
+ 18 208
+ 17 23289
= 24798 24799
imp 21 24800
all 24801
+ 8 0
+ 5 18474
= 24803 24804
ind 21
+ 18 0
= 24807 1
= 18 25
= 1 10248
refl 18474
law 24811
subst 24810 18474 1 18478 24812
refl 8
law 24814
subst 24809 1 18474 24813 24815
add0 8
law 24817
subst 24808 8 24804 24816 24818
mp 24805 24806 24819
+ 11181 6
= 24821 1
s 19
s 24754
= 24824 1
s 20
s 24752
= 24827 1
+ 17 9
+ 127 23302
= 24830 128
refl 24829
law 24832
subst 24831 9 23289 23310 24833
= 1 24830
addS 17 8
law 24836
subst 24835 24829 24826 24837 24833
subst 24828 24829 24799 24834 24838
= 24824 208
refl 24823
law 24841
subst 24840 19 20 3062 24842
subst 24825 24826 24799 24839 24843
addS 18 1
law 24845
subst 24822 24823 24799 24844 24846
intro 24847
gen 24848
mp 24802 24820 24849
gen 24850
gen 24851
mp 24 24797 24852
intro 24853
= 23289 18419
imp 14 24855
all 24856
= 18474 2
ind 14
= 1 11207
refl 2
law 24861
subst 24860 2 1 9250 24862
subst 24252 1 2 24863 18478
mp 24858 24859 24864
s 13
= 1 18422
spec 11 1 3062
spec 10 5 24868
subst 24867 18419 24866 24869 18490
= 23302 208
refl 9
law 24872
subst 24871 8 13 3062 24873
subst 23303 24866 18419 24870 24874
subst 23535 9 18419 24875 23307
intro 24876
gen 24877
mp 24857 24865 24878
gen 24879
mp 16 24854 24880
intro 24881
+ 6 208
s 23289
= 24883 24884
imp 10 24885
all 24886
+ 208 0
= 24888 18475
ind 10
+ 6 0
= 24891 1
subst 23479 1 18474 24813 23498
add0 208
law 24894
subst 24892 208 18475 24893 24895
mp 24889 24890 24896
+ 183 6
= 24898 1
s 7
s 18425
= 24901 1
s 9
s 23302
= 24904 208
refl 24903
law 24906
subst 24905 9 23289 23310 24907
= 24901 208
refl 24900
law 24910
subst 24909 7 9 3062 24911
subst 24902 24903 24884 24908 24912
addS 6 1
law 24914
subst 24899 24900 24884 24913 24915
intro 24916
gen 24917
mp 24887 24897 24918
gen 24919
mp 12 24882 24920
intro 24921
+ 0 208
= 24923 208
imp 3 24924
all 24925
+ 0 0
= 24927 0
ind 3
add0 0
law 24930
mp 24928 24929 24931
+ 0 6
= 24933 1
s 2
s 11207
= 24936 208
refl 24935
law 24938
subst 24937 2 1 3062 24939
addS 0 1
law 24941
subst 24934 24935 208 24940 24942
intro 24943
gen 24944
mp 24926 24932 24945
mp 4 24922 24946"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 13
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 12
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 10
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 13 result3
    (link Peanis.Theory.pa target part3.rest 12 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 13 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 10 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 10 result16
    (link Peanis.Theory.pa target part16.rest 2 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n1 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ ((∃ n5 : Nat, ((n1 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n4 = n0))))))))))) :=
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
