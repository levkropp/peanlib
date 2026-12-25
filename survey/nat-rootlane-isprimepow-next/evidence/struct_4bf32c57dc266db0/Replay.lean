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
= 71 2
= 13 2
imp 153 154
imp 153 4
= 19 71
imp 157 4
all 158
imp 159 4
* 71 0
= 161 58
imp 162 4
all 163
imp 164 4
= 19 6
imp 166 4
all 167
imp 168 4
= 64 58
imp 170 4
all 171
imp 172 4
= 24 81
imp 174 4
all 175
imp 176 4
imp 177 4
imp 173 178
imp 169 179
all 180
imp 181 4
imp 165 182
imp 183 4
imp 184 4
imp 160 185
imp 186 4
imp 156 187
imp 188 4
imp 155 189
imp 190 4
= 8 2
imp 153 192
= 19 13
imp 194 4
all 195
imp 196 4
* 13 0
= 198 58
imp 199 4
all 200
imp 201 4
= 64 71
imp 203 4
all 204
imp 205 4
imp 206 178
imp 169 207
all 208
imp 209 4
imp 202 210
imp 211 4
imp 212 4
imp 197 213
imp 214 4
imp 156 215
imp 216 4
imp 193 217
imp 218 4
= 24 71
imp 220 4
all 221
imp 222 4
= 0 13
imp 5 224
imp 223 225
all 226
imp 227 4
imp 197 228
imp 229 4
+ 71 0
= 231 2
imp 232 4
all 233
imp 234 4
= 8 1
imp 235 236
= 58 1
imp 238 236
v n8
= 57 240
imp 241 4
all 242
imp 243 4
v n9
* 6 245
s 246
+ 247 0
= 248 87
imp 249 4
all 250
imp 251 4
+ 92 246
= 71 253
imp 254 4
all 255
imp 256 4
imp 257 4
imp 252 258
imp 259 4
imp 80 260
imp 244 261
all 262
all 263
+ 107 0
s 81
* 266 6
s 267
= 265 268
imp 269 4
all 270
imp 271 4
* 0 268
+ 273 13
= 8 274
imp 275 4
all 276
imp 277 4
imp 278 4
imp 272 279
imp 280 4
imp 281 4
imp 264 282
imp 283 4
imp 284 4
imp 55 285
imp 286 4
imp 287 4
all 288
imp 289 4
imp 290 4
all 291
imp 292 4
* 0 6
= 294 81
imp 295 4
imp 293 296
imp 297 4
imp 298 4
all 299
imp 300 4
imp 238 4
= 161 6
imp 303 4
all 304
imp 305 4
imp 306 4
imp 302 307
imp 160 308
imp 309 4
imp 301 310
imp 311 4
imp 312 4
imp 239 313
imp 314 4
imp 315 4
imp 237 316
imp 317 4
imp 318 4
all 319
imp 320 4
imp 230 321
imp 230 4
= 6 1
imp 323 324
imp 325 4
imp 322 326
imp 327 4
= 57 81
imp 329 4
all 330
imp 331 4
* 6 240
s 333
+ 334 0
= 335 87
imp 336 4
all 337
imp 338 4
+ 92 333
= 71 340
imp 341 4
all 342
imp 343 4
imp 344 4
imp 339 345
imp 346 4
imp 80 347
imp 332 348
all 349
all 350
s 71
* 352 6
s 353
= 265 354
imp 355 4
all 356
imp 357 4
* 0 354
+ 359 13
= 8 360
imp 361 4
all 362
imp 363 4
imp 364 4
imp 358 365
imp 366 4
imp 367 4
imp 351 368
imp 369 4
imp 370 4
imp 55 371
imp 372 4
imp 373 4
all 374
imp 375 4
imp 376 4
all 377
imp 378 4
= 0 71
imp 379 380
imp 328 381
imp 219 382
imp 191 383
all 384
all 385
all 386
all 387
imp 152 388
imp 388 152
imp 390 4
imp 389 391
imp 392 4
imp 5 393
all 394"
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
imp 2052 2618
= 1582 255
imp 2692 89
all 2693
imp 2694 89
imp 1685 2055
imp 630 2696
all 2697
imp 2698 89
imp 2695 2699
imp 2700 89
imp 2701 89
imp 2267 2702
imp 2703 89
imp 2054 2704
imp 2705 89
imp 2691 2706
imp 2707 89
imp 2052 688
imp 1644 2055
imp 630 2710
all 2711
imp 2712 89
imp 1789 2713
imp 2714 89
imp 2715 89
imp 1883 2716
imp 2717 89
imp 2054 2718
imp 2719 89
imp 2709 2720
imp 2721 89
= 255 0
imp 2723 1460
= 64 392
imp 2725 89
imp 2647 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2723 89
imp 2732 2268
imp 2267 2733
imp 2734 89
imp 2731 2735
imp 2736 89
imp 2737 89
imp 2724 2738
imp 2739 89
imp 2740 89
imp 2635 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 1889 2746
imp 2747 2670
imp 2748 89
imp 1128 547
all 2750
all 2751
imp 2752 1205
imp 2753 89
imp 2754 89
imp 387 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 2553
imp 2749 2764
imp 2722 2765
imp 2708 2766
all 2767
all 2768
all 2769
all 2770
imp 2617 2771
all 2772
= 254 127
imp 2774 89
all 2775
imp 2776 89
s 161
+ 2778 1
= 2779 163
imp 2780 89
all 2781
imp 2782 89
imp 123 2783
imp 852 2784
imp 2777 2785
all 2786
all 2787
all 2788
all 2789
imp 2279 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
all 2796
all 2797
imp 2547 89
all 2799
imp 2800 89
all 2801
all 2802
= 1645 5
imp 2804 89
all 2805
imp 2806 89
imp 1216 2807
all 2808
all 2809
imp 705 2810
all 2811
imp 1216 2617
imp 852 2813
imp 1889 2814
all 2815
all 2816
all 2817
= 8 255
imp 2819 89
all 2820
imp 2821 89
+ 1901 1
= 2823 1982
imp 2824 89
all 2825
imp 2826 89
+ 1987 479
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
imp 2575 2836
imp 2837 89
imp 2838 89
imp 387 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 756 2848
imp 2849 89
imp 2850 89
imp 1950 2851
imp 2852 89
imp 2853 89
imp 2822 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 913 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2599 2865
imp 2051 2866
imp 690 2867
all 2868
all 2869
all 2870
imp 705 2617
imp 2771 2872
all 2873
imp 2771 2617
hyp
spec 2772 1 2876
mp 2617 2877 2876
intro 2878
mp 2772 2876 2879
spec 2873 1 2876
mp 2771 2881 2876
mp 705 2882 2876
intro 2883
mp 2875 2880 2884
intro 2885
intro 2886
gen 2887
intro 2888
spec 686 1 2876
+ 474 1
= 2891 1982
imp 2892 89
all 2893
imp 2894 89
+ 1987 392
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
imp 2903 89
imp 2575 2904
imp 2905 89
imp 2906 89
imp 387 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 756 2916
imp 2917 89
imp 2918 89
imp 1950 2919
imp 2920 89
imp 2921 89
imp 913 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 872 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 577 2419
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2384 2313
imp 1883 2939
imp 2940 89
imp 2938 2941
imp 2942 89
imp 2943 89
imp 2403 2944
imp 2945 89
imp 2946 89
imp 2302 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 1950 2952
imp 2953 2545
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
spec 2802 5 2876
spec 2958 1 2959
imp 2763 89
all 2961
imp 2962 89
spec 1251 5 2876
spec 2963 1 2964
= 8 392
imp 2966 89
all 2967
imp 2968 89
s 531
+ 2970 1
= 2971 1982
imp 2972 89
all 2973
imp 2974 89
+ 1987 531
= 17 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2975 2981
imp 2982 89
imp 2983 89
imp 2575 2984
imp 2985 89
imp 2986 89
imp 387 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 756 2996
imp 2997 89
imp 2998 89
imp 1950 2999
imp 3000 89
imp 3001 89
imp 2969 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 2822 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
= 2891 1111
imp 3014 89
all 3015
imp 3016 89
+ 1116 392
= 17 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3017 3023
imp 3024 89
imp 3025 89
imp 1204 3026
imp 3027 89
imp 3028 89
imp 387 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 1033 547
all 3038
all 3039
imp 3040 2836
imp 3041 89
imp 3042 89
imp 387 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
= 8 479
imp 3052 89
all 3053
imp 3054 89
s 1167
+ 3056 1
= 3057 1982
imp 3058 89
all 3059
imp 3060 89
+ 1987 1167
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
imp 3069 89
imp 2575 3070
imp 3071 89
imp 3072 89
imp 387 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 756 3082
imp 3083 89
imp 3084 89
imp 1950 3085
imp 3086 89
imp 3087 89
imp 3055 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 2969 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3051 3099
imp 2708 3100
imp 2054 3101
= 255 51
imp 3103 89
imp 3103 677
= 70 392
imp 3106 89
all 3107
imp 3108 89
= 59 479
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 964 3114
imp 630 3115
all 3116
imp 3117 89
imp 3109 3118
imp 3119 89
imp 3120 89
imp 722 3121
imp 3122 89
imp 3104 3123
imp 3124 89
imp 3105 3125
imp 3126 89
= 8 531
imp 3128 89
all 3129
imp 3130 89
s 2094
+ 3132 1
= 3133 1982
imp 3134 89
all 3135
imp 3136 89
+ 1987 2094
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3137 3143
imp 3144 89
imp 3145 89
imp 2575 3146
imp 3147 89
imp 3148 89
imp 387 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 756 3158
imp 3159 89
imp 3160 89
imp 1950 3161
imp 3162 89
imp 3163 89
imp 3131 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3055 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 2995 3175
imp 3127 3176
imp 3104 3177
all 3178
spec 2870 127 2876
spec 3179 17 3180
spec 3102 5 3181
mp 2620 3182 2876
mp 2634 3183 2876
imp 2191 1729
imp 2723 1729
imp 2166 2726
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 2732 2132
imp 2093 3192
imp 3193 89
imp 3191 3194
imp 3195 89
imp 3196 89
imp 3186 3197
imp 3198 89
imp 3199 89
imp 3185 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 2559 3205
imp 2561 1460
imp 3207 89
imp 3206 3208
imp 3209 89
imp 577 2553
imp 3210 3211
imp 2708 3212
imp 2708 3213
imp 3103 2052
= 1549 392
imp 3216 89
all 3217
imp 3218 89
= 7 392
imp 3220 89
all 3221
imp 3222 89
imp 3223 3114
imp 630 3224
all 3225
imp 3226 89
imp 3219 3227
imp 3228 89
imp 3229 89
imp 2093 3230
imp 3231 89
imp 3104 3232
imp 3233 89
imp 3215 3234
imp 3235 89
= 1 255
imp 705 3237
imp 1797 3238
all 3239
imp 3240 89
imp 2093 3241
imp 3242 89
imp 2338 1460
= 392 0
imp 3245 1460
imp 1333 2358
all 3247
all 3248
imp 3249 2209
imp 3250 89
imp 3251 89
imp 387 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
= 64 479
imp 3261 89
imp 3260 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3245 89
imp 3268 2429
imp 2383 3269
imp 3270 89
imp 3267 3271
imp 3272 89
imp 3273 89
imp 3246 3274
imp 3275 89
imp 3276 89
imp 3244 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3243 3282
imp 3243 89
imp 3284 747
imp 3285 89
imp 3283 3286
imp 3287 89
imp 1282 3237
imp 3288 3289
imp 3236 3290
imp 3236 3291
all 3292
= 392 51
imp 3294 3103
imp 3294 89
= 2385 479
imp 3297 89
all 3298
imp 3299 89
= 7 479
imp 3301 89
all 3302
imp 3303 89
= 59 531
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3304 3309
imp 630 3310
all 3311
imp 3312 89
imp 3300 3313
imp 3314 89
imp 3315 89
imp 2383 3316
imp 3317 89
imp 3296 3318
imp 3319 89
imp 3295 3320
imp 3321 89
imp 3294 688
= 793 479
imp 3324 89
all 3325
imp 3326 89
imp 1644 3309
imp 630 3328
all 3329
imp 3330 89
imp 3327 3331
imp 3332 89
imp 3333 89
imp 1883 3334
imp 3335 89
imp 3296 3336
imp 3337 89
imp 3323 3338
imp 3339 89
= 479 0
imp 3341 1460
= 64 531
imp 3343 89
imp 2647 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3341 89
imp 3350 2268
imp 2267 3351
imp 3352 89
imp 3349 3353
imp 3354 89
imp 3355 89
imp 3342 3356
imp 3357 89
imp 3358 89
imp 2635 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 1889 3364
imp 3365 2670
imp 3366 89
imp 1128 2110
all 3368
all 3369
imp 3370 1205
imp 3371 89
imp 3372 89
imp 387 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
= 1 392
imp 3381 3382
imp 3367 3383
imp 3340 3384
imp 3322 3385
all 3386
all 3387
= 479 51
imp 3389 2618
imp 3389 89
= 1582 531
imp 3392 89
all 3393
imp 3394 89
= 59 1167
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 1685 3400
imp 630 3401
all 3402
imp 3403 89
imp 3395 3404
imp 3405 89
imp 3406 89
imp 2267 3407
imp 3408 89
imp 3391 3409
imp 3410 89
imp 3390 3411
imp 3412 89
imp 3389 688
= 793 531
imp 3415 89
all 3416
imp 3417 89
imp 1644 3400
imp 630 3419
all 3420
imp 3421 89
imp 3418 3422
imp 3423 89
imp 3424 89
imp 1883 3425
imp 3426 89
imp 3391 3427
imp 3428 89
imp 3414 3429
imp 3430 89
= 531 0
imp 3432 1460
= 64 1167
imp 3434 89
imp 2647 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3432 89
imp 3441 2268
imp 2267 3442
imp 3443 89
imp 3440 3444
imp 3445 89
imp 3446 89
imp 3433 3447
imp 3448 89
imp 3449 89
imp 2635 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 1889 3455
imp 3456 2670
imp 3457 89
= 1 479
imp 2763 3459
imp 3458 3460
imp 3431 3461
imp 3413 3462
all 3463
all 3464
all 3465
spec 3466 17 2876
spec 3388 17 3467
spec 3293 5 3468
spec 3214 1 3469
mp 2634 3470 2876
mp 2634 3471 2876
mp 2672 3472 2876
mp 1216 3473 2876
subst 577 1 127 3474 2876
mp 3037 3184 3475
mp 3013 2876 3476
intro 3477
gen 3478
mp 1249 2965 3479
intro 3480
dne 3481
mp 2865 2876 3482
intro 3483
gen 3484
mp 2800 2960 3485
intro 3486
dne 3487
mp 2933 2876 3488
intro 3489
gen 3490
mp 685 2890 3491
intro 3492
dne 3493
intro 3494
intro 3495
gen 3496
mp 2874 2889 3497
intro 3498
imp 2763 2617
imp 852 3500
imp 2559 3501
all 3502
spec 2817 5 2876
spec 3503 1 3504
spec 2815 17 3505
imp 2618 441
imp 249 2621
imp 630 3508
all 3509
imp 3510 89
imp 659 3511
imp 3512 89
imp 3513 89
imp 630 3514
imp 3515 89
imp 2620 3516
imp 3517 89
imp 3507 3518
imp 3519 89
imp 3520 712
spec 812 17 2876
mp 690 3522 2876
spec 3521 5 3523
mp 2051 3524 2876
mp 1950 3506 3525
= 0 1
imp 3527 89
imp 3528 756
imp 112 3529
spec 225 0 2876
spec 3530 1 3531
spec 112 1 2876
mp 112 3532 3533
= 2009 374
imp 3535 89
all 3536
imp 3537 89
+ 379 255
= 17 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3538 3544
imp 3545 89
imp 3546 89
imp 415 3547
imp 3548 89
imp 3549 89
imp 387 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 391 495
all 3559
all 3560
imp 3561 429
imp 3562 89
imp 3563 89
imp 387 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 441
spec 443 5 2876
spec 3573 17 3574
imp 1033 495
all 3576
all 3577
imp 3578 2904
imp 3579 89
imp 3580 89
imp 387 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
subst 3589 1 0 2876 2876
mp 3558 3575 3590
mp 688 2876 3591
intro 3592
refl 0
law 3594
subst 206 0 1 2876 3595
mp 206 3593 3596
intro 3597
mp 3528 3534 3598
mp 756 3526 3599
mp 2599 3600 2876
intro 3601
intro 3602
intro 3603
gen 3604
gen 3605
gen 3606
mp 2871 3499 3607
intro 3608
= 254 1982
imp 3610 89
all 3611
imp 3612 89
+ 1987 142
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
imp 3040 3622
imp 3623 89
imp 3624 89
imp 387 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 756 3634
imp 3635 89
imp 3636 89
imp 2559 3637
imp 3638 89
imp 3639 89
imp 219 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 136 3646
imp 3647 89
spec 2615 17 2876
= 128 898
imp 3650 89
all 3651
imp 3652 89
= 143 1676
imp 3654 89
all 3655
imp 3656 89
+ 1676 1
= 3658 5
imp 3659 89
all 3660
imp 3661 89
imp 3662 1081
imp 3657 3663
= 2187 17
imp 3665 89
all 3666
imp 3667 89
= 2187 5
imp 3669 89
all 3670
imp 3671 89
imp 123 3672
imp 3668 3673
all 3674
spec 140 17 2876
spec 3675 69 3676
spec 3664 1 3677
* 127 51
+ 3679 1
= 3680 898
imp 3681 89
all 3682
imp 3683 89
= 128 3679
imp 3685 89
all 3686
imp 3687 89
* 142 51
= 143 3689
imp 3690 89
all 3691
imp 3692 89
+ 3689 1
= 3694 5
imp 3695 89
all 3696
imp 3697 89
imp 3698 1081
imp 3693 3699
* 17 51
spec 3675 3701 3676
spec 3700 69 3702
= 17 3701
= 127 1
imp 3705 1081
spec 125 17 2876
spec 3706 3701 3707
= 1 3679
spec 53 17 2876
refl 3701
law 3711
subst 3709 3701 17 3710 3712
mp 3704 3708 3713
mp 3688 3703 3714
= 1645 898
imp 3716 89
all 3717
imp 3718 89
= 3694 1676
imp 3720 89
all 3721
imp 3722 89
imp 3662 3698
imp 3723 3724
* 255 51
+ 3726 1
= 3727 17
imp 3728 89
all 3729
imp 3730 89
= 3727 5
imp 3732 89
all 3733
imp 3734 89
imp 123 3735
imp 3731 3736
all 3737
spec 140 3701 2876
spec 3738 69 3739
spec 3725 69 3740
= 128 127
imp 3742 89
all 3743
imp 3744 89
= 143 142
imp 3746 89
all 3747
imp 3748 89
= 3694 1580
imp 3750 89
all 3751
imp 3752 89
imp 756 3753
imp 3749 3754
= 2187 255
imp 3756 89
all 3757
imp 3758 89
* 255 17
+ 3760 1
= 3761 1547
imp 3762 89
all 3763
imp 3764 89
imp 123 3765
imp 3759 3766
all 3767
= 2334 127
imp 3769 89
all 3770
imp 3771 89
* 392 17
+ 3773 1
= 3774 163
imp 3775 89
all 3776
imp 3777 89
imp 123 3778
imp 3772 3779
all 3780
all 3781
spec 172 17 2876
spec 3782 17 3783
spec 3768 51 3784
spec 3755 5 3785
spec 107 17 2876
mp 3745 3786 3787
mp 852 3788 2876
mp 3684 3741 3789
= 69 69
= 898 1
imp 3792 3662
spec 125 69 2876
spec 3793 69 3794
refl 69
law 3796
mp 3791 3795 3797
mp 3719 3790 3798
mp 3684 3715 3799
mp 3653 3678 3800
imp 577 3662
= 3761 5
imp 3803 89
all 3804
imp 3805 89
imp 1282 3806
all 3807
spec 2811 17 2876
= 51 17
= 51 1
imp 3811 89
imp 630 3812
spec 204 51 2876
spec 3813 17 3814
mp 1883 2876 2876
intro 3816
intro 3817
mp 1888 2876 3818
intro 3819
dne 3820
mp 1883 3815 3821
refl 17
law 3823
subst 1461 17 51 2876 3824
mp 3810 3822 3825
intro 3826
mp 690 3809 3827
spec 3808 5 3828
spec 3802 1 3829
mp 1216 3830 2876
mp 2807 3801 3831
mp 136 2876 3832
imp 852 1248
imp 3834 89
imp 3835 89
imp 1889 3836
imp 3837 89
imp 3838 89
imp 123 3839
imp 3840 89
spec 3643 5 2876
= 25 898
imp 3843 89
all 3844
imp 3845 89
= 128 1676
imp 3847 89
all 3848
imp 3849 89
imp 3662 136
imp 3850 3851
imp 123 1081
imp 2172 3853
all 3854
spec 140 5 2876
spec 3855 69 3856
spec 3852 1 3857
* 51 17
+ 3859 1
= 3860 898
imp 3861 89
all 3862
imp 3863 89
= 25 3859
imp 3865 89
all 3866
imp 3867 89
* 51 127
= 128 3869
imp 3870 89
all 3871
imp 3872 89
+ 3869 1
= 3874 5
imp 3875 89
all 3876
imp 3877 89
imp 3878 136
imp 3873 3879
spec 3855 373 3856
spec 3880 69 3881
= 5 373
imp 1692 136
spec 125 5 2876
spec 3884 373 3885
= 1 3859
spec 56 5 2876
refl 373
law 3889
subst 3887 373 5 3888 3890
mp 3883 3886 3891
mp 3868 3882 3892
= 3874 1676
imp 3894 89
all 3895
imp 3896 89
imp 3662 3878
imp 3897 3898
* 51 142
+ 3900 1
= 3901 17
imp 3902 89
all 3903
imp 3904 89
= 3901 5
imp 3906 89
all 3907
imp 3908 89
imp 123 3909
imp 3905 3910
all 3911
spec 140 373 2876
spec 3912 69 3913
spec 3899 69 3914
= 25 17
imp 3916 89
all 3917
imp 3918 89
= 3874 1580
imp 3920 89
all 3921
imp 3922 89
imp 136 3923
imp 909 3924
= 445 255
imp 3926 89
all 3927
imp 3928 89
= 3860 1547
imp 3930 89
all 3931
imp 3932 89
imp 123 3933
imp 3929 3934
all 3935
= 3860 163
imp 3937 89
all 3938
imp 3939 89
imp 123 3940
imp 1019 3941
all 3942
all 3943
spec 172 51 2876
spec 3944 17 3945
spec 3936 5 3946
spec 3925 5 3947
= 445 371
imp 3949 89
all 3950
imp 3951 89
imp 630 756
imp 3952 3953
imp 123 756
imp 852 3955
all 3956
spec 140 51 2876
spec 3957 371 3958
spec 3954 17 3959
spec 117 51 2876
mp 3952 3960 3961
mp 1883 3962 3821
mp 1019 3948 3963
spec 107 5 2876
mp 3919 3964 3965
mp 3864 3915 3966
mp 3719 3967 3798
mp 3864 3893 3968
mp 3846 3858 3969
mp 2807 3970 3831
mp 123 2876 3971
mp 1889 2876 2876
mp 852 2876 2876
mp 1216 3974 2876
intro 3975
mp 3835 3973 3976
intro 3977
mp 3838 3972 3978
intro 3979
mp 3841 3842 3980
intro 3981
mp 3645 3833 3982
intro 3983
mp 3648 3649 3984
intro 3985
intro 3986
intro 3987
intro 3988
gen 3989
gen 3990
gen 3991
mp 2818 3609 3992
intro 3993
* 127 183
+ 3995 1
= 3996 5
imp 3997 89
all 3998
imp 3999 89
imp 526 4000
all 4001
imp 2809 4002
all 4003
* 17 0
+ 4005 1
= 4006 5
imp 4007 89
all 4008
imp 4009 89
imp 440 4010
all 4011
ind 2809
= 4006 0
imp 4014 89
all 4015
imp 4016 89
* 127 0
+ 4018 1
= 4019 0
imp 4020 89
all 4021
imp 4022 89
= 4019 5
imp 4024 89
all 4025
imp 4026 89
imp 112 4027
imp 4023 4028
* 142 0
+ 4030 1
= 4031 17
imp 4032 89
all 4033
imp 4034 89
= 4031 5
imp 4036 89
all 4037
imp 4038 89
imp 123 4039
imp 4035 4040
all 4041
* 5 0
spec 140 4043 2876
spec 4042 0 4044
spec 4029 1 4045
= 4043 0
= 4005 1
imp 4048 4027
spec 125 4043 2876
spec 4049 0 4050
mul0 5
law 4052
mp 4047 4051 4053
mp 4017 4046 4054
= 2 17
imp 4056 89
all 4057
imp 4058 89
imp 123 112
imp 4059 4060
all 4061
spec 140 0 2876
spec 4062 1 4063
spec 4061 1 4064
mp 112 4065 3533
= 1 1
spec 125 1 2876
spec 124 1 4068
refl 1
law 4070
mp 4067 4069 4071
mp 107 4066 4072
mp 112 4055 4073
intro 4074
gen 4075
mp 4012 4013 4076
* 1 142
= 5 4078
imp 4079 89
imp 2647 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 1936 4085
imp 478 1268
all 4087
all 4088
imp 4089 515
imp 4090 89
imp 4091 89
imp 387 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
* 1 255
= 5 4101
imp 4102 89
imp 2124 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4100 4108
all 4109
spec 588 17 2876
spec 4110 5 4111
spec 4086 1 4112
mp 526 4113 2876
* 142 276
+ 4115 1
= 4116 17
imp 4117 89
all 4118
imp 4119 89
+ 1676 142
+ 4121 1
= 4122 17
imp 4123 89
all 4124
imp 4125 89
= 4116 4121
imp 4127 89
all 4128
imp 4129 89
* 255 253
+ 4131 1
* 255 142
+ 4133 255
= 4132 4134
imp 4135 89
all 4136
imp 4137 89
+ 4134 1
= 4139 5
imp 4140 89
all 4141
imp 4142 89
= 4132 5
imp 4144 89
all 4145
imp 4146 89
imp 4143 4147
imp 4138 4148
* 392 256
+ 4150 1
= 4151 17
imp 4152 89
all 4153
imp 4154 89
= 4151 5
imp 4156 89
all 4157
imp 4158 89
imp 123 4159
imp 4155 4160
all 4161
+ 898 127
spec 140 3995 2876
spec 4162 4163 4164
spec 4149 5 4165
= 3995 4163
= 4115 1
imp 4168 4147
spec 125 3995 2876
spec 4169 4163 4170
+ 1817 127
= 1 4121
+ 1 142
= 4121 4174
= 1582 4078
spec 66 127 2876
spec 4176 17 4177
refl 4163
law 4179
subst 4175 898 1817 4178 4180
subst 4173 4163 4172 4181 4180
+ 51 17
* 127 4183
+ 51 127
* 142 4185
= 4186 1
+ 127 1817
= 143 4174
spec 15 127 2876
spec 4189 1817 4190
+ 3679 898
+ 3689 1676
= 4193 1
+ 127 898
+ 142 1676
= 4196 143
refl 4195
law 4198
subst 4197 898 1817 4178 4199
+ 1 1676
= 4193 4201
spec 53 127 2876
refl 4192
law 4204
subst 4202 3679 127 4203 4205
subst 4194 4195 4188 4200 4206
* 142 445
+ 3689 1582
= 4208 4209
* 255 8
+ 1547 1549
= 4211 4212
all 4213
spec 74 127 2876
spec 4214 51 4215
spec 4210 17 4216
subst 4187 4192 4188 4207 4217
subst 4187 4188 4172 4191 4218
= 4115 1582
= 276 1
+ 17 51
+ 1 127
= 128 4223
spec 15 17 2876
spec 4224 51 4225
+ 127 51
= 1 4227
= 4227 1
+ 17 0
s 4230
+ 127 0
s 4232
= 4233 208
add0 17
law 4235
refl 4231
law 4237
subst 4234 4230 17 4236 4238
addS 17 0
law 4240
subst 4229 4231 183 4239 4241
refl 4222
law 4243
subst 4228 4222 183 4242 4244
subst 4221 4222 4183 4226 4245
refl 3995
law 4247
subst 4220 183 4183 4246 4248
subst 4168 4184 4172 4219 4249
subst 4168 4172 4163 4182 4250
mp 4167 4171 4251
mp 4130 4166 4252
* 5 142
+ 4254 1
= 4255 17
imp 4256 89
all 4257
imp 4258 89
= 4122 4254
imp 4260 89
all 4261
imp 4262 89
= 4139 1807
imp 4264 89
all 4265
imp 4266 89
+ 1807 1
= 4268 5
imp 4269 89
all 4270
imp 4271 89
imp 4272 4143
imp 4267 4273
* 392 255
+ 4275 392
+ 4276 1
= 4277 17
imp 4278 89
all 4279
imp 4280 89
= 4277 5
imp 4282 89
all 4283
imp 4284 89
imp 123 4285
imp 4281 4286
all 4287
spec 140 4163 2876
spec 4288 578 4289
spec 4274 5 4290
+ 5 5
+ 4292 1
= 4293 4254
imp 4294 89
all 4295
imp 4296 89
= 4122 4292
imp 4298 89
all 4299
imp 4300 89
+ 17 17
= 4139 4302
imp 4303 89
all 4304
imp 4305 89
+ 4302 1
= 4307 5
imp 4308 89
all 4309
imp 4310 89
imp 4311 4143
imp 4306 4312
+ 1 1
spec 4288 4314 4289
spec 4313 578 4315
+ 4133 1
= 4317 17
imp 4318 89
all 4319
imp 4320 89
= 4139 18
imp 4322 89
all 4323
imp 4324 89
imp 3672 4325
imp 4321 4326
+ 4275 1
= 4328 127
imp 4329 89
all 4330
imp 4331 89
+ 4275 17
+ 4333 1
= 4334 150
imp 4335 89
all 4336
imp 4337 89
imp 123 4338
imp 4332 4339
all 4340
* 479 392
+ 4342 1
= 4343 127
imp 4344 89
all 4345
imp 4346 89
+ 4342 17
+ 4348 1
= 4349 150
imp 4350 89
all 4351
imp 4352 89
imp 123 4353
imp 4347 4354
all 4355
all 4356
spec 159 898 2876
spec 4357 1 4358
spec 4341 127 4359
spec 4327 1 4360
= 4317 5
imp 4362 89
all 4363
imp 4364 89
imp 2647 4365
spec 4366 1 2876
mp 577 4367 2876
mp 3662 4361 4368
= 2187 4133
imp 4370 89
all 4371
imp 4372 89
imp 4365 3672
imp 4373 4374
= 2334 17
imp 4376 89
all 4377
imp 4378 89
= 2334 5
imp 4380 89
all 4381
imp 4382 89
imp 123 4383
imp 4379 4384
all 4385
spec 140 127 2876
spec 4386 898 4387
spec 4375 1 4388
= 2187 3726
imp 4390 89
all 4391
imp 4392 89
imp 3735 3672
imp 4393 4394
spec 4386 3679 4387
spec 4395 898 4396
= 127 3679
= 142 1
imp 4399 3672
spec 125 127 2876
spec 4400 3679 4401
= 1 3689
refl 3679
law 4404
subst 4403 3679 127 4203 4405
mp 4398 4402 4406
mp 3693 4397 4407
= 3658 1676
imp 4409 89
all 4410
imp 4411 89
= 3727 4133
imp 4413 89
all 4414
imp 4415 89
imp 4365 3735
imp 4416 4417
* 392 51
+ 4419 1
= 4420 17
imp 4421 89
all 4422
imp 4423 89
= 4420 5
imp 4425 89
all 4426
imp 4427 89
imp 123 4428
imp 4424 4429
all 4430
spec 140 3679 2876
spec 4431 898 4432
spec 4418 898 4433
= 3727 1547
imp 4435 89
all 4436
imp 4437 89
imp 756 4438
imp 3759 4439
= 2334 392
imp 4441 89
all 4442
imp 4443 89
* 392 5
= 3774 4445
imp 4446 89
all 4447
imp 4448 89
imp 123 4449
imp 4444 4450
all 4451
+ 479 1
= 4453 127
imp 4454 89
all 4455
imp 4456 89
* 479 17
+ 4458 1
= 4459 163
imp 4460 89
all 4461
imp 4462 89
imp 123 4463
imp 4457 4464
all 4465
all 4466
spec 172 127 2876
spec 4467 127 4468
spec 4452 51 4469
spec 4440 17 4470
spec 107 127 2876
mp 3749 4471 4472
= 0 17
imp 4474 89
= 2 127
imp 4476 89
all 4477
imp 4478 89
spec 3530 17 3531
spec 112 17 2876
mp 4479 4480 4481
subst 206 0 17 2876 3595
mp 1460 2876 4483
intro 4484
mp 4475 4482 4485
mp 1019 4473 4486
mp 3723 4434 4487
= 898 898
= 1676 1
imp 4490 4365
spec 125 898 2876
spec 4491 898 4492
refl 898
law 4494
mp 4489 4493 4495
mp 4412 4488 4496
mp 3723 4408 4497
mp 3657 4389 4498
mp 3662 4499 4368
mp 1081 4369 4500
mp 4301 4316 4501
* 5 371
+ 4503 1
= 4504 4254
imp 4505 89
all 4506
imp 4507 89
= 4293 4503
imp 4509 89
all 4510
imp 4511 89
* 17 371
= 4307 4513
imp 4514 89
all 4515
imp 4516 89
+ 4513 1
= 4518 5
imp 4519 89
all 4520
imp 4521 89
imp 4522 4311
imp 4517 4523
+ 127 127
+ 4525 1
= 4526 17
imp 4527 89
all 4528
imp 4529 89
= 4526 5
imp 4531 89
all 4532
imp 4533 89
imp 123 4534
imp 4530 4535
all 4536
* 1 371
spec 140 4314 2876
spec 4537 4538 4539
spec 4524 578 4540
= 4314 4538
= 4292 1
imp 4543 4311
spec 125 4314 2876
spec 4544 4538 4545
= 1 4503
= 4503 1
+ 51 51
* 1 4549
* 5 4549
= 4551 1
+ 52 52
+ 1962 1962
= 4554 1
+ 1 52
+ 5 1962
= 4557 8
spec 53 1 2876
refl 4556
law 4560
subst 4558 52 1 4559 4561
+ 1 1962
= 4554 4563
refl 4553
law 4565
subst 4564 52 1 4559 4566
subst 4555 4556 4314 4562 4567
* 5 445
+ 1962 59
= 4569 4570
spec 74 1 2876
spec 73 51 4572
spec 4571 51 4573
subst 4552 4553 4314 4568 4574
= 4503 59
= 1 4549
= 4549 1
+ 51 0
s 4579
= 4580 208
add0 51
law 4582
refl 4580
law 4584
subst 4581 4579 51 4583 4585
addS 51 0
law 4587
subst 4578 4580 371 4586 4588
refl 4549
law 4590
subst 4577 4549 371 4589 4591
refl 4538
law 4593
subst 4576 371 4549 4592 4594
subst 4548 4550 4314 4575 4595
subst 4547 4538 4314 4596 4594
mp 4542 4546 4597
mp 4512 4541 4598
= 4255 4254
imp 4600 89
all 4601
imp 4602 89
= 4518 1807
imp 4604 89
all 4605
imp 4606 89
imp 4272 4522
imp 4607 4608
* 127 371
+ 4610 1
= 4611 17
imp 4612 89
all 4613
imp 4614 89
= 4611 5
imp 4616 89
all 4617
imp 4618 89
imp 123 4619
imp 4615 4620
all 4621
spec 140 4538 2876
spec 4622 578 4623
spec 4609 578 4624
= 4518 69
imp 4626 89
all 4627
imp 4628 89
imp 630 4629
imp 3919 4630
= 1645 163
imp 4632 89
all 4633
imp 4634 89
imp 123 4635
imp 3745 4636
all 4637
spec 172 1 2876
spec 171 1 4639
spec 4638 371 4640
spec 4631 127 4641
spec 107 1 2876
mp 107 4642 4643
= 51 127
imp 4645 89
imp 3812 630
imp 756 4647
spec 225 51 2876
spec 4648 127 4649
= 0 127
imp 4651 89
= 2 142
imp 4653 89
all 4654
imp 4655 89
spec 3530 127 3531
spec 112 127 2876
mp 4656 4657 4658
subst 206 0 127 2876 3595
mp 1729 2876 4660
intro 4661
mp 4652 4659 4662
mp 909 4650 4663
refl 51
law 4665
subst 441 51 127 2876 4666
mp 2618 2876 4667
intro 4668
mp 4646 4664 4669
mp 2267 4644 4670
mp 4508 4625 4671
= 578 578
= 4254 1
imp 4674 4272
spec 125 578 2876
spec 4675 578 4676
refl 578
law 4678
mp 4673 4677 4679
mp 4603 4672 4680
mp 4508 4599 4681
mp 4297 4502 4682
mp 4263 4291 4683
= 578 5
spec 4675 5 4676
refl 5
law 4687
subst 1480 5 578 2876 4688
mp 4685 4686 4689
mp 4259 4684 4690
mp 4126 4253 4691
intro 4692
mp 579 2876 2876
intro 4694
intro 4695
mp 581 2876 4696
intro 4697
dne 4698
mp 579 4693 4699
intro 4700
mp 577 2876 2876
intro 4702
intro 4703
mp 581 2876 4704
intro 4705
dne 4706
mp 577 4701 4707
intro 4708
mp 582 4709 2876
mp 4120 2876 4710
intro 4711
gen 4712
mp 584 4114 4713
intro 4714
dne 4715
mp 4000 2876 4716
intro 4717
* 142 6
+ 4719 1
= 4720 17
imp 4721 89
all 4722
imp 4723 89
subst 1480 5 0 2876 4688
= 3701 1
= 3679 1
imp 4727 3698
spec 125 3701 2876
spec 4728 1 4729
imp 1389 495
all 4731
all 4732
= 2009 1394
imp 4734 89
all 4735
imp 4736 89
+ 1399 255
= 17 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4744 89
imp 4745 89
imp 4733 4746
imp 4747 89
imp 4748 89
imp 387 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4733 1408
imp 4758 89
imp 4759 89
imp 387 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 1389 547
all 4769
all 4770
= 254 1394
imp 4772 89
all 4773
imp 4774 89
+ 1399 142
= 17 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4775 4781
imp 4782 89
imp 4783 89
imp 4771 4784
imp 4785 89
imp 4786 89
imp 387 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4771 1408
imp 4796 89
imp 4797 89
imp 387 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 119
imp 4795 4807
imp 1389 1268
all 4809
all 4810
imp 4811 4784
imp 4812 89
imp 4813 89
imp 387 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4811 1408
imp 4823 89
imp 4824 89
imp 387 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 119
imp 4822 4834
all 4835
imp 2113 602
imp 4837 89
imp 4838 89
imp 387 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 2124 119
imp 4847 4848
all 4849
all 4850
spec 618 17 2876
spec 4851 51 4852
spec 4836 1 4853
spec 4808 17 4854
= 208 51
subst 4856 0 5 4725 4666
subst 3633 6 51 4857 2876
mp 4768 4855 4858
spec 1419 17 2876
mp 4757 4859 4860
subst 706 1 17 4861 4071
subst 4727 17 1 4862 3710
mp 4726 4730 4863
subst 4724 0 5 4725 4864
mp 4000 2876 4865
intro 4866
mp 748 4718 4867
intro 4868
dne 4869
mp 4000 2876 4870
intro 4871
* 5 276
+ 4873 1
= 4874 17
imp 4875 89
all 4876
imp 4877 89
subst 1461 17 0 2876 3824
* 0 183
+ 4880 1
= 4881 0
imp 4882 89
all 4883
imp 4884 89
* 0 276
+ 4886 1
= 4887 0
imp 4888 89
all 4889
imp 4890 89
= 4887 5
imp 4892 89
all 4893
imp 4894 89
imp 112 4895
imp 4891 4896
* 0 253
+ 4898 1
= 4899 17
imp 4900 89
all 4901
imp 4902 89
= 4899 5
imp 4904 89
all 4905
imp 4906 89
imp 123 4907
imp 4903 4908
all 4909
* 0 6
spec 140 4911 2876
spec 4910 0 4912
spec 4897 1 4913
= 4911 0
= 4880 1
imp 4916 4895
spec 125 4911 2876
spec 4917 0 4918
+ 51 5
* 0 4920
spec 49 4920 2876
= 4880 48
= 183 1
+ 5 51
= 25 42
spec 15 5 2876
spec 4926 51 4927
= 1 4222
= 4222 1
+ 5 0
s 4931
= 4231 208
add0 5
law 4934
refl 4932
law 4936
subst 4933 4931 5 4935 4937
addS 5 0
law 4939
subst 4930 4932 6 4938 4940
refl 4925
law 4942
subst 4929 4925 6 4941 4943
subst 4924 4925 4920 4928 4944
refl 4911
law 4946
subst 4923 6 4920 4945 4947
subst 4916 4921 0 4922 4948
mp 4915 4919 4949
mp 4885 4914 4950
mp 112 4951 4073
subst 4878 0 17 4879 4952
mp 4000 2876 4953
intro 4954
mp 1780 4872 4955
intro 4956
dne 4957
intro 4958
gen 4959
intro 4960
gen 4961
mp 4004 4077 4962
intro 4963
gen 4964
mp 2812 3994 4965
intro 4966
= 25 51
imp 4968 89
all 4969
imp 4970 89
imp 4971 2303
imp 1460 2303
imp 3572 2258
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 704 89
imp 1780 4979
imp 722 4980
imp 4981 89
imp 4978 4982
imp 4983 89
imp 4984 89
imp 4973 4985
imp 4986 89
imp 4987 89
imp 4972 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 712 4993
imp 713 2303
imp 4995 89
imp 4994 4996
imp 4997 89
spec 2799 0 2876
mp 712 2876 2876
intro 5000
dne 5001
intro 5002
mp 4994 2876 5003
intro 3595
mp 4995 5004 5005
intro 5006
mp 4998 4999 5007
intro 5008
mp 2801 2876 5009
intro 5010
imp 2541 89
all 5012
spec 2797 1 2876
spec 2796 5 5014
imp 1377 2419
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 2655
imp 5021 89
imp 5022 89
imp 2403 5023
imp 5024 89
imp 5025 89
imp 2257 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 1889 5031
imp 2668 206
imp 5033 89
imp 5032 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
spec 5037 1 2876
intro 2876
mp 2542 2876 5041
mp 1950 2876 2876
intro 5043
dne 5044
intro 5045
mp 2544 5042 5046
intro 5047
mp 2547 5040 5048
intro 5049
mp 5039 2876 5050
intro 5051
gen 5052
mp 5013 5015 5053
intro 5054
dne 5055
mp 2801 2876 5056
intro 5057
mp 713 5011 5058
intro 5059
dne 5060
gen 5061
gen 5062
mp 2803 4967 5063
intro 5064
imp 2512 89
all 5066
imp 5067 89
spec 2797 5 2876
spec 5068 1 5069
imp 2124 2522
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 2229 2132
imp 2093 5076
imp 5077 89
imp 5075 5078
imp 5079 89
imp 5080 89
imp 2520 5081
imp 5082 89
imp 5083 89
imp 2493 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 2451 89
all 5093
imp 5094 89
imp 2220 2522
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 5078
imp 5101 89
imp 5102 89
imp 2193 5103
imp 5104 89
imp 5105 89
imp 2192 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
spec 5093 5 2876
spec 5109 1 2876
mp 2279 5113 2876
intro 5114
mp 5111 5112 5115
intro 5116
mp 5095 2876 5117
intro 5118
gen 5119
mp 2792 2876 5120
intro 5121
dne 5122
mp 5092 2876 5123
intro 5124
gen 5125
mp 2795 5070 5126
intro 5127
dne 5128
gen 5129
gen 5130
mp 2798 5065 5131
intro 5132
imp 249 5068
all 5134
all 5135
= 7 6
imp 5137 89
all 5138
imp 5139 89
= 7 183
imp 5141 89
all 5142
imp 5143 89
imp 5144 5068
imp 2417 2258
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 1780 2429
imp 2383 5151
imp 5152 89
imp 5150 5153
imp 5154 89
imp 5155 89
imp 1640 5156
imp 5157 89
imp 5158 89
imp 2402 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 249 5167
all 5168
spec 5169 208 2876
spec 5145 1 5170
spec 107 208 2876
mp 5140 5171 5172
gen 5173
intro 5174
all 5145
imp 5135 5176
all 5177
= 7 0
imp 5179 89
all 5180
imp 5181 89
imp 5182 2796
all 5183
ind 5135
spec 196 1 2876
imp 112 201
imp 391 5187
= 416 17
imp 5189 89
all 5190
imp 5191 89
= 416 5
imp 5193 89
all 5194
imp 5195 89
imp 123 5196
imp 5192 5197
all 5198
spec 140 208 2876
spec 5199 0 5200
spec 5188 1 5201
mp 5182 5202 2876
mp 112 5203 3533
mp 195 5186 5204
intro 5205
dne 5206
intro 5207
gen 5208
mp 5184 5185 5209
imp 2301 89
imp 2256 2303
imp 747 2303
imp 391 1268
all 5214
all 5215
imp 5216 429
imp 5217 89
imp 5218 89
imp 387 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
= 64 17
imp 5228 89
imp 5227 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 748 2268
imp 2267 5235
imp 5236 89
imp 5234 5237
imp 5238 89
imp 5239 89
imp 5213 5240
imp 5241 89
imp 5242 89
imp 5212 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
spec 5066 0 2876
imp 2301 2303
imp 206 2303
imp 391 547
all 5252
all 5253
imp 5254 429
imp 5255 89
imp 5256 89
imp 387 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
= 64 5
imp 5266 89
imp 5265 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 207 2313
imp 1883 5273
imp 5274 89
imp 5272 5275
imp 5276 89
imp 5277 89
imp 5251 5278
imp 5279 89
imp 5280 89
imp 5250 5281
imp 5282 89
spec 5246 1 2876
mp 5250 2876 5005
mp 5251 2876 5005
imp 3561 836
imp 5287 89
imp 5288 89
imp 387 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 56 89
imp 5297 5298
imp 5299 89
spec 5270 51 2876
spec 847 17 2876
mp 5297 2876 5302
spec 56 1 2876
mp 56 5303 5304
intro 5305
mp 5300 5301 5306
intro 5307
mp 5272 2876 5308
intro 5041
mp 5274 5309 5310
intro 5311
mp 5277 5286 5312
intro 5313
mp 5280 5285 5314
intro 5315
mp 5283 5284 5316
intro 5317
mp 5248 5249 5318
intro 5319
mp 5068 2876 5320
intro 5321
imp 2417 2522
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 2229 2429
imp 2383 5328
imp 5329 89
imp 5327 5330
imp 5331 89
imp 5332 89
imp 2520 5333
imp 5334 89
imp 5335 89
imp 2402 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
= 4453 51
imp 5345 89
all 5346
imp 5347 89
imp 5348 747
v n12
* 5 5350
s 5351
+ 5352 1
= 5353 398
imp 5354 89
all 5355
imp 5356 89
+ 403 5351
= 142 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 5357 5363
imp 5364 89
imp 322 5365
imp 530 5366
all 5367
all 5368
imp 5369 566
imp 5370 89
imp 5371 89
imp 387 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 2258
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
= 372 479
imp 5386 89
all 5387
imp 5388 89
* 479 1
= 5390 5
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 1780 5395
imp 5389 5396
imp 5397 89
imp 5385 5398
imp 5399 89
imp 5400 89
imp 1640 5401
imp 5402 89
imp 5403 89
imp 5349 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 964 5412
spec 5413 1 2876
+ 374 1
= 5415 17
imp 5416 89
all 5417
imp 5418 89
= 7 374
imp 5420 89
all 5421
imp 5422 89
s 3859
= 184 5424
imp 5425 89
all 5426
imp 5427 89
+ 5424 1
= 5429 5
imp 5430 89
all 5431
imp 5432 89
imp 5433 201
imp 5428 5434
s 55
spec 5199 5436 5200
spec 5435 5 5437
= 208 5436
= 6 1
imp 5440 201
spec 125 208 2876
spec 5441 5436 5442
= 1 374
= 374 1
+ 1 51
spec 15 1 2876
spec 14 51 5447
= 1 4925
= 4925 1
+ 1 0
s 5451
= 4932 208
add0 1
law 5454
refl 5452
law 5456
subst 5453 5451 1 5455 5457
addS 1 0
law 5459
subst 5450 5452 208 5458 5460
refl 5446
law 5462
subst 5449 5446 208 5461 5463
= 374 208
refl 5436
law 5466
subst 5465 55 1 5304 5467
subst 5445 208 5446 5464 5468
subst 5445 5446 445 5448 5469
subst 5444 5436 445 5470 5467
subst 5440 5446 445 5448 5464
subst 5440 445 5436 5471 5472
mp 5439 5443 5473
mp 5423 5438 5474
= 1686 17
imp 5476 89
all 5477
imp 5478 89
= 5415 1580
imp 5480 89
all 5481
imp 5482 89
= 5429 3760
imp 5484 89
all 5485
imp 5486 89
imp 3806 5433
imp 5487 5488
s 3869
+ 5490 1
= 5491 17
imp 5492 89
all 5493
imp 5494 89
= 5491 5
imp 5496 89
all 5497
imp 5498 89
imp 123 5499
imp 5495 5500
all 5501
spec 140 5436 2876
spec 5502 793 5503
spec 5489 5 5504
= 5429 1547
imp 5506 89
all 5507
imp 5508 89
imp 123 5509
imp 852 5510
imp 2093 5511
= 5429 4445
imp 5513 89
all 5514
imp 5515 89
imp 123 5516
imp 852 5517
imp 2383 5518
all 5519
= 5429 163
imp 5521 89
all 5522
imp 5523 89
imp 123 5524
imp 852 5525
imp 1883 5526
all 5527
all 5528
spec 2789 51 2876
spec 5529 127 5530
spec 5520 1 5531
spec 5512 1 5532
imp 2256 89
imp 3672 89
imp 5535 1685
spec 251 127 2876
spec 5536 51 5537
mp 5534 5538 2876
mp 2267 5533 5539
= 1582 0
subst 706 1 0 2876 4071
mul0 127
law 5543
subst 5541 0 1 5542 5544
= 1 1580
refl 793
law 5547
subst 5546 793 5 2876 5548
subst 1692 793 0 5545 5549
mp 747 2876 5550
intro 5551
mp 206 5552 3596
intro 5553
mp 3528 3534 5554
mp 756 5540 5555
mp 107 5556 4643
mp 5483 5505 5557
= 1580 1
imp 5559 3806
spec 125 793 2876
spec 5560 5 5561
mp 798 5562 2876
mp 5479 5558 5563
mp 5419 5475 5564
mp 249 5414 5565
imp 5380 2419
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 2384 5395
imp 5389 5572
imp 5573 89
imp 5571 5574
imp 5575 89
imp 5576 89
imp 2403 5577
imp 5578 89
imp 5579 89
imp 5349 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
+ 531 1
= 5589 51
imp 5590 89
all 5591
imp 5592 89
imp 5593 747
imp 2723 747
v n13
* 5 5596
s 5597
+ 5598 1
= 5599 398
imp 5600 89
all 5601
imp 5602 89
+ 403 5597
= 142 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5603 5609
imp 5610 89
imp 322 5611
imp 530 5612
all 5613
all 5614
imp 5615 566
imp 5616 89
imp 5617 89
imp 387 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 2726
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
= 372 531
imp 5632 89
all 5633
imp 5634 89
* 531 1
= 5636 5
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 2732 5641
imp 5635 5642
imp 5643 89
imp 5631 5644
imp 5645 89
imp 5646 89
imp 5595 5647
imp 5648 89
imp 5649 89
imp 5594 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
+ 1167 1
= 5659 51
imp 5660 89
all 5661
imp 5662 89
imp 5663 747
imp 3245 747
v n14
* 5 5666
s 5667
+ 5668 1
= 5669 398
imp 5670 89
all 5671
imp 5672 89
+ 403 5667
= 142 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 322 5681
imp 530 5682
all 5683
all 5684
imp 5685 566
imp 5686 89
imp 5687 89
imp 387 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 3262
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
= 372 1167
imp 5702 89
all 5703
imp 5704 89
* 1167 1
= 5706 5
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 3268 5711
imp 5705 5712
imp 5713 89
imp 5701 5714
imp 5715 89
imp 5716 89
imp 5665 5717
imp 5718 89
imp 5719 89
imp 5664 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
= 276 0
imp 5593 5729
imp 2723 5729
= 184 3056
imp 5732 89
all 5733
imp 5734 89
imp 5735 5612
all 5736
all 5737
s 1901
* 5739 5
s 5740
= 416 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 127
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5754 89
imp 5738 5755
imp 5756 89
imp 5757 89
imp 387 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 2726
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 5644
imp 5772 89
imp 5773 89
imp 5731 5774
imp 5775 89
imp 5776 89
imp 5730 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
spec 5726 183 2876
= 183 0
imp 5348 5784
imp 2340 5784
= 184 2970
imp 5787 89
all 5788
imp 5789 89
imp 5790 5366
all 5791
all 5792
s 474
* 5794 5
s 5795
= 416 5796
imp 5797 89
all 5798
imp 5799 89
* 1 5796
+ 5801 127
= 17 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5800 5807
imp 5808 89
imp 5809 89
imp 5793 5810
imp 5811 89
imp 5812 89
imp 387 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
= 2221 255
imp 5822 89
imp 5821 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
= 5390 17
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 2384 5833
imp 5389 5834
imp 5835 89
imp 5828 5836
imp 5837 89
imp 5838 89
imp 5786 5839
imp 5840 89
imp 5841 89
imp 5785 5842
imp 5843 89
spec 5780 5 2876
mp 5348 2876 2876
intro 5846
dne 5847
intro 5848
mp 5785 2876 5849
mp 2340 2876 2876
intro 5851
dne 5852
intro 5853
mp 5786 2876 5854
imp 1905 2358
all 5856
all 5857
* 127 1167
s 5859
+ 5860 1
= 5861 1911
imp 5862 89
all 5863
imp 5864 89
+ 1916 5859
= 17 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5865 5871
imp 5872 89
imp 5873 89
imp 5858 5874
imp 5875 89
imp 5876 89
imp 387 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
* 1 392
* 5886 5
= 5887 142
imp 5888 89
imp 5885 5889
imp 5890 89
spec 5826 5886 2876
imp 1333 5366
all 5893
all 5894
imp 5895 2209
imp 5896 89
imp 5897 89
imp 387 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
* 127 2094
s 5907
+ 5908 1
= 5909 5796
imp 5910 89
all 5911
imp 5912 89
+ 5801 5907
= 17 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5913 5919
imp 5920 89
imp 5921 89
imp 5793 5922
imp 5923 89
imp 5924 89
imp 387 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5906 5933
imp 1128 5612
all 5935
all 5936
imp 5937 1205
imp 5938 89
imp 5939 89
imp 387 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 478 5612
all 5949
all 5950
* 127 2342
s 5952
+ 5953 1
= 5954 501
imp 5955 89
all 5956
imp 5957 89
+ 506 5952
= 17 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5958 5964
imp 5965 89
imp 5966 89
imp 5951 5967
imp 5968 89
imp 5969 89
imp 387 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5948 5978
all 5979
spec 1246 392 2876
spec 5980 17 5981
spec 5934 1 5982
mp 2417 5983 2876
mp 5885 2876 5984
* 480 17
= 5986 1
* 392 64
* 5 17
* 479 5989
= 5990 1
* 392 127
= 5990 5390
refl 5988
law 5994
subst 5993 64 127 2876 5995
subst 5991 5992 142 2876 5996
* 1 393
= 1 5990
* 1 4445
* 5 4458
= 6001 59
* 1 479
= 5390 6003
spec 66 392 2876
spec 6004 5 6005
refl 6000
law 6007
subst 6002 4445 393 6006 6008
* 480 1
* 5 5390
= 6010 6011
spec 86 1 2876
spec 85 392 6013
spec 6012 5 6014
* 2385 5
* 479 5
* 6017 17
= 6018 2221
spec 6004 1 6005
refl 6016
law 6021
subst 6019 2385 5886 6020 6022
= 1 6018
* 6017 1
* 479 59
= 6025 6026
* 531 5
* 6028 1
* 531 59
= 6029 6030
all 6031
spec 86 392 2876
spec 6032 1 6033
spec 6027 5 6034
subst 6024 6016 5988 6035 6022
subst 5991 6016 5887 6023 6036
subst 5991 5887 6000 6015 6037
subst 5991 6000 5998 6009 6038
subst 5999 5988 5998 6039 5995
subst 5987 6000 5998 6009 6015
subst 5987 5998 5988 6040 6041
subst 5987 5988 142 5997 6042
mp 5888 5985 6043
intro 6044
mp 5891 5892 6045
intro 6046
mp 5828 2876 6047
mp 5389 2876 2876
= 255 1
= 5390 0
refl 127
law 6052
subst 2553 127 0 2876 6053
mul0 392
law 6055
subst 6051 0 127 6054 6056
* 479 142
= 1 6058
refl 5992
law 6060
subst 6059 5992 142 2876 6061
subst 6050 5992 0 6057 6062
mp 2340 2876 6063
intro 6064
mp 2229 6049 6065
intro 6066
intro 6067
mp 5835 6048 6068
intro 6069
mp 5838 5855 6070
intro 6071
mp 5841 5850 6072
intro 6073
mp 5844 5845 6074
intro 6075
mp 5782 5783 6076
intro 6077
intro 6078
mp 2125 2876 2876
intro 6080
intro 6081
mp 5146 2876 6082
intro 6083
dne 6084
mp 2125 6079 6085
intro 6086
mp 2417 2876 2876
intro 6088
intro 6089
mp 5146 2876 6090
intro 6091
dne 6092
mp 2417 6087 6093
intro 6094
mp 5147 6095 2876
mp 5728 2876 6096
intro 6097
gen 6098
mp 5149 2876 6099
intro 6100
dne 6101
intro 6102
mp 5152 2876 2876
intro 6104
intro 6105
mp 5154 2876 6106
intro 6107
dne 6108
mp 5152 6103 6109
intro 6110
mp 5150 2876 2876
intro 6112
intro 6113
mp 5154 2876 6114
intro 6115
dne 6116
mp 5150 6111 6117
intro 6118
mp 5155 2876 2876
intro 6120
intro 6121
mp 5157 2876 6122
intro 6123
dne 6124
mp 5155 6119 6125
intro 6126
mp 1640 2876 2876
intro 6128
intro 6129
mp 5157 2876 6130
intro 6131
dne 6132
mp 1640 6127 6133
intro 6134
mp 5158 2876 2876
intro 6136
intro 6137
mp 5160 2876 6138
intro 6139
dne 6140
mp 5158 6135 6141
intro 6142
mp 2402 2876 2876
intro 6144
intro 6145
mp 5160 2876 6146
intro 6147
dne 6148
mp 2402 6143 6149
intro 6150
mp 5161 6151 2876
mp 5658 2876 6152
intro 6153
gen 6154
mp 5163 2876 6155
intro 6156
dne 6157
mp 5588 2876 6158
intro 6159
gen 6160
mp 5166 5566 6161
intro 6162
dne 6163
mp 5344 2876 6164
intro 6165
gen 6166
mp 800 2876 6167
intro 6168
dne 6169
mp 5068 2876 6170
intro 6171
mp 2313 5322 6172
intro 6173
dne 6174
mp 5068 2876 6175
intro 6176
mp 206 2876 2876
intro 6178
dne 6179
intro 6180
intro 6181
mp 5274 5309 6182
intro 6183
mp 5277 5286 6184
intro 6185
mp 5280 5285 6186
intro 6187
mp 5283 5284 6188
intro 6189
mp 5248 5249 6190
intro 6191
mp 5068 2876 6192
intro 6193
mp 207 6177 6194
intro 6195
dne 6196
mp 5068 2876 6197
intro 6198
= 372 51
imp 6200 89
all 6201
imp 6202 89
spec 196 51 2876
imp 1081 630
imp 2267 6205
imp 123 630
imp 722 6207
all 6208
spec 140 371 2876
spec 6209 17 6210
spec 6206 51 6211
mp 1883 6212 2876
mp 2301 6213 2876
mp 6203 6204 6214
intro 6215
dne 6216
intro 6217
intro 6218
mp 5274 5309 6219
intro 6220
mp 5277 5286 6221
intro 6222
mp 5280 5285 6223
intro 6224
mp 5283 5284 6225
intro 6226
mp 5248 5249 6227
intro 6228
mp 5068 2876 6229
intro 6230
mp 5211 6199 6231
intro 6232
dne 6233
intro 6234
imp 1644 5412
spec 6236 1 2876
imp 136 201
imp 1184 6238
spec 5199 5 5200
spec 6239 17 6240
mp 249 6241 2876
= 416 6
imp 6243 89
all 6244
imp 6245 89
imp 6246 136
spec 621 5 2876
spec 6247 17 6248
mp 280 6249 2876
mp 924 6242 6250
mp 964 6237 6251
intro 6252
gen 6253
mp 5169 6235 6254
intro 6255
gen 6256
intro 6257
gen 6258
mp 5178 5210 6259
mp 5136 5175 6260
gen 6261
mp 2798 5133 6262
intro 6263
* 253 17
+ 6265 1
= 6266 163
imp 6267 89
all 6268
imp 6269 89
= 2779 6265
imp 6271 89
all 6272
imp 6273 89
* 256 127
= 1293 6275
imp 6276 89
all 6277
imp 6278 89
+ 6275 1
= 6280 5
imp 6281 89
all 6282
imp 6283 89
= 1293 5
imp 6285 89
all 6286
imp 6287 89
imp 6284 6288
imp 6279 6289
* 392 142
s 6291
+ 6292 1
= 6293 17
imp 6294 89
all 6295
imp 6296 89
= 6293 5
imp 6298 89
all 6299
imp 6300 89
imp 123 6301
imp 6297 6302
all 6303
s 163
spec 140 6305 2876
spec 6304 1981 6306
spec 6290 70 6307
+ 161 51
+ 6309 1
= 6310 6265
imp 6311 89
all 6312
imp 6313 89
= 2779 6309
imp 6315 89
all 6316
imp 6317 89
+ 1291 51
= 1293 6319
imp 6320 89
all 6321
imp 6322 89
+ 6319 1
= 6324 5
imp 6325 89
all 6326
imp 6327 89
imp 6328 6288
imp 6323 6329
+ 163 51
spec 6304 6331 6306
spec 6330 1981 6332
= 6305 6331
= 2778 1
imp 6335 6288
spec 125 6305 2876
spec 6336 6331 6337
+ 51 1937
= 1 6309
= 6309 1
+ 1937 51
+ 1812 1
+ 1 1812
= 6343 6344
spec 15 1937 2876
spec 6345 51 6346
= 6309 5446
spec 4176 5 4177
refl 6331
law 6350
subst 6348 163 1937 6349 6351
subst 6341 6342 6339 6347 6352
subst 6340 6331 6339 6353 6351
s 1937
+ 1812 51
= 1 6356
= 6356 1
+ 1937 0
s 6359
+ 1812 0
s 6361
= 6362 208
add0 1937
law 6364
refl 6360
law 6366
subst 6363 6359 1937 6365 6367
addS 1937 0
law 6369
subst 6358 6360 6355 6368 6370
refl 6342
law 6372
subst 6357 6342 6355 6371 6373
= 2778 208
refl 6305
law 6376
subst 6375 163 1937 6349 6377
subst 6335 6355 6342 6374 6378
subst 6335 6342 6339 6347 6379
subst 6335 6339 6331 6354 6380
mp 6334 6338 6381
mp 6318 6333 6382
+ 161 17
+ 6384 1
= 6385 6265
imp 6386 89
all 6387
imp 6388 89
= 6310 6384
imp 6390 89
all 6391
imp 6392 89
+ 1291 127
= 6324 6394
imp 6395 89
all 6396
imp 6397 89
+ 6394 1
= 6399 5
imp 6400 89
all 6401
imp 6402 89
imp 6403 6328
imp 6398 6404
+ 6291 51
+ 6406 1
= 6407 17
imp 6408 89
all 6409
imp 6410 89
= 6407 5
imp 6412 89
all 6413
imp 6414 89
imp 123 6415
imp 6411 6416
all 6417
+ 163 5
spec 140 6331 2876
spec 6418 6419 6420
spec 6405 1981 6421
= 162 161
imp 6423 89
all 6424
imp 6425 89
+ 1291 1
= 6427 1291
imp 6428 89
all 6429
imp 6430 89
+ 1291 5
= 6324 6432
imp 6433 89
all 6434
imp 6435 89
imp 756 6436
imp 6431 6437
+ 6291 1
= 6439 6291
imp 6440 89
all 6441
imp 6442 89
+ 6291 17
+ 6444 1
+ 6291 5
= 6445 6446
imp 6447 89
all 6448
imp 6449 89
imp 123 6450
imp 6443 6451
all 6452
* 479 255
+ 6454 1
= 6455 127
imp 6456 89
all 6457
imp 6458 89
+ 6454 17
+ 6460 1
= 6461 150
imp 6462 89
all 6463
imp 6464 89
imp 123 6465
imp 6459 6466
all 6467
all 6468
spec 159 163 2876
spec 6469 163 6470
spec 6453 51 6471
spec 6438 5 6472
spec 107 163 2876
mp 6426 6473 6474
mp 852 6475 2876
mp 6393 6422 6476
= 6419 1981
= 6384 1
imp 6479 6403
spec 125 6419 2876
spec 6480 1981 6481
+ 5 1937
= 1 6265
= 6265 1
* 4185 5
+ 51 142
* 6487 17
= 6488 1
+ 373 163
+ 3859 161
= 6491 1
+ 5 163
+ 17 161
= 6494 25
refl 6493
law 6496
subst 6495 163 1937 6349 6497
+ 1 161
= 6491 6499
refl 6490
law 6501
subst 6500 373 5 3888 6502
subst 6492 6493 6483 6498 6503
* 6487 1
+ 55 1582
= 6505 6506
* 4920 1
+ 55 59
= 6508 6509
all 6510
spec 80 51 2876
spec 6511 127 6512
spec 6507 5 6513
subst 6489 6490 6483 6504 6514
= 6265 2221
= 253 1
spec 4189 51 4190
+ 142 51
= 1 6519
= 6519 1
+ 142 0
s 6522
= 6523 208
add0 127
law 6525
refl 4233
law 6527
subst 6524 4232 127 6526 6528
addS 127 0
law 6530
subst 6521 4233 276 6529 6531
refl 4227
law 6533
subst 6520 4227 276 6532 6534
subst 6517 4227 4185 6518 6535
refl 1981
law 6537
subst 6516 276 4185 6536 6538
subst 6485 6486 6483 6515 6539
subst 6484 1981 6483 6540 6538
+ 1937 5
spec 6345 5 6346
= 6384 42
refl 6419
law 6545
subst 6544 163 1937 6349 6546
subst 6479 6542 6483 6543 6547
subst 6479 6483 1981 6541 6548
mp 6478 6482 6549
mp 6389 6477 6550
mp 6314 6383 6551
mp 6274 6308 6552
= 2009 142
imp 6554 89
all 6555
imp 6556 89
= 6280 1580
imp 6558 89
all 6559
imp 6560 89
imp 136 6561
imp 6557 6562
= 2891 255
imp 6564 89
all 6565
imp 6566 89
* 474 17
+ 6568 1
= 6569 1547
imp 6570 89
all 6571
imp 6572 89
imp 123 6573
imp 6567 6574
all 6575
= 2823 127
imp 6577 89
all 6578
imp 6579 89
* 1901 17
+ 6581 1
= 6582 163
imp 6583 89
all 6584
imp 6585 89
imp 123 6586
imp 6580 6587
all 6588
all 6589
spec 172 276 2876
spec 6590 17 6591
spec 6576 5 6592
spec 6563 1 6593
mp 2777 6594 2876
mp 123 6595 2876
mp 6270 6553 6596
intro 6597
intro 6598
intro 6599
gen 6600
gen 6601
gen 6602
gen 6603
mp 2790 6264 6604
intro 6605
imp 2220 2726
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 3194
imp 6612 89
imp 6613 89
imp 2724 6614
imp 6615 89
imp 6616 89
imp 2192 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 2559 6622
imp 2561 747
imp 6624 89
imp 6623 6625
imp 6626 89
imp 3245 1729
imp 2372 3262
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 3271
imp 6634 89
imp 6635 89
imp 6628 6636
imp 6637 89
imp 6638 89
imp 2339 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 3243 6644
imp 3284 1460
imp 6646 89
imp 6645 6647
imp 6648 89
imp 1377 3237
imp 6649 6650
imp 3236 6651
imp 705 3382
imp 3113 6653
all 6654
imp 6655 89
imp 2383 6656
imp 6657 89
imp 5348 1460
imp 5906 3344
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 3350 5395
imp 5389 6665
imp 6666 89
imp 6664 6667
imp 6668 89
imp 6669 89
imp 3342 6670
imp 6671 89
imp 6672 89
imp 6659 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6658 6678
imp 6658 89
imp 6680 747
imp 6681 89
imp 6679 6682
imp 6683 89
imp 6684 3383
imp 3322 6685
all 6686
imp 1216 3459
imp 3458 6688
imp 3431 6689
all 6690
all 6691
spec 2679 142 2876
mp 3099 6693 2876
spec 6692 127 6694
spec 6687 5 6695
spec 6652 1 6696
mp 2708 6697 2876
imp 4971 1729
imp 2136 495
all 6700
all 6701
imp 6702 2155
imp 6703 89
imp 6704 89
imp 387 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 3262
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 3268 4979
imp 722 6719
imp 6720 89
imp 6718 6721
imp 6722 89
imp 6723 89
imp 6628 6724
imp 6725 89
imp 6726 89
imp 6699 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 712 6732
imp 713 1460
imp 6734 89
imp 6733 6735
imp 6736 89
imp 3103 2618
= 1582 392
imp 6739 89
all 6740
imp 6741 89
imp 1685 3114
imp 630 6743
all 6744
imp 6745 89
imp 6742 6746
imp 6747 89
imp 6748 89
imp 2267 6749
imp 6750 89
imp 3104 6751
imp 6752 89
imp 6738 6753
imp 6754 89
imp 3103 441
imp 249 3114
imp 630 6757
all 6758
imp 6759 89
imp 1797 6760
imp 6761 89
imp 6762 89
imp 630 6763
imp 6764 89
imp 3104 6765
imp 6766 89
imp 6756 6767
imp 6768 89
imp 6769 3705
imp 6755 6770
imp 3294 677
= 70 479
imp 6773 89
all 6774
imp 6775 89
imp 964 3309
imp 630 6777
all 6778
imp 6779 89
imp 6776 6780
imp 6781 89
imp 6782 89
imp 722 6783
imp 6784 89
imp 3296 6785
imp 6786 89
imp 6772 6787
imp 6788 89
imp 3294 441
imp 249 3309
imp 630 6791
all 6792
imp 6793 89
imp 3113 6794
imp 6795 89
imp 6796 89
imp 630 6797
imp 6798 89
imp 3296 6799
imp 6800 89
imp 6790 6801
imp 6802 89
imp 6803 119
imp 6789 6804
all 6805
spec 2689 142 2876
spec 6806 17 6807
spec 6771 127 6808
mp 2722 6809 2876
mp 2708 6810 2876
subst 6737 17 127 6811 2876
mp 6627 6698 6812
mp 2763 6813 2876
intro 6814
intro 6815
intro 6816
intro 6817
gen 6818
gen 6819
gen 6820
gen 6821
intro 6822
gen 6823
mp 2773 6606 6824
intro 6825
imp 3516 1692
imp 2630 6827
= 70 255
imp 6829 89
all 6830
imp 6831 89
imp 964 2055
imp 630 6833
all 6834
imp 6835 89
imp 6832 6836
imp 6837 89
imp 6838 89
imp 722 6839
imp 6840 89
imp 2064 119
imp 6841 6842
all 6843
spec 2684 17 2876
spec 6844 5 6845
spec 6828 1 6846
mp 2048 2876 2876
intro 6848
intro 6849
mp 2050 2876 6850
intro 6851
dne 6852
mp 690 6853 2876
mp 2047 6847 6854
mp 691 2876 2876
intro 6856
intro 6857
mp 693 2876 6858
intro 6859
dne 6860
mp 690 6861 2876
mp 669 6855 6862
mp 119 2876 6863
intro 6864
mp 689 2876 2876
intro 6866
intro 6867
mp 693 2876 6868
intro 6869
dne 6870
mp 688 6871 2876
subst 706 1 51 6872 4071
mp 2034 2876 2876
intro 6874
intro 6875
mp 2050 2876 6876
intro 6877
dne 6878
mp 688 6879 2876
subst 1692 51 1 6873 6880
mp 119 2876 6881
intro 6882
mp 690 6865 6883
intro 6884
dne 6885
intro 6886
intro 6887
gen 6888
gen 6889
gen 6890
mp 2690 6826 6891
intro 6892
imp 872 1692
imp 136 6894
spec 229 5 2876
spec 6895 1 6896
spec 625 1 2876
spec 624 5 6898
mp 768 6899 2876
mp 123 6897 6900
imp 5196 89
imp 6902 872
spec 625 5 2876
spec 6903 1 6904
mp 623 6905 2876
mp 219 6901 6906
mp 119 2876 6907
intro 6908
mp 2044 2876 2876
intro 6910
intro 6911
mp 2046 2876 6912
intro 6913
dne 6914
mp 2041 2876 2876
intro 6916
intro 6917
mp 2043 6915 6918
intro 6919
dne 6920
spec 2040 1 6921
mp 630 2876 2876
intro 6923
intro 6924
mp 668 2876 6925
intro 6926
dne 6927
mp 630 6922 6928
mp 249 6929 2876
mp 666 2876 2876
intro 6931
intro 6932
mp 668 2876 6933
intro 6934
dne 6935
mp 638 2876 2876
intro 6937
intro 6938
mp 665 6936 6939
intro 6940
dne 6941
mp 638 6930 6942
intro 6943
dne 6944
mp 119 2876 6945
intro 6946
mp 768 6909 6947
intro 6948
dne 6949
mp 119 2876 6950
intro 6951
mp 663 2876 2876
intro 6953
intro 6954
mp 665 6936 6955
intro 6956
dne 6957
spec 662 5 6958
mp 722 2876 2876
intro 6960
intro 6961
mp 2046 2876 6962
intro 6963
dne 6964
mp 722 6959 6965
mp 201 6966 2876
mp 2038 2876 2876
intro 6968
intro 6969
mp 2043 6915 6970
intro 6971
dne 6972
mp 2038 6967 6973
intro 6974
dne 6975
mp 119 2876 6976
intro 6977
mp 623 6952 6978
intro 6979
dne 6980
intro 6981
intro 6982
gen 6983
gen 6984
gen 6985
mp 2685 6893 6986
intro 6987
= 5 142
= 17 255
= 2971 1338
imp 6991 89
all 6992
imp 6993 89
+ 1343 531
= 17 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
imp 7002 89
imp 1336 7003
imp 7004 89
imp 7005 89
imp 387 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
= 2891 2141
imp 7015 89
all 7016
imp 7017 89
+ 2146 392
= 17 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7018 7024
imp 7025 89
imp 7026 89
imp 2139 7027
imp 7028 89
imp 7029 89
imp 387 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 2166 3705
imp 7038 7039
= 184 2094
imp 7041 89
all 7042
imp 7043 89
imp 7044 2358
all 7045
all 7046
* 2970 5
s 7048
= 254 7049
imp 7050 89
all 7051
imp 7052 89
* 1 7049
+ 7054 142
= 17 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7053 7060
imp 7061 89
imp 7062 89
imp 7047 7063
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
= 416 7049
imp 7075 89
all 7076
imp 7077 89
+ 7054 127
= 17 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 89
imp 7047 7087
imp 7088 89
imp 7089 89
imp 387 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 119
imp 7074 7099
all 7100
imp 5369 602
imp 7102 89
imp 7103 89
imp 387 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 5380 119
imp 7112 7113
all 7114
all 7115
spec 618 142 2876
spec 7116 127 7117
spec 7101 17 7118
spec 7040 255 7119
mp 2033 7120 2876
imp 2136 832
all 7122
all 7123
= 3057 2141
imp 7125 89
all 7126
imp 7127 89
+ 2146 1167
= 17 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7128 7134
imp 7135 89
imp 7136 89
imp 7124 7137
imp 7138 89
imp 7139 89
imp 387 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
= 3057 1111
imp 7149 89
all 7150
imp 7151 89
+ 1116 1167
= 17 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7152 7158
imp 7159 89
imp 7160 89
imp 1204 7161
imp 7162 89
imp 7163 89
imp 387 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 6803 1480
imp 7172 7173
imp 1366 602
imp 7175 89
imp 7176 89
imp 387 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 683 2553
imp 7185 7186
all 7187
all 7188
imp 207 7189
imp 1889 7190
spec 2088 5 2876
spec 7191 1 7192
mp 1950 7193 2876
imp 756 3528
spec 204 0 2876
spec 7195 1 7196
mp 756 7197 2876
mp 3527 7198 5542
intro 7199
mp 207 7194 7200
spec 2084 255 7201
spec 7174 142 7202
mp 2995 7203 2876
mp 3236 7204 2876
refl 142
law 7206
subst 3237 142 5 7205 7207
imp 3578 3070
imp 7209 89
imp 7210 89
imp 387 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 2301 2340
imp 3245 2340
imp 7044 547
all 7222
all 7223
imp 7224 7087
imp 7225 89
imp 7226 89
imp 387 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 3262
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 3268 2313
imp 1883 7241
imp 7242 89
imp 7240 7243
imp 7244 89
imp 7245 89
imp 7221 7246
imp 7247 89
imp 7248 89
imp 7220 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 1950 7254
imp 2543 1729
imp 7256 89
imp 7255 7257
imp 7258 89
imp 3341 747
imp 1377 3344
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 3353
imp 7266 89
imp 7267 89
imp 7260 7268
imp 7269 89
imp 7270 89
imp 2257 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 1889 7276
imp 7277 5034
imp 7278 89
imp 7279 706
imp 7172 7280
imp 3243 5164
imp 3284 206
imp 7283 89
imp 7282 7284
imp 7285 89
imp 7286 1480
imp 7185 7287
all 7288
all 7289
imp 1889 7290
spec 2571 5 2876
spec 7291 1 7292
mp 1950 7293 2876
spec 2568 255 7294
spec 7281 127 7295
mp 2995 7296 2876
imp 4971 2723
imp 3341 2723
= 184 2342
imp 7300 89
all 7301
imp 7302 89
imp 7303 495
all 7304
all 7305
* 3056 5
s 7307
= 416 7308
imp 7309 89
all 7310
imp 7311 89
* 1 7308
+ 7313 127
= 17 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7312 7319
imp 7320 89
imp 7321 89
imp 7306 7322
imp 7323 89
imp 7324 89
imp 387 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 3344
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 3350 4979
imp 722 7339
imp 7340 89
imp 7338 7341
imp 7342 89
imp 7343 89
imp 7299 7344
imp 7345 89
imp 7346 89
imp 7298 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 712 7352
imp 713 2340
imp 7354 89
imp 7353 7355
imp 7356 89
subst 7357 142 5 7205 2876
mp 7259 7297 7358
subst 2553 127 1 7359 6053
subst 7219 1 127 7360 2876
subst 7148 5 142 7208 7361
mp 7014 7121 7362
intro 7363
mp 2995 2876 2876
intro 7365
intro 7366
mp 2997 2876 7367
intro 7368
dne 7369
mp 2995 7364 7370
intro 7371
mp 756 2876 2876
intro 7373
intro 7374
mp 2997 2876 7375
intro 7376
dne 7377
mp 756 7372 7378
intro 7379
mp 2998 2876 2876
intro 7381
intro 7382
mp 3000 2876 7383
intro 7384
dne 7385
mp 2998 7380 7386
intro 7387
intro 5044
mp 3000 2876 7389
intro 7390
dne 7391
mp 1950 7388 7392
intro 7393
mp 3001 2876 2876
intro 7395
intro 7396
mp 3003 2876 7397
intro 7398
dne 7399
mp 3001 7394 7400
intro 7401
mp 2969 2876 2876
intro 7403
intro 7404
mp 3003 2876 7405
intro 7406
dne 7407
mp 2969 7402 7408
intro 7409
mp 3004 7410 2876
mp 6990 2876 7411
intro 7412
gen 7413
mp 3006 2876 7414
intro 7415
dne 7416
intro 7417
mp 3007 2876 2876
intro 7419
intro 7420
mp 3009 2876 7421
intro 7422
dne 7423
mp 3007 7418 7424
intro 7425
mp 2822 2876 2876
intro 7427
intro 7428
mp 3009 2876 7429
intro 7430
dne 7431
mp 2822 7426 7432
intro 7433
mp 3010 7434 2876
mp 6989 2876 7435
intro 7436
gen 7437
mp 3012 2876 7438
intro 7439
dne 7440
intro 7441
intro 7442
intro 7443
gen 7444
gen 7445
gen 7446
intro 7447
gen 7448
mp 2680 6988 7449
intro 7450
imp 5341 1461
imp 2033 7452
= 254 2141
imp 7454 89
all 7455
imp 7456 89
+ 2146 142
= 17 7458
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7457 7463
imp 7464 89
imp 7465 89
imp 2139 7466
imp 7467 89
imp 7468 89
imp 387 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 5409 2553
imp 7477 7478
all 7479
imp 2406 602
imp 7481 89
imp 7482 89
imp 387 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 5626 2258
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 1780 5641
imp 5635 7497
imp 7498 89
imp 7496 7499
imp 7500 89
imp 7501 89
imp 1640 7502
imp 7503 89
imp 7504 89
imp 5594 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 1480
imp 7491 7511
all 7512
all 7513
imp 2093 7514
spec 2518 127 2876
spec 7515 17 7516
mp 2267 2876 2876
intro 7518
intro 7519
mp 2558 2876 7520
intro 7521
dne 7522
mp 2267 7517 7523
spec 7480 5 7524
spec 7453 1 7525
mp 613 7526 2876
imp 3243 5341
imp 7528 7284
imp 7529 89
imp 7530 5341
imp 3243 7531
imp 2955 2952
imp 1950 7533
all 7534
spec 2551 5 2876
spec 7535 127 7536
spec 7532 1 7537
mp 2559 7538 2876
mp 2565 7539 2876
mp 2512 7527 7540
intro 7541
intro 7542
gen 7543
gen 7544
intro 7545
gen 7546
gen 7547
mp 2572 7451 7548
intro 7549
mp 2542 2876 2876
intro 7551
intro 7552
mp 2546 2876 7553
intro 7554
dne 7555
mp 1950 7556 2876
intro 7557
intro 7558
gen 7559
gen 7560
gen 7561
mp 2552 7550 7562
intro 7563
imp 747 1460
= 52 17
imp 7566 89
imp 2647 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
= 1582 51
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 748 7577
imp 2267 7578
imp 7579 89
imp 7572 7580
imp 7581 89
imp 7582 89
imp 7565 7583
imp 7584 89
imp 7585 89
imp 2635 7586
imp 7587 89
imp 1460 1729
imp 2166 2258
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 2501
imp 7595 89
imp 7596 89
imp 7589 7597
imp 7598 89
imp 7599 89
imp 3185 7600
imp 7601 89
imp 5585 2553
all 7603
imp 7602 7604
imp 5655 1480
all 7606
imp 5338 7607
all 7608
imp 5696 2419
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 2384 5711
imp 5705 7615
imp 7616 89
imp 7614 7617
imp 7618 89
imp 7619 89
imp 2403 7620
imp 7621 89
imp 7622 89
imp 5664 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7628 1480
all 7629
imp 5406 7630
all 7631
all 7632
spec 2457 127 2876
spec 7633 5 7634
spec 7609 17 7635
spec 7605 51 7636
imp 206 1729
imp 2166 2466
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
= 1549 51
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 207 7648
imp 2093 7649
imp 7650 89
imp 7643 7651
imp 7652 89
imp 7653 89
imp 7638 7654
imp 7655 89
imp 7656 89
imp 3185 7657
imp 7658 89
imp 2647 7659
imp 2093 7660
imp 2417 2466
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
= 2385 51
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 207 7671
imp 2383 7672
imp 7673 89
imp 7666 7674
imp 7675 89
imp 7676 89
imp 2464 7677
imp 7678 89
imp 7679 89
imp 2402 7680
imp 7681 89
imp 3381 7682
imp 2383 7683
all 7684
spec 2491 127 2876
spec 7685 17 7686
spec 7661 5 7687
mp 2267 7688 2876
mp 613 7689 2876
mp 7588 7637 7690
spec 7452 1 7691
mp 2512 7692 2876
intro 7693
intro 7694
gen 7695
gen 7696
intro 7697
gen 7698
gen 7699
mp 2519 7564 7700
intro 7701
mp 2302 2876 6218
imp 577 756
imp 1282 756
all 7705
spec 2462 17 2876
mp 1883 3962 2876
mp 1019 7707 7708
spec 7706 5 7709
spec 7704 1 7710
mp 1216 7711 2876
mp 756 7197 7712
mp 3527 7713 5542
intro 7714
mp 206 7715 2876
intro 7716
dne 7717
intro 7718
mp 2464 2876 7719
imp 53 89
imp 1216 7721
imp 7722 89
spec 2469 1 2876
mp 1216 2876 2876
mp 53 7725 4559
intro 7726
mp 7723 7724 7727
intro 7728
mp 2471 2876 7729
mp 1883 3815 2876
mp 3810 7731 3825
intro 7732
spec 1429 17 2876
mp 2475 7734 2876
mp 688 7733 7735
intro 7736
intro 7737
intro 7738
mp 2478 7730 7739
intro 7740
mp 2481 7720 7741
intro 7742
mp 2484 7703 7743
intro 7744
intro 7745
intro 7746
gen 7747
gen 7748
gen 7749
mp 2492 7702 7750
intro 7751
imp 526 756
all 7753
imp 2460 7754
all 7755
imp 440 756
all 7757
ind 2460
spec 3573 1 3574
mp 440 7760 2876
subst 706 1 51 7761 4071
spec 107 51 2876
subst 756 51 1 7762 7763
intro 7764
gen 7765
mp 7758 7759 7766
subst 1480 5 578 4699 4688
spec 859 1 2876
spec 858 127 7769
imp 2647 756
spec 7771 1 2876
mp 577 7772 4707
mp 756 7770 7773
mp 909 7774 2876
subst 756 578 5 7768 7775
mp 852 2876 7776
intro 7777
gen 7778
mp 584 4114 7779
intro 7780
dne 7781
intro 7782
gen 7783
intro 7784
gen 7785
mp 7756 7767 7786
intro 7787
gen 7788
mp 2463 7752 7789
intro 7790
= 5 127
= 2221 392
imp 7793 89
imp 5906 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 2732 5833
imp 5389 7800
imp 7801 89
imp 7799 7802
imp 7803 89
imp 7804 89
imp 2724 7805
imp 7806 89
imp 7807 89
imp 6659 7808
imp 7809 89
imp 5348 2340
imp 2723 2340
imp 7044 5366
all 7813
all 7814
imp 7815 7087
imp 7816 89
imp 7817 89
imp 387 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 2726
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 2732 5395
imp 5389 7832
imp 7833 89
imp 7831 7834
imp 7835 89
imp 7836 89
imp 7812 7837
imp 7838 89
imp 7839 89
imp 7811 7840
imp 7841 89
= 17 142
imp 7842 7843
imp 7810 7844
imp 5593 1729
imp 2136 5612
all 7847
all 7848
imp 7849 2155
imp 7850 89
imp 7851 89
imp 387 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
= 578 479
imp 7861 89
imp 7860 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
= 5636 127
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 3268 7872
imp 5635 7873
imp 7874 89
imp 7867 7875
imp 7876 89
imp 7877 89
imp 6628 7878
imp 7879 89
imp 7880 89
imp 7846 7881
imp 7882 89
imp 5626 3262
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 3268 5641
imp 5635 7889
imp 7890 89
imp 7888 7891
imp 7892 89
imp 7893 89
imp 5665 7894
imp 7895 89
imp 7896 89
imp 5594 7897
imp 7898 89
imp 7899 1691
imp 7883 7900
all 7901
imp 5663 2340
imp 3341 2340
imp 7044 5682
all 7905
all 7906
imp 7907 7087
imp 7908 89
imp 7909 89
imp 387 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
= 578 531
imp 7919 89
imp 7918 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
= 5706 127
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 3350 7930
imp 5705 7931
imp 7932 89
imp 7925 7933
imp 7934 89
imp 7935 89
imp 7904 7936
imp 7937 89
imp 7938 89
imp 7903 7939
imp 7940 89
imp 5696 3344
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 3350 5711
imp 5705 7947
imp 7948 89
imp 7946 7949
imp 7950 89
imp 7951 89
imp 7260 7952
imp 7953 89
imp 7954 89
imp 5664 7955
imp 7956 89
= 142 5
imp 7957 7958
imp 7941 7959
all 7960
all 7961
+ 2094 1
= 7963 51
imp 7964 89
all 7965
imp 7966 89
imp 7967 1729
imp 3432 1729
v n15
* 5 7970
s 7971
+ 7972 1
= 7973 398
imp 7974 89
all 7975
imp 7976 89
+ 403 7971
= 142 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7977 7983
imp 7984 89
imp 322 7985
imp 2136 7986
all 7987
all 7988
imp 7989 2155
imp 7990 89
imp 7991 89
imp 387 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
= 578 1167
imp 8001 89
imp 8000 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
= 372 2094
imp 8008 89
all 8009
imp 8010 89
* 2094 1
= 8012 127
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 3441 8017
imp 8011 8018
imp 8019 89
imp 8007 8020
imp 8021 89
imp 8022 89
imp 7969 8023
imp 8024 89
imp 8025 89
imp 7968 8026
imp 8027 89
imp 7967 747
imp 3432 747
imp 530 7986
all 8031
all 8032
imp 8033 566
imp 8034 89
imp 8035 89
imp 387 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 3435
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
= 8012 5
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 3441 8054
imp 8011 8055
imp 8056 89
imp 8049 8057
imp 8058 89
imp 8059 89
imp 8030 8060
imp 8061 89
imp 8062 89
imp 8029 8063
imp 8064 89
imp 8065 1691
imp 8028 8066
all 8067
all 8068
all 8069
+ 2342 1
= 8071 51
imp 8072 89
all 8073
imp 8074 89
imp 8075 1729
v n16
* 5 8077
s 8078
+ 8079 1
= 8080 398
imp 8081 89
all 8082
imp 8083 89
+ 403 8078
= 142 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8084 8090
imp 8091 89
imp 322 8092
imp 2136 8093
all 8094
all 8095
imp 8096 2155
imp 8097 89
imp 8098 89
imp 387 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 2374
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
= 372 2342
imp 8113 89
all 8114
imp 8115 89
* 2342 1
= 8117 127
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 2384 8122
imp 8116 8123
imp 8124 89
imp 8112 8125
imp 8126 89
imp 8127 89
imp 2341 8128
imp 8129 89
imp 8130 89
imp 8076 8131
imp 8132 89
imp 8075 747
imp 530 8093
all 8135
all 8136
imp 8137 566
imp 8138 89
imp 8139 89
imp 387 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 2419
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
= 8117 5
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 2384 8158
imp 8116 8159
imp 8160 89
imp 8153 8161
imp 8162 89
imp 8163 89
imp 2403 8164
imp 8165 89
imp 8166 89
imp 8134 8167
imp 8168 89
imp 8169 1691
imp 8133 8170
all 8171
all 8172
all 8173
all 8174
spec 2447 255 2876
spec 8175 142 8176
spec 8070 5 8177
spec 7962 1 8178
spec 7902 127 8179
spec 7845 17 8180
mp 2440 8181 2876
mp 2401 8182 2876
mp 7792 2876 8183
intro 8184
gen 8185
mp 2450 2876 8186
intro 8187
dne 8188
intro 8189
gen 8190
intro 8191
gen 8192
gen 8193
gen 8194
gen 8195
mp 2458 7791 8196
intro 8197
imp 2338 89
= 25 142
imp 8200 89
all 8201
imp 8202 89
imp 2822 4399
imp 3672 8204
spec 229 127 2876
spec 8205 5 8206
imp 2372 1797
all 8208
imp 8209 2172
imp 2172 8209
imp 8211 89
imp 8210 8212
imp 2417 2418
all 8214
imp 5906 2725
all 8216
imp 7826 3113
all 8218
= 2187 127
imp 8220 89
all 8221
imp 8222 89
imp 8219 8223
imp 8223 8219
imp 8225 89
imp 8224 8226
imp 8227 89
imp 5395 8228
imp 8217 8229
imp 2732 8230
imp 5389 8231
imp 5626 3261
all 8233
imp 7303 5612
all 8235
all 8236
imp 8237 7322
imp 8238 89
imp 8239 89
imp 387 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 3308
all 8249
imp 8250 4379
imp 4379 8250
imp 8252 89
imp 8251 8253
imp 8254 89
imp 5641 8255
imp 8234 8256
imp 3268 8257
imp 5635 8258
all 8259
imp 5696 2125
all 8261
= 184 5350
imp 8263 89
all 8264
imp 8265 89
imp 8266 5682
all 8267
all 8268
* 3132 5
s 8270
= 416 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 127
= 17 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
imp 8284 89
imp 8269 8285
imp 8286 89
imp 8287 89
imp 387 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 659
all 8297
= 4453 17
imp 8299 89
all 8300
imp 8301 89
imp 8298 8302
imp 8302 8298
imp 8304 89
imp 8303 8305
imp 8306 89
imp 5711 8307
imp 8262 8308
imp 1780 8309
imp 5705 8310
all 8311
all 8312
imp 8044 2125
all 8314
imp 8000 659
all 8316
imp 8317 2172
imp 2172 8317
imp 8319 89
imp 8318 8320
imp 8321 89
imp 8054 8322
imp 8315 8323
imp 1780 8324
imp 8011 8325
all 8326
all 8327
all 8328
spec 2185 255 2876
spec 8329 127 8330
spec 8313 142 8331
spec 8260 5 8332
spec 8232 1 8333
= 4453 5
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8339 3304
spec 251 255 2876
spec 8340 51 8341
mp 8199 8342 2876
mp 2383 8334 8343
mp 2384 8344 2876
imp 5906 2726
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 7834
imp 8351 89
imp 8352 89
imp 2724 8353
imp 8354 89
imp 8355 89
imp 6659 8356
imp 8357 89
imp 8358 8217
imp 7899 8234
all 8360
imp 5696 2258
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 1780 5711
imp 5705 8367
imp 8368 89
imp 8366 8369
imp 8370 89
imp 8371 89
imp 1640 8372
imp 8373 89
imp 8374 89
imp 5664 8375
imp 8376 89
imp 8377 8262
all 8378
all 8379
spec 2284 255 2876
spec 8380 142 8381
spec 8361 5 8382
spec 8359 1 8383
mp 2440 8384 2876
mp 8215 8345 8385
imp 8358 7833
imp 7899 7890
all 8388
imp 8377 8368
all 8390
all 8391
spec 2289 255 2876
spec 8392 142 8393
spec 8389 5 8394
spec 8387 1 8395
mp 2440 8396 2876
mp 2383 8397 8343
mp 2384 8398 2876
mp 2429 8386 8399
mp 8210 2876 2876
intro 8401
intro 8402
mp 8213 8400 8403
intro 8404
dne 8405
imp 7842 8219
imp 5626 3308
all 8408
imp 7899 8409
all 8410
imp 5696 659
all 8412
imp 8377 8413
all 8414
all 8415
spec 2296 255 2876
spec 8416 142 8417
spec 8411 127 8418
spec 8407 17 8419
mp 2401 8420 2876
mp 8209 8406 8421
mp 2172 8207 8422
imp 2417 1797
all 8424
imp 8425 8203
imp 8203 8425
imp 8427 89
imp 8426 8428
imp 2372 2373
all 8430
imp 7826 2725
all 8432
imp 5906 3113
all 8434
= 128 255
imp 8436 89
all 8437
imp 8438 89
imp 8435 8439
imp 8439 8435
imp 8441 89
imp 8440 8442
imp 8443 89
imp 5395 8444
imp 8433 8445
imp 2732 8446
imp 5389 8447
imp 7860 3308
all 8449
imp 8450 2172
imp 2172 8450
imp 8452 89
imp 8451 8453
imp 8454 89
imp 5641 8455
imp 8234 8456
imp 3268 8457
imp 5635 8458
all 8459
imp 7918 659
all 8461
imp 8462 3668
imp 3668 8462
imp 8464 89
imp 8463 8465
imp 8466 89
imp 5711 8467
imp 8262 8468
imp 1780 8469
imp 5705 8470
all 8471
all 8472
spec 8329 5 8330
spec 8473 142 8474
spec 8460 127 8475
spec 8448 17 8476
mp 2383 8477 8343
mp 2384 8478 2876
imp 7842 8433
spec 8361 127 8382
spec 8480 17 8481
mp 2401 8482 2876
mp 8431 8479 8483
imp 7842 7833
spec 8389 127 8394
spec 8485 17 8486
mp 2401 8487 2876
mp 2383 8488 8343
mp 2384 8489 2876
mp 2390 8484 8490
mp 8426 2876 2876
intro 8492
intro 8493
mp 8429 8491 8494
intro 8495
dne 8496
imp 8358 8435
spec 8411 5 8418
spec 8498 1 8499
mp 2440 8500 2876
mp 8425 8497 8501
mp 8203 8423 8502
mp 1691 2876 8503
intro 8504
imp 2417 2306
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 2312 2429
imp 2383 8511
imp 8512 89
imp 8510 8513
imp 8514 89
imp 8515 89
imp 2304 8516
imp 8517 89
imp 8518 89
imp 2402 8519
imp 8520 89
imp 2303 1460
imp 5906 2306
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 2312 5395
imp 5389 8528
imp 8529 89
imp 8527 8530
imp 8531 89
imp 8532 89
imp 8522 8533
imp 8534 89
imp 8535 89
imp 6659 8536
imp 8537 89
imp 8538 1460
imp 5626 2306
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 2312 5641
imp 5635 8545
imp 8546 89
imp 8544 8547
imp 8548 89
imp 8549 89
imp 2304 8550
imp 8551 89
imp 8552 89
imp 5594 8553
imp 8554 89
imp 8555 747
all 8556
spec 2327 255 2876
spec 8557 5 8558
spec 8539 1 8559
imp 206 1460
= 2221 5
imp 8562 89
imp 5906 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 207 5833
imp 5389 8569
imp 8570 89
imp 8568 8571
imp 8572 89
imp 8573 89
imp 8561 8574
imp 8575 89
imp 8576 89
imp 6659 8577
imp 8578 89
subst 8579 142 0 2876 2876
mp 8521 8560 8580
subst 1480 5 0 8581 4688
imp 2303 1729
= 578 0
imp 8584 89
imp 2372 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 2312 2390
imp 2383 8591
imp 8592 89
imp 8590 8593
imp 8594 89
imp 8595 89
imp 8583 8596
imp 8597 89
imp 8598 89
imp 2339 8599
imp 8600 89
imp 2303 2340
imp 7826 2306
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 8530
imp 8608 89
imp 8609 89
imp 8602 8610
imp 8611 89
imp 8612 89
imp 7811 8613
imp 8614 89
imp 8615 2340
spec 8557 127 8558
spec 8616 17 8617
imp 206 2340
= 4078 5
imp 8620 89
imp 7826 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
= 5390 142
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 207 8631
imp 5389 8632
imp 8633 89
imp 8626 8634
imp 8635 89
imp 8636 89
imp 8619 8637
imp 8638 89
imp 8639 89
imp 7811 8640
imp 8641 89
subst 8642 142 0 2876 2876
mp 8601 8618 8643
subst 4399 0 5 8582 8644
mp 1691 2876 8645
intro 8646
mp 2384 8505 8647
intro 8648
dne 8649
mp 1691 2876 8650
intro 8651
imp 8358 6659
imp 7899 5594
all 8654
imp 8377 5664
all 8656
all 8657
spec 2332 255 2876
spec 8658 142 8659
spec 8655 5 8660
spec 8653 1 8661
mp 2440 8662 2876
mp 2338 8663 2876
subst 1480 5 0 8664 4688
imp 7842 7811
spec 8655 127 8660
spec 8666 17 8667
mp 2401 8668 2876
mp 2338 8669 2876
subst 4399 0 5 8665 8670
mp 1691 2876 8671
intro 8672
mp 8199 8652 8673
intro 8674
dne 8675
intro 8676
intro 8677
gen 8678
gen 8679
gen 8680
gen 8681
gen 8682
gen 8683
mp 2448 8198 8684
intro 8685
mp 2256 2876 2876
intro 8687
mp 2270 2876 2876
intro 8689
intro 8690
mp 2272 2876 8691
intro 8692
dne 8693
mp 2270 8688 8694
intro 8695
mp 2263 2876 2876
intro 8697
intro 8698
mp 2272 2876 8699
intro 8700
dne 8701
mp 2263 8696 8702
intro 8703
mp 2273 2876 2876
intro 8705
intro 8706
mp 2275 2876 8707
intro 8708
dne 8709
mp 2273 8704 8710
intro 8711
mp 2275 2876 6130
intro 8713
dne 8714
mp 1640 8712 8715
intro 8716
mp 2276 2876 2876
intro 8718
intro 8719
mp 2278 2876 8720
intro 8721
dne 8722
mp 2276 8717 8723
intro 8724
mp 2257 2876 2876
intro 8726
intro 8727
mp 2278 2876 8728
intro 8729
dne 8730
mp 2257 8725 8731
intro 8732
mp 2279 8733 2876
intro 8734
intro 8735
gen 8736
gen 8737
gen 8738
gen 8739
mp 2333 8686 8740
intro 8741
mp 2303 2876 3595
intro 8743
mp 2315 2876 2876
intro 8745
intro 8746
mp 2317 2876 8747
intro 8748
dne 8749
mp 2315 8744 8750
intro 8751
mp 2311 2876 2876
intro 8753
intro 8754
mp 2317 2876 8755
intro 8756
dne 8757
mp 2311 8752 8758
intro 8759
mp 2318 2876 2876
intro 8761
intro 8762
mp 2320 2876 8763
intro 8764
dne 8765
mp 2318 8760 8766
intro 8767
mp 2304 2876 2876
intro 8769
intro 8770
mp 2320 2876 8771
intro 8772
dne 8773
mp 2304 8768 8774
intro 8775
mp 2321 2876 2876
intro 8777
intro 8778
mp 2323 2876 8779
intro 8780
dne 8781
mp 2321 8776 8782
intro 8783
mp 2302 2876 2876
intro 8785
intro 8786
mp 2323 2876 8787
intro 8788
dne 8789
mp 2302 8784 8790
intro 8791
mp 2324 8792 2876
intro 8793
gen 8794
gen 8795
gen 8796
mp 2328 8742 8797
intro 8798
spec 657 5 2876
imp 2220 2222
imp 2401 8801
imp 7826 7794
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8807 7802
imp 8808 89
imp 8809 89
imp 7812 8810
imp 8811 89
imp 8812 89
imp 7811 8813
imp 8814 89
imp 2372 2418
imp 8815 8816
all 8817
imp 5593 1460
imp 1333 5612
all 8820
all 8821
imp 8822 2209
imp 8823 89
imp 8824 89
imp 387 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
= 2221 479
imp 8834 89
imp 8833 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
= 5636 17
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 3268 8845
imp 5635 8846
imp 8847 89
imp 8840 8848
imp 8849 89
imp 8850 89
imp 3246 8851
imp 8852 89
imp 8853 89
imp 8819 8854
imp 8855 89
imp 5380 2725
imp 8856 8857
all 8858
all 8859
imp 5663 1460
imp 1333 5682
all 8862
all 8863
imp 8864 2209
imp 8865 89
imp 8866 89
imp 387 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 2223
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
= 5706 17
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 2229 8885
imp 5705 8886
imp 8887 89
imp 8880 8888
imp 8889 89
imp 8890 89
imp 2193 8891
imp 8892 89
imp 8893 89
imp 8861 8894
imp 8895 89
imp 5626 2125
imp 8896 8897
all 8898
all 8899
all 8900
spec 2251 142 2876
spec 8901 127 8902
spec 8860 17 8903
spec 8818 5 8904
spec 8802 1 8905
mp 2245 8906 2876
mp 1377 8907 2876
mp 2125 8800 8908
intro 8909
intro 8910
gen 8911
intro 8912
gen 8913
gen 8914
gen 8915
gen 8916
mp 2297 8799 8917
intro 8918
mp 1780 7518 2876
intro 8920
mp 2270 8921 8694
intro 8922
mp 2263 8923 8702
intro 8924
mp 2273 8925 8710
intro 8926
mp 1640 8927 8715
intro 8928
mp 2276 8929 8723
intro 8930
mp 2257 8931 8731
intro 8932
mp 2279 8933 2876
intro 8934
intro 8935
intro 8936
gen 8937
gen 8938
gen 8939
gen 8940
mp 2290 8919 8941
intro 8942
intro 8908
gen 8944
intro 8945
gen 8946
gen 8947
gen 8948
gen 8949
mp 2285 8943 8950
intro 8951
= 5989 142
imp 2196 1352
imp 8954 89
imp 8955 89
imp 387 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 2361 7466
imp 8965 89
imp 8966 89
imp 387 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 2372 119
imp 8975 8976
imp 7815 7063
imp 8978 89
imp 8979 89
imp 387 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 7826 119
imp 8988 8989
all 8990
imp 5615 602
imp 8992 89
imp 8993 89
imp 387 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 5626 119
imp 9002 9003
all 9004
all 9005
spec 618 255 2876
spec 9006 127 9007
spec 8991 1 9008
spec 8977 5 9009
mp 2220 9010 2876
mp 8964 9011 2876
subst 2373 1 5 9012 2876
intro 9013
mp 2222 2876 2876
intro 9015
intro 9016
mp 2224 2876 9017
intro 9018
dne 9019
mp 2222 9014 9020
intro 9021
mp 2220 2876 2876
intro 9023
intro 9024
mp 2224 2876 9025
intro 9026
dne 9027
mp 2220 9022 9028
intro 9029
mp 2225 9030 2876
mp 8953 2876 9031
intro 9032
gen 9033
mp 2227 2876 9034
intro 9035
dne 9036
intro 9037
mp 2236 2876 2876
intro 9039
intro 9040
mp 2238 2876 9041
intro 9042
dne 9043
mp 2236 9038 9044
intro 9045
mp 2228 2876 2876
intro 9047
intro 9048
mp 2238 2876 9049
intro 9050
dne 9051
mp 2228 9046 9052
intro 9053
mp 2239 2876 2876
intro 9055
intro 9056
mp 2241 2876 9057
intro 9058
dne 9059
mp 2239 9054 9060
intro 9061
mp 2193 2876 2876
intro 9063
intro 9064
mp 2241 2876 9065
intro 9066
dne 9067
mp 2193 9062 9068
intro 9069
mp 2242 2876 2876
intro 9071
intro 9072
mp 2244 2876 9073
intro 9074
dne 9075
mp 2242 9070 9076
intro 9077
mp 2192 2876 2876
intro 9079
intro 9080
mp 2244 2876 9081
intro 9082
dne 9083
mp 2192 9078 9084
intro 9085
mp 2245 9086 2876
intro 9087
intro 9088
gen 9089
gen 9090
gen 9091
gen 9092
gen 9093
mp 2252 8952 9094
intro 9095
imp 2124 89
all 9097
imp 1128 2358
all 9099
all 9100
imp 9101 1205
imp 9102 89
imp 9103 89
imp 387 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
spec 1251 142 2876
spec 9115 5 9116
imp 7098 89
all 9118
imp 1128 5366
all 9120
all 9121
imp 9122 1205
imp 9123 89
imp 9124 89
imp 387 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
spec 1251 255 2876
spec 9136 142 9137
* 17 479
* 9139 1
= 9140 255
imp 9141 89
all 9142
imp 9143 89
= 5390 127
imp 9145 89
all 9146
imp 9147 89
= 9140 1817
imp 9149 89
all 9150
imp 9151 89
* 127 531
* 9153 1
= 9154 163
imp 9155 89
all 9156
imp 9157 89
imp 9158 5640
imp 1780 9159
* 161 1
= 9161 1580
imp 9162 89
all 9163
imp 9164 89
imp 9165 704
imp 2229 9166
all 9167
spec 1784 5 2876
spec 9168 392 9169
spec 9160 17 9170
spec 49 17 2876
subst 8584 0 5 4725 9172
= 1 1817
refl 5989
law 9175
subst 9174 5989 142 2876 9176
subst 6050 5989 0 9173 9177
mp 2340 2876 9178
intro 9179
mp 748 9171 9180
= 9154 5
imp 9182 89
all 9183
imp 9184 89
subst 9185 142 5989 9177 2876
mp 9152 9181 9186
mp 9148 2876 9187
intro 9188
= 9140 5
imp 9190 89
all 9191
imp 9192 89
= 9154 17
imp 9194 89
all 9195
imp 9196 89
imp 704 9185
imp 9197 9198
* 142 1167
* 9200 1
= 9201 17
imp 9202 89
all 9203
imp 9204 89
= 9201 5
imp 9206 89
all 9207
imp 9208 89
imp 704 9209
imp 9205 9210
all 9211
spec 805 393 2876
spec 9212 1 9213
spec 9199 142 9214
imp 5790 2358
all 9216
all 9217
s 9200
+ 9219 1
= 9220 5796
imp 9221 89
all 9222
imp 9223 89
+ 5801 9200
= 17 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9224 9230
imp 9231 89
imp 9232 89
imp 9218 9233
imp 9234 89
imp 9235 89
imp 387 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
= 254 392
imp 9245 89
all 9246
imp 9247 89
= 2009 479
imp 9249 89
all 9250
imp 9251 89
imp 5735 5366
all 9253
all 9254
* 255 2094
s 9256
+ 9257 1
= 9258 5741
imp 9259 89
all 9260
imp 9261 89
+ 5746 9256
= 17 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9262 9268
imp 9269 89
imp 9270 89
imp 9255 9271
imp 9272 89
imp 9273 89
imp 387 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 7303 5366
all 9283
all 9284
imp 9285 7322
imp 9286 89
imp 9287 89
imp 387 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 9185
imp 9282 9297
imp 9252 9298
= 2891 531
imp 9300 89
all 9301
imp 9302 89
= 184 3132
imp 9304 89
all 9305
imp 9306 89
imp 9307 5612
all 9308
all 9309
s 2970
* 9311 5
s 9312
= 254 9313
imp 9314 89
all 9315
imp 9316 89
* 1 9313
+ 9318 142
= 17 9319
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9317 9324
imp 9325 89
imp 9326 89
imp 9310 9327
imp 9328 89
imp 9329 89
imp 387 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 8266 5612
all 9339
all 9340
imp 9341 8285
imp 9342 89
imp 9343 89
imp 387 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 704
imp 9338 9353
imp 9303 9354
all 9355
s 2342
= 184 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 5682
all 9362
all 9363
s 3056
* 9365 5
s 9366
= 254 9367
imp 9368 89
all 9369
imp 9370 89
* 1 9367
+ 9372 142
= 17 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9371 9378
imp 9379 89
imp 9380 89
imp 9364 9381
imp 9382 89
imp 9383 89
imp 387 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 5696 704
imp 9392 9393
imp 6580 9394
all 9395
all 9396
imp 1333 7986
all 9398
all 9399
imp 9400 1352
imp 9401 89
imp 9402 89
imp 387 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 8044 704
imp 9411 9412
imp 147 9413
all 9414
all 9415
all 9416
spec 1384 392 2876
spec 9417 276 9418
spec 9397 255 9419
spec 9356 393 9420
spec 9299 1 9421
= 2334 142
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
spec 8340 127 8341
mp 9427 9428 2876
mp 9248 9422 9429
imp 3249 1352
imp 9431 89
imp 9432 89
imp 387 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 2136 5366
all 9442
all 9443
imp 9444 2155
imp 9445 89
imp 9446 89
imp 387 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
= 5909 5741
imp 9456 89
all 9457
imp 9458 89
+ 5746 5907
= 17 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9459 9465
imp 9466 89
imp 9467 89
imp 9255 9468
imp 9469 89
imp 9470 89
imp 387 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9455 9479
spec 5980 127 5981
spec 9480 5 9481
mp 9441 9482 2876
mp 9244 9430 9483
mp 7098 9484 2876
mp 9193 9215 9485
imp 9296 1797
spec 9487 1 2876
mp 7098 9488 2876
mp 917 9486 9489
mp 9144 9189 9490
intro 9491
imp 9455 2373
spec 9493 5 2876
mp 9441 9494 2876
mp 8953 9492 9495
mp 89 2876 9496
intro 9497
gen 9498
mp 9119 9138 9499
intro 9500
dne 9501
mp 89 2876 9502
intro 9503
gen 9504
mp 9098 9117 9505
intro 9506
dne 9507
intro 9508
dne 9509
intro 9510
mp 2173 2876 9511
imp 3260 89
all 9513
spec 9136 17 9137
= 1582 17
imp 9516 89
all 9517
imp 9518 89
imp 704 1954
imp 9519 9520
all 9521
spec 805 5 2876
spec 9522 1 9523
spec 803 142 9524
= 4453 255
imp 9526 89
all 9527
imp 9528 89
= 2009 7308
imp 9530 89
all 9531
imp 9532 89
+ 7313 255
= 17 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 9533 9539
imp 9540 89
imp 9541 89
imp 9285 9542
imp 9543 89
imp 9544 89
imp 387 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9455 801
imp 9553 9554
imp 9529 9555
= 5589 392
imp 9557 89
all 9558
imp 9559 89
= 254 8271
imp 9561 89
all 9562
imp 9563 89
+ 8276 142
= 17 9565
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 9564 9570
imp 9571 89
imp 9572 89
imp 9341 9573
imp 9574 89
imp 9575 89
imp 387 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 7044 5612
all 9585
all 9586
imp 9587 7087
imp 9588 89
imp 9589 89
imp 387 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 704
imp 9584 9599
imp 9560 9600
all 9601
= 5659 127
imp 9603 89
all 9604
imp 9605 89
= 184 5596
imp 9607 89
all 9608
imp 9609 89
imp 9610 5682
all 9611
all 9612
* 9357 5
s 9614
= 254 9615
imp 9616 89
all 9617
imp 9618 89
* 1 9615
+ 9620 142
= 17 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9619 9626
imp 9627 89
imp 9628 89
imp 9613 9629
imp 9630 89
imp 9631 89
imp 387 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 9393
imp 9606 9641
all 9642
all 9643
spec 9417 255 9418
spec 9644 127 9645
spec 9602 5 9646
spec 9556 1 9647
mp 9426 9648 2876
mp 7074 9649 2876
mp 3260 9650 2876
mp 704 9525 9651
spec 915 17 2876
spec 9493 1 2876
mp 3260 9654 2876
mp 2222 9653 9655
intro 9656
mp 917 9652 9657
mp 6832 2876 9658
intro 9659
gen 9660
mp 9514 9515 9661
intro 9662
dne 9663
intro 9664
gen 9665
intro 9666
mp 2174 9512 9667
intro 9668
intro 9669
intro 9670
intro 9671
intro 9672
gen 9673
gen 9674
gen 9675
gen 9676
gen 9677
mp 2186 9096 9678
intro 9679
imp 2068 89
all 9681
spec 686 127 2876
imp 6769 3237
spec 2080 142 2876
mp 3243 9685 2876
spec 9684 1 9686
mp 2068 9687 2876
imp 6769 1692
imp 2634 9689
imp 7038 9690
= 2823 7049
imp 9692 89
all 9693
imp 9694 89
+ 7054 479
= 17 9696
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9695 9701
imp 9702 89
imp 9703 89
imp 7047 9704
imp 9705 89
imp 9706 89
imp 387 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 2052 677
imp 2054 6841
imp 9717 89
imp 9716 9718
imp 9719 89
imp 9720 6804
imp 9715 9721
all 9722
imp 3389 441
imp 249 3400
imp 630 9725
all 9726
imp 9727 89
imp 3308 9728
imp 9729 89
imp 9730 89
imp 630 9731
imp 9732 89
imp 3391 9733
imp 9734 89
imp 9724 9735
imp 9736 89
imp 9737 119
imp 2051 9738
imp 9553 9739
all 9740
all 9741
imp 8822 2022
imp 9743 89
imp 9744 89
imp 387 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
= 531 51
imp 9754 441
imp 9754 89
= 59 2094
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 249 9761
imp 630 9762
all 9763
imp 9764 89
imp 3399 9765
imp 9766 89
imp 9767 89
imp 630 9768
imp 9769 89
imp 9756 9770
imp 9771 89
imp 9755 9772
imp 9773 89
imp 9774 119
imp 2051 9775
imp 9753 9776
all 9777
all 9778
all 9779
imp 207 9780
spec 2076 142 2876
spec 9781 127 9782
mp 2229 9783 2876
spec 9742 17 9784
spec 9723 5 9785
spec 9691 1 9786
mp 2033 9787 2876
mp 2051 9788 2876
mp 2068 9789 2876
subst 1692 1 142 9688 9790
mp 6989 2876 9791
intro 9792
gen 9793
mp 9682 9683 9794
intro 9795
dne 9796
intro 9797
intro 9798
gen 9799
gen 9800
intro 9801
intro 9802
gen 9803
gen 9804
mp 2089 9680 9805
intro 9806
spec 229 1 2876
spec 228 5 9808
imp 694 872
= 70 17
imp 9811 89
all 9812
imp 9813 89
imp 3520 219
all 9815
imp 638 9816
imp 630 9817
spec 699 5 2876
spec 9818 5 9819
mp 1949 2876 6962
intro 9821
dne 9822
mp 722 9820 9823
spec 92 5 2876
mp 9814 9824 9825
spec 9810 1 9826
mp 683 9827 2876
mp 219 9809 9828
spec 726 1 2876
spec 725 5 9830
imp 694 638
spec 815 5 2876
spec 9832 1 9833
mp 683 9834 2876
mp 634 9831 9835
mp 680 2876 2876
intro 9837
intro 9838
mp 682 2876 9839
intro 9840
dne 9841
subst 630 5 51 2876 9823
mp 6203 6204 9843
intro 9844
mp 679 9842 9845
mp 647 9846 6925
intro 9847
dne 9848
mp 630 9836 9849
mp 249 9850 2876
mp 1950 9851 2876
intro 9852
mp 768 6899 9853
mp 123 9829 9854
intro 9855
gen 9856
intro 9857
gen 9858
mp 2081 9807 9859
intro 9860
imp 2068 219
all 9862
imp 659 9863
imp 630 9864
spec 699 17 2876
spec 9865 1 9866
imp 6769 712
spec 812 142 2876
mp 2054 9869 2876
spec 9868 1 9870
mp 2068 9871 2876
mp 711 9872 6925
intro 9873
dne 9874
mp 630 9867 9875
= 1549 127
imp 9877 89
all 9878
imp 9879 89
imp 2428 704
imp 3109 9881
spec 805 1 2876
spec 804 142 9883
spec 9882 17 9884
imp 6769 1797
spec 815 142 2876
spec 9886 1 9887
mp 2068 9888 2876
mp 917 9885 9889
= 2823 1394
imp 9891 89
all 9892
imp 9893 89
+ 1399 479
= 17 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9894 9900
imp 9901 89
imp 9902 89
imp 4811 9903
imp 9904 89
imp 9905 89
imp 387 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 1389 2110
all 9915
all 9916
= 2971 1394
imp 9918 89
all 9919
imp 9920 89
+ 1399 531
= 17 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 9921 9927
imp 9928 89
imp 9929 89
imp 9917 9930
imp 9931 89
imp 9932 89
imp 387 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 2166 2428
imp 9941 9942
imp 3929 9943
= 445 392
imp 9945 89
all 9946
imp 9947 89
imp 1389 2358
all 9949
all 9950
imp 9951 4784
imp 9952 89
imp 9953 89
imp 387 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 7098 704
imp 9962 9963
imp 9948 9964
all 9965
imp 1389 5366
all 9967
all 9968
imp 9969 4784
imp 9970 89
imp 9971 89
imp 387 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 5380 704
imp 9980 9981
imp 1019 9982
all 9983
all 9984
imp 8822 1352
imp 9986 89
imp 9987 89
imp 387 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 5626 704
imp 9996 9997
imp 147 9998
all 9999
all 10000
all 10001
spec 1384 142 2876
spec 10002 51 10003
spec 9985 127 10004
spec 9966 142 10005
spec 9944 17 10006
mp 909 10007 4663
spec 1419 142 2876
mp 9914 10008 10009
mp 2033 10010 2876
mp 9880 9890 10011
mp 638 9876 10012
spec 9815 5 10013
mp 2051 10014 2876
mp 123 6897 10015
imp 6769 872
imp 6803 219
all 10018
imp 1797 10019
imp 630 10020
spec 699 142 2876
spec 10021 5 10022
spec 1429 142 2876
subst 2428 17 51 2876 10011
mp 7647 10024 10025
mp 2052 2876 10026
intro 10027
mp 690 3522 10028
spec 3521 5 10029
mp 2051 10030 2876
mp 1949 10031 6962
intro 10032
dne 10033
mp 722 10023 10034
= 793 392
imp 10036 89
all 10037
imp 10038 89
imp 801 10039
imp 2166 10040
= 1582 479
imp 10042 89
all 10043
imp 10044 89
imp 1954 10045
imp 9112 10046
all 10047
imp 2131 9880
imp 1216 10049
all 10050
all 10051
imp 1889 10052
spec 1960 5 2876
spec 10053 142 10054
mp 1950 10055 10031
spec 10048 127 10056
spec 10041 17 10057
mp 2033 10058 2876
imp 3520 659
spec 815 17 2876
spec 10060 5 10061
mp 2051 10062 2876
mp 2038 10059 10063
mp 6832 10035 10064
spec 10017 1 10065
mp 2068 10066 2876
mp 219 10016 10067
mp 119 2876 10068
intro 10069
imp 1333 1977
all 10071
all 10072
= 372 1338
imp 10074 89
all 10075
imp 10076 89
+ 1343 51
= 17 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10077 10083
imp 10084 89
imp 10085 89
imp 10073 10086
imp 10087 89
imp 10088 89
imp 387 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10073 2022
imp 10098 89
imp 10099 89
imp 387 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 2136 1977
all 10109
all 10110
imp 10111 7027
imp 10112 89
imp 10113 89
imp 387 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10111 2155
imp 10123 89
imp 10124 89
imp 387 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 3705
imp 10122 10134
imp 7044 1977
all 10136
all 10137
imp 10138 7063
imp 10139 89
imp 10140 89
imp 387 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10138 7087
imp 10150 89
imp 10151 89
imp 387 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 119
imp 10149 10161
all 10162
imp 530 1977
all 10164
all 10165
imp 10166 602
imp 10167 89
imp 10168 89
imp 387 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10166 566
imp 10178 89
imp 10179 89
imp 387 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 119
imp 10177 10189
all 10190
all 10191
spec 618 51 2876
spec 10192 127 10193
spec 10163 17 10194
spec 10135 51 10195
imp 7124 7027
imp 10197 89
imp 10198 89
imp 387 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
subst 10207 142 51 2876 2876
mp 10108 10196 10208
spec 2007 127 2876
mp 10097 10209 10210
mp 688 6879 10211
subst 1480 5 51 10212 4688
mp 2053 2876 2876
intro 10214
intro 10215
mp 2067 2876 10216
intro 10217
dne 10218
mp 2052 10219 2876
subst 119 51 5 10213 10220
subst 706 1 5 10221 4071
mp 119 2876 10222
intro 10223
mp 2054 10070 10224
intro 10225
dne 10226
intro 10227
intro 10228
intro 10229
gen 10230
gen 10231
gen 10232
intro 10233
gen 10234
gen 10235
mp 2077 9861 10236
intro 10237
= 184 256
imp 10239 89
all 10240
imp 10241 89
imp 10242 1977
all 10243
all 10244
s 276
* 10246 5
s 10247
= 372 10248
imp 10249 89
all 10250
imp 10251 89
* 1 10248
+ 10253 51
= 17 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10252 10259
imp 10260 89
imp 10261 89
imp 10245 10262
imp 10263 89
imp 10264 89
imp 387 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 2007 10273
all 10274
imp 391 1977
all 10276
all 10277
imp 10278 836
imp 10279 89
imp 10280 89
imp 387 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
ind 2007
spec 847 51 2876
mp 10289 10290 10291
imp 478 1977
all 10293
all 10294
imp 10295 515
imp 10296 89
imp 10297 89
imp 387 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
* 51 51
spec 56 51 2876
imp 1128 1977
all 10309
all 10310
imp 10311 1205
imp 10312 89
imp 10313 89
imp 387 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
s 3679
+ 10323 1
= 10324 501
imp 10325 89
all 10326
imp 10327 89
+ 506 3679
= 17 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10328 10334
imp 10335 89
imp 10336 89
imp 10295 10337
imp 10338 89
imp 10339 89
imp 387 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10322 10348
all 10349
spec 1246 51 2876
spec 10350 1 10351
spec 10349 51 10352
mp 2007 10353 2876
subst 10306 10307 51 10308 10354
intro 10355
gen 10356
mp 10275 10292 10357
mp 2008 10238 10358
intro 10359
imp 526 1955
all 10361
imp 1957 10362
all 10363
imp 801 797
imp 440 10365
all 10366
ind 1957
subst 630 17 51 2876 3821
mp 6203 6204 10369
intro 10370
subst 1954 1 51 7761 2876
mp 2475 7734 10372
mp 688 10371 10373
intro 10374
dne 10375
intro 10376
intro 10377
gen 10378
mp 10367 10368 10379
imp 577 89
all 10381
imp 1282 89
all 10383
imp 10384 89
spec 1251 17 2876
spec 10385 5 10386
= 1549 142
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
= 1549 4254
imp 10393 89
all 10394
imp 10395 89
imp 2132 10391
imp 10396 10397
imp 10397 10396
imp 10399 89
imp 10398 10400
= 2385 69
imp 10402 89
all 10403
imp 10404 89
= 2385 17
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10410 2428
imp 10405 10411
imp 10411 10405
imp 10413 89
imp 10412 10414
imp 10415 89
imp 6658 10416
imp 705 3459
imp 3308 10418
all 10419
imp 10420 89
imp 5389 10421
imp 10422 89
= 5390 69
imp 10424 89
all 10425
imp 10426 89
imp 5833 5394
imp 10427 10428
imp 10428 10427
imp 10430 89
imp 10429 10431
imp 10432 89
imp 10423 10433
all 10434
spec 1899 142 2876
spec 10435 1 10436
spec 10417 127 10437
mp 3243 10438 2876
mp 10398 2876 2876
intro 10440
intro 10441
mp 10401 10439 10442
intro 10443
dne 10444
= 254 1911
imp 10446 89
all 10447
imp 10448 89
+ 1916 142
= 17 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 10449 10455
imp 10456 89
imp 10457 89
imp 1908 10458
imp 10459 89
imp 10460 89
imp 387 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 5790 1268
all 10470
all 10471
imp 10472 5810
imp 10473 89
imp 10474 89
imp 387 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
= 1 4254
imp 10483 10484
imp 1363 10485
imp 5735 2110
all 10487
all 10488
imp 10489 5755
imp 10490 89
imp 10491 89
imp 387 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
= 1 817
imp 10500 10501
imp 7477 10502
all 10503
imp 5858 1925
imp 10505 89
imp 10506 89
imp 387 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
= 1 393
imp 10515 10516
imp 7491 10517
all 10518
all 10519
spec 1943 127 2876
spec 10520 17 10521
spec 10504 1 10522
spec 10486 5 10523
mp 577 10524 2876
mp 10469 10525 2876
subst 2428 5 578 10526 2876
mp 10396 10445 10527
= 2385 255
imp 10529 89
all 10530
imp 10531 89
imp 2428 10532
imp 2647 10533
spec 10534 1 2876
mp 577 10535 2876
mp 2131 10536 2876
mp 10391 2876 10537
intro 10538
mp 2132 10528 10539
mp 10391 2876 10540
intro 10541
mp 10391 2876 2876
intro 10543
mp 10392 10542 10544
intro 10545
dne 10546
mp 10391 2876 10547
intro 10548
gen 10549
mp 10382 10387 10550
intro 10551
dne 10552
intro 10553
intro 10554
gen 10555
intro 10556
gen 10557
mp 10364 10380 10558
intro 10559
gen 10560
gen 10561
mp 1961 10360 10562
intro 10563
* 142 392
s 10565
+ 10566 1
= 10567 1911
imp 10568 89
all 10569
imp 10570 89
+ 1916 10565
= 17 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10571 10577
imp 10578 89
imp 10579 89
imp 1908 10580
imp 10581 89
imp 10582 89
imp 387 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
= 254 5796
imp 10592 89
all 10593
imp 10594 89
+ 5801 142
= 17 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 10595 10601
imp 10602 89
imp 10603 89
imp 10472 10604
imp 10605 89
imp 10606 89
imp 387 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10483 119
imp 10615 10616
= 254 5741
imp 10618 89
all 10619
imp 10620 89
+ 5746 142
= 17 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
imp 10629 89
imp 10489 10630
imp 10631 89
imp 10632 89
imp 387 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10500 119
imp 10641 10642
all 10643
imp 2417 119
imp 7491 10645
all 10646
all 10647
spec 618 127 2876
spec 10648 183 10649
spec 10644 1 10650
spec 10617 1937 10651
mp 1936 10652 2876
* 127 479
s 10654
+ 10655 1
= 10656 5796
imp 10657 89
all 10658
imp 10659 89
+ 5801 10654
= 17 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10660 10666
imp 10667 89
imp 10668 89
imp 10472 10669
imp 10670 89
imp 10671 89
imp 387 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 2647 10680
imp 478 2110
all 10682
all 10683
s 9153
+ 10685 1
= 10686 501
imp 10687 89
all 10688
imp 10689 89
+ 506 9153
= 17 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 10690 10696
imp 10697 89
imp 10698 89
imp 10684 10699
imp 10700 89
imp 10701 89
imp 387 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 3381 10710
all 10711
spec 1246 127 2876
spec 10712 17 10713
spec 10681 5 10714
mp 613 10715 2876
mp 10591 10653 10716
intro 10717
intro 10718
gen 10719
gen 10720
gen 10721
gen 10722
mp 1944 10564 10723
intro 10724
imp 864 801
imp 801 864
imp 10727 89
imp 10726 10728
imp 659 1852
all 10730
imp 917 441
imp 634 10732
all 10733
= 59 161
imp 10735 89
all 10736
imp 10737 89
imp 10738 634
imp 634 10738
imp 10740 89
imp 10739 10741
imp 10742 89
imp 10734 10743
all 10744
spec 1878 5 2876
spec 10745 1 10746
spec 1876 17 10747
mp 2556 2876 2876
intro 10749
intro 10750
mp 2558 2876 10751
intro 10752
dne 10753
spec 2555 1 10754
mp 659 10755 2876
mp 705 10756 2876
subst 659 1 127 10757 2876
mp 1607 2876 10758
intro 10759
dne 10760
intro 10761
intro 10762
gen 10763
mp 10731 10748 10764
mp 10726 2876 2876
intro 10766
intro 10767
mp 10729 10765 10768
intro 10769
dne 10770
mp 864 10771 2876
intro 10772
intro 10773
mp 1892 2876 10774
= 1 69
= 70 2221
spec 66 5 2876
spec 10777 1 10778
refl 59
law 10780
subst 10776 59 64 10779 10781
= 1582 69
imp 10783 89
all 10784
imp 10785 89
imp 9519 10786
= 1549 69
imp 10788 89
all 10789
imp 10790 89
imp 2233 10791
all 10792
spec 867 17 2876
spec 10793 1 10794
spec 10787 5 10795
mp 1890 2876 2876
mp 801 10796 10797
subst 1954 64 59 10782 10798
mp 864 2876 10799
intro 10800
= 1582 163
imp 10802 89
all 10803
imp 10804 89
imp 1607 10805
spec 10793 5 10794
spec 10806 1 10807
mp 797 10808 2876
mp 864 2876 10809
intro 10810
mp 1890 10801 10811
intro 10812
dne 10813
intro 10814
mp 1893 10775 10815
intro 10816
intro 10817
gen 10818
gen 10819
gen 10820
mp 1900 10725 10821
intro 10822
imp 1821 634
imp 634 1821
imp 10825 89
imp 10824 10826
* 127 142
= 59 10828
imp 10829 89
all 10830
imp 10831 89
imp 10832 638
imp 638 10832
imp 10834 89
imp 10833 10835
imp 10836 89
imp 10734 10837
imp 10738 659
imp 659 10738
imp 10840 89
imp 10839 10841
imp 10842 89
imp 1854 10843
all 10844
spec 1866 5 2876
spec 10845 17 10846
spec 10838 1 10847
mp 1870 10848 2876
mp 10824 2876 2876
intro 10850
intro 10851
mp 10827 10849 10852
intro 10853
dne 10854
= 793 578
spec 66 17 2876
spec 10856 5 10857
subst 704 69 5989 10858 2876
mp 1821 10855 10859
intro 10860
mp 1871 2876 10861
= 1 898
subst 10863 69 5989 10858 3797
= 70 163
imp 10865 89
all 10866
imp 10867 89
imp 2038 10868
spec 867 1 2876
spec 866 5 10870
spec 10869 17 10871
mp 634 10872 2876
subst 704 5989 69 10864 10873
intro 10874
mp 1872 10862 10875
intro 10876
intro 10877
gen 10878
gen 10879
gen 10880
mp 1879 10823 10881
intro 10882
= 59 163
imp 10884 89
all 10885
imp 10886 89
imp 638 1428
imp 634 10888
all 10889
imp 10890 89
imp 1839 10891
imp 10892 89
imp 10893 89
imp 97 10894
imp 10895 89
= 55 127
imp 10897 89
all 10898
imp 10899 89
imp 659 1428
imp 638 10901
all 10902
imp 10903 89
imp 10900 10904
imp 10905 89
imp 10906 89
imp 1839 10907
imp 10908 89
= 59 1676
imp 10910 89
all 10911
imp 10912 89
= 59 3689
imp 10914 89
all 10915
imp 10916 89
imp 10913 10917
imp 10738 10918
imp 10909 10919
= 55 142
imp 10921 89
all 10922
imp 10923 89
imp 917 1428
imp 659 10925
all 10926
imp 10927 89
imp 10924 10928
imp 10929 89
imp 10930 89
imp 10900 10931
imp 10932 89
= 59 3701
imp 10934 89
all 10935
imp 10936 89
imp 1816 10937
imp 1821 10938
imp 10933 10939
all 10940
imp 1797 659
imp 917 10942
all 10943
imp 10944 89
imp 1789 10945
imp 10946 89
imp 10947 89
imp 1793 10948
imp 10949 89
imp 1811 1821
imp 1816 10951
imp 10950 10952
all 10953
all 10954
spec 1828 1 2876
spec 1827 5 10956
spec 10955 51 10957
spec 10941 17 10958
spec 10920 1 10959
spec 1850 1 2876
spec 1849 5 10961
mp 1854 10962 2876
mp 10896 10960 10963
= 2221 70
spec 10885 17 2876
= 1 163
spec 10856 1 10857
refl 70
law 10969
subst 10967 70 2221 10968 10970
mp 10965 10966 10971
intro 10972
mp 10887 10964 10973
mp 1858 10974 2876
subst 704 3701 17 3710 10975
intro 10976
mp 1859 2876 10977
= 70 142
imp 10979 89
all 10980
imp 10981 89
= 70 1580
imp 10983 89
all 10984
imp 10985 89
imp 10982 10986
spec 866 17 10870
spec 10987 5 10988
mp 638 10989 2876
intro 10990
mp 1860 10978 10991
intro 10992
intro 10993
gen 10994
gen 10995
gen 10996
mp 1867 10883 10997
intro 10998
spec 97 5 2876
mp 1839 2876 11000
spec 97 1 2876
mp 97 2876 11002
spec 1831 1 2876
spec 1830 51 11004
spec 10730 1 2876
mp 638 11006 2876
mp 634 11007 2876
mp 441 11005 11008
intro 11009
intro 11010
gen 11011
mp 1842 11003 11012
intro 11013
mp 1845 11001 11014
intro 11015
intro 11016
gen 11017
gen 11018
mp 1851 10999 11019
intro 11020
subst 801 5 1 2876 9825
intro 11022
gen 11023
gen 11024
mp 1832 11021 11025
intro 11026
* 127 392
= 59 11028
imp 11029 89
all 11030
imp 11031 89
= 59 1217
imp 11033 89
all 11034
imp 11035 89
* 142 479
= 59 11037
imp 11038 89
all 11039
imp 11040 89
= 59 10565
imp 11042 89
all 11043
imp 11044 89
imp 11045 634
imp 11041 11046
all 11047
imp 11048 89
imp 11036 11049
imp 11050 89
imp 11051 89
imp 11032 11052
imp 11053 89
imp 11054 89
all 11055
* 255 531
= 59 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 1499
all 11062
imp 11063 89
imp 634 11064
imp 11065 89
imp 11066 89
imp 11041 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
spec 1769 4254 2876
spec 11072 1937 11073
= 70 10828
imp 11075 89
all 11076
imp 11077 89
= 793 1217
imp 11079 89
all 11080
imp 11081 89
= 793 11028
imp 11083 89
all 11084
imp 11085 89
mp 11051 2876 2876
intro 11087
intro 11088
mp 11053 2876 11089
intro 11090
dne 11091
mp 11048 2876 2876
intro 11093
intro 11094
mp 11050 11092 11095
intro 11096
dne 11097
spec 11047 17 11098
= 1807 1807
spec 11084 255 2876
refl 1807
law 11102
mp 11100 11101 11103
intro 11104
mp 11086 11099 11105
= 1812 1812
spec 11080 142 2876
refl 1812
law 11109
mp 11107 11108 11110
intro 11111
mp 11082 11106 11112
* 142 255
= 793 11114
imp 11115 89
all 11116
imp 11117 89
= 70 11114
imp 11119 89
all 11120
imp 11121 89
imp 801 1954
imp 1607 11123
imp 704 2131
imp 2233 11125
all 11126
spec 805 17 2876
spec 11127 5 11128
spec 11124 10828 11129
= 793 10565
imp 11131 89
all 11132
imp 11133 89
= 793 11037
imp 11135 89
all 11136
imp 11137 89
* 255 479
= 59 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 638
imp 11061 11144
= 70 10565
imp 11146 89
all 11147
imp 11148 89
all 11145
imp 11150 89
imp 11149 11151
= 70 11037
imp 11153 89
all 11154
imp 11155 89
imp 11152 89
imp 11157 89
imp 11156 11158
mp 11157 2876 2876
intro 11160
intro 11161
mp 11159 2876 11162
intro 11163
dne 11164
mp 11150 2876 2876
intro 11166
intro 11167
mp 11152 11165 11168
intro 11169
dne 11170
spec 11145 17 11171
mp 11138 11172 2876
mp 11134 11173 2876
mp 797 11130 11174
* 255 392
= 59 11176
imp 11177 89
all 11178
imp 11179 89
* 3760 1
= 11181 1547
imp 11182 89
all 11183
imp 11184 89
imp 704 11185
* 3773 1
= 11187 4445
imp 11188 89
all 11189
imp 11190 89
imp 704 11191
all 11192
spec 1778 127 2876
spec 11193 1 11194
spec 11186 142 11195
imp 3113 1797
imp 3308 11197
all 11198
imp 11199 89
imp 3219 11200
= 1549 479
imp 11202 89
all 11203
imp 11204 89
imp 11201 89
imp 11206 89
imp 11205 11207
mp 11206 2876 2876
intro 11209
intro 11210
mp 11208 2876 11211
intro 11212
dne 11213
mp 11199 2876 2876
intro 11215
intro 11216
mp 11201 11214 11217
intro 11218
dne 11219
spec 11198 1 11220
* 1580 1
= 11222 11037
imp 11223 89
all 11224
imp 11225 89
imp 11185 704
imp 2384 11227
imp 11191 704
imp 2732 11229
all 11230
spec 1784 127 2876
spec 11231 1 11232
spec 11228 392 11233
mp 2229 11234 2876
mp 11156 2876 2876
intro 11236
intro 11237
mp 11159 2876 11238
intro 11239
dne 11240
subst 11061 5 793 5549 11241
mp 11226 11235 11242
mp 3113 11221 11243
= 11222 10565
imp 11245 89
all 11246
imp 11247 89
spec 11228 255 11233
mp 2229 11249 2876
mp 11149 2876 2876
intro 11251
intro 11252
mp 11152 11165 11253
intro 11254
dne 11255
subst 11143 5 793 5549 11256
mp 11248 11250 11257
mp 1797 11244 11258
mp 917 11196 11259
subst 11180 793 5 2876 11260
mp 11122 11175 11261
mp 11118 2876 11262
intro 11263
gen 11264
mp 800 11113 11265
intro 11266
dne 11267
mp 11078 2876 11268
intro 11269
gen 11270
mp 11056 11074 11271
intro 11272
dne 11273
mp 1821 2876 11274
intro 11275
subst 9174 5989 0 9173 9176
spec 102 1 2876
subst 704 0 5989 11277 11278
mp 1821 2876 11279
intro 11280
mp 748 11276 11281
intro 11282
dne 11283
intro 11284
intro 11285
intro 11286
gen 11287
gen 11288
gen 11289
gen 11290
gen 11291
mp 1829 11027 11292
intro 11293
spec 795 1 2876
= 142 208
imp 11296 89
all 11297
spec 213 127 2876
mp 2229 11299 2876
= 163 17
* 163 208
= 11302 235
* 161 208
* 127 208
= 11304 11305
= 161 127
imp 11306 11307
* 1291 208
= 11309 236
= 1291 5
imp 11310 11311
all 11312
spec 244 163 2876
spec 11313 17 11314
spec 11308 1 11315
= 9161 793
* 161 255
= 11318 1
* 1676 5
* 4133 17
= 11321 1
= 1549 4101
spec 66 142 2876
spec 11323 17 11324
subst 11322 161 1812 11325 2876
* 5 10828
= 1 11321
* 10828 5
* 11114 17
= 11330 1
* 127 4254
* 142 1807
= 11333 1
* 1937 142
* 1812 1
* 17 1582
= 11336 11337
* 163 1
* 127 59
= 11339 11340
all 11341
spec 86 5 2876
spec 11342 127 11343
spec 11338 142 11344
* 163 142
= 11318 4101
refl 11346
law 11348
subst 11347 163 1937 6349 11349
= 1 11318
* 142 70
= 9161 11352
* 1547 1
* 255 59
= 11354 11355
all 11356
spec 86 127 2876
spec 11357 5 11358
spec 11353 142 11359
subst 11351 11346 11332 11360 11349
subst 11334 11346 11335 11350 11361
subst 11334 11335 11327 11345 11362
* 127 1580
* 142 3760
= 11365 1582
spec 11323 5 11324
refl 11364
law 11368
subst 11366 1580 4254 11367 11369
* 11114 1
* 142 1549
= 11371 11372
spec 11357 142 11358
spec 11373 5 11374
subst 11331 11364 11332 11370 11375
subst 11331 11332 11327 11363 11376
= 11321 2221
spec 11323 127 11324
refl 11320
law 11380
subst 11378 1676 10828 11379 11381
subst 11322 11329 11327 11377 11382
subst 11328 11320 11327 11383 11381
subst 11319 11335 11327 11345 11350
subst 11319 11327 11320 11384 11385
subst 11319 11320 1812 11326 11386
subst 11317 142 208 2876 11387
mp 11303 11316 11388
mp 11301 2876 11389
intro 11390
gen 11391
mp 11298 11300 11392
intro 11393
dne 11394
mp 701 11295 11395
intro 11396
mp 797 2876 11397
intro 11398
gen 11399
mp 1774 2876 11400
intro 11401
dne 11402
intro 11403
intro 11404
gen 11405
gen 11406
gen 11407
mp 1785 11294 11408
intro 11409
* 1676 1
= 11411 161
imp 11412 89
all 11413
imp 11414 89
spec 11413 1 2876
= 11320 1
* 127 70
* 142 163
= 11419 1582
refl 11418
law 11421
subst 11420 70 5 2876 11422
* 1 1817
= 1 11419
= 11419 1
* 127 2221
* 142 1937
= 11428 1
* 1 898
* 5 1676
= 11431 59
refl 11430
law 11433
subst 11432 898 1817 4178 11434
* 578 17
* 4254 1
* 5 1582
= 11437 11438
spec 85 127 6013
spec 11439 17 11440
* 793 17
* 1580 127
= 11443 578
spec 4176 1 4177
refl 11442
law 11446
subst 11444 793 578 11445 11447
= 1 11443
* 142 59
= 11222 11450
spec 11357 1 11358
spec 11451 17 11452
subst 11449 11442 11427 11453 11447
subst 11429 11442 11436 11448 11454
subst 11429 11436 11430 11441 11455
subst 11429 11430 11424 11435 11456
subst 11420 70 2221 10968 11422
subst 11426 11427 11424 11457 11458
subst 11425 11418 11424 11459 11422
* 1817 1
= 11329 1
* 17 578
= 11332 1
* 2221 127
* 1937 1
* 5 793
= 11466 11467
spec 85 17 6013
spec 11468 127 11469
* 70 127
= 11346 4078
refl 11471
law 11473
subst 11472 70 2221 10968 11474
= 1 11346
all 11451
spec 86 17 2876
spec 11477 1 11478
spec 11341 127 11479
subst 11476 11471 11463 11480 11474
subst 11464 11471 11465 11475 11481
subst 11464 11465 11424 11470 11482
* 17 793
= 11364 793
refl 11484
law 11486
subst 11485 793 578 11445 11487
* 10828 1
* 127 1582
= 11489 11490
spec 11477 127 11478
spec 11491 1 11492
subst 11462 11484 11463 11488 11493
subst 11462 11463 11424 11483 11494
= 11320 64
refl 1771
law 11497
subst 11496 898 1817 4178 11498
subst 11417 11461 11424 11495 11499
subst 11417 11424 11418 11460 11500
subst 11417 11418 163 11423 11501
mp 1772 11416 11502
intro 11503
mp 11415 2876 11504
intro 11505
gen 11506
mp 703 2876 11507
intro 11508
dne 11509
intro 11510
gen 11511
gen 11512
gen 11513
mp 1779 11410 11514
intro 11515
imp 917 1499
all 11517
imp 11518 89
imp 634 11519
imp 11520 89
imp 11521 89
imp 659 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 3745 11527
imp 8203 1764
all 11529
spec 1767 5 2876
spec 11530 5 11531
spec 11528 1 11532
mp 3919 11533 3965
gen 11534
gen 11535
mp 1770 11516 11536
intro 11537
= 25 276
imp 11539 89
all 11540
imp 11541 89
imp 11542 1764
all 11543
all 11544
imp 1767 11545
all 11546
= 25 0
imp 11548 89
all 11549
imp 11550 89
imp 11551 1764
all 11552
all 11553
ind 1767
imp 638 1436
all 11556
imp 11557 89
imp 92 11558
imp 11559 89
imp 11560 89
imp 634 11561
imp 11562 89
spec 1762 1 2876
imp 638 638
imp 634 11565
all 11566
imp 11567 89
imp 9814 11568
imp 11569 89
imp 11570 89
imp 704 11571
imp 11572 89
spec 1434 5 2876
mp 11551 11574 2876
subst 1480 5 0 11575 4688
spec 1444 1 2876
subst 11573 0 5 11576 11577
mp 11563 11564 11578
intro 11579
intro 11580
gen 11581
gen 11582
mp 11554 11555 11583
imp 1460 706
= 1463 17
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 964 11590
imp 11591 89
imp 1019 11592
imp 11593 89
imp 11585 11594
imp 11595 89
imp 11596 89
all 11597
spec 1497 1 2876
spec 1496 5 11599
imp 1755 89
all 11601
imp 11602 89
imp 1633 89
all 11604
= 25 255
imp 11606 89
all 11607
imp 11608 89
imp 11609 1764
= 25 392
imp 11611 89
all 11612
imp 11613 89
imp 11614 1764
all 11615
spec 11616 1 2876
spec 11610 17 11617
= 7 253
imp 11619 89
all 11620
imp 11621 89
spec 621 1 2876
spec 620 127 11623
= 128 253
imp 11625 89
all 11626
imp 11627 89
imp 1081 201
imp 1735 11629
spec 5199 17 5200
spec 11630 276 11631
mp 11593 2876 2876
intro 11633
intro 11634
mp 11595 2876 11635
intro 11636
dne 11637
mp 1019 11638 4486
mp 964 2876 2876
intro 11640
intro 11641
mp 11591 11639 11642
intro 11643
dne 11644
mp 964 11632 11645
mp 11628 11646 2876
mp 11622 11624 11647
mp 913 11618 11648
imp 1797 1617
all 11650
imp 11651 89
imp 659 11652
imp 11653 89
imp 11654 89
imp 917 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
spec 11658 1 2876
= 17 127
imp 2340 11662
+ 1549 127
= 11664 142
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 1675 11669
imp 11670 89
imp 3929 11671
imp 11672 89
imp 11663 11673
imp 11674 89
imp 1797 634
imp 659 11676
all 11677
imp 11678 89
imp 917 11679
imp 11680 89
imp 11681 89
imp 638 11682
imp 11683 89
imp 11684 11657
imp 11675 11685
imp 2723 6989
+ 2385 17
= 11688 255
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 1128 11693
imp 11694 89
imp 9948 11695
imp 11696 89
imp 11687 11697
imp 11698 89
imp 3113 634
imp 638 11700
all 11701
imp 11702 89
imp 1797 11703
imp 11704 89
imp 11705 89
imp 634 11706
imp 11707 89
imp 3113 11676
all 11709
imp 11710 89
imp 917 11711
imp 11712 89
imp 11713 89
imp 1797 11714
imp 11715 89
imp 11708 11716
imp 11699 11717
all 11718
imp 3245 1730
= 445 479
imp 11721 89
all 11722
imp 11723 89
+ 5390 17
= 11725 127
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 530 11730
imp 11731 89
imp 11724 11732
imp 11733 89
imp 11720 11734
imp 11735 89
imp 3308 634
imp 638 11737
all 11738
imp 11739 89
imp 3113 11740
imp 11741 89
imp 11742 89
imp 634 11743
imp 11744 89
imp 3308 1508
all 11746
imp 11747 89
imp 638 11748
imp 11749 89
imp 11750 89
imp 3113 11751
imp 11752 89
imp 11745 11753
imp 11736 11754
all 11755
all 11756
spec 1760 127 2876
spec 11757 17 11758
spec 11719 5 11759
spec 11686 1 11760
mp 1747 11761 2876
mp 1633 11762 2876
mp 1755 11661 11763
intro 11764
mp 11660 2876 11765
intro 11766
gen 11767
mp 11605 11649 11768
intro 11769
dne 11770
mp 11603 2876 11771
intro 11772
gen 11773
mp 11598 11600 11774
intro 11775
dne 11776
mp 1764 2876 11777
intro 11778
subst 11573 0 5 4725 11577
mp 11563 11564 11780
intro 11781
mp 1764 2876 11782
intro 11783
mp 748 11779 11784
intro 11785
dne 11786
intro 11787
gen 11788
gen 11789
intro 11790
gen 11791
mp 11547 11584 11792
mp 1768 11538 11793
intro 11794
imp 917 11676
all 11796
imp 11797 89
imp 917 11798
imp 11799 89
imp 11800 89
imp 659 11801
imp 11802 89
imp 11803 11657
imp 1797 1499
all 11805
imp 11806 89
imp 634 11807
imp 11808 89
imp 11809 89
imp 917 11810
imp 11811 89
imp 638 11676
all 11813
imp 11814 89
imp 917 11815
imp 11816 89
imp 11817 89
imp 634 11818
imp 11819 89
imp 11812 11820
all 11821
spec 1519 17 2876
spec 11822 127 11823
spec 11804 1 11824
+ 142 1549
= 1558 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
+ 142 4445
+ 255 2385
= 11834 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11684 11803
imp 11842 11843
+ 255 6017
+ 127 5390
= 11845 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 917 11700
all 11854
imp 11855 89
imp 1797 11856
imp 11857 89
imp 11858 89
imp 659 11859
imp 11860 89
imp 11861 11708
imp 11853 11862
all 11863
+ 142 6028
+ 127 5636
= 11865 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 659 11737
all 11874
imp 11875 89
imp 3113 11876
imp 11877 89
imp 11878 89
imp 638 11879
imp 11880 89
imp 11881 11745
imp 11873 11882
all 11883
all 11884
spec 1638 127 2876
spec 11885 5 11886
spec 11864 17 11887
spec 11844 1 11888
imp 2340 1461
+ 1549 5
= 11891 142
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 1685 11896
imp 11897 89
imp 3929 11898
imp 11899 89
imp 11890 11900
imp 11901 89
+ 17 4445
= 11903 11835
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11902 11910
imp 747 2553
= 1482 255
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 249 11917
imp 11918 89
imp 852 11919
imp 11920 89
imp 11912 11921
imp 11922 89
+ 392 793
= 1535 11924
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11923 11931
all 11932
spec 1727 17 2876
spec 11933 127 11934
spec 11911 5 11935
mp 1747 11936 2876
mp 11833 11889 11937
mp 1633 11938 2876
mp 1625 11825 11939
intro 11940
intro 11941
gen 11942
gen 11943
gen 11944
gen 11945
mp 1761 11795 11946
intro 11947
imp 1460 206
+ 163 1
= 11950 142
imp 11951 89
imp 1644 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 1019 11957
imp 11958 89
imp 11949 11959
imp 11960 89
imp 11961 89
all 11962
= 1446 255
imp 11964 89
imp 964 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 852 11970
imp 11971 89
imp 1662 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
spec 1670 17 2876
spec 11977 5 11978
+ 255 1582
= 1581 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
spec 11985 1 2876
+ 5 70
+ 127 4005
= 11989 11990
spec 1719 0 2876
= 1535 1
+ 163 17
= 11994 1
+ 142 4018
= 1 11996
= 11996 1
= 11996 143
mul0 17
law 12000
refl 11990
law 12002
subst 11999 4005 0 12001 12003
subst 11998 4232 127 6526 12004
subst 11997 11990 127 12005 12003
imp 1460 7792
+ 793 17
= 12008 142
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 1184 12013
imp 12014 89
imp 1019 12015
imp 12016 89
imp 12007 12017
imp 12018 89
= 162 255
imp 12020 89
imp 1685 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 909 12026
imp 12027 89
imp 2520 12028
imp 12029 89
imp 1729 2553
+ 1582 5
= 12032 255
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 1644 12037
imp 12038 89
imp 909 12039
imp 12040 89
imp 12031 12041
imp 12042 89
imp 12043 11951
imp 12030 12044
= 3761 392
imp 12046 89
imp 3223 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 3929 12052
imp 12053 89
imp 2403 12054
imp 12055 89
imp 2340 3237
= 11891 392
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 1685 12062
imp 12063 89
imp 3929 12064
imp 12065 89
imp 12057 12066
imp 12067 89
imp 12068 1687
imp 12056 12069
all 12070
= 1645 479
imp 12072 89
imp 1644 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 1019 12078
imp 12079 89
imp 1640 12080
imp 12081 89
imp 1460 3382
= 1463 479
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
imp 964 12088
imp 12089 89
imp 1019 12090
imp 12091 89
imp 12083 12092
imp 12093 89
= 1446 392
imp 12094 12095
imp 12082 12096
all 12097
all 12098
spec 1715 127 2876
spec 12099 17 12100
spec 12071 1 12101
spec 12045 5 12102
mp 11961 12103 2876
mp 12019 12104 2876
subst 11995 127 11990 12006 12105
+ 2221 5
= 1 11994
= 11994 42
refl 1482
law 12110
subst 12109 70 2221 10968 12111
subst 12108 1482 12107 12112 12111
+ 5 2221
spec 4926 2221 4927
= 1535 25
refl 11989
law 12117
subst 12116 70 2221 10968 12118
subst 11993 12114 12107 12115 12119
subst 11993 12107 1482 12113 12120
subst 11993 1482 11990 12106 12121
mp 11991 11992 12122
intro 12123
mp 1721 11988 12124
intro 12125
mp 11987 2876 12126
intro 12127
gen 12128
mp 11963 11979 12129
intro 12130
dne 12131
intro 12132
gen 12133
gen 12134
gen 12135
mp 1728 11948 12136
intro 12137
= 3658 255
imp 12139 89
imp 1685 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 909 12145
imp 12146 89
imp 2193 12147
imp 12148 89
imp 12043 1649
imp 12149 12150
imp 909 12151
imp 12068 1690
imp 12056 12153
imp 3929 12154
all 12155
imp 12095 89
imp 964 12157
imp 12158 89
imp 12094 12159
imp 12082 12160
imp 1019 12161
all 12162
all 12163
spec 1709 127 2876
spec 12164 17 12165
spec 12156 5 12166
spec 12152 1 12167
mp 1019 12168 4486
mp 1656 12169 2876
mp 1474 12170 2876
mp 1447 2876 2876
intro 12172
intro 12173
mp 1449 12171 12174
intro 12175
dne 12176
mp 1447 2876 12177
intro 12178
= 984 1
mp 1462 2876 2876
intro 12181
intro 12182
mp 1473 2876 12183
intro 12184
dne 12185
mp 1460 12186 2876
spec 3 1 2876
= 984 13
* 0 5
spec 49 5 2876
= 898 2221
subst 12192 17 0 2876 3797
subst 3792 12190 0 12191 12193
refl 1446
law 12195
subst 12189 69 0 12194 12196
subst 12180 2 1 12188 12197
subst 12180 1 127 12187 12198
mp 1447 2876 12199
intro 12200
mp 1780 12179 12201
intro 12202
dne 12203
intro 12204
intro 12205
gen 12206
gen 12207
gen 12208
gen 12209
mp 1716 12138 12210
intro 12211
mp 1653 2876 2876
intro 12213
intro 12214
mp 1655 2876 12215
intro 12216
dne 12217
mp 1019 12218 2876
= 984 142
imp 12220 89
imp 1735 12221
imp 12222 89
= 1736 255
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 1735 12228
imp 12229 89
imp 1675 12225
imp 12231 89
= 4317 392
imp 12233 89
imp 3223 12234
imp 12235 89
imp 1730 89
imp 3705 12237
+ 1676 5
= 12239 255
imp 12240 89
imp 1033 12241
imp 12242 89
= 416 392
imp 12244 89
all 12245
imp 12246 89
+ 4133 17
= 12248 392
imp 12249 89
imp 12247 12250
imp 12251 89
+ 1547 1
= 12253 392
imp 12254 89
imp 3223 12255
imp 12256 89
imp 7958 1693
imp 12258 89
imp 12257 12259
imp 12252 12260
= 254 479
imp 12262 89
all 12263
imp 12264 89
+ 4275 127
= 12266 479
imp 12267 89
imp 12265 12268
imp 12269 89
+ 4445 1
= 12271 479
imp 12272 89
imp 3304 12273
imp 12274 89
= 255 5
imp 3705 89
imp 12276 12277
imp 12278 89
imp 12275 12279
imp 12270 12280
all 12281
= 416 531
imp 12283 89
all 12284
imp 12285 89
= 4348 531
imp 12287 89
imp 12286 12288
imp 12289 89
= 7 531
imp 12291 89
all 12292
imp 12293 89
+ 6017 1
= 12295 531
imp 12296 89
imp 12294 12297
imp 12298 89
= 392 5
imp 12300 1693
imp 12301 89
imp 12299 12302
imp 12290 12303
all 12304
all 12305
= 416 1167
imp 12307 89
all 12308
imp 12309 89
* 531 127
+ 12311 17
= 12312 1167
imp 12313 89
imp 12310 12314
imp 12315 89
= 7 1167
imp 12317 89
all 12318
imp 12319 89
+ 6028 1
= 12321 1167
imp 12322 89
imp 12320 12323
imp 12324 89
imp 12325 1695
imp 12316 12326
all 12327
all 12328
all 12329
= 1677 2094
imp 12331 89
imp 1675 12332
imp 12333 89
= 1686 2094
imp 12335 89
imp 1685 12336
imp 12337 89
imp 12338 1695
imp 12334 12339
all 12340
all 12341
all 12342
all 12343
spec 1702 255 2876
spec 12344 142 12345
spec 12330 127 12346
spec 12306 5 12347
spec 12282 1 12348
spec 12261 17 12349
mp 12243 12350 2876
mp 12232 12351 2876
mp 1730 2876 2876
intro 12353
intro 12354
mp 12238 12352 12355
intro 12356
dne 12357
subst 12236 5 17 12358 2876
intro 12359
mp 1675 2876 2876
mp 12224 12361 2876
intro 12362
mp 12232 12360 12363
mp 1681 2876 12364
intro 12365
gen 12366
mp 12226 2876 12367
intro 12368
dne 12369
intro 12370
mp 12227 2876 2876
intro 12372
intro 12373
mp 12229 2876 12374
intro 12375
dne 12376
mp 12227 12371 12377
intro 12378
mp 1735 2876 2876
intro 12380
intro 12381
mp 12229 2876 12382
intro 12383
dne 12384
mp 1735 12379 12385
intro 12386
imp 1729 6989
imp 909 12230
imp 12389 89
imp 12388 12390
mp 12389 2876 2876
intro 12392
intro 12393
mp 12391 2876 12394
intro 12395
dne 12396
mp 909 12397 2876
mp 12230 12387 12398
intro 12399
mp 1646 2876 2876
intro 12401
intro 12402
mp 1648 2876 12403
intro 12404
dne 12405
mp 1646 12400 12406
intro 12407
mp 1644 2876 2876
intro 12409
intro 12410
mp 1648 2876 12411
intro 12412
dne 12413
mp 1644 12408 12414
intro 12415
mp 1649 12416 2876
mp 12223 2876 12417
intro 12418
gen 12419
mp 1651 12219 12420
intro 12421
dne 12422
intro 12423
intro 12424
intro 12425
gen 12426
gen 12427
gen 12428
gen 12429
mp 1710 12212 12430
intro 12431
= 255 208
imp 12433 89
all 12434
spec 887 142 2876
= 445 276
imp 12437 89
all 12438
imp 12439 89
= 445 253
imp 12441 89
all 12442
imp 12443 89
= 254 5
imp 12445 89
all 12446
imp 12447 89
imp 12448 756
imp 12444 12449
spec 3957 183 3958
spec 12450 142 12451
imp 112 449
spec 190 0 2876
spec 12453 17 12454
mp 4479 12455 4481
mp 12440 12452 12456
intro 12361
intro 12458
mp 1680 2876 12459
intro 12460
dne 12461
mp 1675 12457 12462
mp 3929 12436 12463
= 142 17
imp 1691 89
imp 12465 12466
imp 12467 89
= 254 6
imp 12469 89
all 12470
imp 12471 89
* 208 142
+ 12473 127
= 12474 392
imp 12475 89
imp 12472 12476
imp 12477 89
* 208 17
+ 12479 5
= 12480 392
imp 12481 89
imp 188 12482
imp 12483 89
imp 2969 6050
imp 4383 12485
spec 229 142 2876
spec 12486 17 12487
= 416 183
imp 12489 89
all 12490
imp 12491 89
* 6 127
+ 12493 17
= 12494 479
+ 58 142
= 12496 479
imp 12497 913
imp 12495 12498
imp 12492 12499
= 254 276
imp 12501 89
all 12502
imp 12503 89
* 183 5
+ 12505 127
= 12506 531
* 183 1
+ 12508 255
= 12509 531
imp 12510 219
imp 12507 12511
imp 12504 12512
all 12513
= 2009 253
imp 12515 89
all 12516
imp 12517 89
+ 1981 142
= 12519 1167
= 282 1167
imp 12521 219
imp 12520 12522
imp 12518 12523
all 12524
all 12525
= 262 2094
= 265 2094
imp 12528 219
imp 12527 12529
imp 260 12530
all 12531
all 12532
all 12533
= 262 2342
= 265 2342
imp 12536 219
imp 12535 12537
imp 260 12538
all 12539
all 12540
all 12541
all 12542
spec 274 392 2876
spec 12543 1 12544
spec 12534 5 12545
spec 12526 127 12546
spec 12514 17 12547
spec 12500 142 12548
mp 188 12549 2876
mp 12481 12550 2876
mp 12475 12551 2876
mp 8223 12488 12552
= 2009 183
imp 12554 89
all 12555
imp 12556 89
* 6 255
+ 12558 142
= 12559 479
+ 58 17
= 12561 479
imp 12562 2969
imp 12560 12563
imp 12557 12564
= 2891 276
imp 12566 89
all 12567
imp 12568 89
+ 12505 255
= 12570 531
+ 12508 127
= 12572 531
imp 12573 219
imp 12571 12574
imp 12569 12575
all 12576
= 2823 253
imp 12578 89
all 12579
imp 12580 89
+ 1981 392
= 12582 1167
imp 12583 12522
imp 12581 12584
all 12585
all 12586
spec 12534 127 12545
spec 12587 5 12588
spec 12577 142 12589
spec 12565 17 12590
mp 12472 12591 2876
mp 12475 12592 2876
mp 12481 12593 2876
mp 8439 12553 12594
mp 12465 2876 12595
+ 12473 5
= 12474 12597
= 4174 42
imp 12599 12465
+ 1 255
= 12601 13
imp 12602 12276
all 12603
spec 46 127 2876
spec 12604 5 12605
spec 12600 12473 12606
= 12559 1
= 479 1
= 12494 12561
subst 3237 142 17 12595 7207
refl 12480
law 12612
subst 12610 17 142 12611 12613
= 1 12494
subst 12615 12480 392 2876 12613
subst 12609 12480 12597 12614 12616
subst 12608 392 12597 12617 2876
mp 12598 12607 12618
mp 1691 12596 12619
intro 12620
intro 12621
mp 12481 2876 2876
intro 12623
intro 12624
mp 12483 2876 12625
intro 12626
dne 12627
mp 12481 12622 12628
intro 12629
mp 188 2876 2876
intro 12631
intro 12632
mp 12483 2876 12633
intro 12634
dne 12635
mp 188 12630 12636
intro 12637
+ 578 17
= 12639 479
imp 12640 89
imp 5196 12641
imp 12642 89
subst 12643 255 208 2876 2876
mp 12484 12638 12644
intro 12645
mp 12475 2876 2876
intro 12647
intro 12648
mp 12477 2876 12649
intro 12650
dne 12651
mp 12475 12646 12652
intro 12653
mp 12472 2876 2876
intro 12655
intro 12656
mp 12477 2876 12657
intro 12658
dne 12659
mp 12472 12654 12660
intro 12661
= 2009 5
imp 12663 89
all 12664
imp 12665 89
+ 4101 142
= 12667 479
imp 12668 89
imp 12666 12669
imp 12670 89
subst 12671 255 208 2876 2876
mp 12478 12662 12672
mp 12468 2876 12673
intro 12674
gen 12675
mp 12435 12464 12676
intro 12677
dne 12678
intro 12679
intro 12680
gen 12681
gen 12682
gen 12683
gen 12684
gen 12685
gen 12686
mp 1703 12432 12687
intro 12688
= 1446 142
imp 12690 89
imp 964 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 756 12699
spec 1458 5 2876
spec 12700 1 12701
mp 206 2876 3596
intro 12703
mp 3528 3534 12704
mp 756 12702 12705
imp 11963 89
imp 1729 206
imp 1690 89
all 12709
imp 12710 89
imp 909 12711
imp 12712 89
imp 12708 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
spec 12716 5 2876
imp 1649 12149
imp 1690 12056
all 12721
imp 12159 12082
all 12723
all 12724
spec 1660 127 2876
spec 12725 17 12726
spec 12722 5 12727
spec 12720 1 12728
mp 1450 12729 2876
mp 1656 12719 12730
intro 12731
mp 12718 2876 12732
intro 12733
gen 12734
mp 1452 2876 12735
intro 12736
dne 12737
mp 12707 2876 12738
intro 12739
gen 12740
mp 1455 12706 12741
intro 12742
dne 12743
mp 1669 2876 12744
intro 12745
+ 4043 1
= 12747 17
imp 12748 89
imp 249 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 756 12754
imp 12755 89
imp 5251 12756
imp 12757 89
spec 1667 0 2876
dne 7200
intro 12760
mp 12755 5286 12761
intro 12762
mp 12758 12759 12763
intro 12764
mp 1669 2876 12765
intro 12766
mp 207 12746 12767
intro 12768
dne 12769
gen 12770
gen 12771
mp 1671 12689 12772
intro 12773
spec 7195 17 7196
= 445 183
imp 12776 89
all 12777
imp 12778 89
imp 201 756
imp 12779 12780
spec 3957 208 3958
spec 12781 17 12782
spec 12453 1 12454
mp 112 12784 3533
mp 449 12783 12785
mp 1449 2876 11642
intro 12787
dne 12788
mp 964 12786 12789
mp 1019 12775 12790
mp 4474 12791 4879
intro 12792
dne 12793
intro 12794
mp 1640 2876 12795
spec 1650 1 2876
mp 1450 12797 2876
intro 12798
intro 12799
mp 1653 12796 12800
intro 12801
intro 12802
gen 12803
gen 12804
gen 12805
gen 12806
mp 1661 12774 12807
intro 12808
+ 127 69
+ 0 70
= 12810 12811
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
spec 1545 1 2876
spec 1544 5 12819
+ 142 69
= 12821 12811
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
+ 142 70
= 12810 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
+ 142 163
+ 255 793
= 12837 12838
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
+ 255 163
+ 17 793
= 12846 12847
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
= 12837 12847
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12854 12861
imp 12845 12862
+ 255 1580
= 12864 1592
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
= 12864 1583
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 1590 12878
imp 12871 12879
all 12880
spec 1578 1 2876
spec 1577 5 12882
spec 12881 17 12883
spec 12863 0 12884
+ 127 70
= 12821 12886
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
= 1535 12838
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12854 12900
spec 1602 1 2876
spec 1601 17 12902
spec 12901 5 12903
+ 255 4445
+ 17 2385
= 12905 12906
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 12913 12854
imp 6832 12914
+ 127 6017
+ 17 5390
= 12916 12917
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 1590
imp 10039 12925
all 12926
spec 1612 1 2876
spec 1611 127 12928
spec 12927 17 12929
spec 12915 5 12930
mp 1622 2876 2876
intro 12932
intro 12933
mp 1624 2876 12934
intro 12935
dne 12936
mp 659 2876 2876
intro 12938
intro 12939
mp 1621 12937 12940
intro 12941
dne 12942
mp 659 12931 12943
mp 1557 12944 2876
mp 12893 12904 12945
mp 12836 12885 12946
spec 1615 1 2876
spec 1614 17 12948
mp 1624 2876 6939
intro 12950
dne 12951
mp 638 12949 12952
mp 12828 12947 12953
mp 12818 12820 12954
mp 634 2876 12955
mp 659 2876 12943
imp 1797 638
imp 917 12958
all 12959
imp 12960 89
imp 6832 12961
imp 12962 89
imp 12963 89
imp 10982 12964
mp 12963 2876 2876
intro 12966
intro 12967
mp 12965 2876 12968
intro 12969
dne 12970
mp 12960 2876 2876
intro 12972
intro 12973
mp 12962 12971 12974
intro 12975
dne 12976
spec 12959 1 12977
+ 255 69
= 12979 12811
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
spec 1544 127 12819
= 12979 12829
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
+ 392 163
= 12995 12838
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
= 12995 12847
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 12854 13009
imp 13002 13010
+ 479 1580
= 13012 1592
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
= 13012 1583
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 1590 13026
imp 13019 13027
all 13028
spec 1577 127 12882
spec 13029 17 13030
spec 13011 0 13031
+ 255 70
= 12821 13033
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
spec 12901 127 12903
= 11845 12917
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 12854
imp 3109 13049
+ 127 6028
+ 17 5636
= 13051 13052
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13059 1590
imp 3327 13060
all 13061
spec 1611 142 12928
spec 13062 17 13063
spec 13050 127 13064
mp 917 13065 2876
+ 142 2385
= 12905 13067
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
+ 392 6017
= 13075 12917
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
+ 17 6017
+ 392 5390
= 13083 13084
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13082 13091
+ 17 6028
= 13093 11866
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13059 13100
all 13101
spec 1602 142 2876
spec 13102 127 13103
spec 13092 17 13104
mp 13074 13105 2876
mp 11842 13066 13106
mp 13040 13041 13107
mp 12994 13032 13108
mp 638 12949 2876
mp 12828 13109 13110
mp 12986 12987 13111
mp 659 12978 13112
mp 917 13113 2876
intro 13114
intro 13115
gen 13116
mp 1627 12957 13117
intro 13118
mp 1630 12956 13119
intro 13120
intro 13121
intro 13122
gen 13123
gen 13124
gen 13125
gen 13126
mp 1639 12809 13127
intro 13128
+ 0 1582
= 1581 13130
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
+ 17 4018
= 13138 1536
imp 13139 89
all 13140
imp 13141 89
spec 13135 0 2876
+ 5 4005
= 13144 12811
spec 13140 1 2876
= 13138 1
= 163 1
+ 0 163
= 1 13149
= 13149 1
+ 0 2221
spec 3 2221 2876
= 13149 2
refl 12811
law 13155
subst 13154 70 2221 10968 13156
subst 13151 13152 2221 13153 13157
subst 13150 12811 2221 13158 13156
subst 13148 2221 12811 13159 10968
subst 10967 70 5 2876 10970
subst 1692 70 12811 13160 13161
= 13138 25
refl 13144
law 13164
subst 13163 4005 0 12001 13165
subst 13147 4931 5 4935 13166
subst 13147 5 12811 13162 13167
mp 13145 13146 13168
intro 13169
mp 13142 13143 13170
intro 13171
mp 13137 2876 13172
intro 13173
gen 13174
mp 703 2876 13175
intro 13176
dne 13177
intro 13178
gen 13179
gen 13180
mp 1616 13129 13181
intro 13182
+ 127 2385
= 11834 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
+ 142 5390
= 11845 13192
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
+ 392 6028
+ 255 5636
= 13200 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
* 479 898
+ 255 13209
= 13210 13192
imp 13211 89
all 13212
imp 13213 89
spec 13206 69 2876
* 392 69
+ 142 13216
* 392 70
+ 127 13218
= 13217 13219
spec 13212 70 2876
= 13210 1
* 3773 5
+ 142 13223
* 479 127
* 13225 17
+ 255 13226
= 13227 1
+ 255 3773
= 13229 1
= 11834 1
+ 127 11187
* 13225 5
+ 142 13233
= 13234 1
* 17 392
* 1 13236
+ 13237 127
* 479 163
+ 142 13239
= 1 13240
= 13240 1
+ 127 13237
spec 4189 13237 4190
= 13240 143
= 13239 1
* 392 2221
* 479 1937
= 13248 1
* 1 3773
* 5 13225
= 13251 59
spec 6004 17 6005
refl 13250
law 13254
subst 13252 3773 13236 13253 13255
* 5886 17
spec 6012 17 6014
* 2385 17
* 6017 127
= 13260 578
refl 13259
law 13262
subst 13261 2385 5886 6020 13263
= 1 13260
spec 6027 17 6034
subst 13265 13259 13247 13266 13263
subst 13249 13259 13257 13264 13267
subst 13249 13257 13250 13258 13268
subst 13249 13250 13237 13256 13269
= 13239 5390
refl 13218
law 13272
subst 13271 70 2221 10968 13273
subst 13246 13247 13237 13270 13274
refl 13219
law 13276
subst 13245 13218 13237 13275 13277
subst 13242 13243 13238 13244 13278
subst 13241 13219 13238 13279 13277
= 13234 143
= 13233 1
* 13236 1
* 10654 5
= 13284 1
* 17 5886
* 127 480
= 13287 1
* 2221 392
spec 11468 392 11469
* 70 392
* 163 479
= 13292 6003
refl 13291
law 13294
subst 13293 70 2221 10968 13295
= 1 13292
spec 11341 392 11479
subst 13297 13291 13286 13298 13295
subst 13288 13291 13289 13296 13299
subst 13288 13289 13237 13290 13300
* 17 2385
* 127 6017
= 13303 793
refl 13302
law 13305
subst 13304 2385 5886 6020 13306
* 10654 1
* 127 5390
= 13308 13309
spec 11477 392 11478
spec 13310 1 13311
subst 13285 13302 13286 13307 13312
subst 13285 13286 13237 13301 13313
= 13233 64
refl 11187
law 13316
subst 13315 3773 13236 13253 13317
subst 13282 13283 13237 13314 13318
refl 13232
law 13320
subst 13281 11187 13237 13319 13321
subst 13235 13243 13238 13244 13322
subst 13235 13238 13219 13280 13323
+ 142 64
= 11834 13325
= 1 13225
refl 3773
law 13328
subst 13327 3773 255 2876 13329
refl 1550
law 13331
subst 13326 255 3773 13330 13332
subst 13231 13232 13219 13324 13333
subst 13230 1550 13219 13334 2876
+ 255 2221
= 13227 13336
refl 13224
law 13338
subst 13337 3773 255 2876 13339
subst 13228 1548 13219 13335 13340
* 5 13236
+ 13342 142
= 1 13227
+ 142 13342
= 2187 12601
spec 15 142 2876
spec 13346 13342 13347
= 13227 2187
= 13226 1
* 13236 5
* 10654 17
= 13352 1
* 17 393
* 127 9139
= 13355 1
* 5989 392
= 11461 11484
spec 11342 17 11343
spec 13358 392 13359
* 69 392
* 898 479
= 13362 6003
refl 13361
law 13364
subst 13363 69 5989 10858 13365
= 1 13362
= 1771 11418
spec 11477 5 11478
spec 13368 392 13369
subst 13367 13361 13354 13370 13365
subst 13356 13361 13357 13366 13371
subst 13356 13357 13342 13360 13372
* 17 4445
* 127 4458
= 13375 793
refl 13374
law 13377
subst 13376 4445 393 6006 13378
spec 13310 5 13311
subst 13353 13374 13354 13379 13380
subst 13353 13354 13342 13373 13381
= 13226 2221
refl 13223
law 13384
subst 13383 3773 13236 13253 13385
subst 13350 13351 13342 13382 13386
subst 13349 13223 13342 13387 13339
subst 13228 13345 13343 13348 13388
subst 13344 13224 13343 13389 13339
= 13210 2187
= 13209 1
* 392 5989
* 479 1817
= 13394 1
* 5 3773
* 17 13225
= 13397 70
refl 13396
law 13399
subst 13398 3773 13236 13253 13400
* 393 17
* 17 5390
= 9140 13403
spec 11342 392 11343
spec 13404 17 13405
* 4445 17
* 4458 127
= 13408 578
refl 13407
law 13410
subst 13409 4445 393 6006 13411
= 1 13408
* 4458 1
* 479 70
= 13414 13415
spec 6032 5 6033
spec 13416 17 13417
subst 13413 13407 13393 13418 13411
subst 13395 13407 13402 13412 13419
subst 13395 13402 13396 13406 13420
subst 13395 13396 13342 13401 13421
= 13209 5390
refl 13216
law 13424
subst 13423 69 5989 10858 13425
subst 13392 13393 13342 13422 13426
refl 13217
law 13428
subst 13391 13216 13342 13427 13429
subst 13222 13345 13343 13348 13430
subst 13222 13343 13224 13390 13431
subst 13222 13224 13219 13341 13432
mp 13220 13221 13433
intro 13434
mp 13214 13215 13435
intro 13436
mp 13208 2876 13437
intro 13438
gen 13439
mp 1553 2876 13440
intro 13441
dne 13442
mp 13199 2876 13443
intro 13444
gen 13445
mp 1556 2876 13446
intro 13447
dne 13448
mp 13191 2876 13449
intro 13450
gen 13451
mp 1606 2876 13452
intro 13453
dne 13454
intro 13455
intro 13456
gen 13457
gen 13458
gen 13459
gen 13460
mp 1613 13183 13461
intro 13462
spec 11840 1 2876
= 1583 1581
spec 11828 5 2876
+ 142 3760
= 1 13467
refl 1581
law 13469
subst 13468 1581 1583 2876 13470
mp 13465 13466 13471
intro 13472
mp 11830 13464 13473
intro 13474
mp 11842 2876 13475
intro 13476
gen 13477
mp 1586 2876 13478
intro 13479
dne 13480
mp 11833 2876 13481
intro 13482
gen 13483
mp 1589 2876 13484
intro 13485
dne 13486
intro 13487
gen 13488
gen 13489
gen 13490
mp 1603 13463 13491
intro 13492
= 12905 13184
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
= 13075 13192
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
+ 479 6028
= 13508 13201
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
* 1167 5
+ 531 13516
+ 392 5706
= 13517 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
* 531 148
+ 479 13526
= 13527 13201
imp 13528 89
all 13529
imp 13530 89
spec 13523 150 2876
* 479 150
+ 392 13533
* 479 25
+ 142 13535
= 13534 13536
spec 13529 25 2876
= 13527 1
+ 392 13225
+ 13540 6017
* 531 142
+ 479 13542
* 531 17
+ 13543 13544
= 13545 1
+ 255 4458
+ 13547 6017
+ 392 12311
+ 13549 13544
= 13550 1
+ 11845 4458
+ 392 13544
+ 13553 12311
= 13554 1
+ 13192 4458
+ 255 6028
+ 13557 12311
= 13558 1
+ 9139 142
+ 6003 13560
* 531 150
+ 255 13562
= 1 13563
= 13563 1
+ 6003 9139
+ 142 13566
+ 532 9153
+ 255 13568
= 13569 1
+ 142 9139
+ 6003 13571
+ 255 9153
+ 532 13573
+ 532 1
= 13574 13575
spec 13346 9139 13347
refl 13572
law 13578
subst 13576 13571 13560 13577 13579
+ 255 13575
+ 532 2187
= 13581 13582
+ 392 8
+ 5 2334
= 13584 13585
all 13586
spec 34 142 2876
spec 13587 6003 13588
spec 13583 9139 13589
subst 13570 13572 13561 13580 13590
= 13563 2187
= 13562 1
* 479 42
+ 5 127
* 531 13595
= 13596 1
+ 5390 4458
+ 6028 12311
= 13599 1
+ 6003 4458
+ 532 12311
= 13602 13575
* 1 531
= 5636 13604
spec 66 479 2876
spec 13605 17 13606
refl 13601
law 13608
subst 13603 4458 9139 13607 13609
+ 1 12311
= 13599 13611
spec 13605 1 13606
refl 13598
law 13614
subst 13612 5390 6003 13613 13615
subst 13600 13601 13566 13610 13616
* 531 8
+ 6028 5636
= 13618 13619
* 1167 8
+ 13516 5706
= 13621 13622
all 13623
spec 74 479 2876
spec 13624 1 13625
spec 13620 17 13626
subst 13597 13598 13566 13617 13627
= 13562 5636
spec 4224 1 4225
refl 13535
law 13631
subst 13629 25 42 13630 13632
subst 13593 13594 13566 13628 13633
refl 13536
law 13635
subst 13592 13535 13566 13634 13636
subst 13565 13567 13561 13591 13637
subst 13564 13536 13561 13638 13636
+ 6003 142
+ 13640 9139
+ 532 255
+ 13642 9153
= 13643 1
+ 13642 1
= 13645 13582
* 17 1167
+ 13647 5
+ 13648 1
+ 13647 8
= 13649 13650
all 13651
spec 23 6003 2876
spec 13652 142 13653
spec 13646 9139 13654
subst 13644 13572 13561 13580 13655
+ 13640 4458
+ 13642 12311
= 13658 13645
refl 13657
law 13660
subst 13659 4458 9139 13607 13661
= 13558 13611
= 13557 1
+ 142 6003
spec 13346 6003 13347
= 13557 2187
refl 13192
law 13668
subst 13667 5390 6003 13613 13669
subst 13664 13665 13640 13666 13670
refl 13556
law 13672
subst 13663 13192 13640 13671 13673
subst 13559 13657 13641 13662 13674
subst 13559 13641 13561 13656 13675
subst 13559 13561 13536 13639 13676
= 13554 13611
refl 13552
law 13679
subst 13678 11845 13192 2876 13680
subst 13555 13556 13536 13677 13681
+ 9139 255
+ 480 13683
= 1 13554
+ 480 255
+ 13686 9139
* 17 531
+ 13688 392
+ 13689 9153
= 13690 1
+ 255 9139
+ 480 13692
+ 392 9153
+ 13688 13694
+ 13688 1
= 13695 13696
+ 1 392
= 2334 13698
spec 15 255 2876
spec 13699 9139 13700
refl 13693
law 13702
subst 13697 13692 13683 13701 13703
+ 13689 1
+ 13688 2334
= 13705 13706
+ 5859 5
+ 13708 1
+ 5859 8
= 13709 13710
all 13711
spec 23 480 2876
spec 13712 255 13713
spec 13707 9139 13714
subst 13691 13693 13684 13704 13715
+ 13686 4458
+ 13689 12311
= 13718 13705
refl 13717
law 13720
subst 13719 4458 9139 13607 13721
= 13553 1
+ 255 480
spec 13699 480 13700
= 13553 2334
spec 13605 5 13606
refl 11845
law 13728
subst 13726 6017 480 13727 13729
subst 13723 13724 13686 13725 13730
subst 13678 11845 13686 13731 13680
subst 13555 13717 13687 13722 13732
subst 13555 13687 13684 13716 13733
subst 13685 13552 13684 13734 13680
+ 13683 480
+ 9153 392
+ 13737 13688
= 13738 1
+ 9139 13686
+ 9153 13696
+ 9153 1
+ 13688 13742
= 13741 13743
+ 9200 8
+ 9200 1
+ 5 13746
= 13745 13747
all 13748
spec 34 9139 2876
spec 13749 480 13750
spec 13744 255 13751
+ 9139 13724
+ 392 13688
+ 9153 13754
= 13755 13742
refl 13753
law 13757
subst 13756 13724 13686 13725 13758
+ 13737 1
+ 9153 2334
= 13760 13761
+ 9200 5
+ 13763 1
= 13764 13745
all 13765
spec 23 9139 2876
spec 13766 255 13767
spec 13762 480 13768
subst 13739 13753 13740 13759 13769
subst 13739 13740 13684 13752 13770
+ 13683 6017
+ 13737 13544
= 13773 13760
refl 13772
law 13775
subst 13774 6017 480 13727 13776
+ 1 13544
= 13550 13778
= 13549 1
= 13549 2334
refl 13547
law 13782
subst 13781 4458 9139 13607 13783
subst 13780 13692 13683 13701 13784
refl 13548
law 13786
subst 13779 13547 13683 13785 13787
subst 13551 13772 13736 13777 13788
subst 13551 13736 13684 13771 13789
subst 13551 13684 13552 13735 13790
subst 13551 13552 13536 13682 13791
= 13545 13778
refl 13541
law 13794
subst 13793 13540 13547 2876 13795
subst 13546 13548 13536 13792 13796
+ 10654 392
+ 480 13798
= 1 13545
+ 13798 480
* 142 531
+ 13802 479
+ 13803 13688
= 13804 1
+ 480 392
+ 10654 13806
+ 13802 13696
+ 13802 1
+ 13688 13809
= 13808 13810
* 255 1167
+ 13812 8
+ 13812 1
+ 5 13814
= 13813 13815
all 13816
spec 34 10654 2876
spec 13817 480 13818
spec 13811 392 13819
+ 392 480
+ 10654 13821
+ 479 13688
+ 13802 13823
= 13824 13809
+ 1 479
= 4453 13826
spec 15 392 2876
spec 13827 480 13828
refl 13822
law 13830
subst 13825 13821 13806 13829 13831
+ 13803 1
+ 13802 4453
= 13833 13834
+ 13812 5
+ 13836 1
= 13837 13813
all 13838
spec 23 10654 2876
spec 13839 392 13840
spec 13835 480 13841
subst 13805 13822 13807 13832 13842
subst 13805 13807 13799 13820 13843
+ 13798 6017
+ 13803 13544
= 13846 13833
refl 13845
law 13848
subst 13847 6017 480 13727 13849
= 13543 1
+ 392 10654
spec 13827 10654 13828
= 13543 4453
spec 13605 127 13606
refl 13540
law 13856
subst 13854 13225 10654 13855 13857
subst 13851 13852 13798 13853 13858
subst 13793 13540 13798 13859 13795
subst 13546 13845 13801 13850 13860
subst 13546 13801 13799 13844 13861
subst 13800 13541 13799 13862 13795
+ 480 10654
+ 392 13864
+ 13688 13802
+ 479 13866
= 13867 1
+ 480 13852
+ 479 13802
+ 13688 13870
= 13871 13696
refl 13869
law 13873
subst 13872 13852 13798 13853 13874
+ 479 13696
+ 13688 4453
= 13876 13877
+ 531 8
+ 5 5589
= 13879 13880
all 13881
spec 34 392 2876
spec 13882 480 13883
spec 13878 10654 13884
subst 13868 13869 13799 13875 13885
= 13527 4453
= 13526 1
* 479 13595
+ 17 142
* 531 13890
= 13891 1
+ 6017 13225
+ 13544 13542
= 13894 1
+ 480 13225
+ 13688 13542
= 13897 13696
refl 13896
law 13899
subst 13898 13225 10654 13855 13900
+ 1 13542
= 13894 13902
refl 13893
law 13904
subst 13903 6017 480 13727 13905
subst 13895 13896 13864 13901 13906
* 531 25
+ 13544 5636
= 13908 13909
spec 13624 5 13625
spec 13910 127 13911
subst 13892 13893 13864 13907 13912
= 13526 5636
spec 4189 5 4190
refl 13533
law 13916
subst 13914 150 13595 13915 13917
subst 13888 13889 13864 13913 13918
refl 13534
law 13920
subst 13887 13533 13864 13919 13921
subst 13539 13865 13799 13886 13922
subst 13539 13799 13541 13863 13923
subst 13539 13541 13536 13797 13924
mp 13537 13538 13925
intro 13926
mp 13531 13532 13927
intro 13928
mp 13525 2876 13929
intro 13930
gen 13931
mp 13195 2876 13932
intro 13933
dne 13934
mp 13515 2876 13935
intro 13936
gen 13937
mp 13198 2876 13938
intro 13939
dne 13940
mp 13507 2876 13941
intro 13942
gen 13943
mp 1553 2876 13944
intro 13945
dne 13946
mp 13500 2876 13947
intro 13948
gen 13949
mp 1556 2876 13950
intro 13951
dne 13952
intro 13953
intro 13954
gen 13955
gen 13956
gen 13957
gen 13958
mp 1579 13493 13959
intro 13960
+ 127 161
= 1582 13962
imp 13963 89
all 13964
imp 13965 89
= 1582 161
imp 13967 89
all 13968
imp 13969 89
+ 142 5
= 1549 13971
imp 13972 89
all 13973
imp 13974 89
imp 13975 10391
imp 2131 13976
= 2385 18
imp 13978 89
all 13979
imp 13980 89
imp 13981 10409
imp 2428 13982
all 13983
spec 1533 127 2876
spec 13984 17 13985
spec 13977 163 13986
= 163 163
spec 13968 5 2876
refl 163
law 13990
mp 13988 13989 13991
intro 13992
mp 13970 13987 13993
= 793 1535
spec 13964 1 2876
= 1 13962
refl 1535
law 13998
subst 13997 1535 1536 2876 13999
+ 0 1580
= 1 14001
= 14001 1
+ 0 578
spec 3 578 2876
= 14001 2
refl 1536
law 14007
subst 14006 793 578 11445 14008
subst 14003 14004 578 14005 14009
subst 14002 1536 578 14010 14008
subst 5559 578 1536 14011 11445
subst 5559 1536 1535 14000 14012
mp 13995 13996 14013
intro 14014
mp 13966 13994 14015
mp 1607 2876 14016
intro 14017
gen 14018
mp 1539 2876 14019
intro 14020
dne 14021
mp 797 2876 14022
intro 14023
gen 14024
mp 1542 2876 14025
intro 14026
dne 14027
intro 14028
gen 14029
gen 14030
mp 1546 13961 14031
intro 14032
+ 5 17
= 793 14034
imp 14035 89
all 14036
imp 14037 89
= 1582 18
imp 14039 89
all 14040
imp 14041 89
imp 14042 1954
imp 9519 14043
= 1549 18
imp 14045 89
all 14046
imp 14047 89
imp 14048 2131
imp 2233 14049
all 14050
spec 1528 17 2876
spec 14051 1 14052
spec 14044 5 14053
mp 801 14054 2876
spec 4926 1 4927
subst 1954 8 13 14056 2876
mp 14038 14055 14057
intro 14058
intro 14059
gen 14060
gen 14061
gen 14062
mp 1534 14033 14063
intro 14064
+ 127 17
= 1582 14066
imp 14067 89
all 14068
+ 142 127
+ 14070 1
= 14071 142
imp 14072 89
all 14073
imp 14074 89
spec 102 142 2876
subst 2428 0 17 4879 14076
intro 14077
= 128 0
imp 14079 89
all 14080
imp 14081 89
spec 1434 17 2876
+ 127 142
+ 14084 1
+ 0 142
= 14085 14086
imp 14087 89
all 14088
imp 14089 89
+ 13971 1
+ 0 5
= 14091 14092
imp 14093 89
all 14094
imp 14095 89
= 143 0
imp 14097 89
all 14098
imp 14099 89
imp 14096 14100
+ 1001 1
= 14102 18
imp 14103 89
all 14104
imp 14105 89
imp 14106 3668
all 14107
spec 181 17 2876
spec 14108 0 14109
spec 14101 127 14110
= 14071 14086
imp 14112 89
all 14113
imp 14114 89
= 14085 14070
imp 14116 89
all 14117
imp 14118 89
+ 142 255
+ 14120 1
+ 255 142
= 14121 14122
imp 14123 89
all 14124
imp 14125 89
+ 14122 1
= 14127 5
imp 14128 89
all 14129
imp 14130 89
= 14121 5
imp 14132 89
all 14133
imp 14134 89
imp 14131 14135
imp 14126 14136
+ 0 127
+ 255 392
+ 14139 1
= 14140 17
imp 14141 89
all 14142
imp 14143 89
= 14140 5
imp 14145 89
all 14146
imp 14147 89
imp 123 14148
imp 14144 14149
all 14150
+ 17 127
spec 140 14152 2876
spec 14151 14066 14153
spec 14137 14138 14154
= 14152 14066
= 14084 1
imp 14157 14135
spec 125 14152 2876
spec 14158 14066 14159
= 1 14070
spec 4189 17 4190
refl 14066
law 14163
subst 14161 14066 14152 14162 14164
mp 14156 14160 14165
mp 14119 14155 14166
= 143 14086
imp 14168 89
all 14169
imp 14170 89
= 14127 255
imp 14172 89
all 14173
imp 14174 89
imp 3672 14131
imp 14175 14176
+ 392 255
+ 14178 1
= 14179 17
imp 14180 89
all 14181
imp 14182 89
= 14179 5
imp 14184 89
all 14185
imp 14186 89
imp 123 14187
imp 14183 14188
all 14189
spec 140 14066 2876
spec 14190 127 14191
spec 14177 14138 14192
mp 14075 14193 2876
= 127 14138
spec 4400 14138 4401
= 1 14086
spec 3 127 2876
refl 14138
law 14199
subst 14197 14138 127 14198 14200
mp 14195 14196 14201
mp 14171 14194 14202
mp 14115 14167 14203
mp 14090 14111 14204
mp 14082 14083 14205
mp 1460 14078 14206
intro 14207
= 12253 142
imp 14209 89
all 14210
imp 14211 89
= 14071 1547
imp 14213 89
all 14214
imp 14215 89
= 14127 3773
imp 14217 89
all 14218
imp 14219 89
= 3774 5
imp 14221 89
all 14222
imp 14223 89
imp 14224 14131
imp 14220 14225
spec 14190 1582 14191
spec 14226 127 14227
= 14066 1582
= 14070 1
imp 14230 14131
spec 125 14066 2876
spec 14231 1582 14232
= 1 1547
refl 1582
law 14235
subst 14234 1582 14066 2876 14236
mp 14229 14233 14237
mp 14216 14228 14238
= 3761 142
imp 14240 89
all 14241
imp 14242 89
= 12253 3760
imp 14244 89
all 14245
imp 14246 89
= 3774 5992
imp 14248 89
all 14249
imp 14250 89
+ 5992 1
= 14252 5
imp 14253 89
all 14254
imp 14255 89
imp 14256 14224
imp 14251 14257
+ 13225 1
= 14259 17
imp 14260 89
all 14261
imp 14262 89
= 14259 5
imp 14264 89
all 14265
imp 14266 89
imp 123 14267
imp 14263 14268
all 14269
spec 140 1582 2876
spec 14270 1580 14271
spec 14258 127 14272
= 4453 479
imp 14274 89
all 14275
imp 14276 89
= 4459 6017
imp 14278 89
all 14279
imp 14280 89
imp 123 14281
imp 14277 14282
all 14283
= 5589 127
imp 14285 89
all 14286
imp 14287 89
+ 13544 1
= 14289 163
imp 14290 89
all 14291
imp 14292 89
imp 123 14293
imp 14288 14294
all 14295
all 14296
spec 172 142 2876
spec 14297 142 14298
spec 14284 1 14299
spec 4451 5 14300
spec 107 142 2876
mp 3759 14301 14302
imp 876 872
spec 221 5 2876
spec 14304 1 14305
mp 215 14306 2876
mp 219 14303 14307
mp 14247 14273 14308
= 1580 127
= 3760 1
imp 14311 14256
spec 125 1580 2876
spec 14312 127 14313
mp 14310 14314 2876
mp 14243 14309 14315
mp 14212 14239 14316
mp 14075 14208 14317
mp 9880 2876 14318
intro 14319
= 2385 142
imp 14321 89
all 14322
imp 14323 89
spec 14322 1 2876
= 11826 14070
+ 1 4445
= 14327 4174
= 4445 142
imp 14328 14329
+ 1 4458
= 14331 13
= 4458 5
imp 14332 14333
all 14334
spec 46 1549 2876
spec 14335 127 14336
spec 14330 142 14337
= 12905 1
+ 3760 1549
+ 5992 4445
= 14341 1
* 255 25
* 392 150
= 14344 1
= 14344 2385
refl 14343
law 14347
subst 14346 25 5 2876 14348
subst 14345 1547 14070 2876 14349
= 1 14344
* 392 128
+ 5992 2385
= 14352 14353
* 479 8
+ 6017 5390
= 14355 14356
all 14357
spec 74 255 2876
spec 14358 17 14359
spec 14354 1 14360
subst 14351 14343 14340 14361 14348
subst 14342 14343 14070 14350 14362
= 12905 14327
= 1 5992
refl 3760
law 14366
subst 14365 3760 142 2876 14367
refl 11826
law 14369
subst 14364 142 3760 14368 14370
subst 14339 14340 14070 14363 14371
mp 14326 14338 14372
mp 9877 14325 14373
intro 14374
mp 14324 2876 14375
intro 14376
gen 14377
mp 122 2876 14378
intro 14379
dne 14380
mp 9880 2876 14381
intro 14382
mp 215 14320 14383
intro 14384
dne 14385
mp 9880 2876 14386
intro 14387
gen 14388
mp 14069 2876 14389
intro 14390
dne 14391
mp 9519 2876 14392
intro 14393
gen 14394
mp 796 2876 14395
intro 14396
dne 14397
intro 14398
intro 14399
gen 14400
gen 14401
gen 14402
mp 1529 14065 14403
intro 14404
mp 1504 2876 2876
intro 14406
intro 14407
mp 1506 2876 14408
intro 14409
dne 14410
mp 634 2876 2876
intro 14412
intro 14413
mp 1503 14411 14414
intro 14415
dne 14416
mp 634 2876 14417
mp 1506 2876 6939
intro 14419
dne 14420
mp 638 2876 14421
imp 659 638
imp 917 14423
all 14424
imp 14425 89
imp 2038 14426
imp 14427 89
imp 14428 89
imp 10982 14429
mp 14428 2876 2876
intro 14431
intro 14432
mp 14430 2876 14433
intro 14434
dne 14435
mp 14425 2876 2876
intro 14437
intro 14438
mp 14427 14436 14439
intro 14440
dne 14441
spec 14424 1 14442
mp 659 14443 2876
mp 638 14444 2876
intro 14445
intro 14446
gen 14447
mp 1510 14422 14448
intro 14449
mp 1513 14418 14450
intro 14451
intro 14452
gen 14453
gen 14454
gen 14455
mp 1520 14405 14456
intro 14457
imp 1474 89
all 14459
imp 14460 89
imp 12043 89
all 14462
imp 14463 89
spec 14462 1 2876
imp 1649 12043
imp 1690 12068
all 14467
imp 12159 12094
all 14469
all 14470
spec 1478 127 2876
spec 14471 17 14472
spec 14468 5 14473
spec 14466 1 14474
mp 1450 14475 2876
mp 1474 14465 14476
intro 14477
mp 14464 2876 14478
intro 14479
gen 14480
mp 1452 2876 14481
intro 14482
dne 14483
mp 14461 2876 14484
intro 14485
gen 14486
mp 1455 12706 14487
intro 14488
dne 14489
mp 1496 2876 14490
intro 14491
= 5 5
imp 206 14493
+ 59 17
= 14495 17
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
imp 201 14500
imp 14501 89
imp 756 14502
imp 14503 89
imp 14494 14504
imp 14505 89
spec 1494 5 2876
intro 4688
mp 14494 2876 14508
mp 14503 14509 12761
intro 14510
mp 14506 14507 14511
intro 14512
mp 1496 2876 14513
intro 14514
mp 207 14492 14515
intro 14516
dne 14517
gen 14518
gen 14519
mp 1498 14458 14520
intro 14521
mp 1462 2876 12795
mp 964 2876 12789
spec 1465 5 2876
mp 1449 2876 12174
intro 14526
dne 14527
mp 1447 14525 14528
intro 14529
mp 1467 14524 14530
intro 14531
intro 14532
mp 1471 14523 14533
intro 14534
intro 14535
gen 14536
gen 14537
gen 14538
gen 14539
mp 1479 14522 14540
intro 14541
spec 887 1 2876
mp 756 14543 2876
imp 11957 89
all 14545
imp 14546 89
imp 11970 89
all 14548
imp 14549 89
subst 1480 5 208 2876 4688
+ 12508 5
= 14552 142
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 5144 14557
imp 14558 89
imp 14559 89
all 14560
spec 461 1 2876
spec 460 17 14562
+ 1981 1
= 14564 255
imp 14565 89
imp 11622 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
= 7 256
imp 14575 89
all 14576
imp 14577 89
+ 261 1
= 14579 392
imp 14580 89
imp 14578 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
spec 14587 1 2876
imp 280 14554
imp 14591 89
spec 14569 5 2876
mp 280 2876 2876
mp 14553 14594 2876
intro 14595
mp 14592 14593 14596
intro 14597
mp 14571 14590 14598
intro 14599
mp 14589 2876 14600
intro 14601
gen 14602
mp 14555 2876 14603
intro 14604
dne 14605
intro 14606
mp 14556 2876 2876
intro 14608
intro 14609
mp 14558 2876 14610
intro 14611
dne 14612
mp 14556 14607 14613
intro 14614
mp 5144 2876 2876
intro 14616
intro 14617
mp 14558 2876 14618
intro 14619
dne 14620
mp 5144 14615 14621
intro 14622
mp 14559 14623 2876
mp 14574 2876 14624
intro 14625
gen 14626
mp 14561 14563 14627
intro 14628
dne 14629
subst 14550 208 5 14551 14630
mp 14547 2876 14631
intro 14632
gen 14633
mp 211 14544 14634
intro 14635
dne 14636
intro 14637
gen 14638
gen 14639
mp 1459 14542 14640
intro 14641
mp 102 2876 11278
spec 92 1 2876
mp 92 2876 14644
gen 5310
mp 1438 14645 14646
intro 14647
mp 1441 14643 14648
intro 14649
gen 14650
mp 1445 14642 14651
intro 14652
spec 228 0 9808
mp 1433 14654 2876
mp 112 14655 3533
intro 14656
gen 14657
mp 1435 14653 14658
intro 14659
spec 1423 1 2876
spec 1422 51 14661
mp 1428 14662 2876
mp 97 14663 11002
intro 14664
gen 14665
mp 1430 14660 14666
intro 14667
imp 207 136
imp 801 14669
spec 766 5 2876
spec 14670 1 14671
mp 704 14672 2876
mp 207 14673 2876
mp 123 6897 14674
spec 766 1 2876
spec 765 5 14676
mp 634 14677 2876
mp 748 14678 2876
mp 219 14675 14679
mp 119 2876 14680
intro 14681
subst 119 0 5 4725 2876
intro 14683
= 48 17
imp 14685 89
all 14686
imp 14687 89
spec 745 5 2876
subst 638 1 0 2876 2876
mp 14688 14689 14690
mp 747 14684 14691
subst 706 1 5 14692 4071
mp 119 2876 14693
intro 14694
mp 207 14682 14695
intro 14696
dne 14697
mp 119 2876 14698
intro 14699
subst 1692 0 1 5542 2876
intro 14701
spec 745 1 2876
subst 634 5 0 2876 2876
mp 744 14703 14704
mp 206 14702 14705
mp 119 2876 14706
intro 14707
mp 748 14700 14708
intro 14709
dne 14710
intro 14711
intro 14712
gen 14713
gen 14714
mp 1424 14668 14715
intro 14716
imp 1389 412
all 14718
all 14719
imp 14720 1408
imp 14721 89
imp 14722 89
imp 387 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
s 10828
+ 14732 1
= 14733 1394
imp 14734 89
all 14735
imp 14736 89
+ 1399 10828
= 17 14738
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 14737 14743
imp 14744 89
imp 14745 89
imp 14720 14746
imp 14747 89
imp 14748 89
imp 387 14749
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 440 14757
spec 1246 1 2876
spec 1245 0 14759
spec 14758 51 14760
spec 847 1 2876
mp 847 14761 14762
subst 14731 55 1 5304 14763
gen 14764
mp 1420 14717 14765
intro 14766
spec 9136 1 9137
= 2009 2141
imp 14769 89
all 14770
imp 14771 89
+ 2146 255
= 17 14773
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 14772 14778
imp 14779 89
imp 14780 89
imp 2361 14781
imp 14782 89
imp 14783 89
imp 387 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
s 5992
+ 14793 1
= 14794 2141
imp 14795 89
all 14796
imp 14797 89
+ 2146 5992
= 17 14799
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 14798 14804
imp 14805 89
imp 14806 89
imp 2361 14807
imp 14808 89
imp 14809 89
imp 387 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
s 6058
+ 14819 1
= 14820 7049
imp 14821 89
all 14822
imp 14823 89
+ 7054 6058
= 17 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 14824 14830
imp 14831 89
imp 14832 89
imp 7815 14833
imp 14834 89
imp 14835 89
imp 387 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 7826 5559
imp 14844 14845
= 254 7308
imp 14847 89
all 14848
imp 14849 89
+ 7313 142
= 17 14851
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
imp 14850 14856
imp 14857 89
imp 14858 89
imp 8237 14859
imp 14860 89
imp 14861 89
imp 387 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 8248 119
imp 14870 14871
all 14872
imp 5685 602
imp 14874 89
imp 14875 89
imp 387 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 5696 119
imp 14884 14885
all 14886
all 14887
spec 618 392 2876
spec 14888 142 14889
spec 14873 793 14890
spec 14846 17 14891
imp 1033 5366
all 14893
all 14894
= 14820 1982
imp 14896 89
all 14897
imp 14898 89
+ 1987 6058
= 17 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 14899 14905
imp 14906 89
imp 14907 89
imp 14895 14908
imp 14909 89
imp 14910 89
imp 387 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
+ 2342 479
= 184 14920
imp 14921 89
all 14922
imp 14923 89
imp 14924 5366
all 14925
all 14926
s 13225
+ 14928 1
+ 1167 255
s 14930
* 14931 5
s 14932
= 14929 14933
imp 14934 89
all 14935
imp 14936 89
* 1 14933
+ 14938 13225
= 17 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14937 14944
imp 14945 89
imp 14946 89
imp 14927 14947
imp 14948 89
imp 14949 89
imp 387 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 5380 14958
+ 5350 392
= 184 14960
imp 14961 89
all 14962
imp 14963 89
imp 14964 5612
all 14965
all 14966
s 12311
+ 14968 1
+ 2094 142
s 14970
* 14971 5
s 14972
= 14969 14973
imp 14974 89
all 14975
imp 14976 89
* 1 14973
+ 14978 12311
= 17 14979
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 14977 14984
imp 14985 89
imp 14986 89
imp 14967 14987
imp 14988 89
imp 14989 89
imp 387 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 5948 14998
all 14999
= 2891 7049
imp 15001 89
all 15002
imp 15003 89
+ 7054 392
= 17 15005
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 15004 15010
imp 15011 89
imp 15012 89
imp 7047 15013
imp 15014 89
imp 15015 89
imp 387 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 1128 5682
all 15025
all 15026
imp 15027 1205
imp 15028 89
imp 15029 89
imp 387 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
+ 5596 392
= 184 15039
imp 15040 89
all 15041
imp 15042 89
imp 15043 5682
all 15044
all 15045
+ 2342 142
s 15047
* 15048 5
s 15049
= 1293 15050
imp 15051 89
all 15052
imp 15053 89
* 1 15050
+ 15055 1291
= 17 15056
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
imp 15054 15061
imp 15062 89
imp 15063 89
imp 15046 15064
imp 15065 89
imp 15066 89
imp 387 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 15038 15075
all 15076
all 15077
imp 9296 15078
imp 1128 7986
all 15080
all 15081
imp 15082 1205
imp 15083 89
imp 15084 89
imp 387 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 1287 7986
all 15094
all 15095
imp 15096 1311
imp 15097 89
imp 15098 89
imp 387 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 15093 15107
all 15108
all 15109
imp 5948 15110
all 15111
spec 1328 392 2876
spec 15112 255 15113
spec 15079 127 15114
mp 15024 15115 2876
spec 15000 5 15116
spec 14959 1 15117
mp 9112 15118 2876
subst 14919 1001 142 2876 15119
mp 14818 14892 15120
mp 14792 15121 2876
= 793 793
= 1582 1580
imp 15124 89
spec 15125 1 2876
mp 15123 15126 5548
intro 15127
subst 2131 793 17 15122 15128
mp 1607 2876 15129
intro 15130
gen 15131
mp 9114 14768 15132
intro 15133
dne 15134
mp 797 2876 15135
intro 15136
gen 15137
mp 146 2876 15138
intro 15139
dne 15140
intro 15141
intro 15142
intro 15143
gen 15144
gen 15145
gen 15146
gen 15147
gen 15148
mp 1385 14767 15149
intro 15150
+ 531 474
= 184 15152
imp 15153 89
all 15154
imp 15155 89
imp 15156 1268
all 15157
all 15158
+ 392 253
s 15160
* 15161 5
s 15162
= 1293 15163
imp 15164 89
all 15165
imp 15166 89
* 1 15163
+ 15168 1291
= 17 15169
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 15167 15174
imp 15175 89
imp 15176 89
imp 15159 15177
imp 15178 89
imp 15179 89
imp 387 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 4100 15188
all 15189
imp 1324 15190
all 15191
+ 479 0
= 184 15193
imp 15194 89
all 15195
imp 15196 89
imp 15197 547
all 15198
all 15199
s 1676
+ 15201 1
+ 255 0
s 15203
* 15204 5
s 15205
= 15202 15206
imp 15207 89
all 15208
imp 15209 89
* 1 15206
+ 15211 1676
= 17 15212
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
imp 15210 15217
imp 15218 89
imp 15219 89
imp 15200 15220
imp 15221 89
imp 15222 89
imp 387 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 5265 15231
all 15232
ind 1324
+ 531 0
= 184 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 1268
all 15240
all 15241
+ 392 0
s 15243
* 15244 5
s 15245
= 416 15246
imp 15247 89
all 15248
imp 15249 89
* 1 15246
+ 15251 127
= 17 15252
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 15250 15257
imp 15258 89
imp 15259 89
imp 15242 15260
imp 15261 89
imp 15262 89
imp 387 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 5227 441
spec 443 127 2876
spec 15272 1 15273
mp 5265 15274 2876
subst 706 1 51 15275 4071
spec 53 5 2876
subst 9811 51 1 15276 15277
subst 10776 59 5 15278 10781
imp 1033 1268
all 15280
all 15281
imp 15282 2588
imp 15283 89
imp 15284 89
imp 387 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
= 1 4232
refl 4230
law 15295
subst 15294 4230 17 4236 15296
subst 15293 17 4230 15297 2876
subst 15271 5 59 15279 15298
intro 15299
gen 15300
mp 15233 15234 15301
imp 1905 2110
all 15303
all 15304
imp 15305 1925
imp 15306 89
imp 15307 89
imp 387 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
= 5 5886
imp 15317 89
imp 3260 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15316 15323
imp 478 2358
all 15325
all 15326
imp 15327 515
imp 15328 89
imp 15329 89
imp 387 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
= 5 6003
imp 15339 89
imp 5380 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15338 15345
all 15346
spec 588 142 2876
spec 15347 5 15348
spec 15324 1 15349
mp 4100 15350 2876
+ 1167 1901
= 184 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 2110
all 15357
all 15358
+ 479 256
s 15360
* 15361 5
s 15362
= 6293 15363
imp 15364 89
all 15365
imp 15366 89
* 1 15363
+ 15368 6291
= 17 15369
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
imp 15367 15374
imp 15375 89
imp 15376 89
imp 15359 15377
imp 15378 89
imp 15379 89
imp 387 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
+ 2094 2970
= 184 15389
imp 15390 89
all 15391
imp 15392 89
imp 15393 2358
all 15394
all 15395
s 15152
* 15397 5
s 15398
= 416 15399
imp 15400 89
all 15401
imp 15402 89
* 1 15399
+ 15404 127
= 17 15405
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 15403 15410
imp 15411 89
imp 15412 89
imp 15396 15413
imp 15414 89
imp 15415 89
imp 387 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
* 793 255
* 1580 392
= 15426 1
* 127 4101
* 142 393
= 15429 1582
subst 1480 5 4101 2876 4688
refl 15428
law 15432
subst 15430 4101 5 15431 15433
* 1 1217
= 1 15429
= 15429 1
* 578 255
spec 11439 255 11440
= 15426 5886
refl 15425
law 15441
subst 15440 793 578 11445 15442
= 1 15426
spec 11451 255 11452
subst 15444 15425 15428 15445 15442
subst 15437 15425 15438 15443 15446
subst 15437 15438 15435 15439 15447
subst 15436 15428 15435 15448 15433
subst 15427 15438 15435 15439 15443
subst 15427 15435 15428 15449 15450
subst 15427 15428 163 15434 15451
imp 1033 2358
all 15453
all 15454
* 6058 1167
s 15456
+ 15457 1
= 15458 1982
imp 15459 89
all 15460
imp 15461 89
+ 1987 15456
= 17 15463
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
imp 15462 15468
imp 15469 89
imp 15470 89
imp 15455 15471
imp 15472 89
imp 15473 89
imp 387 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
s 148
+ 142 183
+ 255 127
s 15485
= 15486 1
+ 51 13890
+ 255 276
= 1 15489
= 15489 1
+ 142 4183
+ 255 4185
= 15493 1
+ 51 148
+ 51 15485
= 15496 445
spec 13346 17 13347
refl 15495
law 15499
subst 15497 148 13890 15498 15500
+ 255 445
+ 51 2187
= 15502 15503
spec 13587 51 13588
spec 15504 17 15505
subst 15494 15495 15488 15501 15506
= 15489 2187
refl 15484
law 15509
subst 15508 183 4183 4246 15510
subst 15491 15492 15488 15507 15511
subst 15490 15484 15488 15512 15510
+ 13890 51
+ 127 255
+ 15515 51
= 15516 1
+ 17 6487
+ 127 445
+ 51 128
= 15519 15520
+ 142 8
+ 5 143
= 15522 15523
all 15524
spec 34 17 2876
spec 15525 51 15526
spec 15521 142 15527
+ 17 6519
+ 255 51
+ 127 15530
= 15531 128
spec 13346 51 13347
refl 15529
law 15534
subst 15532 6519 6487 15533 15535
+ 15515 1
+ 127 2187
= 15537 15538
= 14091 15522
all 15540
spec 23 17 2876
spec 15541 142 15542
spec 15539 51 15543
subst 15517 15529 15518 15536 15544
subst 15517 15518 15488 15528 15545
s 13890
= 1 15516
+ 13890 0
s 15549
+ 15515 0
s 15551
= 15552 208
add0 13890
law 15554
refl 15550
law 15556
subst 15553 15549 13890 15555 15557
addS 13890 0
law 15559
subst 15517 15550 15547 15558 15560
refl 15514
law 15562
subst 15548 15514 15547 15561 15563
= 15486 208
refl 15483
law 15566
subst 15565 148 13890 15498 15567
subst 15487 15547 15514 15564 15568
subst 15487 15514 15488 15546 15569
subst 15487 15488 15484 15513 15570
+ 1167 479
= 184 15572
imp 15573 89
all 15574
imp 15575 89
imp 15576 2110
all 15577
all 15578
+ 479 255
s 15580
* 15581 5
s 15582
= 14794 15583
imp 15584 89
all 15585
imp 15586 89
* 1 15583
+ 15588 5992
= 17 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15587 15594
imp 15595 89
imp 15596 89
imp 15579 15597
imp 15598 89
imp 15599 89
imp 387 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
+ 2094 531
= 184 15609
imp 15610 89
all 15611
imp 15612 89
imp 15613 2358
all 15614
all 15615
s 1283
* 15617 5
s 15618
= 416 15619
imp 15620 89
all 15621
imp 15622 89
* 1 15619
+ 15624 127
= 17 15625
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
imp 15623 15630
imp 15631 89
imp 15632 89
imp 15616 15633
imp 15634 89
imp 15635 89
imp 387 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
s 15609
= 184 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 2358
all 15650
all 15651
s 15617
* 15653 5
s 15654
= 5861 15655
imp 15656 89
all 15657
imp 15658 89
* 1 15655
+ 15660 5859
= 17 15661
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
imp 15659 15666
imp 15667 89
imp 15668 89
imp 15652 15669
imp 15670 89
imp 15671 89
imp 387 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15644 15680
imp 478 5366
all 15682
all 15683
= 5909 501
imp 15685 89
all 15686
imp 15687 89
+ 506 5907
= 17 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15688 15694
imp 15695 89
imp 15696 89
imp 15684 15697
imp 15698 89
imp 15699 89
imp 387 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
imp 9133 15708
all 15709
spec 1246 255 2876
spec 15710 148 15711
spec 15681 793 15712
= 14929 15619
imp 15714 89
all 15715
imp 15716 89
+ 15624 13225
= 17 15718
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
imp 15717 15723
imp 15724 89
imp 15725 89
imp 15616 15726
imp 15727 89
imp 15728 89
imp 387 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 3260 15737
spec 15738 1 2876
mp 2124 15739 2876
mp 15608 15713 15740
subst 15482 15483 15484 15571 15741
subst 15424 15425 163 15452 15742
intro 15743
mp 4102 2876 2876
intro 15745
intro 15746
mp 4104 2876 15747
intro 15748
dne 15749
mp 4102 15744 15750
intro 15751
mp 2124 2876 2876
intro 15753
intro 15754
mp 4104 2876 15755
intro 15756
dne 15757
mp 2124 15752 15758
intro 15759
mp 4105 15760 2876
mp 15388 2876 15761
intro 15762
gen 15763
mp 4107 15351 15764
intro 15765
dne 15766
intro 15767
gen 15768
intro 15769
gen 15770
mp 15192 15302 15771
intro 15772
gen 15773
gen 15774
gen 15775
mp 1329 15151 15776
intro 15777
imp 526 89
all 15779
imp 15780 89
imp 1250 15781
all 15782
imp 440 89
all 15784
imp 15785 89
ind 1250
spec 15784 51 2876
mp 847 15788 14762
intro 15789
mp 15786 15787 15790
imp 1936 89
all 15792
imp 15793 89
spec 15792 2221 2876
s 11028
+ 15796 1
= 15797 1911
imp 15798 89
all 15799
imp 15800 89
+ 1916 11028
= 17 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 15801 15807
imp 15808 89
imp 15809 89
imp 1908 15810
imp 15811 89
imp 15812 89
imp 387 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 577 15821
= 10656 501
imp 15823 89
all 15824
imp 15825 89
+ 506 10654
= 17 15827
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 15826 15832
imp 15833 89
imp 15834 89
imp 4089 15835
imp 15836 89
imp 15837 89
imp 387 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 1282 15846
all 15847
spec 1246 17 2876
spec 15848 5 15849
spec 15822 1 15850
mp 1216 15851 2876
mp 1243 15795 15852
intro 15853
mp 15794 2876 15854
intro 15855
gen 15856
mp 1249 2876 15857
intro 15858
dne 15859
intro 15860
gen 15861
mp 15783 15791 15862
gen 15863
mp 1252 15778 15864
intro 15865
s 11139
+ 15867 1
= 15868 5796
imp 15869 89
all 15870
imp 15871 89
+ 5801 11139
= 17 15873
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
imp 15872 15878
imp 15879 89
imp 15880 89
imp 10472 15881
imp 15882 89
imp 15883 89
imp 387 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
= 7 926
imp 15893 89
all 15894
imp 15895 89
* 1 926
+ 15897 5
= 392 15898
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
imp 15896 15903
imp 15904 89
imp 15905 322
imp 5790 15906
all 15907
all 15908
imp 15909 89
imp 15880 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
all 15916
imp 1048 322
imp 5735 15918
all 15919
all 15920
imp 15921 89
imp 5754 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
= 1167 1136
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 1134 15935
imp 15936 89
imp 15937 322
imp 1128 15938
all 15939
all 15940
imp 15941 89
imp 1124 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
all 15950
all 15951
spec 1159 5 2876
spec 15952 1 15953
spec 1157 276 15954
spec 15930 1812 15955
* 392 531
s 15957
+ 15958 1
= 15959 5741
imp 15960 89
all 15961
imp 15962 89
+ 5746 15957
= 17 15964
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
imp 15963 15969
imp 15970 89
imp 15971 89
imp 10489 15972
imp 15973 89
imp 15974 89
imp 387 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 9307 2358
all 15984
all 15985
* 479 1167
s 15987
+ 15988 1
= 15989 9313
imp 15990 89
all 15991
imp 15992 89
+ 9318 15987
= 17 15994
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 15993 15999
imp 16000 89
imp 16001 89
imp 15986 16002
imp 16003 89
imp 16004 89
imp 387 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
= 127 380
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
imp 378 16018
imp 16019 89
= 255 315
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 313 16025
imp 16026 89
= 255 2102
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
imp 2101 16032
imp 16033 89
imp 16027 16034
imp 5735 16035
all 16036
all 16037
= 127 15964
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 15963 16043
imp 16044 89
imp 16045 89
imp 16038 16046
imp 16047 89
imp 16048 89
imp 16020 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
spec 16011 5 2876
spec 16052 1 2876
= 372 5490
imp 16057 89
all 16058
imp 16059 89
* 1 5490
+ 16061 51
= 142 16062
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
imp 16060 16067
imp 16068 89
= 445 474
imp 16070 89
all 16071
imp 16072 89
= 445 1901
imp 16074 89
all 16075
imp 16076 89
s 3900
= 7 16078
imp 16079 89
all 16080
imp 16081 89
* 1 16078
+ 16083 5
= 255 16084
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 16082 16089
imp 16090 89
= 7 5424
imp 16092 89
all 16093
imp 16094 89
* 1 5424
+ 16096 5
= 127 16097
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
imp 16095 16102
imp 16103 89
imp 16091 16104
imp 16077 16105
spec 15908 0 2876
spec 16106 51 16107
spec 449 255 2876
mp 16073 16108 16109
mp 16069 16110 2876
mp 387 2876 16111
= 5 479
imp 16113 89
* 396 255
s 16115
= 1255 16116
imp 16117 89
all 16118
imp 16119 89
* 1 16116
+ 16121 1253
= 392 16122
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16120 16127
imp 16128 89
+ 396 1
= 16130 2970
imp 16131 89
all 16132
imp 16133 89
+ 10246 1
= 16135 3056
imp 16136 89
all 16137
imp 16138 89
* 10246 392
s 16140
= 7 16141
imp 16142 89
all 16143
imp 16144 89
* 1 16141
+ 16146 5
= 479 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16145 16152
imp 16153 89
* 10246 142
s 16155
= 7 16156
imp 16157 89
all 16158
imp 16159 89
* 1 16156
+ 16161 5
= 255 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16160 16167
imp 16168 89
imp 16154 16169
imp 16139 16170
imp 1143 15905
imp 9307 16172
all 16173
spec 16174 6 2876
spec 16171 13604 16175
= 16135 6
imp 16177 89
all 16178
imp 16179 89
imp 5196 16180
spec 190 6 2876
spec 16181 479 16182
mp 1333 16183 2876
mp 16134 16176 16184
* 276 392
s 16186
= 7 16187
imp 16188 89
all 16189
imp 16190 89
* 1 16187
+ 16192 5
= 479 16193
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 16191 16198
imp 16199 89
= 2097 16141
imp 16201 89
all 16202
imp 16203 89
+ 16146 2095
= 479 16205
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 16204 16210
imp 16211 89
imp 16200 16212
imp 12310 16213
* 396 479
s 16215
= 2345 16216
imp 16217 89
all 16218
imp 16219 89
* 1 16216
+ 16221 2343
= 531 16222
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
imp 16220 16227
imp 16228 89
imp 1143 16229
imp 7044 16230
all 16231
spec 16232 5 2876
spec 16214 1 16233
mp 1333 16234 2876
all 16174
imp 9361 1177
all 16237
all 16238
= 416 3056
imp 16240 89
all 16241
imp 16242 89
imp 363 16200
imp 16243 16244
imp 16239 16245
s 5350
= 184 16247
imp 16248 89
all 16249
imp 16250 89
* 183 1167
s 16252
= 7 16253
imp 16254 89
all 16255
imp 16256 89
* 1 16253
+ 16258 5
= 2094 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 16257 16264
imp 16265 89
imp 16266 1143
imp 16251 16267
all 16268
all 16269
imp 15905 1143
imp 9307 16271
imp 16270 16272
all 16273
* 183 2094
s 16275
= 7 16276
imp 16277 89
all 16278
imp 16279 89
* 1 16276
+ 16281 5
= 2342 16282
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
imp 16280 16287
imp 16288 89
imp 16289 1176
imp 1033 16290
all 16291
all 16292
imp 1048 1176
imp 1184 16294
imp 16293 16295
all 16296
all 16297
* 183 2342
s 16299
= 7 16300
imp 16301 89
all 16302
imp 16303 89
* 1 16300
+ 16305 5
= 5350 16306
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
imp 16304 16311
imp 16312 89
= 2094 1041
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 1039 16318
imp 16319 89
imp 16313 16320
imp 1033 16321
all 16322
all 16323
= 531 1089
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 1087 16329
imp 16330 89
imp 16331 16266
imp 1184 16332
imp 16324 16333
all 16334
all 16335
all 16336
* 183 5350
s 16338
= 7 16339
imp 16340 89
all 16341
imp 16342 89
* 1 16339
+ 16344 5
= 5596 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 16343 16350
imp 16351 89
imp 16352 1048
imp 1033 16353
all 16354
all 16355
imp 1191 16289
imp 1184 16357
imp 16356 16358
all 16359
all 16360
all 16361
all 16362
= 5666 1169
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 1166 16368
imp 16369 89
imp 16370 1048
imp 1033 16371
all 16372
all 16373
= 5350 1041
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
imp 1039 16379
imp 16380 89
imp 1191 16381
imp 1184 16382
imp 16374 16383
all 16384
all 16385
all 16386
all 16387
all 16388
spec 1200 255 2876
spec 16389 142 16390
spec 16363 127 16391
spec 16337 17 16392
spec 16298 1901 16393
spec 16274 5 16394
spec 16246 1 16395
mp 16236 16396 2876
mp 5790 16397 2876
mp 322 16398 2876
mp 15905 16235 16399
mp 16129 16185 16400
intro 16401
= 25 531
imp 16403 89
all 16404
imp 16405 89
imp 1693 5196
imp 136 16407
spec 225 5 2876
spec 16408 479 16409
spec 6247 479 6248
mp 5790 16411 2876
mp 16406 16410 16412
mp 16114 16413 2876
mp 1333 16402 16414
mp 1267 2876 16415
intro 16416
* 17 2094
s 16418
+ 16419 1
s 6
* 16421 142
s 16422
= 16420 16423
imp 16424 89
all 16425
imp 16426 89
* 1 16423
+ 16428 16418
= 255 16429
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 16427 16434
imp 16435 89
subst 1480 5 479 2876 4688
* 9365 142
s 16438
= 2097 16439
imp 16440 89
all 16441
imp 16442 89
* 1 16439
+ 16444 2095
= 255 16445
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 16443 16450
imp 16451 89
* 2970 127
s 16453
= 7 16454
imp 16455 89
all 16456
imp 16457 89
* 1 16454
+ 16459 5
= 142 16460
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
imp 16458 16465
imp 16466 89
= 2823 16454
imp 16468 89
all 16469
imp 16470 89
+ 16459 479
= 142 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16471 16477
imp 16478 89
* 3056 142
s 16480
= 2971 16481
imp 16482 89
all 16483
imp 16484 89
* 1 16481
+ 16486 531
= 255 16487
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
imp 16485 16492
imp 16493 89
= 7 16481
imp 16495 89
all 16496
imp 16497 89
+ 16486 5
= 255 16499
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
imp 16498 16504
imp 16505 89
imp 16506 12609
imp 16494 16507
* 3132 255
s 16509
= 184 16510
imp 16511 89
all 16512
imp 16513 89
* 1 16510
+ 16515 17
= 392 16516
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 16514 16521
imp 16522 89
= 7 16510
imp 16524 89
all 16525
imp 16526 89
+ 16515 5
= 392 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16527 16533
imp 16534 89
imp 16535 119
imp 16523 16536
all 16537
= 184 16187
imp 16539 89
all 16540
imp 16541 89
+ 16192 17
= 479 16543
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
imp 16542 16548
imp 16549 89
imp 16200 119
imp 16550 16551
all 16552
all 16553
= 531 344
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 342 16559
imp 16560 89
= 531 356
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 355 16566
imp 16567 89
imp 16568 119
imp 16561 16569
all 16570
all 16571
all 16572
spec 369 127 2876
spec 16573 17 16574
spec 16554 479 16575
spec 16538 392 16576
spec 16508 1 16577
* 2970 255
s 16579
= 2823 16580
imp 16581 89
all 16582
imp 16583 89
* 1 16580
+ 16585 479
= 392 16586
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
imp 16584 16591
imp 16592 89
= 2971 2970
imp 16594 89
all 16595
imp 16596 89
= 3057 3056
imp 16598 89
all 16599
imp 16600 89
* 3056 392
s 16602
= 7 16603
imp 16604 89
all 16605
imp 16606 89
* 1 16603
+ 16608 5
= 479 16609
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 16607 16614
imp 16615 89
imp 16616 16506
imp 16601 16617
spec 16174 479 2876
spec 16618 392 16619
spec 107 1901 2876
mp 16597 16620 16621
mp 16593 16622 2876
mp 16479 16578 16623
= 184 966
imp 16625 89
all 16626
imp 16627 89
* 1 966
+ 16629 17
= 255 16630
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
imp 16628 16635
imp 16636 89
subst 16637 5 479 2876 2876
mp 16467 16624 16638
subst 16452 392 1 16639 2876
subst 16436 479 5 16437 16640
mp 1267 2876 16641
intro 16642
mp 16114 16417 16643
intro 16644
dne 16645
intro 16646
intro 16647
gen 16648
gen 16649
mp 10472 2876 16650
mp 15880 16651 2876
intro 16652
mp 15883 16112 16653
intro 16654
mp 15886 16056 16655
intro 16656
mp 16054 16055 16657
intro 16658
intro 16659
mp 15909 2876 2876
intro 16661
intro 16662
mp 15911 2876 16663
intro 16664
dne 16665
mp 15909 16660 16666
intro 16667
mp 15880 2876 2876
intro 16669
intro 16670
mp 15911 2876 16671
intro 16672
dne 16673
mp 15880 16668 16674
intro 16675
mp 15912 16676 2876
mp 16013 2876 16677
intro 16678
gen 16679
mp 15914 2876 16680
intro 16681
dne 16682
mp 15983 2876 16683
intro 16684
gen 16685
mp 15917 15956 16686
intro 16687
dne 16688
intro 16689
mp 1124 2876 2876
intro 16691
intro 16692
mp 1206 2876 16693
intro 16694
dne 16695
mp 1124 16690 16696
intro 16697
mp 1204 2876 2876
intro 16699
intro 16700
mp 1206 2876 16701
intro 16702
dne 16703
mp 1204 16698 16704
intro 16705
mp 1207 2876 2876
intro 16707
intro 16708
mp 1209 2876 16709
intro 16710
dne 16711
mp 1207 16706 16712
intro 16713
mp 387 2876 2876
intro 16715
intro 16716
mp 1209 2876 16717
intro 16718
dne 16719
mp 387 16714 16720
intro 16721
mp 1210 16722 2876
mp 15892 2876 16723
intro 16724
gen 16725
mp 1212 2876 16726
intro 16727
dne 16728
mp 10591 2876 16729
intro 16730
gen 16731
mp 1215 2876 16732
intro 16733
dne 16734
intro 16735
gen 16736
gen 16737
gen 16738
mp 1247 15866 16739
intro 16740
* 276 479
s 16742
= 7 16743
imp 16744 89
all 16745
imp 16746 89
* 1 16743
+ 16748 5
= 531 16749
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 16747 16754
imp 16755 89
imp 16756 89
all 16757
imp 1176 89
all 16759
imp 16760 89
= 2094 315
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
imp 313 16766
imp 16767 89
imp 16768 89
all 16769
imp 16770 89
all 16771
spec 472 392 2876
spec 16772 255 16773
spec 16761 5 16774
= 184 16743
imp 16776 89
all 16777
imp 16778 89
+ 16748 17
= 531 16780
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
imp 16779 16785
imp 16786 89
* 253 531
s 16788
= 7 16789
imp 16790 89
all 16791
imp 16792 89
* 1 16789
+ 16794 5
= 1167 16795
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
imp 16793 16800
imp 16801 89
= 184 929
imp 16803 89
all 16804
imp 16805 89
* 1 929
+ 16807 17
= 392 16808
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
imp 16806 16813
imp 16814 89
= 7 929
imp 16816 89
all 16817
imp 16818 89
+ 16807 5
= 392 16820
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
imp 16819 16825
imp 16826 89
* 253 392
s 16828
= 184 16829
imp 16830 89
all 16831
imp 16832 89
* 1 16829
+ 16834 17
= 479 16835
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 16833 16840
imp 16841 89
= 7 16829
imp 16843 89
all 16844
imp 16845 89
+ 16834 5
= 479 16847
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
imp 16846 16852
imp 16853 89
imp 16854 119
imp 16842 16855
* 256 479
s 16857
= 184 16858
imp 16859 89
all 16860
imp 16861 89
* 1 16858
+ 16863 17
= 531 16864
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
imp 16862 16869
imp 16870 89
= 7 16858
imp 16872 89
all 16873
imp 16874 89
+ 16863 5
= 531 16876
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
imp 16875 16881
imp 16882 89
imp 16883 119
imp 16871 16884
all 16885
* 276 531
s 16887
= 184 16888
imp 16889 89
all 16890
imp 16891 89
* 1 16888
+ 16893 17
= 1167 16894
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 16892 16899
imp 16900 89
= 7 16888
imp 16902 89
all 16903
imp 16904 89
+ 16893 5
= 1167 16906
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 16905 16911
imp 16912 89
imp 16913 119
imp 16901 16914
all 16915
all 16916
= 2094 344
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
imp 342 16922
imp 16923 89
= 2094 356
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
imp 355 16929
imp 16930 89
imp 16931 119
imp 16924 16932
all 16933
all 16934
all 16935
spec 369 255 2876
spec 16936 142 16937
spec 16917 17 16938
spec 16886 1 16939
spec 16856 5 16940
= 416 142
imp 16942 89
all 16943
imp 16944 89
= 254 255
imp 16946 89
all 16947
imp 16948 89
imp 16802 16854
imp 16949 16950
imp 1128 16267
all 16952
spec 16953 17 2876
spec 16951 1 16954
mp 16945 16955 2876
mp 16756 16956 2876
mp 16827 16941 16957
mp 16815 16958 2876
subst 16802 1 5 16959 2876
mp 16787 2876 16960
intro 16961
gen 16962
mp 16758 16775 16963
intro 16964
dne 16965
intro 16966
intro 16967
intro 16968
gen 16969
gen 16970
gen 16971
gen 16972
gen 16973
gen 16974
gen 16975
mp 1201 16741 16976
intro 16977
imp 913 634
imp 756 16979
all 16980
+ 255 17
+ 16982 1
= 16983 5
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
imp 16981 16988
imp 16989 89
imp 16990 89
imp 756 16991
imp 16992 89
imp 16993 89
all 16994
+ 392 127
+ 16996 1
= 16997 5
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
imp 875 17002
imp 17003 89
imp 17004 89
imp 756 17005
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
spec 885 128 2876
spec 17010 5 17011
imp 1176 322
imp 530 17013
all 17014
all 17015
imp 17016 89
imp 601 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 1143 1096
imp 1128 17026
all 17027
all 17028
imp 17029 89
all 17030
imp 2822 634
imp 756 17032
all 17033
imp 1176 1096
imp 530 17035
all 17036
all 17037
imp 17038 89
all 17039
imp 17040 89
imp 4383 17041
imp 17034 17042
imp 756 17043
imp 16266 1096
imp 1033 17045
all 17046
all 17047
imp 17048 89
all 17049
imp 17050 89
imp 8338 17051
imp 875 17052
imp 756 17053
all 17054
= 5589 5
imp 17056 89
all 17057
imp 17058 89
= 2342 1041
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 1039 17064
imp 17065 89
imp 17066 1096
imp 1033 17067
all 17068
all 17069
imp 17070 89
all 17071
imp 17072 89
imp 17059 17073
imp 875 17074
imp 756 17075
all 17076
all 17077
spec 1109 142 2876
spec 17078 127 17079
spec 17055 17 17080
spec 17044 1 17081
mp 756 17082 2876
mp 16981 17083 2876
= 2187 16982
imp 17085 89
all 17086
imp 17087 89
= 2334 16996
imp 17089 89
all 17090
imp 17091 89
imp 17001 4383
imp 17092 17093
imp 123 8338
imp 8302 17095
all 17096
spec 140 142 2876
spec 17097 13971 17098
spec 17094 1 17099
= 13971 13971
spec 17086 5 2876
refl 13971
law 17103
mp 17101 17102 17104
intro 17105
mp 17088 17100 17106
mp 16987 17107 2876
mp 3672 17084 17108
imp 16266 322
imp 1333 17110
all 17111
all 17112
imp 17113 89
imp 2021 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
s 6275
= 254 17123
imp 17124 89
all 17125
imp 17126 89
* 1 17123
+ 17128 142
= 5 17129
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
imp 17127 17134
imp 17135 89
= 142 15898
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
imp 15896 17141
imp 17142 89
= 127 15898
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 15896 17148
imp 17149 89
imp 17143 17150
imp 530 17151
all 17152
all 17153
imp 17154 89
imp 17136 17155
imp 17156 89
imp 17157 89
all 17158
imp 2822 638
imp 756 17160
all 17161
imp 2969 659
imp 756 17163
all 17164
* 474 142
s 17166
= 184 17167
imp 17168 89
all 17169
imp 17170 89
* 1 17167
+ 17172 17
= 5 17173
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
imp 17171 17178
imp 17179 89
= 255 1041
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 1039 17185
imp 17186 89
imp 17187 1055
imp 1333 17188
all 17189
all 17190
imp 17191 89
imp 17180 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 872 17197
imp 17165 17198
imp 1019 17199
imp 872 917
imp 756 17201
all 17202
= 5 16808
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
imp 16806 17208
imp 17209 89
= 392 1136
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 1134 17215
imp 17216 89
= 127 1136
imp 17218 89
all 17219
imp 17220 89
imp 17221 89
imp 1134 17222
imp 17223 89
imp 17217 17224
imp 1033 17225
all 17226
all 17227
imp 17228 89
imp 17210 17229
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
imp 913 17234
imp 17203 17235
imp 909 17236
all 17237
spec 1071 1 2876
spec 1070 5 17239
spec 17238 127 17240
spec 17200 17 17241
mp 852 17242 2876
mp 17162 17243 2876
= 16997 17
imp 17245 89
all 17246
imp 17247 89
= 128 16996
imp 17249 89
all 17250
imp 17251 89
+ 479 142
= 143 17253
imp 17254 89
all 17255
imp 17256 89
+ 17253 1
= 17258 5
imp 17259 89
all 17260
imp 17261 89
imp 17262 1081
imp 17257 17263
spec 3675 16982 3676
spec 17264 5 17265
+ 17 255
= 17267 16982
spec 17250 255 2876
spec 4224 255 4225
mp 17268 17269 17270
intro 17271
mp 17252 17266 17272
mp 17248 17273 2876
mp 132 17244 17274
imp 16289 322
imp 2136 17276
all 17277
all 17278
imp 17279 89
imp 7026 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
spec 17286 1 2876
imp 1176 17150
imp 530 17290
all 17291
all 17292
imp 17293 89
imp 17136 17294
imp 17295 89
spec 17117 17 2876
mp 17136 2876 2876
= 255 16193
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
imp 16191 17303
imp 17304 89
= 142 16193
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
imp 16191 17310
imp 17311 89
imp 17305 17312
imp 12286 17313
= 255 1136
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
imp 1134 17319
imp 17320 89
imp 17217 17321
imp 2136 17322
all 17323
spec 17324 5 2876
spec 17314 1 17325
mp 530 17326 2876
* 276 1167
s 17328
= 7 17329
imp 17330 89
all 17331
imp 17332 89
* 1 17329
+ 17334 5
= 2094 17335
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
imp 17333 17340
imp 17341 89
imp 17342 17305
imp 12286 17343
imp 16289 17217
imp 2136 17345
all 17346
spec 17347 5 2876
spec 17344 1 17348
mp 530 17349 2876
mp 1176 17350 2876
mp 17143 17327 17351
intro 17352
intro 17353
gen 17354
gen 17355
mp 17293 17298 17356
intro 17357
mp 17296 17297 17358
intro 17359
mp 17119 17289 17360
intro 17361
intro 17362
mp 17154 2876 2876
intro 17364
intro 17365
mp 17156 2876 17366
intro 17367
dne 17368
mp 17154 17363 17369
intro 17370
intro 17298
intro 17372
mp 17156 2876 17373
intro 17374
dne 17375
mp 17136 17371 17376
intro 17377
mp 17157 17378 2876
mp 17288 2876 17379
intro 17380
gen 17381
mp 17159 17275 17382
intro 17383
dne 17384
mp 17122 2876 17385
intro 17386
gen 17387
mp 17031 17109 17388
intro 17389
dne 17390
intro 17391
mp 16987 2876 2876
intro 17393
intro 17394
mp 16989 2876 17395
intro 17396
dne 17397
mp 16987 17392 17398
intro 17399
mp 16981 2876 2876
intro 17401
intro 17402
mp 16989 2876 17403
intro 17404
dne 17405
mp 16981 17400 17406
intro 17407
mp 16990 2876 2876
intro 17409
intro 17410
mp 16992 2876 17411
intro 17412
dne 17413
mp 16990 17408 17414
intro 17415
mp 16992 2876 7375
intro 17417
dne 17418
mp 756 17416 17419
intro 17420
mp 16993 17421 2876
mp 17025 2876 17422
intro 17423
gen 17424
mp 16995 17012 17425
intro 17426
dne 17427
gen 17428
gen 17429
gen 17430
gen 17431
mp 1160 16978 17432
intro 17433
imp 1143 17150
imp 1735 17435
all 17436
all 17437
imp 17438 89
all 17439
imp 17440 89
imp 872 17441
all 17442
spec 17442 5 2876
mp 3919 17444 3965
intro 17445
= 184 253
imp 17447 89
all 17448
imp 17449 89
imp 17450 17435
all 17451
all 17452
imp 17453 89
all 17454
imp 17455 89
imp 964 17456
imp 17442 17457
all 17458
imp 391 1097
all 17460
all 17461
imp 17462 89
all 17463
imp 17464 89
imp 4059 17465
ind 17442
= 0 315
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 313 17472
imp 17473 89
imp 15905 17474
imp 391 17475
all 17476
all 17477
spec 17463 0 2876
= 184 17
imp 17480 89
all 17481
imp 17482 89
spec 196 5 2876
= 416 0
imp 17485 89
all 17486
imp 17487 89
imp 112 5196
imp 17488 17489
= 254 17
imp 17491 89
all 17492
imp 17493 89
imp 123 12448
imp 17494 17495
all 17496
spec 140 6 2876
spec 17497 0 17498
spec 17490 5 17499
mp 391 17500 2876
spec 112 5 2876
mp 4059 17501 17502
mp 17483 17484 17503
intro 17504
dne 17505
intro 17506
intro 17507
gen 17508
gen 17509
mp 17478 17479 17510
intro 17511
intro 17512
mp 17466 17467 17513
mp 872 2876 2876
imp 1176 1055
imp 10242 17516
all 17517
all 17518
imp 17519 89
all 17520
imp 17521 89
imp 16200 89
all 17523
imp 1143 89
all 17525
imp 17526 89
= 1167 315
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
imp 313 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
all 17537
spec 472 255 2876
spec 17538 142 17539
spec 17527 5 17540
imp 16266 17224
imp 478 17542
all 17543
all 17544
imp 17545 89
all 17546
imp 17547 89
* 253 255
s 17549
= 184 17550
imp 17551 89
all 17552
imp 17553 89
* 1 17550
+ 17555 17
= 5 17556
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
imp 17554 17561
imp 17562 89
imp 17321 17224
imp 1128 17564
all 17565
all 17566
imp 17567 89
imp 17563 17568
imp 17569 89
imp 17570 89
all 17571
imp 2822 1797
imp 756 17573
all 17574
* 256 392
s 17576
= 184 17577
imp 17578 89
all 17579
imp 17580 89
* 1 17577
+ 17582 17
= 5 17583
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
imp 17581 17588
imp 17589 89
= 392 1169
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 1166 17595
imp 17596 89
= 127 1169
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
imp 1166 17602
imp 17603 89
imp 17597 17604
imp 530 17605
all 17606
all 17607
imp 17608 89
imp 17590 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 2822 17614
imp 17575 17615
imp 3929 17616
imp 872 3113
imp 756 17618
all 17619
= 5 16780
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
imp 16779 17625
imp 17626 89
= 479 16259
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
imp 16257 17632
imp 17633 89
= 127 16259
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 16257 17639
imp 17640 89
imp 17634 17641
imp 1033 17642
all 17643
all 17644
imp 17645 89
imp 17627 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 2969 17651
imp 17620 17652
imp 9948 17653
all 17654
= 531 1041
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
imp 1039 17660
imp 17661 89
imp 17662 1055
imp 1033 17663
all 17664
all 17665
imp 17666 89
imp 1029 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 872 17672
imp 1022 17673
imp 1019 17674
all 17675
all 17676
spec 1071 5 2876
spec 17677 127 17678
spec 17655 17 17679
spec 17617 1 17680
mp 909 17681 2876
imp 3055 1797
imp 756 17683
spec 17684 1 2876
mp 756 17685 2876
= 143 392
imp 17687 89
all 17688
imp 17689 89
imp 3672 123
imp 11609 17691
spec 140 1 2876
spec 139 127 17693
spec 17692 255 17694
mp 913 17695 2876
mp 17690 17696 2876
mp 2969 17686 17697
intro 17698
intro 17699
gen 17700
mp 920 17682 17701
= 4453 142
imp 17703 89
all 17704
imp 17705 89
imp 17059 123
imp 16406 17707
spec 139 392 17693
spec 17708 127 17709
* 253 479
s 17711
= 7 17712
imp 17713 89
all 17714
imp 17715 89
* 1 17712
+ 17717 5
= 531 17718
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 17716 17723
imp 17724 89
imp 17725 3131
= 8 1167
imp 17727 89
all 17728
imp 17729 89
imp 1176 17730
all 17731
= 8 2094
imp 17733 89
all 17734
imp 17735 89
imp 16768 17736
all 17737
all 17738
spec 1076 392 2876
spec 17739 255 17740
spec 17732 17 17741
spec 17726 1 17742
mp 16200 17743 2876
mp 3055 17710 17744
mp 17706 17745 2876
mp 913 17702 17746
imp 16289 17604
imp 1905 17748
all 17749
all 17750
imp 17751 89
all 17752
imp 17753 89
spec 17752 1 2876
= 5 255
imp 17756 89
= 416 479
imp 17758 89
all 17759
imp 17760 89
= 392 16906
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
imp 16905 17766
imp 17767 89
= 142 16906
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
imp 16905 17773
imp 17774 89
imp 17768 17775
imp 17761 17776
= 255 16259
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
imp 16257 17782
imp 17783 89
imp 17634 17784
imp 1333 17785
all 17786
spec 17787 5 2876
spec 17777 1 17788
mp 1128 17789 2876
* 276 2094
s 17791
= 7 17792
imp 17793 89
all 17794
imp 17795 89
* 1 17792
+ 17797 5
= 2342 17798
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
imp 17796 17803
imp 17804 89
imp 17805 17768
imp 17761 17806
imp 16313 17634
imp 1333 17808
all 17809
spec 17810 5 2876
spec 17807 1 17811
mp 1128 17812 2876
mp 16266 17813 2876
mp 17321 17790 17814
intro 17815
spec 16408 255 16409
spec 6247 255 6248
mp 478 17818 2876
mp 11614 17817 17819
mp 17757 17820 2876
mp 1128 17816 17821
mp 17224 2876 17822
intro 17823
* 6 531
s 17825
= 184 17826
imp 17827 89
all 17828
imp 17829 89
* 1 17826
+ 17831 17
= 142 17832
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 17830 17837
imp 17838 89
subst 1480 5 255 2876 4688
* 474 1167
s 17841
= 7 17842
imp 17843 89
all 17844
imp 17845 89
* 1 17842
+ 17847 5
= 2094 17848
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
imp 17846 17853
imp 17854 89
* 1901 531
s 17856
= 7 17857
imp 17858 89
all 17859
imp 17860 89
* 1 17857
+ 17862 5
= 142 17863
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 17861 17868
imp 17869 89
= 254 17842
imp 17871 89
all 17872
imp 17873 89
+ 17847 142
= 2094 17875
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
imp 17874 17880
imp 17881 89
* 1901 2094
s 17883
= 2009 17884
imp 17885 89
all 17886
imp 17887 89
* 1 17884
+ 17889 255
= 2342 17890
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
imp 17888 17895
imp 17896 89
= 7 17884
imp 17898 89
all 17899
imp 17900 89
+ 17889 5
= 2342 17902
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 17901 17907
imp 17908 89
imp 17909 4399
imp 17897 17910
* 2970 2342
s 17912
= 184 17913
imp 17914 89
all 17915
imp 17916 89
* 1 17913
+ 17918 17
= 5350 17919
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 17917 17924
imp 17925 89
= 7 17913
imp 17927 89
all 17928
imp 17929 89
+ 17918 5
= 5350 17931
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
imp 17930 17936
imp 17937 89
imp 17938 119
imp 17926 17939
all 17940
* 276 5350
s 17942
= 184 17943
imp 17944 89
all 17945
imp 17946 89
* 1 17943
+ 17948 17
= 5596 17949
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
imp 17947 17954
imp 17955 89
= 7 17943
imp 17957 89
all 17958
imp 17959 89
+ 17948 5
= 5596 17961
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
imp 17960 17966
imp 17967 89
imp 17968 119
imp 17956 17969
all 17970
all 17971
= 5666 344
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
imp 342 17977
imp 17978 89
= 5666 356
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
imp 355 17984
imp 17985 89
imp 17986 119
imp 17979 17987
all 17988
all 17989
all 17990
spec 369 1167 2876
spec 17991 531 17992
spec 17972 255 17993
spec 17941 127 17994
spec 17911 1 17995
mp 17882 17996 2876
mp 17855 17997 2876
subst 17870 127 1 17998 2876
intro 17999
* 6 2094
s 18001
= 184 18002
imp 18003 89
all 18004
imp 18005 89
* 1 18002
+ 18007 17
= 2342 18008
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
imp 18006 18013
imp 18014 89
refl 255
law 18016
subst 3382 255 5 17840 18017
subst 18015 5 255 18018 2876
mp 17855 18000 18019
subst 17839 255 5 17840 18020
mp 17224 2876 18021
intro 18022
mp 17757 17824 18023
intro 18024
dne 18025
intro 18026
intro 18027
gen 18028
gen 18029
mp 17545 17755 18030
intro 18031
intro 18032
mp 17567 2876 2876
intro 18034
intro 18035
mp 17569 2876 18036
intro 18037
dne 18038
mp 17567 18033 18039
intro 18040
mp 17563 2876 2876
intro 18042
intro 18043
mp 17569 2876 18044
intro 18045
dne 18046
mp 17563 18041 18047
intro 18048
mp 17570 18049 2876
mp 17754 2876 18050
intro 18051
gen 18052
mp 17572 17747 18053
intro 18054
dne 18055
mp 17548 2876 18056
intro 18057
gen 18058
mp 17524 17541 18059
intro 18060
dne 18061
mp 17522 2876 18062
intro 18063
gen 18064
mp 17440 17515 18065
intro 18066
dne 18067
intro 18068
= 25 183
imp 18070 89
all 18071
imp 18072 89
imp 201 123
imp 18073 18074
spec 139 208 17693
spec 18075 17 18076
spec 117 1 2876
mp 117 18077 18078
mp 964 18079 2876
mp 872 18069 18080
intro 18081
intro 18082
gen 18083
mp 17459 17514 18084
mp 17443 17446 18085
intro 18086
intro 18087
intro 18088
gen 18089
gen 18090
gen 18091
gen 18092
mp 1110 17434 18093
intro 18094
mp 319 2876 2876
intro 18096
intro 18097
mp 321 2876 18098
intro 18099
dne 18100
+ 5 314
= 18102 142
spec 11607 314 2876
* 5 338
+ 17 18105
= 18106 1
subst 3237 142 315 2876 7207
spec 4926 314 4927
subst 18107 315 142 18108 18109
mp 18103 18104 18110
intro 18111
mp 11609 2876 18112
intro 18113
gen 18114
mp 318 18101 18115
intro 18116
dne 18117
intro 18118
gen 18119
gen 18120
gen 18121
gen 18122
mp 1077 18095 18123
intro 18124
s 12558
* 18126 1
* 17550 17
s 18128
= 18127 18129
imp 18130 89
all 18131
imp 18132 89
imp 1644 18133
all 18134
imp 18135 89
all 18136
imp 219 917
imp 756 18138
all 18139
* 6 392
s 18141
* 18142 1
* 16187 17
s 18144
= 18143 18145
imp 18146 89
all 18147
imp 18148 89
imp 964 18149
all 18150
imp 18151 89
all 18152
imp 18153 89
imp 18140 18154
imp 909 18155
spec 981 17 2876
spec 18156 5 18157
mp 1019 18158 2876
mp 1022 18159 2876
= 416 17550
imp 18161 89
all 18162
imp 18163 89
+ 17555 127
= 5 18165
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
imp 18164 18170
imp 18171 89
imp 1143 17224
imp 1128 18173
all 18174
all 18175
imp 18176 89
imp 18172 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
* 338 5
s 18183
* 337 255
+ 18185 17
* 18184 18186
+ 255 18187
= 18188 344
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 342 18193
imp 18194 89
* 17577 127
s 18196
* 17576 479
+ 18198 142
* 18197 18199
+ 479 18200
= 18201 1041
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
imp 1039 18206
imp 18207 89
imp 1048 18208
imp 1033 18209
all 18210
all 18211
imp 18212 89
imp 18195 18213
imp 18214 89
s 323
* 308 142
+ 18217 5
* 18216 18218
+ 142 18219
spec 18180 18220 2876
= 25 337
imp 18222 89
all 18223
imp 18224 89
imp 136 6246
spec 190 5 2876
spec 18226 308 18227
= 143 337
imp 18229 89
all 18230
imp 18231 89
imp 3672 136
imp 8439 18233
spec 3855 127 3856
spec 18234 308 18235
mp 8203 18236 2876
= 3901 337
imp 18238 89
all 18239
imp 18240 89
= 143 3900
imp 18242 89
all 18243
imp 18244 89
* 51 255
= 2187 18246
imp 18247 89
all 18248
imp 18249 89
+ 18246 1
= 18251 5
imp 18252 89
all 18253
imp 18254 89
imp 18255 3672
imp 18250 18256
spec 4386 3869 4387
spec 18257 308 18258
= 127 3869
spec 4400 3869 4401
= 1 3900
spec 56 127 2876
refl 3869
law 18264
subst 18262 3869 127 18263 18265
mp 18260 18261 18266
mp 18245 18259 18267
= 18251 261
imp 18269 89
all 18270
imp 18271 89
imp 3672 18272
imp 12444 18273
= 445 256
imp 18275 89
all 18276
imp 18277 89
= 3860 551
imp 18279 89
all 18280
imp 18281 89
imp 123 18282
imp 18278 18283
all 18284
spec 3944 183 3945
spec 18285 127 18286
spec 18274 127 18287
spec 449 17 2876
mp 12440 18288 18289
mp 3749 18290 4472
mp 18241 18268 18291
mp 18232 18237 18292
mp 18225 18228 18293
mp 342 2876 18294
* 1 18218
+ 18296 142
* 18297 309
+ 18298 5
= 18220 18299
spec 18190 18297 2876
s 996
* 18302 18186
+ 255 18303
* 1 18186
+ 18305 255
* 18306 338
+ 18307 17
= 18304 18308
* 17550 1
s 18310
* 17549 392
+ 18312 5
* 18311 18313
+ 392 18314
* 1 18313
+ 18316 392
* 18317 17550
+ 18318 5
= 18315 18319
all 18320
* 17577 1
s 18322
* 17576 17
+ 18324 5
* 18323 18325
+ 17 18326
* 1 18325
+ 18328 17
* 18329 17577
+ 18330 5
= 18327 18331
all 18332
all 18333
spec 994 308 2876
spec 18334 142 18335
spec 18321 5 18336
spec 18309 1 18337
mp 18300 18301 18338
intro 18339
mp 18192 18295 18340
intro 18341
mp 18195 2876 18342
* 1035 1
= 18344 18200
imp 18345 89
all 18346
imp 18347 89
* 16743 1
= 18349 5
imp 18350 89
all 18351
imp 18352 89
+ 531 5
= 18354 16780
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
imp 16779 18359
imp 18360 89
imp 18353 18361
imp 16787 18362
+ 18312 127
* 18129 18364
= 184 16789
imp 18366 89
all 18367
imp 18368 89
+ 16794 17
= 1167 18370
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
imp 18369 18375
imp 18376 89
* 16789 1
= 18378 5
imp 18379 89
all 18380
imp 18381 89
+ 1167 5
= 18383 18370
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
imp 18369 18388
imp 18389 89
imp 18382 18390
imp 18377 18391
all 18392
= 184 17329
imp 18394 89
all 18395
imp 18396 89
+ 17334 17
= 2094 18398
imp 18399 89
all 18400
imp 18401 89
imp 18402 89
imp 18397 18403
imp 18404 89
* 17329 1
= 18406 5
imp 18407 89
all 18408
imp 18409 89
+ 2094 5
= 18411 18398
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
imp 18397 18416
imp 18417 89
imp 18410 18418
imp 18405 18419
all 18420
all 18421
= 2342 344
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
imp 342 18427
imp 18428 89
+ 2342 5
= 18430 344
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
imp 342 18435
imp 18436 89
imp 1000 18437
imp 18429 18438
all 18439
all 18440
all 18441
spec 1014 392 2876
spec 18442 255 18443
spec 18422 5 18444
spec 18393 1 18445
spec 18363 18365 18446
mp 1048 18447 2876
= 18344 18197
imp 18449 89
all 18450
imp 18451 89
* 474 479
s 18453
* 18454 142
s 18455
= 18349 18456
imp 18457 89
all 18458
imp 18459 89
* 18456 5
= 18349 18461
imp 18462 89
all 18463
imp 18464 89
imp 18460 18465
= 18378 17
imp 18467 89
all 18468
imp 18469 89
= 18378 69
imp 18471 89
all 18472
imp 18473 89
imp 18470 18474
all 18475
spec 867 18126 2876
spec 18476 18129 18477
spec 18466 18364 18478
* 6 479
s 18480
* 18481 1
= 18482 18456
imp 18483 89
all 18484
imp 18485 89
imp 3223 18486
spec 18487 5 2876
mp 1033 18488 2876
mp 18452 18479 18489
mp 18348 18448 18490
intro 18491
intro 18492
gen 18493
gen 18494
mp 18212 18343 18495
intro 18496
mp 18215 18221 18497
intro 18498
mp 18182 2876 18499
intro 18500
gen 18501
mp 18137 18160 18502
intro 18503
dne 18504
intro 18505
intro 18506
intro 18507
gen 18508
gen 18509
gen 18510
gen 18511
mp 1072 18125 18512
intro 18513
mp 342 2876 2876
intro 18515
intro 18516
mp 350 2876 18517
intro 18518
dne 18519
mp 342 2876 18520
mp 348 2876 2876
intro 18522
intro 18523
mp 350 2876 18524
intro 18525
dne 18526
+ 392 17
= 18528 18165
imp 18529 89
all 18530
imp 18531 89
= 18310 17
imp 18533 89
all 18534
+ 479 127
+ 17582 142
= 18536 18537
imp 18538 89
all 18539
imp 18540 89
* 8 17550
+ 18542 127
= 18528 18543
spec 18539 8 2876
* 18 17577
+ 18546 142
= 4223 18547
* 5 17550
+ 18549 127
refl 392
law 18551
subst 3459 392 18550 2876 18552
* 17 17577
+ 18554 142
+ 18555 1
= 18556 18547
* 17577 5
= 1 18558
refl 18310
law 18560
subst 18559 18310 17 2876 18561
subst 1461 17 18310 18562 3824
+ 18555 18558
= 18564 1
* 1 11114
* 5 11114
+ 817 127
+ 18567 18568
+ 5 18569
+ 4101 18570
+ 18566 18571
+ 1 18572
= 1 18547
= 18547 1
+ 18567 817
+ 5 18576
+ 4101 18577
+ 18566 18578
+ 1 18579
+ 18580 127
* 5 11176
* 17 11176
+ 18583 13236
+ 17 18584
+ 393 18585
+ 18582 18586
+ 5 18587
+ 18588 142
= 18589 1
+ 18579 127
+ 1 18591
+ 18587 142
+ 5 18593
= 18594 8
= 18593 1
+ 18578 127
+ 18566 18597
+ 18586 142
+ 18582 18599
+ 18582 1
= 18600 18601
= 18599 1
+ 18577 127
+ 4101 18604
+ 18585 142
+ 393 18606
+ 393 1
= 18607 18608
= 18606 1
+ 18576 127
+ 5 18611
+ 18584 142
+ 17 18613
= 18614 25
+ 18584 1
+ 13236 1
+ 18583 18617
= 18616 18618
* 392 479
* 127 18620
+ 18621 5
+ 18622 1
+ 18621 8
= 18623 18624
all 18625
spec 23 18567 2876
spec 18626 817 18627
spec 18619 127 18628
refl 18612
law 18630
subst 18615 18611 18569 18629 18631
+ 18585 1
+ 17 18616
= 18633 18634
+ 127 8
= 174 18636
all 18637
spec 23 5 2876
spec 18638 18576 18639
spec 18635 127 18640
subst 18610 18612 18570 18632 18641
refl 18605
law 18643
subst 18609 18604 18570 18642 18644
+ 18586 1
+ 393 18633
= 18646 18647
+ 9139 5
+ 18649 1
+ 9139 8
= 18650 18651
all 18652
spec 23 4101 2876
spec 18653 18577 18654
spec 18648 127 18655
subst 18603 18605 18571 18645 18656
refl 18598
law 18658
subst 18602 18597 18571 18657 18659
+ 18587 1
+ 18582 18646
= 18661 18662
* 17 18620
+ 18664 5
+ 18665 1
+ 18664 8
= 18666 18667
all 18668
spec 23 18566 2876
spec 18669 18578 18670
spec 18663 127 18671
subst 18596 18598 18572 18660 18672
refl 18592
law 18674
subst 18595 18591 18572 18673 18675
+ 18588 1
+ 5 18661
= 18677 18678
spec 23 1 2876
spec 22 18579 18680
spec 18679 127 18681
subst 18590 18592 18573 18676 18682
= 18547 4174
= 18546 1
+ 11114 255
+ 51 18686
* 13 18687
+ 11176 392
+ 51 18689
* 14034 18690
= 18691 1
+ 18566 4101
+ 1 18693
+ 18694 18577
+ 18582 393
+ 5 18696
+ 18697 18585
= 18698 1
+ 18693 18577
+ 1 18700
+ 18696 18585
+ 5 18702
= 18703 8
+ 18696 1
+ 18582 18608
= 18705 18706
spec 18669 4101 18670
spec 18707 18577 18708
refl 18701
law 18710
subst 18704 18700 18579 18709 18711
+ 18697 1
+ 5 18705
= 18713 18714
spec 22 18693 18680
spec 18715 18577 18716
subst 18699 18701 18580 18712 18717
* 1 18687
* 5 18687
+ 18719 18720
* 5 18690
* 17 18690
+ 18722 18723
= 18724 1
+ 18694 18720
+ 18697 18723
= 18727 18713
= 18723 1
* 5 18686
+ 1962 18730
* 17 18689
+ 3701 18732
= 18733 1
+ 5 18730
+ 17 18732
= 18736 25
+ 11176 1
* 17 18738
+ 18583 70
= 18739 18740
* 127 8
+ 163 793
= 18742 18743
all 18744
spec 74 5 2876
spec 18745 11114 18746
spec 18741 255 18747
refl 18735
law 18749
subst 18737 18730 18576 18748 18750
+ 1 18732
= 18733 18752
refl 18731
law 18754
subst 18753 1962 5 15277 18755
subst 18734 18735 18577 18751 18756
* 17 445
+ 3701 70
= 18758 18759
spec 18745 51 18746
spec 18760 18686 18761
subst 18729 18731 18577 18757 18762
refl 18726
law 18764
subst 18728 18720 18577 18763 18765
+ 1 18723
= 18724 18767
= 18722 1
* 1 18686
+ 52 18770
* 5 18689
+ 1962 18772
= 18773 1
+ 1 18770
+ 5 18772
= 18776 8
* 5 18738
+ 18582 59
= 18778 18779
spec 73 11114 4572
spec 18780 255 18781
refl 18775
law 18783
subst 18777 18770 18693 18782 18784
+ 1 18772
= 18773 18786
refl 18771
law 18788
subst 18787 52 1 4559 18789
subst 18774 18775 18694 18785 18790
spec 4571 18686 4573
subst 18769 18771 18694 18791 18792
refl 18721
law 18794
subst 18768 18719 18694 18793 18795
subst 18725 18726 18695 18766 18796
* 14034 1
+ 59 70
= 18798 18799
spec 80 1 2876
spec 79 5 18801
spec 18800 18687 18802
subst 18692 18721 18695 18797 18803
subst 18692 18695 18580 18718 18804
* 13 17550
* 14034 17577
= 18807 18798
= 17577 1
+ 18686 51
+ 18689 51
= 18811 1
+ 51 255
+ 11114 18813
+ 11176 445
+ 51 18738
= 18815 18816
+ 18620 8
+ 18620 1
+ 5 18819
= 18818 18820
all 18821
spec 34 11114 2876
spec 18822 51 18823
spec 18817 255 18824
+ 11114 15530
+ 392 51
+ 11176 18827
= 18828 18738
spec 13699 51 13700
refl 18826
law 18831
subst 18829 15530 18813 18830 18832
+ 18689 1
+ 11176 2334
= 18834 18835
+ 18620 5
+ 18837 1
= 18838 18818
all 18839
spec 23 11114 2876
spec 18840 255 18841
spec 18836 51 18842
subst 18812 18826 18814 18833 18843
subst 18812 18814 18687 18825 18844
s 18686
= 1 18811
+ 18686 0
s 18848
+ 18689 0
s 18850
= 18851 208
add0 18686
law 18853
refl 18849
law 18855
subst 18852 18848 18686 18854 18856
addS 18686 0
law 18858
subst 18812 18849 18846 18857 18859
refl 18810
law 18861
subst 18847 18810 18846 18860 18862
= 17577 208
= 17576 1
* 6487 255
* 18813 392
= 18867 1
+ 255 11114
spec 13699 11114 13700
+ 18246 11114
* 51 392
+ 18872 11176
+ 1 11176
= 18873 18874
spec 56 255 2876
refl 18871
law 18877
subst 18875 18246 255 18876 18878
* 18813 1
+ 55 1549
= 18880 18881
spec 6511 142 6512
spec 18882 255 18883
subst 18868 18871 18869 18879 18884
subst 18868 18869 18686 18870 18885
= 17576 5886
= 256 1
= 1 15530
= 15530 1
= 15204 208
add0 142
law 18892
refl 6523
law 18894
subst 18891 6522 142 18893 18895
addS 142 0
law 18897
subst 18890 6523 253 18896 18898
refl 6519
law 18900
subst 18889 6519 253 18899 18901
subst 18888 6519 6487 15533 18902
refl 17549
law 18904
subst 18887 253 6487 18903 18905
subst 18865 18866 18686 18886 18906
refl 17550
law 18908
subst 18864 17549 18686 18907 18909
subst 18809 18846 18810 18863 18910
subst 18809 18810 18687 18845 18911
refl 18806
law 18913
subst 18808 17550 18687 18912 18914
= 18546 17582
refl 18542
law 18917
subst 18916 8 13 14056 18918
subst 18685 18806 18688 18915 18919
subst 18685 18688 18580 18805 18920
refl 18543
law 18922
subst 18684 18542 18580 18921 18923
subst 18575 18581 18573 18683 18924
subst 18574 18543 18573 18925 18923
+ 18570 18694
+ 13236 142
+ 18583 18928
+ 17 18929
+ 18930 18697
= 18931 1
+ 4101 18569
+ 18566 18933
+ 1 18934
+ 5 18935
+ 393 18929
+ 18582 18937
+ 5 18938
+ 17 18939
= 18940 1
+ 5 18934
+ 1 18942
+ 17 18938
+ 5 18944
= 18945 8
= 18944 1
+ 5 18933
+ 18566 18948
+ 17 18937
+ 18582 18950
= 18951 18601
+ 17 18608
+ 393 25
= 18953 18954
+ 5 128
= 18636 18956
all 18957
spec 34 5 2876
spec 18958 4101 18959
spec 18955 18569 18960
refl 18949
law 18962
subst 18952 18948 18571 18961 18963
+ 17 18601
+ 18582 25
= 18965 18966
spec 18958 18566 18959
spec 18967 18933 18968
subst 18947 18949 18572 18964 18969
refl 18943
law 18971
subst 18946 18942 18572 18970 18972
spec 18958 1 18959
spec 32 18934 18974
subst 18941 18943 18573 18973 18975
+ 18569 18694
+ 5 18977
+ 18929 18697
+ 17 18979
= 18980 25
= 18979 1
+ 4101 18568
+ 18566 18983
+ 1 18984
+ 18567 18985
+ 393 18928
+ 18582 18987
+ 5 18988
+ 18583 18989
= 18990 1
+ 18567 18984
+ 1 18992
+ 18583 18988
+ 5 18994
= 18995 8
= 18994 1
+ 18567 18983
+ 18566 18998
+ 18583 18987
+ 18582 19000
= 19001 18601
+ 18583 18608
+ 18583 1
+ 393 19004
= 19003 19005
+ 18621 1
+ 5 19007
= 18624 19008
all 19009
spec 34 18567 2876
spec 19010 4101 19011
spec 19006 18568 19012
refl 18999
law 19014
subst 19002 18998 18933 19013 19015
+ 18583 18601
+ 18582 19004
= 19017 19018
spec 19010 18566 19011
spec 19019 18983 19020
subst 18997 18999 18934 19016 19021
refl 18993
law 19023
subst 18996 18992 18934 19022 19024
+ 18583 8
+ 5 19004
= 19026 19027
spec 19010 1 19011
spec 19028 18984 19029
subst 18991 18993 18935 19025 19030
+ 18568 18694
+ 18567 19032
+ 18928 18697
+ 18583 19034
= 19035 19004
= 19034 1
+ 4101 127
+ 18566 19038
+ 1 19039
+ 817 19040
+ 393 142
+ 18582 19042
+ 5 19043
+ 13236 19044
= 19045 1
+ 817 19039
+ 1 19047
+ 13236 19043
+ 5 19049
= 19050 8
= 19049 1
+ 817 19038
+ 18566 19053
+ 13236 19042
+ 18582 19055
= 19056 18601
+ 13236 18608
+ 393 18617
= 19058 19059
+ 10654 8
+ 10654 1
+ 5 19062
= 19061 19063
all 19064
spec 34 817 2876
spec 19065 4101 19066
spec 19060 127 19067
refl 19054
law 19069
subst 19057 19053 18983 19068 19070
+ 13236 18601
+ 18582 18617
= 19072 19073
spec 19065 18566 19066
spec 19074 19038 19075
subst 19052 19054 18984 19071 19076
refl 19048
law 19078
subst 19051 19047 18984 19077 19079
+ 13236 8
+ 5 18617
= 19081 19082
spec 19065 1 19066
spec 19083 19039 19084
subst 19046 19048 18985 19080 19085
+ 127 18694
+ 817 19087
+ 142 18697
+ 13236 19089
= 19090 18617
= 19089 1
+ 127 18693
+ 1 19093
+ 142 18696
+ 5 19095
= 19096 8
= 19095 1
+ 127 4101
+ 18566 19099
+ 142 393
+ 18582 19101
= 19102 18601
spec 4189 4101 4190
refl 19100
law 19105
subst 19103 19099 19038 19104 19106
+ 142 18601
+ 18582 143
= 19108 19109
+ 255 8
+ 5 2187
= 19111 19112
all 19113
spec 34 127 2876
spec 19114 18566 19115
spec 19110 4101 19116
subst 19098 19100 19039 19107 19117
refl 19094
law 19119
subst 19097 19093 19039 19118 19120
spec 19114 1 19115
spec 15524 18693 19122
subst 19092 19094 19040 19121 19123
refl 19088
law 19125
subst 19091 19087 19040 19124 19126
+ 18928 1
+ 13236 143
= 19128 19129
+ 10654 5
+ 19131 1
= 19132 19061
all 19133
spec 23 817 2876
spec 19134 127 19135
spec 19130 18694 19136
subst 19037 19088 19041 19127 19137
subst 19037 19041 18985 19086 19138
refl 19033
law 19140
subst 19036 19032 18985 19139 19141
+ 18929 1
+ 18583 19128
= 19143 19144
spec 18626 18568 18627
spec 19145 18694 19146
subst 18982 19033 18986 19142 19147
subst 18982 18986 18935 19031 19148
refl 18978
law 19150
subst 18981 18977 18935 19149 19151
+ 18930 1
+ 17 19143
= 19153 19154
spec 18638 18569 18639
spec 19155 18694 19156
subst 18932 18978 18936 19152 19157
subst 18932 18936 18573 18976 19158
+ 18570 18310
+ 18930 18558
= 19161 19153
= 18558 1
* 18687 1
* 18690 5
= 19165 1
* 18686 1
+ 55 19167
* 18689 5
+ 373 19169
= 19170 1
+ 1 19167
+ 5 19169
= 19173 8
= 19169 1
+ 11371 1549
* 11176 5
+ 19177 4445
= 19178 1
+ 18566 1549
+ 18582 4445
= 19181 18601
= 2385 5886
spec 66 255 2876
spec 19183 1 19184
refl 19180
law 19186
subst 19182 1549 4101 19185 19187
= 19178 14327
= 19177 1
* 142 4101
* 255 393
= 19192 1
* 4078 255
* 817 1
* 5 1549
= 19195 19196
spec 85 142 6013
spec 19197 255 19198
* 1582 255
* 1547 392
= 19201 5886
spec 11323 1 11324
refl 19200
law 19204
subst 19202 1582 4078 19203 19205
= 1 19201
* 4445 1
* 392 59
= 19208 19209
all 19210
spec 86 142 2876
spec 19211 1 19212
spec 11356 255 19213
subst 19207 19200 19191 19214 19205
subst 19193 19200 19194 19206 19215
subst 19193 19194 18566 19199 19216
* 255 4445
= 19218 1549
refl 11372
law 19220
subst 19219 1549 4101 19185 19221
* 11176 1
* 255 2385
= 19223 19224
spec 19211 255 19212
spec 19225 1 19226
subst 19190 11372 19191 19222 19227
subst 19190 19191 18566 19217 19228
refl 19176
law 19230
subst 19189 11371 18566 19229 19231
subst 19179 19180 18693 19188 19232
* 18689 1
+ 19223 2385
= 19234 19235
* 18837 1
* 18620 1
+ 19238 59
= 19237 19239
all 19240
spec 80 11114 2876
spec 19241 255 19242
spec 19236 1 19243
subst 19175 19176 18693 19233 19244
refl 19172
law 19246
subst 19174 19167 18693 19245 19247
+ 1 19169
= 19170 19249
refl 19168
law 19251
subst 19250 55 1 5304 19252
subst 19171 19172 18694 19248 19253
* 18690 1
+ 55 19234
= 19255 19256
spec 6511 18686 6512
spec 19257 1 19258
subst 19166 19168 18694 19254 19259
= 18558 64
subst 19261 17550 18687 18912 18561
subst 19163 19164 18694 19260 19262
refl 19160
law 19264
subst 19162 18310 18694 19263 19265
+ 1 18558
= 18564 19267
= 18555 1
= 18555 4174
= 18554 1
= 18554 70
refl 18549
law 19273
subst 19272 17550 18687 18912 19274
subst 19271 18720 18577 18763 19275
refl 18550
law 19277
subst 19270 18549 18577 19276 19278
subst 19269 18604 18570 18642 19279
+ 18550 18310
refl 19281
law 19282
subst 19268 18550 18570 19280 19283
subst 18565 19160 18927 19266 19284
subst 18565 18927 18573 19159 19285
subst 18565 18573 18543 18926 19286
subst 18557 18310 17 18563 19287
subst 18548 18550 392 18553 19288
mp 18544 18545 19289
intro 19290
mp 18541 2876 19291
intro 19292
gen 19293
mp 18535 2876 19294
intro 19295
dne 19296
mp 18532 2876 19297
intro 19298
gen 19299
mp 347 18527 19300
intro 19301
dne 19302
mp 1005 18521 19303
intro 19304
intro 19305
intro 19306
gen 19307
gen 19308
gen 19309
gen 19310
gen 19311
mp 1015 18514 19312
intro 19313
* 1111 1677
+ 127 19315
= 19316 1
* 1 1937
* 127 127
* 17 19319
* 1 19320
+ 17 1817
+ 5 19322
+ 19321 19323
+ 11424 19324
+ 19318 19325
+ 64 19326
* 5 1677
+ 19328 127
* 19329 253
+ 19330 17
= 1 19331
= 19331 1
+ 19321 19322
+ 11424 19334
+ 19318 19335
+ 64 19336
+ 19337 5
* 5 1812
* 142 142
* 127 19340
* 5 19341
+ 127 10828
+ 19342 19343
+ 11327 19344
+ 19339 19345
+ 5989 19346
+ 19347 17
= 19348 1
+ 19336 5
+ 64 19350
+ 19346 17
+ 5989 19352
+ 5989 1
= 19353 19354
= 19352 1
+ 19335 5
+ 19318 19357
+ 19345 17
+ 19339 19359
+ 19339 1
= 19360 19361
= 19359 1
+ 19334 5
+ 11424 19364
+ 19344 17
+ 11327 19366
+ 11327 1
= 19367 19368
= 19366 1
+ 19322 5
+ 19321 19371
+ 19343 17
+ 19342 19373
+ 19342 1
= 19374 19375
= 19373 1
+ 5 1817
+ 17 19378
+ 127 25
+ 17 128
= 19380 19381
spec 15525 5 15526
spec 19382 1817 19383
+ 1817 5
+ 17 19385
+ 10828 17
+ 127 19387
= 19388 128
+ 10828 1
+ 1 10828
= 19390 19391
spec 15 1817 2876
spec 19392 5 19393
refl 19386
law 19395
subst 19389 19385 19378 19394 19396
+ 19343 1
+ 127 19390
= 19398 19399
spec 15541 1817 15542
spec 19400 5 19401
subst 19377 19386 19379 19397 19402
subst 19377 19379 19323 19384 19403
refl 19372
law 19405
subst 19376 19371 19323 19404 19406
+ 19344 1
+ 19342 19398
= 19408 19409
* 255 255
* 142 19411
* 17 19412
+ 19413 5
+ 19414 1
+ 19413 8
= 19415 19416
all 19417
spec 23 19321 2876
spec 19418 19322 19419
spec 19410 5 19420
subst 19370 19372 19324 19407 19421
refl 19365
law 19423
subst 19369 19364 19324 19422 19424
+ 19345 1
+ 11327 19408
= 19426 19427
* 17 11114
+ 19429 5
+ 19430 1
+ 19429 8
= 19431 19432
all 19433
spec 23 11424 2876
spec 19434 19334 19435
spec 19428 5 19436
subst 19363 19365 19325 19425 19437
refl 19358
law 19439
subst 19362 19357 19325 19438 19440
+ 19346 1
+ 19339 19426
= 19442 19443
* 17 1217
+ 19445 5
+ 19446 1
+ 19445 8
= 19447 19448
all 19449
spec 23 19318 2876
spec 19450 19335 19451
spec 19444 5 19452
subst 19356 19358 19326 19441 19453
refl 19351
law 19455
subst 19355 19350 19326 19454 19456
+ 19347 1
+ 5989 19442
= 19458 19459
+ 19385 1
+ 1817 8
= 19461 19462
all 19463
spec 23 64 2876
spec 19464 19336 19465
spec 19460 5 19466
subst 19349 19351 19327 19457 19467
= 19331 42
= 19330 1
+ 11424 17
+ 64 19471
* 19472 4185
+ 11327 127
+ 5989 19474
* 19475 6487
= 19476 1
+ 64 19318
+ 19478 19335
+ 5989 19339
+ 19480 1
+ 5989 19361
= 19481 19482
spec 19464 19318 19465
spec 19483 19335 19484
* 64 4185
* 19471 4185
+ 19486 19487
* 5989 6487
* 19474 6487
+ 19489 19490
= 19491 1
+ 19478 19487
+ 19480 19490
= 19494 19481
= 19490 1
+ 11424 19321
+ 19497 19322
+ 11327 19342
+ 19499 1
+ 11327 19375
= 19500 19501
spec 19434 19321 19435
spec 19502 19322 19503
* 11424 4185
* 17 4185
+ 19505 19506
* 11327 6487
* 127 6487
+ 19508 19509
= 19510 1
+ 19497 19506
+ 19499 19509
= 19513 19500
= 19509 1
+ 3701 1817
+ 3679 10828
= 19517 19391
refl 19516
law 19519
subst 19518 3701 17 3710 19520
* 127 445
+ 3679 793
= 19522 19523
* 142 8
+ 1580 1582
= 19525 19526
all 19527
spec 74 17 2876
spec 19528 51 19529
spec 19524 127 19530
subst 19515 19516 19322 19521 19531
refl 19512
law 19533
subst 19514 19506 19322 19532 19534
+ 1 19509
= 19510 19536
= 19508 1
* 11424 51
* 11424 127
+ 19539 19540
* 11327 51
* 11327 142
+ 19542 19543
= 19544 1
+ 11424 19540
+ 11327 19543
= 19547 19368
= 19543 1
* 1817 127
* 1 19550
* 10828 142
* 5 19552
= 19553 59
spec 11491 127 11492
refl 19551
law 19556
subst 19554 19550 19320 19555 19557
* 11327 1
* 5 11489
= 19559 19560
spec 85 1817 6013
spec 19561 127 19562
subst 19549 19551 19321 19558 19563
refl 19546
law 19565
subst 19548 19540 19321 19564 19566
+ 1 19543
= 19544 19568
spec 53 11424 2876
refl 19541
law 19571
subst 19569 19539 11424 19570 19572
subst 19545 19546 19497 19567 19573
* 11327 445
+ 19542 19559
= 19575 19576
* 19429 8
* 19429 5
* 19429 1
+ 19579 19580
= 19578 19581
all 19582
spec 74 11424 2876
spec 19583 51 19584
spec 19577 127 19585
subst 19538 19541 19497 19574 19586
refl 19507
law 19588
subst 19537 19505 19497 19587 19589
subst 19511 19512 19498 19535 19590
* 19474 1
+ 19559 793
= 19592 19593
* 19430 1
+ 19580 59
= 19595 19596
all 19597
spec 80 11424 2876
spec 19598 17 19599
spec 19594 4185 19600
subst 19496 19507 19498 19591 19601
subst 19496 19498 19335 19504 19602
refl 19493
law 19604
subst 19495 19487 19335 19603 19605
+ 1 19490
= 19491 19607
= 19489 1
* 64 51
* 64 127
+ 19610 19611
* 5989 51
* 5989 142
+ 19613 19614
= 19615 1
+ 64 19611
+ 5989 19614
= 19618 19354
* 5989 1
* 5 70
= 19620 19621
spec 85 5 6013
spec 19622 127 19623
refl 19617
law 19625
subst 19619 19611 19318 19624 19626
+ 1 19614
= 19615 19628
spec 53 64 2876
refl 19612
law 19631
subst 19629 19610 64 19630 19632
subst 19616 19617 19478 19627 19633
* 5989 445
+ 19613 19620
= 19635 19636
* 1817 8
* 1817 5
+ 19639 11461
= 19638 19640
all 19641
spec 74 64 2876
spec 19642 51 19643
spec 19637 127 19644
subst 19609 19612 19478 19634 19645
refl 19488
law 19647
subst 19608 19486 19478 19646 19648
subst 19492 19493 19479 19606 19649
* 19475 1
+ 19620 19592
= 19651 19652
* 19385 1
+ 11461 59
= 19654 19655
all 19656
spec 80 64 2876
spec 19657 19471 19658
spec 19653 4185 19659
subst 19477 19488 19479 19650 19660
subst 19477 19479 19337 19485 19661
* 19472 276
* 19475 253
= 19664 19651
refl 19663
law 19666
subst 19665 276 4185 6536 19667
* 1 253
= 19330 19669
= 19329 1
+ 64 11424
+ 19672 17
+ 5989 11327
+ 19674 1
+ 5989 19368
= 19675 19676
spec 19464 11424 19465
spec 19677 17 19678
= 19329 4223
= 19328 1
* 1 19378
* 5 25
+ 5989 59
= 19683 19684
spec 73 5 4572
spec 19685 1817 19686
= 19328 59
= 1677 1
= 1677 42
refl 984
law 19691
subst 19690 898 1817 4178 19692
subst 19689 19385 19378 19394 19693
refl 987
law 19695
subst 19688 984 19378 19694 19696
subst 19681 19682 19672 19687 19697
refl 988
law 19699
subst 19680 987 19672 19698 19700
subst 19671 19673 19472 19679 19701
refl 989
law 19703
subst 19670 988 19472 19702 19704
subst 19470 19663 19473 19668 19705
subst 19470 19473 19337 19662 19706
refl 990
law 19708
subst 19469 989 19337 19707 19709
subst 19333 19338 19327 19468 19710
subst 19332 990 19327 19711 19709
+ 19321 19378
+ 11424 19713
+ 19318 19714
+ 64 19715
+ 17 19716
+ 17 10828
+ 19342 19718
+ 11327 19719
+ 19339 19720
+ 5989 19721
+ 127 19722
= 19723 1
+ 17 19715
+ 64 19725
+ 127 19721
+ 5989 19727
= 19728 19354
= 19727 1
+ 17 19714
+ 19318 19731
+ 127 19720
+ 19339 19733
= 19734 19361
= 19733 1
+ 17 19713
+ 11424 19737
+ 127 19719
+ 11327 19739
= 19740 19368
= 19739 1
+ 19321 19379
+ 127 19718
+ 19342 19744
= 19745 19375
refl 19743
law 19747
subst 19746 19379 19323 19384 19748
+ 127 19375
+ 19342 128
= 19750 19751
spec 15525 19321 15526
spec 19752 19378 19753
subst 19742 19743 19324 19749 19754
refl 19738
law 19756
subst 19741 19737 19324 19755 19757
+ 127 19368
+ 11327 128
= 19759 19760
spec 15525 11424 15526
spec 19761 19713 19762
subst 19736 19738 19325 19758 19763
refl 19732
law 19765
subst 19735 19731 19325 19764 19766
+ 127 19361
+ 19339 128
= 19768 19769
spec 15525 19318 15526
spec 19770 19714 19771
subst 19730 19732 19326 19767 19772
refl 19726
law 19774
subst 19729 19725 19326 19773 19775
+ 127 19354
+ 5989 128
= 19777 19778
spec 15525 64 15526
spec 19779 19715 19780
subst 19724 19726 19327 19776 19781
= 19316 128
= 19315 1
+ 1 578
+ 51 19785
* 19786 19378
+ 5 4254
+ 51 19788
* 19789 19718
= 19790 1
+ 19318 19497
+ 64 19792
+ 19378 19793
+ 19339 19499
+ 5989 19795
+ 19718 19796
= 19797 1
+ 19321 1817
+ 11424 19799
+ 19318 19800
+ 64 19801
+ 5 19802
+ 19342 10828
+ 11327 19804
+ 19339 19805
+ 5989 19806
+ 17 19807
= 19808 1
+ 5 19801
+ 64 19810
+ 17 19806
+ 5989 19812
= 19813 19354
= 19812 1
+ 5 19800
+ 19318 19816
+ 17 19805
+ 19339 19818
= 19819 19361
= 19818 1
+ 5 19799
+ 11424 19822
+ 17 19804
+ 11327 19824
= 19825 19368
+ 17 19375
+ 19342 25
= 19827 19828
spec 18958 19321 18959
spec 19829 1817 19830
refl 19823
law 19832
subst 19826 19822 19713 19831 19833
+ 17 19368
+ 11327 25
= 19835 19836
spec 18958 11424 18959
spec 19837 19799 19838
subst 19821 19823 19714 19834 19839
refl 19817
law 19841
subst 19820 19816 19714 19840 19842
+ 17 19361
+ 19339 25
= 19844 19845
spec 18958 19318 18959
spec 19846 19800 19847
subst 19815 19817 19715 19843 19848
refl 19811
law 19850
subst 19814 19810 19715 19849 19851
+ 17 19354
+ 5989 25
= 19853 19854
spec 18958 64 18959
spec 19855 19801 19856
subst 19809 19811 19716 19852 19857
+ 1817 19793
+ 5 19859
+ 10828 19796
+ 17 19861
= 19862 25
= 19861 1
+ 1817 19792
+ 64 19865
+ 10828 19795
+ 5989 19867
= 19868 19354
= 19867 1
+ 1817 19497
+ 19318 19871
+ 10828 19499
+ 19339 19873
= 19874 19361
= 19873 1
+ 1817 19321
+ 11424 19877
+ 10828 19342
+ 11327 19879
= 19880 19368
spec 19392 19321 19393
refl 19878
law 19883
subst 19881 19877 19799 19882 19884
+ 10828 19368
+ 11327 19390
= 19886 19887
+ 11114 8
+ 11114 1
+ 5 19890
= 19889 19891
all 19892
spec 34 1817 2876
spec 19893 11424 19894
spec 19888 19321 19895
subst 19876 19878 19800 19885 19896
refl 19872
law 19898
subst 19875 19871 19800 19897 19899
+ 10828 19361
+ 19339 19390
= 19901 19902
spec 19893 19318 19894
spec 19903 19497 19904
subst 19870 19872 19801 19900 19905
refl 19866
law 19907
subst 19869 19865 19801 19906 19908
+ 10828 19354
+ 5989 19390
= 19910 19911
spec 19893 64 19894
spec 19912 19792 19913
subst 19864 19866 19802 19909 19914
refl 19860
law 19916
subst 19863 19859 19802 19915 19917
+ 19718 1
+ 17 19390
= 19919 19920
spec 18638 1817 18639
spec 19921 19793 19922
subst 19798 19860 19803 19918 19923
subst 19798 19803 19716 19858 19924
* 51 19378
* 19785 19378
+ 19926 19927
* 51 19718
* 19788 19718
+ 19929 19930
= 19931 1
+ 19378 19927
+ 19718 19930
= 19934 19919
= 19930 1
+ 19318 19321
+ 19672 19937
+ 19339 19342
+ 19674 19939
= 19940 1
+ 11424 19937
+ 64 19942
+ 11327 19939
+ 5989 19944
= 19945 19354
+ 11327 19361
+ 19339 19368
= 19947 19948
+ 19429 1
+ 5 19950
= 19432 19951
all 19952
spec 34 11424 2876
spec 19953 19318 19954
spec 19949 19321 19955
refl 19943
law 19957
subst 19946 19942 19792 19956 19958
spec 19677 19937 19678
subst 19941 19943 19793 19959 19960
* 578 19378
+ 19682 19962
* 5 19718
* 4254 19718
+ 19964 19965
= 19966 1
+ 19672 19962
+ 19674 19965
= 19969 19675
= 19965 1
* 578 5
* 578 1817
+ 19972 19973
* 4254 17
* 4254 10828
+ 19975 19976
= 19977 1
+ 19318 19973
+ 19339 19976
= 19980 19361
= 19976 1
* 127 1817
* 1 19983
* 142 10828
* 5 19985
= 19986 59
= 19985 1
* 898 127
* 1676 142
= 19990 4078
refl 19989
law 19992
subst 19991 898 1817 4178 19993
= 1 19990
* 142 793
= 11411 19996
spec 11357 17 11358
spec 19997 127 19998
subst 19995 19989 19983 19999 19993
subst 19988 19989 19550 19994 20000
subst 19988 19550 19320 19555 20001
refl 19984
law 20003
subst 19987 19983 19320 20002 20004
spec 11439 1817 11440
subst 19982 19984 19321 20005 20006
refl 19979
law 20008
subst 19981 19973 19321 20007 20009
+ 1 19976
= 19977 20011
= 19975 1
* 1 163
* 5 161
= 20015 59
refl 20014
law 20017
subst 20016 163 1937 6349 20018
spec 11439 5 11440
subst 20013 20014 19318 20019 20020
refl 19974
law 20022
subst 20012 19972 19318 20021 20023
subst 19978 19979 19937 20010 20024
* 4254 25
+ 19975 11437
= 20026 20027
* 1807 8
* 1807 5
* 1807 1
+ 20030 20031
= 20029 20032
all 20033
spec 74 578 2876
spec 20034 5 20035
spec 20028 1817 20036
subst 19971 19974 19937 20025 20037
refl 19968
law 20039
subst 19970 19962 19937 20038 20040
+ 1 19965
= 19966 20042
refl 19963
law 20044
subst 20043 19682 19672 19687 20045
subst 19967 19968 19938 20041 20046
* 19788 1
+ 59 11437
= 20048 20049
spec 79 578 18801
spec 20050 19378 20051
subst 19936 19963 19938 20047 20052
subst 19936 19938 19793 19961 20053
refl 19933
law 20055
subst 19935 19927 19793 20054 20056
+ 1 19930
= 19931 20058
= 19929 1
* 51 1817
+ 373 20061
* 51 10828
+ 3859 20063
= 20064 1
+ 5 20061
+ 17 20063
= 20067 25
spec 56 1817 2876
refl 20066
law 20070
subst 20068 20061 1817 20069 20071
+ 1 20063
= 20064 20073
refl 20062
law 20075
subst 20074 373 5 3888 20076
subst 20065 20066 19378 20072 20077
* 51 25
+ 3859 55
= 20079 20080
* 51 8
+ 373 55
= 20082 20083
all 20084
spec 74 51 2876
spec 20085 5 20086
spec 20081 1817 20087
subst 20060 20062 19378 20078 20088
refl 19928
law 20090
subst 20059 19926 19378 20089 20091
subst 19932 19933 19794 20057 20092
* 19789 1
+ 55 20048
= 20094 20095
spec 6511 19785 6512
spec 20096 19378 20097
subst 19791 19928 19794 20093 20098
subst 19791 19794 19716 19925 20099
* 19786 984
* 19789 1677
= 20102 20094
refl 20101
law 20104
subst 20103 984 19378 19694 20105
* 1 1677
= 19315 20107
= 1111 1
+ 19785 51
+ 19788 51
= 20111 1
+ 51 578
+ 1 20113
+ 5 445
+ 51 8
= 20115 20116
spec 34 1 2876
spec 33 51 20118
spec 20117 578 20119
+ 578 51
+ 1 20121
+ 4254 51
+ 5 20123
= 20124 8
+ 1 4254
= 4255 20126
spec 15 578 2876
spec 20127 51 20128
refl 20122
law 20130
subst 20125 20121 20113 20129 20131
+ 19788 1
+ 5 4255
= 20133 20134
spec 22 578 18680
spec 20135 51 20136
subst 20112 20122 20114 20132 20137
subst 20112 20114 19786 20120 20138
s 19785
= 1 20111
+ 19785 0
s 20142
+ 19788 0
s 20144
= 20145 208
add0 19785
law 20147
refl 20143
law 20149
subst 20146 20142 19785 20148 20150
addS 19785 0
law 20152
subst 20112 20143 20140 20151 20153
refl 20110
law 20155
subst 20141 20110 20140 20154 20156
= 1111 208
= 261 1
* 4185 1
* 6487 5
= 20161 1
+ 55 793
+ 373 1580
= 20164 1
+ 1 793
+ 5 1580
= 20167 8
refl 20166
law 20169
subst 20168 793 578 11445 20170
+ 1 1580
= 20164 20172
refl 20163
law 20174
subst 20173 55 1 5304 20175
subst 20165 20166 19785 20171 20176
spec 6507 1 6513
subst 20162 20163 19785 20177 20178
= 261 64
refl 281
law 20181
subst 20180 276 4185 6536 20182
subst 20159 20160 19785 20179 20183
refl 983
law 20185
subst 20158 281 19785 20184 20186
subst 20109 20140 20110 20157 20187
subst 20109 20110 19786 20139 20188
refl 985
law 20190
subst 20108 983 19786 20189 20191
subst 19784 20101 19787 20106 20192
subst 19784 19787 19716 20100 20193
refl 986
law 20195
subst 19783 985 19716 20194 20196
subst 19317 19717 19327 19782 20197
subst 19317 19327 990 19712 20198
gen 20199
gen 20200
gen 20201
gen 20202
mp 995 19314 20203
intro 20204
imp 964 18133
all 20206
imp 20207 89
all 20208
imp 20209 89
imp 219 20210
all 20211
spec 20211 1 2876
mp 107 20213 4643
intro 20214
imp 293 18133
all 20216
imp 20217 89
all 20218
imp 20219 89
imp 249 20220
imp 20211 20221
all 20222
imp 5182 973
all 20224
imp 20225 89
all 20226
imp 20227 89
imp 112 20228
ind 20211
s 12493
* 20231 1
* 309 0
s 20233
= 20232 20234
imp 20235 89
all 20236
imp 20237 89
imp 5182 20238
all 20239
spec 20226 0 2876
mp 20240 20241 5209
intro 20242
intro 20243
mp 20229 20230 20244
spec 18075 5 18076
mp 117 20246 18078
mp 249 20247 2876
mp 219 2876 20248
* 17577 17
s 20250
= 18143 20251
imp 20252 89
all 20253
imp 20254 89
imp 11622 20255
all 20256
imp 20257 89
all 20258
imp 20259 89
* 929 5
= 20261 18311
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
all 20266
* 1035 5
= 20268 18323
imp 20269 89
all 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
imp 1644 20275
imp 3749 20276
imp 17575 20277
imp 3929 20278
imp 2969 3113
imp 756 20280
all 20281
* 1130 5
s 18349
= 20283 20284
imp 20285 89
all 20286
imp 20287 89
imp 20288 89
all 20289
imp 20290 89
imp 249 20291
imp 11609 20292
imp 20282 20293
imp 9948 20294
all 20295
imp 913 3308
imp 756 20297
all 20298
* 1162 5
* 16888 1
s 20301
= 20300 20302
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
all 20307
imp 20308 89
imp 249 20309
imp 924 20310
imp 20299 20311
imp 11724 20312
all 20313
all 20314
spec 945 127 2876
spec 20315 17 20316
spec 20296 17 20317
spec 20279 5 20318
mp 909 20319 2876
mp 920 20320 2876
mp 3745 20321 3787
mp 1184 20322 2876
* 18454 17
s 20324
= 18482 20325
imp 20326 89
all 20327
imp 20328 89
imp 14578 20329
all 20330
imp 20331 89
all 20332
imp 20333 89
= 7 474
imp 20335 89
all 20336
imp 20337 89
* 17826 1
* 17857 17
s 20340
= 20339 20341
imp 20342 89
all 20343
imp 20344 89
imp 20338 20345
all 20346
imp 20347 89
all 20348
imp 20349 89
* 142 20325
+ 20351 17
* 18454 20352
s 20353
= 18482 20354
imp 20355 89
all 20356
imp 20357 89
imp 14578 20358
all 20359
* 17 18311
+ 20361 1
spec 20348 20362 2876
* 1162 1
= 20364 5
imp 20365 89
all 20366
imp 20367 89
s 18558
* 18197 20369
* 127 20369
+ 20371 5
* 17577 20372
s 20373
= 1 20354
* 18454 1
s 20376
* 142 20377
+ 20378 1
* 18454 20379
s 20380
* 18456 20377
= 20381 20382
* 17857 1
s 20384
* 5 20385
+ 20386 1
* 17857 20387
s 20388
* 17857 5
s 20390
* 20391 20385
= 20389 20392
all 20393
spec 956 17577 2876
spec 20394 127 20395
spec 20383 5 20396
refl 20374
law 20398
subst 20375 20374 20370 20397 20399
imp 2553 89
* 18456 20325
= 18482 20402
imp 20403 89
all 20404
imp 20405 89
* 17857 255
s 20407
= 20364 20408
imp 20409 89
all 20410
imp 20411 89
* 20408 5
= 20364 20413
imp 20414 89
all 20415
imp 20416 89
imp 20412 20417
= 18406 17
imp 20419 89
all 20420
imp 20421 89
= 18406 69
imp 20423 89
all 20424
imp 20425 89
imp 20422 20426
all 20427
* 208 392
s 20429
spec 867 20430 2876
spec 20428 18197 20431
spec 20418 20369 20432
= 20339 20408
imp 20434 89
all 20435
imp 20436 89
imp 3223 20437
spec 20438 1 2876
spec 225 1 2876
spec 224 142 20440
spec 620 142 11623
mp 14578 20442 2876
mp 2822 20441 20443
mp 20401 20444 2876
mp 1685 20439 20445
mp 18486 20433 20446
mp 20406 2876 20447
intro 20448
* 17857 127
s 20450
* 20408 20451
= 20339 20452
imp 20453 89
all 20454
imp 20455 89
subst 706 1 142 2876 4071
* 474 531
s 20458
* 20459 1
= 20460 5
imp 20461 89
all 20462
imp 20463 89
* 20369 18197
= 1 20402
* 18456 1
* 1 18456
= 20467 20468
spec 66 18197 2876
spec 20469 20369 20470
refl 20370
law 20472
subst 20466 20370 20465 20471 20473
* 16858 1
= 20475 20325
imp 20476 89
all 20477
imp 20478 89
= 20460 20451
imp 20480 89
all 20481
imp 20482 89
* 20451 5
= 20460 20484
imp 20485 89
all 20486
imp 20487 89
imp 20483 20488
* 1901 1167
s 20490
* 20491 1
= 20492 17
imp 20493 89
all 20494
imp 20495 89
= 20492 69
imp 20497 89
all 20498
imp 20499 89
imp 20496 20500
all 20501
spec 867 16829 2876
spec 20502 20369 20503
spec 20489 18197 20504
* 16829 17
= 20506 20369
spec 20477 17 2876
mp 20507 20508 2876
intro 20509
mp 20479 20505 20510
subst 20464 20465 20370 20474 20511
subst 20456 142 1 20457 20512
mp 20406 2876 20513
intro 20514
mp 20401 20449 20515
intro 20516
dne 20517
subst 20368 20370 20374 20400 20518
intro 20519
gen 20520
mp 20360 20363 20521
intro 20522
mp 20350 2876 20523
intro 20524
gen 20525
mp 20264 2876 20526
intro 20527
dne 20528
mp 20334 2876 20529
intro 20530
gen 20531
mp 20267 20323 20532
intro 20533
dne 20534
mp 20260 2876 20535
intro 20536
gen 20537
mp 20209 20249 20538
intro 20539
dne 20540
intro 20541
intro 20542
gen 20543
mp 20223 20245 20544
mp 20212 20215 20545
intro 20546
intro 20547
gen 20548
gen 20549
mp 982 20205 20550
intro 20551
* 17 6305
+ 20553 5
* 127 20554
s 20555
= 20556 1
* 17 17
* 5 20558
* 1 20559
+ 2221 5989
+ 20560 20561
+ 51 20562
s 898
* 20564 6305
= 1 20565
= 20565 1
+ 51 5989
+ 51 2221
* 20568 20569
+ 51 1817
* 20571 6339
= 20572 1
+ 20560 5989
+ 20569 20574
* 5 19320
+ 20576 1817
+ 6339 20577
= 20578 1
+ 2221 20574
+ 51 20580
+ 1937 20577
+ 51 20582
= 20583 445
+ 20576 1
+ 1937 20585
+ 1937 1
+ 20576 20587
= 20586 20588
+ 1812 8
+ 5 6343
= 20590 20591
all 20592
spec 34 2221 2876
spec 20593 20560 20594
spec 20589 5989 20595
refl 20581
law 20597
subst 20584 20580 20562 20596 20598
+ 6339 1
+ 51 20587
= 20600 20601
+ 4920 1
= 20603 20116
all 20604
spec 23 51 2876
spec 20605 2221 20606
spec 20602 20574 20607
subst 20579 20581 20563 20599 20608
* 51 20569
* 5989 20569
+ 20610 20611
* 51 6339
* 1817 6339
+ 20613 20614
= 20615 1
+ 20569 20611
+ 6339 20614
= 20618 20600
= 20614 1
+ 5989 20560
+ 1817 1
+ 1 1817
= 20622 20623
spec 15 5989 2876
spec 20624 20560 20625
* 5989 2221
+ 19613 20627
* 1817 51
* 1817 1937
+ 20629 20630
= 20631 1
+ 5989 20627
+ 1817 20630
= 20634 20622
= 20630 1
* 1 20558
* 5 20637
* 5 19319
* 17 20639
= 20640 1
* 64 20558
spec 19622 20558 19623
* 59 20558
* 69 19319
* 1 19319
= 20645 20646
refl 20644
law 20648
subst 20647 59 64 10779 20649
= 1 20645
spec 11342 1 11343
spec 84 20558 20652
subst 20651 20644 20638 20653 20649
subst 20641 20644 20642 20650 20654
subst 20641 20642 20560 20643 20655
* 17 2221
* 5 20657
* 127 1937
* 17 20659
= 20660 70
= 20659 1
* 2221 17
spec 11468 17 11469
* 70 17
* 163 127
= 20666 578
refl 20665
law 20668
subst 20667 70 2221 10968 20669
= 1 20666
spec 11341 17 11479
subst 20671 20665 20657 20672 20669
subst 20662 20665 20663 20670 20673
subst 20662 20663 20637 20664 20674
refl 20658
law 20676
subst 20661 20657 20637 20675 20677
spec 13358 2221 13359
subst 20636 20658 20638 20678 20679
subst 20636 20638 20560 20656 20680
refl 20633
law 20682
subst 20635 20627 20560 20681 20683
+ 1 20630
= 20631 20685
spec 53 5989 2876
refl 20628
law 20688
subst 20686 19613 5989 20687 20689
subst 20632 20633 20621 20684 20690
* 1817 445
+ 20629 11461
= 20692 20693
* 10828 8
+ 11329 11489
= 20695 20696
all 20697
spec 74 5989 2876
spec 20698 51 20699
spec 20694 2221 20700
subst 20620 20628 20621 20691 20701
subst 20620 20621 20574 20626 20702
refl 20617
law 20704
subst 20619 20611 20574 20703 20705
+ 1 20614
= 20615 20707
= 20613 1
* 51 2221
+ 10307 20710
* 51 1937
+ 10307 20712
= 20713 1
+ 51 20710
+ 51 20712
= 20716 445
spec 56 2221 2876
refl 20715
law 20719
subst 20717 20710 2221 20718 20720
+ 1 20712
= 20713 20722
refl 20711
law 20724
subst 20723 10307 51 10308 20725
subst 20714 20715 20569 20721 20726
* 51 445
+ 10307 55
= 20728 20729
spec 20085 51 20086
spec 20730 2221 20731
subst 20709 20711 20569 20727 20732
refl 20612
law 20734
subst 20708 20610 20569 20733 20735
subst 20616 20617 20575 20706 20736
* 20571 1
+ 55 11461
= 20738 20739
spec 6511 5989 6512
spec 20740 20569 20741
subst 20573 20612 20575 20737 20742
subst 20573 20575 20563 20609 20743
* 20568 947
* 20571 6305
= 20746 20738
= 6305 1
+ 2221 51
+ 1 1937
= 20587 20750
spec 15 2221 2876
spec 20751 51 20752
s 2221
= 1 6342
= 6342 1
+ 2221 0
s 20757
= 6360 208
add0 2221
law 20760
refl 20758
law 20762
subst 20759 20757 2221 20761 20763
addS 2221 0
law 20765
subst 20756 20758 20754 20764 20766
refl 20749
law 20768
subst 20755 20749 20754 20767 20769
= 6305 208
refl 947
law 20772
subst 20771 70 2221 10968 20773
subst 20748 20754 20749 20770 20774
subst 20748 20749 20569 20753 20775
refl 20745
law 20777
subst 20747 947 20569 20776 20778
* 1 6305
= 20565 20780
= 20564 1
+ 5989 51
spec 20624 51 20625
s 5989
+ 1817 51
= 1 20786
= 20786 1
+ 5989 0
s 20789
+ 1817 0
s 20791
= 20792 208
add0 5989
law 20794
refl 20790
law 20796
subst 20793 20789 5989 20795 20797
addS 5989 0
law 20799
subst 20788 20790 20785 20798 20800
refl 20783
law 20802
subst 20787 20783 20785 20801 20803
= 20564 208
refl 952
law 20806
subst 20805 69 5989 10858 20807
subst 20782 20785 20783 20804 20808
subst 20782 20783 20568 20784 20809
refl 953
law 20811
subst 20781 952 20568 20810 20812
subst 20567 20745 20570 20779 20813
subst 20567 20570 20563 20744 20814
subst 20566 953 20563 20815 20812
+ 20562 51
+ 1937 1817
+ 20576 20818
+ 20819 51
= 20820 1
+ 51 20561
+ 20560 20822
+ 20576 445
+ 51 20585
= 20824 20825
* 17 19341
+ 20827 8
+ 20827 1
+ 5 20829
= 20828 20830
all 20831
spec 34 20560 2876
spec 20832 51 20833
spec 20826 20561 20834
+ 20561 51
+ 20560 20836
+ 20818 51
+ 20576 20838
= 20839 20585
= 20838 1
+ 2221 20568
+ 1937 445
= 20843 20601
spec 20593 51 20594
spec 20844 5989 20845
+ 2221 20783
+ 1937 20786
= 20848 20587
refl 20847
law 20850
subst 20849 20783 20568 20784 20851
+ 20818 1
+ 1937 20622
= 20853 20854
+ 1812 5
+ 20856 1
= 20857 20590
all 20858
spec 23 2221 2876
spec 20859 5989 20860
spec 20855 51 20861
subst 20841 20847 20842 20852 20862
subst 20841 20842 20822 20846 20863
refl 20837
law 20865
subst 20840 20836 20822 20864 20866
+ 20819 1
+ 20576 20853
= 20868 20869
+ 20827 5
+ 20871 1
= 20872 20828
all 20873
spec 23 20560 2876
spec 20874 20561 20875
spec 20870 51 20876
subst 20821 20837 20823 20867 20877
subst 20821 20823 20563 20835 20878
s 20562
= 1 20820
+ 20562 0
s 20882
+ 20819 0
s 20884
= 20885 208
add0 20562
law 20887
refl 20883
law 20889
subst 20886 20882 20562 20888 20890
addS 20562 0
law 20892
subst 20821 20883 20880 20891 20893
refl 20817
law 20895
subst 20881 20817 20880 20894 20896
= 20556 208
= 20555 1
* 1 5989
+ 20900 5
+ 1 20901
* 17 20902
* 5 1817
+ 20904 17
+ 5 20905
* 127 20906
= 20907 1
* 17 20901
+ 70 20909
* 127 20905
+ 163 20911
= 20912 1
+ 2221 20909
+ 1937 20911
= 20915 20587
= 20911 1
* 17 20900
+ 20918 69
* 127 20904
+ 20920 898
= 20921 1
+ 20560 69
+ 20576 898
= 20924 20585
refl 20923
law 20926
subst 20925 69 5989 10858 20927
+ 1 898
= 20921 20929
= 20920 1
* 17 5989
* 1 20932
* 5 19983
= 20934 59
= 19983 1
* 5989 17
spec 13358 17 13359
* 69 17
= 19989 578
refl 20939
law 20941
subst 20940 69 5989 10858 20942
= 1 19989
spec 13368 17 13369
subst 20944 20939 20932 20945 20942
subst 20936 20939 20937 20943 20946
subst 20936 20937 20559 20938 20947
refl 20933
law 20949
subst 20935 20932 20559 20948 20950
* 2221 5989
spec 11468 5989 11469
* 70 5989
* 163 1817
= 20955 11424
refl 20954
law 20957
subst 20956 70 2221 10968 20958
= 1 20955
spec 11341 5989 11479
subst 20960 20954 20918 20961 20958
subst 20931 20954 20952 20959 20962
subst 20931 20952 20933 20953 20963
subst 20931 20933 20560 20951 20964
refl 20919
law 20966
subst 20930 20918 20560 20965 20967
subst 20922 20923 20574 20928 20968
+ 20904 1
* 127 20970
+ 20920 793
= 20971 20972
spec 19528 20900 19529
spec 20973 5 20974
subst 20917 20919 20574 20969 20975
refl 20914
law 20977
subst 20916 20909 20574 20976 20978
+ 1 20911
= 20912 20980
refl 20910
law 20982
subst 20981 70 2221 10968 20983
subst 20913 20914 20580 20979 20984
spec 19528 1 19529
spec 18744 20901 20986
subst 20908 20910 20580 20985 20987
subst 20908 20580 20562 20596 20988
= 20555 793
= 20554 1
+ 20901 1
+ 20905 5
= 20993 1
+ 20900 13
+ 20904 8
+ 5 20970
= 20996 20997
* 17 10828
+ 20999 8
+ 20999 1
+ 5 21001
= 21000 21002
all 21003
spec 34 20900 2876
spec 21004 1 21005
spec 20998 5 21006
+ 20900 8
+ 20904 18
= 21009 20970
refl 21008
law 21011
subst 21010 8 13 14056 21012
+ 20905 1
+ 20904 25
= 21014 21015
+ 20999 5
+ 21017 1
= 21018 21000
all 21019
spec 23 20900 2876
spec 21020 5 21021
spec 21016 1 21022
subst 20994 21008 20995 21013 21023
subst 20994 20995 20902 21007 21024
= 20554 13
= 20553 1
* 5 20569
* 17 6339
= 21029 1
+ 5 20900
spec 4926 20900 4927
* 5 2221
+ 1962 21033
* 17 1937
+ 3701 21035
= 21036 1
+ 5 21033
+ 17 21035
= 21039 25
= 21035 1
* 64 17
spec 19622 17 19623
* 59 17
* 69 127
= 21045 578
refl 21044
law 21047
subst 21046 59 64 10779 21048
= 1 21045
spec 84 17 20652
subst 21050 21044 21033 21051 21048
subst 21041 21044 21042 21049 21052
subst 21041 21042 20900 21043 21053
refl 21038
law 21055
subst 21040 21033 20900 21054 21056
+ 1 21035
= 21036 21058
refl 21034
law 21060
subst 21059 1962 5 15277 21061
subst 21037 21038 21031 21057 21062
spec 18760 2221 18761
subst 21030 21034 21031 21063 21064
subst 21030 21031 20901 21032 21065
= 20553 70
refl 948
law 21068
subst 21067 947 20569 20776 21069
subst 21027 21028 20901 21066 21070
refl 949
law 21072
subst 21026 948 20901 21071 21073
subst 20991 20992 20902 21025 21074
refl 950
law 21076
subst 20990 949 20902 21075 21077
subst 20899 20903 20562 20989 21078
refl 951
law 21080
subst 20898 950 20562 21079 21081
subst 20557 20880 20817 20897 21082
subst 20557 20817 20563 20879 21083
subst 20557 20563 953 20816 21084
gen 21085
gen 21086
gen 21087
mp 957 20552 21088
intro 21089
* 16187 5
* 16829 1
s 21092
= 21091 21093
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
= 58 255
imp 21101 89
all 21102
spec 17574 208 2876
spec 449 1 2876
mp 449 21104 21105
= 128 142
imp 21107 89
all 21108
imp 21109 89
spec 11630 127 11631
+ 208 5
= 21112 17
spec 962 5 2876
+ 6 17
= 21115 1
+ 51 13
+ 183 5
= 1 21118
= 21118 1
+ 4183 5
= 21121 1
+ 51 18
= 21123 445
refl 20116
law 21125
subst 21124 8 13 14056 21126
+ 4183 1
+ 51 25
= 21128 21129
spec 20605 5 20606
spec 21130 1 21131
subst 21122 20116 21117 21127 21132
= 21118 13
refl 7
law 21135
subst 21134 6 4920 4945 21136
subst 21120 20603 21117 21133 21137
subst 21119 7 21117 21138 21136
+ 445 5
spec 20605 1 20606
spec 20604 5 21141
= 21115 42
refl 21112
law 21144
subst 21143 208 445 5472 21145
subst 21116 21140 21117 21142 21146
subst 21116 21117 7 21139 21147
subst 21116 7 17 2876 21148
mp 21113 21114 21149
intro 21150
mp 964 21111 21151
mp 21110 21152 2876
mp 1644 21106 21153
* 17712 5
s 20475
= 21155 21156
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
* 16187 1
* 16186 16186
* 16186 21165
s 21166
= 21164 21167
imp 21168 89
all 21169
= 445 16186
imp 21171 89
all 21172
imp 21173 89
spec 896 925 2876
= 445 261
imp 21176 89
all 21177
imp 21178 89
imp 756 21179
imp 12444 21180
spec 859 183 2876
spec 21181 255 21182
mp 12440 21183 18289
mp 9948 21184 2876
mp 21174 21175 21185
* 256 531
s 21187
* 21188 5
s 20460
= 21189 21190
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
all 21195
imp 21196 89
* 253 17711
* 6265 21198
+ 21199 5
* 17712 21200
= 21201 21156
imp 21202 89
all 21203
imp 21204 89
* 276 16186
* 1981 21206
+ 21207 1
spec 21195 21208 2876
* 16187 21208
* 16829 21207
s 21211
= 21210 21212
spec 21203 21207 2876
= 21201 1
* 16187 21207
+ 21216 21164
* 17712 21199
+ 21218 21155
= 21219 1
+ 21216 21167
* 17711 17711
* 17711 21222
s 21223
+ 21218 21224
= 21225 1
* 1034 21207
s 21227
+ 21216 21228
* 16742 21199
s 21230
+ 21218 21231
= 21232 1
+ 16187 1034
* 21234 21207
s 21235
+ 17712 16742
* 21237 21199
s 21238
* 1 21199
s 21240
= 21239 21241
= 1 16858
= 16858 1
+ 276 183
* 21245 392
s 21246
+ 253 276
* 21248 479
s 21249
= 21250 1
+ 16186 1034
s 21252
= 1 21237
+ 17712 1
+ 17711 1
s 21256
= 21255 21257
spec 11 16186 2876
spec 21258 1034 21259
refl 21234
law 21261
subst 21254 21234 21253 21260 21262
= 21250 208
* 21248 1
+ 264 281
= 21265 21266
+ 256 5
* 21268 1
* 256 1
+ 21270 59
= 21269 21271
all 21272
spec 80 276 2876
spec 21273 183 21274
spec 21267 392 21275
refl 21247
law 21277
subst 21264 21246 21252 21276 21278
subst 21251 21253 21234 21263 21279
s 6003
= 16858 21281
+ 276 17
s 21283
= 1 21248
addS 276 17
law 21286
refl 21245
law 21288
subst 21285 21245 21284 21287 21289
= 256 208
+ 253 127
= 1 21292
refl 21283
law 21294
subst 21293 21283 142 2876 21295
refl 253
law 21297
subst 21291 142 21283 21296 21298
subst 18888 21284 21245 21290 21299
refl 16829
law 21301
subst 21282 253 21245 21300 21302
subst 21244 21247 21234 21280 21303
subst 21243 16829 21234 21304 21302
refl 21236
law 21306
subst 21242 21234 16829 21305 21307
+ 21216 21227
s 21309
+ 21218 21230
s 21311
= 21312 208
= 1 21238
* 21237 1
* 17712 1
* 16742 1
+ 21316 21317
= 21315 21318
+ 21188 5
* 21320 1
* 21188 1
+ 21322 59
= 21321 21323
all 21324
spec 80 16187 2876
spec 21325 1034 21326
spec 21319 21207 21327
refl 21235
law 21329
subst 21314 21235 21309 21328 21330
refl 21310
law 21332
subst 21313 21309 21235 21331 21333
addS 21216 21227
law 21335
subst 21233 21310 21236 21334 21336
subst 21233 21236 21212 21308 21337
+ 21218 208
= 21225 21339
= 1 21230
= 21230 1
* 183 1981
* 392 21206
* 21343 21344
* 479 21198
* 1 21346
= 21347 21223
* 276 6265
= 1 21349
= 21349 1
* 276 12505
* 276 17
* 253 21353
= 21354 264
refl 21352
law 21356
subst 21355 12505 392 2876 21357
+ 20904 1937
+ 5989 21359
+ 5 21360
= 1 21354
= 21354 1
+ 5 5989
* 4185 21364
* 6487 19322
= 21366 1
+ 21364 21359
+ 19322 1
+ 17 20622
= 21369 21370
spec 18638 5989 18639
spec 21371 21359 21372
* 51 21364
* 127 21364
+ 21374 21375
* 51 19322
* 142 19322
+ 21377 21378
= 21379 1
+ 21364 21375
+ 19322 21378
= 21382 21369
= 21378 1
+ 1937 20904
spec 6345 20904 6346
* 127 5989
+ 163 21387
* 142 1817
+ 161 21389
= 21390 1
+ 1937 21387
+ 1812 21389
= 21393 6343
= 21389 1
* 5 898
* 17 1676
= 21397 70
refl 21396
law 21399
subst 21398 898 1817 4178 21400
* 1937 17
spec 11338 17 11344
* 163 17
* 161 127
= 21405 578
refl 21404
law 21407
subst 21406 163 1937 6349 21408
= 1 21405
spec 11353 17 11359
subst 21410 21404 21387 21411 21408
subst 21395 21404 21402 21409 21412
subst 21395 21402 21396 21403 21413
subst 21395 21396 20904 21401 21414
refl 21392
law 21416
subst 21394 21387 20904 21415 21417
+ 1 21389
= 21390 21419
refl 21388
law 21421
subst 21420 163 1937 6349 21422
subst 21391 21392 21385 21418 21423
* 142 25
+ 161 1582
= 21425 21426
spec 4214 5 4215
spec 21427 5989 21428
subst 21384 21388 21385 21424 21429
subst 21384 21385 21359 21386 21430
refl 21381
law 21432
subst 21383 21375 21359 21431 21433
+ 1 21378
= 21379 21435
= 21377 1
* 51 5989
+ 373 21438
+ 3859 20061
= 21440 1
+ 5 21438
+ 17 20061
= 21443 25
spec 56 5989 2876
refl 21442
law 21446
subst 21444 21438 5989 21445 21447
+ 1 20061
= 21440 21449
refl 21439
law 21451
subst 21450 373 5 3888 21452
subst 21441 21442 21364 21448 21453
spec 20081 5989 20087
subst 21437 21439 21364 21454 21455
refl 21376
law 21457
subst 21436 21374 21364 21456 21458
subst 21380 21381 21368 21434 21459
spec 6507 21364 6513
subst 21367 21376 21368 21460 21461
subst 21367 21368 21361 21373 21462
* 4185 12505
* 6487 21353
= 21465 6505
= 21353 1
* 4183 5
* 4185 17
= 21469 1
+ 373 69
+ 3859 898
= 21472 1
+ 5 69
+ 17 898
= 21475 25
refl 21474
law 21477
subst 21476 69 5989 10858 21478
= 21472 20929
refl 21471
law 21481
subst 21480 373 5 3888 21482
subst 21473 21474 21364 21479 21483
= 20160 20163
spec 6511 17 6512
spec 21485 5 21486
subst 21470 21471 21364 21484 21487
= 21353 2221
refl 12505
law 21490
subst 21489 183 4183 4246 21491
subst 21467 21468 21364 21488 21492
refl 21464
law 21494
subst 21466 12505 21364 21493 21495
* 1 21353
= 21354 21497
subst 21498 276 4185 6536 21357
subst 21363 21464 21365 21496 21499
subst 21363 21365 21361 21463 21500
subst 21362 21352 21361 21501 21357
* 4183 6483
+ 17 1812
* 4185 21504
= 21505 1
+ 5989 20904
+ 6483 21507
+ 1817 20999
+ 21504 21509
= 21510 1
+ 1937 21507
+ 5 21512
+ 1812 21509
+ 17 21514
= 21515 25
= 21514 1
+ 5989 21385
+ 1812 20999
+ 1817 21519
= 21520 20622
refl 21518
law 21522
subst 21521 21385 21359 21386 21523
+ 1812 20622
+ 1817 6343
= 21525 21526
+ 1217 8
+ 1217 1
+ 5 21529
= 21528 21530
all 21531
spec 34 1937 2876
spec 21532 5989 21533
spec 21527 20904 21534
subst 21517 21518 21360 21524 21535
refl 21513
law 21537
subst 21516 21512 21360 21536 21538
+ 21504 1
+ 17 6343
= 21540 21541
spec 18638 1937 18639
spec 21542 21507 21543
subst 21511 21513 21361 21539 21544
* 51 6483
* 17 6483
+ 21546 21547
* 51 21504
* 127 21504
+ 21549 21550
= 21551 1
+ 6483 21547
+ 21504 21550
= 21554 21540
= 21550 1
+ 69 21035
* 127 1812
+ 898 21558
= 21559 1
+ 5989 21035
+ 1817 21558
= 21562 20622
= 21558 1
* 5989 127
spec 13358 127 13359
* 898 142
= 21567 4078
refl 21045
law 21569
subst 21568 69 5989 10858 21570
= 1 21567
spec 13368 127 13369
subst 21572 21045 21035 21573 21570
subst 21564 21045 21565 21571 21574
subst 21564 21565 20904 21566 21575
refl 21561
law 21577
subst 21563 21035 20904 21576 21578
+ 1 21558
= 21559 21580
refl 21557
law 21582
subst 21581 69 5989 10858 21583
subst 21560 21561 21507 21579 21584
* 127 25
+ 898 793
= 21586 21587
spec 19528 5 19529
spec 21588 1937 21589
subst 21556 21557 21507 21585 21590
refl 21553
law 21592
subst 21555 21547 21507 21591 21593
+ 1 21550
= 21551 21595
= 21549 1
+ 373 20712
* 51 1812
+ 3859 21599
= 21600 1
+ 5 20712
+ 17 21599
= 21603 25
spec 56 1937 2876
refl 21602
law 21606
subst 21604 20712 1937 21605 21607
+ 1 21599
= 21600 21609
refl 21598
law 21611
subst 21610 373 5 3888 21612
subst 21601 21602 6483 21608 21613
spec 20081 1937 20087
subst 21597 21598 6483 21614 21615
refl 21548
law 21617
subst 21596 21546 6483 21616 21618
subst 21552 21553 21508 21594 21619
spec 21485 6483 21486
subst 21506 21548 21508 21620 21621
subst 21506 21508 21361 21545 21622
* 4183 1981
* 4185 6265
= 21625 20160
refl 21624
law 21627
subst 21626 1981 6483 6540 21628
* 1 6265
= 21349 21630
refl 21343
law 21632
subst 21631 183 4183 4246 21633
subst 21351 21624 21503 21629 21634
subst 21351 21503 21361 21623 21635
subst 21351 21361 21352 21502 21636
subst 21351 21352 16186 21358 21637
subst 21350 21343 16186 21638 21633
* 17711 1
= 21640 21223
= 1 21346
= 21346 1
* 392 276
* 21644 16186
* 479 253
* 21646 17711
* 1 17711
= 21647 21648
spec 6004 276 6005
refl 21645
law 21651
subst 21649 21644 16186 21650 21652
= 1 21647
* 21646 1
* 479 264
= 21655 21656
spec 6032 276 6033
spec 21657 16186 21658
subst 21654 21645 21344 21659 21652
subst 21643 21645 21165 21653 21660
refl 21344
law 21662
subst 21642 21344 21165 21661 21663
refl 21166
law 21665
subst 21641 21165 21344 21664 21666
subst 21348 16186 21343 21639 21667
* 6265 1
* 16742 21669
* 21349 5390
= 21670 21671
* 16788 59
* 261 5636
= 21673 21674
all 21675
* 256 17
* 21677 59
* 551 70
= 21678 21679
all 21680
all 21681
spec 904 183 2876
spec 21682 392 21683
spec 21676 1981 21684
spec 21672 21206 21685
subst 21342 21345 21166 21668 21686
refl 21227
law 21688
subst 21341 21227 21166 21687 21689
refl 21221
law 21691
subst 21340 21166 21227 21690 21692
subst 21226 21229 21212 21338 21693
+ 21218 1
= 21219 21695
refl 21217
law 21697
subst 21696 21164 21167 2876 21698
subst 21220 21221 21212 21694 21699
+ 21199 1
* 17712 21701
+ 21218 21316
= 21702 21703
* 21188 8
+ 21189 21322
= 21705 21706
all 21707
spec 74 16187 2876
spec 21708 21207 21709
spec 21704 1 21710
subst 21215 21217 21212 21700 21711
mp 21213 21214 21712
intro 21713
mp 21205 21209 21714
intro 21715
mp 21197 2876 21716
intro 21717
gen 21718
mp 21170 21186 21719
intro 21720
dne 21721
mp 21163 2876 21722
intro 21723
gen 21724
mp 21103 21154 21725
intro 21726
dne 21727
mp 21100 2876 21728
intro 21729
gen 21730
mp 248 2876 21731
intro 21732
dne 21733
intro 21734
intro 21735
intro 21736
intro 21737
gen 21738
gen 21739
gen 21740
gen 21741
mp 946 21090 21742
intro 21743
* 1676 69
= 21745 1
* 127 83
* 127 69
* 142 21748
= 21749 1
* 127 19621
* 161 163
= 1 21752
spec 11353 70 11359
refl 900
law 21755
subst 21753 900 21751 21754 21756
= 21749 1582
= 21748 1
* 17 163
= 1 21760
= 21760 1
= 21760 70
refl 19621
law 21764
subst 21763 70 2221 10968 21765
subst 21762 21033 20900 21054 21766
subst 21761 19621 20900 21767 21765
* 17 64
= 21387 1
* 1 69
= 21396 59
refl 21771
law 21773
subst 21772 69 5989 10858 21774
* 2221 5
spec 11468 5 11469
* 70 5
= 21404 2221
refl 21778
law 21780
subst 21779 70 2221 10968 21781
= 1 21404
spec 11341 5 11479
subst 21783 21778 21769 21784 21781
subst 21770 21778 21776 21782 21785
subst 21770 21776 21771 21777 21786
subst 21770 21771 20900 21775 21787
= 21748 793
refl 83
law 21790
subst 21789 59 64 10779 21791
subst 21759 21769 20900 21788 21792
subst 21759 20900 19621 21768 21793
refl 21747
law 21795
subst 21758 83 19621 21794 21796
subst 21750 21751 900 21757 21797
spec 19997 59 19998
subst 21746 21747 900 21798 21799
gen 21800
gen 21801
gen 21802
gen 21803
mp 905 21744 21804
intro 21805
* 17 20558
s 21807
= 12508 21808
imp 21809 89
all 21810
imp 21811 89
s 59
* 6 21813
= 21814 891
spec 21810 21813 2876
s 64
* 208 21817
* 1 1
* 1 21819
s 21820
= 21818 21821
* 6 5
s 21823
* 16421 21824
= 21825 1
+ 21819 21820
+ 21819 21827
+ 21819 21828
+ 1 21829
+ 1 21830
+ 1 21831
+ 51 21832
+ 51 21833
* 208 208
* 208 21835
s 21836
* 6 6
* 6 21838
s 21839
= 1 21840
= 21840 1
+ 21833 51
+ 889 890
+ 889 21844
+ 889 21845
+ 5 21846
+ 5 21847
+ 5 21848
+ 51 21849
+ 21850 51
= 21851 1
+ 21832 51
+ 51 21853
+ 21849 51
+ 51 21855
= 21856 445
= 21855 1
+ 51 21831
+ 1 21859
spec 20117 21831 20119
+ 21831 51
+ 1 21862
+ 21848 51
+ 5 21864
= 21865 8
= 21864 1
+ 51 21830
+ 1 21868
spec 20117 21830 20119
+ 21830 51
+ 1 21871
+ 21847 51
+ 5 21873
= 21874 8
= 21873 1
+ 51 21829
+ 1 21877
spec 20117 21829 20119
+ 21829 51
+ 1 21880
+ 21846 51
+ 5 21882
= 21883 8
= 21882 1
+ 51 21828
+ 21819 21886
+ 889 445
+ 889 1
+ 51 21889
= 21888 21890
+ 20558 8
+ 20558 1
+ 5 21893
= 21892 21894
all 21895
spec 34 21819 2876
spec 21896 51 21897
spec 21891 21828 21898
+ 21828 51
+ 21819 21900
+ 21845 51
+ 889 21902
= 21903 21889
= 21902 1
+ 51 21827
+ 21819 21906
spec 21891 21827 21898
+ 21827 51
+ 21819 21909
+ 21844 51
+ 889 21911
= 21912 21889
= 21911 1
+ 51 21820
+ 21819 21915
spec 21891 21820 21898
+ 21820 51
+ 21819 21918
+ 890 51
+ 889 21920
= 21921 21889
+ 890 1
+ 1 890
= 21923 21924
spec 15 21820 2876
spec 21925 51 21926
refl 21919
law 21928
subst 21922 21918 21915 21927 21929
+ 21844 1
+ 889 21923
= 21931 21932
+ 20558 5
+ 21934 1
= 21935 21892
all 21936
spec 23 21819 2876
spec 21937 21820 21938
spec 21933 51 21939
subst 21914 21919 21916 21930 21940
subst 21914 21916 21906 21917 21941
refl 21910
law 21943
subst 21913 21909 21906 21942 21944
+ 21845 1
+ 889 21931
= 21946 21947
spec 21937 21827 21938
spec 21948 51 21949
subst 21905 21910 21907 21945 21950
subst 21905 21907 21886 21908 21951
refl 21901
law 21953
subst 21904 21900 21886 21952 21954
+ 21846 1
+ 889 21946
= 21956 21957
spec 21937 21828 21938
spec 21958 51 21959
subst 21885 21901 21887 21955 21960
subst 21885 21887 21877 21899 21961
refl 21881
law 21963
subst 21884 21880 21877 21962 21964
+ 21847 1
+ 5 21956
= 21966 21967
spec 22 21829 18680
spec 21968 51 21969
subst 21876 21881 21878 21965 21970
subst 21876 21878 21868 21879 21971
refl 21872
law 21973
subst 21875 21871 21868 21972 21974
+ 21848 1
+ 5 21966
= 21976 21977
spec 22 21830 18680
spec 21978 51 21979
subst 21867 21872 21869 21975 21980
subst 21867 21869 21859 21870 21981
refl 21863
law 21983
subst 21866 21862 21859 21982 21984
+ 21849 1
+ 5 21976
= 21986 21987
spec 22 21831 18680
spec 21988 51 21989
subst 21858 21863 21860 21985 21990
subst 21858 21860 21833 21861 21991
refl 21854
law 21993
subst 21857 21853 21833 21992 21994
+ 21850 1
+ 51 21986
= 21996 21997
spec 20605 21832 20606
spec 21998 51 21999
subst 21852 21854 21834 21995 22000
s 21833
= 1 21851
+ 21833 0
s 22004
+ 21850 0
s 22006
= 22007 208
add0 21833
law 22009
refl 22005
law 22011
subst 22008 22004 21833 22010 22012
addS 21833 0
law 22014
subst 21852 22005 22002 22013 22015
refl 21843
law 22017
subst 22003 21843 22002 22016 22018
= 21840 208
= 21839 1
+ 1 21819
+ 1 22022
+ 51 22023
* 445 22024
+ 5 889
+ 5 22026
+ 51 22027
* 4920 22028
= 22029 1
+ 1 21828
+ 22024 22031
+ 5 21845
+ 22028 22033
= 22034 1
+ 22023 22031
+ 51 22036
+ 22027 22033
+ 51 22038
= 22039 445
= 22038 1
+ 22022 22031
+ 1 22042
+ 22026 22033
+ 5 22044
= 22045 8
= 22044 1
+ 21819 22031
+ 1 22048
+ 889 22033
+ 5 22050
= 22051 8
+ 889 8
+ 5 21889
= 22053 22054
spec 21896 1 21897
spec 22055 21828 22056
refl 22049
law 22058
subst 22052 22048 21830 22057 22059
+ 22026 1
= 22061 22054
spec 22 21819 18680
spec 22062 22031 22063
subst 22047 22049 21831 22060 22064
refl 22043
law 22066
subst 22046 22042 21831 22065 22067
+ 22027 1
+ 5 22061
= 22069 22070
spec 22 22022 18680
spec 22071 22031 22072
subst 22041 22043 21832 22068 22073
refl 22037
law 22075
subst 22040 22036 21832 22074 22076
+ 22028 1
+ 51 22069
= 22078 22079
spec 20605 22023 20606
spec 22080 22031 22081
subst 22035 22037 21833 22077 22082
* 51 22024
* 1 22024
+ 22084 22085
* 51 22028
* 5 22028
+ 22087 22088
= 22089 1
+ 22024 22085
+ 22028 22088
= 22092 22078
= 22088 1
* 1 22023
+ 52 22095
* 5 22027
+ 1962 22097
= 22098 1
+ 1 22095
+ 5 22097
= 22101 8
= 22097 1
* 1 22022
+ 21819 22104
* 5 22026
+ 889 22106
= 22107 21889
* 5 8
+ 889 59
= 22109 22110
spec 73 1 4572
spec 22111 21819 22112
refl 22105
law 22114
subst 22108 22104 21827 22113 22115
spec 22111 22022 22112
subst 22103 22105 21828 22116 22117
refl 22100
law 22119
subst 22102 22095 21828 22118 22120
+ 1 22097
= 22098 22122
refl 22096
law 22124
subst 22123 52 1 4559 22125
subst 22099 22100 22031 22121 22126
spec 4571 22023 4573
subst 22094 22096 22031 22127 22128
refl 22091
law 22130
subst 22093 22085 22031 22129 22131
+ 1 22088
= 22089 22133
= 22087 1
* 51 22023
+ 10307 22136
* 51 22027
+ 10307 22138
= 22139 1
+ 51 22136
+ 51 22138
= 22142 445
= 22138 1
* 51 22022
+ 55 22145
* 51 22026
+ 373 22147
= 22148 1
+ 1 22145
+ 5 22147
= 22151 8
= 22147 1
* 51 21819
+ 55 22154
* 51 889
+ 373 22156
= 22157 1
+ 1 22154
+ 5 22156
= 22160 8
spec 56 21819 2876
refl 22159
law 22163
subst 22161 22154 21819 22162 22164
+ 1 22156
= 22157 22166
refl 22155
law 22168
subst 22167 55 1 5304 22169
subst 22158 22159 22022 22165 22170
spec 20085 1 20086
spec 20084 21819 22172
subst 22153 22155 22022 22171 22173
refl 22150
law 22175
subst 22152 22145 22022 22174 22176
+ 1 22147
= 22148 22178
refl 22146
law 22180
subst 22179 55 1 5304 22181
subst 22149 22150 22023 22177 22182
spec 20084 22022 22172
subst 22144 22146 22023 22183 22184
refl 22141
law 22186
subst 22143 22136 22023 22185 22187
+ 1 22138
= 22139 22189
refl 22137
law 22191
subst 22190 10307 51 10308 22192
subst 22140 22141 22024 22188 22193
spec 20730 22023 20731
subst 22135 22137 22024 22194 22195
refl 22086
law 22197
subst 22134 22084 22024 22196 22198
subst 22090 22091 22032 22132 22199
spec 6511 1 6512
spec 6510 22024 22201
subst 22030 22086 22032 22200 22202
subst 22030 22032 21833 22083 22203
* 445 21835
* 4920 21838
= 22206 6508
= 21838 1
* 445 445
* 4920 4920
= 22210 1
+ 445 22022
spec 20604 22022 21141
* 1 445
+ 20728 22214
* 51 4920
* 5 4920
+ 22216 22217
= 22218 1
+ 445 22214
+ 4920 22217
= 22221 20603
= 22217 1
+ 52 21819
+ 1962 889
+ 1 889
= 22225 22226
refl 22224
law 22228
subst 22227 52 1 4559 22229
spec 4571 1 4573
subst 22223 22224 22022 22230 22231
refl 22220
law 22233
subst 22222 22214 22022 22232 22234
+ 1 22217
= 22218 22236
= 22216 1
+ 10307 373
= 22239 1
+ 51 55
+ 51 373
= 22242 445
refl 22241
law 22244
subst 22243 55 1 5304 22245
+ 1 373
= 22239 22247
refl 20729
law 22249
subst 22248 10307 51 10308 22250
subst 22240 22241 445 22246 22251
spec 20730 1 20731
subst 22238 20729 445 22252 22253
refl 22215
law 22255
subst 22237 20728 445 22254 22256
subst 22219 22220 22212 22235 22257
spec 6510 445 22201
subst 22211 22215 22212 22258 22259
subst 22211 22212 22024 22213 22260
* 445 208
* 4920 6
= 22263 6508
refl 22262
law 22265
subst 22264 208 445 5472 22266
* 1 6
= 21838 22268
refl 21835
law 22270
subst 22269 208 445 5472 22271
subst 22208 22262 22209 22267 22272
subst 22208 22209 22024 22261 22273
refl 22205
law 22275
subst 22207 21835 22024 22274 22276
* 1 21838
= 21839 22278
refl 21836
law 22280
subst 22279 208 445 5472 22281
subst 22021 22205 22025 22277 22282
subst 22021 22025 21833 22204 22283
refl 21837
law 22285
subst 22020 21836 21833 22284 22286
subst 21842 22002 21843 22019 22287
subst 21842 21843 21834 22001 22288
subst 21841 21837 21834 22289 22286
+ 51 445
+ 51 22022
* 22291 22292
+ 51 4920
+ 51 22026
* 22294 22295
= 22296 1
+ 1 22031
+ 51 22298
+ 22292 22299
+ 5 22033
+ 51 22301
+ 22295 22302
= 22303 1
+ 22022 22299
+ 51 22305
+ 22026 22302
+ 51 22307
= 22308 445
= 22307 1
+ 21819 22299
+ 1 22311
+ 889 22302
+ 5 22313
= 22314 8
= 22313 1
+ 21819 22298
+ 51 22317
+ 889 22301
+ 51 22319
= 22320 445
= 22319 1
spec 22055 22031 22056
subst 22322 22049 21831 22060 22323
refl 22318
law 22325
subst 22321 22317 21831 22324 22326
spec 21891 22298 21898
subst 22316 22318 21859 22327 22328
refl 22312
law 22330
subst 22315 22311 21859 22329 22331
spec 22062 22299 22063
subst 22310 22312 21860 22332 22333
subst 22310 21860 21833 21861 22334
refl 22306
law 22336
subst 22309 22305 21833 22335 22337
+ 22295 1
+ 51 22061
= 22339 22340
spec 20605 22022 20606
spec 22341 22299 22342
subst 22304 22306 21834 22338 22343
* 51 22292
* 445 22292
+ 22345 22346
* 51 22295
* 4920 22295
+ 22348 22349
= 22350 1
+ 22292 22346
+ 22295 22349
= 22353 22339
= 22349 1
+ 1 21827
+ 22292 22356
+ 5 21844
+ 22295 22358
= 22359 1
+ 22022 22356
+ 51 22361
+ 22026 22358
+ 51 22363
= 22364 445
= 22363 1
+ 21819 22356
+ 1 22367
+ 889 22358
+ 5 22369
= 22370 8
spec 22055 21827 22056
refl 22368
law 22373
subst 22371 22367 22031 22372 22374
spec 22062 22356 22063
subst 22366 22368 22298 22375 22376
refl 22362
law 22378
subst 22365 22361 22298 22377 22379
spec 22341 22356 22342
subst 22360 22362 22299 22380 22381
* 1 22292
+ 22345 22383
* 5 22295
+ 22348 22385
= 22386 1
+ 22292 22383
+ 22295 22385
= 22389 22339
= 22385 1
+ 52 22104
+ 1962 22106
= 22393 1
+ 1 22104
+ 5 22106
= 22396 8
refl 22395
law 22398
subst 22397 22104 21827 22113 22399
+ 1 22106
= 22393 22401
refl 22392
law 22403
subst 22402 52 1 4559 22404
subst 22394 22395 22356 22400 22405
spec 4571 22022 4573
subst 22391 22392 22356 22406 22407
refl 22388
law 22409
subst 22390 22383 22356 22408 22410
+ 1 22385
= 22386 22412
= 22348 1
+ 10307 22145
+ 10307 22147
= 22416 1
+ 51 22145
+ 51 22147
= 22419 445
refl 22418
law 22421
subst 22420 22145 22022 22174 22422
= 22416 22178
refl 22415
law 22425
subst 22424 10307 51 10308 22426
subst 22417 22418 22292 22423 22427
spec 20730 22022 20731
subst 22414 22415 22292 22428 22429
refl 22384
law 22431
subst 22413 22345 22292 22430 22432
subst 22387 22388 22357 22411 22433
spec 6510 22292 22201
subst 22355 22384 22357 22434 22435
subst 22355 22357 22299 22382 22436
refl 22352
law 22438
subst 22354 22346 22299 22437 22439
+ 1 22349
= 22350 22441
refl 22347
law 22443
subst 22442 22345 22292 22430 22444
subst 22351 22352 22300 22440 22445
* 22294 1
+ 55 6508
= 22447 22448
spec 6511 445 6512
spec 22449 22292 22450
subst 22297 22347 22300 22446 22451
subst 22297 22300 21834 22344 22452
* 208 1
s 22454
* 22291 22455
* 22294 21824
= 22457 22447
= 21824 1
+ 22022 51
+ 22026 51
= 22461 1
+ 51 21819
+ 1 22463
spec 20117 21819 20119
+ 21819 51
+ 1 22466
+ 889 51
+ 5 22468
= 22469 8
= 21889 22226
spec 15 21819 2876
spec 22471 51 22472
refl 22467
law 22474
subst 22470 22466 22463 22473 22475
spec 22062 51 22063
subst 22462 22467 22464 22476 22477
subst 22462 22464 22292 22465 22478
s 22022
= 1 22461
+ 22022 0
s 22482
+ 22026 0
s 22484
= 22485 208
add0 22022
law 22487
refl 22483
law 22489
subst 22486 22482 22022 22488 22490
addS 22022 0
law 22492
subst 22462 22483 22480 22491 22493
refl 22460
law 22495
subst 22481 22460 22480 22494 22496
= 21824 208
= 21823 1
* 445 1
* 4920 5
= 22501 1
+ 55 21819
+ 373 889
= 22504 22226
refl 22503
law 22506
subst 22505 55 1 5304 22507
spec 6510 1 22201
subst 22502 22503 22022 22508 22509
= 21823 64
refl 22454
law 22512
subst 22511 208 445 5472 22513
subst 22499 22500 22022 22510 22514
refl 22455
law 22516
subst 22498 22454 22022 22515 22517
subst 22459 22480 22460 22497 22518
subst 22459 22460 22292 22479 22519
refl 22456
law 22521
subst 22458 22455 22292 22520 22522
* 1 21824
= 21825 22524
s 208
= 16421 1
+ 445 51
+ 4920 51
= 22529 1
+ 51 5446
+ 51 4925
= 22532 445
refl 22531
law 22534
subst 22533 5446 445 5448 22535
spec 20604 51 21141
subst 22530 22531 22291 22536 22537
s 445
= 1 22529
+ 445 0
s 22541
+ 4920 0
s 22543
= 22544 208
add0 445
law 22546
refl 22542
law 22548
subst 22545 22541 445 22547 22549
addS 445 0
law 22551
subst 22530 22542 22539 22550 22552
refl 22528
law 22554
subst 22540 22528 22539 22553 22555
= 16421 208
refl 22526
law 22558
subst 22557 208 445 5472 22559
subst 22527 22539 22528 22556 22560
subst 22527 22528 22291 22538 22561
* 22526 22455
refl 22563
law 22564
subst 22525 22526 22291 22562 22565
subst 21826 22456 22293 22523 22566
subst 21826 22293 21834 22453 22567
subst 21826 21834 21837 22290 22568
subst 21822 208 5 14551 22569
mp 21815 21816 22570
intro 22571
mp 21812 2876 22572
intro 22573
gen 22574
mp 211 14544 22575
intro 22576
dne 22577
intro 22578
gen 22579
mp 897 21806 22580
intro 22581
spec 213 1 2876
mp 207 22583 7200
intro 22584
gen 22585
mp 888 22582 22586
intro 22587
= 8 276
imp 22589 89
all 22590
imp 22591 89
imp 22592 634
imp 756 22593
all 22594
imp 22595 876
imp 22596 89
imp 22597 89
imp 756 22598
imp 22599 89
imp 22600 89
all 22601
imp 22602 89
imp 884 22603
all 22604
imp 1433 634
imp 756 22606
all 22607
imp 22608 215
imp 22609 89
imp 22610 89
imp 756 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
ind 884
= 59 183
imp 22618 89
all 22619
imp 22620 89
imp 1433 22621
imp 756 22622
all 22623
imp 117 89
imp 22624 22625
imp 22626 89
imp 22627 89
imp 449 22628
imp 22629 89
spec 22614 208 2876
mp 449 2876 21105
= 445 0
imp 22633 89
all 22634
imp 22635 89
spec 196 0 2876
spec 3957 1 3958
spec 3956 0 22638
mp 756 22639 2876
mp 1433 22640 2876
mp 22636 22637 22641
intro 22642
dne 22643
intro 22644
intro 22645
gen 22646
mp 22624 2876 22647
mp 117 22648 18078
intro 22649
mp 22627 22632 22650
intro 22651
mp 22630 22631 22652
intro 22653
mp 22616 22617 22654
= 8 253
imp 22656 89
all 22657
imp 22658 89
imp 22659 634
imp 756 22660
all 22661
imp 1081 89
imp 22662 22663
imp 22664 89
imp 22665 89
imp 756 22666
imp 22667 89
imp 22668 89
all 22669
imp 22670 89
* 5 183
= 445 22672
imp 22673 89
all 22674
imp 22675 89
* 17 276
= 59 22677
imp 22678 89
all 22679
imp 22680 89
imp 22592 22681
imp 756 22682
all 22683
= 128 22672
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 22684 22689
imp 22690 89
imp 22691 89
imp 22676 22692
imp 22693 89
spec 22669 22268 2876
spec 858 6 7769
mp 756 22696 2876
spec 449 5 2876
mp 12779 22697 22698
mp 22676 2876 22699
= 1 183
imp 22701 89
spec 10869 183 10871
imp 913 638
imp 756 22704
spec 22705 1 2876
mp 756 22706 2876
spec 620 17 11623
spec 224 183 20440
mp 22592 22709 2876
mp 22702 22710 2876
mp 293 22708 22711
mp 872 22707 22712
mp 634 22703 22713
mp 22681 2876 22714
intro 22715
= 64 22672
spec 22679 5 2876
= 2221 22677
subst 706 1 183 2876 4071
* 1 276
= 281 22721
spec 66 183 2876
spec 22722 5 22723
subst 22719 183 1 22720 22724
mp 22717 22718 22725
intro 22726
mp 22681 2876 22727
intro 22728
mp 22702 22716 22729
intro 22730
dne 22731
intro 22732
intro 22733
gen 22734
mp 22684 2876 22735
= 8 22672
imp 22737 89
all 22738
imp 22739 89
spec 3675 1 3676
spec 3854 22268 22741
mp 136 22742 2876
spec 762 1 2876
spec 761 6 22744
mp 12779 22745 22698
mp 22740 22743 22746
mp 22688 22736 22747
intro 22748
mp 22691 22700 22749
intro 22750
mp 22694 22695 22751
intro 22752
intro 22753
mp 136 2876 2876
intro 22755
intro 22756
mp 877 2876 22757
intro 22758
dne 22759
mp 136 22754 22760
intro 22761
mp 875 2876 2876
intro 22763
intro 22764
mp 877 2876 22765
intro 22766
dne 22767
mp 875 22762 22768
intro 22769
mp 878 2876 2876
intro 22771
intro 22772
mp 880 2876 22773
intro 22774
dne 22775
mp 878 22770 22776
intro 22777
mp 880 2876 7375
intro 22779
dne 22780
mp 756 22778 22781
intro 22782
mp 881 22783 2876
mp 22671 2876 22784
intro 22785
gen 22786
mp 883 2876 22787
intro 22788
dne 22789
intro 22790
gen 22791
mp 22605 22655 22792
gen 22793
mp 886 22588 22794
intro 22795
= 1582 898
imp 22797 89
all 22798
imp 22799 89
* 127 64
= 22801 69
spec 22798 64 2876
* 142 5989
= 22804 1
* 793 5
* 1580 17
= 22807 2221
refl 22806
law 22809
subst 22808 793 17 2876 22810
= 1 22807
spec 11451 5 11452
subst 22812 22806 22801 22813 22810
subst 22805 22806 69 22811 22814
mp 22802 22803 22815
intro 22816
mp 22800 2876 22817
intro 22818
gen 22819
mp 796 2876 22820
intro 22821
dne 22822
intro 22823
gen 22824
gen 22825
gen 22826
mp 868 22796 22827
intro 22828
+ 10307 1
= 22830 69
imp 22831 89
all 22832
imp 22833 89
= 445 10307
imp 22835 89
all 22836
imp 22837 89
= 22830 5
imp 22839 89
all 22840
imp 22841 89
imp 22842 756
imp 22838 22843
spec 3957 10307 3958
spec 22844 59 22845
= 51 10307
imp 3811 756
spec 125 51 2876
spec 22848 10307 22849
= 1 10307
refl 10307
law 22852
subst 22851 10307 51 10308 22853
mp 22847 22850 22854
mp 22838 22846 22855
= 22830 163
imp 22857 89
all 22858
imp 22859 89
imp 756 22860
imp 1019 22861
= 3860 1580
imp 22863 89
all 22864
imp 22865 89
imp 123 22866
imp 909 22867
all 22868
spec 3944 5 3945
spec 22869 51 22870
spec 22862 1 22871
mp 852 22872 2876
mp 756 22873 2876
mp 22834 22856 22874
intro 22875
intro 22876
gen 22877
gen 22878
mp 860 22829 22879
intro 22880
= 51 380
imp 22882 89
all 22883
imp 22884 89
imp 22885 89
imp 378 22886
imp 22887 89
= 51 315
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 313 22893
imp 22894 89
s 4254
+ 22896 1
= 22897 398
imp 22898 89
all 22899
imp 22900 89
+ 403 4254
= 51 22902
imp 22903 89
all 22904
imp 22905 89
imp 22906 89
imp 22901 22907
imp 22908 89
imp 22895 22909
imp 391 22910
all 22911
all 22912
imp 22888 89
imp 22913 22914
imp 22915 89
imp 22916 89
imp 22888 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
spec 845 51 2876
s 10307
= 372 22924
imp 22925 89
all 22926
imp 22927 89
* 1 22924
+ 22929 51
= 51 22930
imp 22931 89
all 22932
imp 22933 89
imp 22934 89
imp 22928 22935
imp 22936 89
* 183 51
s 22938
= 7 22939
imp 22940 89
all 22941
imp 22942 89
* 1 22939
+ 22944 5
= 51 22945
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
imp 22943 22950
imp 22951 89
+ 6355 1
* 396 51
s 22954
= 22953 22955
imp 22956 89
all 22957
imp 22958 89
* 1 22955
+ 22960 1937
= 51 22961
imp 22962 89
all 22963
imp 22964 89
imp 22965 89
imp 22959 22966
imp 22967 89
imp 22952 22968
imp 391 22969
all 22970
all 22971
imp 22937 89
imp 22972 22973
imp 22974 89
imp 22975 89
imp 22937 22976
imp 22977 89
spec 22920 51 2876
+ 371 0
= 22980 22924
spec 22926 0 2876
= 22980 1
= 1 22924
= 22924 1
= 22924 208
refl 22924
law 22987
subst 22986 10307 51 10308 22988
subst 22985 371 4549 4592 22989
subst 22984 22924 4549 22990 22988
+ 4549 0
add0 4549
law 22993
= 22980 5451
refl 22980
law 22996
subst 22995 371 4549 4592 22997
subst 22983 22992 4549 22994 22998
subst 22983 4549 22924 22991 22999
mp 22981 22982 23000
intro 23001
mp 22928 2876 23002
* 0 22924
+ 23004 51
= 51 23005
spec 22932 0 2876
= 1 23005
= 23005 1
+ 0 51
spec 3 51 2876
= 23005 5446
= 23004 1
* 0 4549
spec 49 4549 2876
= 23004 48
refl 23004
law 23017
subst 23016 22924 4549 22990 23018
subst 23013 23014 0 23015 23019
refl 23005
law 23021
subst 23012 23004 0 23020 23022
subst 23009 23010 51 23011 23023
subst 23008 23005 51 23024 23022
mp 23006 23007 23025
intro 23026
mp 22934 23003 23027
intro 23028
mp 22937 2876 23029
mp 22972 2876 17510
mp 22937 23031 23029
intro 23032
mp 22975 23030 23033
intro 23034
mp 22978 22979 23035
intro 23036
mp 22922 22923 23037
intro 23038
gen 23039
mp 848 22881 23040
intro 23041
mp 679 9842 2876
mp 645 2876 2876
intro 23044
intro 23045
mp 647 23043 23046
intro 23047
dne 23048
mp 644 23049 14414
intro 23050
dne 23051
mp 634 2876 23052
intro 23053
mp 678 2876 2876
intro 23055
intro 23056
mp 682 2876 23057
intro 23058
dne 23059
mp 677 23060 2876
subst 706 1 51 23061 4071
subst 638 51 1 23062 11000
mp 634 2876 23063
intro 23064
mp 679 23054 23065
intro 23066
dne 23067
intro 23068
gen 23069
gen 23070
mp 816 23042 23071
intro 23072
imp 669 712
spec 808 5 2876
spec 23074 1 23075
mp 648 23076 23043
intro 23077
gen 23078
intro 23079
gen 23080
mp 813 23073 23081
intro 23082
spec 791 1 2876
mp 788 2876 2876
intro 23085
intro 23086
mp 790 23084 23087
intro 23088
dne 23089
mp 630 6922 2876
mp 249 23091 2876
imp 801 704
imp 2038 23093
spec 804 5 9883
spec 23094 17 23095
mp 634 23096 2876
mp 2038 23097 2876
mp 638 23092 23098
intro 23099
intro 23100
intro 23101
gen 23102
mp 783 6923 23103
intro 23104
mp 786 23090 23105
intro 23106
mp 642 2876 2876
intro 23108
intro 23109
mp 644 2876 23110
intro 23111
dne 23112
mp 642 23107 23113
intro 23114
mp 644 2876 14414
intro 23116
dne 23117
mp 634 23115 23118
intro 23119
mp 647 2876 23046
intro 23121
dne 23122
mp 645 23120 23123
intro 23124
mp 647 2876 6925
intro 23126
dne 23127
mp 630 23125 23128
intro 23129
mp 648 23130 2876
intro 23131
gen 23132
gen 23133
mp 809 23083 23134
intro 23135
= 11450 17
spec 9878 59 2876
* 255 69
= 23139 1
* 3760 5
= 23141 1
= 23141 64
refl 11222
law 23144
subst 23143 1580 127 2876 23145
subst 23142 793 17 2876 23146
= 1 23141
* 255 70
= 11181 23149
spec 19211 5 19212
spec 23150 1 23151
subst 23148 11222 11450 23152 23145
subst 23140 11222 17 23147 23153
mp 23137 23138 23154
intro 23155
mp 9880 2876 23156
intro 23157
gen 23158
mp 796 2876 23159
intro 23160
dne 23161
mp 9519 2876 23162
intro 23163
gen 23164
mp 796 2876 23165
intro 23166
dne 23167
intro 23168
intro 23169
gen 23170
gen 23171
gen 23172
mp 806 23136 23173
intro 23174
mp 711 2876 6925
intro 23176
dne 23177
mp 630 2876 23178
mp 634 9831 2876
mp 630 23180 2876
mp 249 23181 2876
mp 1950 23182 2876
intro 23183
intro 23184
intro 23185
gen 23186
mp 783 23179 23187
intro 23188
intro 23189
mp 787 2876 23190
spec 778 1 2876
mp 630 23192 2876
mp 713 23193 2876
imp 964 639
imp 630 23195
spec 23196 1 2876
mp 630 23197 2876
mp 249 23198 2876
mp 634 23199 2876
intro 23200
mp 249 2876 2876
intro 23202
intro 23203
mp 769 2876 23204
intro 23205
dne 23206
mp 249 23201 23207
intro 23208
mp 769 2876 6925
intro 23210
dne 23211
mp 630 23209 23212
intro 23213
mp 770 2876 2876
intro 23215
intro 23216
mp 772 2876 23217
intro 23218
dne 23219
mp 770 23214 23220
intro 23221
mp 772 2876 14414
intro 23223
dne 23224
mp 634 23222 23225
intro 23226
mp 773 23227 2876
mp 89 2876 23228
intro 23229
gen 23230
mp 775 23194 23231
intro 23232
dne 23233
intro 23234
dne 23235
intro 23236
mp 783 2876 2876
intro 23238
intro 23239
mp 785 2876 23240
intro 23241
dne 23242
mp 783 23237 23243
intro 23244
mp 785 2876 6925
intro 23246
dne 23247
mp 630 23245 23248
intro 23249
mp 786 23250 2876
intro 23251
mp 788 23191 23252
intro 23253
gen 23254
mp 792 23175 23255
intro 23256
spec 739 1 2876
mp 630 23258 2876
mp 713 23259 2876
imp 964 89
imp 630 23261
imp 23262 89
imp 23263 89
imp 638 23264
imp 23265 89
imp 23266 89
all 23267
imp 23268 89
spec 23267 1 2876
spec 4648 1 4649
spec 751 1 2876
spec 750 5 23272
mp 634 23273 2876
= 0 5
spec 7195 5 7196
spec 3954 5 3959
mp 3952 23277 3961
mp 722 23278 2876
mp 852 23276 23279
mp 23275 23280 4725
intro 23281
mp 748 23274 23282
mp 206 23283 3596
intro 23284
mp 3528 3534 23285
mp 756 23271 23286
subst 441 51 1 2876 4666
mp 441 2876 23288
intro 23289
mp 3812 23287 23290
mp 630 2876 23291
spec 224 5 20440
mp 748 14678 23282
mp 219 23293 23294
mp 728 23295 2876
mp 249 23292 23296
intro 23297
mp 770 14412 23298
intro 23299
mp 773 23270 23300
intro 23301
intro 23302
mp 728 2876 2876
intro 23304
intro 23305
mp 730 2876 23306
intro 23307
dne 23308
mp 728 23303 23309
intro 23310
mp 705 2876 2876
intro 23312
intro 23313
mp 730 2876 23314
intro 23315
dne 23316
mp 705 23311 23317
intro 23318
mp 731 2876 2876
intro 23320
intro 23321
mp 733 2876 23322
intro 23323
dne 23324
mp 731 23319 23325
intro 23326
mp 733 2876 14414
intro 23328
dne 23329
mp 634 23327 23330
intro 23331
mp 734 23332 2876
mp 23269 2876 23333
intro 23334
gen 23335
mp 736 23260 23336
intro 23337
dne 23338
intro 23339
intro 23340
gen 23341
mp 779 23257 23342
intro 23343
= 11950 17
imp 23345 89
all 23346
imp 23347 89
= 128 163
imp 23349 89
all 23350
imp 23351 89
= 143 161
imp 23353 89
all 23354
imp 23355 89
= 162 5
imp 23357 89
all 23358
imp 23359 89
imp 23360 1081
imp 23356 23361
spec 3675 70 3676
spec 23362 5 23363
= 143 1580
imp 23365 89
all 23366
imp 23367 89
imp 756 23368
spec 762 17 2876
spec 23369 1 23370
mp 756 23371 12705
mp 23352 23364 23372
imp 13148 23360
spec 125 70 2876
spec 23374 5 23375
mp 701 23376 2876
mp 23348 23373 23377
intro 23378
= 163 793
subst 23380 1 0 2876 10970
subst 13148 4005 0 12001 23381
subst 1692 70 0 23382 13161
mp 747 2876 23383
intro 23384
mp 207 23379 23385
mp 132 2876 23386
intro 23387
gen 23388
mp 703 2876 23389
intro 23390
dne 23391
intro 23392
intro 23393
gen 23394
gen 23395
mp 767 23344 23396
intro 23397
+ 3701 1
= 23399 69
imp 23400 89
all 23401
imp 23402 89
= 25 3701
imp 23404 89
all 23405
imp 23406 89
= 3680 5
imp 23408 89
all 23409
imp 23410 89
imp 23411 136
imp 3688 23412
spec 3855 1962 3856
spec 23413 59 23414
= 5 1962
spec 3884 1962 3885
= 1 3701
refl 1962
law 23419
subst 23418 1962 5 15277 23420
mp 23416 23417 23421
mp 23407 23415 23422
= 3680 163
imp 23424 89
all 23425
imp 23426 89
imp 756 23427
imp 3745 23428
= 162 1580
imp 23430 89
all 23431
imp 23432 89
imp 123 23433
imp 3749 23434
all 23435
= 3761 163
imp 23437 89
all 23438
imp 23439 89
imp 123 23440
imp 8223 23441
all 23442
all 23443
spec 172 5 2876
spec 23444 5 23445
spec 23436 51 23446
spec 23429 1 23447
mp 3919 23448 3965
mp 756 23449 2876
mp 23403 23423 23450
intro 23451
gen 23452
gen 23453
mp 763 23398 23454
intro 23455
mp 206 2876 14705
intro 23457
intro 23458
intro 23459
gen 23460
gen 23461
mp 752 23456 23462
intro 23463
spec 49 1 2876
= 1 12190
refl 48
law 23467
subst 23466 48 5 2876 23468
subst 1692 48 0 23465 23469
mp 747 2876 23470
intro 23471
gen 23472
mp 743 2876 23473
intro 23474
dne 23475
intro 23476
gen 23477
mp 746 23464 23478
intro 23479
imp 1480 89
imp 23481 89
imp 705 23482
imp 23483 89
imp 23484 89
imp 638 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
spec 23488 1 2876
mp 728 23312 2876
intro 23492
mp 731 14412 23493
intro 23494
mp 734 23491 23495
intro 23496
mp 23490 2876 23497
intro 23498
dne 23499
intro 23500
intro 23501
gen 23502
mp 709 6923 23503
intro 23504
mp 712 2876 23505
intro 23506
dne 23507
intro 23508
intro 23509
gen 23510
mp 740 23480 23511
intro 23512
imp 1693 713
imp 690 23514
imp 801 23515
spec 717 5 2876
spec 23516 1 23517
mp 704 23518 2876
= 51 5
spec 3813 5 3814
mp 722 23521 2876
subst 1480 5 51 2876 4688
mp 23520 23522 23523
intro 23524
mp 679 23519 23525
imp 5196 1693
spec 204 5 2876
spec 23527 1 23528
mp 201 23529 2876
mp 202 23526 23530
intro 23531
intro 23532
intro 23533
gen 23534
gen 23535
mp 727 23513 23536
intro 23537
mp 709 2876 2876
intro 23539
intro 23540
mp 711 2876 23541
intro 23542
dne 23543
spec 708 5 23544
mp 704 23545 2876
mp 679 23546 2876
mp 119 2876 23547
intro 23548
intro 23549
intro 23550
intro 23551
gen 23552
gen 23553
mp 718 23538 23554
intro 23555
mp 722 6959 2876
mp 201 23557 2876
mp 2038 23558 2876
intro 23559
mp 669 23560 6862
intro 23561
mp 623 6905 23562
mp 219 2876 23563
intro 23564
subst 872 51 1 6873 23279
mp 219 2876 23566
intro 23567
mp 690 23565 23568
intro 23569
dne 23570
intro 23571
gen 23572
intro 23573
intro 23574
gen 23575
gen 23576
mp 700 23556 23577
intro 23578
spec 675 1 2876
spec 674 1 23580
mp 756 23271 12705
mp 3812 23582 23290
mp 630 23581 23583
mp 92 23584 14644
imp 694 89
all 23586
imp 23587 89
spec 23586 1 2876
mp 677 2876 2876
intro 23590
dne 23591
intro 23592
mp 678 2876 23593
mp 680 23594 5041
intro 23595
mp 683 23589 23596
intro 23597
mp 23588 2876 23598
intro 23599
gen 23600
mp 650 23585 23601
intro 23602
dne 23603
mp 686 2876 23604
intro 23605
* 371 1
= 23607 5
imp 23608 89
all 23609
imp 23610 89
= 372 371
imp 23612 89
all 23613
imp 23614 89
spec 674 371 23580
spec 107 371 2876
mp 23615 23616 23617
* 371 0
= 23619 0
= 23607 0
imp 23621 89
spec 23622 0 2876
= 23619 1
* 4549 0
mul0 4549
law 23626
* 1 0
= 23619 23628
refl 23619
law 23630
subst 23629 371 4549 4592 23631
subst 23624 23625 0 23627 23632
mp 23620 23623 23633
intro 23634
subst 23611 0 1 5542 23635
mp 23611 23618 23636
mp 650 23637 23601
intro 23638
dne 23639
mp 686 2876 23640
intro 23641
mp 207 23606 23642
intro 23643
dne 23644
mp 686 2876 23645
intro 23646
= 51 51
imp 441 23648
= 7 51
imp 23650 89
all 23651
imp 23652 89
imp 23653 780
imp 630 23654
all 23655
imp 23656 89
imp 97 23657
imp 23658 89
imp 23659 89
imp 6203 23660
imp 23661 89
imp 705 23662
imp 23663 89
imp 23649 23664
imp 23665 89
spec 684 51 2876
intro 4666
mp 23649 2876 23668
mp 441 2876 2876
intro 23670
dne 23671
intro 23672
mp 23663 23669 23673
intro 23674
mp 23666 23667 23675
intro 23676
mp 686 2876 23677
intro 23678
mp 705 23647 23679
intro 23680
dne 23681
gen 23682
mp 687 23579 23683
intro 23684
imp 5144 639
imp 630 23686
imp 672 89
spec 654 5 2876
mp 23688 23689 2876
spec 663 208 23690
spec 23687 1 23691
mp 630 23692 2876
mp 5140 23693 5172
mp 634 23694 2876
intro 23695
dne 23696
intro 23697
intro 23698
gen 23699
gen 23700
mp 676 23685 23701
intro 23702
all 23687
imp 642 23704
all 23705
imp 5182 780
imp 630 23707
all 23708
ind 642
intro 5206
intro 23711
gen 23712
mp 23709 23710 23713
imp 3516 89
all 23715
imp 23716 89
spec 23715 5 2876
spec 620 5 11623
mp 5144 23719 2876
mp 219 9809 23720
mp 123 23721 6900
subst 630 1 5 23722 2876
mp 722 2876 23723
subst 659 1 5 23722 2876
mp 2038 2876 23725
mp 2041 23726 2876
intro 23727
mp 2044 23724 23728
intro 23729
mp 2047 23718 23730
intro 23731
mp 23717 2876 23732
mp 89 2876 23733
intro 23734
spec 2040 1 2876
mp 630 23736 2876
mp 249 23737 2876
mp 638 23738 2876
mp 89 2876 23739
intro 23740
mp 768 23735 23741
intro 23742
dne 23743
intro 23744
intro 23745
intro 23746
gen 23747
intro 23748
gen 23749
mp 23706 23714 23750
intro 23751
gen 23752
mp 655 23703 23753
intro 23754
imp 219 89
spec 251 1 2876
spec 250 5 23757
mp 23756 23758 2876
mp 201 2876 23759
intro 23760
dne 23761
intro 23762
gen 23763
gen 23764
mp 626 23755 23765
intro 23766
+ 4222 1
= 23768 4925
imp 23769 89
all 23770
imp 23771 89
= 14091 18
imp 23773 89
all 23774
imp 23775 89
imp 23776 2172
all 23777
spec 181 5 2876
spec 23778 1 23779
spec 179 51 23780
= 184 4925
imp 23782 89
all 23783
imp 23784 89
= 23768 183
imp 23786 89
all 23787
imp 23788 89
+ 4227 1
= 23790 276
imp 23791 89
all 23792
imp 23793 89
= 23790 5
imp 23795 89
all 23796
imp 23797 89
imp 5196 23798
imp 23794 23799
+ 6519 1
= 23801 17
imp 23802 89
all 23803
imp 23804 89
= 23801 5
imp 23806 89
all 23807
imp 23808 89
imp 123 23809
imp 23805 23810
all 23811
spec 140 4925 2876
spec 23812 6 23813
spec 23800 5446 23814
= 4925 6
imp 4930 23798
spec 125 4925 2876
spec 23817 6 23818
refl 6
law 23820
subst 22701 6 4920 4945 23821
subst 4930 4920 6 23822 4928
mp 23816 23819 23823
mp 23789 23815 23824
= 7 4925
imp 23826 89
all 23827
imp 23828 89
imp 201 5196
imp 12492 23830
spec 17497 208 17498
spec 23831 5446 23832
mp 188 23833 2876
= 208 5446
spec 5441 5446 5442
subst 5449 5446 445 5448 5463
subst 5440 445 5446 23837 5472
mp 23835 23836 23838
mp 23829 23834 23839
mp 23785 23825 23840
mp 23772 23781 23841
intro 23842
gen 23843
gen 23844
mp 622 23767 23845
intro 23846
imp 1936 119
imp 10469 23848
all 23849
all 23850
imp 617 23851
all 23852
= 254 374
imp 23854 89
all 23855
imp 23856 89
+ 379 142
= 17 23858
imp 23859 89
all 23860
imp 23861 89
imp 23862 89
imp 23857 23863
imp 23864 89
imp 23865 89
imp 3561 23866
imp 23867 89
imp 23868 89
imp 387 23869
imp 23870 89
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
all 23875
imp 23876 89
imp 3572 119
imp 23877 23878
all 23879
all 23880
ind 617
imp 5265 441
spec 443 17 2876
spec 23883 1 23884
mp 3572 23885 2876
subst 706 1 51 23886 4071
spec 23883 5 23884
mp 23877 23888 2876
subst 1692 51 1 23887 23889
intro 23890
intro 23891
gen 23892
gen 23893
mp 23881 23882 23894
= 17 4078
imp 23896 89
imp 2647 23897
imp 23898 89
imp 23899 89
all 23900
imp 2166 4103
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 10483 23906
imp 10684 515
imp 23908 89
imp 23909 89
imp 387 23910
imp 23911 89
imp 23912 89
all 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 2417 15318
imp 23919 89
imp 23920 89
all 23921
imp 23922 89
imp 23918 23923
all 23924
spec 588 127 2876
spec 23925 17 23926
spec 23907 5 23927
mp 10469 23928 2876
= 17 4101
imp 23930 89
imp 2166 23931
imp 23932 89
imp 23933 89
all 23934
imp 7098 15318
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
imp 10500 23940
spec 15347 127 15348
spec 23941 5 23942
mp 10615 23943 2876
= 127 17
= 13236 1
mp 23930 2876 2876
intro 23947
intro 23948
mp 23932 2876 23949
intro 23950
dne 23951
subst 1461 17 4101 23952 3824
= 13236 5886
= 2009 7049
imp 23955 89
all 23956
imp 23957 89
+ 7054 255
= 17 23959
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 23958 23964
imp 23965 89
imp 23966 89
imp 7047 23967
imp 23968 89
imp 23969 89
imp 387 23970
imp 23971 89
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
all 23976
imp 23977 89
imp 7098 1692
imp 23978 23979
imp 9285 14859
imp 23981 89
imp 23982 89
imp 387 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 9296 119
imp 23991 23992
all 23993
spec 23994 5 2876
spec 23980 1 23995
= 127 817
imp 23997 89
imp 7477 23998
mp 7477 2876 2876
intro 24000
intro 24001
mp 23999 2876 24002
intro 24003
dne 24004
mp 7477 23996 24005
mp 2166 2876 2876
intro 24007
intro 24008
mp 23932 2876 24009
intro 24010
dne 24011
mp 2166 24006 24012
refl 817
law 24014
subst 23954 5 1 24013 24015
subst 23946 4101 17 23953 24016
mp 23997 2876 2876
intro 24018
intro 24019
mp 23999 2876 24020
intro 24021
dne 24022
subst 4399 817 17 24017 24023
mp 23945 2876 24024
intro 24025
gen 24026
mp 23935 23944 24027
intro 24028
dne 24029
mp 37 2876 24030
intro 24031
gen 24032
mp 23901 23929 24033
intro 24034
dne 24035
intro 24036
intro 24037
gen 24038
gen 24039
intro 24040
gen 24041
mp 23853 23895 24042
gen 24043
mp 619 23847 24044
intro 24045
imp 23901 89
= 127 4101
imp 24048 89
imp 2166 24049
imp 24050 89
imp 24051 89
all 24052
imp 24053 89
s 21677
= 7 24055
imp 24056 89
all 24057
imp 24058 89
* 1 24055
+ 24060 5
= 127 24061
imp 24062 89
all 24063
imp 24064 89
imp 24065 89
imp 24059 24066
imp 24067 89
imp 24068 89
all 24069
imp 16027 89
all 24071
imp 24072 89
all 24073
spec 472 5 2876
spec 24074 1 24075
spec 470 127 24076
= 142 5886
imp 24078 89
imp 7098 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
spec 24082 1 2876
= 142 380
imp 24086 89
all 24087
imp 24088 89
imp 24089 89
imp 378 24090
imp 24091 89
= 392 315
imp 24093 89
all 24094
imp 24095 89
imp 24096 89
imp 313 24097
imp 24098 89
= 392 1260
imp 24100 89
all 24101
imp 24102 89
imp 24103 89
imp 1259 24104
imp 24105 89
imp 24099 24106
imp 1333 24107
all 24108
all 24109
= 184 1338
imp 24111 89
all 24112
imp 24113 89
+ 1343 17
= 142 24115
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
imp 24114 24120
imp 24121 89
imp 24122 89
imp 24110 24123
imp 24124 89
imp 24125 89
imp 24092 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
spec 2164 17 2876
= 372 5424
imp 24133 89
all 24134
imp 24135 89
+ 16096 51
= 127 24137
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
imp 24136 24142
imp 24143 89
* 396 142
s 24145
= 534 24146
imp 24147 89
all 24148
imp 24149 89
* 1 24146
+ 24151 532
= 255 24152
imp 24153 89
all 24154
imp 24155 89
imp 24156 89
imp 24150 24157
imp 24158 89
imp 1191 24159
imp 530 24160
all 24161
all 24162
imp 24163 24069
imp 24164 89
imp 24165 89
imp 24144 24166
imp 24167 89
spec 24129 5 2876
mp 24144 2876 2876
= 416 2970
imp 24171 89
all 24172
imp 24173 89
* 10246 255
s 24175
= 1255 24176
imp 24177 89
all 24178
imp 24179 89
* 1 24176
+ 24181 1253
= 392 24182
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
imp 24180 24187
imp 24188 89
imp 16827 24189
imp 24174 24190
* 396 392
s 24192
= 2097 24193
imp 24194 89
all 24195
imp 24196 89
* 1 24193
+ 24198 2095
= 479 24199
imp 24200 89
all 24201
imp 24202 89
imp 24203 89
imp 24197 24204
imp 24205 89
imp 1048 24206
imp 5735 24207
all 24208
spec 24209 5 2876
spec 24191 1 24210
= 4453 1901
imp 24212 89
all 24213
imp 24214 89
imp 17059 5196
imp 12286 24216
spec 17497 392 17498
spec 24217 474 24218
mp 530 24219 2876
spec 117 392 2876
mp 24215 24220 24221
mp 1905 24211 24222
mp 1191 24223 2876
intro 24224
intro 24225
gen 24226
gen 24227
mp 24163 2876 24228
mp 24068 24229 2876
intro 24230
mp 24165 24170 24231
intro 24232
mp 24168 24169 24233
intro 24234
mp 24131 24132 24235
intro 24236
mp 2166 2876 24237
* 1909 17
s 24239
= 395 24240
imp 24241 89
all 24242
imp 24243 89
* 1 24240
+ 24245 393
= 127 24246
imp 24247 89
all 24248
imp 24249 89
imp 24250 89
imp 24244 24251
imp 24252 89
= 254 24240
imp 24254 89
all 24255
imp 24256 89
+ 24245 142
= 127 24258
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
imp 24257 24263
imp 24264 89
* 5794 127
s 24266
= 2009 24267
imp 24268 89
all 24269
imp 24270 89
* 1 24267
+ 24272 255
= 142 24273
imp 24274 89
all 24275
imp 24276 89
imp 24277 89
imp 24271 24278
imp 24279 89
= 7 24267
imp 24281 89
all 24282
imp 24283 89
+ 24272 5
= 142 24285
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
imp 24284 24290
imp 24291 89
imp 24292 4399
imp 24280 24293
* 5739 142
s 24295
= 184 24296
imp 24297 89
all 24298
imp 24299 89
* 1 24296
+ 24301 17
= 255 24302
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
imp 24300 24307
imp 24308 89
= 7 24296
imp 24310 89
all 24311
imp 24312 89
+ 24301 5
= 255 24314
imp 24315 89
all 24316
imp 24317 89
imp 24318 89
imp 24313 24319
imp 24320 89
imp 24321 119
imp 24309 24322
all 24323
imp 16827 119
imp 16815 24325
all 24326
all 24327
= 479 344
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
imp 342 24333
imp 24334 89
= 479 356
imp 24336 89
all 24337
imp 24338 89
imp 24339 89
imp 355 24340
imp 24341 89
imp 24342 119
imp 24335 24343
all 24344
all 24345
all 24346
spec 369 17 2876
spec 24347 5 24348
spec 24328 253 24349
spec 24324 127 24350
spec 24294 4101 24351
mp 24265 24352 2876
= 2009 256
imp 24354 89
all 24355
imp 24356 89
= 2891 474
imp 24358 89
all 24359
imp 24360 89
* 474 127
s 24362
= 7 24363
imp 24364 89
all 24365
imp 24366 89
* 1 24363
+ 24368 5
= 142 24369
imp 24370 89
all 24371
imp 24372 89
imp 24373 89
imp 24367 24374
imp 24375 89
= 482 24267
imp 24377 89
all 24378
imp 24379 89
+ 24272 480
= 142 24381
imp 24382 89
all 24383
imp 24384 89
imp 24385 89
imp 24380 24386
imp 24387 89
imp 24376 24388
imp 24361 24389
imp 1905 24160
all 24391
spec 24392 142 2876
spec 24390 1 24393
spec 107 253 2876
mp 24357 24394 24395
mp 24068 24396 2876
mp 24253 24353 24397
mp 24048 24238 24398
intro 24399
mp 24051 24085 24400
intro 24401
mp 24084 2876 24402
intro 24403
gen 24404
mp 24070 24077 24405
intro 24406
dne 24407
intro 24408
mp 514 2876 2876
intro 24410
intro 24411
mp 516 2876 24412
intro 24413
dne 24414
mp 514 24409 24415
intro 24416
mp 498 2876 2876
intro 24418
intro 24419
mp 516 2876 24420
intro 24421
dne 24422
mp 498 24417 24423
intro 24424
mp 517 2876 2876
intro 24426
intro 24427
mp 519 2876 24428
intro 24429
dne 24430
mp 517 24425 24431
intro 24432
mp 519 2876 16717
intro 24434
dne 24435
mp 387 24433 24436
intro 24437
mp 520 24438 2876
mp 24054 2876 24439
intro 24440
gen 24441
mp 522 2876 24442
intro 24443
dne 24444
mp 24047 2876 24445
intro 24446
gen 24447
mp 525 2876 24448
intro 24449
dne 24450
intro 24451
gen 24452
gen 24453
gen 24454
mp 589 24046 24455
intro 24456
imp 331 89
all 24458
+ 996 5
= 24460 17
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
imp 355 24465
imp 24466 89
imp 24467 89
all 24468
imp 24469 89
* 208 5
spec 461 24471 2876
spec 24470 17 24472
imp 363 89
all 24474
imp 24475 89
spec 24474 1 2876
= 24460 255
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
imp 355 24482
imp 24483 89
imp 24484 363
* 926 1
+ 24486 5
= 24487 392
imp 24488 89
all 24489
imp 24490 89
imp 24491 89
imp 15896 24492
imp 24493 89
imp 24494 15905
all 24495
= 324 479
imp 24497 89
all 24498
imp 24499 89
imp 24500 89
imp 313 24501
imp 24502 89
= 479 315
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
imp 313 24508
imp 24509 89
imp 24503 24510
all 24511
all 24512
spec 466 127 2876
spec 24513 17 24514
spec 24496 5 24515
spec 24485 1 24516
mp 331 24517 2876
mp 322 24477 24518
intro 24519
mp 24476 2876 24520
intro 24521
gen 24522
mp 24459 24473 24523
intro 24524
dne 24525
gen 24526
gen 24527
gen 24528
mp 473 24457 24529
intro 24530
mp 313 2876 2876
intro 24532
intro 24533
mp 330 2876 24534
intro 24535
dne 24536
mp 313 2876 24537
mp 328 2876 2876
intro 24539
intro 24540
mp 330 2876 24541
intro 24542
dne 24543
spec 346 1 2876
+ 18183 17
= 24546 42
= 996 343
spec 66 309 2876
spec 24548 1 24549
refl 324
law 24551
subst 24547 323 314 24550 24552
= 1 24546
subst 24554 324 142 2876 24552
subst 6050 324 315 24553 24555
mp 316 24545 24556
intro 24557
mp 348 2876 24558
intro 24559
gen 24560
mp 327 24544 24561
intro 24562
dne 24563
mp 319 24538 24564
intro 24565
intro 24566
gen 24567
gen 24568
gen 24569
gen 24570
mp 467 24531 24571
intro 24572
= 294 183
imp 24574 89
all 24575
imp 24576 89
imp 24577 89
imp 293 24578
imp 24579 89
imp 24580 89
all 24581
imp 24582 89
imp 460 24583
all 24584
= 14552 0
imp 24586 89
all 24587
imp 24588 89
imp 24589 89
imp 5144 24590
imp 24591 89
imp 24592 89
all 24593
imp 24594 89
ind 460
+ 58 0
= 24597 0
imp 24598 89
all 24599
imp 24600 89
imp 24601 89
imp 449 24602
imp 24603 89
spec 24593 0 2876
* 208 0
+ 24606 0
= 24607 0
spec 24599 0 2876
* 6 0
+ 24610 0
= 24611 1
mul0 208
law 24613
add0 24606
law 24615
subst 24612 24606 0 24614 24616
mp 24608 24609 24617
intro 24618
mp 24601 22632 24619
intro 24620
mp 24604 24605 24621
intro 24622
mp 24595 24596 24623
+ 264 5
= 24625 276
imp 24626 89
all 24627
imp 24628 89
imp 24629 89
imp 11622 24630
imp 24631 89
imp 24632 89
all 24633
imp 24634 89
mp 454 2876 2876
intro 24636
intro 24637
mp 456 2876 24638
intro 24639
dne 24640
+ 21270 5
= 24642 253
imp 24643 89
all 24644
imp 24645 89
imp 24646 89
imp 14578 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
= 6 276
imp 24653 89
= 16130 253
imp 24655 89
all 24656
imp 24657 89
+ 264 183
= 24659 276
imp 24660 89
all 24661
imp 24662 89
imp 24663 89
imp 24658 24664
imp 24665 89
spec 24650 6 2876
imp 4924 89
= 16135 5
imp 24669 89
all 24670
imp 24671 89
imp 24668 24672
imp 5196 24673
spec 225 6 2876
spec 24674 276 24675
mp 17450 24676 2876
mp 24654 24677 2876
mp 24658 2876 24678
+ 281 6
= 24680 183
spec 24661 1 2876
+ 261 183
= 24683 1
s 294
+ 261 17
s 24686
= 24687 208
refl 24685
law 24689
subst 24688 294 17 2876 24690
addS 281 5
law 24692
subst 24684 24685 183 24691 24693
mp 24681 24682 24694
intro 24695
mp 24663 24679 24696
intro 24697
mp 24666 24667 24698
intro 24699
mp 24652 2876 24700
intro 24701
+ 264 0
= 24703 276
imp 24704 89
all 24705
imp 24706 89
imp 24707 89
imp 12444 24708
imp 24709 89
spec 24650 0 2876
spec 449 127 2876
mp 12444 2876 24712
* 276 208
+ 24714 0
= 24715 183
spec 24705 208 2876
* 253 6
+ 24718 0
= 24719 1
+ 281 276
+ 261 253
= 24722 1
+ 64 1
+ 64 183
= 24724 24725
= 1 253
subst 22701 6 276 2876 23821
refl 276
law 24729
subst 24727 276 6 24728 24730
+ 58 6
refl 24732
law 24733
subst 24726 6 276 24731 24734
subst 24723 24680 183 24694 24735
mulS 276 1
law 24737
add0 24714
law 24739
subst 24720 24714 24721 24738 24740
subst 24720 24721 183 24736 24741
mp 24716 24717 24742
intro 24743
mp 24707 24713 24744
intro 24745
mp 24710 24711 24746
intro 24747
mp 24652 2876 24748
intro 24749
mp 24654 24702 24750
intro 24751
dne 24752
mp 24652 2876 24753
intro 24754
gen 24755
mp 453 24641 24756
intro 24757
dne 24758
intro 24759
mp 293 2876 2876
intro 24761
intro 24762
mp 456 2876 24763
intro 24764
dne 24765
mp 293 24760 24766
mp 24635 2876 24767
intro 24768
gen 24769
mp 459 2876 24770
intro 24771
dne 24772
intro 24773
gen 24774
mp 24585 24624 24775
gen 24776
mp 462 24573 24777
intro 24778
gen 12785
mp 450 24779 24780
intro 24781
= 254 5424
imp 24783 89
all 24784
imp 24785 89
+ 16096 142
= 127 24787
imp 24788 89
all 24789
imp 24790 89
imp 24791 89
imp 24786 24792
imp 24793 89
imp 16104 3705
imp 24794 24795
= 184 5490
imp 24797 89
all 24798
imp 24799 89
+ 16061 17
= 142 24801
imp 24802 89
all 24803
imp 24804 89
imp 24805 89
imp 24800 24806
imp 24807 89
= 7 5490
imp 24809 89
all 24810
imp 24811 89
+ 16061 5
= 142 24813
imp 24814 89
all 24815
imp 24816 89
imp 24817 89
imp 24812 24818
imp 24819 89
imp 24820 119
imp 24808 24821
all 24822
= 392 344
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
imp 342 24828
imp 24829 89
= 392 356
imp 24831 89
all 24832
imp 24833 89
imp 24834 89
imp 355 24835
imp 24836 89
imp 24837 119
imp 24830 24838
all 24839
all 24840
all 24841
spec 369 5 2876
spec 24842 1 24843
spec 367 0 24844
spec 24823 17 24845
spec 24796 51 24846
mp 428 24847 2876
mp 387 24848 2876
intro 24849
mp 428 2876 2876
intro 24851
intro 24852
mp 430 2876 24853
intro 24854
dne 24855
mp 428 24850 24856
intro 24857
mp 415 2876 2876
intro 24859
intro 24860
mp 430 2876 24861
intro 24862
dne 24863
mp 415 24858 24864
intro 24865
mp 431 2876 2876
intro 24867
intro 24868
mp 433 2876 24869
intro 24870
dne 24871
mp 431 24866 24872
intro 24873
mp 433 2876 16717
intro 24875
dne 24876
mp 387 24874 24877
intro 24878
mp 434 24879 2876
mp 688 2876 24880
intro 24881
gen 24882
mp 436 2876 24883
intro 24884
dne 24885
mp 677 2876 24886
intro 24887
gen 24888
mp 439 2876 24889
intro 24890
dne 24891
intro 24892
gen 24893
gen 24894
mp 444 24782 24895
intro 24896
+ 996 17
= 24898 255
imp 24899 89
all 24900
imp 24901 89
imp 24902 89
imp 342 24903
imp 24904 89
+ 18310 127
= 24906 392
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
imp 18164 24911
imp 24912 89
= 7 17550
imp 24914 89
all 24915
imp 24916 89
+ 18310 5
= 24918 392
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
imp 24917 24923
imp 24924 89
imp 24925 1692
imp 24913 24926
+ 18322 17
= 24928 479
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
imp 17581 24933
imp 24934 89
= 7 17577
imp 24936 89
all 24937
imp 24938 89
+ 18322 5
= 24940 479
imp 24941 89
all 24942
imp 24943 89
imp 24944 89
imp 24939 24945
imp 24946 89
imp 24947 119
imp 24935 24948
all 24949
= 282 531
imp 24951 89
all 24952
imp 24953 89
imp 24954 89
imp 280 24955
imp 24956 89
= 294 531
imp 24958 89
all 24959
imp 24960 89
imp 24961 89
imp 293 24962
imp 24963 89
imp 24964 119
imp 24957 24965
all 24966
all 24967
spec 306 142 2876
spec 24968 308 24969
spec 24950 5 24970
spec 24927 1 24971
+ 17555 5
= 392 24973
imp 24974 89
all 24975
imp 24976 89
imp 24977 89
imp 24917 24978
imp 24979 89
imp 24980 24925
+ 18344 5
= 24982 479
imp 24983 89
all 24984
imp 24985 89
imp 24986 89
imp 1039 24987
imp 24988 89
imp 1048 24989
all 24990
= 531 315
imp 24992 89
all 24993
imp 24994 89
imp 24995 89
imp 313 24996
imp 24997 89
= 324 531
imp 24999 89
all 25000
imp 25001 89
imp 25002 89
imp 313 25003
imp 25004 89
imp 24998 25005
all 25006
all 25007
spec 335 142 2876
spec 25008 127 25009
spec 24991 17 25010
spec 24981 5 25011
mp 351 25012 2876
mp 24905 24972 25013
spec 24981 1 25011
mp 363 25015 2876
mp 24484 25014 25016
intro 25017
intro 25018
gen 25019
gen 25020
gen 25021
gen 25022
gen 25023
mp 370 24897 25024
intro 25025
mp 321 2876 24534
intro 25027
dne 25028
mp 313 2876 25029
spec 24900 1 2876
= 24546 1
subst 25032 315 142 18108 24553
mp 325 25031 25033
intro 25034
mp 24902 2876 25035
intro 25036
gen 25037
mp 318 18101 25038
intro 25039
dne 25040
mp 328 25030 25041
intro 25042
intro 25043
gen 25044
gen 25045
gen 25046
gen 25047
mp 336 25026 25048
intro 25049
imp 266 89
all 25051
= 262 24686
= 4174 4223
= 142 127
imp 25054 25055
spec 12604 17 12605
spec 25056 261 25057
+ 21677 142
= 25059 1
= 392 1
+ 21270 127
+ 21677 127
= 25062 25063
= 416 256
imp 25065 89
all 25066
imp 25067 89
= 254 474
imp 25069 89
all 25070
imp 25071 89
+ 551 127
= 25073 392
+ 21270 142
= 25075 392
imp 25076 219
imp 25074 25077
imp 25072 25078
= 2009 1901
imp 25080 89
all 25081
imp 25082 89
+ 1337 142
= 25084 479
* 474 1
+ 25086 255
= 25087 479
imp 25088 219
imp 25085 25089
imp 25083 25090
all 25091
= 2891 2970
imp 25093 89
all 25094
imp 25095 89
+ 2140 255
= 25097 531
* 1901 1
+ 25099 17
= 25100 531
imp 25101 219
imp 25098 25102
imp 25096 25103
all 25104
all 25105
= 254 3056
imp 25107 89
all 25108
imp 25109 89
+ 7048 127
= 25111 1167
* 2970 1
+ 25113 17
= 25114 1167
imp 25115 219
imp 25112 25116
imp 25110 25117
all 25118
all 25119
all 25120
all 12534
spec 274 255 2876
spec 25122 142 25123
spec 25121 17 25124
spec 25106 127 25125
spec 25092 1 25126
spec 25079 5 25127
mp 25068 25128 2876
mp 266 25129 2876
mp 263 25130 2876
mp 123 6897 25131
= 2009 474
imp 25133 89
all 25134
imp 25135 89
= 25059 392
= 25062 392
imp 25138 872
imp 25137 25139
imp 25136 25140
= 2891 1901
imp 25142 89
all 25143
imp 25144 89
+ 1337 255
= 25146 479
+ 25086 142
= 25148 479
imp 25149 219
imp 25147 25150
imp 25145 25151
all 25152
= 2823 2970
imp 25154 89
all 25155
imp 25156 89
+ 2140 392
= 25158 531
imp 25159 25102
imp 25157 25160
all 25161
all 25162
spec 25121 127 25124
spec 25163 17 25164
spec 25153 5 25165
spec 25141 1 25166
mp 260 25167 2876
mp 263 25168 2876
mp 266 25169 2876
mp 219 25132 25170
subst 1480 5 1 25171 4688
subst 706 1 5 25172 4071
refl 24686
law 25174
subst 25064 5 1 25173 25175
= 1 25073
refl 265
law 25178
subst 25177 265 255 2876 25179
subst 25061 265 24686 25176 25180
subst 25060 255 24686 25181 2876
mp 25053 25058 25182
mp 23945 2876 25183
intro 25184
gen 25185
mp 25052 2876 25186
intro 25187
dne 25188
mp 37 2876 25189
intro 25190
gen 25191
mp 285 2876 25192
intro 25193
dne 25194
intro 25195
mp 298 2876 2876
intro 25197
intro 25198
mp 300 2876 25199
intro 25200
dne 25201
mp 298 25196 25202
intro 25203
mp 300 2876 24763
intro 25205
dne 25206
mp 293 25204 25207
intro 25208
mp 301 25209 2876
intro 25210
mp 286 2876 2876
intro 25212
intro 25213
mp 288 2876 25214
intro 25215
dne 25216
mp 286 25211 25217
intro 25218
intro 14594
intro 25220
mp 288 2876 25221
intro 25222
dne 25223
mp 280 25219 25224
intro 25225
mp 289 25226 2876
intro 25227
intro 25228
gen 25229
gen 25230
gen 25231
gen 25232
mp 307 25050 25233
intro 25234
s 25059
+ 25236 1
= 25237 25059
imp 25238 89
all 25239
imp 25240 89
spec 196 262 2876
+ 25073 1
= 25243 25059
imp 25244 89
all 25245
imp 25246 89
= 25237 25073
imp 25248 89
all 25249
imp 25250 89
+ 24362 255
s 25252
+ 25253 1
+ 6568 142
= 25254 25255
imp 25256 89
all 25257
imp 25258 89
+ 25255 1
= 25260 5
imp 25261 89
all 25262
imp 25263 89
= 25254 5
imp 25265 89
all 25266
imp 25267 89
imp 25264 25268
imp 25259 25269
* 1901 142
+ 25271 392
s 25272
+ 25273 1
= 25274 17
imp 25275 89
all 25276
imp 25277 89
= 25274 5
imp 25279 89
all 25280
imp 25281 89
imp 123 25282
imp 25278 25283
all 25284
s 262
spec 140 25286 2876
spec 25285 265 25287
spec 25270 262 25288
+ 21677 256
+ 25290 1
= 25291 25073
imp 25292 89
all 25293
imp 25294 89
= 25237 25290
imp 25296 89
all 25297
imp 25298 89
+ 24362 474
= 25254 25300
imp 25301 89
all 25302
imp 25303 89
+ 25300 1
= 25305 5
imp 25306 89
all 25307
imp 25308 89
imp 25309 25268
imp 25304 25310
spec 25285 24722 25287
spec 25311 265 25312
+ 21677 253
+ 25314 1
= 25315 25290
imp 25316 89
all 25317
imp 25318 89
= 25237 25314
imp 25320 89
all 25321
imp 25322 89
+ 24362 256
= 25254 25324
imp 25325 89
all 25326
imp 25327 89
+ 25324 1
= 25329 5
imp 25330 89
all 25331
imp 25332 89
imp 25333 25268
imp 25328 25334
+ 261 276
spec 25285 25336 25287
spec 25335 24722 25337
= 25286 25336
= 25236 1
imp 25340 25268
spec 125 25286 2876
spec 25341 25336 25342
= 1 25314
addS 261 127
law 25345
refl 25336
law 25347
subst 25344 25336 25286 25346 25348
mp 25339 25343 25349
mp 25323 25338 25350
+ 21677 1
= 25352 21677
imp 25353 89
all 25354
imp 25355 89
+ 24362 1
= 25357 24362
imp 25358 89
all 25359
imp 25360 89
+ 24362 5
= 25329 25362
imp 25363 89
all 25364
imp 25365 89
imp 12666 25366
imp 25361 25367
+ 25271 1
= 25369 25271
imp 25370 89
all 25371
imp 25372 89
+ 25271 17
+ 25374 1
+ 25271 5
= 25375 25376
imp 25377 89
all 25378
imp 25379 89
imp 123 25380
imp 25373 25381
all 25382
+ 16579 1
= 25384 127
imp 25385 89
all 25386
imp 25387 89
+ 16579 17
+ 25389 1
= 25390 150
imp 25391 89
all 25392
imp 25393 89
imp 123 25394
imp 25388 25395
all 25396
all 25397
spec 159 261 2876
spec 25398 261 25399
spec 25383 276 25400
spec 25368 253 25401
spec 107 261 2876
mp 25356 25402 25403
mp 260 25404 2876
mp 25319 25351 25405
mp 25299 25313 25406
+ 551 1
= 25408 25073
imp 25409 89
all 25410
imp 25411 89
= 25291 551
imp 25413 89
all 25414
imp 25415 89
= 25305 6568
imp 25417 89
all 25418
imp 25419 89
= 6569 5
imp 25421 89
all 25422
imp 25423 89
imp 25424 25309
imp 25420 25425
+ 25271 1901
+ 25427 1
= 25428 17
imp 25429 89
all 25430
imp 25431 89
= 25428 5
imp 25433 89
all 25434
imp 25435 89
imp 123 25436
imp 25432 25437
all 25438
spec 140 24722 2876
spec 25439 264 25440
spec 25426 265 25441
* 256 183
+ 25443 1
= 25444 551
imp 25445 89
all 25446
imp 25447 89
= 25291 25443
imp 25449 89
all 25450
imp 25451 89
* 474 276
= 25305 25453
imp 25454 89
all 25455
imp 25456 89
+ 25453 1
= 25458 5
imp 25459 89
all 25460
imp 25461 89
imp 25462 25309
imp 25457 25463
spec 25439 24718 25440
spec 25464 264 25465
= 24722 24718
= 25290 1
imp 25468 25309
spec 125 24722 2876
spec 25469 24718 25470
= 1 25443
mulS 253 5
law 25473
refl 24718
law 25475
subst 25472 24718 24722 25474 25476
mp 25467 25471 25477
mp 25452 25466 25478
= 25458 1337
imp 25480 89
all 25481
imp 25482 89
imp 5196 25483
imp 24361 25484
= 2823 1901
imp 25486 89
all 25487
imp 25488 89
= 6582 2140
imp 25490 89
all 25491
imp 25492 89
imp 123 25493
imp 25489 25494
all 25495
= 2971 127
imp 25497 89
all 25498
imp 25499 89
* 2970 17
+ 25501 1
= 25502 163
imp 25503 89
all 25504
imp 25505 89
imp 123 25506
imp 25500 25507
all 25508
all 25509
spec 172 253 2876
spec 25510 253 25511
spec 25496 6 25512
spec 25485 1 25513
mp 24357 25514 24395
mp 201 25515 2876
mp 25448 25479 25516
mp 25416 25442 25517
= 265 265
spec 25410 17 2876
mp 25519 25520 25179
intro 25521
mp 25412 25518 25522
mp 25295 25407 25523
mp 25251 25289 25524
= 265 262
= 25073 1
imp 25527 25264
spec 125 265 2876
spec 25528 262 25529
= 1 25059
refl 262
law 25532
subst 25531 262 255 2876 25533
subst 25527 255 262 25534 2876
mp 25526 25530 25535
mp 25247 25525 25536
mp 25241 25242 25537
intro 25538
mp 201 25539 23759
intro 25540
dne 25541
intro 25542
intro 25543
intro 25544
gen 25545
gen 25546
gen 25547
gen 25548
gen 25549
gen 25550
mp 275 25235 25551
intro 25552
mp 219 23293 14307
spec 3884 1 3885
subst 706 1 5 2876 4071
mp 119 25555 25556
mp 123 2876 25557
intro 25558
mp 728 25554 25559
intro 25560
gen 25561
gen 25562
mp 252 25553 25563
intro 25564
imp 132 89
= 236 235
= 235 11305
imp 25568 11662
imp 21110 25569
= 11305 236
imp 25571 1691
imp 2172 25572
all 25573
spec 241 5 2876
spec 25574 17 25575
spec 25570 1 25576
imp 22663 913
spec 221 17 2876
spec 25578 5 25579
mp 25566 25580 2876
mp 924 25577 25581
* 127 6
= 1 25583
refl 235
law 25585
subst 25584 235 236 2876 25586
mp 25567 25582 25587
subst 1480 5 17 25588 4688
mp 37 2876 25589
intro 25590
= 11305 235
imp 25592 23945
imp 147 25593
* 142 208
= 25595 236
imp 25596 7958
imp 3668 25597
all 25598
spec 241 17 2876
spec 25599 5 25600
spec 25594 1 25601
mp 132 25602 2876
mp 237 25603 2876
mp 37 2876 25604
intro 25605
mp 25566 25591 25606
intro 25607
dne 25608
intro 25609
gen 25610
gen 25611
gen 25612
mp 245 25565 25613
intro 25614
= 22268 0
= 142 143
= 1 6522
refl 4232
law 25619
subst 25618 4232 127 6526 25620
subst 25617 0 1 5542 25621
subst 4399 128 17 2876 25622
intro 25623
= 24724 0
= 19354 0
imp 25626 206
spec 233 64 2876
spec 25627 1 25628
+ 5989 5
= 25630 1
= 1 22672
mulS 1 5
law 25633
refl 22268
law 25635
subst 25632 22268 24724 25634 25636
subst 25631 22268 0 2876 25637
mp 25625 25629 25638
mp 206 25624 25639
intro 25640
+ 25583 22268
+ 25583 0
= 25642 25643
+ 1 22672
= 25645 5451
= 22672 0
imp 25646 25647
+ 1 22677
= 25649 13
= 22677 5
imp 25650 25651
all 25652
spec 46 22268 2876
spec 25653 0 25654
spec 25648 25583 25655
* 142 183
+ 25657 22672
= 25658 1
* 128 6
* 13971 183
= 25661 1
* 17 6
= 3995 1
+ 25657 0
= 1 25665
add0 25583
law 25667
refl 25643
law 25669
subst 25666 25643 25583 25668 25670
= 1 25657
refl 25583
law 25673
subst 25672 25583 25663 2876 25674
subst 25664 25583 25643 25671 25675
* 1 183
= 25661 25677
refl 25660
law 25679
subst 25678 128 17 2876 25680
subst 25662 25663 25643 25676 25681
+ 1937 127
+ 64 25683
+ 1 25684
= 1 25661
* 4223 4920
+ 5 142
* 25688 4183
= 25689 1
+ 1 64
+ 25691 25683
+ 21364 1
+ 5 19354
= 25693 25694
spec 22 64 18680
spec 25695 25683 25696
* 1 4920
* 127 4920
+ 25698 25699
* 5 4183
* 142 4183
+ 25701 25702
= 25703 1
+ 25691 25699
+ 21364 25702
= 25706 25693
= 25702 1
+ 127 1937
spec 4189 1937 4190
+ 3679 163
+ 3689 161
= 25712 1
+ 127 163
+ 142 161
= 25715 143
refl 25714
law 25717
subst 25716 163 1937 6349 25718
= 25712 6499
refl 25711
law 25721
subst 25720 3679 127 4203 25722
subst 25713 25714 25709 25719 25723
spec 4210 5 4216
subst 25708 25711 25709 25724 25725
subst 25708 25709 25683 25710 25726
refl 25705
law 25728
subst 25707 25699 25683 25727 25729
+ 1 25702
= 25703 25731
= 25701 1
+ 52 64
+ 1962 5989
+ 1 5989
= 25735 25736
refl 25734
law 25738
subst 25737 52 1 4559 25739
spec 4571 5 4573
subst 25733 25734 25691 25740 25741
refl 25700
law 25743
subst 25732 25698 25691 25742 25744
subst 25704 25705 25692 25730 25745
* 25688 1
+ 59 1582
= 25747 25748
spec 79 127 18801
spec 25749 4920 25750
subst 25690 25700 25692 25746 25751
subst 25690 25692 25685 25697 25752
* 4223 6
* 25688 183
= 25755 25747
refl 25754
law 25757
subst 25756 6 4920 4945 25758
spec 4189 1 4190
subst 25678 128 4223 25760 25680
subst 25662 25754 25687 25759 25761
subst 25662 25687 25685 25753 25762
subst 25686 25660 25685 25763 25680
+ 25683 25691
+ 1812 142
+ 25766 21364
= 25767 1
+ 64 127
+ 1 25769
+ 1937 25770
+ 5989 142
+ 5 25772
+ 1812 25773
= 25774 1
+ 1937 25769
+ 1 25776
+ 1812 25772
+ 5 25778
= 25779 8
+ 1812 19354
+ 5989 6343
= 25781 25782
spec 21532 64 21533
spec 25783 127 25784
refl 25777
law 25786
subst 25780 25776 25684 25785 25787
spec 21532 1 21533
spec 20592 25769 25789
subst 25775 25777 25685 25788 25790
+ 127 25691
+ 1937 25792
+ 142 21364
+ 1812 25794
= 25795 6343
= 25794 1
+ 127 64
+ 1 25798
+ 142 5989
+ 5 25800
= 25801 8
spec 4189 64 4190
refl 25799
law 25804
subst 25802 25798 25769 25803 25805
spec 15524 64 19122
subst 25797 25799 25770 25806 25807
refl 25793
law 25809
subst 25796 25792 25770 25808 25810
+ 25766 1
+ 1812 143
= 25812 25813
+ 1217 5
+ 25815 1
= 25816 21528
all 25817
spec 23 1937 2876
spec 25818 127 25819
spec 25814 25691 25820
subst 25768 25793 25771 25811 25821
subst 25768 25771 25685 25791 25822
+ 25683 22268
+ 25766 22672
= 25825 25812
= 22672 1
= 22672 59
subst 25828 6 4920 4945 25636
subst 25827 25698 25691 25742 25829
refl 25824
law 25831
subst 25826 22268 25691 25830 25832
= 25658 25645
= 25657 1
= 25657 1582
subst 25836 6 4920 4945 25674
subst 25835 25699 25683 25727 25837
refl 25642
law 25839
subst 25834 25583 25683 25838 25840
subst 25659 25824 25765 25833 25841
subst 25659 25765 25685 25823 25842
subst 25659 25685 25660 25764 25843
subst 25659 25660 25643 25682 25844
mp 25644 25656 25845
mp 25616 25641 25846
mp 23945 2876 25847
intro 25848
gen 25849
mp 131 2876 25850
intro 25851
dne 25852
intro 25853
intro 25854
gen 25855
gen 25856
gen 25857
mp 242 25615 25858
intro 25859
+ 5 208
= 25861 0
= 208 0
imp 25862 25863
imp 232 25864
all 25865
= 5451 0
imp 25867 2303
ind 232
mp 25868 25869 5005
= 9 0
nz 8
law 25872
s 18
= 25874 1
+ 17 6
= 1 25876
addS 5 1
law 25878
refl 25861
law 25880
subst 25877 25861 9 25879 25881
subst 25875 25861 0 2876 25882
mp 25871 25873 25883
intro 25884
dne 25885
intro 25886
intro 25887
gen 25888
mp 25866 25870 25889
gen 25890
mp 234 25860 25891
intro 25892
spec 17497 1 17498
spec 5198 5 25894
spec 16408 1 16409
mp 123 25896 2876
mp 202 25897 2876
mp 201 25895 25898
mp 219 25899 2876
mp 17483 17484 25900
intro 25901
dne 25902
intro 25903
intro 25904
gen 25905
gen 25906
mp 230 25893 25907
intro 25908
mp 207 22583 2876
spec 2775 1 2876
+ 253 5
= 25912 1
= 1 148
refl 150
law 25915
subst 25914 150 17 2876 25916
subst 1461 17 150 25917 3824
= 25912 143
+ 51 4223
+ 127 208
+ 142 6
= 1 25922
= 25922 1
+ 142 4920
= 25925 1
+ 51 13971
= 25927 445
refl 15520
law 25929
subst 25928 128 4223 25760 25930
+ 142 445
+ 51 143
= 25932 25933
spec 19114 51 19115
spec 25934 1 25935
subst 25926 15520 25920 25931 25936
= 25922 143
refl 25921
law 25939
subst 25938 208 445 5472 25940
subst 25924 15519 25920 25937 25941
subst 25923 25921 25920 25942 25940
+ 4185 1
+ 6487 5
= 25945 1
+ 6487 1
= 25947 25933
spec 20605 127 20606
spec 25948 1 25949
subst 25946 15520 25920 25931 25950
= 25912 13
refl 416
law 25953
subst 25952 276 4185 6536 25954
subst 25913 25944 25920 25951 25955
subst 25913 25920 25921 25943 25956
subst 25919 208 5 14551 25957
subst 25913 150 17 25918 25958
mp 5189 25911 25959
intro 25960
mp 2777 2876 25961
intro 25962
gen 25963
mp 211 25910 25964
intro 25965
dne 25966
mp 5192 2876 25967
intro 25968
= 127 128
subst 25970 0 1 5542 15297
subst 3705 25 5 2876 25971
mp 37 2876 25972
intro 25973
dne 25974
mp 5192 2876 25975
intro 25976
mp 207 25969 25977
intro 25978
dne 25979
mp 5192 2876 25980
intro 25981
gen 25982
mp 122 2876 25983
intro 25984
dne 25985
intro 25986
intro 25987
gen 25988
gen 25989
mp 226 25909 25990
intro 25991
= 8 183
imp 25993 89
all 25994
imp 25995 89
imp 623 25996
all 25997
imp 221 25998
all 25999
imp 112 89
imp 26001 1433
all 26002
ind 221
mp 112 2876 3533
intro 26005
dne 26006
intro 26007
gen 26008
mp 26003 26004 26009
spec 190 1 2876
spec 189 17 26011
spec 25578 1 2876
imp 1081 12472
spec 190 17 2876
spec 26014 1 26015
mp 136 26016 2876
subst 12448 208 5 14551 26017
mp 5192 2876 26018
intro 26019
mp 876 26013 26020
mp 872 26012 26021
subst 22659 208 5 14551 26022
mp 11542 2876 26023
intro 26024
gen 26025
mp 211 25910 26026
intro 26027
dne 26028
mp 25996 2876 26029
intro 26030
spec 112 6 2876
subst 22592 0 1 5542 26032
mp 25996 2876 26033
intro 26034
mp 207 26031 26035
intro 26036
dne 26037
intro 26038
gen 26039
intro 26040
gen 26041
mp 26000 26010 26042
mp 222 25992 26043
intro 26044
imp 25863 89
= 6 208
imp 26047 89
all 26048
imp 26049 89
imp 26046 26050
imp 213 26051
all 26052
= 0 208
imp 26054 89
all 26055
imp 26056 89
imp 2312 26057
ind 213
dne 8744
intro 26060
mp 26058 26059 26061
= 208 208
spec 26048 1 2876
refl 208
law 26065
mp 26063 26064 26066
intro 26067
intro 26068
intro 26069
gen 26070
mp 26053 26062 26071
mp 214 26045 26072
intro 26073
mp 201 25895 2876
spec 124 5 4068
subst 1480 5 1 2876 4688
mp 706 26076 26077
mp 219 26075 26078
mp 17483 17484 26079
intro 26080
intro 26081
gen 26082
gen 26083
mp 205 26074 26084
intro 26085
nz 1
law 26087
= 25861 4931
+ 1 6
= 26090 5451
= 6 0
imp 26091 26092
+ 1 183
= 26094 13
= 183 5
imp 26095 26096
all 26097
spec 46 208 2876
spec 26098 0 26099
spec 26093 5 26100
= 25876 1
= 1 4230
refl 4931
law 26104
subst 26103 4931 5 4935 26105
subst 21120 5 4931 26106 2876
+ 17 4920
= 26108 1
+ 17 445
= 26110 21129
spec 18958 51 18959
spec 26111 1 26112
subst 26109 20116 21117 21127 26113
= 25876 25
subst 26115 208 445 5472 25881
subst 26102 20115 21117 26114 26116
subst 26102 21117 7 21139 26117
subst 26102 7 4931 26107 26118
mp 26089 26101 26119
mp 25863 26088 26120
mp 89 2876 26121
intro 26122
gen 26123
mp 194 2876 26124
intro 26125
dne 26126
intro 26127
gen 26128
mp 197 26086 26129
intro 26130
spec 12490 1 2876
+ 276 5
= 26133 208
= 1 150
refl 25
law 26136
subst 26135 25 5 2876 26137
subst 1480 5 25 26138 4688
= 26133 1
+ 51 42
s 25
s 150
= 1 26143
= 26143 1
+ 42 51
+ 13595 51
= 26147 1
+ 1 4183
spec 20117 17 20119
+ 1 4222
+ 5 4227
= 26152 8
refl 26151
law 26154
subst 26153 4222 4183 4226 26155
+ 13595 1
= 26157 18956
spec 22 17 18680
spec 26158 51 26159
subst 26148 26151 26149 26156 26160
subst 26148 26149 26141 26150 26161
s 42
= 1 26147
+ 42 0
s 26165
+ 13595 0
s 26167
= 26168 208
add0 42
law 26170
refl 26166
law 26172
subst 26169 26165 42 26171 26173
addS 42 0
law 26175
subst 26148 26166 26163 26174 26176
refl 26146
law 26178
subst 26164 26146 26163 26177 26179
= 26143 208
refl 26142
law 26182
subst 26181 25 42 13630 26183
subst 26145 26163 26146 26180 26184
subst 26145 26146 26141 26162 26185
subst 26144 26142 26141 26186 26183
+ 4185 5
= 26188 1
+ 51 150
= 26190 445
refl 21129
law 26192
subst 26191 25 42 13630 26193
= 25944 15520
spec 20605 17 20606
spec 26195 1 26196
subst 26189 21129 26141 26194 26197
= 26133 13
refl 184
law 26200
subst 26199 183 4183 4246 26201
subst 26140 21128 26141 26198 26202
subst 26140 26141 26142 26187 26203
subst 26134 25 5 26139 26204
mp 185 26132 26205
intro 26206
mp 12492 2876 26207
intro 26208
gen 26209
mp 122 2876 26210
intro 26211
dne 26212
intro 26213
gen 26214
gen 26215
mp 191 26131 26216
intro 26217
spec 145 1 2876
+ 128 5
= 26220 18
= 14091 128
= 13971 127
imp 26222 26223
= 16983 8
= 16982 5
imp 26225 26226
all 26227
spec 40 128 2876
spec 26228 17 26229
spec 26224 5 26230
+ 13971 17
= 26232 1
+ 1 13595
+ 148 5
= 1 26235
= 26235 1
+ 13890 5
= 26238 1
+ 5 4223
spec 32 127 18974
+ 17 13971
= 26242 25
refl 18956
law 26244
subst 26243 128 4223 25760 26245
+ 13890 1
+ 17 143
= 26247 26248
spec 18638 127 18639
spec 26249 1 26250
subst 26239 18956 26240 26246 26251
subst 26239 26240 26234 26241 26252
= 26235 13
refl 174
law 26255
subst 26254 150 13595 13915 26256
subst 26237 26157 26234 26253 26257
subst 26236 174 26234 26258 26256
+ 4223 5
+ 25688 17
= 26261 1
+ 1 150
+ 5 148
= 26264 8
refl 26263
law 26266
subst 26265 150 13595 13915 26267
+ 25688 1
= 26269 15523
spec 22 127 18680
spec 26270 5 26271
subst 26262 26263 26234 26268 26272
= 26232 42
refl 26220
law 26275
subst 26274 128 4223 25760 26276
subst 26233 26260 26234 26273 26277
subst 26233 26234 174 26259 26278
subst 26233 174 18 2876 26279
mp 26221 26231 26280
mp 129 26219 26281
intro 26282
mp 147 2876 26283
intro 26284
gen 26285
mp 177 2876 26286
intro 26287
dne 26288
intro 26289
gen 26290
gen 26291
gen 26292
mp 182 26218 26293
intro 26294
= 6427 161
imp 26296 89
all 26297
imp 26298 89
= 6439 1291
imp 26300 89
all 26301
imp 26302 89
+ 1937 1582
+ 1291 26304
= 26305 161
spec 26301 26304 2876
+ 1812 64
+ 6291 26308
= 26309 578
= 1 18528
refl 1001
law 26312
subst 26311 1001 142 2876 26313
subst 3237 142 1001 26314 7207
* 18528 5
+ 1812 26316
+ 6291 26317
* 18528 1
= 26318 26319
= 1 13971
refl 128
law 26322
subst 26321 128 17 2876 26323
subst 1461 17 128 26324 3824
= 26318 1
+ 1937 1217
+ 4101 26327
+ 64 26328
* 1001 128
* 18528 13971
= 1 26331
= 26331 1
+ 5 255
* 26334 4223
+ 17 392
* 26336 25688
= 26337 1
+ 64 1937
+ 4101 1217
+ 26339 26340
+ 5989 1812
+ 393 10565
+ 26342 26343
= 26344 1
+ 1937 26340
+ 64 26346
+ 1812 26343
+ 5989 26348
= 26349 19354
+ 1812 18608
+ 393 6343
= 26351 26352
spec 21532 4101 21533
spec 26353 1217 26354
refl 26347
law 26356
subst 26350 26346 26328 26355 26357
+ 26342 1
= 26359 25782
spec 19464 1937 19465
spec 26360 26340 26361
subst 26345 26347 26329 26358 26362
* 5 4223
* 255 4223
+ 26364 26365
* 17 25688
* 392 25688
+ 26367 26368
= 26369 1
+ 26339 26365
+ 26342 26368
= 26372 26359
= 26368 1
+ 1549 1291
+ 4445 6291
= 26376 1
+ 4101 1291
+ 393 6291
= 26379 18608
spec 19183 127 19184
refl 26378
law 26382
subst 26380 1291 1217 26381 26383
+ 1 6291
= 26376 26385
refl 26375
law 26387
subst 26386 1549 4101 19185 26388
subst 26377 26378 26340 26384 26389
* 392 8
+ 4445 2385
= 26391 26392
spec 14358 1 14359
spec 26393 127 26394
subst 26374 26375 26340 26390 26395
refl 26371
law 26397
subst 26373 26365 26340 26396 26398
+ 1 26368
= 26369 26400
= 26367 1
+ 59 1937
+ 69 1812
= 26404 6344
refl 26403
law 26406
subst 26405 59 64 10779 26407
spec 18745 1 18746
spec 72 127 26409
subst 26402 26403 26339 26408 26410
refl 26366
law 26412
subst 26401 26364 26339 26411 26413
subst 26370 26371 26341 26399 26414
* 26336 1
+ 70 2385
= 26416 26417
* 150 1
+ 793 59
= 26419 26420
all 26421
spec 80 5 2876
spec 26422 255 26423
spec 26418 4223 26424
subst 26338 26366 26341 26415 26425
subst 26338 26341 26329 26363 26426
* 26334 128
* 26336 13971
= 26429 26416
refl 26428
law 26431
subst 26430 128 4223 25760 26432
* 1 13971
= 26331 26434
spec 13699 5 13700
refl 26330
law 26437
subst 26435 1001 26334 26436 26438
subst 26333 26428 26335 26433 26439
subst 26333 26335 26329 26427 26440
subst 26332 26330 26329 26441 26438
+ 4101 1937
+ 64 26443
+ 1217 26444
+ 393 1812
+ 5989 26446
+ 10565 26447
= 26448 1
+ 1217 26443
+ 64 26450
+ 10565 26446
+ 5989 26452
= 26453 19354
= 26452 1
+ 1217 1937
+ 4101 26456
+ 10565 1812
+ 393 26458
= 26459 18608
+ 10565 1
+ 1 10565
= 26461 26462
spec 15 1217 2876
spec 26463 1937 26464
refl 26457
law 26466
subst 26460 26456 26327 26465 26467
+ 10565 18608
+ 393 26461
= 26469 26470
+ 11139 8
+ 11139 1
+ 5 26473
= 26472 26474
all 26475
spec 34 1217 2876
spec 26476 4101 26477
spec 26471 1937 26478
subst 26455 26457 26328 26468 26479
refl 26451
law 26481
subst 26454 26450 26328 26480 26482
+ 10565 19354
+ 5989 26461
= 26484 26485
spec 26476 64 26477
spec 26486 26443 26487
subst 26449 26451 26329 26483 26488
* 1001 1
+ 1937 26490
+ 1217 26491
+ 10565 26317
= 26493 26461
= 26317 1
+ 64 4101
+ 1937 26496
+ 5989 393
+ 1812 26498
= 26499 1
+ 1937 4101
+ 64 26501
+ 1812 393
+ 5989 26503
= 26504 19354
spec 6345 4101 6346
refl 26502
law 26507
subst 26505 26501 26443 26506 26508
spec 25783 4101 25784
subst 26500 26502 26444 26509 26510
= 26317 6343
= 26316 1
* 26334 1
* 26336 5
= 26515 1
+ 59 1549
+ 69 4445
= 26518 1
+ 64 1549
+ 5989 4445
= 26521 19354
refl 26520
law 26523
subst 26522 1549 4101 19185 26524
= 26518 14327
refl 26517
law 26527
subst 26526 59 64 10779 26528
subst 26519 26520 26496 26525 26529
spec 26418 1 26424
subst 26516 26517 26496 26530 26531
= 26316 64
refl 26490
law 26534
subst 26533 1001 26334 26436 26535
subst 26513 26514 26496 26532 26536
refl 26491
law 26538
subst 26512 26490 26496 26537 26539
subst 26495 26497 26444 26511 26540
refl 26492
law 26542
subst 26494 26491 26444 26541 26543
+ 1 26317
= 26318 26545
+ 1291 26491
refl 26547
law 26548
subst 26546 1291 1217 26381 26549
subst 26326 26492 26445 26544 26550
subst 26326 26445 26329 26489 26551
subst 26326 26329 26330 26442 26552
subst 26320 128 17 26325 26553
subst 26310 1001 142 26315 26554
mp 26306 26307 26555
intro 26556
mp 26303 2876 26557
intro 26558
gen 26559
mp 131 2876 26560
intro 26561
dne 26562
mp 26299 2876 26563
intro 26564
gen 26565
mp 146 2876 26566
intro 26567
dne 26568
intro 26569
intro 26570
gen 26571
gen 26572
gen 26573
gen 26574
mp 173 26295 26575
intro 26576
+ 15485 1
= 26578 148
imp 26579 89
all 26580
imp 26581 89
+ 1294 1
= 26583 15485
imp 26584 89
all 26585
imp 26586 89
+ 15485 8
= 26588 148
spec 26585 8 2876
+ 1294 18
= 26591 4223
+ 18528 1
= 26591 26593
= 26591 1
+ 5 15515
+ 1 26596
+ 1001 128
+ 18528 13971
= 1 26599
= 26599 1
+ 26334 4223
+ 26336 25688
= 26603 1
+ 1 15515
+ 5 26605
spec 32 15515 18974
+ 255 4223
+ 5 26608
+ 392 25688
+ 17 26610
= 26611 25
= 26610 1
+ 1 15485
+ 5 1294
= 26615 8
spec 13699 127 13700
refl 26614
law 26618
subst 26616 15485 15515 26617 26619
+ 479 8
+ 5 4453
= 26621 26622
all 26623
spec 34 255 2876
spec 26624 1 26625
spec 13586 127 26626
subst 26613 26614 26605 26620 26627
refl 26609
law 26629
subst 26612 26608 26605 26628 26630
+ 26336 1
+ 17 2334
= 26632 26633
spec 18638 255 18639
spec 26634 4223 26635
subst 26604 26609 26606 26631 26636
subst 26604 26606 26597 26607 26637
+ 26334 128
+ 26336 13971
= 26640 26632
refl 26639
law 26642
subst 26641 128 4223 25760 26643
+ 1 13971
= 26599 26645
refl 26598
law 26647
subst 26646 1001 26334 26436 26648
subst 26601 26639 26602 26644 26649
subst 26601 26602 26597 26638 26650
subst 26600 26598 26597 26651 26648
+ 15515 13
+ 142 392
+ 26654 14034
= 26655 1
+ 1 26334
+ 127 26657
+ 5 26336
+ 142 26659
= 26660 1
+ 127 26334
+ 1 26662
+ 142 26336
+ 5 26664
= 26665 8
+ 142 25
= 26667 26248
spec 19114 5 19115
spec 26668 255 26669
refl 26663
law 26671
subst 26666 26662 26596 26670 26672
spec 15524 26334 19122
subst 26661 26663 26597 26673 26674
+ 255 13
+ 127 26676
+ 392 14034
+ 142 26678
= 26679 143
= 26678 1
+ 1 1001
+ 5 18528
= 26683 8
refl 26682
law 26685
subst 26684 1001 26334 26436 26686
spec 13586 5 26626
subst 26681 26682 26657 26687 26688
refl 26677
law 26690
subst 26680 26676 26657 26689 26691
+ 26654 1
+ 142 2334
= 26693 26694
= 14102 19111
all 26696
spec 23 127 2876
spec 26697 255 26698
spec 26695 13 26699
subst 26656 26677 26658 26692 26700
subst 26656 26658 26597 26675 26701
+ 15515 8
+ 26654 18
= 26704 26693
refl 26703
law 26706
subst 26705 8 13 14056 26707
+ 1 18
= 26591 26709
refl 26588
law 26711
subst 26710 15485 15515 26617 26712
subst 26595 26703 26653 26708 26713
subst 26595 26653 26597 26702 26714
subst 26595 26597 26598 26652 26715
subst 26594 128 17 26325 26716
subst 26592 1001 142 26315 26717
mp 26589 26590 26718
intro 26719
mp 26587 2876 26720
intro 26721
gen 26722
mp 131 2876 26723
intro 26724
dne 26725
mp 26582 2876 26726
intro 26727
gen 26728
mp 146 2876 26729
intro 26730
dne 26731
intro 26732
intro 26733
gen 26734
gen 26735
gen 26736
gen 26737
mp 160 26577 26738
intro 26739
= 15522 17
spec 8221 8 2876
+ 255 18
= 26743 1
= 26743 13
= 1 16982
subst 26746 13971 127 2876 17104
subst 2553 127 13971 26747 6053
+ 1 25688
+ 16982 5
= 1 26750
= 26750 1
+ 17267 5
= 26753 1
+ 5 4174
spec 32 142 18974
+ 17 1001
= 26757 25
spec 13346 1 13347
refl 15523
law 26760
subst 26758 143 4174 26759 26761
+ 17267 1
+ 17 2187
= 26763 26764
spec 18638 142 18639
spec 26765 1 26766
subst 26754 15523 26755 26762 26767
subst 26754 26755 26749 26756 26768
= 26750 13
spec 13346 5 13347
refl 14091
law 26772
subst 26770 13971 25688 26771 26773
subst 26752 26269 26749 26769 26774
subst 26751 14091 26749 26775 26773
+ 142 13
+ 255 14034
= 26778 1
+ 5 16982
= 26780 8
refl 26645
law 26782
subst 26781 13971 25688 26771 26783
spec 13587 1 13588
spec 19113 5 26785
subst 26779 26645 26749 26784 26786
= 26743 2187
refl 15522
law 26789
subst 26788 8 13 14056 26790
subst 26744 26777 26749 26787 26791
subst 26744 26749 14091 26776 26792
subst 26745 13971 127 26748 26793
subst 26744 128 17 26325 26794
mp 26741 26742 26795
intro 26796
mp 8223 2876 26797
intro 26798
gen 26799
mp 131 2876 26800
intro 26801
dne 26802
mp 2172 2876 26803
intro 26804
gen 26805
mp 131 2876 26806
intro 26807
dne 26808
intro 26809
intro 26810
gen 26811
gen 26812
gen 26813
mp 141 26740 26814
intro 26815
= 4931 1
spec 121 0 2876
= 4230 1
subst 26819 5 1 2876 4935
mp 26817 26818 26820
intro 26821
intro 26822
gen 26823
gen 26824
mp 126 26816 26825
intro 26826
= 5446 208
spec 115 51 2876
= 1 6
subst 26830 208 445 5472 26066
subst 5450 445 208 26831 5448
mp 26828 26829 26832
intro 26833
gen 26834
mp 118 26827 26835
intro 26836
spec 110 1 2876
mp 3 26838 12188
intro 26839
gen 26840
mp 113 26837 26841
intro 26842
= 5451 1
spec 105 0 2876
mp 26844 26845 5455
intro 26846
gen 26847
mp 108 26843 26848
intro 26849
= 23628 0
spec 100 0 2876
mul0 1
law 26853
mp 26851 26852 26854
intro 26855
gen 26856
mp 103 26850 26857
intro 26858
spec 95 1 2876
mp 56 26860 5304
intro 26861
gen 26862
mp 98 26859 26863
intro 26864
spec 90 51 2876
mp 53 26866 4559
intro 26867
gen 26868
mp 93 26865 26869
intro 26870
* 69 208
* 17 236
= 26872 26873
imp 84 26874
all 26875
* 59 0
* 5 23628
= 26877 26878
ind 84
* 69 0
= 26881 1
= 4005 70
= 1 4043
refl 23628
law 26885
subst 26884 23628 0 26854 26886
refl 4043
law 26888
subst 26883 0 23628 26887 26889
= 1 4005
subst 26891 4043 0 4053 26889
subst 3527 4043 26878 26890 26892
mul0 59
law 26894
subst 26882 0 26878 26893 26895
mp 26879 26880 26896
* 898 6
= 26898 1
+ 82 69
* 898 5
+ 26901 898
= 26902 1
+ 83 69
+ 21748 898
= 26905 1
+ 59 5
* 17 26907
+ 69 17
* 127 26909
= 26910 793
= 1 25663
mulS 5 1
law 26913
refl 236
law 26915
subst 26912 236 26907 26914 26916
refl 26908
law 26918
subst 26911 26907 236 26917 26919
= 1 26910
* 127 1446
+ 21748 793
= 26922 26923
spec 19528 59 19529
spec 26924 5 26925
subst 26921 26908 26904 26926 26919
subst 26906 26908 26873 26920 26927
= 26902 20929
refl 26900
law 26930
subst 26929 82 83 2876 26931
subst 26903 26904 26873 26928 26932
mulS 69 1
law 26934
subst 26899 26900 26873 26933 26935
intro 26936
gen 26937
mp 26876 26897 26938
gen 26939
gen 26940
mp 87 26871 26941
intro 26942
* 14066 5
= 26944 1
* 1 18
* 5 14066
= 26947 1
+ 2221 64
+ 1937 5989
= 26950 1
+ 70 64
+ 163 5989
= 26953 11950
spec 66 1 2876
spec 65 5 26955
refl 26952
law 26957
subst 26954 64 59 26956 26958
= 26950 25736
spec 65 17 26955
refl 26949
law 26962
subst 26960 2221 70 26961 26963
subst 26951 26952 77 26959 26964
* 5 128
+ 1937 59
= 26966 26967
spec 73 17 4572
spec 26968 5 26969
subst 26948 26949 77 26965 26970
* 14066 1
* 1 14066
= 26972 26973
spec 66 18 2876
spec 26974 1 26975
subst 26945 26946 77 26971 26976
gen 26977
gen 26978
gen 26979
mp 81 26943 26980
intro 26981
* 17 25861
+ 69 235
= 26983 26984
imp 72 26985
all 26986
* 5 5451
+ 59 4043
= 26988 26989
ind 72
* 17 4931
= 26992 1
= 69 1
+ 59 0
+ 69 0
= 26996 1446
refl 26995
law 26998
subst 26997 0 4043 26892 26999
= 1 26996
add0 59
law 27002
subst 27001 26995 59 27003 26999
subst 26994 26995 26989 27000 27004
= 26992 70
refl 26988
law 27007
subst 27006 5451 1 5455 27008
subst 26993 59 26989 27005 27009
mp 26990 26991 27010
* 127 25876
= 27012 1
* 17 9
* 127 25874
= 27015 1
+ 68 17
* 127 18
+ 27018 127
= 27019 1
+ 71 17
+ 898 163
+ 27022 127
= 27023 1
+ 70 17
+ 69 27025
+ 163 127
+ 898 27027
= 27028 1645
mulS 17 1
law 27030
subst 25584 235 27025 27031 25586
refl 27026
law 27033
subst 27029 27025 235 27032 27034
+ 27022 1
+ 898 11950
= 27036 27037
+ 12239 1
+ 1676 8
= 27039 27040
all 27041
spec 23 69 2876
spec 27042 70 27043
spec 27038 17 27044
subst 27024 27026 26984 27035 27045
= 27019 4223
refl 27017
law 27048
subst 27047 68 71 2876 27049
subst 27020 27021 26984 27046 27050
mulS 17 8
law 27052
subst 27016 27017 26984 27051 27053
= 27012 793
refl 26983
law 27056
subst 27055 25861 9 25879 27057
subst 27013 27014 26984 27054 27058
intro 27059
gen 27060
mp 26987 27011 27061
gen 27062
gen 27063
mp 75 26982 27064
intro 27065
= 236 24471
imp 65 27067
all 27068
= 23628 48
ind 65
= 4043 1
subst 23466 48 0 23465 23468
subst 27072 0 48 27073 26854
mp 27070 27071 27074
= 25663 1
= 26909 1
+ 64 5
* 6 17
= 1 27079
spec 62 1 2876
spec 61 5 27081
refl 24471
law 27083
subst 27080 24471 27078 27082 27084
= 26909 42
refl 26907
law 27087
subst 27086 59 64 2876 27088
subst 27077 27078 24471 27085 27089
subst 27076 26907 24471 27090 26914
intro 27091
gen 27092
mp 27069 27075 27093
gen 27094
mp 67 27066 27095
intro 27096
* 6 208
+ 236 208
= 27098 27099
imp 61 27100
all 27101
+ 23628 0
= 24606 27103
ind 61
= 24610 1
+ 4043 0
= 1 27107
add0 23628
law 27109
refl 27103
law 27111
subst 27108 27103 23628 27110 27112
subst 3527 23628 27103 27113 26887
subst 27106 0 27103 27114 24614
mp 27104 27105 27115
* 183 6
= 27117 1
+ 12505 183
= 27119 1
+ 60 6
+ 69 5
+ 27122 183
= 27123 1
+ 60 5
s 27125
+ 27122 17
s 27127
= 27128 1
+ 26907 1
s 27130
+ 26909 5
s 27132
= 27133 1
+ 26907 208
+ 26909 6
= 27136 26090
refl 27135
law 27138
subst 27137 26907 236 26917 27139
= 1 27136
addS 26907 1
law 27142
subst 27141 27135 27131 27143 27139
subst 27134 27135 27099 27140 27144
= 27128 208
+ 27122 1
+ 1446 5
= 27147 27148
+ 984 1
+ 1645 5
= 27150 27151
all 27152
spec 29 59 2876
spec 27153 1 27154
spec 27149 5 27155
refl 27126
law 27157
subst 27146 27125 27130 27156 27158
subst 27129 27131 27099 27145 27159
addS 60 5
law 27161
subst 27124 27126 27099 27160 27162
= 27119 26094
subst 27164 58 60 2876 24734
subst 27120 27121 27099 27163 27165
mulS 6 1
law 27167
subst 27118 24732 27099 27166 27168
intro 27169
gen 27170
mp 27102 27116 27171
gen 27172
mp 63 27097 27173
intro 27174
* 51 208
= 27176 208
imp 56 27177
all 27178
* 51 0
= 27180 0
ind 56
mul0 51
law 27183
mp 27181 27182 27184
* 51 6
= 27186 1
+ 55 51
+ 373 51
= 27189 1
+ 55 0
s 27191
+ 373 0
s 27193
= 27194 1
subst 5465 55 1 2876 5467
= 27194 208
add0 55
law 27198
refl 27192
law 27200
subst 27197 27191 55 27199 27201
subst 27195 5436 208 27196 27202
addS 55 0
law 27204
subst 27190 27192 208 27203 27205
mulS 51 1
law 27207
subst 27187 27188 208 27206 27208
intro 27209
gen 27210
mp 27179 27185 27211
mp 57 27175 27212
intro 27213
= 1962 1
+ 23628 1
+ 4043 5
= 27217 1
= 27217 13
refl 27216
law 27220
subst 27219 23628 0 26854 27221
subst 27218 2 1 12188 27222
mulS 1 0
law 27224
subst 27215 27216 1 27223 27225
gen 27226
mp 54 27214 27227
intro 27228
* 0 208
= 27230 0
imp 49 27231
all 27232
* 0 0
= 27234 0
ind 49
mul0 0
law 27237
mp 27235 27236 27238
= 4911 1
+ 48 0
+ 12190 0
= 27242 1
add0 48
law 27244
subst 27243 48 0 2876 27245
mulS 0 1
law 27247
subst 27240 27241 0 27246 27248
intro 27249
gen 27250
mp 27233 27239 27251
mp 50 27229 27252
intro 27253
= 128 25
imp 27255 23945
= 143 8
imp 27257 7958
all 27258
spec 40 17 2876
spec 27259 5 27260
spec 27256 1 27261
= 150 1
= 13595 1
spec 14 5 5447
subst 27264 13 8 27265 2876
subst 27263 42 8 27266 13630
mp 36 27262 27267
intro 27268
gen 27269
gen 27270
gen 27271
mp 47 27254 27272
intro 27273
+ 17 208
= 27275 25861
imp 27276 37
imp 38 27277
all 27278
= 4931 5451
imp 27280 119
ind 38
subst 26819 5451 1 5455 2876
subst 1692 4931 1 27283 26106
intro 27284
mp 27281 27282 27285
= 26142 9
inj 25 8
law 27288
+ 127 6
= 27290 1
subst 27291 25861 9 25879 2876
= 1 27290
addS 17 1
law 27294
refl 27275
law 27296
subst 27293 27275 26142 27295 27297
subst 26145 27275 9 27292 27298
mp 27287 27289 27299
mp 36 2876 27300
intro 27301
intro 27302
gen 27303
mp 27279 27286 27304
gen 27305
gen 27306
mp 41 27274 27307
intro 27308
+ 127 18
= 27310 1
+ 14066 5
= 27312 1
+ 14034 1
+ 14152 1
= 27315 19381
spec 18638 17 18639
spec 27316 1 27317
= 27312 13
spec 4224 5 4225
refl 19
law 27321
subst 27319 18 14034 27320 27322
subst 27313 27314 31 27318 27323
= 1 27312
+ 14066 1
= 27326 19380
spec 15541 5 15542
spec 27327 1 27328
subst 27325 19 20 27329 27322
subst 27311 19 31 27324 27330
gen 27331
gen 27332
gen 27333
mp 35 27309 27334
intro 27335
+ 17 13
+ 150 17
= 1 27338
spec 15541 1 15542
spec 18637 5 27340
refl 26
law 27342
subst 27339 26 27337 27341 27343
= 27310 128
refl 20
law 27346
subst 27345 8 13 14056 27347
subst 27311 27337 26 27344 27348
subst 27313 20 26 27349 27329
gen 27350
gen 27351
gen 27352
mp 30 27336 27353
intro 27354
+ 18 208
+ 17 25861
= 27356 27357
imp 21 27358
all 27359
+ 8 0
+ 5 5451
= 27361 27362
ind 21
+ 18 0
= 27365 1
= 18 25
= 1 4931
refl 5451
law 27369
subst 27368 5451 1 5455 27370
refl 8
law 27372
subst 27367 1 5451 27371 27373
add0 8
law 27375
subst 27366 8 27362 27374 27376
mp 27363 27364 27377
+ 14066 6
= 27379 1
s 19
s 27312
= 27382 1
s 20
s 27310
= 27385 1
+ 17 9
+ 127 25874
= 27388 128
refl 27387
law 27390
subst 27389 9 25861 25882 27391
= 1 27388
addS 17 8
law 27394
subst 27393 27387 27384 27395 27391
subst 27386 27387 27357 27392 27396
= 27382 208
refl 27381
law 27399
subst 27398 19 20 2876 27400
subst 27383 27384 27357 27397 27401
addS 18 1
law 27403
subst 27380 27381 27357 27402 27404
intro 27405
gen 27406
mp 27360 27378 27407
gen 27408
gen 27409
mp 24 27355 27410
intro 27411
= 25861 21112
imp 14 27413
all 27414
= 5451 2
ind 14
= 1 14092
refl 2
law 27419
subst 27418 2 1 12188 27420
subst 26817 1 2 27421 5455
mp 27416 27417 27422
s 13
= 1 21115
spec 11 1 2876
spec 10 5 27426
subst 27425 21112 27424 27427 21145
= 25874 208
refl 9
law 27430
subst 27429 8 13 2876 27431
subst 25875 27424 21112 27428 27432
subst 26102 9 21112 27433 25879
intro 27434
gen 27435
mp 27415 27423 27436
gen 27437
mp 16 27412 27438
intro 27439
+ 6 208
s 25861
= 27441 27442
imp 10 27443
all 27444
+ 208 0
= 27446 5452
ind 10
+ 6 0
= 27449 1
subst 26047 1 5451 27371 26066
add0 208
law 27452
subst 27450 208 5452 27451 27453
mp 27447 27448 27454
+ 183 6
= 27456 1
s 7
s 21118
= 27459 1
s 9
s 25874
= 27462 208
refl 27461
law 27464
subst 27463 9 25861 25882 27465
= 27459 208
refl 27458
law 27468
subst 27467 7 9 2876 27469
subst 27460 27461 27442 27466 27470
addS 6 1
law 27472
subst 27457 27458 27442 27471 27473
intro 27474
gen 27475
mp 27445 27455 27476
gen 27477
mp 12 27440 27478
intro 27479
+ 0 208
= 27481 208
imp 3 27482
all 27483
+ 0 0
= 27485 0
ind 3
add0 0
law 27488
mp 27486 27487 27489
+ 0 6
= 27491 1
s 2
s 14092
= 27494 208
refl 27493
law 27496
subst 27495 2 1 2876 27497
addS 0 1
law 27499
subst 27492 27493 208 27498 27500
intro 27501
gen 27502
mp 27484 27490 27503
mp 4 27480 27504"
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
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 3
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 3 result18
    (link Peanis.Theory.pa target part18.rest 4 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n1 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n0)))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n1 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n0))))))))) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ ((∃ n5 : Nat, ((n1 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n4 = n0)))))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ ((∃ n5 : Nat, ((n1 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n4 = n0))))))))) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))))))) :=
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
