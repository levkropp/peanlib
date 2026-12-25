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
z
s 1
= 0 2
v n3
= 4 2
imp 3 5
bot
imp 3 7
s 2
v n0
+ 9 10
= 11 0
imp 12 7
all 13
imp 14 7
* 0 10
v n5
= 16 17
imp 18 7
all 19
imp 20 7
v n1
= 11 22
imp 23 7
all 24
imp 25 7
s 22
+ 27 10
= 28 17
imp 29 7
all 30
imp 31 7
* 22 10
v n6
= 33 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 32 39
imp 26 40
all 41
imp 42 7
imp 21 43
imp 44 7
imp 45 7
imp 15 46
imp 47 7
imp 8 48
imp 49 7
imp 6 50
imp 51 7
v n2
= 53 2
imp 3 54
= 11 4
imp 56 7
all 57
imp 58 7
* 4 10
= 60 17
imp 61 7
all 62
imp 63 7
= 28 0
imp 65 7
all 66
imp 67 7
imp 68 39
imp 26 69
all 70
imp 71 7
imp 64 72
imp 73 7
imp 74 7
imp 59 75
imp 76 7
imp 8 77
imp 78 7
imp 55 79
imp 80 7
= 33 0
imp 82 7
all 83
imp 84 7
= 10 2
imp 86 7
= 10 4
imp 87 88
imp 85 89
all 90
imp 91 7
imp 59 92
imp 93 7
+ 0 10
= 95 2
imp 96 7
all 97
imp 98 7
= 53 1
imp 99 100
= 17 1
imp 102 100
* 2 22
s 104
= 11 105
imp 106 7
all 107
imp 108 7
* 10 105
+ 110 2
= 53 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
s 53
+ 119 10
v n8
= 120 121
imp 122 7
all 123
imp 124 7
* 119 4
s 126
= 28 127
imp 128 7
all 129
imp 130 7
* 10 127
+ 132 22
= 0 133
imp 134 7
all 135
imp 136 7
imp 137 7
imp 131 138
imp 139 7
v n9
* 22 141
s 142
+ 143 10
s 119
* 145 4
s 146
= 144 147
imp 148 7
all 149
imp 150 7
* 10 147
+ 152 142
= 0 153
imp 154 7
all 155
imp 156 7
imp 157 7
imp 151 158
imp 159 7
imp 140 160
imp 125 161
all 162
all 163
s 4
+ 165 10
s 34
* 167 22
s 168
= 166 169
imp 170 7
all 171
imp 172 7
* 10 169
+ 174 4
= 53 175
imp 176 7
all 177
imp 178 7
imp 179 7
imp 173 180
imp 181 7
imp 182 7
imp 164 183
imp 184 7
imp 185 7
imp 118 186
imp 187 7
imp 188 7
all 189
imp 190 7
imp 191 7
all 192
imp 193 7
* 10 22
= 195 34
imp 196 7
imp 194 197
imp 198 7
imp 199 7
all 200
imp 201 7
imp 102 7
= 16 22
imp 204 7
all 205
imp 206 7
imp 207 7
imp 203 208
imp 15 209
imp 210 7
imp 202 211
imp 212 7
imp 213 7
imp 103 214
imp 215 7
imp 216 7
imp 101 217
imp 218 7
imp 219 7
all 220
imp 221 7
imp 94 222
imp 94 7
= 22 1
imp 224 225
imp 226 7
imp 223 227
imp 228 7
= 120 34
imp 230 7
all 231
imp 232 7
* 22 121
s 234
+ 235 10
= 236 147
imp 237 7
all 238
imp 239 7
+ 152 234
= 0 241
imp 242 7
all 243
imp 244 7
imp 245 7
imp 240 246
imp 247 7
imp 140 248
imp 233 249
all 250
all 251
s 0
* 253 22
s 254
= 166 255
imp 256 7
all 257
imp 258 7
* 10 255
+ 260 4
= 53 261
imp 262 7
all 263
imp 264 7
imp 265 7
imp 259 266
imp 267 7
imp 268 7
imp 252 269
imp 270 7
imp 271 7
imp 118 272
imp 273 7
imp 274 7
all 275
imp 276 7
imp 277 7
all 278
imp 279 7
= 10 0
imp 280 281
imp 229 282
imp 81 283
imp 52 284
all 285
all 286
all 287
all 288
+ 22 10
= 290 53
imp 291 7
all 292
imp 293 7
= 290 4
imp 295 7
all 296
imp 297 7
= 11 53
imp 299 7
all 300
imp 301 7
= 33 4
imp 303 7
all 304
imp 305 7
= 10 53
imp 87 307
imp 306 308
all 309
imp 310 7
imp 302 311
imp 312 7
+ 2 10
= 314 22
imp 315 7
all 316
imp 317 7
= 120 17
imp 319 7
all 320
imp 321 7
* 22 34
s 323
+ 324 10
= 325 147
imp 326 7
all 327
imp 328 7
+ 152 323
= 0 330
imp 331 7
all 332
imp 333 7
imp 334 7
imp 329 335
imp 336 7
imp 140 337
imp 322 338
all 339
all 340
s 17
+ 342 10
* 165 22
s 344
= 343 345
imp 346 7
all 347
imp 348 7
* 10 345
+ 350 17
= 53 351
imp 352 7
all 353
imp 354 7
imp 355 7
imp 349 356
imp 357 7
imp 358 7
imp 341 359
imp 360 7
imp 361 7
imp 118 362
imp 363 7
imp 364 7
all 365
imp 366 7
imp 367 7
all 368
imp 369 7
imp 370 7
imp 318 371
imp 372 7
imp 373 7
imp 313 374
imp 375 7
imp 376 7
imp 298 377
imp 378 7
imp 379 7
all 380
imp 381 7
imp 382 7
imp 294 383
imp 384 7
imp 385 7
all 386
imp 387 7
imp 87 388
imp 289 389
all 390"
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
imp 178 113
all 221
all 222
= 7 17
imp 224 89
all 225
imp 226 89
imp 205 227
all 228
all 229
imp 191 89
imp 231 209
all 232
all 233
s 51
+ 235 1
= 236 5
imp 237 89
all 238
imp 239 89
= 59 17
imp 241 89
all 242
imp 243 89
= 59 117
imp 245 89
all 246
imp 247 89
imp 248 89
imp 227 249
imp 240 250
all 251
imp 252 89
imp 244 253
imp 254 89
imp 255 89
imp 240 256
imp 257 89
imp 258 89
all 259
imp 260 89
imp 261 89
all 252
imp 262 263
all 264
= 59 132
imp 266 89
all 267
imp 268 89
imp 269 89
imp 227 270
imp 240 271
all 272
imp 273 89
imp 248 274
imp 275 89
imp 276 89
imp 240 277
imp 278 89
imp 279 89
all 280
imp 281 89
imp 244 282
imp 240 283
all 284
all 285
= 5 51
= 1 51
imp 287 288
imp 287 89
imp 290 258
imp 291 89
imp 289 292
imp 293 89
imp 294 89
all 295
imp 296 89
all 297
* 51 5
s 299
= 236 300
imp 301 89
all 302
imp 303 89
* 1 300
+ 305 51
= 17 306
imp 307 89
all 308
imp 309 89
imp 310 89
imp 304 311
imp 312 89
= 174 0
imp 314 89
all 315
imp 316 89
* 173 117
s 318
= 7 319
imp 320 89
all 321
imp 322 89
* 1 319
+ 324 5
= 132 325
imp 326 89
all 327
imp 328 89
imp 329 89
imp 323 330
imp 331 89
v n5
* 5 333
s 334
+ 335 1
s 173
* 337 117
s 338
= 336 339
imp 340 89
all 341
imp 342 89
* 1 339
+ 344 334
= 132 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 343 350
imp 351 89
imp 332 352
imp 317 353
all 354
all 355
imp 313 89
imp 356 357
imp 358 89
imp 359 89
imp 313 360
imp 361 89
imp 362 89
all 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
s 132
+ 370 1
= 371 117
imp 372 89
all 373
imp 374 89
+ 51 1
= 376 17
imp 377 89
all 378
imp 379 89
s 151
+ 381 1
= 382 153
imp 383 89
all 384
imp 385 89
imp 113 386
imp 380 387
imp 375 388
all 389
all 390
all 391
all 392
= 376 6
imp 394 89
all 395
imp 396 89
all 397
= 376 5
imp 399 89
all 400
imp 401 89
= 376 69
imp 403 89
all 404
imp 405 89
imp 402 406
imp 380 407
all 408
all 409
* 117 1
= 411 17
imp 412 89
all 413
imp 414 89
= 411 69
imp 416 89
all 417
imp 418 89
imp 415 419
all 420
all 421
all 422
= 25 69
imp 424 89
all 425
imp 426 89
imp 402 427
all 428
all 429
= 8 117
imp 431 89
all 432
imp 433 89
imp 434 244
imp 402 435
all 436
imp 126 89
imp 437 438
imp 439 89
imp 440 89
imp 402 441
imp 442 89
imp 443 89
all 444
imp 445 89
all 446
all 447
s 117
= 7 449
imp 450 89
all 451
imp 452 89
* 449 1
+ 454 5
= 455 17
imp 456 89
all 457
imp 458 89
imp 459 89
imp 453 460
imp 461 89
imp 462 89
all 463
imp 464 89
all 465
all 466
* 319 1
+ 468 5
= 469 132
imp 470 89
all 471
imp 472 89
imp 473 89
imp 323 474
imp 475 89
imp 476 332
all 477
all 478
all 479
all 480
imp 332 89
all 482
imp 483 89
all 484
all 485
all 486
imp 402 202
all 488
* 5 5
* 5 490
s 491
= 58 492
imp 493 89
all 494
imp 495 89
imp 402 496
all 497
* 117 17
* 499 59
* 153 70
= 500 501
all 502
all 503
all 504
all 505
= 376 132
imp 507 89
all 508
imp 509 89
= 8 132
imp 511 89
all 512
imp 513 89
= 59 333
imp 515 89
all 516
imp 517 89
imp 514 518
imp 402 519
all 520
= 25 117
imp 522 89
all 523
imp 524 89
* 173 333
s 526
* 527 5
* 449 333
s 529
* 530 1
s 531
= 528 532
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 227 539
imp 525 540
imp 521 541
imp 510 542
all 543
all 544
all 545
all 546
s 70
* 5 548
+ 549 1
* 17 550
s 551
s 69
* 553 548
= 552 554
all 555
all 556
all 557
imp 209 248
imp 402 559
all 560
= 7 117
imp 562 89
all 563
imp 564 89
* 6 132
s 566
* 567 1
* 449 132
s 569
* 570 17
s 571
= 568 572
imp 573 89
all 574
imp 575 89
imp 565 576
all 577
imp 578 89
all 579
imp 580 89
imp 561 581
imp 380 582
all 583
all 584
s 454
+ 499 5
* 586 587
+ 17 588
* 1 587
+ 590 17
* 591 449
+ 592 5
= 589 593
all 594
all 595
all 596
all 597
= 174 570
imp 599 89
all 600
imp 601 89
* 1 570
+ 603 17
= 333 604
imp 605 89
all 606
imp 607 89
imp 608 89
imp 602 609
imp 610 89
* 570 1
= 612 5
imp 613 89
all 614
imp 615 89
+ 333 5
= 617 604
imp 618 89
all 619
imp 620 89
imp 621 89
imp 602 622
imp 623 89
imp 616 624
imp 611 625
all 626
all 627
all 628
all 629
all 630
= 376 117
imp 632 89
all 633
imp 634 89
imp 434 269
imp 402 636
all 637
= 5 604
imp 639 89
all 640
imp 641 89
imp 642 89
imp 602 643
imp 644 89
= 174 333
imp 646 89
all 647
imp 648 89
v n6
* 173 650
s 651
= 7 652
imp 653 89
all 654
imp 655 89
v n7
* 1 652
+ 658 5
= 657 659
imp 660 89
all 661
imp 662 89
imp 663 89
imp 656 664
imp 665 89
= 117 659
imp 667 89
all 668
imp 669 89
imp 670 89
imp 656 671
imp 672 89
imp 666 673
imp 649 674
all 675
all 676
imp 677 89
imp 645 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 434 683
imp 638 684
imp 635 685
all 686
all 687
all 688
all 689
imp 332 514
all 691
all 692
all 693
all 694
s 333
= 371 696
imp 697 89
all 698
imp 699 89
* 370 5
+ 701 117
= 702 333
* 370 1
+ 704 17
= 705 333
imp 706 209
imp 703 707
imp 700 708
all 709
all 710
all 711
all 712
all 713
all 714
= 174 449
imp 716 89
all 717
imp 718 89
+ 454 17
= 720 132
imp 721 89
all 722
imp 723 89
imp 724 89
imp 719 725
imp 726 89
= 455 132
imp 728 89
all 729
imp 730 89
imp 731 89
imp 453 732
imp 733 89
imp 734 109
imp 727 735
all 736
all 737
all 738
all 739
imp 332 476
all 741
all 742
all 743
all 744
= 7 570
imp 746 89
all 747
imp 748 89
+ 603 5
= 333 750
imp 751 89
all 752
imp 753 89
imp 754 89
imp 749 755
imp 756 89
imp 757 109
imp 611 758
all 759
all 760
all 761
all 762
all 763
= 133 5
imp 765 89
all 766
imp 767 89
* 173 132
s 769
= 7 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 5
= 117 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
imp 666 783
imp 649 784
all 785
all 786
imp 787 89
all 788
imp 789 89
imp 768 790
imp 437 791
imp 402 792
all 793
all 794
all 795
all 796
+ 449 1
s 701
= 798 799
imp 800 89
all 801
imp 802 89
* 1 799
+ 804 117
= 17 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 803 810
imp 811 89
= 174 650
imp 813 89
all 814
imp 815 89
* 173 657
s 817
= 7 818
imp 819 89
all 820
imp 821 89
v n8
* 1 818
+ 824 5
= 823 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 822 830
imp 831 89
imp 832 332
imp 816 833
all 834
all 835
imp 836 89
imp 812 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
all 845
all 846
all 847
all 848
* 173 823
s 850
= 7 851
imp 852 89
all 853
imp 854 89
v n9
* 1 851
+ 857 5
= 856 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 855 863
imp 864 89
imp 865 666
imp 649 866
all 867
all 868
= 174 117
imp 870 89
all 871
imp 872 89
= 333 776
imp 874 89
all 875
imp 876 89
imp 877 89
imp 774 878
imp 879 89
imp 880 666
imp 873 881
imp 869 882
all 883
all 884
all 885
all 886
all 887
all 888
all 889
* 5 657
s 891
+ 892 1
= 893 339
imp 894 89
all 895
imp 896 89
+ 344 891
= 132 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 332 905
imp 816 906
all 907
all 908
imp 812 89
imp 909 910
imp 911 89
imp 912 89
imp 313 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
s 650
= 174 922
imp 923 89
all 924
imp 925 89
imp 926 906
all 927
all 928
* 117 333
s 930
+ 931 1
s 370
* 933 5
s 934
= 932 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 930
= 17 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 89
imp 929 949
imp 950 89
imp 951 89
imp 313 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 921 960
all 961
all 962
all 963
= 133 51
imp 965 89
all 966
imp 967 89
= 5 0
imp 968 969
= 17 0
imp 971 969
= 174 657
imp 973 89
all 974
imp 975 89
* 5 856
s 977
+ 978 1
= 979 339
imp 980 89
all 981
imp 982 89
+ 344 977
= 132 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
imp 332 991
imp 976 992
all 993
all 994
* 696 5
s 996
= 798 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 117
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
imp 313 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
= 64 117
imp 1023 89
imp 1022 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
= 236 132
imp 1030 89
all 1031
imp 1032 89
imp 971 89
* 132 1
= 1035 5
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1034 1040
imp 1033 1041
imp 1042 89
imp 1029 1043
imp 1044 89
imp 1045 89
imp 972 1046
imp 1047 89
imp 1048 89
imp 970 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
all 1057
all 1058
= 236 17
imp 1060 89
all 1061
imp 1062 89
imp 288 89
= 1 17
imp 1064 1065
imp 248 1066
all 1067
imp 1068 89
imp 1063 1069
imp 1070 89
= 118 51
imp 1072 89
all 1073
imp 1074 89
imp 1075 969
= 117 0
imp 1077 969
* 5 823
s 1079
+ 1080 1
= 1081 339
imp 1082 89
all 1083
imp 1084 89
+ 344 1079
= 132 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 332 1093
imp 976 1094
all 1095
all 1096
imp 1097 1011
imp 1098 89
imp 1099 89
imp 313 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
= 64 132
imp 1109 89
imp 1108 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
= 236 117
imp 1116 89
all 1117
imp 1118 89
imp 1077 89
= 411 5
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1120 1125
imp 1119 1126
imp 1127 89
imp 1115 1128
imp 1129 89
imp 1130 89
imp 1078 1131
imp 1132 89
imp 1133 89
imp 1076 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1071 1139
imp 1071 89
imp 1141 196
imp 1142 89
imp 1140 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
all 1148
all 1149
imp 921 89
all 1151
imp 1152 89
all 1153
all 1154
= 798 935
imp 1156 89
all 1157
imp 1158 89
+ 940 117
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1159 1165
imp 1166 89
imp 1167 89
imp 929 1168
imp 1169 89
imp 1170 89
imp 313 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
* 1 117
= 5 1180
imp 1181 89
imp 1108 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1179 1187
all 1188
all 1189
all 1190
* 5 650
s 1192
+ 1193 1
= 1194 339
imp 1195 89
all 1196
imp 1197 89
+ 344 1192
= 132 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1198 1204
imp 1205 89
imp 332 1206
imp 317 1207
all 1208
all 1209
= 798 300
imp 1211 89
all 1212
imp 1213 89
+ 305 117
= 17 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1214 1220
imp 1221 89
imp 1222 89
imp 1210 1223
imp 1224 89
imp 1225 89
imp 313 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 288
all 1235
all 1236
= 371 997
imp 1238 89
all 1239
imp 1240 89
+ 1002 132
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 1249 89
imp 1097 1250
imp 1251 89
imp 1252 89
imp 313 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1108 109
imp 1261 1262
all 1263
all 1264
all 1265
all 1266
= 174 51
imp 1268 89
all 1269
imp 1270 89
imp 1271 353
all 1272
all 1273
* 235 5
s 1275
= 798 1276
imp 1277 89
all 1278
imp 1279 89
* 1 1276
+ 1281 117
= 17 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1280 1287
imp 1288 89
imp 1289 89
imp 1274 1290
imp 1291 89
imp 1292 89
imp 313 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
all 1301
+ 499 1
= 1303 5
imp 1304 89
all 1305
imp 1306 89
imp 921 1307
all 1308
all 1309
imp 1064 1310
all 1311
= 1 117
imp 1064 1313
imp 269 1314
all 1315
imp 1316 89
imp 1119 1317
imp 1318 89
imp 649 1207
all 1320
all 1321
+ 696 1
* 449 5
s 1324
= 1323 1325
imp 1326 89
all 1327
imp 1328 89
* 1 1325
+ 1330 333
= 17 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 1329 1336
imp 1337 89
imp 1338 89
imp 1322 1339
imp 1340 89
imp 1341 89
imp 313 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 402 1351
imp 1352 89
imp 1353 89
imp 1071 1354
imp 1355 89
imp 1356 89
imp 434 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 209 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 921 1368
imp 380 1369
imp 1319 1370
all 1371
all 1372
all 1373
= 70 5
imp 1375 89
all 1376
imp 1377 89
= 1 5
imp 1064 1379
imp 244 1380
all 1381
imp 1382 89
imp 240 1383
imp 1384 89
imp 1385 89
imp 192 1386
imp 290 1387
imp 1378 1388
all 1389
all 1390
imp 191 1386
imp 1063 1392
imp 1378 1393
all 1394
all 1395
imp 1379 89
imp 1397 89
imp 1064 1398
imp 1399 89
imp 1400 89
imp 244 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1386 1406
imp 240 1407
all 1408
= 48 5
imp 1410 89
all 1411
imp 1412 89
imp 1413 196
all 1414
imp 969 89
imp 197 1416
imp 1378 1417
all 1418
all 1419
imp 197 113
imp 1378 1421
all 1422
all 1423
imp 227 89
imp 240 1425
imp 1426 89
imp 1427 89
imp 244 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1386 1433
imp 240 1434
all 1435
imp 244 89
imp 227 1437
imp 240 1438
all 1439
imp 1440 89
imp 240 1441
imp 1442 89
imp 1385 1443
imp 1443 1385
imp 1445 89
imp 1444 1446
imp 1447 89
all 1448
imp 1378 1124
imp 415 1450
all 1451
all 1452
all 1453
imp 258 1385
all 1455
all 1456
imp 294 1385
all 1458
imp 1064 1459
all 1460
= 17 51
imp 1462 89
imp 1462 287
= 70 117
imp 1465 89
all 1466
imp 1467 89
imp 565 270
imp 240 1469
all 1470
imp 1471 89
imp 1468 1472
imp 1473 89
imp 1474 89
imp 1063 1475
imp 1476 89
imp 1463 1477
imp 1478 89
imp 1464 1479
imp 1480 89
= 8 333
imp 1482 89
all 1483
imp 1484 89
s 657
+ 1486 1
= 1487 1325
imp 1488 89
all 1489
imp 1490 89
+ 1330 657
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 1322 1500
imp 1501 89
imp 1502 89
imp 313 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 402 1512
imp 1513 89
imp 1514 89
imp 1071 1515
imp 1516 89
imp 1517 89
imp 1485 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 514 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1350 1529
imp 1481 1530
imp 1463 1531
all 1532
all 1533
all 1534
hyp
spec 297 1 1536
+ 922 1
= 1538 1325
imp 1539 89
all 1540
imp 1541 89
+ 1330 650
= 17 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1542 1548
imp 1549 89
imp 1550 89
imp 1322 1551
imp 1552 89
imp 1553 89
imp 313 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 402 1563
imp 1564 89
imp 1565 89
imp 1071 1566
imp 1567 89
imp 1568 89
imp 514 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 434 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
= 132 0
imp 1581 969
= 64 333
imp 1583 89
imp 1108 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1581 89
imp 1590 1125
imp 1119 1591
imp 1592 89
imp 1589 1593
imp 1594 89
imp 1595 89
imp 1582 1596
imp 1597 89
imp 1598 89
imp 1076 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1071 1604
imp 1605 1143
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
spec 1149 5 1536
spec 1610 1 1611
imp 816 1094
all 1613
all 1614
imp 1615 910
imp 1616 89
imp 1617 89
imp 313 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
spec 1154 5 1536
spec 1629 1 1630
= 8 650
imp 1632 89
all 1633
imp 1634 89
s 823
+ 1636 1
= 1637 1325
imp 1638 89
all 1639
imp 1640 89
+ 1330 823
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1641 1647
imp 1648 89
imp 1649 89
imp 1322 1650
imp 1651 89
imp 1652 89
imp 313 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 402 1662
imp 1663 89
imp 1664 89
imp 1071 1665
imp 1666 89
imp 1667 89
imp 1635 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1485 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
= 1538 799
imp 1680 89
all 1681
imp 1682 89
+ 804 650
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
imp 1691 89
imp 909 1692
imp 1693 89
imp 1694 89
imp 313 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
= 117 51
imp 1704 1462
imp 1704 89
= 411 132
imp 1707 89
all 1708
imp 1709 89
= 7 132
imp 1711 89
all 1712
imp 1713 89
imp 518 89
imp 1714 1715
imp 240 1716
all 1717
imp 1718 89
imp 1710 1719
imp 1720 89
imp 1721 89
imp 1119 1722
imp 1723 89
imp 1706 1724
imp 1725 89
imp 1705 1726
imp 1727 89
= 132 51
imp 1729 89
imp 1729 1704
= 1035 333
imp 1732 89
all 1733
imp 1734 89
= 7 333
imp 1736 89
all 1737
imp 1738 89
= 59 650
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1739 1744
imp 240 1745
all 1746
imp 1747 89
imp 1735 1748
imp 1749 89
imp 1750 89
imp 1033 1751
imp 1752 89
imp 1730 1753
imp 1754 89
imp 1731 1755
imp 1756 89
imp 649 1094
all 1758
all 1759
imp 1760 1500
imp 1761 89
imp 1762 89
imp 313 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
= 8 657
imp 1772 89
all 1773
imp 1774 89
s 856
+ 1776 1
= 1777 1325
imp 1778 89
all 1779
imp 1780 89
+ 1330 856
= 17 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
imp 1789 89
imp 1322 1790
imp 1791 89
imp 1792 89
imp 313 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 402 1802
imp 1803 89
imp 1804 89
imp 1071 1805
imp 1806 89
imp 1807 89
imp 1775 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1635 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1771 1819
imp 1757 1820
imp 1730 1821
= 333 51
imp 1823 89
imp 1823 287
= 70 650
imp 1826 89
all 1827
imp 1828 89
= 59 657
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 565 1834
imp 240 1835
all 1836
imp 1837 89
imp 1829 1838
imp 1839 89
imp 1840 89
imp 1063 1841
imp 1842 89
imp 1824 1843
imp 1844 89
imp 1825 1845
imp 1846 89
= 8 823
imp 1848 89
all 1849
imp 1850 89
v n10
s 1852
+ 1853 1
= 1854 1325
imp 1855 89
all 1856
imp 1857 89
+ 1330 1852
= 17 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1858 1864
imp 1865 89
imp 1866 89
imp 1322 1867
imp 1868 89
imp 1869 89
imp 313 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 402 1879
imp 1880 89
imp 1881 89
imp 1071 1882
imp 1883 89
imp 1884 89
imp 1851 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1775 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1661 1896
imp 1847 1897
imp 1824 1898
all 1899
spec 1534 117 1536
spec 1900 17 1901
spec 1822 5 1902
mp 1706 1903 1536
mp 1728 1904 1536
imp 968 971
imp 1581 971
= 174 823
imp 1908 89
all 1909
imp 1910 89
imp 1911 992
all 1912
all 1913
* 922 5
s 1915
= 798 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 117
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
imp 1929 89
imp 1914 1930
imp 1931 89
imp 1932 89
imp 313 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 1584
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1590 1040
imp 1033 1947
imp 1948 89
imp 1946 1949
imp 1950 89
imp 1951 89
imp 1907 1952
imp 1953 89
imp 1954 89
imp 1906 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1319 1960
imp 1319 89
imp 1962 969
imp 1963 89
imp 1961 1964
imp 1965 89
= 1 132
imp 1064 1967
imp 518 1968
all 1969
imp 1970 89
imp 1033 1971
imp 1972 89
+ 333 1
= 1974 51
imp 1975 89
all 1976
imp 1977 89
imp 1978 1077
= 333 0
imp 1980 1077
= 174 856
imp 1982 89
all 1983
imp 1984 89
* 5 1852
s 1986
+ 1987 1
= 1988 339
imp 1989 89
all 1990
imp 1991 89
+ 344 1986
= 132 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 332 2000
imp 1985 2001
all 2002
all 2003
* 1486 5
s 2005
= 798 2006
imp 2007 89
all 2008
imp 2009 89
* 1 2006
+ 2011 117
= 17 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
imp 2019 89
imp 2004 2020
imp 2021 89
imp 2022 89
imp 313 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
= 64 650
imp 2032 89
imp 2031 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
= 236 333
imp 2039 89
all 2040
imp 2041 89
imp 1980 89
* 333 1
= 2044 5
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2042 2050
imp 2051 89
imp 2038 2052
imp 2053 89
imp 2054 89
imp 1981 2055
imp 2056 89
imp 2057 89
imp 1979 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1973 2063
imp 1973 89
imp 2065 971
imp 2066 89
imp 2064 2067
imp 2068 89
imp 1108 1967
imp 2069 2070
imp 1757 2071
imp 1757 2072
imp 1823 1729
= 2044 650
imp 2075 89
all 2076
imp 2077 89
= 7 650
imp 2079 89
all 2080
imp 2081 89
imp 2082 1834
imp 240 2083
all 2084
imp 2085 89
imp 2078 2086
imp 2087 89
imp 2088 89
imp 2042 2089
imp 2090 89
imp 1824 2091
imp 2092 89
imp 2074 2093
imp 2094 89
= 1 333
imp 1064 2096
imp 1743 2097
all 2098
imp 2099 89
imp 2042 2100
imp 2101 89
+ 650 1
= 2103 51
imp 2104 89
all 2105
imp 2106 89
imp 2107 971
= 650 0
imp 2109 971
v n11
* 5 2111
s 2112
+ 2113 1
= 2114 339
imp 2115 89
all 2116
imp 2117 89
+ 344 2112
= 132 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2118 2124
imp 2125 89
imp 332 2126
imp 1911 2127
all 2128
all 2129
imp 2130 1930
imp 2131 89
imp 2132 89
imp 313 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
= 64 657
imp 2142 89
imp 2141 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
= 236 650
imp 2149 89
all 2150
imp 2151 89
imp 2109 89
* 650 1
= 2154 5
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2152 2160
imp 2161 89
imp 2148 2162
imp 2163 89
imp 2164 89
imp 2110 2165
imp 2166 89
imp 2167 89
imp 2108 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2102 2173
imp 2102 89
imp 2175 969
imp 2176 89
imp 2174 2177
imp 2178 89
imp 816 992
all 2180
all 2181
imp 2182 910
imp 2183 89
imp 2184 89
imp 313 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 2096
imp 2179 2194
imp 2095 2195
imp 2095 2196
all 2197
= 650 51
imp 2199 1823
imp 2199 89
= 2154 657
imp 2202 89
all 2203
imp 2204 89
= 7 657
imp 2206 89
all 2207
imp 2208 89
= 59 823
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2209 2214
imp 240 2215
all 2216
imp 2217 89
imp 2205 2218
imp 2219 89
imp 2220 89
imp 2152 2221
imp 2222 89
imp 2201 2223
imp 2224 89
imp 2200 2225
imp 2226 89
imp 2199 1462
= 411 657
imp 2229 89
all 2230
imp 2231 89
imp 1714 2214
imp 240 2233
all 2234
imp 2235 89
imp 2232 2236
imp 2237 89
imp 2238 89
imp 1119 2239
imp 2240 89
imp 2201 2241
imp 2242 89
imp 2228 2243
imp 2244 89
= 657 0
imp 2246 971
= 64 823
imp 2248 89
imp 1941 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2246 89
imp 2255 1040
imp 1033 2256
imp 2257 89
imp 2254 2258
imp 2259 89
imp 2260 89
imp 2247 2261
imp 2262 89
imp 2263 89
imp 1906 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 1319 2269
imp 2270 1964
imp 2271 89
imp 816 2001
all 2273
all 2274
imp 2275 910
imp 2276 89
imp 2277 89
imp 313 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
= 1 650
imp 2286 2287
imp 2272 2288
imp 2245 2289
imp 2227 2290
all 2291
all 2292
= 657 51
imp 2294 1704
imp 2294 89
= 1035 823
imp 2297 89
all 2298
imp 2299 89
= 59 856
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 1739 2305
imp 240 2306
all 2307
imp 2308 89
imp 2300 2309
imp 2310 89
imp 2311 89
imp 1033 2312
imp 2313 89
imp 2296 2314
imp 2315 89
imp 2295 2316
imp 2317 89
imp 2294 1462
= 411 823
imp 2320 89
all 2321
imp 2322 89
imp 1714 2305
imp 240 2324
all 2325
imp 2326 89
imp 2323 2327
imp 2328 89
imp 2329 89
imp 1119 2330
imp 2331 89
imp 2296 2332
imp 2333 89
imp 2319 2334
imp 2335 89
= 823 0
imp 2337 971
= 64 856
imp 2339 89
imp 1941 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2337 89
imp 2346 1040
imp 1033 2347
imp 2348 89
imp 2345 2349
imp 2350 89
imp 2351 89
imp 2338 2352
imp 2353 89
imp 2354 89
imp 1906 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 1319 2360
imp 2361 1964
imp 2362 89
= 1 657
imp 1626 2364
imp 2363 2365
imp 2336 2366
imp 2318 2367
all 2368
all 2369
all 2370
spec 2371 17 1536
spec 2293 17 2372
spec 2198 5 2373
spec 2073 1 2374
mp 1728 2375 1536
mp 1728 2376 1536
mp 1966 2377 1536
mp 921 2378 1536
subst 1108 1 117 2379 1536
mp 1703 1905 2380
mp 1679 1536 2381
intro 2382
gen 2383
mp 1152 1631 2384
intro 2385
dne 2386
mp 1529 1536 2387
intro 2388
gen 2389
mp 1147 1612 2390
intro 2391
dne 2392
mp 1580 1536 2393
intro 2394
gen 2395
mp 296 1537 2396
intro 2397
dne 2398
intro 2399
intro 2400
gen 2401
intro 2402
imp 1626 1368
imp 380 2404
imp 1973 2405
all 2406
spec 1373 5 1536
spec 2407 1 2408
spec 1371 17 2409
imp 1704 288
imp 227 1715
imp 240 2412
all 2413
imp 2414 89
imp 269 2415
imp 2416 89
imp 2417 89
imp 240 2418
imp 2419 89
imp 1706 2420
imp 2421 89
imp 2411 2422
imp 2423 89
imp 2424 1385
spec 1460 17 1536
mp 1463 2426 1536
spec 2425 5 2427
mp 1481 2428 1536
mp 1071 2410 2429
= 0 1
imp 2431 89
imp 2432 402
imp 102 2433
spec 215 0 1536
spec 2434 1 2435
spec 102 1 1536
mp 102 2436 2437
= 1323 300
imp 2439 89
all 2440
imp 2441 89
+ 305 333
= 17 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2442 2448
imp 2449 89
imp 2450 89
imp 1210 2451
imp 2452 89
imp 2453 89
imp 313 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 317 906
all 2463
all 2464
imp 2465 1223
imp 2466 89
imp 2467 89
imp 313 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 288
spec 1236 5 1536
spec 2477 17 2478
imp 649 906
all 2480
all 2481
imp 2482 1551
imp 2483 89
imp 2484 89
imp 313 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
subst 2493 1 0 1536 1536
mp 2462 2479 2494
mp 1462 1536 2495
intro 2496
refl 0
law 2498
subst 196 0 1 1536 2499
mp 196 2497 2500
intro 2501
mp 2432 2438 2502
mp 402 2430 2503
mp 1350 2504 1536
intro 2505
intro 2506
intro 2507
gen 2508
gen 2509
gen 2510
mp 1535 2403 2511
intro 2512
imp 279 1385
spec 1456 5 1536
spec 2514 1 2515
mp 291 1536 1536
intro 2517
intro 2518
mp 293 1536 2519
intro 2520
dne 2521
mp 290 2522 1536
mp 258 2516 2523
intro 2524
gen 2525
intro 2526
gen 2527
mp 1461 2513 2528
intro 2529
spec 1448 1 1536
mp 1445 1536 1536
intro 2532
intro 2533
mp 1447 2531 2534
intro 2535
dne 2536
mp 240 1536 1536
mp 1474 1536 1536
intro 2539
intro 2540
mp 1476 1536 2541
intro 2542
dne 2543
mp 1471 1536 1536
intro 2545
intro 2546
mp 1473 2544 2547
intro 2548
dne 2549
spec 1470 1 2550
mp 240 2551 1536
mp 227 2552 1536
imp 1124 1378
imp 1468 2554
spec 1453 1 1536
spec 1452 5 2556
spec 2555 17 2557
mp 244 2558 1536
mp 1468 2559 1536
mp 248 2553 2560
intro 2561
intro 2562
intro 2563
gen 2564
mp 1440 2538 2565
intro 2566
mp 1443 2537 2567
intro 2568
mp 252 1536 1536
intro 2570
intro 2571
mp 254 1536 2572
intro 2573
dne 2574
mp 252 2569 2575
intro 2576
mp 244 1536 1536
intro 2578
intro 2579
mp 254 1536 2580
intro 2581
dne 2582
mp 244 2577 2583
intro 2584
mp 255 1536 1536
intro 2586
intro 2587
mp 257 1536 2588
intro 2589
dne 2590
mp 255 2585 2591
intro 2592
intro 2538
intro 2594
mp 257 1536 2595
intro 2596
dne 2597
mp 240 2593 2598
intro 2599
mp 258 2600 1536
intro 2601
gen 2602
gen 2603
mp 1457 2530 2604
intro 2605
= 1035 17
imp 2607 89
all 2608
imp 2609 89
= 2044 117
imp 2611 89
all 2612
imp 2613 89
* 132 59
= 2615 17
spec 2612 59 1536
* 333 69
= 2618 1
* 132 5
* 2620 1
* 333 17
* 2622 5
= 2623 1
= 2623 64
refl 2621
law 2626
subst 2625 2620 117 1536 2627
subst 2624 411 17 1536 2628
= 1 2623
* 2622 1
* 333 70
= 2631 2632
* 650 5
* 2634 1
* 650 59
= 2635 2636
all 2637
spec 86 132 1536
spec 2638 5 2639
spec 2633 1 2640
subst 2630 2621 2615 2641 2627
subst 2619 2621 17 2629 2642
mp 2616 2617 2643
intro 2644
mp 2614 1536 2645
intro 2646
gen 2647
mp 414 1536 2648
intro 2649
dne 2650
mp 2610 1536 2651
intro 2652
gen 2653
mp 414 1536 2654
intro 2655
dne 2656
intro 2657
intro 2658
gen 2659
gen 2660
gen 2661
mp 1454 2606 2662
intro 2663
mp 1384 1536 2595
intro 2665
dne 2666
mp 240 1536 2667
spec 1395 1 1536
spec 1394 5 2669
mp 244 2670 1536
mp 240 2671 1536
mp 227 2672 1536
mp 1071 2673 1536
intro 2674
intro 2675
intro 2676
gen 2677
mp 1440 2668 2678
intro 2679
intro 2680
mp 1444 1536 2681
spec 1435 1 1536
mp 240 2683 1536
mp 1386 2684 1536
imp 565 249
imp 240 2686
spec 2687 1 1536
mp 240 2688 1536
mp 227 2689 1536
mp 244 2690 1536
intro 2691
mp 227 1536 1536
intro 2693
intro 2694
mp 1426 1536 2695
intro 2696
dne 2697
mp 227 2692 2698
intro 2699
mp 1426 1536 2595
intro 2701
dne 2702
mp 240 2700 2703
intro 2704
mp 1427 1536 1536
intro 2706
intro 2707
mp 1429 1536 2708
intro 2709
dne 2710
mp 1427 2705 2711
intro 2712
mp 1429 1536 2580
intro 2714
dne 2715
mp 244 2713 2716
intro 2717
mp 1430 2718 1536
mp 89 1536 2719
intro 2720
gen 2721
mp 1432 2685 2722
intro 2723
dne 2724
intro 2725
dne 2726
intro 2727
mp 1440 1536 1536
intro 2729
intro 2730
mp 1442 1536 2731
intro 2732
dne 2733
mp 1440 2728 2734
intro 2735
mp 1442 1536 2595
intro 2737
dne 2738
mp 240 2736 2739
intro 2740
mp 1443 2741 1536
intro 2742
mp 1445 2682 2743
intro 2744
gen 2745
mp 1449 2664 2746
intro 2747
spec 1408 1 1536
mp 240 2749 1536
mp 1386 2750 1536
imp 565 89
imp 240 2752
imp 2753 89
imp 2754 89
imp 248 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
spec 2758 1 1536
= 51 1
imp 2762 89
imp 2763 240
imp 402 2764
spec 215 51 1536
spec 2765 1 2766
spec 1419 1 1536
spec 1418 5 2768
mp 244 2769 1536
= 0 5
imp 402 2432
spec 194 0 1536
spec 2772 5 2773
= 376 235
imp 2775 89
all 2776
imp 2777 89
imp 240 402
imp 2778 2779
imp 113 402
imp 380 2781
all 2782
spec 130 51 1536
spec 2783 235 2784
spec 2780 5 2785
spec 107 51 1536
mp 2778 2786 2787
mp 1063 2788 1536
mp 380 2774 2789
refl 5
law 2791
subst 1065 5 0 1536 2792
mp 2771 2790 2793
intro 2794
mp 1416 2770 2795
mp 196 2796 2500
intro 2797
mp 2432 2438 2798
mp 402 2767 2799
refl 51
law 2801
subst 288 51 1 1536 2802
mp 288 1536 2803
intro 2804
mp 2763 2800 2805
mp 240 1536 2806
spec 215 1 1536
spec 214 5 2808
spec 1423 1 1536
spec 1422 5 2810
mp 244 2811 1536
mp 1416 2812 2795
mp 209 2809 2813
mp 1397 2814 1536
mp 227 2807 2815
intro 2816
mp 1427 2578 2817
intro 2818
mp 1430 2761 2819
intro 2820
intro 2821
mp 1397 1536 1536
intro 2823
intro 2824
mp 1399 1536 2825
intro 2826
dne 2827
mp 1397 2822 2828
intro 2829
mp 1064 1536 1536
intro 2831
intro 2832
mp 1399 1536 2833
intro 2834
dne 2835
mp 1064 2830 2836
intro 2837
mp 1400 1536 1536
intro 2839
intro 2840
mp 1402 1536 2841
intro 2842
dne 2843
mp 1400 2838 2844
intro 2845
mp 1402 1536 2580
intro 2847
dne 2848
mp 244 2846 2849
intro 2850
mp 1403 2851 1536
mp 2760 1536 2852
intro 2853
gen 2854
mp 1405 2751 2855
intro 2856
dne 2857
intro 2858
intro 2859
gen 2860
mp 1436 2748 2861
intro 2862
+ 153 1
= 2864 17
imp 2865 89
all 2866
imp 2867 89
= 118 153
imp 2869 89
all 2870
imp 2871 89
= 133 151
imp 2873 89
all 2874
imp 2875 89
= 152 5
imp 2877 89
all 2878
imp 2879 89
imp 2880 768
imp 2876 2881
= 1974 17
imp 2883 89
all 2884
imp 2885 89
= 1974 5
imp 2887 89
all 2888
imp 2889 89
imp 113 2890
imp 2886 2891
all 2892
spec 130 17 1536
spec 2893 70 2894
spec 2882 5 2895
= 133 2620
imp 2897 89
all 2898
imp 2899 89
imp 402 2900
spec 429 17 1536
spec 2901 1 2902
mp 196 1536 2500
intro 2904
mp 2432 2438 2905
mp 402 2903 2906
mp 2872 2896 2907
= 153 1
imp 2909 2880
spec 115 70 1536
spec 2910 5 2911
mp 1375 2912 1536
mp 2868 2908 2913
intro 2914
= 17 1
* 17 0
mul0 17
law 2918
= 153 411
refl 70
law 2921
subst 2920 1 0 1536 2922
subst 2909 2917 0 2919 2923
= 1 153
subst 2925 70 5 1536 2922
subst 2916 70 0 2924 2926
mp 969 1536 2927
intro 2928
mp 197 2915 2929
mp 122 1536 2930
intro 2931
gen 2932
mp 1377 1536 2933
intro 2934
dne 2935
intro 2936
intro 2937
gen 2938
gen 2939
mp 1424 2863 2940
intro 2941
spec 1414 1 1536
subst 244 5 0 1536 1536
mp 1413 2943 2944
mp 196 1536 2945
intro 2946
intro 2947
intro 2948
gen 2949
gen 2950
mp 1420 2942 2951
intro 2952
spec 49 1 1536
* 0 5
= 1 2955
refl 48
law 2957
subst 2956 48 5 1536 2958
subst 2916 48 0 2954 2959
mp 969 1536 2960
intro 2961
gen 2962
mp 1412 1536 2963
intro 2964
dne 2965
intro 2966
gen 2967
mp 1415 2953 2968
intro 2969
imp 1065 89
imp 2971 89
imp 1064 2972
imp 2973 89
imp 2974 89
imp 248 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
spec 2978 1 1536
mp 1397 2831 1536
intro 2982
mp 1400 2578 2983
intro 2984
mp 1403 2981 2985
intro 2986
mp 2980 1536 2987
intro 2988
dne 2989
intro 2990
intro 2991
gen 2992
mp 1382 2538 2993
intro 2994
mp 1385 1536 2995
intro 2996
dne 2997
intro 2998
intro 2999
gen 3000
mp 1409 2970 3001
intro 3002
imp 2916 89
imp 3004 1386
imp 1463 3005
imp 1124 3006
spec 1390 5 1536
spec 3007 1 3008
mp 1378 3009 1536
= 51 5
imp 240 2763
spec 194 51 1536
spec 3012 5 3013
mp 1063 3014 1536
subst 1065 5 51 1536 2792
mp 3011 3015 3016
intro 3017
mp 290 3010 3018
= 798 5
imp 3020 89
all 3021
imp 3022 89
imp 3023 3004
spec 194 5 1536
spec 3024 1 3025
mp 191 3026 1536
mp 192 3019 3027
intro 3028
intro 3029
intro 3030
gen 3031
gen 3032
mp 1396 3003 3033
intro 3034
mp 1382 1536 1536
intro 3036
intro 3037
mp 1384 1536 3038
intro 3039
dne 3040
spec 1381 5 3041
mp 1378 3042 1536
mp 290 3043 1536
mp 109 1536 3044
intro 3045
intro 3046
intro 3047
intro 3048
gen 3049
gen 3050
mp 1391 3035 3051
intro 3052
= 371 1325
imp 3054 89
all 3055
imp 3056 89
+ 1330 132
= 17 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 3065 89
imp 1760 3066
imp 3067 89
imp 3068 89
imp 313 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 402 3078
imp 3079 89
imp 3080 89
imp 1973 3081
imp 3082 89
imp 3083 89
imp 209 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 126 3090
imp 3091 89
spec 1366 17 1536
= 118 499
imp 3094 89
all 3095
imp 3096 89
* 132 117
= 133 3098
imp 3099 89
all 3100
imp 3101 89
+ 3098 1
= 3103 5
imp 3104 89
all 3105
imp 3106 89
imp 3107 768
imp 3102 3108
spec 2893 69 2894
spec 3109 1 3110
* 117 51
+ 3112 1
= 3113 499
imp 3114 89
all 3115
imp 3116 89
= 118 3112
imp 3118 89
all 3119
imp 3120 89
* 132 51
= 133 3122
imp 3123 89
all 3124
imp 3125 89
+ 3122 1
= 3127 5
imp 3128 89
all 3129
imp 3130 89
imp 3131 768
imp 3126 3132
* 17 51
spec 2893 3134 2894
spec 3133 69 3135
= 17 3134
= 117 1
imp 3138 768
spec 115 17 1536
spec 3139 3134 3140
= 1 3112
spec 53 17 1536
refl 3134
law 3144
subst 3142 3134 17 3143 3145
mp 3137 3141 3146
mp 3121 3136 3147
= 1303 499
imp 3149 89
all 3150
imp 3151 89
= 3127 3098
imp 3153 89
all 3154
imp 3155 89
imp 3107 3131
imp 3156 3157
* 333 51
+ 3159 1
= 3160 17
imp 3161 89
all 3162
imp 3163 89
= 3160 5
imp 3165 89
all 3166
imp 3167 89
imp 113 3168
imp 3164 3169
all 3170
spec 130 3134 1536
spec 3171 69 3172
spec 3158 69 3173
= 118 117
imp 3175 89
all 3176
imp 3177 89
= 133 132
imp 3179 89
all 3180
imp 3181 89
= 3127 2620
imp 3183 89
all 3184
imp 3185 89
imp 402 3186
imp 3182 3187
= 1974 333
imp 3189 89
all 3190
imp 3191 89
+ 2622 1
* 333 5
= 3193 3194
imp 3195 89
all 3196
imp 3197 89
imp 113 3198
imp 3192 3199
all 3200
= 2103 117
imp 3202 89
all 3203
imp 3204 89
* 650 17
+ 3206 1
= 3207 153
imp 3208 89
all 3209
imp 3210 89
imp 113 3211
imp 3205 3212
all 3213
all 3214
spec 162 17 1536
spec 3215 17 3216
spec 3201 51 3217
spec 3188 5 3218
spec 97 17 1536
mp 3178 3219 3220
mp 380 3221 1536
mp 3117 3174 3222
= 69 69
= 499 1
imp 3225 3107
spec 115 69 1536
spec 3226 69 3227
refl 69
law 3229
mp 3224 3228 3230
mp 3152 3223 3231
mp 3117 3148 3232
mp 3097 3111 3233
imp 1108 3107
= 3193 5
imp 3236 89
all 3237
imp 3238 89
imp 2193 3239
all 3240
spec 1311 17 1536
= 51 17
spec 3012 17 3013
mp 1119 1536 1536
intro 3245
intro 3246
mp 1318 1536 3247
intro 3248
dne 3249
mp 1119 3244 3250
refl 17
law 3252
subst 1313 17 51 1536 3253
mp 3243 3251 3254
intro 3255
mp 1463 3242 3256
spec 3241 5 3257
spec 3235 1 3258
mp 921 3259 1536
mp 1307 3234 3260
mp 126 1536 3261
imp 380 1151
imp 3263 89
imp 3264 89
imp 1319 3265
imp 3266 89
imp 3267 89
imp 113 3268
imp 3269 89
spec 3087 5 1536
= 25 499
imp 3272 89
all 3273
imp 3274 89
= 118 3098
imp 3276 89
all 3277
imp 3278 89
imp 3107 126
imp 3279 3280
= 133 17
imp 3282 89
all 3283
imp 3284 89
imp 113 768
imp 3285 3286
all 3287
spec 130 5 1536
spec 3288 69 3289
spec 3281 1 3290
* 51 17
+ 3292 1
= 3293 499
imp 3294 89
all 3295
imp 3296 89
= 25 3292
imp 3298 89
all 3299
imp 3300 89
* 51 117
= 118 3302
imp 3303 89
all 3304
imp 3305 89
+ 3302 1
= 3307 5
imp 3308 89
all 3309
imp 3310 89
imp 3311 126
imp 3306 3312
spec 3288 299 3289
spec 3313 69 3314
= 5 299
imp 2916 126
spec 115 5 1536
spec 3317 299 3318
= 1 3292
spec 56 5 1536
refl 299
law 3322
subst 3320 299 5 3321 3323
mp 3316 3319 3324
mp 3301 3315 3325
= 3307 3098
imp 3327 89
all 3328
imp 3329 89
imp 3107 3311
imp 3330 3331
* 51 132
+ 3333 1
= 3334 17
imp 3335 89
all 3336
imp 3337 89
= 3334 5
imp 3339 89
all 3340
imp 3341 89
imp 113 3342
imp 3338 3343
all 3344
spec 130 299 1536
spec 3345 69 3346
spec 3332 69 3347
= 25 17
imp 3349 89
all 3350
imp 3351 89
= 3307 2620
imp 3353 89
all 3354
imp 3355 89
imp 126 3356
imp 510 3357
= 376 333
imp 3359 89
all 3360
imp 3361 89
= 3293 3194
imp 3363 89
all 3364
imp 3365 89
imp 113 3366
imp 3362 3367
all 3368
= 3293 153
imp 3370 89
all 3371
imp 3372 89
imp 113 3373
imp 635 3374
all 3375
all 3376
spec 162 51 1536
spec 3377 17 3378
spec 3369 5 3379
spec 3358 5 3380
spec 2780 17 2785
mp 2778 3382 2787
mp 1119 3383 3250
mp 635 3381 3384
spec 97 5 1536
mp 3352 3385 3386
mp 3297 3348 3387
mp 3152 3388 3231
mp 3297 3326 3389
mp 3275 3291 3390
mp 1307 3391 3260
mp 113 1536 3392
mp 1319 1536 1536
mp 380 1536 1536
mp 921 3395 1536
intro 3396
mp 3264 3394 3397
intro 3398
mp 3267 3393 3399
intro 3400
mp 3270 3271 3401
intro 3402
mp 3089 3262 3403
intro 3404
mp 3092 3093 3405
intro 3406
intro 3407
intro 3408
intro 3409
gen 3410
gen 3411
gen 3412
mp 1374 3053 3413
intro 3414
* 117 173
+ 3416 1
= 3417 5
imp 3418 89
all 3419
imp 3420 89
imp 1179 3421
all 3422
imp 1309 3423
all 3424
+ 2917 1
= 3426 5
imp 3427 89
all 3428
imp 3429 89
imp 1234 3430
all 3431
ind 1309
= 3426 0
imp 3434 89
all 3435
imp 3436 89
* 117 0
+ 3438 1
= 3439 0
imp 3440 89
all 3441
imp 3442 89
= 3439 5
imp 3444 89
all 3445
imp 3446 89
imp 102 3447
imp 3443 3448
* 132 0
+ 3450 1
= 3451 17
imp 3452 89
all 3453
imp 3454 89
= 3451 5
imp 3456 89
all 3457
imp 3458 89
imp 113 3459
imp 3455 3460
all 3461
* 5 0
spec 130 3463 1536
spec 3462 0 3464
spec 3449 1 3465
= 3463 0
= 2917 1
imp 3468 3447
spec 115 3463 1536
spec 3469 0 3470
mul0 5
law 3472
mp 3467 3471 3473
mp 3437 3466 3474
= 2 17
imp 3476 89
all 3477
imp 3478 89
imp 113 102
imp 3479 3480
all 3481
spec 130 0 1536
spec 3482 1 3483
spec 3481 1 3484
mp 102 3485 2437
= 1 1
spec 115 1 1536
spec 114 1 3488
refl 1
law 3490
mp 3487 3489 3491
mp 97 3486 3492
mp 102 3475 3493
intro 3494
gen 3495
mp 3432 3433 3496
= 174 1486
imp 3498 89
all 3499
imp 3500 89
imp 3501 1094
all 3502
all 3503
s 696
* 3505 5
s 3506
= 798 3507
imp 3508 89
all 3509
imp 3510 89
* 1 3507
+ 3512 117
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
imp 3520 89
imp 3504 3521
imp 3522 89
imp 3523 89
imp 313 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
* 1 132
= 5 3533
imp 3534 89
imp 1941 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3532 3540
imp 926 992
all 3542
all 3543
imp 3544 1168
imp 3545 89
imp 3546 89
imp 313 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 976 2001
all 3556
all 3557
imp 3558 1011
imp 3559 89
imp 3560 89
imp 313 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
* 1 333
= 5 3570
imp 3571 89
imp 3569 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3555 3577
all 3578
spec 1190 17 1536
spec 3579 5 3580
spec 3541 1 3581
mp 1179 3582 1536
* 132 449
+ 3584 1
= 3585 17
imp 3586 89
all 3587
imp 3588 89
+ 3098 132
+ 3590 1
= 3591 17
imp 3592 89
all 3593
imp 3594 89
= 3585 3590
imp 3596 89
all 3597
imp 3598 89
* 333 370
+ 3600 1
* 333 132
+ 3602 333
= 3601 3603
imp 3604 89
all 3605
imp 3606 89
+ 3603 1
= 3608 5
imp 3609 89
all 3610
imp 3611 89
= 3601 5
imp 3613 89
all 3614
imp 3615 89
imp 3612 3616
imp 3607 3617
* 650 696
+ 3619 1
= 3620 17
imp 3621 89
all 3622
imp 3623 89
= 3620 5
imp 3625 89
all 3626
imp 3627 89
imp 113 3628
imp 3624 3629
all 3630
+ 499 117
spec 130 3416 1536
spec 3631 3632 3633
spec 3618 5 3634
= 3416 3632
= 3584 1
imp 3637 3616
spec 115 3416 1536
spec 3638 3632 3639
* 17 117
+ 3641 117
= 1 3590
+ 1 132
= 3590 3644
= 1035 3533
spec 66 117 1536
spec 3646 17 3647
refl 3632
law 3649
subst 3645 499 3641 3648 3650
subst 3643 3632 3642 3651 3650
+ 51 17
* 117 3653
+ 51 117
* 132 3655
= 3656 1
+ 117 3641
= 133 3644
spec 15 117 1536
spec 3659 3641 3660
+ 3112 499
+ 3122 3098
= 3663 1
+ 117 499
+ 132 3098
= 3666 133
refl 3665
law 3668
subst 3667 499 3641 3648 3669
+ 1 3098
= 3663 3671
spec 53 117 1536
refl 3662
law 3674
subst 3672 3112 117 3673 3675
subst 3664 3665 3658 3670 3676
* 132 376
+ 3122 1035
= 3678 3679
* 333 8
+ 3194 2044
= 3681 3682
all 3683
spec 74 117 1536
spec 3684 51 3685
spec 3680 17 3686
subst 3657 3662 3658 3677 3687
subst 3657 3658 3642 3661 3688
= 3584 1035
= 449 1
+ 17 51
+ 1 117
= 118 3693
spec 15 17 1536
spec 3694 51 3695
+ 117 51
= 1 3697
= 3697 1
+ 17 0
s 3700
+ 117 0
s 3702
= 3703 198
add0 17
law 3705
refl 3701
law 3707
subst 3704 3700 17 3706 3708
addS 17 0
law 3710
subst 3699 3701 173 3709 3711
refl 3692
law 3713
subst 3698 3692 173 3712 3714
subst 3691 3692 3653 3696 3715
refl 3416
law 3717
subst 3690 173 3653 3716 3718
subst 3637 3654 3642 3689 3719
subst 3637 3642 3632 3652 3720
mp 3636 3640 3721
mp 3599 3635 3722
* 5 132
+ 3724 1
= 3725 17
imp 3726 89
all 3727
imp 3728 89
= 3591 3724
imp 3730 89
all 3731
imp 3732 89
* 17 333
= 3608 3734
imp 3735 89
all 3736
imp 3737 89
+ 3734 1
= 3739 5
imp 3740 89
all 3741
imp 3742 89
imp 3743 3612
imp 3738 3744
* 650 333
+ 3746 650
+ 3747 1
= 3748 17
imp 3749 89
all 3750
imp 3751 89
= 3748 5
imp 3753 89
all 3754
imp 3755 89
imp 113 3756
imp 3752 3757
all 3758
spec 130 3632 1536
spec 3759 1180 3760
spec 3745 5 3761
+ 5 5
+ 3763 1
= 3764 3724
imp 3765 89
all 3766
imp 3767 89
= 3591 3763
imp 3769 89
all 3770
imp 3771 89
+ 17 17
= 3608 3773
imp 3774 89
all 3775
imp 3776 89
+ 3773 1
= 3778 5
imp 3779 89
all 3780
imp 3781 89
imp 3782 3612
imp 3777 3783
+ 1 1
spec 3759 3785 3760
spec 3784 1180 3786
+ 3602 1
= 3788 17
imp 3789 89
all 3790
imp 3791 89
= 3608 18
imp 3793 89
all 3794
imp 3795 89
imp 2890 3796
imp 3792 3797
+ 3746 1
= 3799 117
imp 3800 89
all 3801
imp 3802 89
+ 3746 17
+ 3804 1
= 3805 140
imp 3806 89
all 3807
imp 3808 89
imp 113 3809
imp 3803 3810
all 3811
* 657 650
+ 3813 1
= 3814 117
imp 3815 89
all 3816
imp 3817 89
+ 3813 17
+ 3819 1
= 3820 140
imp 3821 89
all 3822
imp 3823 89
imp 113 3824
imp 3818 3825
all 3826
all 3827
spec 149 499 1536
spec 3828 1 3829
spec 3812 117 3830
spec 3798 1 3831
= 3788 5
imp 3833 89
all 3834
imp 3835 89
imp 1941 3836
spec 3837 1 1536
mp 1108 3838 1536
mp 3107 3832 3839
= 1974 3602
imp 3841 89
all 3842
imp 3843 89
imp 3836 2890
imp 3844 3845
= 2103 17
imp 3847 89
all 3848
imp 3849 89
= 2103 5
imp 3851 89
all 3852
imp 3853 89
imp 113 3854
imp 3850 3855
all 3856
spec 130 117 1536
spec 3857 499 3858
spec 3846 1 3859
= 1974 3159
imp 3861 89
all 3862
imp 3863 89
imp 3168 2890
imp 3864 3865
spec 3857 3112 3858
spec 3866 499 3867
= 117 3112
= 132 1
imp 3870 2890
spec 115 117 1536
spec 3871 3112 3872
= 1 3122
refl 3112
law 3875
subst 3874 3112 117 3673 3876
mp 3869 3873 3877
mp 3126 3868 3878
= 3103 3098
imp 3880 89
all 3881
imp 3882 89
= 3160 3602
imp 3884 89
all 3885
imp 3886 89
imp 3836 3168
imp 3887 3888
* 650 51
+ 3890 1
= 3891 17
imp 3892 89
all 3893
imp 3894 89
= 3891 5
imp 3896 89
all 3897
imp 3898 89
imp 113 3899
imp 3895 3900
all 3901
spec 130 3112 1536
spec 3902 499 3903
spec 3889 499 3904
= 3160 3194
imp 3906 89
all 3907
imp 3908 89
imp 402 3909
imp 3192 3910
= 2103 650
imp 3912 89
all 3913
imp 3914 89
= 3207 2634
imp 3916 89
all 3917
imp 3918 89
imp 113 3919
imp 3915 3920
all 3921
+ 657 1
= 3923 117
imp 3924 89
all 3925
imp 3926 89
* 657 17
+ 3928 1
= 3929 153
imp 3930 89
all 3931
imp 3932 89
imp 113 3933
imp 3927 3934
all 3935
all 3936
spec 162 117 1536
spec 3937 117 3938
spec 3922 51 3939
spec 3911 17 3940
spec 97 117 1536
mp 3182 3941 3942
= 0 17
imp 3944 89
= 2 117
imp 3946 89
all 3947
imp 3948 89
spec 2434 17 2435
spec 102 17 1536
mp 3949 3950 3951
subst 196 0 17 1536 2499
mp 971 1536 3953
intro 3954
mp 3945 3952 3955
mp 635 3943 3956
mp 3156 3905 3957
= 499 499
= 3098 1
imp 3960 3836
spec 115 499 1536
spec 3961 499 3962
refl 499
law 3964
mp 3959 3963 3965
mp 3883 3958 3966
mp 3156 3879 3967
mp 3102 3860 3968
mp 3107 3969 3839
mp 768 3840 3970
mp 3772 3787 3971
* 5 235
+ 3973 1
= 3974 3724
imp 3975 89
all 3976
imp 3977 89
= 3764 3973
imp 3979 89
all 3980
imp 3981 89
* 17 235
= 3778 3983
imp 3984 89
all 3985
imp 3986 89
+ 3983 1
= 3988 5
imp 3989 89
all 3990
imp 3991 89
imp 3992 3782
imp 3987 3993
+ 117 117
+ 3995 1
= 3996 17
imp 3997 89
all 3998
imp 3999 89
= 3996 5
imp 4001 89
all 4002
imp 4003 89
imp 113 4004
imp 4000 4005
all 4006
* 1 235
spec 130 3785 1536
spec 4007 4008 4009
spec 3994 1180 4010
= 3785 4008
= 3763 1
imp 4013 3782
spec 115 3785 1536
spec 4014 4008 4015
= 1 3973
= 3973 1
+ 51 51
* 1 4019
* 5 4019
= 4021 1
+ 52 52
* 5 51
+ 4024 4024
= 4025 1
+ 1 52
+ 5 4024
= 4028 8
spec 53 1 1536
refl 4027
law 4031
subst 4029 52 1 4030 4032
+ 1 4024
= 4025 4034
refl 4023
law 4036
subst 4035 52 1 4030 4037
subst 4026 4027 3785 4033 4038
* 5 376
+ 4024 59
= 4040 4041
spec 74 1 1536
spec 73 51 4043
spec 4042 51 4044
subst 4022 4023 3785 4039 4045
= 3973 59
= 1 4019
= 4019 1
+ 51 0
s 4050
= 4051 198
add0 51
law 4053
refl 4051
law 4055
subst 4052 4050 51 4054 4056
addS 51 0
law 4058
subst 4049 4051 235 4057 4059
refl 4019
law 4061
subst 4048 4019 235 4060 4062
refl 4008
law 4064
subst 4047 235 4019 4063 4065
subst 4018 4020 3785 4046 4066
subst 4017 4008 3785 4067 4065
mp 4012 4016 4068
mp 3982 4011 4069
= 3725 3724
imp 4071 89
all 4072
imp 4073 89
= 3988 3734
imp 4075 89
all 4076
imp 4077 89
imp 3743 3992
imp 4078 4079
* 117 235
+ 4081 1
= 4082 17
imp 4083 89
all 4084
imp 4085 89
= 4082 5
imp 4087 89
all 4088
imp 4089 89
imp 113 4090
imp 4086 4091
all 4092
spec 130 4008 1536
spec 4093 1180 4094
spec 4080 1180 4095
= 3988 69
imp 4097 89
all 4098
imp 4099 89
imp 240 4100
imp 3352 4101
= 1303 153
imp 4103 89
all 4104
imp 4105 89
imp 113 4106
imp 3178 4107
all 4108
spec 162 1 1536
spec 161 1 4110
spec 4109 235 4111
spec 4102 117 4112
spec 97 1 1536
mp 97 4113 4114
= 51 117
imp 4116 89
spec 2765 117 2766
= 0 117
imp 4119 89
= 2 132
imp 4121 89
all 4122
imp 4123 89
spec 2434 117 2435
spec 102 117 1536
mp 4124 4125 4126
subst 196 0 117 1536 2499
mp 1077 1536 4128
intro 4129
mp 4120 4127 4130
mp 510 4118 4131
subst 288 51 117 1536 2802
mp 1704 1536 4133
intro 4134
mp 4117 4132 4135
mp 1033 4115 4136
mp 3978 4096 4137
= 1180 1180
= 3724 1
imp 4140 3743
spec 115 1180 1536
spec 4141 1180 4142
refl 1180
law 4144
mp 4139 4143 4145
mp 4074 4138 4146
mp 3978 4070 4147
mp 3768 3972 4148
mp 3733 3762 4149
= 1180 5
spec 4141 5 4142
subst 1065 5 1180 1536 2792
mp 4151 4152 4153
mp 3729 4150 4154
mp 3595 3723 4155
intro 4156
mp 1181 1536 1536
intro 4158
intro 4159
mp 1183 1536 4160
intro 4161
dne 4162
mp 1181 4157 4163
intro 4164
mp 1108 1536 1536
intro 4166
intro 4167
mp 1183 1536 4168
intro 4169
dne 4170
mp 1108 4165 4171
intro 4172
mp 1184 4173 1536
mp 3589 1536 4174
intro 4175
gen 4176
mp 1186 3583 4177
intro 4178
dne 4179
mp 3421 1536 4180
intro 4181
* 132 6
+ 4183 1
= 4184 17
imp 4185 89
all 4186
imp 4187 89
= 3134 1
= 3112 1
imp 4190 3131
spec 115 3134 1536
spec 4191 1 4192
imp 1271 906
all 4194
all 4195
= 1323 1276
imp 4197 89
all 4198
imp 4199 89
+ 1281 333
= 17 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 4208 89
imp 4196 4209
imp 4210 89
imp 4211 89
imp 313 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4196 1290
imp 4221 89
imp 4222 89
imp 313 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 1271 1094
all 4232
all 4233
= 371 1276
imp 4235 89
all 4236
imp 4237 89
+ 1281 132
= 17 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 4246 89
imp 4234 4247
imp 4248 89
imp 4249 89
imp 313 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4234 1290
imp 4259 89
imp 4260 89
imp 313 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 109
imp 4258 4270
imp 1271 992
all 4272
all 4273
imp 4274 4247
imp 4275 89
imp 4276 89
imp 313 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4274 1290
imp 4286 89
imp 4287 89
imp 313 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 109
imp 4285 4297
all 4298
imp 3558 1250
imp 4300 89
imp 4301 89
imp 313 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 3569 109
imp 4310 4311
all 4312
all 4313
spec 1266 17 1536
spec 4314 51 4315
spec 4299 1 4316
spec 4271 17 4317
= 198 51
subst 4319 0 5 2793 2802
subst 3077 6 51 4320 1536
mp 4231 4318 4321
spec 1301 17 1536
mp 4220 4322 4323
subst 1379 1 17 4324 3491
subst 4190 17 1 4325 3143
mp 4189 4193 4326
subst 4188 0 5 2793 4327
mp 3421 1536 4328
intro 4329
mp 1416 4182 4330
intro 4331
dne 4332
mp 3421 1536 4333
intro 4334
* 5 449
+ 4336 1
= 4337 17
imp 4338 89
all 4339
imp 4340 89
subst 1313 17 0 1536 3253
* 0 173
+ 4343 1
= 4344 0
imp 4345 89
all 4346
imp 4347 89
* 0 449
+ 4349 1
= 4350 0
imp 4351 89
all 4352
imp 4353 89
= 4350 5
imp 4355 89
all 4356
imp 4357 89
imp 102 4358
imp 4354 4359
* 0 370
+ 4361 1
= 4362 17
imp 4363 89
all 4364
imp 4365 89
= 4362 5
imp 4367 89
all 4368
imp 4369 89
imp 113 4370
imp 4366 4371
all 4372
* 0 6
spec 130 4374 1536
spec 4373 0 4375
spec 4360 1 4376
= 4374 0
= 4343 1
imp 4379 4358
spec 115 4374 1536
spec 4380 0 4381
+ 51 5
* 0 4383
spec 49 4383 1536
= 4343 48
= 173 1
+ 5 51
= 25 42
spec 15 5 1536
spec 4389 51 4390
= 1 3692
= 3692 1
+ 5 0
s 4394
= 3701 198
add0 5
law 4397
refl 4395
law 4399
subst 4396 4394 5 4398 4400
addS 5 0
law 4402
subst 4393 4395 6 4401 4403
refl 4388
law 4405
subst 4392 4388 6 4404 4406
subst 4387 4388 4383 4391 4407
refl 4374
law 4409
subst 4386 6 4383 4408 4410
subst 4379 4384 0 4385 4411
mp 4378 4382 4412
mp 4348 4377 4413
mp 102 4414 3493
subst 4341 0 17 4342 4415
mp 3421 1536 4416
intro 4417
mp 1034 4335 4418
intro 4419
dne 4420
intro 4421
gen 4422
intro 4423
gen 4424
mp 3425 3497 4425
intro 4426
gen 4427
mp 1312 3415 4428
intro 4429
imp 1271 1207
all 4431
all 4432
imp 4433 1290
imp 4434 89
imp 4435 89
imp 313 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
spec 56 1 1536
* 117 132
s 4446
+ 4447 1
= 4448 1276
imp 4449 89
all 4450
imp 4451 89
+ 1281 4446
= 17 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4452 4458
imp 4459 89
imp 4460 89
imp 4433 4461
imp 4462 89
imp 4463 89
imp 313 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 1234 4472
spec 963 1 1536
spec 962 0 4474
spec 4473 51 4475
spec 368 1 1536
mp 368 4476 4477
subst 4444 55 1 4445 4478
gen 4479
mp 1302 4430 4480
intro 4481
= 371 3507
imp 4483 89
all 4484
imp 4485 89
+ 3512 132
= 17 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4486 4492
imp 4493 89
imp 4494 89
imp 3504 4495
imp 4496 89
imp 4497 89
imp 313 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 3532 109
imp 4506 4507
all 4508
all 4509
imp 1265 4510
all 4511
= 371 300
imp 4513 89
all 4514
imp 4515 89
+ 305 132
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
imp 4524 89
imp 2465 4525
imp 4526 89
imp 4527 89
imp 313 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 2476 109
imp 4536 4537
all 4538
all 4539
ind 1265
imp 317 1094
all 4542
all 4543
imp 4544 1223
imp 4545 89
imp 4546 89
imp 313 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 288
spec 1236 17 1536
spec 4556 1 4557
mp 2476 4558 1536
subst 1379 1 51 4559 3491
spec 4556 5 4557
mp 4536 4561 1536
subst 2916 51 1 4560 4562
intro 4563
intro 4564
gen 4565
gen 4566
mp 4540 4541 4567
= 17 3533
imp 4569 89
imp 1941 4570
imp 4571 89
imp 4572 89
all 4573
= 174 1636
imp 4575 89
all 4576
imp 4577 89
imp 4578 992
all 4579
all 4580
s 922
* 4582 5
s 4583
= 798 4584
imp 4585 89
all 4586
imp 4587 89
* 1 4584
+ 4589 117
= 17 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
imp 4597 89
imp 4581 4598
imp 4599 89
imp 4600 89
imp 313 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 2031 3572
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4609 4614
imp 926 2001
all 4616
all 4617
imp 4618 1168
imp 4619 89
imp 4620 89
imp 313 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 976 2127
all 4630
all 4631
imp 4632 1011
imp 4633 89
imp 4634 89
imp 313 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
* 1 650
= 5 4644
imp 4645 89
imp 4643 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4629 4651
all 4652
spec 1190 117 1536
spec 4653 17 4654
spec 4615 5 4655
mp 4506 4656 1536
= 17 3570
imp 4658 89
imp 2031 4659
imp 4660 89
imp 4661 89
all 4662
= 371 4584
imp 4664 89
all 4665
imp 4666 89
+ 4589 132
= 17 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4667 4673
imp 4674 89
imp 4675 89
imp 4581 4676
imp 4677 89
imp 4678 89
imp 313 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
= 174 1776
imp 4688 89
all 4689
imp 4690 89
imp 4691 2001
all 4692
all 4693
s 1486
* 4695 5
s 4696
= 798 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 117
= 17 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
imp 4710 89
imp 4694 4711
imp 4712 89
imp 4713 89
imp 313 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
= 174 1852
imp 4723 89
all 4724
imp 4725 89
imp 4726 2127
all 4727
all 4728
* 1636 5
s 4730
= 798 4731
imp 4732 89
all 4733
imp 4734 89
* 1 4731
+ 4736 117
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4735 4742
imp 4743 89
imp 4744 89
imp 4729 4745
imp 4746 89
imp 4747 89
imp 313 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 4646
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4722 4761
imp 926 2127
all 4763
all 4764
imp 4765 1168
imp 4766 89
imp 4767 89
imp 313 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
v n12
* 5 4777
s 4778
+ 4779 1
= 4780 339
imp 4781 89
all 4782
imp 4783 89
+ 344 4778
= 132 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
imp 332 4792
imp 976 4793
all 4794
all 4795
imp 4796 1011
imp 4797 89
imp 4798 89
imp 313 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
* 1 657
= 5 4808
imp 4809 89
imp 4807 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4776 4815
all 4816
spec 1190 132 1536
spec 4817 117 4818
spec 4762 5 4819
mp 4687 4820 1536
= 117 17
* 17 650
= 4823 1
mp 4658 1536 1536
intro 4825
intro 4826
mp 4660 1536 4827
intro 4828
dne 4829
subst 1313 17 3570 4830 3253
= 4823 4644
= 371 2006
imp 4833 89
all 4834
imp 4835 89
+ 2011 132
= 17 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
imp 4844 89
imp 2004 4845
imp 4846 89
imp 4847 89
imp 313 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
= 1323 4731
imp 4857 89
all 4858
imp 4859 89
+ 4736 333
= 17 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
imp 4868 89
imp 4729 4869
imp 4870 89
imp 4871 89
imp 313 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4756 2916
imp 4880 4881
= 174 2111
imp 4883 89
all 4884
imp 4885 89
imp 4886 4793
all 4887
all 4888
* 1776 5
s 4890
= 371 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 132
= 17 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
imp 4904 89
imp 4889 4905
imp 4906 89
imp 4907 89
imp 313 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
= 798 4891
imp 4917 89
all 4918
imp 4919 89
+ 4896 117
= 17 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4920 4926
imp 4927 89
imp 4928 89
imp 4889 4929
imp 4930 89
imp 4931 89
imp 313 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 109
imp 4916 4941
all 4942
spec 4943 5 1536
spec 4882 1 4944
= 117 334
imp 4946 89
imp 4856 4947
mp 4856 1536 1536
intro 4949
intro 4950
mp 4948 1536 4951
intro 4952
dne 4953
mp 4856 4945 4954
mp 2031 1536 1536
intro 4956
intro 4957
mp 4660 1536 4958
intro 4959
dne 4960
mp 2031 4955 4961
refl 334
law 4963
subst 4832 5 1 4962 4964
subst 4824 3570 17 4831 4965
mp 4946 1536 1536
intro 4967
intro 4968
mp 4948 1536 4969
intro 4970
dne 4971
subst 3870 334 17 4966 4972
mp 4822 1536 4973
intro 4974
gen 4975
mp 4663 4821 4976
intro 4977
dne 4978
mp 37 1536 4979
intro 4980
gen 4981
mp 4574 4657 4982
intro 4983
dne 4984
intro 4985
intro 4986
gen 4987
gen 4988
intro 4989
gen 4990
mp 4512 4568 4991
gen 4992
mp 1267 4482 4993
intro 4994
s 3292
= 371 4996
imp 4997 89
all 4998
imp 4999 89
* 1 4996
+ 5001 132
= 117 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5000 5007
imp 5008 89
= 7 4996
imp 5010 89
all 5011
imp 5012 89
+ 5001 5
= 117 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5013 5019
imp 5020 89
imp 5021 3138
imp 5009 5022
s 3302
= 174 5024
imp 5025 89
all 5026
imp 5027 89
* 1 5024
+ 5029 17
= 132 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5028 5035
imp 5036 89
= 7 5024
imp 5038 89
all 5039
imp 5040 89
+ 5029 5
= 132 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 109
imp 5037 5050
all 5051
= 650 604
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 602 5057
imp 5058 89
= 650 750
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 749 5064
imp 5065 89
imp 5066 109
imp 5059 5067
all 5068
all 5069
all 5070
spec 763 5 1536
spec 5071 1 5072
spec 761 0 5073
spec 5052 17 5074
spec 5023 51 5075
mp 1222 5076 1536
mp 313 5077 1536
intro 5078
mp 1222 1536 1536
intro 5080
intro 5081
mp 1224 1536 5082
intro 5083
dne 5084
mp 1222 5079 5085
intro 5086
mp 1210 1536 1536
intro 5088
intro 5089
mp 1224 1536 5090
intro 5091
dne 5092
mp 1210 5087 5093
intro 5094
mp 1225 1536 1536
intro 5096
intro 5097
mp 1227 1536 5098
intro 5099
dne 5100
mp 1225 5095 5101
intro 5102
mp 313 1536 1536
intro 5104
intro 5105
mp 1227 1536 5106
intro 5107
dne 5108
mp 313 5103 5109
intro 5110
mp 1228 5111 1536
mp 1462 1536 5112
intro 5113
gen 5114
mp 1230 1536 5115
intro 5116
dne 5117
mp 287 1536 5118
intro 5119
gen 5120
mp 1233 1536 5121
intro 5122
dne 5123
intro 5124
gen 5125
gen 5126
mp 1237 4995 5127
intro 5128
imp 4574 89
= 117 3570
imp 5131 89
imp 2031 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
* 696 17
s 5138
= 7 5139
imp 5140 89
all 5141
imp 5142 89
* 1 5139
+ 5144 5
= 117 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5143 5150
imp 5151 89
imp 5152 89
all 5153
= 333 325
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 323 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
all 5164
spec 486 5 1536
spec 5165 1 5166
spec 484 117 5167
= 132 4644
imp 5169 89
imp 4756 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
spec 5173 1 1536
= 132 306
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 304 5181
imp 5182 89
= 650 325
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 323 5188
imp 5189 89
= 650 984
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 983 5195
imp 5196 89
imp 5190 5197
imp 1911 5198
all 5199
all 5200
= 174 1916
imp 5202 89
all 5203
imp 5204 89
+ 1921 17
= 132 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5205 5211
imp 5212 89
imp 5213 89
imp 5201 5214
imp 5215 89
imp 5216 89
imp 5183 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
spec 2029 17 1536
= 236 4996
imp 5224 89
all 5225
imp 5226 89
+ 5001 51
= 117 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5227 5233
imp 5234 89
* 337 132
s 5236
= 1081 5237
imp 5238 89
all 5239
imp 5240 89
* 1 5237
+ 5242 1079
= 333 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5241 5248
imp 5249 89
imp 880 5250
imp 976 5251
all 5252
all 5253
imp 5254 5153
imp 5255 89
imp 5256 89
imp 5235 5257
imp 5258 89
spec 5220 5 1536
mp 5235 1536 1536
= 798 1636
imp 5262 89
all 5263
imp 5264 89
= 7 530
imp 5266 89
all 5267
imp 5268 89
* 1 530
+ 5270 5
= 650 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
s 449
* 5279 333
s 5280
= 979 5281
imp 5282 89
all 5283
imp 5284 89
* 1 5281
+ 5286 977
= 650 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5285 5292
imp 5293 89
imp 5278 5294
imp 5265 5295
* 337 650
s 5297
= 1988 5298
imp 5299 89
all 5300
imp 5301 89
* 1 5298
+ 5303 1986
= 657 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5302 5309
imp 5310 89
imp 666 5311
imp 4691 5312
all 5313
spec 5314 5 1536
spec 5296 1 5315
= 3923 1486
imp 5317 89
all 5318
imp 5319 89
= 798 823
imp 5321 89
all 5322
imp 5323 89
+ 823 1
= 5325 5
imp 5326 89
all 5327
imp 5328 89
imp 5329 3023
imp 5324 5330
= 371 17
imp 5332 89
all 5333
imp 5334 89
= 371 5
imp 5336 89
all 5337
imp 5338 89
imp 113 5339
imp 5335 5340
all 5341
spec 130 6 1536
spec 5342 650 5343
spec 5331 922 5344
mp 976 5345 1536
spec 107 650 1536
mp 5320 5346 5347
mp 3501 5316 5348
mp 880 5349 1536
intro 5350
intro 5351
gen 5352
gen 5353
mp 5254 1536 5354
mp 5152 5355 1536
intro 5356
mp 5256 5261 5357
intro 5358
mp 5259 5260 5359
intro 5360
mp 5222 5223 5361
intro 5362
mp 2031 1536 5363
* 3505 17
s 5365
= 1194 5366
imp 5367 89
all 5368
imp 5369 89
* 1 5366
+ 5371 1192
= 117 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5370 5377
imp 5378 89
= 371 5366
imp 5380 89
all 5381
imp 5382 89
+ 5371 132
= 117 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
* 4582 117
s 5392
= 1323 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 333
= 132 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
= 7 5393
imp 5407 89
all 5408
imp 5409 89
+ 5398 5
= 132 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
imp 5418 3870
imp 5406 5419
* 4695 132
s 5421
= 174 5422
imp 5423 89
all 5424
imp 5425 89
* 1 5422
+ 5427 17
= 333 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5426 5433
imp 5434 89
= 7 5422
imp 5436 89
all 5437
imp 5438 89
+ 5427 5
= 333 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5439 5445
imp 5446 89
imp 5447 109
imp 5435 5448
all 5449
= 174 530
imp 5451 89
all 5452
imp 5453 89
+ 5270 17
= 650 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5454 5460
imp 5461 89
imp 5278 109
imp 5462 5463
all 5464
all 5465
= 657 604
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 602 5471
imp 5472 89
= 657 750
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 749 5478
imp 5479 89
imp 5480 109
imp 5473 5481
all 5482
all 5483
all 5484
spec 763 17 1536
spec 5485 5 5486
spec 5466 370 5487
spec 5450 117 5488
spec 5420 3570 5489
mp 5391 5490 1536
= 1323 696
imp 5492 89
all 5493
imp 5494 89
= 1538 922
imp 5496 89
all 5497
imp 5498 89
* 922 117
s 5500
= 7 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 5
= 132 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
= 893 5393
imp 5515 89
all 5516
imp 5517 89
+ 5398 891
= 132 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 5514 5526
imp 5499 5527
imp 3501 5251
all 5529
spec 5530 132 1536
spec 5528 1 5531
spec 97 370 1536
mp 5495 5532 5533
mp 5152 5534 1536
mp 5379 5491 5535
mp 5131 5364 5536
intro 5537
mp 5134 5176 5538
intro 5539
mp 5175 1536 5540
intro 5541
gen 5542
mp 5154 5168 5543
intro 5544
dne 5545
intro 5546
mp 1167 1536 1536
intro 5548
intro 5549
mp 1169 1536 5550
intro 5551
dne 5552
mp 1167 5547 5553
intro 5554
mp 929 1536 1536
intro 5556
intro 5557
mp 1169 1536 5558
intro 5559
dne 5560
mp 929 5555 5561
intro 5562
mp 1170 1536 1536
intro 5564
intro 5565
mp 1172 1536 5566
intro 5567
dne 5568
mp 1170 5563 5569
intro 5570
mp 1172 1536 5106
intro 5572
dne 5573
mp 313 5571 5574
intro 5575
mp 1173 5576 1536
mp 5137 1536 5577
intro 5578
gen 5579
mp 1175 1536 5580
intro 5581
dne 5582
mp 5130 1536 5583
intro 5584
gen 5585
mp 1178 1536 5586
intro 5587
dne 5588
intro 5589
gen 5590
gen 5591
gen 5592
mp 1191 5129 5593
intro 5594
imp 1179 89
all 5596
imp 5597 89
imp 1153 5598
all 5599
imp 1234 89
all 5601
imp 5602 89
ind 1153
spec 5601 51 1536
mp 368 5605 4477
intro 5606
mp 5603 5604 5607
imp 3532 89
all 5609
imp 5610 89
* 1 17
spec 5609 5612 1536
* 117 650
s 5614
+ 5615 1
= 5616 3507
imp 5617 89
all 5618
imp 5619 89
+ 3512 5614
= 17 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5620 5626
imp 5627 89
imp 5628 89
imp 3504 5629
imp 5630 89
imp 5631 89
imp 313 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 1108 5640
* 117 657
s 5642
+ 5643 1
= 5644 935
imp 5645 89
all 5646
imp 5647 89
+ 940 5642
= 17 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5648 5654
imp 5655 89
imp 5656 89
imp 3544 5657
imp 5658 89
imp 5659 89
imp 313 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 2193 5668
all 5669
spec 963 17 1536
spec 5670 5 5671
spec 5641 1 5672
mp 921 5673 1536
mp 960 5613 5674
intro 5675
mp 5611 1536 5676
intro 5677
gen 5678
mp 1152 1536 5679
intro 5680
dne 5681
intro 5682
gen 5683
mp 5600 5608 5684
gen 5685
mp 1155 5595 5686
intro 5687
= 25 51
imp 5689 89
all 5690
imp 5691 89
= 0 0
imp 5692 5693
imp 971 5693
imp 2476 1024
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 1378 89
imp 1034 5701
imp 1063 5702
imp 5703 89
imp 5700 5704
imp 5705 89
imp 5706 89
imp 5695 5707
imp 5708 89
imp 5709 89
imp 5694 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 1385 5715
imp 1386 5693
imp 5717 89
imp 5716 5718
imp 5719 89
spec 1146 0 1536
mp 1385 1536 1536
intro 5722
dne 5723
intro 5724
mp 5716 1536 5725
intro 2499
mp 5717 5726 5727
intro 5728
mp 5720 5721 5729
intro 5730
mp 1148 1536 5731
intro 5732
imp 1139 89
all 5734
spec 1058 1 1536
spec 1057 5 5736
imp 1022 1584
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 1949
imp 5743 89
imp 5744 89
imp 1582 5745
imp 5746 89
imp 5747 89
imp 970 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 1319 5753
imp 1962 196
imp 5755 89
imp 5754 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
spec 5759 1 1536
intro 1536
mp 1140 1536 5763
mp 1071 1536 1536
intro 5765
dne 5766
intro 5767
mp 1142 5764 5768
intro 5769
mp 1145 5762 5770
intro 5771
mp 5761 1536 5772
intro 5773
gen 5774
mp 5735 5737 5775
intro 5776
dne 5777
mp 1148 1536 5778
intro 5779
mp 1386 5733 5780
intro 5781
dne 5782
gen 5783
gen 5784
mp 1150 5688 5785
intro 5786
imp 1978 969
imp 3569 1024
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 1034 2049
imp 2042 5794
imp 5795 89
imp 5793 5796
imp 5797 89
imp 5798 89
imp 972 5799
imp 5800 89
imp 5801 89
imp 5788 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
spec 1058 5 1536
spec 5810 1 5811
imp 3569 1110
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 1120 2049
imp 2042 5818
imp 5819 89
imp 5817 5820
imp 5821 89
imp 5822 89
imp 1078 5823
imp 5824 89
imp 5825 89
imp 5788 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 2107 969
imp 4643 1584
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 1590 2159
imp 2152 5841
imp 5842 89
imp 5840 5843
imp 5844 89
imp 5845 89
imp 1582 5846
imp 5847 89
imp 5848 89
imp 5835 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 1978 971
imp 1077 971
imp 1911 2001
all 5860
all 5861
imp 5862 1930
imp 5863 89
imp 5864 89
imp 313 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 1110
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 5820
imp 5879 89
imp 5880 89
imp 5859 5881
imp 5882 89
imp 5883 89
imp 5858 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
spec 5855 5 1536
spec 5887 1 1536
mp 1051 5891 1536
intro 5892
mp 5889 5890 5893
intro 5894
mp 5857 1536 5895
intro 5896
gen 5897
mp 1053 1536 5898
intro 5899
dne 5900
mp 5834 1536 5901
intro 5902
gen 5903
mp 1056 5812 5904
intro 5905
dne 5906
gen 5907
gen 5908
mp 1059 5787 5909
intro 5910
imp 227 5810
all 5912
all 5913
= 7 6
imp 5915 89
all 5916
imp 5917 89
= 7 173
imp 5919 89
all 5920
imp 5921 89
imp 5922 5810
imp 4643 1024
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 1034 2159
imp 2152 5929
imp 5930 89
imp 5928 5931
imp 5932 89
imp 5933 89
imp 972 5934
imp 5935 89
imp 5936 89
imp 5835 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 227 5945
all 5946
spec 5947 198 1536
spec 5923 1 5948
spec 97 198 1536
mp 5918 5949 5950
gen 5951
intro 5952
all 5923
imp 5913 5954
all 5955
= 7 0
imp 5957 89
all 5958
imp 5959 89
imp 5960 1057
all 5961
ind 5913
spec 186 1 1536
imp 102 191
imp 317 5965
= 798 17
imp 5967 89
all 5968
imp 5969 89
imp 113 3023
imp 5970 5971
all 5972
spec 130 198 1536
spec 5973 0 5974
spec 5966 1 5975
mp 5960 5976 1536
mp 102 5977 2437
mp 185 5964 5978
intro 5979
dne 5980
intro 5981
gen 5982
mp 5962 5963 5983
imp 1075 89
imp 968 5693
imp 969 5693
imp 317 992
all 5988
all 5989
imp 5990 1223
imp 5991 89
imp 5992 89
imp 313 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
= 64 17
imp 6002 89
imp 6001 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 1416 1040
imp 1033 6009
imp 6010 89
imp 6008 6011
imp 6012 89
imp 6013 89
imp 5987 6014
imp 6015 89
imp 6016 89
imp 5986 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
spec 5808 0 1536
imp 1075 5693
imp 196 5693
= 64 5
imp 6026 89
imp 4555 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 197 1125
imp 1119 6033
imp 6034 89
imp 6032 6035
imp 6036 89
imp 6037 89
imp 6025 6038
imp 6039 89
imp 6040 89
imp 6024 6041
imp 6042 89
spec 6020 1 1536
mp 6024 1536 5727
mp 6025 1536 5727
imp 2465 357
imp 6047 89
imp 6048 89
imp 313 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 56 89
imp 6057 6058
imp 6059 89
spec 6030 51 1536
spec 368 17 1536
mp 6057 1536 6062
mp 56 6063 4445
intro 6064
mp 6060 6061 6065
intro 6066
mp 6032 1536 6067
intro 5763
mp 6034 6068 6069
intro 6070
mp 6037 6046 6071
intro 6072
mp 6040 6045 6073
intro 6074
mp 6043 6044 6075
intro 6076
mp 6022 6023 6077
intro 6078
mp 5810 1536 6079
intro 6080
imp 4643 1110
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 1120 2159
imp 2152 6087
imp 6088 89
imp 6086 6089
imp 6090 89
imp 6091 89
imp 1078 6092
imp 6093 89
imp 6094 89
imp 5835 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
= 3923 51
imp 6104 89
all 6105
imp 6106 89
imp 6107 969
imp 4807 1024
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
= 236 657
imp 6114 89
all 6115
imp 6116 89
* 657 1
= 6118 5
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 1034 6123
imp 6117 6124
imp 6125 89
imp 6113 6126
imp 6127 89
imp 6128 89
imp 972 6129
imp 6130 89
imp 6131 89
imp 6108 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 565 6140
spec 6141 1 1536
+ 300 1
= 6143 17
imp 6144 89
all 6145
imp 6146 89
= 7 300
imp 6148 89
all 6149
imp 6150 89
= 174 4996
imp 6152 89
all 6153
imp 6154 89
+ 4996 1
= 6156 5
imp 6157 89
all 6158
imp 6159 89
imp 6160 191
imp 6155 6161
s 55
spec 5973 6163 5974
spec 6162 5 6164
= 198 6163
= 6 1
imp 6167 191
spec 115 198 1536
spec 6168 6163 6169
= 1 300
= 300 1
+ 1 51
spec 15 1 1536
spec 14 51 6174
= 1 4388
= 4388 1
+ 1 0
s 6178
= 4395 198
add0 1
law 6181
refl 6179
law 6183
subst 6180 6178 1 6182 6184
addS 1 0
law 6186
subst 6177 6179 198 6185 6187
refl 6173
law 6189
subst 6176 6173 198 6188 6190
= 300 198
refl 6163
law 6193
subst 6192 55 1 4445 6194
subst 6172 198 6173 6191 6195
subst 6172 6173 376 6175 6196
subst 6171 6163 376 6197 6194
subst 6167 6173 376 6175 6191
subst 6167 376 6163 6198 6199
mp 6166 6170 6200
mp 6151 6165 6201
+ 2620 1
= 6203 17
imp 6204 89
all 6205
imp 6206 89
= 6143 2620
imp 6208 89
all 6209
imp 6210 89
= 6156 2622
imp 6212 89
all 6213
imp 6214 89
imp 3239 6160
imp 6215 6216
+ 5024 1
= 6218 17
imp 6219 89
all 6220
imp 6221 89
= 6218 5
imp 6223 89
all 6224
imp 6225 89
imp 113 6226
imp 6222 6227
all 6228
spec 130 6163 1536
spec 6229 411 6230
spec 6217 5 6231
= 6156 3194
imp 6233 89
all 6234
imp 6235 89
imp 113 6236
imp 380 6237
imp 2042 6238
= 6156 2634
imp 6240 89
all 6241
imp 6242 89
imp 113 6243
imp 380 6244
imp 2152 6245
all 6246
= 6156 153
imp 6248 89
all 6249
imp 6250 89
imp 113 6251
imp 380 6252
imp 1119 6253
all 6254
all 6255
spec 392 51 1536
spec 6256 117 6257
spec 6247 1 6258
spec 6239 1 6259
imp 968 89
imp 2890 89
imp 6262 1739
spec 229 117 1536
spec 6263 51 6264
mp 6261 6265 1536
mp 1033 6260 6266
= 1035 0
subst 1379 1 0 1536 3491
mul0 117
law 6270
subst 6268 0 1 6269 6271
= 1 2620
refl 411
law 6274
subst 6273 411 5 1536 6275
subst 2916 411 0 6272 6276
mp 969 1536 6277
intro 6278
mp 196 6279 2500
intro 6280
mp 2432 2438 6281
mp 402 6267 6282
mp 97 6283 4114
mp 6211 6232 6284
= 2620 1
imp 6286 3239
spec 115 411 1536
spec 6287 5 6288
mp 1121 6289 1536
mp 6207 6285 6290
mp 6147 6202 6291
mp 227 6142 6292
imp 4807 1584
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 1590 6123
imp 6117 6299
imp 6300 89
imp 6298 6301
imp 6302 89
imp 6303 89
imp 1582 6304
imp 6305 89
imp 6306 89
imp 6108 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
= 5325 51
imp 6316 89
all 6317
imp 6318 89
imp 6319 969
imp 1980 969
v n13
* 5 6322
s 6323
+ 6324 1
= 6325 339
imp 6326 89
all 6327
imp 6328 89
+ 344 6323
= 132 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 332 6337
imp 976 6338
all 6339
all 6340
imp 6341 1011
imp 6342 89
imp 6343 89
imp 313 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 2033
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
= 236 823
imp 6358 89
all 6359
imp 6360 89
* 823 1
= 6362 5
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 2043 6367
imp 6361 6368
imp 6369 89
imp 6357 6370
imp 6371 89
imp 6372 89
imp 6321 6373
imp 6374 89
imp 6375 89
imp 6320 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
+ 856 1
= 6385 51
imp 6386 89
all 6387
imp 6388 89
imp 6389 969
imp 2109 969
v n14
* 5 6392
s 6393
+ 6394 1
= 6395 339
imp 6396 89
all 6397
imp 6398 89
+ 344 6393
= 132 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
imp 332 6407
imp 976 6408
all 6409
all 6410
imp 6411 1011
imp 6412 89
imp 6413 89
imp 313 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 2143
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
= 236 856
imp 6428 89
all 6429
imp 6430 89
* 856 1
= 6432 5
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 2153 6437
imp 6431 6438
imp 6439 89
imp 6427 6440
imp 6441 89
imp 6442 89
imp 6391 6443
imp 6444 89
imp 6445 89
imp 6390 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
= 449 0
imp 6319 6455
imp 1980 6455
imp 4691 6338
all 6458
all 6459
imp 6460 4711
imp 6461 89
imp 6462 89
imp 313 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 2033
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 6370
imp 6477 89
imp 6478 89
imp 6457 6479
imp 6480 89
imp 6481 89
imp 6456 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
spec 6452 173 1536
= 173 0
imp 6107 6489
imp 1581 6489
imp 4578 4793
all 6492
all 6493
imp 6494 4598
imp 6495 89
imp 6496 89
imp 313 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
= 5612 333
imp 6506 89
imp 6505 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
= 6118 17
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 1590 6517
imp 6117 6518
imp 6519 89
imp 6512 6520
imp 6521 89
imp 6522 89
imp 6491 6523
imp 6524 89
imp 6525 89
imp 6490 6526
imp 6527 89
spec 6485 5 1536
mp 6107 1536 1536
intro 6530
dne 6531
intro 6532
mp 6490 1536 6533
mp 1581 1536 1536
intro 6535
dne 6536
intro 6537
mp 6491 1536 6538
imp 3501 2127
all 6540
all 6541
* 117 856
s 6543
+ 6544 1
= 6545 3507
imp 6546 89
all 6547
imp 6548 89
+ 3512 6543
= 17 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
imp 6557 89
imp 6542 6558
imp 6559 89
imp 6560 89
imp 313 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
* 4644 5
= 6570 132
imp 6571 89
imp 6569 6572
imp 6573 89
spec 6510 4644 1536
imp 1911 4793
all 6576
all 6577
imp 6578 1930
imp 6579 89
imp 6580 89
imp 313 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
* 117 1852
s 6590
+ 6591 1
= 6592 4584
imp 6593 89
all 6594
imp 6595 89
+ 4589 6590
= 17 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6596 6602
imp 6603 89
imp 6604 89
imp 6494 6605
imp 6606 89
imp 6607 89
imp 313 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6589 6616
imp 816 6338
all 6618
all 6619
imp 6620 910
imp 6621 89
imp 6622 89
imp 313 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 926 6338
all 6632
all 6633
* 117 2111
s 6635
+ 6636 1
= 6637 935
imp 6638 89
all 6639
imp 6640 89
+ 940 6635
= 17 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6641 6647
imp 6648 89
imp 6649 89
imp 6634 6650
imp 6651 89
imp 6652 89
imp 313 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6631 6661
all 6662
spec 963 650 1536
spec 6663 17 6664
spec 6617 1 6665
mp 4643 6666 1536
mp 6569 1536 6667
* 891 17
= 6669 1
* 650 64
* 5 17
* 657 6672
= 6673 1
* 650 117
= 6673 6118
refl 6671
law 6677
subst 6676 64 117 1536 6678
subst 6674 6675 132 1536 6679
* 1 1192
= 1 6673
* 1 2634
* 5 3928
= 6684 59
= 6118 4808
spec 66 650 1536
spec 6686 5 6687
refl 6683
law 6689
subst 6685 2634 1192 6688 6690
* 891 1
* 5 6118
= 6692 6693
spec 86 1 1536
spec 85 650 6695
spec 6694 5 6696
* 2154 5
* 657 5
* 6699 17
= 6700 5612
spec 6686 1 6687
refl 6698
law 6703
subst 6701 2154 4644 6702 6704
= 1 6700
* 6699 1
* 657 59
= 6707 6708
* 823 5
* 6710 1
* 823 59
= 6711 6712
all 6713
spec 86 650 1536
spec 6714 1 6715
spec 6709 5 6716
subst 6706 6698 6671 6717 6704
subst 6674 6698 6570 6705 6718
subst 6674 6570 6683 6697 6719
subst 6674 6683 6681 6691 6720
subst 6682 6671 6681 6721 6678
subst 6670 6683 6681 6691 6697
subst 6670 6681 6671 6722 6723
subst 6670 6671 132 6680 6724
mp 6571 6668 6725
intro 6726
mp 6574 6575 6727
intro 6728
mp 6512 1536 6729
mp 6117 1536 1536
= 333 1
= 6118 0
refl 117
law 6734
subst 1967 117 0 1536 6735
mul0 650
law 6737
subst 6733 0 117 6736 6738
* 657 132
= 1 6740
refl 6675
law 6742
subst 6741 6675 132 1536 6743
subst 6732 6675 0 6739 6744
mp 1581 1536 6745
intro 6746
mp 1120 6731 6747
intro 6748
intro 6749
mp 6519 6730 6750
intro 6751
mp 6522 6539 6752
intro 6753
mp 6525 6534 6754
intro 6755
mp 6528 6529 6756
intro 6757
mp 6487 6488 6758
intro 6759
intro 6760
mp 1023 1536 1536
intro 6762
intro 6763
mp 5924 1536 6764
intro 6765
dne 6766
mp 1023 6761 6767
intro 6768
mp 4643 1536 1536
intro 6770
intro 6771
mp 5924 1536 6772
intro 6773
dne 6774
mp 4643 6769 6775
intro 6776
mp 5925 6777 1536
mp 6454 1536 6778
intro 6779
gen 6780
mp 5927 1536 6781
intro 6782
dne 6783
intro 6784
mp 5930 1536 1536
intro 6786
intro 6787
mp 5932 1536 6788
intro 6789
dne 6790
mp 5930 6785 6791
intro 6792
mp 5928 1536 1536
intro 6794
intro 6795
mp 5932 1536 6796
intro 6797
dne 6798
mp 5928 6793 6799
intro 6800
mp 5933 1536 1536
intro 6802
intro 6803
mp 5935 1536 6804
intro 6805
dne 6806
mp 5933 6801 6807
intro 6808
mp 972 1536 1536
intro 6810
intro 6811
mp 5935 1536 6812
intro 6813
dne 6814
mp 972 6809 6815
intro 6816
mp 5936 1536 1536
intro 6818
intro 6819
mp 5938 1536 6820
intro 6821
dne 6822
mp 5936 6817 6823
intro 6824
mp 5835 1536 1536
intro 6826
intro 6827
mp 5938 1536 6828
intro 6829
dne 6830
mp 5835 6825 6831
intro 6832
mp 5939 6833 1536
mp 6384 1536 6834
intro 6835
gen 6836
mp 5941 1536 6837
intro 6838
dne 6839
mp 6315 1536 6840
intro 6841
gen 6842
mp 5944 6293 6843
intro 6844
dne 6845
mp 6103 1536 6846
intro 6847
gen 6848
mp 1123 1536 6849
intro 6850
dne 6851
mp 5810 1536 6852
intro 6853
mp 1125 6081 6854
intro 6855
dne 6856
mp 5810 1536 6857
intro 6858
mp 196 1536 1536
intro 6860
dne 6861
intro 6862
intro 6863
mp 6034 6068 6864
intro 6865
mp 6037 6046 6866
intro 6867
mp 6040 6045 6868
intro 6869
mp 6043 6044 6870
intro 6871
mp 6022 6023 6872
intro 6873
mp 5810 1536 6874
intro 6875
mp 197 6859 6876
intro 6877
dne 6878
mp 5810 1536 6879
intro 6880
= 236 51
imp 6882 89
all 6883
imp 6884 89
spec 186 51 1536
imp 768 240
imp 1033 6887
imp 113 240
imp 1063 6889
all 6890
spec 130 235 1536
spec 6891 17 6892
spec 6888 51 6893
mp 1119 6894 1536
mp 1075 6895 1536
mp 6885 6886 6896
intro 6897
dne 6898
intro 6899
intro 6900
mp 6034 6068 6901
intro 6902
mp 6037 6046 6903
intro 6904
mp 6040 6045 6905
intro 6906
mp 6043 6044 6907
intro 6908
mp 6022 6023 6909
intro 6910
mp 5810 1536 6911
intro 6912
mp 5985 6881 6913
intro 6914
dne 6915
intro 6916
imp 1714 6140
spec 6918 1 1536
imp 126 191
imp 873 6920
spec 5973 5 5974
spec 6921 17 6922
mp 227 6923 1536
= 798 6
imp 6925 89
all 6926
imp 6927 89
imp 6928 126
spec 222 5 1536
spec 6929 17 6930
mp 719 6931 1536
mp 525 6924 6932
mp 565 6919 6933
intro 6934
gen 6935
mp 5947 6917 6936
intro 6937
gen 6938
intro 6939
gen 6940
mp 5956 5984 6941
mp 5914 5953 6942
gen 6943
mp 1059 5911 6944
intro 6945
* 132 650
s 6947
+ 6948 1
= 6949 3507
imp 6950 89
all 6951
imp 6952 89
+ 3512 6947
= 17 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6953 6959
imp 6960 89
imp 6961 89
imp 3504 6962
imp 6963 89
imp 6964 89
imp 313 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
* 333 657
s 6974
+ 6975 1
= 6976 4584
imp 6977 89
all 6978
imp 6979 89
+ 4589 6974
= 17 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6980 6986
imp 6987 89
imp 6988 89
imp 4581 6989
imp 6990 89
imp 6991 89
imp 313 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
= 7 527
imp 7001 89
all 7002
imp 7003 89
* 1 527
+ 7005 5
= 650 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7004 7011
imp 7012 89
imp 7013 332
imp 4578 7014
all 7015
all 7016
imp 7017 89
imp 6988 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 666 332
imp 4691 7026
all 7027
all 7028
imp 7029 89
imp 4710 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
* 17 132
= 856 825
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 822 7044
imp 7045 89
imp 7046 332
imp 816 7047
all 7048
all 7049
imp 7050 89
imp 812 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
all 7059
all 7060
spec 848 5 1536
spec 7061 1 7062
spec 846 449 7063
spec 7038 7039 7064
* 650 823
s 7066
+ 7067 1
= 7068 4697
imp 7069 89
all 7070
imp 7071 89
+ 4702 7066
= 17 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7072 7078
imp 7079 89
imp 7080 89
imp 4694 7081
imp 7082 89
imp 7083 89
imp 313 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
= 174 1853
imp 7093 89
all 7094
imp 7095 89
imp 7096 2127
all 7097
all 7098
* 657 856
s 7100
+ 7101 1
s 1636
* 7103 5
s 7104
= 7102 7105
imp 7106 89
all 7107
imp 7108 89
* 1 7105
+ 7110 7100
= 17 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7109 7116
imp 7117 89
imp 7118 89
imp 7099 7119
imp 7120 89
imp 7121 89
imp 313 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
= 117 306
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 304 7135
imp 7136 89
= 333 1993
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 1992 7142
imp 7143 89
imp 5161 7144
imp 4691 7145
all 7146
all 7147
= 117 7073
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7072 7153
imp 7154 89
imp 7155 89
imp 7148 7156
imp 7157 89
imp 7158 89
imp 7137 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
spec 7128 5 1536
spec 7162 1 1536
= 236 5024
imp 7167 89
all 7168
imp 7169 89
+ 5029 51
= 132 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7170 7176
imp 7177 89
= 376 922
imp 7179 89
all 7180
imp 7181 89
= 376 1486
imp 7183 89
all 7184
imp 7185 89
s 3333
= 7 7187
imp 7188 89
all 7189
imp 7190 89
* 1 7187
+ 7192 5
= 333 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7191 7198
imp 7199 89
imp 7200 5021
imp 7186 7201
spec 7016 0 1536
spec 7202 51 7203
spec 397 333 1536
mp 7182 7204 7205
mp 7178 7206 1536
mp 313 1536 7207
= 5 657
imp 7209 89
* 337 333
s 7211
= 979 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 977
= 650 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
+ 337 1
= 7226 1636
imp 7227 89
all 7228
imp 7229 89
+ 5279 1
= 7231 1776
imp 7232 89
all 7233
imp 7234 89
* 5279 650
s 7236
= 7 7237
imp 7238 89
all 7239
imp 7240 89
* 1 7237
+ 7242 5
= 657 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7241 7248
imp 7249 89
* 5279 132
s 7251
= 7 7252
imp 7253 89
all 7254
imp 7255 89
* 1 7252
+ 7257 5
= 333 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7256 7263
imp 7264 89
imp 7250 7265
imp 7235 7266
* 1 823
imp 832 7013
imp 7096 7269
all 7270
spec 7271 6 1536
spec 7267 7268 7272
= 7231 6
imp 7274 89
all 7275
imp 7276 89
imp 3023 7277
spec 180 6 1536
spec 7278 657 7279
mp 1911 7280 1536
mp 7230 7273 7281
= 798 856
imp 7283 89
all 7284
imp 7285 89
* 449 650
s 7287
= 7 7288
imp 7289 89
all 7290
imp 7291 89
* 1 7288
+ 7293 5
= 657 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7292 7299
imp 7300 89
= 1988 7237
imp 7302 89
all 7303
imp 7304 89
+ 7242 1986
= 657 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
imp 7301 7313
imp 7286 7314
* 337 657
s 7316
= 2114 7317
imp 7318 89
all 7319
imp 7320 89
* 1 7317
+ 7322 2112
= 823 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7321 7328
imp 7329 89
imp 832 7330
imp 4726 7331
all 7332
spec 7333 5 1536
spec 7315 1 7334
mp 1911 7335 1536
all 7271
s 2111
= 174 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 866
all 7343
all 7344
= 798 1776
imp 7346 89
all 7347
imp 7348 89
imp 757 7301
imp 7349 7350
imp 7345 7351
s 4777
= 174 7353
imp 7354 89
all 7355
imp 7356 89
* 173 856
s 7358
= 7 7359
imp 7360 89
all 7361
imp 7362 89
* 1 7359
+ 7364 5
= 1852 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7363 7370
imp 7371 89
imp 7372 832
imp 7357 7373
all 7374
all 7375
imp 7013 832
imp 7096 7377
imp 7376 7378
all 7379
* 173 1852
s 7381
= 7 7382
imp 7383 89
all 7384
imp 7385 89
* 1 7382
+ 7387 5
= 2111 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7386 7393
imp 7394 89
imp 7395 865
imp 649 7396
all 7397
all 7398
imp 666 865
imp 873 7400
imp 7399 7401
all 7402
all 7403
* 173 2111
s 7405
= 7 7406
imp 7407 89
all 7408
imp 7409 89
* 1 7406
+ 7411 5
= 4777 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7410 7417
imp 7418 89
= 1852 659
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 656 7424
imp 7425 89
imp 7419 7426
imp 649 7427
all 7428
all 7429
= 823 776
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 774 7435
imp 7436 89
imp 7437 7372
imp 873 7438
imp 7430 7439
all 7440
all 7441
all 7442
* 173 4777
s 7444
= 7 7445
imp 7446 89
all 7447
imp 7448 89
* 1 7445
+ 7450 5
= 6322 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7449 7456
imp 7457 89
imp 7458 666
imp 649 7459
all 7460
all 7461
imp 880 7395
imp 873 7463
imp 7462 7464
all 7465
all 7466
all 7467
all 7468
= 6392 858
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 855 7474
imp 7475 89
imp 7476 666
imp 649 7477
all 7478
all 7479
= 4777 659
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 656 7485
imp 7486 89
imp 880 7487
imp 873 7488
imp 7480 7489
all 7490
all 7491
all 7492
all 7493
all 7494
spec 889 333 1536
spec 7495 132 7496
spec 7469 117 7497
spec 7443 17 7498
spec 7404 1486 7499
spec 7380 5 7500
spec 7352 1 7501
mp 7337 7502 1536
mp 4578 7503 1536
mp 332 7504 1536
mp 7013 7336 7505
mp 7225 7282 7506
intro 7507
= 25 823
imp 7509 89
all 7510
imp 7511 89
imp 3004 3023
imp 126 7513
spec 215 5 1536
spec 7514 657 7515
spec 6929 657 6930
mp 4578 7517 1536
mp 7512 7516 7518
mp 7210 7519 1536
mp 1911 7508 7520
mp 991 1536 7521
intro 7522
* 17 1852
s 7524
+ 7525 1
s 6
* 7527 132
s 7528
= 7526 7529
imp 7530 89
all 7531
imp 7532 89
* 1 7529
+ 7534 7524
= 333 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7533 7540
imp 7541 89
subst 1065 5 657 1536 2792
s 1776
* 7544 132
s 7545
= 1988 7546
imp 7547 89
all 7548
imp 7549 89
* 1 7546
+ 7551 1986
= 333 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7550 7557
imp 7558 89
* 1636 117
s 7560
= 7 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 5
= 132 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
= 1487 7561
imp 7575 89
all 7576
imp 7577 89
+ 7566 657
= 132 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7578 7584
imp 7585 89
* 1776 132
s 7587
= 1637 7588
imp 7589 89
all 7590
imp 7591 89
* 1 7588
+ 7593 823
= 333 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
= 7 7588
imp 7602 89
all 7603
imp 7604 89
+ 7593 5
= 333 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
= 657 1
imp 7613 7614
imp 7601 7615
* 1853 333
s 7617
= 174 7618
imp 7619 89
all 7620
imp 7621 89
* 1 7618
+ 7623 17
= 650 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7622 7629
imp 7630 89
= 7 7618
imp 7632 89
all 7633
imp 7634 89
+ 7623 5
= 650 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
imp 7643 109
imp 7631 7644
all 7645
= 174 7288
imp 7647 89
all 7648
imp 7649 89
+ 7293 17
= 657 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7650 7656
imp 7657 89
imp 7301 109
imp 7658 7659
all 7660
all 7661
= 823 604
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 602 7667
imp 7668 89
= 823 750
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 749 7674
imp 7675 89
imp 7676 109
imp 7669 7677
all 7678
all 7679
all 7680
spec 763 117 1536
spec 7681 17 7682
spec 7662 657 7683
spec 7646 650 7684
spec 7616 1 7685
* 1636 333
s 7687
= 1487 7688
imp 7689 89
all 7690
imp 7691 89
* 1 7688
+ 7693 657
= 650 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7692 7699
imp 7700 89
= 1637 1636
imp 7702 89
all 7703
imp 7704 89
= 1777 1776
imp 7706 89
all 7707
imp 7708 89
* 1776 650
s 7710
= 7 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 5
= 657 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
imp 7724 7613
imp 7709 7725
spec 7271 657 1536
spec 7726 650 7727
spec 97 1486 1536
mp 7705 7728 7729
mp 7701 7730 1536
mp 7586 7686 7731
= 174 567
imp 7733 89
all 7734
imp 7735 89
* 1 567
+ 7737 17
= 333 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7736 7743
imp 7744 89
subst 7745 5 657 1536 1536
mp 7574 7732 7746
subst 7559 650 1 7747 1536
subst 7542 657 5 7543 7748
mp 991 1536 7749
intro 7750
mp 7210 7523 7751
intro 7752
dne 7753
intro 7754
intro 7755
gen 7756
gen 7757
mp 4581 1536 7758
mp 6988 7759 1536
intro 7760
mp 6991 7208 7761
intro 7762
mp 6994 7166 7763
intro 7764
mp 7164 7165 7765
intro 7766
intro 7767
mp 7017 1536 1536
intro 7769
intro 7770
mp 7019 1536 7771
intro 7772
dne 7773
mp 7017 7768 7774
intro 7775
mp 6988 1536 1536
intro 7777
intro 7778
mp 7019 1536 7779
intro 7780
dne 7781
mp 6988 7776 7782
intro 7783
mp 7020 7784 1536
mp 7130 1536 7785
intro 7786
gen 7787
mp 7022 1536 7788
intro 7789
dne 7790
mp 7092 1536 7791
intro 7792
gen 7793
mp 7025 7065 7794
intro 7795
dne 7796
intro 7797
mp 812 1536 1536
intro 7799
intro 7800
mp 911 1536 7801
intro 7802
dne 7803
mp 812 7798 7804
intro 7805
mp 909 1536 1536
intro 7807
intro 7808
mp 911 1536 7809
intro 7810
dne 7811
mp 909 7806 7812
intro 7813
mp 912 1536 1536
intro 7815
intro 7816
mp 914 1536 7817
intro 7818
dne 7819
mp 912 7814 7820
intro 7821
mp 914 1536 5106
intro 7823
dne 7824
mp 313 7822 7825
intro 7826
mp 915 7827 1536
mp 7000 1536 7828
intro 7829
gen 7830
mp 917 1536 7831
intro 7832
dne 7833
mp 6973 1536 7834
intro 7835
gen 7836
mp 920 1536 7837
intro 7838
dne 7839
intro 7840
gen 7841
gen 7842
gen 7843
mp 964 6946 7844
intro 7845
* 449 657
s 7847
= 7 7848
imp 7849 89
all 7850
imp 7851 89
* 1 7848
+ 7853 5
= 823 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7852 7859
imp 7860 89
imp 7861 89
all 7862
imp 865 89
all 7864
imp 7865 89
= 1852 325
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 323 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
all 7876
spec 486 650 1536
spec 7877 333 7878
spec 7866 5 7879
= 174 7848
imp 7881 89
all 7882
imp 7883 89
+ 7853 17
= 823 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7884 7890
imp 7891 89
* 370 823
s 7893
= 7 7894
imp 7895 89
all 7896
imp 7897 89
* 1 7894
+ 7899 5
= 856 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7898 7905
imp 7906 89
* 370 650
s 7908
= 174 7909
imp 7910 89
all 7911
imp 7912 89
* 1 7909
+ 7914 17
= 657 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7913 7920
imp 7921 89
= 7 7909
imp 7923 89
all 7924
imp 7925 89
+ 7914 5
= 657 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7926 7932
imp 7933 89
imp 7934 109
imp 7922 7935
* 696 657
s 7937
= 174 7938
imp 7939 89
all 7940
imp 7941 89
* 1 7938
+ 7943 17
= 823 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7942 7949
imp 7950 89
= 7 7938
imp 7952 89
all 7953
imp 7954 89
+ 7943 5
= 823 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7955 7961
imp 7962 89
imp 7963 109
imp 7951 7964
all 7965
* 449 823
s 7967
= 174 7968
imp 7969 89
all 7970
imp 7971 89
* 1 7968
+ 7973 17
= 856 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7972 7979
imp 7980 89
= 7 7968
imp 7982 89
all 7983
imp 7984 89
+ 7973 5
= 856 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7985 7991
imp 7992 89
imp 7993 109
imp 7981 7994
all 7995
all 7996
= 1852 604
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 602 8002
imp 8003 89
= 1852 750
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 749 8009
imp 8010 89
imp 8011 109
imp 8004 8012
all 8013
all 8014
all 8015
spec 763 333 1536
spec 8016 132 8017
spec 7997 17 8018
spec 7966 1 8019
spec 7936 5 8020
= 798 132
imp 8022 89
all 8023
imp 8024 89
= 371 333
imp 8026 89
all 8027
imp 8028 89
imp 7907 7934
imp 8029 8030
imp 816 7373
all 8032
spec 8033 17 1536
spec 8031 1 8034
mp 8025 8035 1536
mp 7861 8036 1536
mp 5278 8021 8037
mp 5462 8038 1536
subst 7907 1 5 8039 1536
mp 7892 1536 8040
intro 8041
gen 8042
mp 7863 7880 8043
intro 8044
dne 8045
intro 8046
intro 8047
intro 8048
gen 8049
gen 8050
gen 8051
gen 8052
gen 8053
gen 8054
gen 8055
mp 890 7846 8056
intro 8057
imp 514 244
imp 402 8059
all 8060
+ 333 17
+ 8062 1
= 8063 5
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 8061 8068
imp 8069 89
imp 8070 89
imp 402 8071
imp 8072 89
imp 8073 89
all 8074
+ 650 117
+ 8076 1
= 8077 5
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 437 8082
imp 8083 89
imp 8084 89
imp 402 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
spec 447 118 1536
spec 8090 5 8091
imp 865 332
imp 976 8093
all 8094
all 8095
imp 8096 89
imp 1249 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 832 783
imp 816 8106
all 8107
all 8108
imp 8109 89
all 8110
imp 1485 244
imp 402 8112
all 8113
imp 865 783
imp 976 8115
all 8116
all 8117
imp 8118 89
all 8119
imp 8120 89
imp 3854 8121
imp 8114 8122
imp 402 8123
= 3923 5
imp 8125 89
all 8126
imp 8127 89
imp 7372 783
imp 649 8129
all 8130
all 8131
imp 8132 89
all 8133
imp 8134 89
imp 8128 8135
imp 437 8136
imp 402 8137
all 8138
= 2111 659
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 656 8144
imp 8145 89
imp 8146 783
imp 649 8147
all 8148
all 8149
imp 8150 89
all 8151
imp 8152 89
imp 5329 8153
imp 437 8154
imp 402 8155
all 8156
all 8157
spec 796 132 1536
spec 8158 117 8159
spec 8139 17 8160
spec 8124 1 8161
mp 402 8162 1536
mp 8061 8163 1536
= 1974 8062
imp 8165 89
all 8166
imp 8167 89
= 2103 8076
imp 8169 89
all 8170
imp 8171 89
imp 8081 3854
imp 8172 8173
= 3923 17
imp 8175 89
all 8176
imp 8177 89
imp 113 8128
imp 8178 8179
all 8180
+ 132 5
spec 130 132 1536
spec 8181 8182 8183
spec 8174 1 8184
= 8182 8182
spec 8166 5 1536
refl 8182
law 8188
mp 8186 8187 8189
intro 8190
mp 8168 8185 8191
mp 8067 8192 1536
mp 2890 8164 8193
= 1323 1916
imp 8195 89
all 8196
imp 8197 89
+ 1921 333
= 17 8199
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 8198 8204
imp 8205 89
imp 7372 332
imp 1911 8207
all 8208
all 8209
imp 8210 89
imp 8206 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
* 696 117
s 8220
= 371 8221
imp 8222 89
all 8223
imp 8224 89
* 1 8221
+ 8226 132
= 5 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8225 8232
imp 8233 89
= 132 7006
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 7004 8239
imp 8240 89
= 117 7006
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 7004 8246
imp 8247 89
imp 8241 8248
imp 976 8249
all 8250
all 8251
imp 8252 89
imp 8234 8253
imp 8254 89
imp 8255 89
all 8256
imp 1485 248
imp 402 8258
all 8259
imp 1635 269
imp 402 8261
all 8262
* 922 132
s 8264
= 174 8265
imp 8266 89
all 8267
imp 8268 89
* 1 8265
+ 8270 17
= 5 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8269 8276
imp 8277 89
= 333 659
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 656 8283
imp 8284 89
imp 8285 673
imp 1911 8286
all 8287
all 8288
imp 8289 89
imp 8278 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 434 8295
imp 8263 8296
imp 635 8297
imp 434 518
imp 402 8299
all 8300
= 5 5455
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 5454 8306
imp 8307 89
= 650 825
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 822 8313
imp 8314 89
= 117 825
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 822 8320
imp 8321 89
imp 8315 8322
imp 649 8323
all 8324
all 8325
imp 8326 89
imp 8308 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 514 8332
imp 8301 8333
imp 510 8334
all 8335
spec 689 1 1536
spec 688 5 8337
spec 8336 117 8338
spec 8298 17 8339
mp 380 8340 1536
mp 8260 8341 1536
= 8077 17
imp 8343 89
all 8344
imp 8345 89
= 118 8076
imp 8347 89
all 8348
imp 8349 89
+ 657 132
= 133 8351
imp 8352 89
all 8353
imp 8354 89
+ 8351 1
= 8356 5
imp 8357 89
all 8358
imp 8359 89
imp 8360 768
imp 8355 8361
spec 2893 8062 2894
spec 8362 5 8363
+ 17 333
= 8365 8062
spec 8348 333 1536
spec 3694 333 3695
mp 8366 8367 8368
intro 8369
mp 8350 8364 8370
mp 8346 8371 1536
mp 122 8342 8372
= 1538 2006
imp 8374 89
all 8375
imp 8376 89
+ 2011 650
= 17 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8377 8383
imp 8384 89
imp 7395 332
imp 1985 8386
all 8387
all 8388
imp 8389 89
imp 8385 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
spec 8396 1 1536
imp 865 8248
imp 976 8400
all 8401
all 8402
imp 8403 89
imp 8234 8404
imp 8405 89
spec 8214 17 1536
mp 8234 1536 1536
= 333 7294
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 7292 8413
imp 8414 89
= 132 7294
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 7292 8420
imp 8421 89
imp 8415 8422
imp 5324 8423
= 333 825
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 822 8429
imp 8430 89
imp 8315 8431
imp 1985 8432
all 8433
spec 8434 5 1536
spec 8424 1 8435
mp 976 8436 1536
* 449 856
s 8438
= 7 8439
imp 8440 89
all 8441
imp 8442 89
* 1 8439
+ 8444 5
= 1852 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8443 8450
imp 8451 89
imp 8452 8415
imp 5324 8453
imp 7395 8315
imp 1985 8455
all 8456
spec 8457 5 1536
spec 8454 1 8458
mp 976 8459 1536
mp 865 8460 1536
mp 8241 8437 8461
intro 8462
intro 8463
gen 8464
gen 8465
mp 8403 8408 8466
intro 8467
mp 8406 8407 8468
intro 8469
mp 8216 8399 8470
intro 8471
intro 8472
mp 8252 1536 1536
intro 8474
intro 8475
mp 8254 1536 8476
intro 8477
dne 8478
mp 8252 8473 8479
intro 8480
intro 8408
intro 8482
mp 8254 1536 8483
intro 8484
dne 8485
mp 8234 8481 8486
intro 8487
mp 8255 8488 1536
mp 8398 1536 8489
intro 8490
gen 8491
mp 8257 8373 8492
intro 8493
dne 8494
mp 8219 1536 8495
intro 8496
gen 8497
mp 8111 8194 8498
intro 8499
dne 8500
intro 8501
mp 8067 1536 1536
intro 8503
intro 8504
mp 8069 1536 8505
intro 8506
dne 8507
mp 8067 8502 8508
intro 8509
mp 8061 1536 1536
intro 8511
intro 8512
mp 8069 1536 8513
intro 8514
dne 8515
mp 8061 8510 8516
intro 8517
mp 8070 1536 1536
intro 8519
intro 8520
mp 8072 1536 8521
intro 8522
dne 8523
mp 8070 8518 8524
intro 8525
mp 402 1536 1536
intro 8527
intro 8528
mp 8072 1536 8529
intro 8530
dne 8531
mp 402 8526 8532
intro 8533
mp 8073 8534 1536
mp 8105 1536 8535
intro 8536
gen 8537
mp 8075 8092 8538
intro 8539
dne 8540
gen 8541
gen 8542
gen 8543
gen 8544
mp 849 8058 8545
intro 8546
= 174 132
imp 8548 89
all 8549
imp 8550 89
imp 832 8248
imp 8551 8552
all 8553
all 8554
imp 8555 89
all 8556
imp 8557 89
imp 434 8558
all 8559
spec 8559 5 1536
mp 3352 8561 3386
intro 8562
= 174 370
imp 8564 89
all 8565
imp 8566 89
imp 8567 8552
all 8568
all 8569
imp 8570 89
all 8571
imp 8572 89
imp 565 8573
imp 8559 8574
all 8575
imp 317 784
all 8577
all 8578
imp 8579 89
all 8580
imp 8581 89
imp 3479 8582
ind 8559
= 0 325
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 323 8589
imp 8590 89
imp 7013 8591
imp 317 8592
all 8593
all 8594
spec 8580 0 1536
= 174 17
imp 8597 89
all 8598
imp 8599 89
spec 186 5 1536
= 798 0
imp 8602 89
all 8603
imp 8604 89
imp 102 3023
imp 8605 8606
spec 5342 0 5343
spec 8607 5 8608
mp 317 8609 1536
spec 102 5 1536
mp 3479 8610 8611
mp 8600 8601 8612
intro 8613
dne 8614
intro 8615
intro 8616
gen 8617
gen 8618
mp 8595 8596 8619
intro 8620
intro 8621
mp 8583 8584 8622
mp 434 1536 1536
= 174 696
imp 8625 89
all 8626
imp 8627 89
imp 865 673
imp 8628 8629
all 8630
all 8631
imp 8632 89
all 8633
imp 8634 89
imp 7301 89
all 8636
imp 832 89
all 8638
imp 8639 89
= 856 325
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 323 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
all 8650
spec 486 333 1536
spec 8651 132 8652
spec 8640 5 8653
imp 7372 8322
imp 926 8655
all 8656
all 8657
imp 8658 89
all 8659
imp 8660 89
* 370 333
s 8662
= 174 8663
imp 8664 89
all 8665
imp 8666 89
* 1 8663
+ 8668 17
= 5 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8667 8674
imp 8675 89
imp 8431 8322
imp 816 8677
all 8678
all 8679
imp 8680 89
imp 8676 8681
imp 8682 89
imp 8683 89
all 8684
imp 1485 1743
imp 402 8686
all 8687
* 696 650
s 8689
= 174 8690
imp 8691 89
all 8692
imp 8693 89
* 1 8690
+ 8695 17
= 5 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 8694 8701
imp 8702 89
= 650 858
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 855 8708
imp 8709 89
= 117 858
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 855 8715
imp 8716 89
imp 8710 8717
imp 976 8718
all 8719
all 8720
imp 8721 89
imp 8703 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 1485 8727
imp 8688 8728
imp 3362 8729
= 376 650
imp 8731 89
all 8732
imp 8733 89
imp 434 1833
imp 402 8735
all 8736
= 5 7885
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 7884 8742
imp 8743 89
= 657 7365
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 7363 8749
imp 8750 89
= 117 7365
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 7363 8756
imp 8757 89
imp 8751 8758
imp 649 8759
all 8760
all 8761
imp 8762 89
imp 8744 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 1635 8768
imp 8737 8769
imp 8734 8770
all 8771
= 823 659
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 656 8777
imp 8778 89
imp 8779 673
imp 649 8780
all 8781
all 8782
imp 8783 89
imp 645 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 434 8789
imp 638 8790
imp 635 8791
all 8792
all 8793
spec 689 5 1536
spec 8794 117 8795
spec 8772 17 8796
spec 8730 1 8797
mp 510 8798 1536
imp 1775 1743
imp 402 8800
spec 8801 1 1536
mp 402 8802 1536
= 133 650
imp 8804 89
all 8805
imp 8806 89
= 25 333
imp 8808 89
all 8809
imp 8810 89
imp 2890 113
imp 8811 8812
spec 130 1 1536
spec 129 117 8814
spec 8813 333 8815
mp 514 8816 1536
mp 8807 8817 1536
mp 1635 8803 8818
intro 8819
intro 8820
gen 8821
mp 521 8799 8822
= 3923 132
imp 8824 89
all 8825
imp 8826 89
imp 5329 113
imp 7512 8828
spec 129 650 8814
spec 8829 117 8830
* 370 657
s 8832
= 7 8833
imp 8834 89
all 8835
imp 8836 89
* 1 8833
+ 8838 5
= 823 8839
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 8837 8844
imp 8845 89
imp 8846 1851
= 8 856
imp 8848 89
all 8849
imp 8850 89
imp 865 8851
all 8852
= 8 1852
imp 8854 89
all 8855
imp 8856 89
imp 7873 8857
all 8858
all 8859
spec 694 650 1536
spec 8860 333 8861
spec 8853 17 8862
spec 8847 1 8863
mp 7301 8864 1536
mp 1775 8831 8865
mp 8827 8866 1536
mp 514 8823 8867
imp 7395 8717
imp 3501 8869
all 8870
all 8871
imp 8872 89
all 8873
imp 8874 89
spec 8873 1 1536
= 5 333
imp 8877 89
= 798 657
imp 8879 89
all 8880
imp 8881 89
= 650 7986
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 7985 8887
imp 8888 89
= 132 7986
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 7985 8894
imp 8895 89
imp 8889 8896
imp 8882 8897
= 333 7365
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 7363 8903
imp 8904 89
imp 8751 8905
imp 1911 8906
all 8907
spec 8908 5 1536
spec 8898 1 8909
mp 816 8910 1536
* 449 1852
s 8912
= 7 8913
imp 8914 89
all 8915
imp 8916 89
* 1 8913
+ 8918 5
= 2111 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8917 8924
imp 8925 89
imp 8926 8889
imp 8882 8927
imp 7419 8751
imp 1911 8929
all 8930
spec 8931 5 1536
spec 8928 1 8932
mp 816 8933 1536
mp 7372 8934 1536
mp 8431 8911 8935
intro 8936
= 25 650
imp 8938 89
all 8939
imp 8940 89
spec 7514 333 7515
spec 6929 333 6930
mp 926 8943 1536
mp 8941 8942 8944
mp 8878 8945 1536
mp 816 8937 8946
mp 8322 1536 8947
intro 8948
* 6 823
s 8950
= 174 8951
imp 8952 89
all 8953
imp 8954 89
* 1 8951
+ 8956 17
= 132 8957
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8955 8962
imp 8963 89
subst 1065 5 333 1536 2792
* 922 856
s 8966
= 7 8967
imp 8968 89
all 8969
imp 8970 89
* 1 8967
+ 8972 5
= 1852 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8971 8978
imp 8979 89
* 1486 823
s 8981
= 7 8982
imp 8983 89
all 8984
imp 8985 89
* 1 8982
+ 8987 5
= 132 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8986 8993
imp 8994 89
= 371 8967
imp 8996 89
all 8997
imp 8998 89
+ 8972 132
= 1852 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8999 9005
imp 9006 89
* 1486 1852
s 9008
= 1323 9009
imp 9010 89
all 9011
imp 9012 89
* 1 9009
+ 9014 333
= 2111 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9013 9020
imp 9021 89
= 7 9009
imp 9023 89
all 9024
imp 9025 89
+ 9014 5
= 2111 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9026 9032
imp 9033 89
imp 9034 3870
imp 9022 9035
* 1636 2111
s 9037
= 174 9038
imp 9039 89
all 9040
imp 9041 89
* 1 9038
+ 9043 17
= 4777 9044
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
imp 9042 9049
imp 9050 89
= 7 9038
imp 9052 89
all 9053
imp 9054 89
+ 9043 5
= 4777 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9055 9061
imp 9062 89
imp 9063 109
imp 9051 9064
all 9065
* 449 4777
s 9067
= 174 9068
imp 9069 89
all 9070
imp 9071 89
* 1 9068
+ 9073 17
= 6322 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 9072 9079
imp 9080 89
= 7 9068
imp 9082 89
all 9083
imp 9084 89
+ 9073 5
= 6322 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 9085 9091
imp 9092 89
imp 9093 109
imp 9081 9094
all 9095
all 9096
= 6392 604
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 602 9102
imp 9103 89
= 6392 750
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 749 9109
imp 9110 89
imp 9111 109
imp 9104 9112
all 9113
all 9114
all 9115
spec 763 856 1536
spec 9116 823 9117
spec 9097 333 9118
spec 9066 117 9119
spec 9036 1 9120
mp 9007 9121 1536
mp 8980 9122 1536
subst 8995 117 1 9123 1536
intro 9124
* 6 1852
s 9126
= 174 9127
imp 9128 89
all 9129
imp 9130 89
* 1 9127
+ 9132 17
= 2111 9133
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 9131 9138
imp 9139 89
refl 333
law 9141
subst 2287 333 5 8965 9142
subst 9140 5 333 9143 1536
mp 8980 9125 9144
subst 8964 333 5 8965 9145
mp 8322 1536 9146
intro 9147
mp 8878 8949 9148
intro 9149
dne 9150
intro 9151
intro 9152
gen 9153
gen 9154
mp 8658 8876 9155
intro 9156
intro 9157
mp 8680 1536 1536
intro 9159
intro 9160
mp 8682 1536 9161
intro 9162
dne 9163
mp 8680 9158 9164
intro 9165
mp 8676 1536 1536
intro 9167
intro 9168
mp 8682 1536 9169
intro 9170
dne 9171
mp 8676 9166 9172
intro 9173
mp 8683 9174 1536
mp 8875 1536 9175
intro 9176
gen 9177
mp 8685 8868 9178
intro 9179
dne 9180
mp 8661 1536 9181
intro 9182
gen 9183
mp 8637 8654 9184
intro 9185
dne 9186
mp 8635 1536 9187
intro 9188
gen 9189
mp 8557 8624 9190
intro 9191
dne 9192
intro 9193
= 25 173
imp 9195 89
all 9196
imp 9197 89
imp 191 113
imp 9198 9199
spec 129 198 8814
spec 9200 17 9201
spec 107 1 1536
mp 107 9202 9203
mp 565 9204 1536
mp 434 9194 9205
intro 9206
intro 9207
gen 9208
mp 8576 8623 9209
mp 8560 8563 9210
intro 9211
intro 9212
intro 9213
gen 9214
gen 9215
gen 9216
gen 9217
mp 797 8547 9218
intro 9219
+ 612 5
= 9221 333
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 749 9226
imp 9227 89
+ 612 17
= 9229 333
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 602 9234
imp 9235 89
= 798 8663
imp 9237 89
all 9238
imp 9239 89
* 8663 1
+ 9241 117
= 9242 650
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 9240 9247
imp 9248 89
= 7 8663
imp 9250 89
all 9251
imp 9252 89
+ 9241 5
= 9254 650
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9253 9259
imp 9260 89
imp 9261 2916
imp 9249 9262
* 8690 1
+ 9264 17
= 9265 657
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 8694 9270
imp 9271 89
= 7 8690
imp 9273 89
all 9274
imp 9275 89
+ 9264 5
= 9277 657
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 9276 9282
imp 9283 89
imp 9284 109
imp 9272 9285
all 9286
= 720 823
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 719 9292
imp 9293 89
= 455 823
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 453 9299
imp 9300 89
imp 9301 109
imp 9294 9302
all 9303
all 9304
spec 739 132 1536
spec 9305 318 9306
spec 9287 5 9307
spec 9263 1 9308
+ 8668 5
= 650 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9253 9315
imp 9316 89
imp 9317 9261
* 652 1
+ 9319 5
= 9320 657
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 656 9325
imp 9326 89
imp 666 9327
all 9328
= 823 325
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 323 9334
imp 9335 89
= 469 823
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 323 9341
imp 9342 89
imp 9336 9343
all 9344
all 9345
spec 744 132 1536
spec 9346 117 9347
spec 9329 17 9348
spec 9318 5 9349
mp 611 9350 1536
mp 9236 9309 9351
spec 9318 1 9349
mp 757 9353 1536
mp 9228 9352 9354
intro 9355
intro 9356
gen 9357
gen 9358
gen 9359
gen 9360
gen 9361
mp 764 9220 9362
intro 9363
mp 323 1536 1536
intro 9365
intro 9366
mp 331 1536 9367
intro 9368
dne 9369
mp 323 1536 9370
mp 329 1536 1536
intro 9372
intro 9373
mp 331 1536 9374
intro 9375
dne 9376
spec 9231 1 1536
* 570 5
+ 9379 17
= 9380 1
refl 132
law 9382
subst 2096 132 325 1536 9383
= 9380 42
= 612 603
spec 66 319 1536
spec 9386 1 9387
refl 469
law 9389
subst 9385 468 324 9388 9390
subst 9381 325 132 9384 9391
mp 470 9378 9392
intro 9393
mp 9233 1536 9394
intro 9395
gen 9396
mp 328 9377 9397
intro 9398
dne 9399
mp 473 9371 9400
intro 9401
intro 9402
gen 9403
gen 9404
gen 9405
gen 9406
mp 745 9364 9407
intro 9408
imp 706 89
all 9410
+ 701 17
= 702 9412
= 3644 3693
= 132 117
imp 9414 9415
+ 1 333
= 9417 13
= 333 5
imp 9418 9419
all 9420
spec 46 117 1536
spec 9421 17 9422
spec 9416 701 9423
+ 5138 132
= 9425 1
= 650 1
* 696 1
+ 9428 117
+ 5138 117
= 9429 9430
imp 434 2916
imp 126 9432
spec 219 5 1536
spec 9433 1 9434
= 798 696
imp 9436 89
all 9437
imp 9438 89
= 371 922
imp 9440 89
all 9441
imp 9442 89
+ 996 117
= 9444 650
+ 9428 132
= 9446 650
imp 9447 209
imp 9445 9448
imp 9443 9449
= 1323 1486
imp 9451 89
all 9452
imp 9453 89
+ 1915 132
= 9455 657
* 922 1
+ 9457 333
= 9458 657
imp 9459 209
imp 9456 9460
imp 9454 9461
all 9462
= 1538 1636
imp 9464 89
all 9465
imp 9466 89
+ 2005 333
= 9468 823
* 1486 1
+ 9470 17
= 9471 823
imp 9472 209
imp 9469 9473
imp 9467 9474
all 9475
all 9476
= 371 1776
imp 9478 89
all 9479
imp 9480 89
+ 4730 117
= 9482 856
* 1636 1
+ 9484 17
= 9485 856
imp 9486 209
imp 9483 9487
imp 9481 9488
all 9489
all 9490
all 9491
= 702 1852
= 705 1852
imp 9494 209
imp 9493 9495
imp 700 9496
all 9497
all 9498
all 9499
all 9500
spec 714 333 1536
spec 9501 132 9502
spec 9492 17 9503
spec 9477 117 9504
spec 9463 1 9505
spec 9450 5 9506
mp 9439 9507 1536
mp 706 9508 1536
mp 703 9509 1536
mp 113 9435 9510
= 1323 922
imp 9512 89
all 9513
imp 9514 89
= 9425 650
= 9429 650
imp 9517 434
imp 9516 9518
imp 9515 9519
= 1538 1486
imp 9521 89
all 9522
imp 9523 89
+ 1915 333
= 9525 657
+ 9457 132
= 9527 657
imp 9528 209
imp 9526 9529
imp 9524 9530
all 9531
= 1487 1636
imp 9533 89
all 9534
imp 9535 89
+ 2005 650
= 9537 823
imp 9538 9473
imp 9536 9539
all 9540
all 9541
spec 9492 117 9503
spec 9542 17 9543
spec 9532 5 9544
spec 9520 1 9545
mp 700 9546 1536
mp 703 9547 1536
mp 706 9548 1536
mp 209 9511 9549
subst 1065 5 1 9550 2792
subst 1379 1 5 9551 3491
refl 9412
law 9553
subst 9431 5 1 9552 9554
= 1 9444
refl 705
law 9557
subst 9556 705 333 1536 9558
subst 9427 705 9412 9555 9559
subst 9426 333 9412 9560 1536
mp 9413 9424 9561
mp 4822 1536 9562
intro 9563
gen 9564
mp 9411 1536 9565
intro 9566
dne 9567
mp 37 1536 9568
intro 9569
gen 9570
mp 723 1536 9571
intro 9572
dne 9573
intro 9574
mp 731 1536 1536
intro 9576
intro 9577
mp 733 1536 9578
intro 9579
dne 9580
mp 731 9575 9581
intro 9582
mp 453 1536 1536
intro 9584
intro 9585
mp 733 1536 9586
intro 9587
dne 9588
mp 453 9583 9589
intro 9590
mp 734 9591 1536
intro 9592
mp 724 1536 1536
intro 9594
intro 9595
mp 726 1536 9596
intro 9597
dne 9598
mp 724 9593 9599
intro 9600
mp 719 1536 1536
intro 9602
intro 9603
mp 726 1536 9604
intro 9605
dne 9606
mp 719 9601 9607
intro 9608
mp 727 9609 1536
intro 9610
intro 9611
gen 9612
gen 9613
gen 9614
gen 9615
mp 740 9409 9616
intro 9617
s 9425
+ 9619 1
= 9620 9425
imp 9621 89
all 9622
imp 9623 89
spec 186 702 1536
+ 9444 1
= 9626 9425
imp 9627 89
all 9628
imp 9629 89
= 9620 9444
imp 9631 89
all 9632
imp 9633 89
+ 5500 333
s 9635
+ 9636 1
* 922 17
+ 9638 132
= 9637 9639
imp 9640 89
all 9641
imp 9642 89
+ 9639 1
= 9644 5
imp 9645 89
all 9646
imp 9647 89
= 9637 5
imp 9649 89
all 9650
imp 9651 89
imp 9648 9652
imp 9643 9653
* 1486 132
+ 9655 650
s 9656
+ 9657 1
= 9658 17
imp 9659 89
all 9660
imp 9661 89
= 9658 5
imp 9663 89
all 9664
imp 9665 89
imp 113 9666
imp 9662 9667
all 9668
s 702
spec 130 9670 1536
spec 9669 705 9671
spec 9654 702 9672
+ 5138 696
+ 9674 1
= 9675 9444
imp 9676 89
all 9677
imp 9678 89
= 9620 9674
imp 9680 89
all 9681
imp 9682 89
+ 5500 922
= 9637 9684
imp 9685 89
all 9686
imp 9687 89
+ 9684 1
= 9689 5
imp 9690 89
all 9691
imp 9692 89
imp 9693 9652
imp 9688 9694
+ 701 370
spec 9669 9696 9671
spec 9695 705 9697
+ 5138 370
+ 9699 1
= 9700 9674
imp 9701 89
all 9702
imp 9703 89
= 9620 9699
imp 9705 89
all 9706
imp 9707 89
+ 5500 696
= 9637 9709
imp 9710 89
all 9711
imp 9712 89
+ 9709 1
= 9714 5
imp 9715 89
all 9716
imp 9717 89
imp 9718 9652
imp 9713 9719
+ 701 449
spec 9669 9721 9671
spec 9720 9696 9722
= 9670 9721
= 9619 1
imp 9725 9652
spec 115 9670 1536
spec 9726 9721 9727
= 1 9699
addS 701 117
law 9730
refl 9721
law 9732
subst 9729 9721 9670 9731 9733
mp 9724 9728 9734
mp 9708 9723 9735
+ 5138 1
= 9737 5138
imp 9738 89
all 9739
imp 9740 89
+ 5500 1
= 9742 5500
imp 9743 89
all 9744
imp 9745 89
= 1323 5
imp 9747 89
all 9748
imp 9749 89
+ 5500 5
= 9714 9751
imp 9752 89
all 9753
imp 9754 89
imp 9750 9755
imp 9746 9756
+ 9655 1
= 9758 9655
imp 9759 89
all 9760
imp 9761 89
+ 9655 17
+ 9763 1
+ 9655 5
= 9764 9765
imp 9766 89
all 9767
imp 9768 89
imp 113 9769
imp 9762 9770
all 9771
+ 7687 1
= 9773 117
imp 9774 89
all 9775
imp 9776 89
+ 7687 17
+ 9778 1
= 9779 140
imp 9780 89
all 9781
imp 9782 89
imp 113 9783
imp 9777 9784
all 9785
all 9786
spec 149 701 1536
spec 9787 701 9788
spec 9772 449 9789
spec 9757 370 9790
spec 97 701 1536
mp 9741 9791 9792
mp 700 9793 1536
mp 9704 9736 9794
mp 9683 9698 9795
+ 996 1
= 9797 9444
imp 9798 89
all 9799
imp 9800 89
= 9675 996
imp 9802 89
all 9803
imp 9804 89
= 9689 9638
imp 9806 89
all 9807
imp 9808 89
+ 9638 1
= 9810 5
imp 9811 89
all 9812
imp 9813 89
imp 9814 9693
imp 9809 9815
+ 9655 1486
+ 9817 1
= 9818 17
imp 9819 89
all 9820
imp 9821 89
= 9818 5
imp 9823 89
all 9824
imp 9825 89
imp 113 9826
imp 9822 9827
all 9828
spec 130 9696 1536
spec 9829 704 9830
spec 9816 705 9831
* 696 173
+ 9833 1
= 9834 996
imp 9835 89
all 9836
imp 9837 89
= 9675 9833
imp 9839 89
all 9840
imp 9841 89
* 922 449
= 9689 9843
imp 9844 89
all 9845
imp 9846 89
+ 9843 1
= 9848 5
imp 9849 89
all 9850
imp 9851 89
imp 9852 9693
imp 9847 9853
* 370 6
spec 9829 9855 9830
spec 9854 704 9856
= 9696 9855
= 9674 1
imp 9859 9693
spec 115 9696 1536
spec 9860 9855 9861
= 1 9833
mulS 370 5
law 9864
refl 9855
law 9866
subst 9863 9855 9696 9865 9867
mp 9858 9862 9868
mp 9842 9857 9869
= 9848 1915
imp 9871 89
all 9872
imp 9873 89
imp 3023 9874
imp 5499 9875
= 1487 1486
imp 9877 89
all 9878
imp 9879 89
* 1486 17
+ 9881 1
= 9882 2005
imp 9883 89
all 9884
imp 9885 89
imp 113 9886
imp 9880 9887
all 9888
= 1637 117
imp 9890 89
all 9891
imp 9892 89
* 1636 17
+ 9894 1
= 9895 153
imp 9896 89
all 9897
imp 9898 89
imp 113 9899
imp 9893 9900
all 9901
all 9902
spec 162 370 1536
spec 9903 370 9904
spec 9889 6 9905
spec 9876 1 9906
mp 5495 9907 5533
mp 191 9908 1536
mp 9838 9870 9909
mp 9805 9832 9910
= 705 705
spec 9799 17 1536
mp 9912 9913 9558
intro 9914
mp 9801 9911 9915
mp 9679 9796 9916
mp 9634 9673 9917
= 705 702
= 9444 1
imp 9920 9648
spec 115 705 1536
spec 9921 702 9922
= 1 9425
refl 702
law 9925
subst 9924 702 333 1536 9926
subst 9920 333 702 9927 1536
mp 9919 9923 9928
mp 9630 9918 9929
mp 9624 9625 9930
intro 9931
imp 209 89
spec 229 1 1536
spec 228 5 9934
mp 9933 9935 1536
mp 191 9932 9936
intro 9937
dne 9938
intro 9939
intro 9940
intro 9941
gen 9942
gen 9943
gen 9944
gen 9945
gen 9946
gen 9947
mp 715 9618 9948
intro 9949
+ 5 324
= 9951 132
spec 8809 324 1536
* 5 570
+ 17 9954
= 9955 1
spec 4389 324 4390
subst 9956 325 132 9384 9957
mp 9952 9953 9958
intro 9959
mp 8811 1536 9960
intro 9961
gen 9962
mp 328 9377 9963
intro 9964
dne 9965
intro 9966
gen 9967
gen 9968
gen 9969
gen 9970
mp 695 9950 9971
intro 9972
* 6 333
s 9974
* 9975 1
* 8663 17
s 9977
= 9976 9978
imp 9979 89
all 9980
imp 9981 89
imp 1714 9982
all 9983
imp 9984 89
all 9985
imp 209 518
imp 402 9987
all 9988
* 6 650
s 9990
* 9991 1
* 7288 17
s 9993
= 9992 9994
imp 9995 89
all 9996
imp 9997 89
imp 565 9998
all 9999
imp 10000 89
all 10001
imp 10002 89
imp 9989 10003
imp 510 10004
spec 584 17 1536
spec 10005 5 10006
mp 635 10007 1536
mp 638 10008 1536
+ 8668 117
= 5 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 9240 10015
imp 10016 89
imp 832 8322
imp 816 10018
all 10019
all 10020
imp 10021 89
imp 10017 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
s 9379
* 569 333
+ 10029 17
* 10028 10030
+ 333 10031
= 10032 604
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
imp 602 10037
imp 10038 89
* 8690 117
s 10040
* 8689 657
+ 10042 132
* 10041 10043
+ 657 10044
= 10045 659
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 656 10050
imp 10051 89
imp 666 10052
imp 649 10053
all 10054
all 10055
imp 10056 89
imp 10039 10057
imp 10058 89
s 468
* 318 132
+ 10061 5
* 10060 10062
+ 132 10063
spec 10025 10064 1536
= 25 569
imp 10066 89
all 10067
imp 10068 89
imp 126 6928
spec 180 5 1536
spec 10070 318 10071
= 133 569
imp 10073 89
all 10074
imp 10075 89
= 25 132
imp 10077 89
all 10078
imp 10079 89
= 118 333
imp 10081 89
all 10082
imp 10083 89
imp 2890 126
imp 10084 10085
spec 3288 117 3289
spec 10086 318 10087
mp 10080 10088 1536
= 3334 569
imp 10090 89
all 10091
imp 10092 89
= 133 3333
imp 10094 89
all 10095
imp 10096 89
* 51 333
= 1974 10098
imp 10099 89
all 10100
imp 10101 89
+ 10098 1
= 10103 5
imp 10104 89
all 10105
imp 10106 89
imp 10107 2890
imp 10102 10108
spec 3857 3302 3858
spec 10109 318 10110
= 117 3302
spec 3871 3302 3872
= 1 3333
spec 56 117 1536
refl 3302
law 10116
subst 10114 3302 117 10115 10117
mp 10112 10113 10118
mp 10097 10111 10119
= 376 449
imp 10121 89
all 10122
imp 10123 89
= 376 370
imp 10125 89
all 10126
imp 10127 89
= 10103 701
imp 10129 89
all 10130
imp 10131 89
imp 2890 10132
imp 10128 10133
= 376 696
imp 10135 89
all 10136
imp 10137 89
= 3293 996
imp 10139 89
all 10140
imp 10141 89
imp 113 10142
imp 10138 10143
all 10144
spec 3377 173 3378
spec 10145 117 10146
spec 10134 117 10147
spec 397 17 1536
mp 10124 10148 10149
mp 3182 10150 3942
mp 10093 10120 10151
mp 10076 10089 10152
mp 10069 10072 10153
mp 602 1536 10154
* 1 10062
+ 10156 132
* 10157 319
+ 10158 5
= 10064 10159
spec 10034 10157 1536
s 612
* 10162 10030
+ 333 10163
* 1 10030
+ 10165 333
* 10166 570
+ 10167 17
= 10164 10168
s 9241
* 8662 650
+ 10171 5
* 10170 10172
+ 650 10173
* 1 10172
+ 10175 650
* 10176 8663
+ 10177 5
= 10174 10178
all 10179
s 9264
* 8689 17
+ 10182 5
* 10181 10183
+ 17 10184
* 1 10183
+ 10186 17
* 10187 8690
+ 10188 5
= 10185 10189
all 10190
all 10191
spec 597 318 1536
spec 10192 132 10193
spec 10180 5 10194
spec 10169 1 10195
mp 10160 10161 10196
intro 10197
mp 10036 10155 10198
intro 10199
mp 10039 1536 10200
= 9319 10044
imp 10202 89
all 10203
imp 10204 89
* 7848 1
= 10206 5
imp 10207 89
all 10208
imp 10209 89
+ 823 5
= 10211 7885
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 7884 10216
imp 10217 89
imp 10210 10218
imp 7892 10219
+ 10171 117
* 9978 10221
= 174 7894
imp 10223 89
all 10224
imp 10225 89
+ 7899 17
= 856 10227
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 10226 10232
imp 10233 89
* 7894 1
= 10235 5
imp 10236 89
all 10237
imp 10238 89
+ 856 5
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
= 174 8439
imp 10251 89
all 10252
imp 10253 89
+ 8444 17
= 1852 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10254 10260
imp 10261 89
* 8439 1
= 10263 5
imp 10264 89
all 10265
imp 10266 89
+ 1852 5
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
= 2111 604
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 602 10284
imp 10285 89
+ 2111 5
= 10287 604
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 602 10292
imp 10293 89
imp 616 10294
imp 10286 10295
all 10296
all 10297
all 10298
spec 630 650 1536
spec 10299 333 10300
spec 10279 5 10301
spec 10250 1 10302
spec 10220 10222 10303
mp 666 10304 1536
= 9319 10041
imp 10306 89
all 10307
imp 10308 89
* 922 657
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
spec 422 9975 1536
spec 10333 9978 10334
spec 10323 10221 10335
* 6 657
s 10337
* 10338 1
= 10339 10313
imp 10340 89
all 10341
imp 10342 89
imp 2082 10343
spec 10344 5 1536
mp 649 10345 1536
mp 10309 10336 10346
mp 10205 10305 10347
intro 10348
intro 10349
gen 10350
gen 10351
mp 10056 10201 10352
intro 10353
mp 10059 10065 10354
intro 10355
mp 10027 1536 10356
intro 10357
gen 10358
mp 9986 10009 10359
intro 10360
dne 10361
intro 10362
intro 10363
intro 10364
gen 10365
gen 10366
gen 10367
gen 10368
mp 690 9973 10369
intro 10370
mp 602 1536 1536
intro 10372
intro 10373
mp 610 1536 10374
intro 10375
dne 10376
mp 602 1536 10377
mp 608 1536 1536
intro 10379
intro 10380
mp 610 1536 10381
intro 10382
dne 10383
+ 650 17
= 10385 10010
imp 10386 89
all 10387
imp 10388 89
= 9241 17
imp 10390 89
all 10391
+ 657 117
+ 8695 132
= 10393 10394
imp 10395 89
all 10396
imp 10397 89
* 8 8663
+ 10399 117
= 10385 10400
spec 10396 8 1536
* 18 8690
+ 10403 132
= 3693 10404
* 5 8663
+ 10406 117
refl 650
law 10408
subst 2364 650 10407 1536 10409
* 17 8690
+ 10411 132
+ 10412 1
= 10413 10404
* 8690 5
= 1 10415
refl 9241
law 10417
subst 10416 9241 17 1536 10418
subst 1313 17 9241 10419 3253
+ 10412 10415
= 10421 1
* 132 333
* 1 10423
* 5 10423
+ 334 117
+ 10425 10426
+ 5 10427
+ 3570 10428
+ 10424 10429
+ 1 10430
= 1 10404
= 10404 1
+ 10425 334
+ 5 10434
+ 3570 10435
+ 10424 10436
+ 1 10437
+ 10438 117
* 333 650
* 5 10440
* 17 10440
+ 10442 4823
+ 17 10443
+ 1192 10444
+ 10441 10445
+ 5 10446
+ 10447 132
= 10448 1
+ 10437 117
+ 1 10450
+ 10446 132
+ 5 10452
= 10453 8
= 10452 1
+ 10436 117
+ 10424 10456
+ 10445 132
+ 10441 10458
+ 10441 1
= 10459 10460
= 10458 1
+ 10435 117
+ 3570 10463
+ 10444 132
+ 1192 10465
+ 1192 1
= 10466 10467
= 10465 1
+ 10434 117
+ 5 10470
+ 10443 132
+ 17 10472
= 10473 25
+ 10443 1
+ 4823 1
+ 10442 10476
= 10475 10477
* 650 657
* 117 10479
+ 10480 5
+ 10481 1
+ 10480 8
= 10482 10483
all 10484
spec 23 10425 1536
spec 10485 334 10486
spec 10478 117 10487
refl 10471
law 10489
subst 10474 10470 10427 10488 10490
+ 10444 1
+ 17 10475
= 10492 10493
+ 117 8
= 164 10495
all 10496
spec 23 5 1536
spec 10497 10434 10498
spec 10494 117 10499
subst 10469 10471 10428 10491 10500
refl 10464
law 10502
subst 10468 10463 10428 10501 10503
+ 10445 1
+ 1192 10492
= 10505 10506
* 17 657
+ 10508 5
+ 10509 1
+ 10508 8
= 10510 10511
all 10512
spec 23 3570 1536
spec 10513 10435 10514
spec 10507 117 10515
subst 10462 10464 10429 10504 10516
refl 10457
law 10518
subst 10461 10456 10429 10517 10519
+ 10446 1
+ 10441 10505
= 10521 10522
* 17 10479
+ 10524 5
+ 10525 1
+ 10524 8
= 10526 10527
all 10528
spec 23 10424 1536
spec 10529 10436 10530
spec 10523 117 10531
subst 10455 10457 10430 10520 10532
refl 10451
law 10534
subst 10454 10450 10430 10533 10535
+ 10447 1
+ 5 10521
= 10537 10538
spec 23 1 1536
spec 22 10437 10540
spec 10539 117 10541
subst 10449 10451 10431 10536 10542
= 10404 3644
= 10403 1
+ 10423 333
+ 51 10546
* 13 10547
+ 5 17
+ 10440 650
+ 51 10550
* 10549 10551
= 10552 1
+ 10424 3570
+ 1 10554
+ 10555 10435
+ 10441 1192
+ 5 10557
+ 10558 10444
= 10559 1
+ 10554 10435
+ 1 10561
+ 10557 10444
+ 5 10563
= 10564 8
+ 10557 1
+ 10441 10467
= 10566 10567
spec 10529 3570 10530
spec 10568 10435 10569
refl 10562
law 10571
subst 10565 10561 10437 10570 10572
+ 10558 1
+ 5 10566
= 10574 10575
spec 22 10554 10540
spec 10576 10435 10577
subst 10560 10562 10438 10573 10578
* 1 10547
* 5 10547
+ 10580 10581
* 5 10551
* 17 10551
+ 10583 10584
= 10585 1
+ 10555 10581
+ 10558 10584
= 10588 10574
= 10584 1
* 5 10546
+ 4024 10591
* 17 10550
+ 3134 10593
= 10594 1
+ 5 10591
+ 17 10593
= 10597 25
+ 10440 1
* 17 10599
+ 10442 70
= 10600 10601
* 117 8
+ 153 411
= 10603 10604
all 10605
spec 74 5 1536
spec 10606 10423 10607
spec 10602 333 10608
refl 10596
law 10610
subst 10598 10591 10434 10609 10611
+ 1 10593
= 10594 10613
spec 53 5 1536
refl 10592
law 10616
subst 10614 4024 5 10615 10617
subst 10595 10596 10435 10612 10618
* 17 376
+ 3134 70
= 10620 10621
spec 10606 51 10607
spec 10622 10546 10623
subst 10590 10592 10435 10619 10624
refl 10587
law 10626
subst 10589 10581 10435 10625 10627
+ 1 10584
= 10585 10629
= 10583 1
* 1 10546
+ 52 10632
* 5 10550
+ 4024 10634
= 10635 1
+ 1 10632
+ 5 10634
= 10638 8
* 5 10599
+ 10441 59
= 10640 10641
spec 73 10423 4043
spec 10642 333 10643
refl 10637
law 10645
subst 10639 10632 10554 10644 10646
+ 1 10634
= 10635 10648
refl 10633
law 10650
subst 10649 52 1 4030 10651
subst 10636 10637 10555 10647 10652
spec 4042 10546 4044
subst 10631 10633 10555 10653 10654
refl 10582
law 10656
subst 10630 10580 10555 10655 10657
subst 10586 10587 10556 10628 10658
* 10549 1
+ 59 70
= 10660 10661
spec 80 1 1536
spec 79 5 10663
spec 10662 10547 10664
subst 10553 10582 10556 10659 10665
subst 10553 10556 10438 10579 10666
* 13 8663
* 10549 8690
= 10669 10660
= 8690 1
+ 10546 51
+ 10550 51
= 10673 1
+ 51 333
+ 10423 10675
+ 10440 376
+ 51 10599
= 10677 10678
+ 10479 8
+ 10479 1
+ 5 10681
= 10680 10682
all 10683
spec 34 10423 1536
spec 10684 51 10685
spec 10679 333 10686
+ 333 51
+ 10423 10688
+ 650 51
+ 10440 10690
= 10691 10599
+ 1 650
= 2103 10693
spec 15 333 1536
spec 10694 51 10695
refl 10689
law 10697
subst 10692 10688 10675 10696 10698
+ 10550 1
+ 10440 2103
= 10700 10701
+ 10479 5
+ 10703 1
= 10704 10680
all 10705
spec 23 10423 1536
spec 10706 333 10707
spec 10702 51 10708
subst 10674 10689 10676 10699 10709
subst 10674 10676 10547 10687 10710
s 10546
= 1 10673
+ 10546 0
s 10714
+ 10550 0
s 10716
= 10717 198
add0 10546
law 10719
refl 10715
law 10721
subst 10718 10714 10546 10720 10722
addS 10546 0
law 10724
subst 10674 10715 10712 10723 10725
refl 10672
law 10727
subst 10713 10672 10712 10726 10728
= 8690 198
= 8689 1
+ 51 132
* 10732 333
* 10675 650
= 10734 1
+ 333 10423
spec 10694 10423 10695
+ 10098 10423
* 51 650
+ 10739 10440
+ 1 10440
= 10740 10741
spec 56 333 1536
refl 10738
law 10744
subst 10742 10098 333 10743 10745
* 10675 1
+ 55 2044
= 10747 10748
* 4383 1
+ 55 59
= 10750 10751
all 10752
spec 80 51 1536
spec 10753 132 10754
spec 10749 333 10755
subst 10735 10738 10736 10746 10756
subst 10735 10736 10546 10737 10757
= 8689 4644
= 696 1
+ 132 51
= 1974 9417
spec 15 132 1536
spec 10762 51 10763
= 1 10688
= 10688 1
+ 132 0
s 10767
+ 333 0
s 10769
= 10770 198
add0 132
law 10772
refl 10768
law 10774
subst 10771 10767 132 10773 10775
addS 132 0
law 10777
subst 10766 10768 370 10776 10778
refl 10761
law 10780
subst 10765 10761 370 10779 10781
subst 10760 10761 10732 10764 10782
refl 8662
law 10784
subst 10759 370 10732 10783 10785
subst 10731 10733 10546 10758 10786
refl 8663
law 10788
subst 10730 8662 10546 10787 10789
subst 10671 10712 10672 10729 10790
subst 10671 10672 10547 10711 10791
refl 10668
law 10793
subst 10670 8663 10547 10792 10794
= 10403 8695
spec 4389 1 4390
refl 10399
law 10798
subst 10796 8 13 10797 10799
subst 10545 10668 10548 10795 10800
subst 10545 10548 10438 10667 10801
refl 10400
law 10803
subst 10544 10399 10438 10802 10804
subst 10433 10439 10431 10543 10805
subst 10432 10400 10431 10806 10804
+ 10428 10555
+ 4823 132
+ 10442 10809
+ 17 10810
+ 10811 10558
= 10812 1
+ 3570 10427
+ 10424 10814
+ 1 10815
+ 5 10816
+ 1192 10810
+ 10441 10818
+ 5 10819
+ 17 10820
= 10821 1
+ 5 10815
+ 1 10823
+ 17 10819
+ 5 10825
= 10826 8
= 10825 1
+ 5 10814
+ 10424 10829
+ 17 10818
+ 10441 10831
= 10832 10460
+ 17 10467
+ 1192 25
= 10834 10835
+ 5 118
= 10495 10837
all 10838
spec 34 5 1536
spec 10839 3570 10840
spec 10836 10427 10841
refl 10830
law 10843
subst 10833 10829 10429 10842 10844
+ 17 10460
+ 10441 25
= 10846 10847
spec 10839 10424 10840
spec 10848 10814 10849
subst 10828 10830 10430 10845 10850
refl 10824
law 10852
subst 10827 10823 10430 10851 10853
spec 10839 1 10840
spec 32 10815 10855
subst 10822 10824 10431 10854 10856
+ 10427 10555
+ 5 10858
+ 10810 10558
+ 17 10860
= 10861 25
= 10860 1
+ 3570 10426
+ 10424 10864
+ 1 10865
+ 10425 10866
+ 1192 10809
+ 10441 10868
+ 5 10869
+ 10442 10870
= 10871 1
+ 10425 10865
+ 1 10873
+ 10442 10869
+ 5 10875
= 10876 8
= 10875 1
+ 10425 10864
+ 10424 10879
+ 10442 10868
+ 10441 10881
= 10882 10460
+ 10442 10467
+ 10442 1
+ 1192 10885
= 10884 10886
+ 10480 1
+ 5 10888
= 10483 10889
all 10890
spec 34 10425 1536
spec 10891 3570 10892
spec 10887 10426 10893
refl 10880
law 10895
subst 10883 10879 10814 10894 10896
+ 10442 10460
+ 10441 10885
= 10898 10899
spec 10891 10424 10892
spec 10900 10864 10901
subst 10878 10880 10815 10897 10902
refl 10874
law 10904
subst 10877 10873 10815 10903 10905
+ 10442 8
+ 5 10885
= 10907 10908
spec 10891 1 10892
spec 10909 10865 10910
subst 10872 10874 10816 10906 10911
+ 10426 10555
+ 10425 10913
+ 10809 10558
+ 10442 10915
= 10916 10885
= 10915 1
+ 3570 117
+ 10424 10919
+ 1 10920
+ 334 10921
+ 1192 132
+ 10441 10923
+ 5 10924
+ 4823 10925
= 10926 1
+ 334 10920
+ 1 10928
+ 4823 10924
+ 5 10930
= 10931 8
= 10930 1
+ 334 10919
+ 10424 10934
+ 4823 10923
+ 10441 10936
= 10937 10460
+ 4823 10467
+ 1192 10476
= 10939 10940
+ 5642 8
+ 5642 1
+ 5 10943
= 10942 10944
all 10945
spec 34 334 1536
spec 10946 3570 10947
spec 10941 117 10948
refl 10935
law 10950
subst 10938 10934 10864 10949 10951
+ 4823 10460
+ 10441 10476
= 10953 10954
spec 10946 10424 10947
spec 10955 10919 10956
subst 10933 10935 10865 10952 10957
refl 10929
law 10959
subst 10932 10928 10865 10958 10960
+ 4823 8
+ 5 10476
= 10962 10963
spec 10946 1 10947
spec 10964 10920 10965
subst 10927 10929 10866 10961 10966
+ 117 10555
+ 334 10968
+ 132 10558
+ 4823 10970
= 10971 10476
= 10970 1
+ 117 10554
+ 1 10974
+ 132 10557
+ 5 10976
= 10977 8
= 10976 1
+ 117 3570
+ 10424 10980
+ 132 1192
+ 10441 10982
= 10983 10460
spec 3659 3570 3660
refl 10981
law 10986
subst 10984 10980 10919 10985 10987
+ 132 10460
+ 10441 133
= 10989 10990
+ 333 8
+ 5 1974
= 10992 10993
all 10994
spec 34 117 1536
spec 10995 10424 10996
spec 10991 3570 10997
subst 10979 10981 10920 10988 10998
refl 10975
law 11000
subst 10978 10974 10920 10999 11001
+ 132 8
+ 5 133
= 11003 11004
spec 10995 1 10996
spec 11005 10554 11006
subst 10973 10975 10921 11002 11007
refl 10969
law 11009
subst 10972 10968 10921 11008 11010
+ 10809 1
+ 4823 133
= 11012 11013
+ 5642 5
+ 11015 1
= 11016 10942
all 11017
spec 23 334 1536
spec 11018 117 11019
spec 11014 10555 11020
subst 10918 10969 10922 11011 11021
subst 10918 10922 10866 10967 11022
refl 10914
law 11024
subst 10917 10913 10866 11023 11025
+ 10810 1
+ 10442 11012
= 11027 11028
spec 10485 10426 10486
spec 11029 10555 11030
subst 10863 10914 10867 11026 11031
subst 10863 10867 10816 10912 11032
refl 10859
law 11034
subst 10862 10858 10816 11033 11035
+ 10811 1
+ 17 11027
= 11037 11038
spec 10497 10427 10498
spec 11039 10555 11040
subst 10813 10859 10817 11036 11041
subst 10813 10817 10431 10857 11042
+ 10428 9241
+ 10811 10415
= 11045 11037
= 10415 1
* 10547 1
* 10551 5
= 11049 1
* 10546 1
+ 55 11051
* 10550 5
+ 299 11053
= 11054 1
+ 1 11051
+ 5 11053
= 11057 8
= 11053 1
* 10423 1
+ 11060 2044
* 10440 5
+ 11062 2634
= 11063 1
+ 10424 2044
+ 10441 2634
= 11066 10460
= 2154 4644
spec 66 333 1536
spec 11068 1 11069
refl 11065
law 11071
subst 11067 2044 3570 11070 11072
+ 1 2634
= 11063 11074
= 11062 1
* 132 3570
* 333 1192
= 11078 1
* 3533 333
* 334 1
* 5 2044
= 11081 11082
spec 85 132 6695
spec 11083 333 11084
* 1035 333
* 3194 650
= 11087 4644
= 2044 3570
spec 66 132 1536
spec 11089 1 11090
refl 11086
law 11092
subst 11088 1035 3533 11091 11093
= 1 11087
* 3194 1
* 333 59
= 11096 11097
spec 2638 1 2639
spec 11098 333 11099
subst 11095 11086 11077 11100 11093
subst 11079 11086 11080 11094 11101
subst 11079 11080 10424 11085 11102
* 132 2044
* 333 2634
= 11105 2044
refl 11104
law 11107
subst 11106 2044 3570 11070 11108
* 10440 1
* 333 2154
= 11110 11111
spec 2638 333 2639
spec 11112 1 11113
subst 11076 11104 11077 11109 11114
subst 11076 11077 10424 11103 11115
refl 11061
law 11117
subst 11075 11060 10424 11116 11118
subst 11064 11065 10554 11073 11119
* 10550 1
+ 11110 2154
= 11121 11122
* 10703 1
* 10479 1
+ 11125 59
= 11124 11126
all 11127
spec 80 10423 1536
spec 11128 333 11129
spec 11123 1 11130
subst 11059 11061 10554 11120 11131
refl 11056
law 11133
subst 11058 11051 10554 11132 11134
+ 1 11053
= 11054 11136
refl 11052
law 11138
subst 11137 55 1 4445 11139
subst 11055 11056 10555 11135 11140
* 10551 1
+ 55 11121
= 11142 11143
spec 10753 10546 10754
spec 11144 1 11145
subst 11050 11052 10555 11141 11146
= 10415 64
subst 11148 8663 10547 10792 10418
subst 11047 11048 10555 11147 11149
refl 11044
law 11151
subst 11046 9241 10555 11150 11152
+ 1 10415
= 10421 11154
= 10412 1
= 10412 3644
= 10411 1
= 10411 70
refl 10406
law 11160
subst 11159 8663 10547 10792 11161
subst 11158 10581 10435 10625 11162
refl 10407
law 11164
subst 11157 10406 10435 11163 11165
subst 11156 10463 10428 10501 11166
+ 10407 9241
refl 11168
law 11169
subst 11155 10407 10428 11167 11170
subst 10422 11044 10808 11153 11171
subst 10422 10808 10431 11043 11172
subst 10422 10431 10400 10807 11173
subst 10414 9241 17 10420 11174
subst 10405 10407 650 10410 11175
mp 10401 10402 11176
intro 11177
mp 10398 1536 11178
intro 11179
gen 11180
mp 10392 1536 11181
intro 11182
dne 11183
mp 10389 1536 11184
intro 11185
gen 11186
mp 607 10384 11187
intro 11188
dne 11189
mp 621 10378 11190
intro 11191
intro 11192
intro 11193
gen 11194
gen 11195
gen 11196
gen 11197
gen 11198
mp 631 10371 11199
intro 11200
+ 3098 17
* 799 11202
+ 117 11203
= 11204 1
* 5 117
* 1 11206
* 1 3641
* 117 117
* 17 11209
* 1 11210
+ 17 3641
+ 5 11212
+ 11211 11213
+ 11208 11214
+ 11207 11215
+ 64 11216
* 5 11202
+ 11218 117
* 11219 370
+ 11220 17
= 1 11221
= 11221 1
+ 11211 11212
+ 11208 11224
+ 11207 11225
+ 64 11226
+ 11227 5
* 5 7039
* 5 4446
* 132 132
* 117 11231
* 5 11232
+ 117 4446
+ 11233 11234
+ 11230 11235
+ 11229 11236
+ 6672 11237
+ 11238 17
= 11239 1
+ 11226 5
+ 64 11241
+ 11237 17
+ 6672 11243
+ 6672 1
= 11244 11245
= 11243 1
+ 11225 5
+ 11207 11248
+ 11236 17
+ 11229 11250
+ 11229 1
= 11251 11252
= 11250 1
+ 11224 5
+ 11208 11255
+ 11235 17
+ 11230 11257
+ 11230 1
= 11258 11259
= 11257 1
+ 11212 5
+ 11211 11262
+ 11234 17
+ 11233 11264
+ 11233 1
= 11265 11266
= 11264 1
+ 5 3641
+ 17 11269
+ 117 25
+ 17 118
= 11271 11272
all 11005
spec 34 17 1536
spec 11274 5 11275
spec 11273 3641 11276
+ 3641 5
+ 17 11278
+ 4446 17
+ 117 11280
= 11281 118
+ 4446 1
+ 1 4446
= 11283 11284
spec 15 3641 1536
spec 11285 5 11286
refl 11279
law 11288
subst 11282 11278 11269 11287 11289
+ 11234 1
+ 117 11283
= 11291 11292
+ 8182 1
= 11294 11003
all 11295
spec 23 17 1536
spec 11296 3641 11297
spec 11293 5 11298
subst 11268 11279 11270 11290 11299
subst 11268 11270 11213 11277 11300
refl 11263
law 11302
subst 11267 11262 11213 11301 11303
+ 11235 1
+ 11233 11291
= 11305 11306
* 333 333
* 132 11308
* 17 11309
+ 11310 5
+ 11311 1
+ 11310 8
= 11312 11313
all 11314
spec 23 11211 1536
spec 11315 11212 11316
spec 11307 5 11317
subst 11261 11263 11214 11304 11318
refl 11256
law 11320
subst 11260 11255 11214 11319 11321
+ 11236 1
+ 11230 11305
= 11323 11324
* 17 10423
+ 11326 5
+ 11327 1
+ 11326 8
= 11328 11329
all 11330
spec 23 11208 1536
spec 11331 11224 11332
spec 11325 5 11333
subst 11254 11256 11215 11322 11334
refl 11249
law 11336
subst 11253 11248 11215 11335 11337
+ 11237 1
+ 11229 11323
= 11339 11340
* 17 930
+ 11342 5
+ 11343 1
+ 11342 8
= 11344 11345
all 11346
spec 23 11207 1536
spec 11347 11225 11348
spec 11341 5 11349
subst 11247 11249 11216 11338 11350
refl 11242
law 11352
subst 11246 11241 11216 11351 11353
+ 11238 1
+ 6672 11339
= 11355 11356
+ 11278 1
+ 3641 8
= 11358 11359
all 11360
spec 23 64 1536
spec 11361 11226 11362
spec 11357 5 11363
subst 11240 11242 11217 11354 11364
= 11221 42
= 11220 1
+ 11208 17
+ 64 11368
* 11369 3655
+ 11230 117
+ 6672 11371
* 11372 10732
= 11373 1
+ 64 11207
+ 11375 11225
+ 6672 11229
+ 11377 1
+ 6672 11252
= 11378 11379
spec 11361 11207 11362
spec 11380 11225 11381
* 64 3655
* 11368 3655
+ 11383 11384
* 6672 10732
* 11371 10732
+ 11386 11387
= 11388 1
+ 11375 11384
+ 11377 11387
= 11391 11378
= 11387 1
+ 11208 11211
+ 11394 11212
+ 11230 11233
+ 11396 1
+ 11230 11266
= 11397 11398
spec 11331 11211 11332
spec 11399 11212 11400
* 11208 3655
* 17 3655
+ 11402 11403
* 11230 10732
* 117 10732
+ 11405 11406
= 11407 1
+ 11394 11403
+ 11396 11406
= 11410 11397
= 11406 1
+ 3134 3641
+ 3112 4446
= 11414 11284
refl 11413
law 11416
subst 11415 3134 17 3143 11417
* 117 376
+ 3112 411
= 11419 11420
* 132 8
+ 2620 1035
= 11422 11423
all 11424
spec 74 17 1536
spec 11425 51 11426
spec 11421 117 11427
subst 11412 11413 11212 11418 11428
refl 11409
law 11430
subst 11411 11403 11212 11429 11431
+ 1 11406
= 11407 11433
= 11405 1
* 11208 51
* 11208 117
+ 11436 11437
* 11230 51
* 11230 132
+ 11439 11440
= 11441 1
+ 11208 11437
+ 11230 11440
= 11444 11259
= 11440 1
* 3641 117
* 1 11447
* 4446 132
* 5 11449
= 11450 59
* 4446 1
* 117 1035
= 11452 11453
= 2621 2615
all 11455
spec 86 17 1536
spec 11456 117 11457
spec 11454 117 11458
refl 11448
law 11460
subst 11451 11447 11210 11459 11461
* 11230 1
* 5 11452
= 11463 11464
spec 85 3641 6695
spec 11465 117 11466
subst 11446 11448 11211 11462 11467
refl 11443
law 11469
subst 11445 11437 11211 11468 11470
+ 1 11440
= 11441 11472
spec 53 11208 1536
refl 11438
law 11475
subst 11473 11436 11208 11474 11476
subst 11442 11443 11394 11471 11477
* 11230 376
+ 11439 11463
= 11479 11480
* 11326 8
* 11326 5
* 11326 1
+ 11483 11484
= 11482 11485
all 11486
spec 74 11208 1536
spec 11487 51 11488
spec 11481 117 11489
subst 11435 11438 11394 11478 11490
refl 11404
law 11492
subst 11434 11402 11394 11491 11493
subst 11408 11409 11395 11432 11494
* 11371 1
+ 11463 411
= 11496 11497
* 11327 1
+ 11484 59
= 11499 11500
all 11501
spec 80 11208 1536
spec 11502 17 11503
spec 11498 3655 11504
subst 11393 11404 11395 11495 11505
subst 11393 11395 11225 11401 11506
refl 11390
law 11508
subst 11392 11384 11225 11507 11509
+ 1 11387
= 11388 11511
= 11386 1
* 64 51
* 64 117
+ 11514 11515
* 6672 51
* 6672 132
+ 11517 11518
= 11519 1
+ 64 11515
+ 6672 11518
= 11522 11245
* 6672 1
* 5 70
= 11524 11525
spec 85 5 6695
spec 11526 117 11527
refl 11521
law 11529
subst 11523 11515 11207 11528 11530
+ 1 11518
= 11519 11532
spec 53 64 1536
refl 11516
law 11535
subst 11533 11514 64 11534 11536
subst 11520 11521 11375 11531 11537
* 6672 376
+ 11517 11524
= 11539 11540
* 3641 8
* 3641 5
* 3641 1
+ 11543 11544
= 11542 11545
all 11546
spec 74 64 1536
spec 11547 51 11548
spec 11541 117 11549
subst 11513 11516 11375 11538 11550
refl 11385
law 11552
subst 11512 11383 11375 11551 11553
subst 11389 11390 11376 11510 11554
* 11372 1
+ 11524 11496
= 11556 11557
* 11278 1
+ 11544 59
= 11559 11560
all 11561
spec 80 64 1536
spec 11562 11368 11563
spec 11558 3655 11564
subst 11374 11385 11376 11555 11565
subst 11374 11376 11227 11382 11566
* 11369 449
* 11372 370
= 11569 11556
= 370 1
spec 3659 51 3660
= 1 10761
= 10761 1
= 10768 198
add0 117
law 11576
refl 3703
law 11578
subst 11575 3702 117 11577 11579
addS 117 0
law 11581
subst 11574 3703 449 11580 11582
refl 3697
law 11584
subst 11573 3697 449 11583 11585
subst 11571 3697 3655 11572 11586
refl 11568
law 11588
subst 11570 449 3655 11587 11589
* 1 370
= 11220 11591
= 11219 1
+ 64 11208
+ 11594 17
+ 6672 11230
+ 11596 1
+ 6672 11259
= 11597 11598
spec 11361 11208 11362
spec 11599 17 11600
= 11219 3693
= 11218 1
* 1 11269
* 5 25
+ 6672 59
= 11605 11606
spec 73 5 4043
spec 11607 3641 11608
= 11218 59
= 11202 1
= 11202 42
refl 587
law 11613
subst 11612 499 3641 3648 11614
subst 11611 11278 11269 11287 11615
refl 590
law 11617
subst 11610 587 11269 11616 11618
subst 11603 11604 11594 11609 11619
refl 591
law 11621
subst 11602 590 11594 11620 11622
subst 11593 11595 11369 11601 11623
refl 592
law 11625
subst 11592 591 11369 11624 11626
subst 11367 11568 11370 11590 11627
subst 11367 11370 11227 11567 11628
refl 593
law 11630
subst 11366 592 11227 11629 11631
subst 11223 11228 11217 11365 11632
subst 11222 593 11217 11633 11631
+ 11211 11269
+ 11208 11635
+ 11207 11636
+ 64 11637
+ 17 11638
+ 17 4446
+ 11233 11640
+ 11230 11641
+ 11229 11642
+ 6672 11643
+ 117 11644
= 11645 1
+ 17 11637
+ 64 11647
+ 117 11643
+ 6672 11649
= 11650 11245
= 11649 1
+ 17 11636
+ 11207 11653
+ 117 11642
+ 11229 11655
= 11656 11252
= 11655 1
+ 17 11635
+ 11208 11659
+ 117 11641
+ 11230 11661
= 11662 11259
= 11661 1
+ 11211 11270
+ 117 11640
+ 11233 11666
= 11667 11266
refl 11665
law 11669
subst 11668 11270 11213 11277 11670
+ 117 11266
+ 11233 118
= 11672 11673
spec 11274 11211 11275
spec 11674 11269 11675
subst 11664 11665 11214 11671 11676
refl 11660
law 11678
subst 11663 11659 11214 11677 11679
+ 117 11259
+ 11230 118
= 11681 11682
spec 11274 11208 11275
spec 11683 11635 11684
subst 11658 11660 11215 11680 11685
refl 11654
law 11687
subst 11657 11653 11215 11686 11688
+ 117 11252
+ 11229 118
= 11690 11691
spec 11274 11207 11275
spec 11692 11636 11693
subst 11652 11654 11216 11689 11694
refl 11648
law 11696
subst 11651 11647 11216 11695 11697
+ 117 11245
+ 6672 118
= 11699 11700
spec 11274 64 11275
spec 11701 11637 11702
subst 11646 11648 11217 11698 11703
= 11204 118
= 11203 1
+ 1 1180
+ 51 11707
* 11708 11269
+ 5 3724
+ 51 11710
* 11711 11640
= 11712 1
+ 11207 11394
+ 64 11714
+ 11269 11715
+ 11229 11396
+ 6672 11717
+ 11640 11718
= 11719 1
+ 11211 3641
+ 11208 11721
+ 11207 11722
+ 64 11723
+ 5 11724
+ 11233 4446
+ 11230 11726
+ 11229 11727
+ 6672 11728
+ 17 11729
= 11730 1
+ 5 11723
+ 64 11732
+ 17 11728
+ 6672 11734
= 11735 11245
= 11734 1
+ 5 11722
+ 11207 11738
+ 17 11727
+ 11229 11740
= 11741 11252
= 11740 1
+ 5 11721
+ 11208 11744
+ 17 11726
+ 11230 11746
= 11747 11259
+ 17 11266
+ 11233 25
= 11749 11750
spec 10839 11211 10840
spec 11751 3641 11752
refl 11745
law 11754
subst 11748 11744 11635 11753 11755
+ 17 11259
+ 11230 25
= 11757 11758
spec 10839 11208 10840
spec 11759 11721 11760
subst 11743 11745 11636 11756 11761
refl 11739
law 11763
subst 11742 11738 11636 11762 11764
+ 17 11252
+ 11229 25
= 11766 11767
spec 10839 11207 10840
spec 11768 11722 11769
subst 11737 11739 11637 11765 11770
refl 11733
law 11772
subst 11736 11732 11637 11771 11773
+ 17 11245
+ 6672 25
= 11775 11776
spec 10839 64 10840
spec 11777 11723 11778
subst 11731 11733 11638 11774 11779
+ 3641 11715
+ 5 11781
+ 4446 11718
+ 17 11783
= 11784 25
= 11783 1
+ 3641 11714
+ 64 11787
+ 4446 11717
+ 6672 11789
= 11790 11245
= 11789 1
+ 3641 11394
+ 11207 11793
+ 4446 11396
+ 11229 11795
= 11796 11252
= 11795 1
+ 3641 11211
+ 11208 11799
+ 4446 11233
+ 11230 11801
= 11802 11259
spec 11285 11211 11286
refl 11800
law 11805
subst 11803 11799 11721 11804 11806
+ 4446 11259
+ 11230 11283
= 11808 11809
+ 10423 8
+ 10423 1
+ 5 11812
= 11811 11813
all 11814
spec 34 3641 1536
spec 11815 11208 11816
spec 11810 11211 11817
subst 11798 11800 11722 11807 11818
refl 11794
law 11820
subst 11797 11793 11722 11819 11821
+ 4446 11252
+ 11229 11283
= 11823 11824
spec 11815 11207 11816
spec 11825 11394 11826
subst 11792 11794 11723 11822 11827
refl 11788
law 11829
subst 11791 11787 11723 11828 11830
+ 4446 11245
+ 6672 11283
= 11832 11833
spec 11815 64 11816
spec 11834 11714 11835
subst 11786 11788 11724 11831 11836
refl 11782
law 11838
subst 11785 11781 11724 11837 11839
+ 11640 1
+ 17 11283
= 11841 11842
spec 10497 3641 10498
spec 11843 11715 11844
subst 11720 11782 11725 11840 11845
subst 11720 11725 11638 11780 11846
* 51 11269
* 11707 11269
+ 11848 11849
* 51 11640
* 11710 11640
+ 11851 11852
= 11853 1
+ 11269 11849
+ 11640 11852
= 11856 11841
= 11852 1
+ 11207 11211
+ 11594 11859
+ 11229 11233
+ 11596 11861
= 11862 1
+ 11208 11859
+ 64 11864
+ 11230 11861
+ 6672 11866
= 11867 11245
+ 11230 11252
+ 11229 11259
= 11869 11870
+ 11326 1
+ 5 11872
= 11329 11873
all 11874
spec 34 11208 1536
spec 11875 11207 11876
spec 11871 11211 11877
refl 11865
law 11879
subst 11868 11864 11714 11878 11880
spec 11599 11859 11600
subst 11863 11865 11715 11881 11882
* 1180 11269
+ 11604 11884
* 5 11640
* 3724 11640
+ 11886 11887
= 11888 1
+ 11594 11884
+ 11596 11887
= 11891 11597
= 11887 1
* 1180 5
* 1180 3641
+ 11894 11895
* 3724 17
* 3724 4446
+ 11897 11898
= 11899 1
+ 11207 11895
+ 11229 11898
= 11902 11252
= 11898 1
* 117 3641
* 1 11905
* 132 4446
* 5 11907
= 11908 59
= 11907 1
* 499 117
* 3098 132
= 11912 3533
refl 11911
law 11914
subst 11913 499 3641 3648 11915
= 1 11912
* 3098 1
* 132 411
= 11918 11919
all 11098
spec 86 117 1536
spec 11921 17 11922
spec 11920 117 11923
subst 11917 11911 11905 11924 11915
subst 11910 11911 11447 11916 11925
subst 11910 11447 11210 11459 11926
refl 11906
law 11928
subst 11909 11905 11210 11927 11929
* 3724 1
* 5 1035
= 11931 11932
spec 85 117 6695
spec 11933 3641 11934
subst 11904 11906 11211 11930 11935
refl 11901
law 11937
subst 11903 11895 11211 11936 11938
+ 1 11898
= 11899 11940
= 11897 1
* 1 153
* 5 151
= 11944 59
spec 3646 5 3647
refl 11943
law 11947
subst 11945 153 11206 11946 11948
spec 11933 5 11934
subst 11942 11943 11207 11949 11950
refl 11896
law 11952
subst 11941 11894 11207 11951 11953
subst 11900 11901 11859 11939 11954
* 3724 25
+ 11897 11931
= 11956 11957
* 3734 8
* 3734 5
* 3734 1
+ 11960 11961
= 11959 11962
all 11963
spec 74 1180 1536
spec 11964 5 11965
spec 11958 3641 11966
subst 11893 11896 11859 11955 11967
refl 11890
law 11969
subst 11892 11884 11859 11968 11970
+ 1 11887
= 11888 11972
refl 11885
law 11974
subst 11973 11604 11594 11609 11975
subst 11889 11890 11860 11971 11976
* 11710 1
+ 59 11931
= 11978 11979
spec 79 1180 10663
spec 11980 11269 11981
subst 11858 11885 11860 11977 11982
subst 11858 11860 11715 11883 11983
refl 11855
law 11985
subst 11857 11849 11715 11984 11986
+ 1 11852
= 11853 11988
= 11851 1
* 51 3641
+ 299 11991
* 51 4446
+ 3292 11993
= 11994 1
+ 5 11991
+ 17 11993
= 11997 25
spec 56 3641 1536
refl 11996
law 12000
subst 11998 11991 3641 11999 12001
+ 1 11993
= 11994 12003
refl 11992
law 12005
subst 12004 299 5 3321 12006
subst 11995 11996 11269 12002 12007
* 51 25
+ 3292 55
= 12009 12010
* 51 8
+ 299 55
= 12012 12013
all 12014
spec 74 51 1536
spec 12015 5 12016
spec 12011 3641 12017
subst 11990 11992 11269 12008 12018
refl 11850
law 12020
subst 11989 11848 11269 12019 12021
subst 11854 11855 11716 11987 12022
* 11711 1
+ 55 11978
= 12024 12025
spec 10753 11707 10754
spec 12026 11269 12027
subst 11713 11850 11716 12023 12028
subst 11713 11716 11638 11847 12029
* 11708 587
* 11711 11202
= 12032 12024
refl 12031
law 12034
subst 12033 587 11269 11616 12035
* 1 11202
= 11203 12037
= 799 1
+ 11707 51
+ 11710 51
= 12041 1
+ 51 1180
+ 1 12043
+ 5 376
+ 51 8
= 12045 12046
spec 34 1 1536
spec 33 51 12048
spec 12047 1180 12049
+ 1180 51
+ 1 12051
+ 3724 51
+ 5 12053
= 12054 8
+ 1 3724
= 3725 12056
spec 15 1180 1536
spec 12057 51 12058
refl 12052
law 12060
subst 12055 12051 12043 12059 12061
+ 11710 1
+ 5 3725
= 12063 12064
spec 22 1180 10540
spec 12065 51 12066
subst 12042 12052 12044 12062 12067
subst 12042 12044 11708 12050 12068
s 11707
= 1 12041
+ 11707 0
s 12072
+ 11710 0
s 12074
= 12075 198
add0 11707
law 12077
refl 12073
law 12079
subst 12076 12072 11707 12078 12080
addS 11707 0
law 12082
subst 12042 12073 12070 12081 12083
refl 12040
law 12085
subst 12071 12040 12070 12084 12086
= 799 198
= 701 1
* 3655 1
* 10732 5
= 12091 1
+ 55 411
+ 299 2620
= 12094 1
+ 1 411
+ 5 2620
= 12097 8
spec 3646 1 3647
refl 12096
law 12100
subst 12098 411 1180 12099 12101
+ 1 2620
= 12094 12103
refl 12093
law 12105
subst 12104 55 1 4445 12106
subst 12095 12096 11707 12102 12107
* 10732 1
+ 55 1035
= 12109 12110
spec 10753 117 10754
spec 12111 1 12112
subst 12092 12093 11707 12108 12113
= 701 64
refl 454
law 12116
subst 12115 449 3655 11587 12117
subst 12089 12090 11707 12114 12118
refl 586
law 12120
subst 12088 454 11707 12119 12121
subst 12039 12070 12040 12087 12122
subst 12039 12040 11708 12069 12123
refl 588
law 12125
subst 12038 586 11708 12124 12126
subst 11706 12031 11709 12036 12127
subst 11706 11709 11638 12030 12128
refl 589
law 12130
subst 11705 588 11638 12129 12131
subst 11205 11639 11217 11704 12132
subst 11205 11217 593 11634 12133
gen 12134
gen 12135
gen 12136
gen 12137
mp 598 11201 12138
intro 12139
imp 565 9982
all 12141
imp 12142 89
all 12143
imp 12144 89
imp 209 12145
all 12146
spec 12146 1 1536
mp 97 12148 4114
intro 12149
imp 453 9982
all 12151
imp 12152 89
all 12153
imp 12154 89
imp 227 12155
imp 12146 12156
all 12157
imp 5960 576
all 12159
imp 12160 89
all 12161
imp 12162 89
imp 102 12163
ind 12146
* 6 117
s 12166
* 12167 1
* 319 0
s 12169
= 12168 12170
imp 12171 89
all 12172
imp 12173 89
imp 5960 12174
all 12175
spec 12161 0 1536
mp 12176 12177 5983
intro 12178
intro 12179
mp 12164 12165 12180
spec 9200 5 9201
mp 107 12182 9203
mp 227 12183 1536
mp 209 1536 12184
= 7 370
imp 12186 89
all 12187
imp 12188 89
* 8690 17
s 12190
= 9992 12191
imp 12192 89
all 12193
imp 12194 89
imp 12189 12195
all 12196
imp 12197 89
all 12198
imp 12199 89
* 530 5
= 12201 10170
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
* 652 5
= 12208 10181
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 1714 12215
imp 3182 12216
imp 8688 12217
imp 3362 12218
imp 1635 1833
imp 402 12220
all 12221
* 818 5
s 10206
= 12223 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 227 12231
imp 8811 12232
imp 12222 12233
imp 8734 12234
all 12235
= 376 657
imp 12237 89
all 12238
imp 12239 89
imp 514 2213
imp 402 12241
all 12242
* 851 5
* 7968 1
s 12245
= 12244 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 227 12253
imp 525 12254
imp 12243 12255
imp 12240 12256
all 12257
all 12258
spec 546 117 1536
spec 12259 17 12260
spec 12236 17 12261
spec 12219 5 12262
mp 510 12263 1536
mp 521 12264 1536
mp 3178 12265 3220
mp 873 12266 1536
= 7 696
imp 12268 89
all 12269
imp 12270 89
* 10311 17
s 12272
= 10339 12273
imp 12274 89
all 12275
imp 12276 89
imp 12271 12277
all 12278
imp 12279 89
all 12280
imp 12281 89
= 7 922
imp 12283 89
all 12284
imp 12285 89
* 8951 1
* 8982 17
s 12288
= 12287 12289
imp 12290 89
all 12291
imp 12292 89
imp 12286 12293
all 12294
imp 12295 89
all 12296
imp 12297 89
* 132 12273
+ 12299 17
* 10311 12300
s 12301
= 10339 12302
imp 12303 89
all 12304
imp 12305 89
imp 12271 12306
all 12307
* 17 10170
+ 12309 1
spec 12296 12310 1536
* 851 1
= 12312 5
imp 12313 89
all 12314
imp 12315 89
s 10415
* 10041 12317
* 117 12317
+ 12319 5
* 8690 12320
s 12321
= 1 12302
* 10311 1
s 12324
* 132 12325
+ 12326 1
* 10311 12327
s 12328
* 10313 12325
= 12329 12330
* 8982 1
s 12332
* 5 12333
+ 12334 1
* 8982 12335
s 12336
* 8982 5
s 12338
* 12339 12333
= 12337 12340
all 12341
spec 557 8690 1536
spec 12342 117 12343
spec 12331 5 12344
refl 12322
law 12346
subst 12323 12322 12318 12345 12347
imp 1967 89
* 10313 12273
= 10339 12350
imp 12351 89
all 12352
imp 12353 89
* 8982 333
s 12355
= 12312 12356
imp 12357 89
all 12358
imp 12359 89
* 12356 5
= 12312 12361
imp 12362 89
all 12363
imp 12364 89
imp 12360 12365
= 10263 17
imp 12367 89
all 12368
imp 12369 89
= 10263 69
imp 12371 89
all 12372
imp 12373 89
imp 12370 12374
all 12375
* 198 650
s 12377
spec 422 12378 1536
spec 12376 10041 12379
spec 12366 12317 12380
= 12287 12356
imp 12382 89
all 12383
imp 12384 89
imp 2082 12385
spec 12386 1 1536
spec 214 132 2808
spec 222 1 1536
spec 221 132 12389
mp 12271 12390 1536
mp 1485 12388 12391
mp 12349 12392 1536
mp 1739 12387 12393
mp 10343 12381 12394
mp 12354 1536 12395
intro 12396
* 8982 117
s 12398
* 12356 12399
= 12287 12400
imp 12401 89
all 12402
imp 12403 89
subst 1379 1 132 1536 3491
* 922 823
s 12406
* 12407 1
= 12408 5
imp 12409 89
all 12410
imp 12411 89
* 12317 10041
= 1 12350
* 10313 1
* 1 10313
= 12415 12416
spec 66 10041 1536
spec 12417 12317 12418
refl 12318
law 12420
subst 12414 12318 12413 12419 12421
* 7938 1
= 12423 12273
imp 12424 89
all 12425
imp 12426 89
= 12408 12399
imp 12428 89
all 12429
imp 12430 89
* 12399 5
= 12408 12432
imp 12433 89
all 12434
imp 12435 89
imp 12431 12436
* 1486 856
s 12438
* 12439 1
= 12440 17
imp 12441 89
all 12442
imp 12443 89
= 12440 69
imp 12445 89
all 12446
imp 12447 89
imp 12444 12448
all 12449
spec 422 7909 1536
spec 12450 12317 12451
spec 12437 10041 12452
* 7909 17
= 12454 12317
spec 12425 17 1536
mp 12455 12456 1536
intro 12457
mp 12427 12453 12458
subst 12412 12413 12318 12422 12459
subst 12404 132 1 12405 12460
mp 12354 1536 12461
intro 12462
mp 12349 12397 12463
intro 12464
dne 12465
subst 12316 12318 12322 12348 12466
intro 12467
gen 12468
mp 12308 12311 12469
intro 12470
mp 12298 1536 12471
intro 12472
gen 12473
mp 12204 1536 12474
intro 12475
dne 12476
mp 12282 1536 12477
intro 12478
gen 12479
mp 12207 12267 12480
intro 12481
dne 12482
mp 12200 1536 12483
intro 12484
gen 12485
mp 12144 12185 12486
intro 12487
dne 12488
intro 12489
intro 12490
gen 12491
mp 12158 12181 12492
mp 12147 12150 12493
intro 12494
intro 12495
gen 12496
gen 12497
mp 585 12140 12498
intro 12499
s 153
* 17 12501
+ 12502 5
* 117 12503
s 12504
= 12505 1
* 17 17
* 5 12507
* 1 12508
+ 5612 6672
+ 12509 12510
+ 51 12511
s 499
* 12513 12501
= 1 12514
= 12514 1
+ 51 6672
+ 51 5612
* 12517 12518
+ 51 3641
+ 51 11206
* 12520 12521
= 12522 1
+ 12509 6672
+ 12518 12524
* 5 11210
+ 12526 3641
+ 12521 12527
= 12528 1
+ 5612 12524
+ 51 12530
+ 11206 12527
+ 51 12532
= 12533 376
+ 12526 1
+ 11206 12535
+ 11206 1
+ 12526 12537
= 12536 12538
+ 7039 8
+ 7039 1
+ 5 12541
= 12540 12542
all 12543
spec 34 5612 1536
spec 12544 12509 12545
spec 12539 6672 12546
refl 12531
law 12548
subst 12534 12530 12511 12547 12549
+ 12521 1
+ 51 12537
= 12551 12552
+ 4383 1
= 12554 12046
all 12555
spec 23 51 1536
spec 12556 5612 12557
spec 12553 12524 12558
subst 12529 12531 12512 12550 12559
* 51 12518
* 6672 12518
+ 12561 12562
* 51 12521
* 3641 12521
+ 12564 12565
= 12566 1
+ 12518 12562
+ 12521 12565
= 12569 12551
= 12565 1
+ 6672 12509
+ 3641 1
+ 1 3641
= 12573 12574
spec 15 6672 1536
spec 12575 12509 12576
* 6672 5612
+ 11517 12578
* 3641 51
* 3641 11206
+ 12580 12581
= 12582 1
+ 6672 12578
+ 3641 12581
= 12585 12573
= 12581 1
* 1 12507
* 5 12588
* 5 11209
* 17 12590
= 12591 1
* 64 12507
spec 11526 12507 11527
* 59 12507
* 69 11209
* 1 11209
= 12596 12597
= 70 5612
spec 66 5 1536
spec 12599 1 12600
refl 12595
law 12602
subst 12598 59 64 12601 12603
= 1 12596
* 153 1
* 117 59
= 12606 12607
all 12608
spec 86 5 1536
spec 12609 1 12610
spec 84 12507 12611
subst 12605 12595 12589 12612 12603
subst 12592 12595 12593 12604 12613
subst 12592 12593 12509 12594 12614
* 17 5612
* 5 12616
* 117 11206
* 17 12618
= 12619 70
= 12618 1
* 5612 17
* 11206 1
* 5 411
= 12623 12624
spec 85 17 6695
spec 12625 17 12626
* 70 17
* 153 117
= 12629 1180
= 411 1180
spec 66 17 1536
spec 12631 1 12632
refl 12628
law 12634
subst 12630 70 5612 12633 12635
= 1 12629
spec 11456 1 11457
spec 12608 17 12638
subst 12637 12628 12616 12639 12635
subst 12621 12628 12622 12636 12640
subst 12621 12622 12588 12627 12641
refl 12617
law 12643
subst 12620 12616 12588 12642 12644
* 17 411
= 11544 12646
spec 12609 17 12610
spec 12647 5612 12648
subst 12587 12617 12589 12645 12649
subst 12587 12589 12509 12615 12650
refl 12584
law 12652
subst 12586 12578 12509 12651 12653
+ 1 12581
= 12582 12655
spec 53 6672 1536
refl 12579
law 12658
subst 12656 11517 6672 12657 12659
subst 12583 12584 12572 12654 12660
* 3641 376
+ 12580 11544
= 12662 12663
* 4446 8
* 4446 5
+ 12666 11452
= 12665 12667
all 12668
spec 74 6672 1536
spec 12669 51 12670
spec 12664 5612 12671
subst 12571 12579 12572 12661 12672
subst 12571 12572 12524 12577 12673
refl 12568
law 12675
subst 12570 12562 12524 12674 12676
+ 1 12565
= 12566 12678
= 12564 1
* 51 51
* 51 5612
+ 12681 12682
* 51 11206
+ 12681 12684
= 12685 1
+ 51 12682
+ 51 12684
= 12688 376
spec 56 5612 1536
refl 12687
law 12691
subst 12689 12682 5612 12690 12692
+ 1 12684
= 12685 12694
spec 56 51 1536
refl 12683
law 12697
subst 12695 12681 51 12696 12698
subst 12686 12687 12518 12693 12699
* 51 376
+ 12681 55
= 12701 12702
spec 12015 51 12016
spec 12703 5612 12704
subst 12680 12683 12518 12700 12705
refl 12563
law 12707
subst 12679 12561 12518 12706 12708
subst 12567 12568 12525 12677 12709
* 12520 1
+ 55 11544
= 12711 12712
spec 10753 6672 10754
spec 12713 12518 12714
subst 12523 12563 12525 12710 12715
subst 12523 12525 12512 12560 12716
* 12517 548
* 12520 12501
= 12719 12711
= 12501 1
+ 5612 51
+ 1 11206
= 12537 12723
spec 15 5612 1536
spec 12724 51 12725
s 5612
+ 11206 51
= 1 12728
= 12728 1
+ 5612 0
s 12731
+ 11206 0
s 12733
= 12734 198
add0 5612
law 12736
refl 12732
law 12738
subst 12735 12731 5612 12737 12739
addS 5612 0
law 12741
subst 12730 12732 12727 12740 12742
refl 12722
law 12744
subst 12729 12722 12727 12743 12745
= 12501 198
refl 548
law 12748
subst 12747 70 5612 12633 12749
subst 12721 12727 12722 12746 12750
subst 12721 12722 12518 12726 12751
refl 12718
law 12753
subst 12720 548 12518 12752 12754
* 1 12501
= 12514 12756
= 12513 1
+ 6672 51
spec 12575 51 12576
s 6672
+ 3641 51
= 1 12762
= 12762 1
+ 6672 0
s 12765
+ 3641 0
s 12767
= 12768 198
add0 6672
law 12770
refl 12766
law 12772
subst 12769 12765 6672 12771 12773
addS 6672 0
law 12775
subst 12764 12766 12761 12774 12776
refl 12759
law 12778
subst 12763 12759 12761 12777 12779
= 12513 198
spec 12631 5 12632
refl 553
law 12783
subst 12781 69 6672 12782 12784
subst 12758 12761 12759 12780 12785
subst 12758 12759 12517 12760 12786
refl 554
law 12788
subst 12757 553 12517 12787 12789
subst 12516 12718 12519 12755 12790
subst 12516 12519 12512 12717 12791
subst 12515 554 12512 12792 12789
+ 12511 51
+ 11206 3641
+ 12526 12795
+ 12796 51
= 12797 1
+ 51 12510
+ 12509 12799
+ 12526 376
+ 51 12535
= 12801 12802
* 17 11232
+ 12804 8
+ 12804 1
+ 5 12806
= 12805 12807
all 12808
spec 34 12509 1536
spec 12809 51 12810
spec 12803 12510 12811
+ 12510 51
+ 12509 12813
+ 12795 51
+ 12526 12815
= 12816 12535
= 12815 1
+ 5612 12517
+ 11206 376
= 12820 12552
spec 12544 51 12545
spec 12821 6672 12822
+ 5612 12759
+ 11206 12762
= 12825 12537
refl 12824
law 12827
subst 12826 12759 12517 12760 12828
+ 12795 1
+ 11206 12573
= 12830 12831
+ 7039 5
+ 12833 1
= 12834 12540
all 12835
spec 23 5612 1536
spec 12836 6672 12837
spec 12832 51 12838
subst 12818 12824 12819 12829 12839
subst 12818 12819 12799 12823 12840
refl 12814
law 12842
subst 12817 12813 12799 12841 12843
+ 12796 1
+ 12526 12830
= 12845 12846
+ 12804 5
+ 12848 1
= 12849 12805
all 12850
spec 23 12509 1536
spec 12851 12510 12852
spec 12847 51 12853
subst 12798 12814 12800 12844 12854
subst 12798 12800 12512 12812 12855
s 12511
= 1 12797
+ 12511 0
s 12859
+ 12796 0
s 12861
= 12862 198
add0 12511
law 12864
refl 12860
law 12866
subst 12863 12859 12511 12865 12867
addS 12511 0
law 12869
subst 12798 12860 12857 12868 12870
refl 12794
law 12872
subst 12858 12794 12857 12871 12873
= 12505 198
= 12504 1
* 1 6672
+ 12877 5
+ 1 12878
* 17 12879
* 5 3641
+ 12881 17
+ 5 12882
* 117 12883
= 12884 1
* 17 12878
+ 70 12886
* 117 12882
+ 153 12888
= 12889 1
+ 5612 12886
+ 11206 12888
= 12892 12537
= 12888 1
* 17 12877
+ 12895 69
* 117 12881
+ 12897 499
= 12898 1
+ 12509 69
+ 12526 499
= 12901 12535
refl 12900
law 12903
subst 12902 69 6672 12782 12904
+ 1 499
= 12898 12906
= 12897 1
* 17 6672
* 1 12909
* 5 11905
= 12911 59
= 11905 1
* 6672 17
spec 12647 17 12648
* 69 17
= 11911 1180
refl 12916
law 12918
subst 12917 69 6672 12782 12919
= 1 11911
* 499 1
* 117 70
= 12922 12923
spec 11456 5 11457
spec 12924 17 12925
subst 12921 12916 12909 12926 12919
subst 12913 12916 12914 12920 12927
subst 12913 12914 12508 12915 12928
refl 12910
law 12930
subst 12912 12909 12508 12929 12931
* 5612 6672
spec 12625 6672 12626
* 70 6672
* 153 3641
= 12936 11208
refl 12935
law 12938
subst 12937 70 5612 12633 12939
= 1 12936
spec 12608 6672 12638
subst 12941 12935 12895 12942 12939
subst 12908 12935 12933 12940 12943
subst 12908 12933 12910 12934 12944
subst 12908 12910 12509 12932 12945
refl 12896
law 12947
subst 12907 12895 12509 12946 12948
subst 12899 12900 12524 12905 12949
+ 12881 1
* 117 12951
+ 12897 411
= 12952 12953
spec 11425 12877 11426
spec 12954 5 12955
subst 12894 12896 12524 12950 12956
refl 12891
law 12958
subst 12893 12886 12524 12957 12959
+ 1 12888
= 12889 12961
refl 12887
law 12963
subst 12962 70 5612 12633 12964
subst 12890 12891 12530 12960 12965
spec 11425 1 11426
spec 10605 12878 12967
subst 12885 12887 12530 12966 12968
subst 12885 12530 12511 12547 12969
= 12504 411
= 12503 1
+ 12878 1
+ 12882 5
= 12974 1
+ 12877 13
+ 12881 8
+ 5 12951
= 12977 12978
* 17 4446
+ 12980 8
+ 12980 1
+ 5 12982
= 12981 12983
all 12984
spec 34 12877 1536
spec 12985 1 12986
spec 12979 5 12987
+ 12877 8
+ 12881 18
= 12990 12951
refl 12989
law 12992
subst 12991 8 13 10797 12993
+ 12882 1
+ 12881 25
= 12995 12996
+ 12980 5
+ 12998 1
= 12999 12981
all 13000
spec 23 12877 1536
spec 13001 5 13002
spec 12997 1 13003
subst 12975 12989 12976 12994 13004
subst 12975 12976 12879 12988 13005
= 12503 13
= 12502 1
* 5 12518
* 17 12521
= 13010 1
+ 5 12877
spec 4389 12877 4390
* 5 5612
+ 4024 13014
* 17 11206
+ 3134 13016
= 13017 1
+ 5 13014
+ 17 13016
= 13020 25
= 13016 1
* 64 17
spec 11526 17 11527
* 59 17
* 69 117
= 13026 1180
refl 13025
law 13028
subst 13027 59 64 12601 13029
= 1 13026
spec 84 17 12611
subst 13031 13025 13014 13032 13029
subst 13022 13025 13023 13030 13033
subst 13022 13023 12877 13024 13034
refl 13019
law 13036
subst 13021 13014 12877 13035 13037
+ 1 13016
= 13017 13039
refl 13015
law 13041
subst 13040 4024 5 10615 13042
subst 13018 13019 13012 13038 13043
spec 10622 5612 10623
subst 13011 13015 13012 13044 13045
subst 13011 13012 12878 13013 13046
= 12502 70
refl 549
law 13049
subst 13048 548 12518 12752 13050
subst 13008 13009 12878 13047 13051
refl 550
law 13053
subst 13007 549 12878 13052 13054
subst 12972 12973 12879 13006 13055
refl 551
law 13057
subst 12971 550 12879 13056 13058
subst 12876 12880 12511 12970 13059
refl 552
law 13061
subst 12875 551 12511 13060 13062
subst 12506 12857 12794 12874 13063
subst 12506 12794 12512 12856 13064
subst 12506 12512 554 12793 13065
gen 13066
gen 13067
gen 13068
mp 558 12500 13069
intro 13070
* 7288 5
* 7909 1
s 13073
= 13072 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
= 58 333
imp 13082 89
all 13083
spec 8687 198 1536
spec 397 1 1536
mp 397 13085 13086
= 118 132
imp 13088 89
all 13089
imp 13090 89
imp 768 191
imp 8551 13092
spec 5973 17 5974
spec 13093 117 13094
+ 198 5
= 13096 17
spec 563 5 1536
+ 6 17
= 13099 1
+ 51 13
+ 173 5
= 1 13102
= 13102 1
+ 3653 5
= 13105 1
+ 51 18
= 13107 376
refl 12046
law 13109
subst 13108 8 13 10797 13110
+ 3653 1
+ 51 25
= 13112 13113
spec 12556 5 12557
spec 13114 1 13115
subst 13106 12046 13101 13111 13116
= 13102 13
refl 7
law 13119
subst 13118 6 4383 4408 13120
subst 13104 12554 13101 13117 13121
subst 13103 7 13101 13122 13120
+ 376 5
spec 12556 1 12557
spec 12555 5 13125
= 13099 42
refl 13096
law 13128
subst 13127 198 376 6199 13129
subst 13100 13124 13101 13126 13130
subst 13100 13101 7 13123 13131
subst 13100 7 17 1536 13132
mp 13097 13098 13133
intro 13134
mp 565 13095 13135
mp 13091 13136 1536
mp 1714 13087 13137
* 8833 5
s 12423
= 13139 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
* 7288 1
* 7287 7287
* 7287 13149
s 13150
= 13148 13151
imp 13152 89
all 13153
= 376 7287
imp 13155 89
all 13156
imp 13157 89
spec 497 526 1536
= 376 701
imp 13160 89
all 13161
imp 13162 89
imp 402 13163
imp 10128 13164
spec 409 173 1536
spec 13165 333 13166
mp 10124 13167 10149
mp 8734 13168 1536
mp 13158 13159 13169
* 696 823
s 13171
* 13172 5
s 12408
= 13173 13174
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
* 370 17
* 370 8832
* 13182 13183
+ 13184 5
* 8833 13185
= 13186 13140
imp 13187 89
all 13188
imp 13189 89
* 449 7287
* 1324 13191
+ 13192 1
spec 13179 13193 1536
* 7288 13193
* 7909 13192
s 13196
= 13195 13197
spec 13188 13192 1536
= 13186 1
* 7288 13192
+ 13201 13148
* 8833 13184
+ 13203 13139
= 13204 1
+ 13201 13151
* 8832 8832
* 8832 13207
s 13208
+ 13203 13209
= 13210 1
* 651 13192
s 13212
+ 13201 13213
* 7847 13184
s 13215
+ 13203 13216
= 13217 1
+ 7288 651
* 13219 13192
s 13220
+ 8833 7847
* 13222 13184
s 13223
* 1 13184
s 13225
= 13224 13226
= 1 7938
= 7938 1
+ 449 173
* 13230 650
s 13231
+ 370 449
* 13233 657
s 13234
= 13235 1
+ 7287 651
s 13237
= 1 13222
+ 8833 1
+ 8832 1
s 13241
= 13240 13242
spec 11 7287 1536
spec 13243 651 13244
refl 13219
law 13246
subst 13239 13219 13238 13245 13247
= 13235 198
* 13233 1
+ 704 454
= 13250 13251
+ 696 5
* 13253 1
+ 9428 59
= 13254 13255
all 13256
spec 80 449 1536
spec 13257 173 13258
spec 13252 650 13259
refl 13232
law 13261
subst 13249 13231 13237 13260 13262
subst 13236 13238 13219 13248 13263
s 4808
= 7938 13265
+ 449 17
s 13267
= 1 13233
addS 449 17
law 13270
refl 13230
law 13272
subst 13269 13230 13268 13271 13273
= 696 198
+ 370 117
= 1 13276
refl 13267
law 13278
subst 13277 13267 132 1536 13279
refl 370
law 13281
subst 13275 132 13267 13280 13282
subst 10760 13268 13230 13274 13283
refl 7909
law 13285
subst 13266 370 13230 13284 13286
subst 13229 13232 13219 13264 13287
subst 13228 7909 13219 13288 13286
refl 13221
law 13290
subst 13227 13219 7909 13289 13291
+ 13201 13212
s 13293
+ 13203 13215
s 13295
= 13296 198
= 1 13223
* 13222 1
* 8833 1
* 7847 1
+ 13300 13301
= 13299 13302
+ 13172 5
* 13304 1
* 13172 1
+ 13306 59
= 13305 13307
all 13308
spec 80 7288 1536
spec 13309 651 13310
spec 13303 13192 13311
refl 13220
law 13313
subst 13298 13220 13293 13312 13314
refl 13294
law 13316
subst 13297 13293 13220 13315 13317
addS 13201 13212
law 13319
subst 13218 13294 13221 13318 13320
subst 13218 13221 13197 13292 13321
+ 13203 198
= 13210 13323
= 1 13215
= 13215 1
* 173 1324
* 650 13191
* 13327 13328
* 657 13183
* 1 13330
= 13331 13208
* 449 13182
= 1 13333
= 13333 1
* 173 5
* 449 13336
* 449 17
* 370 13338
= 13339 704
refl 13337
law 13341
subst 13340 13336 650 1536 13342
+ 12881 11206
+ 6672 13344
+ 5 13345
= 1 13339
= 13339 1
+ 5 6672
* 3655 13349
* 10732 11212
= 13351 1
+ 13349 13344
+ 11212 1
+ 17 12573
= 13354 13355
spec 10497 6672 10498
spec 13356 13344 13357
* 51 13349
* 117 13349
+ 13359 13360
* 51 11212
* 132 11212
+ 13362 13363
= 13364 1
+ 13349 13360
+ 11212 13363
= 13367 13354
= 13363 1
+ 11206 12881
+ 1 7039
= 12541 13371
spec 15 11206 1536
spec 13372 12881 13373
* 117 6672
+ 153 13375
* 132 3641
+ 151 13377
= 13378 1
+ 11206 13375
+ 7039 13377
= 13381 12541
= 13377 1
* 5 499
* 17 3098
= 13385 70
refl 13384
law 13387
subst 13386 499 3641 3648 13388
* 11206 17
* 7039 1
* 17 1035
= 13391 13392
spec 12609 117 12610
spec 13393 17 13394
* 153 17
* 151 117
= 13397 1180
refl 13396
law 13399
subst 13398 153 11206 11946 13400
= 1 13397
* 151 1
* 132 70
= 13403 13404
spec 11921 5 11922
spec 13405 17 13406
subst 13402 13396 13375 13407 13400
subst 13383 13396 13390 13401 13408
subst 13383 13390 13384 13395 13409
subst 13383 13384 12881 13389 13410
refl 13380
law 13412
subst 13382 13375 12881 13411 13413
+ 1 13377
= 13378 13415
refl 13376
law 13417
subst 13416 153 11206 11946 13418
subst 13379 13380 13370 13414 13419
* 132 25
+ 151 1035
= 13421 13422
spec 3684 5 3685
spec 13423 6672 13424
subst 13369 13376 13370 13420 13425
subst 13369 13370 13344 13374 13426
refl 13366
law 13428
subst 13368 13360 13344 13427 13429
+ 1 13363
= 13364 13431
= 13362 1
* 51 6672
+ 299 13434
+ 3292 11991
= 13436 1
+ 5 13434
+ 17 11991
= 13439 25
spec 56 6672 1536
refl 13438
law 13442
subst 13440 13434 6672 13441 13443
+ 1 11991
= 13436 13445
refl 13435
law 13447
subst 13446 299 5 3321 13448
subst 13437 13438 13349 13444 13449
spec 12011 6672 12017
subst 13433 13435 13349 13450 13451
refl 13361
law 13453
subst 13432 13359 13349 13452 13454
subst 13365 13366 13353 13430 13455
spec 12111 13349 12112
subst 13352 13361 13353 13456 13457
subst 13352 13353 13346 13358 13458
* 3655 13336
* 10732 13338
= 13461 12109
= 13338 1
* 3653 5
* 3655 17
= 13465 1
+ 299 69
+ 3292 499
= 13468 1
+ 5 69
+ 17 499
= 13471 25
refl 13470
law 13473
subst 13472 69 6672 12782 13474
= 13468 12906
refl 13467
law 13477
subst 13476 299 5 3321 13478
subst 13469 13470 13349 13475 13479
= 12090 12093
spec 10753 17 10754
spec 13481 5 13482
subst 13466 13467 13349 13480 13483
= 13338 5612
refl 13336
law 13486
subst 13485 173 3653 3716 13487
subst 13463 13464 13349 13484 13488
refl 13460
law 13490
subst 13462 13336 13349 13489 13491
* 1 13338
= 13339 13493
subst 13494 449 3655 11587 13342
subst 13348 13460 13350 13492 13495
subst 13348 13350 13346 13459 13496
subst 13347 13337 13346 13497 13342
+ 5 11206
* 3653 13499
+ 17 7039
* 3655 13501
= 13502 1
+ 6672 12881
+ 13499 13504
+ 3641 12980
+ 13501 13506
= 13507 1
+ 11206 13504
+ 5 13509
+ 7039 13506
+ 17 13511
= 13512 25
= 13511 1
+ 6672 13370
+ 7039 12980
+ 3641 13516
= 13517 12573
refl 13515
law 13519
subst 13518 13370 13344 13374 13520
+ 7039 12573
+ 3641 12541
= 13522 13523
+ 930 8
+ 930 1
+ 5 13526
= 13525 13527
all 13528
spec 34 11206 1536
spec 13529 6672 13530
spec 13524 12881 13531
subst 13514 13515 13345 13521 13532
refl 13510
law 13534
subst 13513 13509 13345 13533 13535
+ 13501 1
+ 17 12541
= 13537 13538
spec 10497 11206 10498
spec 13539 13504 13540
subst 13508 13510 13346 13536 13541
* 51 13499
* 17 13499
+ 13543 13544
* 51 13501
* 117 13501
+ 13546 13547
= 13548 1
+ 13499 13544
+ 13501 13547
= 13551 13537
= 13547 1
+ 69 13016
* 117 7039
+ 499 13555
= 13556 1
+ 6672 13016
+ 3641 13555
= 13559 12573
= 13555 1
* 6672 117
spec 12647 117 12648
* 499 132
= 13564 3533
refl 13026
law 13566
subst 13565 69 6672 12782 13567
= 1 13564
spec 12924 117 12925
subst 13569 13026 13016 13570 13567
subst 13561 13026 13562 13568 13571
subst 13561 13562 12881 13563 13572
refl 13558
law 13574
subst 13560 13016 12881 13573 13575
+ 1 13555
= 13556 13577
refl 13554
law 13579
subst 13578 69 6672 12782 13580
subst 13557 13558 13504 13576 13581
* 117 25
+ 499 411
= 13583 13584
spec 11425 5 11426
spec 13585 11206 13586
subst 13553 13554 13504 13582 13587
refl 13550
law 13589
subst 13552 13544 13504 13588 13590
+ 1 13547
= 13548 13592
= 13546 1
+ 299 12684
* 51 7039
+ 3292 13596
= 13597 1
+ 5 12684
+ 17 13596
= 13600 25
spec 56 11206 1536
refl 13599
law 13603
subst 13601 12684 11206 13602 13604
+ 1 13596
= 13597 13606
refl 13595
law 13608
subst 13607 299 5 3321 13609
subst 13598 13599 13499 13605 13610
spec 12011 11206 12017
subst 13594 13595 13499 13611 13612
refl 13545
law 13614
subst 13593 13543 13499 13613 13615
subst 13549 13550 13505 13591 13616
spec 13481 13499 13482
subst 13503 13545 13505 13617 13618
subst 13503 13505 13346 13542 13619
* 3653 1324
* 3655 13182
= 13622 12090
= 13182 1
* 3655 5
* 10732 17
= 13626 1
+ 299 153
+ 3292 151
= 13629 1
+ 5 153
+ 17 151
= 13632 25
refl 13631
law 13634
subst 13633 153 11206 11946 13635
+ 1 151
= 13629 13637
refl 13628
law 13639
subst 13638 299 5 3321 13640
subst 13630 13631 13499 13636 13641
spec 12111 5 12112
subst 13627 13628 13499 13642 13643
= 13182 5612
refl 1324
law 13646
subst 13645 449 3655 11587 13647
subst 13624 13625 13499 13644 13648
refl 13621
law 13650
subst 13623 1324 13499 13649 13651
* 1 13182
= 13333 13653
refl 13327
law 13655
subst 13654 173 3653 3716 13656
subst 13335 13621 13500 13652 13657
subst 13335 13500 13346 13620 13658
subst 13335 13346 13337 13498 13659
subst 13335 13337 7287 13343 13660
subst 13334 13327 7287 13661 13656
* 8832 1
= 13663 13208
= 1 13330
= 13330 1
* 650 449
* 13667 7287
* 657 370
* 13669 8832
* 1 8832
= 13670 13671
spec 6686 449 6687
refl 13668
law 13674
subst 13672 13667 7287 13673 13675
= 1 13670
* 13669 1
* 657 704
= 13678 13679
spec 6714 449 6715
spec 13680 7287 13681
subst 13677 13668 13328 13682 13675
subst 13666 13668 13149 13676 13683
refl 13328
law 13685
subst 13665 13328 13149 13684 13686
refl 13150
law 13688
subst 13664 13149 13328 13687 13689
subst 13332 7287 13327 13662 13690
* 13182 1
* 7847 13692
* 13333 6118
= 13693 13694
* 7893 59
* 701 6362
= 13696 13697
all 13698
* 5138 59
* 996 70
= 13700 13701
all 13702
all 13703
spec 505 173 1536
spec 13704 650 13705
spec 13699 1324 13706
spec 13695 13191 13707
subst 13326 13329 13150 13691 13708
refl 13212
law 13710
subst 13325 13212 13150 13709 13711
refl 13206
law 13713
subst 13324 13150 13212 13712 13714
subst 13211 13214 13197 13322 13715
+ 13203 1
= 13204 13717
refl 13202
law 13719
subst 13718 13148 13151 1536 13720
subst 13205 13206 13197 13716 13721
+ 13184 1
* 8833 13723
+ 13203 13300
= 13724 13725
* 13172 8
+ 13173 13306
= 13727 13728
all 13729
spec 74 7288 1536
spec 13730 13192 13731
spec 13726 1 13732
subst 13200 13202 13197 13722 13733
mp 13198 13199 13734
intro 13735
mp 13190 13194 13736
intro 13737
mp 13181 1536 13738
intro 13739
gen 13740
mp 13154 13170 13741
intro 13742
dne 13743
mp 13147 1536 13744
intro 13745
gen 13746
mp 13084 13138 13747
intro 13748
dne 13749
mp 13081 1536 13750
intro 13751
gen 13752
mp 226 1536 13753
intro 13754
dne 13755
intro 13756
intro 13757
intro 13758
intro 13759
gen 13760
gen 13761
gen 13762
gen 13763
mp 547 13071 13764
intro 13765
* 3098 69
= 13767 1
* 117 83
* 117 69
* 132 13770
= 13771 1
* 117 11525
* 151 153
= 1 13774
spec 13405 70 13406
refl 501
law 13777
subst 13775 501 13773 13776 13778
= 13771 1035
= 13770 1
* 17 153
= 1 13782
= 13782 1
= 13782 70
refl 11525
law 13786
subst 13785 70 5612 12633 13787
subst 13784 13014 12877 13035 13788
subst 13783 11525 12877 13789 13787
* 17 64
= 13375 1
* 1 69
= 13384 59
refl 13793
law 13795
subst 13794 69 6672 12782 13796
* 5612 5
spec 12625 5 12626
* 70 5
= 13396 5612
refl 13800
law 13802
subst 13801 70 5612 12633 13803
= 1 13396
spec 12608 5 12638
subst 13805 13800 13791 13806 13803
subst 13792 13800 13798 13804 13807
subst 13792 13798 13793 13799 13808
subst 13792 13793 12877 13797 13809
= 13770 411
refl 83
law 13812
subst 13811 59 64 12601 13813
subst 13781 13791 12877 13810 13814
subst 13781 12877 11525 13790 13815
refl 13769
law 13817
subst 13780 83 11525 13816 13818
subst 13772 13773 501 13779 13819
spec 11920 59 11923
subst 13768 13769 501 13820 13821
gen 13822
gen 13823
gen 13824
gen 13825
mp 506 13766 13826
intro 13827
spec 488 1 1536
mp 402 13829 1536
* 173 1
* 17 12507
s 13832
= 13831 13833
imp 13834 89
all 13835
imp 13836 89
s 59
* 6 13838
= 13839 492
spec 13835 13838 1536
s 64
* 198 13842
* 1 1
* 1 13844
s 13845
= 13843 13846
subst 1065 5 198 1536 2792
* 6 5
s 13849
* 7527 13850
= 13851 1
+ 13844 13845
+ 13844 13853
+ 13844 13854
+ 1 13855
+ 1 13856
+ 1 13857
+ 51 13858
+ 51 13859
* 198 198
* 198 13861
s 13862
* 6 6
* 6 13864
s 13865
= 1 13866
= 13866 1
+ 13859 51
+ 490 491
+ 490 13870
+ 490 13871
+ 5 13872
+ 5 13873
+ 5 13874
+ 51 13875
+ 13876 51
= 13877 1
+ 13858 51
+ 51 13879
+ 13875 51
+ 51 13881
= 13882 376
= 13881 1
+ 51 13857
+ 1 13885
spec 12047 13857 12049
+ 13857 51
+ 1 13888
+ 13874 51
+ 5 13890
= 13891 8
= 13890 1
+ 51 13856
+ 1 13894
spec 12047 13856 12049
+ 13856 51
+ 1 13897
+ 13873 51
+ 5 13899
= 13900 8
= 13899 1
+ 51 13855
+ 1 13903
spec 12047 13855 12049
+ 13855 51
+ 1 13906
+ 13872 51
+ 5 13908
= 13909 8
= 13908 1
+ 51 13854
+ 13844 13912
+ 490 376
+ 490 1
+ 51 13915
= 13914 13916
+ 12507 8
+ 12507 1
+ 5 13919
= 13918 13920
all 13921
spec 34 13844 1536
spec 13922 51 13923
spec 13917 13854 13924
+ 13854 51
+ 13844 13926
+ 13871 51
+ 490 13928
= 13929 13915
= 13928 1
+ 51 13853
+ 13844 13932
spec 13917 13853 13924
+ 13853 51
+ 13844 13935
+ 13870 51
+ 490 13937
= 13938 13915
= 13937 1
+ 51 13845
+ 13844 13941
spec 13917 13845 13924
+ 13845 51
+ 13844 13944
+ 491 51
+ 490 13946
= 13947 13915
+ 491 1
+ 1 491
= 13949 13950
spec 15 13845 1536
spec 13951 51 13952
refl 13945
law 13954
subst 13948 13944 13941 13953 13955
+ 13870 1
+ 490 13949
= 13957 13958
+ 12507 5
+ 13960 1
= 13961 13918
all 13962
spec 23 13844 1536
spec 13963 13845 13964
spec 13959 51 13965
subst 13940 13945 13942 13956 13966
subst 13940 13942 13932 13943 13967
refl 13936
law 13969
subst 13939 13935 13932 13968 13970
+ 13871 1
+ 490 13957
= 13972 13973
spec 13963 13853 13964
spec 13974 51 13975
subst 13931 13936 13933 13971 13976
subst 13931 13933 13912 13934 13977
refl 13927
law 13979
subst 13930 13926 13912 13978 13980
+ 13872 1
+ 490 13972
= 13982 13983
spec 13963 13854 13964
spec 13984 51 13985
subst 13911 13927 13913 13981 13986
subst 13911 13913 13903 13925 13987
refl 13907
law 13989
subst 13910 13906 13903 13988 13990
+ 13873 1
+ 5 13982
= 13992 13993
spec 22 13855 10540
spec 13994 51 13995
subst 13902 13907 13904 13991 13996
subst 13902 13904 13894 13905 13997
refl 13898
law 13999
subst 13901 13897 13894 13998 14000
+ 13874 1
+ 5 13992
= 14002 14003
spec 22 13856 10540
spec 14004 51 14005
subst 13893 13898 13895 14001 14006
subst 13893 13895 13885 13896 14007
refl 13889
law 14009
subst 13892 13888 13885 14008 14010
+ 13875 1
+ 5 14002
= 14012 14013
spec 22 13857 10540
spec 14014 51 14015
subst 13884 13889 13886 14011 14016
subst 13884 13886 13859 13887 14017
refl 13880
law 14019
subst 13883 13879 13859 14018 14020
+ 13876 1
+ 51 14012
= 14022 14023
spec 12556 13858 12557
spec 14024 51 14025
subst 13878 13880 13860 14021 14026
s 13859
= 1 13877
+ 13859 0
s 14030
+ 13876 0
s 14032
= 14033 198
add0 13859
law 14035
refl 14031
law 14037
subst 14034 14030 13859 14036 14038
addS 13859 0
law 14040
subst 13878 14031 14028 14039 14041
refl 13869
law 14043
subst 14029 13869 14028 14042 14044
= 13866 198
= 13865 1
+ 1 13844
+ 1 14048
+ 51 14049
* 376 14050
+ 5 490
+ 5 14052
+ 51 14053
* 4383 14054
= 14055 1
+ 1 13854
+ 14050 14057
+ 5 13871
+ 14054 14059
= 14060 1
+ 14049 14057
+ 51 14062
+ 14053 14059
+ 51 14064
= 14065 376
= 14064 1
+ 14048 14057
+ 1 14068
+ 14052 14059
+ 5 14070
= 14071 8
= 14070 1
+ 13844 14057
+ 1 14074
+ 490 14059
+ 5 14076
= 14077 8
+ 490 8
+ 5 13915
= 14079 14080
spec 13922 1 13923
spec 14081 13854 14082
refl 14075
law 14084
subst 14078 14074 13856 14083 14085
+ 14052 1
= 14087 14080
spec 22 13844 10540
spec 14088 14057 14089
subst 14073 14075 13857 14086 14090
refl 14069
law 14092
subst 14072 14068 13857 14091 14093
+ 14053 1
+ 5 14087
= 14095 14096
spec 22 14048 10540
spec 14097 14057 14098
subst 14067 14069 13858 14094 14099
refl 14063
law 14101
subst 14066 14062 13858 14100 14102
+ 14054 1
+ 51 14095
= 14104 14105
spec 12556 14049 12557
spec 14106 14057 14107
subst 14061 14063 13859 14103 14108
* 51 14050
* 1 14050
+ 14110 14111
* 51 14054
* 5 14054
+ 14113 14114
= 14115 1
+ 14050 14111
+ 14054 14114
= 14118 14104
= 14114 1
* 1 14049
+ 52 14121
* 5 14053
+ 4024 14123
= 14124 1
+ 1 14121
+ 5 14123
= 14127 8
= 14123 1
* 1 14048
+ 13844 14130
* 5 14052
+ 490 14132
= 14133 13915
* 5 8
+ 490 59
= 14135 14136
spec 73 1 4043
spec 14137 13844 14138
refl 14131
law 14140
subst 14134 14130 13853 14139 14141
spec 14137 14048 14138
subst 14129 14131 13854 14142 14143
refl 14126
law 14145
subst 14128 14121 13854 14144 14146
+ 1 14123
= 14124 14148
refl 14122
law 14150
subst 14149 52 1 4030 14151
subst 14125 14126 14057 14147 14152
spec 4042 14049 4044
subst 14120 14122 14057 14153 14154
refl 14117
law 14156
subst 14119 14111 14057 14155 14157
+ 1 14114
= 14115 14159
= 14113 1
* 51 14049
+ 12681 14162
* 51 14053
+ 12681 14164
= 14165 1
+ 51 14162
+ 51 14164
= 14168 376
= 14164 1
* 51 14048
+ 55 14171
* 51 14052
+ 299 14173
= 14174 1
+ 1 14171
+ 5 14173
= 14177 8
= 14173 1
* 51 13844
+ 55 14180
* 51 490
+ 299 14182
= 14183 1
+ 1 14180
+ 5 14182
= 14186 8
spec 56 13844 1536
refl 14185
law 14189
subst 14187 14180 13844 14188 14190
+ 1 14182
= 14183 14192
refl 14181
law 14194
subst 14193 55 1 4445 14195
subst 14184 14185 14048 14191 14196
spec 12015 1 12016
spec 12014 13844 14198
subst 14179 14181 14048 14197 14199
refl 14176
law 14201
subst 14178 14171 14048 14200 14202
+ 1 14173
= 14174 14204
refl 14172
law 14206
subst 14205 55 1 4445 14207
subst 14175 14176 14049 14203 14208
spec 12014 14048 14198
subst 14170 14172 14049 14209 14210
refl 14167
law 14212
subst 14169 14162 14049 14211 14213
+ 1 14164
= 14165 14215
refl 14163
law 14217
subst 14216 12681 51 12696 14218
subst 14166 14167 14050 14214 14219
spec 12703 14049 12704
subst 14161 14163 14050 14220 14221
refl 14112
law 14223
subst 14160 14110 14050 14222 14224
subst 14116 14117 14058 14158 14225
spec 10753 1 10754
spec 10752 14050 14227
subst 14056 14112 14058 14226 14228
subst 14056 14058 13859 14109 14229
* 376 13861
* 4383 13864
= 14232 10750
= 13864 1
* 376 376
* 4383 4383
= 14236 1
+ 376 14048
spec 12555 14048 13125
* 1 376
+ 12701 14240
* 51 4383
* 5 4383
+ 14242 14243
= 14244 1
+ 376 14240
+ 4383 14243
= 14247 12554
= 14243 1
+ 52 13844
+ 4024 490
+ 1 490
= 14251 14252
refl 14250
law 14254
subst 14253 52 1 4030 14255
spec 4042 1 4044
subst 14249 14250 14048 14256 14257
refl 14246
law 14259
subst 14248 14240 14048 14258 14260
+ 1 14243
= 14244 14262
= 14242 1
+ 12681 299
= 14265 1
+ 51 55
+ 51 299
= 14268 376
refl 14267
law 14270
subst 14269 55 1 4445 14271
+ 1 299
= 14265 14273
refl 12702
law 14275
subst 14274 12681 51 12696 14276
subst 14266 14267 376 14272 14277
spec 12703 1 12704
subst 14264 12702 376 14278 14279
refl 14241
law 14281
subst 14263 12701 376 14280 14282
subst 14245 14246 14238 14261 14283
spec 10752 376 14227
subst 14237 14241 14238 14284 14285
subst 14237 14238 14050 14239 14286
* 376 198
* 4383 6
= 14289 10750
refl 14288
law 14291
subst 14290 198 376 6199 14292
* 1 6
= 13864 14294
refl 13861
law 14296
subst 14295 198 376 6199 14297
subst 14234 14288 14235 14293 14298
subst 14234 14235 14050 14287 14299
refl 14231
law 14301
subst 14233 13861 14050 14300 14302
* 1 13864
= 13865 14304
refl 13862
law 14306
subst 14305 198 376 6199 14307
subst 14047 14231 14051 14303 14308
subst 14047 14051 13859 14230 14309
refl 13863
law 14311
subst 14046 13862 13859 14310 14312
subst 13868 14028 13869 14045 14313
subst 13868 13869 13860 14027 14314
subst 13867 13863 13860 14315 14312
+ 51 376
+ 51 14048
* 14317 14318
+ 51 4383
+ 51 14052
* 14320 14321
= 14322 1
+ 1 14057
+ 51 14324
+ 14318 14325
+ 5 14059
+ 51 14327
+ 14321 14328
= 14329 1
+ 14048 14325
+ 51 14331
+ 14052 14328
+ 51 14333
= 14334 376
= 14333 1
+ 13844 14325
+ 1 14337
+ 490 14328
+ 5 14339
= 14340 8
= 14339 1
+ 13844 14324
+ 51 14343
+ 490 14327
+ 51 14345
= 14346 376
= 14345 1
spec 14081 14057 14082
subst 14348 14075 13857 14086 14349
refl 14344
law 14351
subst 14347 14343 13857 14350 14352
spec 13917 14324 13924
subst 14342 14344 13885 14353 14354
refl 14338
law 14356
subst 14341 14337 13885 14355 14357
spec 14088 14325 14089
subst 14336 14338 13886 14358 14359
subst 14336 13886 13859 13887 14360
refl 14332
law 14362
subst 14335 14331 13859 14361 14363
+ 14321 1
+ 51 14087
= 14365 14366
spec 12556 14048 12557
spec 14367 14325 14368
subst 14330 14332 13860 14364 14369
* 51 14318
* 376 14318
+ 14371 14372
* 51 14321
* 4383 14321
+ 14374 14375
= 14376 1
+ 14318 14372
+ 14321 14375
= 14379 14365
= 14375 1
+ 1 13853
+ 14318 14382
+ 5 13870
+ 14321 14384
= 14385 1
+ 14048 14382
+ 51 14387
+ 14052 14384
+ 51 14389
= 14390 376
= 14389 1
+ 13844 14382
+ 1 14393
+ 490 14384
+ 5 14395
= 14396 8
spec 14081 13853 14082
refl 14394
law 14399
subst 14397 14393 14057 14398 14400
spec 14088 14382 14089
subst 14392 14394 14324 14401 14402
refl 14388
law 14404
subst 14391 14387 14324 14403 14405
spec 14367 14382 14368
subst 14386 14388 14325 14406 14407
* 1 14318
+ 14371 14409
* 5 14321
+ 14374 14411
= 14412 1
+ 14318 14409
+ 14321 14411
= 14415 14365
= 14411 1
+ 52 14130
+ 4024 14132
= 14419 1
+ 1 14130
+ 5 14132
= 14422 8
refl 14421
law 14424
subst 14423 14130 13853 14139 14425
+ 1 14132
= 14419 14427
refl 14418
law 14429
subst 14428 52 1 4030 14430
subst 14420 14421 14382 14426 14431
spec 4042 14048 4044
subst 14417 14418 14382 14432 14433
refl 14414
law 14435
subst 14416 14409 14382 14434 14436
+ 1 14411
= 14412 14438
= 14374 1
+ 12681 14171
+ 12681 14173
= 14442 1
+ 51 14171
+ 51 14173
= 14445 376
refl 14444
law 14447
subst 14446 14171 14048 14200 14448
= 14442 14204
refl 14441
law 14451
subst 14450 12681 51 12696 14452
subst 14443 14444 14318 14449 14453
spec 12703 14048 12704
subst 14440 14441 14318 14454 14455
refl 14410
law 14457
subst 14439 14371 14318 14456 14458
subst 14413 14414 14383 14437 14459
spec 10752 14318 14227
subst 14381 14410 14383 14460 14461
subst 14381 14383 14325 14408 14462
refl 14378
law 14464
subst 14380 14372 14325 14463 14465
+ 1 14375
= 14376 14467
refl 14373
law 14469
subst 14468 14371 14318 14456 14470
subst 14377 14378 14326 14466 14471
* 14320 1
+ 55 10750
= 14473 14474
spec 10753 376 10754
spec 14475 14318 14476
subst 14323 14373 14326 14472 14477
subst 14323 14326 13860 14370 14478
* 198 1
s 14480
* 14317 14481
* 14320 13850
= 14483 14473
= 13850 1
+ 14048 51
+ 14052 51
= 14487 1
+ 51 13844
+ 1 14489
spec 12047 13844 12049
+ 13844 51
+ 1 14492
+ 490 51
+ 5 14494
= 14495 8
= 13915 14252
spec 15 13844 1536
spec 14497 51 14498
refl 14493
law 14500
subst 14496 14492 14489 14499 14501
spec 14088 51 14089
subst 14488 14493 14490 14502 14503
subst 14488 14490 14318 14491 14504
s 14048
= 1 14487
+ 14048 0
s 14508
+ 14052 0
s 14510
= 14511 198
add0 14048
law 14513
refl 14509
law 14515
subst 14512 14508 14048 14514 14516
addS 14048 0
law 14518
subst 14488 14509 14506 14517 14519
refl 14486
law 14521
subst 14507 14486 14506 14520 14522
= 13850 198
= 13849 1
* 376 1
* 4383 5
= 14527 1
+ 55 13844
+ 299 490
= 14530 14252
refl 14529
law 14532
subst 14531 55 1 4445 14533
spec 10752 1 14227
subst 14528 14529 14048 14534 14535
= 13849 64
refl 14480
law 14538
subst 14537 198 376 6199 14539
subst 14525 14526 14048 14536 14540
refl 14481
law 14542
subst 14524 14480 14048 14541 14543
subst 14485 14506 14486 14523 14544
subst 14485 14486 14318 14505 14545
refl 14482
law 14547
subst 14484 14481 14318 14546 14548
* 1 13850
= 13851 14550
s 198
= 7527 1
+ 376 51
+ 4383 51
= 14555 1
+ 51 6173
+ 51 4388
= 14558 376
refl 14557
law 14560
subst 14559 6173 376 6175 14561
spec 12555 51 13125
subst 14556 14557 14317 14562 14563
s 376
= 1 14555
+ 376 0
s 14567
+ 4383 0
s 14569
= 14570 198
add0 376
law 14572
refl 14568
law 14574
subst 14571 14567 376 14573 14575
addS 376 0
law 14577
subst 14556 14568 14565 14576 14578
refl 14554
law 14580
subst 14566 14554 14565 14579 14581
= 7527 198
refl 14552
law 14584
subst 14583 198 376 6199 14585
subst 14553 14565 14554 14582 14586
subst 14553 14554 14317 14564 14587
* 14552 14481
refl 14589
law 14590
subst 14551 14552 14317 14588 14591
subst 13852 14482 14319 14549 14592
subst 13852 14319 13860 14479 14593
subst 13852 13860 13863 14316 14594
subst 13847 198 5 13848 14595
mp 13840 13841 14596
intro 14597
mp 13837 1536 14598
intro 14599
gen 14600
mp 201 13830 14601
intro 14602
dne 14603
intro 14604
gen 14605
mp 498 13828 14606
intro 14607
spec 203 1 1536
spec 2772 1 2773
mp 402 14610 1536
mp 2431 14611 6269
intro 14612
mp 197 14609 14613
intro 14614
gen 14615
mp 489 14608 14616
intro 14617
imp 476 89
all 14619
= 9221 17
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 749 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
* 198 5
spec 466 14631 1536
spec 14630 17 14632
imp 757 89
all 14634
imp 14635 89
spec 14634 1 1536
imp 9228 757
* 527 1
+ 14639 5
= 14640 650
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
imp 7004 14645
imp 14646 89
imp 14647 7013
all 14648
= 469 657
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 323 14654
imp 14655 89
= 657 325
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 323 14661
imp 14662 89
imp 14656 14663
all 14664
all 14665
spec 480 117 1536
spec 14666 17 14667
spec 14649 5 14668
spec 14638 1 14669
mp 476 14670 1536
mp 332 14637 14671
intro 14672
mp 14636 1536 14673
intro 14674
gen 14675
mp 14620 14633 14676
intro 14677
dne 14678
gen 14679
gen 14680
gen 14681
mp 487 14618 14682
intro 14683
mp 475 1536 9367
intro 14685
dne 14686
mp 323 1536 14687
mp 473 1536 1536
intro 14689
intro 14690
mp 475 1536 14691
intro 14692
dne 14693
spec 606 1 1536
= 1 9380
subst 14696 469 132 1536 9390
subst 6732 469 325 9391 14697
mp 326 14695 14698
intro 14699
mp 608 1536 14700
intro 14701
gen 14702
mp 472 14694 14703
intro 14704
dne 14705
mp 329 14688 14706
intro 14707
intro 14708
gen 14709
gen 14710
gen 14711
gen 14712
mp 481 14684 14713
intro 14714
= 455 173
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 453 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 465 14725
all 14726
+ 13831 5
= 14728 0
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 5922 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
ind 465
+ 58 0
= 14740 0
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
imp 397 14745
imp 14746 89
spec 14736 0 1536
mp 397 1536 13086
* 198 0
+ 14750 0
= 14751 0
spec 14742 0 1536
* 6 0
+ 14754 0
= 14755 1
mul0 198
law 14757
add0 14750
law 14759
subst 14756 14750 0 14758 14760
mp 14752 14753 14761
intro 14762
mp 14744 14749 14763
intro 14764
mp 14747 14748 14765
intro 14766
mp 14738 14739 14767
+ 704 5
= 14769 449
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 12189 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
mp 459 1536 1536
intro 14780
intro 14781
mp 461 1536 14782
intro 14783
dne 14784
+ 9428 5
= 14786 370
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 12271 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
= 6 449
imp 14797 89
= 7226 370
imp 14799 89
all 14800
imp 14801 89
+ 704 173
= 14803 449
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 14802 14808
imp 14809 89
spec 14794 6 1536
imp 4387 89
= 7231 5
imp 14813 89
all 14814
imp 14815 89
imp 14812 14816
imp 3023 14817
spec 215 6 1536
spec 14818 449 14819
mp 8567 14820 1536
mp 14798 14821 1536
mp 14802 1536 14822
+ 454 6
= 14824 173
spec 14805 1 1536
+ 701 173
= 14827 1
s 455
s 9412
= 14830 198
refl 14829
law 14832
subst 14831 455 17 1536 14833
addS 454 5
law 14835
subst 14828 14829 173 14834 14836
mp 14825 14826 14837
intro 14838
mp 14807 14823 14839
intro 14840
mp 14810 14811 14841
intro 14842
mp 14796 1536 14843
intro 14844
+ 704 0
= 14846 449
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
imp 10128 14851
imp 14852 89
spec 14794 0 1536
spec 397 117 1536
mp 10128 1536 14855
* 449 198
+ 14857 0
= 14858 173
spec 14848 198 1536
+ 9855 0
= 14861 1
+ 454 449
= 9696 1
+ 64 1
+ 64 173
= 14865 14866
= 1 370
= 1 173
refl 6
law 14870
subst 14869 6 449 1536 14871
refl 449
law 14873
subst 14868 449 6 14872 14874
+ 58 6
refl 14876
law 14877
subst 14867 6 449 14875 14878
subst 14864 14824 173 14837 14879
mulS 449 1
law 14881
add0 14857
law 14883
subst 14862 14857 14863 14882 14884
subst 14862 14863 173 14880 14885
mp 14859 14860 14886
intro 14887
mp 14850 14856 14888
intro 14889
mp 14853 14854 14890
intro 14891
mp 14796 1536 14892
intro 14893
mp 14798 14845 14894
intro 14895
dne 14896
mp 14796 1536 14897
intro 14898
gen 14899
mp 458 14785 14900
intro 14901
dne 14902
intro 14903
mp 461 1536 9586
intro 14905
dne 14906
mp 453 14904 14907
mp 14779 1536 14908
intro 14909
gen 14910
mp 464 1536 14911
intro 14912
dne 14913
intro 14914
gen 14915
mp 14727 14768 14916
gen 14917
mp 467 14715 14918
intro 14919
= 8 449
imp 14921 89
all 14922
imp 14923 89
imp 14924 244
imp 402 14925
all 14926
imp 14927 438
imp 14928 89
imp 14929 89
imp 402 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 446 14935
all 14936
= 8 0
imp 14938 89
all 14939
imp 14940 89
imp 14941 244
imp 402 14942
all 14943
imp 14944 205
imp 14945 89
imp 14946 89
imp 402 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
ind 446
= 59 173
imp 14954 89
all 14955
imp 14956 89
imp 14941 14957
imp 402 14958
all 14959
imp 107 89
imp 14960 14961
imp 14962 89
imp 14963 89
imp 397 14964
imp 14965 89
spec 14950 198 1536
= 376 0
imp 14968 89
all 14969
imp 14970 89
spec 186 0 1536
spec 2783 1 2784
spec 2782 0 14973
mp 402 14974 1536
mp 14941 14975 1536
mp 14971 14972 14976
intro 14977
dne 14978
intro 14979
intro 14980
gen 14981
mp 14960 1536 14982
mp 107 14983 9203
intro 14984
mp 14963 14749 14985
intro 14986
mp 14966 14967 14987
intro 14988
mp 14952 14953 14989
= 8 370
imp 14991 89
all 14992
imp 14993 89
imp 14994 244
imp 402 14995
all 14996
imp 768 89
imp 14997 14998
imp 14999 89
imp 15000 89
imp 402 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
* 5 173
= 376 15007
imp 15008 89
all 15009
imp 15010 89
* 17 449
= 59 15012
imp 15013 89
all 15014
imp 15015 89
imp 14924 15016
imp 402 15017
all 15018
= 118 15007
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 15019 15024
imp 15025 89
imp 15026 89
imp 15011 15027
imp 15028 89
spec 15004 14294 1536
= 376 173
imp 15031 89
all 15032
imp 15033 89
spec 409 1 1536
spec 408 6 15035
mp 402 15036 1536
spec 397 5 1536
mp 15034 15037 15038
mp 15011 1536 15039
imp 14869 89
= 70 153
imp 15042 89
all 15043
imp 15044 89
imp 1468 15045
spec 422 1 1536
spec 421 5 15047
spec 15046 173 15048
imp 514 248
imp 402 15050
spec 15051 1 1536
mp 402 15052 1536
spec 221 17 12389
spec 214 173 2808
mp 14924 15055 1536
mp 15041 15056 1536
mp 453 15054 15057
mp 434 15053 15058
mp 244 15049 15059
mp 15016 1536 15060
intro 15061
= 64 15007
spec 15014 5 1536
= 5612 15012
subst 1379 1 173 1536 3491
* 1 449
= 454 15067
spec 66 173 1536
spec 15068 5 15069
subst 15065 173 1 15066 15070
mp 15063 15064 15071
intro 15072
mp 15016 1536 15073
intro 15074
mp 15041 15062 15075
intro 15076
dne 15077
intro 15078
intro 15079
gen 15080
mp 15019 1536 15081
= 8 15007
imp 15083 89
all 15084
imp 15085 89
spec 2893 1 2894
spec 3287 14294 15087
mp 126 15088 1536
spec 429 1 1536
spec 428 6 15090
mp 15034 15091 15038
mp 15086 15089 15092
mp 15023 15082 15093
intro 15094
mp 15026 15040 15095
intro 15096
mp 15029 15030 15097
intro 15098
intro 15099
mp 126 1536 1536
intro 15101
intro 15102
mp 439 1536 15103
intro 15104
dne 15105
mp 126 15100 15106
intro 15107
mp 437 1536 1536
intro 15109
intro 15110
mp 439 1536 15111
intro 15112
dne 15113
mp 437 15108 15114
intro 15115
mp 440 1536 1536
intro 15117
intro 15118
mp 442 1536 15119
intro 15120
dne 15121
mp 440 15116 15122
intro 15123
mp 442 1536 8529
intro 15125
dne 15126
mp 402 15124 15127
intro 15128
mp 443 15129 1536
mp 15006 1536 15130
intro 15131
gen 15132
mp 445 1536 15133
intro 15134
dne 15135
intro 15136
gen 15137
mp 14937 14990 15138
gen 15139
mp 448 14920 15140
intro 15141
+ 3134 1
= 15143 69
imp 15144 89
all 15145
imp 15146 89
= 25 3134
imp 15148 89
all 15149
imp 15150 89
= 3113 5
imp 15152 89
all 15153
imp 15154 89
imp 15155 126
imp 3121 15156
spec 3288 4024 3289
spec 15157 59 15158
= 5 4024
spec 3317 4024 3318
= 1 3134
refl 4024
law 15163
subst 15162 4024 5 10615 15164
mp 15160 15161 15165
mp 15151 15159 15166
= 3113 153
imp 15168 89
all 15169
imp 15170 89
imp 402 15171
imp 3178 15172
= 152 2620
imp 15174 89
all 15175
imp 15176 89
imp 113 15177
imp 3182 15178
all 15179
= 1974 117
imp 15181 89
all 15182
imp 15183 89
= 3193 153
imp 15185 89
all 15186
imp 15187 89
imp 113 15188
imp 15184 15189
all 15190
all 15191
spec 162 5 1536
spec 15192 5 15193
spec 15180 51 15194
spec 15173 1 15195
mp 3352 15196 3386
mp 402 15197 1536
mp 15147 15167 15198
intro 15199
gen 15200
gen 15201
mp 430 15142 15202
intro 15203
= 1035 499
imp 15205 89
all 15206
imp 15207 89
* 117 64
= 15209 69
spec 15206 64 1536
* 132 6672
= 15212 1
* 411 5
* 2620 17
= 15215 5612
refl 15214
law 15217
subst 15216 411 17 1536 15218
= 1 15215
spec 11921 1 11922
spec 11455 5 15221
subst 15220 15214 15209 15222 15218
subst 15213 15214 69 15219 15223
mp 15210 15211 15224
intro 15225
mp 15208 1536 15226
intro 15227
gen 15228
mp 414 1536 15229
intro 15230
dne 15231
intro 15232
gen 15233
gen 15234
gen 15235
mp 423 15204 15236
intro 15237
+ 12681 1
= 15239 69
imp 15240 89
all 15241
imp 15242 89
= 376 12681
imp 15244 89
all 15245
imp 15246 89
= 15239 5
imp 15248 89
all 15249
imp 15250 89
imp 15251 402
imp 15247 15252
spec 2783 12681 2784
spec 15253 59 15254
= 51 12681
imp 2762 402
spec 115 51 1536
spec 15257 12681 15258
= 1 12681
refl 12681
law 15261
subst 15260 12681 51 12696 15262
mp 15256 15259 15263
mp 15247 15255 15264
= 15239 153
imp 15266 89
all 15267
imp 15268 89
imp 402 15269
imp 635 15270
= 3293 2620
imp 15272 89
all 15273
imp 15274 89
imp 113 15275
imp 510 15276
all 15277
spec 3377 5 3378
spec 15278 51 15279
spec 15271 1 15280
mp 380 15281 1536
mp 402 15282 1536
mp 15243 15265 15283
intro 15284
intro 15285
gen 15286
gen 15287
mp 410 15238 15288
intro 15289
imp 102 397
spec 180 0 1536
spec 15291 1 15292
mp 102 15293 2437
gen 15294
mp 398 15290 15295
intro 15296
+ 13182 1
= 15298 153
imp 15299 89
all 15300
imp 15301 89
= 382 13182
imp 15303 89
all 15304
imp 15305 89
* 333 117
s 15307
+ 15308 1
= 15309 8220
imp 15310 89
all 15311
imp 15312 89
+ 8220 1
= 15314 5
imp 15315 89
all 15316
imp 15317 89
= 15309 5
imp 15319 89
all 15320
imp 15321 89
imp 15318 15322
imp 15313 15323
* 650 132
s 15325
+ 15326 1
= 15327 17
imp 15328 89
all 15329
imp 15330 89
= 15327 5
imp 15332 89
all 15333
imp 15334 89
imp 113 15335
imp 15331 15336
all 15337
spec 130 12501 1536
spec 15338 1324 15339
spec 15324 70 15340
+ 151 51
+ 15342 1
= 15343 13182
imp 15344 89
all 15345
imp 15346 89
= 382 15342
imp 15348 89
all 15349
imp 15350 89
+ 15307 51
= 15309 15352
imp 15353 89
all 15354
imp 15355 89
+ 15352 1
= 15357 5
imp 15358 89
all 15359
imp 15360 89
imp 15361 15322
imp 15356 15362
+ 153 51
spec 15338 15364 15339
spec 15363 1324 15365
= 12501 15364
= 381 1
imp 15368 15322
spec 115 12501 1536
spec 15369 15364 15370
= 1 15342
= 15342 1
spec 13372 51 13373
= 15342 6173
refl 15364
law 15376
subst 15375 153 11206 11946 15377
subst 15373 12728 12521 15374 15378
subst 15372 15364 12521 15379 15377
s 11206
+ 7039 51
= 1 15382
= 15382 1
+ 7039 0
s 15385
= 15386 198
add0 11206
law 15388
refl 12734
law 15390
subst 15387 12733 11206 15389 15391
addS 11206 0
law 15393
subst 15384 12734 15381 15392 15394
refl 12728
law 15396
subst 15383 12728 15381 15395 15397
= 381 198
refl 12501
law 15400
subst 15399 153 11206 11946 15401
subst 15368 15381 12728 15398 15402
subst 15368 12728 12521 15374 15403
subst 15368 12521 15364 15380 15404
mp 15367 15371 15405
mp 15351 15366 15406
+ 151 17
+ 15408 1
= 15409 13182
imp 15410 89
all 15411
imp 15412 89
= 15343 15408
imp 15414 89
all 15415
imp 15416 89
+ 15307 117
= 15357 15418
imp 15419 89
all 15420
imp 15421 89
+ 15418 1
= 15423 5
imp 15424 89
all 15425
imp 15426 89
imp 15427 15361
imp 15422 15428
+ 15325 51
+ 15430 1
= 15431 17
imp 15432 89
all 15433
imp 15434 89
= 15431 5
imp 15436 89
all 15437
imp 15438 89
imp 113 15439
imp 15435 15440
all 15441
+ 153 5
spec 130 15364 1536
spec 15442 15443 15444
spec 15429 1324 15445
= 152 151
imp 15447 89
all 15448
imp 15449 89
+ 15307 1
= 15451 15307
imp 15452 89
all 15453
imp 15454 89
+ 15307 5
= 15357 15456
imp 15457 89
all 15458
imp 15459 89
imp 402 15460
imp 15455 15461
+ 15325 1
= 15463 15325
imp 15464 89
all 15465
imp 15466 89
+ 15325 17
+ 15468 1
+ 15325 5
= 15469 15470
imp 15471 89
all 15472
imp 15473 89
imp 113 15474
imp 15467 15475
all 15476
* 657 333
+ 15478 1
= 15479 117
imp 15480 89
all 15481
imp 15482 89
+ 15478 17
+ 15484 1
= 15485 140
imp 15486 89
all 15487
imp 15488 89
imp 113 15489
imp 15483 15490
all 15491
all 15492
spec 149 153 1536
spec 15493 153 15494
spec 15477 51 15495
spec 15462 5 15496
spec 97 153 1536
mp 15450 15497 15498
mp 380 15499 1536
mp 15417 15446 15500
= 15443 1324
= 15408 1
imp 15503 15427
spec 115 15443 1536
spec 15504 1324 15505
= 1 13182
subst 15507 1324 13499 13649 13647
+ 11206 5
spec 13372 5 13373
= 15408 42
refl 15443
law 15512
subst 15511 153 11206 11946 15513
subst 15503 15509 13499 15510 15514
subst 15503 13499 1324 15508 15515
mp 15502 15506 15516
mp 15413 15501 15517
mp 15347 15407 15518
mp 15306 15341 15519
= 1323 132
imp 15521 89
all 15522
imp 15523 89
= 15314 2620
imp 15525 89
all 15526
imp 15527 89
imp 126 15528
imp 15524 15529
= 1538 333
imp 15531 89
all 15532
imp 15533 89
= 9810 3194
imp 15535 89
all 15536
imp 15537 89
imp 113 15538
imp 15534 15539
all 15540
= 1487 117
imp 15542 89
all 15543
imp 15544 89
= 9882 153
imp 15546 89
all 15547
imp 15548 89
imp 113 15549
imp 15545 15550
all 15551
all 15552
spec 162 449 1536
spec 15553 17 15554
spec 15541 5 15555
spec 15530 1 15556
mp 375 15557 1536
mp 113 15558 1536
mp 15302 15520 15559
intro 15560
intro 15561
intro 15562
gen 15563
gen 15564
gen 15565
gen 15566
mp 393 15297 15567
intro 15568
= 51 306
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 304 15574
imp 15575 89
= 51 325
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 323 15581
imp 15582 89
s 3724
+ 15584 1
= 15585 339
imp 15586 89
all 15587
imp 15588 89
+ 344 3724
= 51 15590
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
imp 15589 15595
imp 15596 89
imp 15583 15597
imp 317 15598
all 15599
all 15600
imp 15576 89
imp 15601 15602
imp 15603 89
imp 15604 89
imp 15576 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
spec 366 51 1536
s 12681
= 236 15612
imp 15613 89
all 15614
imp 15615 89
* 1 15612
+ 15617 51
= 51 15618
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 15616 15623
imp 15624 89
* 173 51
s 15626
= 7 15627
imp 15628 89
all 15629
imp 15630 89
* 1 15627
+ 15632 5
= 51 15633
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 15631 15638
imp 15639 89
+ 15381 1
* 337 51
s 15642
= 15641 15643
imp 15644 89
all 15645
imp 15646 89
* 1 15643
+ 15648 11206
= 51 15649
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 15647 15654
imp 15655 89
imp 15640 15656
imp 317 15657
all 15658
all 15659
imp 15625 89
imp 15660 15661
imp 15662 89
imp 15663 89
imp 15625 15664
imp 15665 89
spec 15608 51 1536
+ 235 0
= 15668 15612
spec 15614 0 1536
= 15668 1
= 1 15612
= 15612 1
= 15612 198
refl 15612
law 15675
subst 15674 12681 51 12696 15676
subst 15673 235 4019 4063 15677
subst 15672 15612 4019 15678 15676
+ 4019 0
add0 4019
law 15681
= 15668 6178
refl 15668
law 15684
subst 15683 235 4019 4063 15685
subst 15671 15680 4019 15682 15686
subst 15671 4019 15612 15679 15687
mp 15669 15670 15688
intro 15689
mp 15616 1536 15690
* 0 15612
+ 15692 51
= 51 15693
spec 15620 0 1536
= 1 15693
= 15693 1
+ 0 51
spec 3 51 1536
= 15693 6173
= 15692 1
* 0 4019
spec 49 4019 1536
= 15692 48
refl 15692
law 15705
subst 15704 15612 4019 15678 15706
subst 15701 15702 0 15703 15707
refl 15693
law 15709
subst 15700 15692 0 15708 15710
subst 15697 15698 51 15699 15711
subst 15696 15693 51 15712 15710
mp 15694 15695 15713
intro 15714
mp 15622 15691 15715
intro 15716
mp 15625 1536 15717
mp 15660 1536 8619
mp 15625 15719 15717
intro 15720
mp 15663 15718 15721
intro 15722
mp 15666 15667 15723
intro 15724
mp 15610 15611 15725
intro 15726
gen 15727
mp 369 15569 15728
intro 15729
spec 285 1 1536
spec 284 1 15731
mp 402 2767 2906
mp 2763 15733 2805
mp 240 15732 15734
spec 92 1 1536
mp 92 15735 15736
imp 1462 288
imp 1463 279
imp 15739 89
imp 15738 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
spec 15743 1 1536
mp 287 1536 1536
intro 15747
dne 15748
intro 15749
mp 289 1536 15750
mp 291 15751 5763
intro 15752
mp 294 15746 15753
intro 15754
mp 15745 1536 15755
intro 15756
gen 15757
mp 260 15737 15758
intro 15759
dne 15760
mp 297 1536 15761
intro 15762
* 235 1
= 15764 5
imp 15765 89
all 15766
imp 15767 89
= 236 235
imp 15769 89
all 15770
imp 15771 89
spec 284 235 15731
spec 97 235 1536
mp 15772 15773 15774
* 235 0
= 15776 0
= 15764 0
imp 15778 89
spec 15779 0 1536
= 15776 1
* 4019 0
mul0 4019
law 15783
* 1 0
= 15776 15785
refl 15776
law 15787
subst 15786 235 4019 4063 15788
subst 15781 15782 0 15784 15789
mp 15777 15780 15790
intro 15791
subst 15768 0 1 6269 15792
mp 15768 15775 15793
mp 260 15794 15758
intro 15795
dne 15796
mp 297 1536 15797
intro 15798
mp 197 15763 15799
intro 15800
dne 15801
mp 297 1536 15802
intro 15803
= 51 51
imp 288 15805
= 55 5
imp 15807 89
all 15808
imp 15809 89
= 7 51
imp 15811 89
all 15812
imp 15813 89
imp 15814 1437
imp 240 15815
all 15816
imp 15817 89
imp 15810 15818
imp 15819 89
imp 15820 89
imp 6885 15821
imp 15822 89
imp 1064 15823
imp 15824 89
imp 15806 15825
imp 15826 89
spec 295 51 1536
intro 2802
mp 15806 1536 15829
mp 288 1536 1536
intro 15831
dne 15832
intro 15833
mp 15824 15830 15834
intro 15835
mp 15827 15828 15836
intro 15837
mp 297 1536 15838
intro 15839
mp 1064 15804 15840
intro 15841
dne 15842
gen 15843
mp 298 15730 15844
intro 15845
imp 5922 249
imp 240 15847
imp 282 89
spec 264 5 1536
mp 15849 15850 1536
spec 273 198 15851
spec 15848 1 15852
mp 240 15853 1536
mp 5918 15854 5950
mp 244 15855 1536
intro 15856
dne 15857
intro 15858
intro 15859
gen 15860
gen 15861
mp 286 15846 15862
intro 15863
all 15848
imp 252 15865
all 15866
imp 5960 1437
imp 240 15868
all 15869
ind 252
intro 5980
intro 15872
gen 15873
mp 15870 15871 15874
imp 2420 89
all 15876
imp 15877 89
spec 15876 5 1536
spec 219 1 1536
spec 218 5 15880
spec 221 5 12389
mp 5922 15882 1536
mp 209 15881 15883
spec 233 1 1536
spec 232 5 15885
mp 1425 15886 1536
mp 113 15884 15887
subst 240 1 5 15888 1536
mp 1063 1536 15889
subst 269 1 5 15888 1536
mp 1468 1536 15891
mp 1471 15892 1536
intro 15893
mp 1474 15890 15894
intro 15895
mp 1477 15879 15896
intro 15897
mp 15878 1536 15898
mp 89 1536 15899
intro 15900
spec 1470 1 1536
mp 240 15902 1536
mp 227 15903 1536
mp 248 15904 1536
mp 89 1536 15905
intro 15906
mp 1425 15901 15907
intro 15908
dne 15909
intro 15910
intro 15911
intro 15912
gen 15913
intro 15914
gen 15915
mp 15867 15875 15916
intro 15917
gen 15918
mp 265 15864 15919
intro 15920
mp 191 1536 9936
intro 15922
dne 15923
intro 15924
gen 15925
gen 15926
mp 234 15921 15927
intro 15928
imp 438 434
spec 211 5 1536
spec 15930 1 15931
mp 205 15932 1536
mp 209 2809 15933
spec 3317 1 3318
subst 1379 1 5 1536 3491
mp 109 15935 15936
mp 113 1536 15937
intro 15938
mp 1397 15934 15939
intro 15940
gen 15941
gen 15942
mp 230 15929 15943
intro 15944
+ 3692 1
= 15946 4388
imp 15947 89
all 15948
imp 15949 89
= 11294 18
imp 15951 89
all 15952
imp 15953 89
imp 15954 3285
all 15955
spec 171 5 1536
spec 15956 1 15957
spec 169 51 15958
= 174 4388
imp 15960 89
all 15961
imp 15962 89
= 15946 173
imp 15964 89
all 15965
imp 15966 89
+ 3697 1
= 15968 449
imp 15969 89
all 15970
imp 15971 89
= 15968 5
imp 15973 89
all 15974
imp 15975 89
imp 3023 15976
imp 15972 15977
+ 10761 1
= 15979 17
imp 15980 89
all 15981
imp 15982 89
= 15979 5
imp 15984 89
all 15985
imp 15986 89
imp 113 15987
imp 15983 15988
all 15989
spec 130 4388 1536
spec 15990 6 15991
spec 15978 6173 15992
= 4388 6
imp 4393 15976
spec 115 4388 1536
spec 15995 6 15996
subst 14869 6 4383 4408 14871
subst 4393 4383 6 15998 4391
mp 15994 15997 15999
mp 15967 15993 16000
= 7 4388
imp 16002 89
all 16003
imp 16004 89
= 798 173
imp 16006 89
all 16007
imp 16008 89
imp 191 3023
imp 16009 16010
spec 5342 198 5343
spec 16011 6173 16012
mp 178 16013 1536
= 198 6173
spec 6168 6173 6169
subst 6176 6173 376 6175 6190
subst 6167 376 6173 16017 6199
mp 16015 16016 16018
mp 16005 16014 16019
mp 15963 16001 16020
mp 15950 15959 16021
intro 16022
gen 16023
gen 16024
mp 223 15945 16025
intro 16026
spec 5342 1 5343
spec 5972 5 16028
spec 7514 1 7515
mp 113 16030 1536
mp 192 16031 1536
mp 191 16029 16032
mp 209 16033 1536
mp 8600 8601 16034
intro 16035
dne 16036
intro 16037
intro 16038
gen 16039
gen 16040
mp 220 16027 16041
intro 16042
mp 197 14609 1536
spec 373 1 1536
+ 370 5
= 16046 1
= 1 138
refl 140
law 16049
subst 16048 140 17 1536 16050
subst 1313 17 140 16051 3253
= 16046 133
+ 51 3693
+ 117 198
+ 132 6
= 1 16056
= 16056 1
+ 117 376
+ 132 4383
= 16060 1
+ 51 118
+ 51 8182
= 16063 376
spec 3659 1 3660
refl 16062
law 16066
subst 16064 118 3693 16065 16067
+ 132 376
+ 51 133
= 16069 16070
spec 10995 51 10996
spec 16071 1 16072
subst 16061 16062 16054 16068 16073
= 16056 133
refl 16055
law 16076
subst 16075 198 376 6199 16077
subst 16058 16059 16054 16074 16078
subst 16057 16055 16054 16079 16077
+ 3655 1
+ 10732 5
= 16082 1
+ 10732 1
= 16084 16070
spec 12556 117 12557
spec 16085 1 16086
subst 16083 16062 16054 16068 16087
= 16046 13
refl 798
law 16090
subst 16089 449 3655 11587 16091
subst 16047 16081 16054 16088 16092
subst 16047 16054 16055 16080 16093
subst 16053 198 5 13848 16094
subst 16047 140 17 16052 16095
mp 5967 16045 16096
intro 16097
mp 375 1536 16098
intro 16099
gen 16100
mp 201 16044 16101
intro 16102
dne 16103
mp 5970 1536 16104
intro 16105
= 117 118
= 1 3702
refl 3700
law 16109
subst 16108 3700 17 3706 16110
subst 16107 0 1 6269 16111
subst 3138 25 5 1536 16112
mp 37 1536 16113
intro 16114
dne 16115
mp 5970 1536 16116
intro 16117
mp 197 16106 16118
intro 16119
dne 16120
mp 5970 1536 16121
intro 16122
gen 16123
mp 112 1536 16124
intro 16125
dne 16126
intro 16127
intro 16128
gen 16129
gen 16130
mp 216 16043 16131
intro 16132
= 8 173
imp 16134 89
all 16135
imp 16136 89
imp 231 16137
all 16138
imp 211 16139
all 16140
imp 102 89
imp 16142 14941
all 16143
ind 211
mp 102 1536 2437
intro 16146
dne 16147
intro 16148
gen 16149
mp 16144 16145 16150
= 25 449
imp 16152 89
all 16153
imp 16154 89
spec 180 1 1536
spec 179 17 16156
imp 14998 514
spec 16158 1 1536
= 371 6
imp 16160 89
all 16161
imp 16162 89
imp 768 16163
spec 180 17 1536
spec 16164 1 16165
mp 126 16166 1536
subst 5339 198 5 13848 16167
mp 5970 1536 16168
intro 16169
mp 438 16159 16170
mp 434 16157 16171
subst 14994 198 5 13848 16172
mp 16155 1536 16173
intro 16174
gen 16175
mp 201 16044 16176
intro 16177
dne 16178
mp 16137 1536 16179
intro 16180
spec 102 6 1536
subst 14924 0 1 6269 16182
mp 16137 1536 16183
intro 16184
mp 197 16181 16185
intro 16186
dne 16187
intro 16188
gen 16189
intro 16190
gen 16191
mp 16141 16151 16192
mp 212 16133 16193
intro 16194
= 198 0
imp 16196 89
= 6 198
imp 16198 89
all 16199
imp 16200 89
imp 16197 16201
imp 203 16202
all 16203
imp 5693 89
= 0 198
imp 16206 89
all 16207
imp 16208 89
imp 16205 16209
ind 203
mp 5693 1536 2499
intro 16212
dne 16213
intro 16214
mp 16210 16211 16215
= 198 198
spec 16199 1 1536
refl 198
law 16219
mp 16217 16218 16220
intro 16221
intro 16222
intro 16223
gen 16224
mp 16204 16216 16225
mp 204 16195 16226
intro 16227
mp 191 16029 1536
spec 114 5 3488
subst 1065 5 1 1536 2792
mp 1379 16230 16231
mp 209 16229 16232
mp 8600 8601 16233
intro 16234
intro 16235
gen 16236
gen 16237
mp 195 16228 16238
intro 16239
nz 1
law 16241
+ 5 198
= 16243 4394
+ 1 6
= 16245 6178
= 6 0
imp 16246 16247
+ 1 173
= 16249 13
= 173 5
imp 16250 16251
all 16252
spec 46 198 1536
spec 16253 0 16254
spec 16248 5 16255
+ 17 6
= 16257 1
= 1 3700
refl 4394
law 16260
subst 16259 4394 5 4398 16261
subst 13104 5 4394 16262 1536
+ 17 4383
= 16264 1
+ 17 376
= 16266 13113
spec 10839 51 10840
spec 16267 1 16268
subst 16265 12046 13101 13111 16269
= 16257 25
refl 16243
law 16272
subst 16271 198 376 6199 16273
subst 16258 12045 13101 16270 16274
subst 16258 13101 7 13123 16275
subst 16258 7 4394 16263 16276
mp 16244 16256 16277
mp 16196 16242 16278
mp 89 1536 16279
intro 16280
gen 16281
mp 184 1536 16282
intro 16283
dne 16284
intro 16285
gen 16286
mp 187 16240 16287
intro 16288
spec 16007 1 1536
+ 449 5
= 16291 198
= 1 140
refl 25
law 16294
subst 16293 25 5 1536 16295
subst 1065 5 25 16296 2792
= 16291 1
+ 51 42
s 25
s 140
= 1 16301
= 16301 1
+ 42 51
+ 5 117
+ 16305 51
= 16306 1
+ 1 3653
spec 12047 17 12049
+ 1 3692
+ 5 3697
= 16311 8
refl 16310
law 16313
subst 16312 3692 3653 3696 16314
+ 16305 1
= 16316 10837
spec 22 17 10540
spec 16317 51 16318
subst 16307 16310 16308 16315 16319
subst 16307 16308 16299 16309 16320
s 42
= 1 16306
+ 42 0
s 16324
+ 16305 0
s 16326
= 16327 198
add0 42
law 16329
refl 16325
law 16331
subst 16328 16324 42 16330 16332
addS 42 0
law 16334
subst 16307 16325 16322 16333 16335
refl 16304
law 16337
subst 16323 16304 16322 16336 16338
= 16301 198
spec 3694 1 3695
refl 16300
law 16342
subst 16340 25 42 16341 16343
subst 16303 16322 16304 16339 16344
subst 16303 16304 16299 16321 16345
subst 16302 16300 16299 16346 16343
+ 3655 5
= 16348 1
+ 51 140
= 16350 376
refl 13113
law 16352
subst 16351 25 42 16341 16353
= 16081 16062
spec 12556 17 12557
spec 16355 1 16356
subst 16349 13113 16299 16354 16357
= 16291 13
refl 174
law 16360
subst 16359 173 3653 3716 16361
subst 16298 13112 16299 16358 16362
subst 16298 16299 16300 16347 16363
subst 16292 25 5 16297 16364
mp 175 16290 16365
intro 16366
mp 16009 1536 16367
intro 16368
gen 16369
mp 112 1536 16370
intro 16371
dne 16372
intro 16373
gen 16374
gen 16375
mp 181 16289 16376
intro 16377
spec 135 1 1536
+ 118 5
= 16380 18
= 11294 118
= 8182 117
imp 16382 16383
= 8063 8
= 8062 5
imp 16385 16386
all 16387
spec 40 118 1536
spec 16388 17 16389
spec 16384 5 16390
+ 8182 17
= 16392 1
+ 1 16305
+ 138 5
= 1 16395
= 16395 1
+ 17 132
+ 16398 5
= 16399 1
+ 5 3693
spec 32 117 10855
+ 17 8182
= 16403 25
refl 10837
law 16405
subst 16404 118 3693 16065 16406
+ 16398 1
+ 17 133
= 16408 16409
spec 10497 117 10498
spec 16410 1 16411
subst 16400 10837 16401 16407 16412
subst 16400 16401 16394 16402 16413
= 16395 13
spec 3659 5 3660
refl 164
law 16417
subst 16415 140 16305 16416 16418
subst 16397 16316 16394 16414 16419
subst 16396 164 16394 16420 16418
+ 3693 5
+ 5 132
+ 16423 17
= 16424 1
+ 1 140
+ 5 138
= 16427 8
refl 16426
law 16429
subst 16428 140 16305 16416 16430
+ 16423 1
= 16432 11004
spec 22 117 10540
spec 16433 5 16434
subst 16425 16426 16394 16431 16435
= 16392 42
refl 16380
law 16438
subst 16437 118 3693 16065 16439
subst 16393 16422 16394 16436 16440
subst 16393 16394 164 16421 16441
subst 16393 164 18 1536 16442
mp 16381 16391 16443
mp 119 16379 16444
intro 16445
mp 137 1536 16446
intro 16447
gen 16448
mp 167 1536 16449
intro 16450
dne 16451
intro 16452
gen 16453
gen 16454
gen 16455
mp 172 16378 16456
intro 16457
= 15451 151
imp 16459 89
all 16460
imp 16461 89
= 15463 15307
imp 16463 89
all 16464
imp 16465 89
+ 11206 1035
+ 15307 16467
= 16468 151
spec 16464 16467 1536
+ 7039 64
+ 15325 16471
= 16472 1180
= 1 10385
refl 617
law 16475
subst 16474 617 132 1536 16476
subst 2096 132 617 16477 9383
* 10385 5
+ 7039 16479
+ 15325 16480
* 10385 1
= 16481 16482
= 1 8182
refl 118
law 16485
subst 16484 118 17 1536 16486
subst 1313 17 118 16487 3253
= 16481 1
+ 11206 930
+ 3570 16490
+ 64 16491
* 617 118
* 10385 8182
= 1 16494
= 16494 1
+ 5 333
* 16497 3693
+ 17 650
* 16499 16423
= 16500 1
+ 64 11206
+ 3570 930
+ 16502 16503
+ 6672 7039
+ 1192 6947
+ 16505 16506
= 16507 1
+ 11206 16503
+ 64 16509
+ 7039 16506
+ 6672 16511
= 16512 11245
+ 7039 10467
+ 1192 12541
= 16514 16515
spec 13529 3570 13530
spec 16516 930 16517
refl 16510
law 16519
subst 16513 16509 16491 16518 16520
+ 16505 1
+ 6672 12541
= 16522 16523
spec 11361 11206 11362
spec 16524 16503 16525
subst 16508 16510 16492 16521 16526
* 5 3693
* 333 3693
+ 16528 16529
* 17 16423
* 650 16423
+ 16531 16532
= 16533 1
+ 16502 16529
+ 16505 16532
= 16536 16522
= 16532 1
+ 2044 15307
+ 2634 15325
= 16540 1
+ 3570 15307
+ 1192 15325
= 16543 10467
spec 11068 117 11069
refl 16542
law 16546
subst 16544 15307 930 16545 16547
+ 1 15325
= 16540 16549
refl 16539
law 16551
subst 16550 2044 3570 11070 16552
subst 16541 16542 16503 16548 16553
* 650 8
+ 2634 2154
= 16555 16556
* 657 8
+ 6699 6118
= 16558 16559
all 16560
spec 74 333 1536
spec 16561 1 16562
spec 16557 117 16563
subst 16538 16539 16503 16554 16564
refl 16535
law 16566
subst 16537 16529 16503 16565 16567
+ 1 16532
= 16533 16569
= 16531 1
+ 59 11206
+ 69 7039
= 16573 13371
refl 16572
law 16575
subst 16574 59 64 12601 16576
spec 10606 1 10607
spec 72 117 16578
subst 16571 16572 16502 16577 16579
refl 16530
law 16581
subst 16570 16528 16502 16580 16582
subst 16534 16535 16504 16568 16583
* 16499 1
+ 70 2154
= 16585 16586
* 140 1
+ 411 59
= 16588 16589
all 16590
spec 80 5 1536
spec 16591 333 16592
spec 16587 3693 16593
subst 16501 16530 16504 16584 16594
subst 16501 16504 16492 16527 16595
* 16497 118
* 16499 8182
= 16598 16585
refl 16597
law 16600
subst 16599 118 3693 16065 16601
* 1 8182
= 16494 16603
spec 10694 5 10695
refl 16493
law 16606
subst 16604 617 16497 16605 16607
subst 16496 16597 16498 16602 16608
subst 16496 16498 16492 16596 16609
subst 16495 16493 16492 16610 16607
+ 3570 11206
+ 64 16612
+ 930 16613
+ 1192 7039
+ 6672 16615
+ 6947 16616
= 16617 1
+ 930 16612
+ 64 16619
+ 6947 16615
+ 6672 16621
= 16622 11245
= 16621 1
+ 930 11206
+ 3570 16625
+ 6947 7039
+ 1192 16627
= 16628 10467
+ 6947 1
+ 1 6947
= 16630 16631
spec 15 930 1536
spec 16632 11206 16633
refl 16626
law 16635
subst 16629 16625 16490 16634 16636
+ 6947 10467
+ 1192 16630
= 16638 16639
+ 6974 8
+ 6974 1
+ 5 16642
= 16641 16643
all 16644
spec 34 930 1536
spec 16645 3570 16646
spec 16640 11206 16647
subst 16624 16626 16491 16637 16648
refl 16620
law 16650
subst 16623 16619 16491 16649 16651
+ 6947 11245
+ 6672 16630
= 16653 16654
spec 16645 64 16646
spec 16655 16612 16656
subst 16618 16620 16492 16652 16657
* 617 1
+ 11206 16659
+ 930 16660
+ 6947 16480
= 16662 16630
= 16480 1
+ 64 3570
+ 11206 16665
+ 6672 1192
+ 7039 16667
= 16668 1
+ 11206 3570
+ 64 16670
+ 7039 1192
+ 6672 16672
= 16673 11245
spec 13372 3570 13373
refl 16671
law 16676
subst 16674 16670 16612 16675 16677
+ 7039 11245
= 16679 16523
spec 13529 64 13530
spec 16680 3570 16681
subst 16669 16671 16613 16678 16682
= 16480 12541
= 16479 1
* 16497 1
* 16499 5
= 16687 1
+ 59 2044
+ 69 2634
= 16690 1
+ 64 2044
+ 6672 2634
= 16693 11245
refl 16692
law 16695
subst 16694 2044 3570 11070 16696
= 16690 11074
refl 16689
law 16699
subst 16698 59 64 12601 16700
subst 16691 16692 16665 16697 16701
spec 16587 1 16593
subst 16688 16689 16665 16702 16703
= 16479 64
refl 16659
law 16706
subst 16705 617 16497 16605 16707
subst 16685 16686 16665 16704 16708
refl 16660
law 16710
subst 16684 16659 16665 16709 16711
subst 16664 16666 16613 16683 16712
refl 16661
law 16714
subst 16663 16660 16613 16713 16715
+ 1 16480
= 16481 16717
+ 15307 16660
refl 16719
law 16720
subst 16718 15307 930 16545 16721
subst 16489 16661 16614 16716 16722
subst 16489 16614 16492 16658 16723
subst 16489 16492 16493 16611 16724
subst 16483 118 17 16488 16725
subst 16473 617 132 16478 16726
mp 16469 16470 16727
intro 16728
mp 16466 1536 16729
intro 16730
gen 16731
mp 121 1536 16732
intro 16733
dne 16734
mp 16462 1536 16735
intro 16736
gen 16737
mp 136 1536 16738
intro 16739
dne 16740
intro 16741
intro 16742
gen 16743
gen 16744
gen 16745
gen 16746
mp 163 16458 16747
intro 16748
+ 333 117
+ 16750 1
= 16751 138
imp 16752 89
all 16753
imp 16754 89
+ 650 132
+ 16756 1
= 16757 16750
imp 16758 89
all 16759
imp 16760 89
+ 16750 8
= 16762 138
spec 16759 8 1536
+ 16756 18
= 16765 3693
+ 10385 1
= 16765 16767
= 16765 1
+ 117 333
+ 5 16770
+ 1 16771
+ 617 118
+ 10385 8182
= 1 16774
= 16774 1
+ 16497 3693
+ 16499 16423
= 16778 1
+ 1 16770
+ 5 16780
spec 32 16770 10855
+ 333 3693
+ 5 16783
+ 650 16423
+ 17 16785
= 16786 25
= 16785 1
+ 1 16750
+ 5 16756
= 16790 8
spec 10694 117 10695
refl 16789
law 16793
subst 16791 16750 16770 16792 16794
+ 650 8
+ 5 2103
= 16796 16797
+ 657 8
+ 5 3923
= 16799 16800
all 16801
spec 34 333 1536
spec 16802 1 16803
spec 16798 117 16804
subst 16788 16789 16780 16795 16805
refl 16784
law 16807
subst 16787 16783 16780 16806 16808
+ 16499 1
+ 17 2103
= 16810 16811
spec 10497 333 10498
spec 16812 3693 16813
subst 16779 16784 16781 16809 16814
subst 16779 16781 16772 16782 16815
+ 16497 118
+ 16499 8182
= 16818 16810
refl 16817
law 16820
subst 16819 118 3693 16065 16821
+ 1 8182
= 16774 16823
refl 16773
law 16825
subst 16824 617 16497 16605 16826
subst 16776 16817 16777 16822 16827
subst 16776 16777 16772 16816 16828
subst 16775 16773 16772 16829 16826
+ 16770 13
+ 132 650
+ 16832 10549
= 16833 1
+ 1 16497
+ 117 16835
+ 5 16499
+ 132 16837
= 16838 1
+ 117 16497
+ 1 16840
+ 132 16499
+ 5 16842
= 16843 8
+ 132 25
= 16845 16409
spec 10995 5 10996
spec 16846 333 16847
refl 16841
law 16849
subst 16844 16840 16771 16848 16850
spec 11005 16497 11006
subst 16839 16841 16772 16851 16852
+ 333 13
+ 117 16854
+ 650 10549
+ 132 16856
= 16857 133
= 16856 1
+ 1 617
+ 5 10385
= 16861 8
refl 16860
law 16863
subst 16862 617 16497 16605 16864
spec 16798 5 16804
subst 16859 16860 16835 16865 16866
refl 16855
law 16868
subst 16858 16854 16835 16867 16869
+ 16832 1
+ 132 2103
= 16871 16872
+ 617 1
= 16874 10992
all 16875
spec 23 117 1536
spec 16876 333 16877
spec 16873 13 16878
subst 16834 16855 16836 16870 16879
subst 16834 16836 16772 16853 16880
+ 16770 8
+ 16832 18
= 16883 16871
refl 16882
law 16885
subst 16884 8 13 10797 16886
+ 1 18
= 16765 16888
refl 16762
law 16890
subst 16889 16750 16770 16792 16891
subst 16769 16882 16831 16887 16892
subst 16769 16831 16772 16881 16893
subst 16769 16772 16773 16830 16894
subst 16768 118 17 16488 16895
subst 16766 617 132 16478 16896
mp 16763 16764 16897
intro 16898
mp 16761 1536 16899
intro 16900
gen 16901
mp 121 1536 16902
intro 16903
dne 16904
mp 16755 1536 16905
intro 16906
gen 16907
mp 136 1536 16908
intro 16909
dne 16910
intro 16911
intro 16912
gen 16913
gen 16914
gen 16915
gen 16916
mp 150 16749 16917
intro 16918
= 11003 17
spec 15182 8 1536
+ 333 18
= 16922 1
= 16922 13
= 1 8062
subst 16925 8182 117 1536 8189
subst 1967 117 8182 16926 6735
+ 1 16423
+ 8062 5
= 1 16929
= 16929 1
+ 8365 5
= 16932 1
+ 5 3644
spec 32 132 10855
+ 17 617
= 16936 25
spec 10762 1 10763
refl 11004
law 16939
subst 16937 133 3644 16938 16940
+ 8365 1
+ 17 1974
= 16942 16943
spec 10497 132 10498
spec 16944 1 16945
subst 16933 11004 16934 16941 16946
subst 16933 16934 16928 16935 16947
= 16929 13
spec 10762 5 10763
refl 11294
law 16951
subst 16949 8182 16423 16950 16952
subst 16931 16432 16928 16948 16953
subst 16930 11294 16928 16954 16952
+ 132 13
+ 333 10549
= 16957 1
+ 5 8062
= 16959 8
refl 16823
law 16961
subst 16960 8182 16423 16950 16962
all 16798
spec 34 132 1536
spec 16964 1 16965
spec 10994 5 16966
subst 16958 16823 16928 16963 16967
= 16922 1974
refl 11003
law 16970
subst 16969 8 13 10797 16971
subst 16923 16956 16928 16968 16972
subst 16923 16928 11294 16955 16973
subst 16924 8182 117 16927 16974
subst 16923 118 17 16488 16975
mp 16920 16921 16976
intro 16977
mp 15184 1536 16978
intro 16979
gen 16980
mp 121 1536 16981
intro 16982
dne 16983
mp 3285 1536 16984
intro 16985
gen 16986
mp 121 1536 16987
intro 16988
dne 16989
intro 16990
intro 16991
gen 16992
gen 16993
gen 16994
mp 131 16919 16995
intro 16996
= 4394 1
spec 111 0 1536
= 3700 1
subst 17000 5 1 1536 4398
mp 16998 16999 17001
intro 17002
intro 17003
gen 17004
gen 17005
mp 116 16997 17006
intro 17007
= 6173 198
spec 105 51 1536
= 1 6
subst 17011 198 376 6199 16220
subst 6177 376 198 17012 6175
mp 17009 17010 17013
intro 17014
gen 17015
mp 108 17008 17016
intro 17017
spec 100 1 1536
spec 3 1 1536
mp 3 17019 17020
intro 17021
gen 17022
mp 103 17018 17023
intro 17024
= 6178 1
spec 95 0 1536
mp 17026 17027 6182
intro 17028
gen 17029
mp 98 17025 17030
intro 17031
spec 90 51 1536
mp 53 17033 4030
intro 17034
gen 17035
mp 93 17032 17036
intro 17037
* 69 198
* 5 198
* 17 17040
= 17039 17041
imp 84 17042
all 17043
* 59 0
* 5 15785
= 17045 17046
ind 84
* 69 0
= 17049 1
= 2917 70
= 1 3463
mul0 1
law 17053
refl 15785
law 17055
subst 17052 15785 0 17054 17056
refl 3463
law 17058
subst 17051 0 15785 17057 17059
= 1 2917
subst 17061 3463 0 3473 17059
subst 2431 3463 17046 17060 17062
mul0 59
law 17064
subst 17050 0 17046 17063 17065
mp 17047 17048 17066
* 499 6
= 17068 1
+ 82 69
* 499 5
+ 17071 499
= 17072 1
+ 83 69
+ 13770 499
= 17075 1
+ 59 5
* 17 17077
+ 69 17
* 117 17079
= 17080 411
* 17 6
= 1 17082
mulS 5 1
law 17084
refl 17040
law 17086
subst 17083 17040 17077 17085 17087
refl 17078
law 17089
subst 17081 17077 17040 17088 17090
= 1 17080
+ 69 1
* 117 17093
+ 13770 411
= 17094 17095
spec 11425 59 11426
spec 17096 5 17097
subst 17092 17078 17074 17098 17090
subst 17076 17078 17041 17091 17099
= 17072 12906
refl 17070
law 17102
subst 17101 82 83 1536 17103
subst 17073 17074 17041 17100 17104
mulS 69 1
law 17106
subst 17069 17070 17041 17105 17107
intro 17108
gen 17109
mp 17044 17067 17110
gen 17111
gen 17112
mp 87 17038 17113
intro 17114
+ 117 17
* 17116 5
= 17117 1
* 1 18
* 5 17116
= 17120 1
+ 5612 64
+ 11206 6672
= 17123 1
+ 70 64
+ 153 6672
= 17126 2864
spec 66 1 1536
spec 65 5 17128
refl 17125
law 17130
subst 17127 64 59 17129 17131
+ 1 6672
= 17123 17133
spec 65 17 17128
refl 17122
law 17136
subst 17134 5612 70 17135 17137
subst 17124 17125 77 17132 17138
* 5 118
+ 11206 59
= 17140 17141
spec 73 17 4043
spec 17142 5 17143
subst 17121 17122 77 17139 17144
* 17116 1
* 1 17116
= 17146 17147
spec 66 18 1536
spec 17148 1 17149
subst 17118 17119 77 17145 17150
gen 17151
gen 17152
gen 17153
mp 81 17115 17154
intro 17155
* 17 16243
* 17 198
+ 69 17158
= 17157 17159
imp 72 17160
all 17161
* 5 6178
+ 59 3463
= 17163 17164
ind 72
* 17 4394
= 17167 1
= 69 1
+ 59 0
+ 69 0
= 17171 17093
refl 17170
law 17173
subst 17172 0 3463 17062 17174
= 1 17171
add0 59
law 17177
subst 17176 17170 59 17178 17174
subst 17169 17170 17164 17175 17179
= 17167 70
refl 17163
law 17182
subst 17181 6178 1 6182 17183
subst 17168 59 17164 17180 17184
mp 17165 17166 17185
* 117 16257
= 17187 1
* 17 9
s 18
* 117 17190
= 17191 1
+ 68 17
* 117 18
+ 17194 117
= 17195 1
+ 71 17
+ 499 153
+ 17198 117
= 17199 1
+ 70 17
+ 69 17201
+ 153 117
+ 499 17203
= 17204 1303
* 117 6
= 1 17206
mulS 17 1
law 17208
refl 17158
law 17210
subst 17207 17158 17201 17209 17211
refl 17202
law 17213
subst 17205 17201 17158 17212 17214
+ 17198 1
+ 499 2864
= 17216 17217
+ 3098 5
+ 17219 1
+ 3098 8
= 17220 17221
all 17222
spec 23 69 1536
spec 17223 70 17224
spec 17218 17 17225
subst 17200 17202 17159 17215 17226
= 17195 3693
refl 17193
law 17229
subst 17228 68 71 1536 17230
subst 17196 17197 17159 17227 17231
mulS 17 8
law 17233
subst 17192 17193 17159 17232 17234
= 17187 411
addS 5 1
law 17237
refl 17157
law 17239
subst 17236 16243 9 17238 17240
subst 17188 17189 17159 17235 17241
intro 17242
gen 17243
mp 17162 17186 17244
gen 17245
gen 17246
mp 75 17156 17247
intro 17248
= 17040 14631
imp 65 17250
all 17251
= 15785 48
ind 65
= 3463 1
subst 2956 48 0 2954 2958
subst 17255 0 48 17256 17054
mp 17253 17254 17257
= 17082 1
= 17079 1
+ 64 5
* 6 17
= 1 17262
spec 62 1 1536
spec 61 5 17264
refl 14631
law 17266
subst 17263 14631 17261 17265 17267
= 17079 42
refl 17077
law 17270
subst 17269 59 64 1536 17271
subst 17260 17261 14631 17268 17272
subst 17259 17077 14631 17273 17085
intro 17274
gen 17275
mp 17252 17258 17276
gen 17277
mp 67 17249 17278
intro 17279
* 6 198
+ 17040 198
= 17281 17282
imp 61 17283
all 17284
+ 15785 0
= 14750 17286
ind 61
= 14754 1
+ 3463 0
= 1 17290
add0 15785
law 17292
refl 17286
law 17294
subst 17291 17286 15785 17293 17295
subst 2431 15785 17286 17296 17057
subst 17289 0 17286 17297 14758
mp 17287 17288 17298
* 173 6
= 17300 1
+ 13336 173
= 17302 1
+ 60 6
+ 69 5
+ 17305 173
= 17306 1
+ 60 5
s 17308
+ 17305 17
s 17310
= 17311 1
+ 17077 1
s 17313
+ 17079 5
s 17315
= 17316 1
+ 17077 198
+ 17079 6
= 17319 16245
refl 17318
law 17321
subst 17320 17077 17040 17088 17322
= 1 17319
addS 17077 1
law 17325
subst 17324 17318 17314 17326 17322
subst 17317 17318 17282 17323 17327
= 17311 198
+ 17305 1
+ 17093 5
= 17330 17331
+ 587 1
+ 1303 5
= 17333 17334
all 17335
spec 29 59 1536
spec 17336 1 17337
spec 17332 5 17338
refl 17309
law 17340
subst 17329 17308 17313 17339 17341
subst 17312 17314 17282 17328 17342
addS 60 5
law 17344
subst 17307 17309 17282 17343 17345
= 17302 16249
subst 17347 58 60 1536 14878
subst 17303 17304 17282 17346 17348
mulS 6 1
law 17350
subst 17301 14876 17282 17349 17351
intro 17352
gen 17353
mp 17285 17299 17354
gen 17355
mp 63 17280 17356
intro 17357
* 51 198
= 17359 198
imp 56 17360
all 17361
* 51 0
= 17363 0
ind 56
mul0 51
law 17366
mp 17364 17365 17367
* 51 6
= 17369 1
+ 55 51
+ 299 51
= 17372 1
+ 55 0
s 17374
+ 299 0
s 17376
= 17377 1
subst 6192 55 1 1536 6194
= 17377 198
add0 55
law 17381
refl 17375
law 17383
subst 17380 17374 55 17382 17384
subst 17378 6163 198 17379 17385
addS 55 0
law 17387
subst 17373 17375 198 17386 17388
mulS 51 1
law 17390
subst 17370 17371 198 17389 17391
intro 17392
gen 17393
mp 17362 17368 17394
mp 57 17358 17395
intro 17396
= 4024 1
+ 15785 1
+ 3463 5
= 17400 1
= 17400 13
refl 17399
law 17403
subst 17402 15785 0 17054 17404
subst 17401 2 1 17020 17405
mulS 1 0
law 17407
subst 17398 17399 1 17406 17408
gen 17409
mp 54 17397 17410
intro 17411
* 0 198
= 17413 0
imp 49 17414
all 17415
* 0 0
= 17417 0
ind 49
mul0 0
law 17420
mp 17418 17419 17421
= 4374 1
+ 48 0
+ 2955 0
= 17425 1
add0 48
law 17427
subst 17426 48 0 1536 17428
mulS 0 1
law 17430
subst 17423 17424 0 17429 17431
intro 17432
gen 17433
mp 17416 17422 17434
mp 50 17412 17435
intro 17436
= 118 25
imp 17438 4822
= 133 8
= 132 5
imp 17440 17441
all 17442
spec 40 17 1536
spec 17443 5 17444
spec 17439 1 17445
= 140 1
= 16305 1
spec 14 5 6174
subst 17448 13 8 17449 1536
subst 17447 42 8 17450 16341
mp 36 17446 17451
intro 17452
gen 17453
gen 17454
gen 17455
mp 47 17437 17456
intro 17457
+ 17 198
= 17459 16243
imp 17460 37
imp 38 17461
all 17462
= 4394 6178
imp 17464 109
ind 38
subst 17000 6178 1 6182 1536
subst 2916 4394 1 17467 16262
intro 17468
mp 17465 17466 17469
= 16300 9
inj 25 8
law 17472
+ 117 6
= 17474 1
subst 17475 16243 9 17238 1536
= 1 17474
addS 17 1
law 17478
refl 17459
law 17480
subst 17477 17459 16300 17479 17481
subst 16303 17459 9 17476 17482
mp 17471 17473 17483
mp 36 1536 17484
intro 17485
intro 17486
gen 17487
mp 17463 17470 17488
gen 17489
gen 17490
mp 41 17458 17491
intro 17492
+ 117 18
= 17494 1
+ 17116 5
= 17496 1
+ 10549 1
+ 17 117
+ 17499 1
= 17500 11272
spec 10497 17 10498
spec 17501 1 17502
= 17496 13
spec 3694 5 3695
refl 19
law 17506
subst 17504 18 10549 17505 17507
subst 17497 17498 31 17503 17508
= 1 17496
+ 17116 1
= 17511 11271
spec 11296 5 11297
spec 17512 1 17513
subst 17510 19 20 17514 17507
subst 17495 19 31 17509 17515
gen 17516
gen 17517
gen 17518
mp 35 17493 17519
intro 17520
+ 17 13
+ 140 17
= 1 17523
spec 11296 1 11297
spec 10496 5 17525
refl 26
law 17527
subst 17524 26 17522 17526 17528
= 17494 118
refl 20
law 17531
subst 17530 8 13 10797 17532
subst 17495 17522 26 17529 17533
subst 17497 20 26 17534 17514
gen 17535
gen 17536
gen 17537
mp 30 17521 17538
intro 17539
+ 18 198
+ 17 16243
= 17541 17542
imp 21 17543
all 17544
+ 8 0
+ 5 6178
= 17546 17547
ind 21
+ 18 0
= 17550 1
= 18 25
= 1 4394
refl 6178
law 17554
subst 17553 6178 1 6182 17555
refl 8
law 17557
subst 17552 1 6178 17556 17558
add0 8
law 17560
subst 17551 8 17547 17559 17561
mp 17548 17549 17562
+ 17116 6
= 17564 1
s 19
s 17496
= 17567 1
s 20
s 17494
= 17570 1
+ 17 9
+ 117 17190
= 17573 118
= 1 16257
subst 17575 16243 9 17238 16273
refl 17572
law 17577
subst 17574 9 16243 17576 17578
= 1 17573
addS 17 8
law 17581
subst 17580 17572 17569 17582 17578
subst 17571 17572 17542 17579 17583
= 17567 198
refl 17566
law 17586
subst 17585 19 20 1536 17587
subst 17568 17569 17542 17584 17588
addS 18 1
law 17590
subst 17565 17566 17542 17589 17591
intro 17592
gen 17593
mp 17545 17563 17594
gen 17595
gen 17596
mp 24 17540 17597
intro 17598
= 16243 13096
imp 14 17600
all 17601
= 6178 2
ind 14
+ 0 5
= 1 17605
refl 2
law 17607
subst 17606 2 1 17020 17608
subst 16998 1 2 17609 6182
mp 17603 17604 17610
= 17190 1
s 13
= 1 13099
spec 11 1 1536
spec 10 5 17615
subst 17614 13096 17613 17616 13129
= 17190 198
refl 9
law 17619
subst 17618 8 13 1536 17620
subst 17612 17613 13096 17617 17621
subst 16258 9 13096 17622 17238
intro 17623
gen 17624
mp 17602 17611 17625
gen 17626
mp 16 17599 17627
intro 17628
+ 6 198
s 16243
= 17630 17631
imp 10 17632
all 17633
+ 198 0
= 17635 6179
ind 10
+ 6 0
= 17638 1
subst 16198 1 6178 17556 16220
add0 198
law 17641
subst 17639 198 6179 17640 17642
mp 17636 17637 17643
+ 173 6
= 17645 1
s 7
s 13102
= 17648 1
s 9
s 17190
= 17651 198
refl 17650
law 17653
subst 17652 9 16243 17576 17654
= 17648 198
refl 17647
law 17657
subst 17656 7 9 1536 17658
subst 17649 17650 17631 17655 17659
addS 6 1
law 17661
subst 17646 17647 17631 17660 17662
intro 17663
gen 17664
mp 17634 17644 17665
gen 17666
mp 12 17629 17667
intro 17668
+ 0 198
= 17670 198
imp 3 17671
all 17672
+ 0 0
= 17674 0
ind 3
add0 0
law 17677
mp 17675 17676 17678
+ 0 6
= 17680 1
s 2
s 17605
= 17683 198
refl 17682
law 17685
subst 17684 2 1 1536 17686
addS 0 1
law 17688
subst 17681 17682 198 17687 17689
intro 17690
gen 17691
mp 17673 17679 17692
mp 4 17669 17693"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 12
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 12 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n1 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n0))))))))) → (((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ ((∃ n5 : Nat, ((n1 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n4 = n0))))))))) → (((n0 = (Nat.succ 0)) → False) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))) :=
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
