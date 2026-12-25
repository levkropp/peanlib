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
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
+ 5 3
= 26 12
imp 27 7
all 28
imp 29 7
v n3
= 26 31
imp 32 7
all 33
imp 34 7
= 4 12
imp 36 7
all 37
imp 38 7
= 11 31
imp 40 7
all 41
imp 42 7
= 3 12
imp 18 44
imp 43 45
all 46
imp 47 7
imp 39 48
imp 49 7
+ 1 3
= 51 5
imp 52 7
all 53
imp 54 7
* 1 5
s 56
= 4 57
imp 58 7
all 59
imp 60 7
* 3 57
+ 62 1
= 12 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 61 68
imp 69 7
s 12
+ 71 3
v n5
= 72 73
imp 74 7
all 75
imp 76 7
s 5
+ 78 3
* 71 31
s 80
= 79 81
imp 82 7
all 83
imp 84 7
v n4
* 3 81
+ 87 5
= 86 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 85 93
imp 94 7
v n6
* 5 96
s 97
+ 98 3
s 71
* 100 31
s 101
= 99 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 97
= 86 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 95 115
imp 77 116
all 117
all 118
s 73
+ 120 3
s 31
* 122 5
s 123
= 121 124
imp 125 7
all 126
imp 127 7
* 3 124
+ 129 73
= 12 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 128 135
imp 136 7
imp 137 7
imp 119 138
imp 139 7
imp 140 7
imp 70 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 149 7
imp 55 150
imp 151 7
imp 152 7
imp 50 153
imp 154 7
imp 155 7
imp 35 156
imp 157 7
imp 158 7
all 159
imp 160 7
imp 161 7
imp 30 162
imp 163 7
imp 164 7
all 165
imp 166 7
imp 25 167
all 168"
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
= 216 6
imp 217 89
all 218
imp 219 89
all 220
s 112
= 7 222
imp 223 89
all 224
imp 225 89
* 222 1
+ 227 5
= 228 17
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
imp 235 89
all 236
imp 237 89
all 238
all 239
* 168 112
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 242 1
+ 247 5
= 248 127
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
* 1 242
+ 256 5
= 127 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 246 262
imp 263 89
imp 255 264
all 265
all 266
all 267
all 268
imp 264 89
all 270
imp 271 89
all 272
all 273
all 274
= 7 17
imp 276 89
all 277
imp 278 89
imp 200 279
all 280
all 281
s 127
+ 283 1
v n5
s 285
= 284 286
imp 287 89
all 288
imp 289 89
* 283 5
+ 291 112
= 292 285
* 283 1
+ 294 17
= 295 285
imp 296 204
imp 293 297
imp 290 298
all 299
all 300
all 301
all 302
all 303
all 304
= 169 222
imp 306 89
all 307
imp 308 89
+ 227 17
= 310 127
imp 311 89
all 312
imp 313 89
imp 314 89
imp 309 315
imp 316 89
= 228 127
imp 318 89
all 319
imp 320 89
imp 321 89
imp 226 322
imp 323 89
imp 324 104
imp 317 325
all 326
all 327
all 328
all 329
imp 264 255
all 331
all 332
all 333
all 334
* 222 127
s 336
= 169 337
imp 338 89
all 339
imp 340 89
* 1 337
+ 342 17
= 285 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 341 348
imp 349 89
= 7 337
imp 351 89
all 352
imp 353 89
+ 342 5
= 285 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 354 360
imp 361 89
imp 362 104
imp 350 363
all 364
all 365
all 366
all 367
all 368
s 51
+ 370 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 51
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
v n6
s 387
= 169 388
imp 389 89
all 390
imp 391 89
v n7
* 5 393
s 394
+ 395 1
s 168
* 397 112
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 394
= 127 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 264 412
imp 392 413
all 414
all 415
+ 222 1
s 283
* 418 5
s 419
= 417 420
imp 421 89
all 422
imp 423 89
* 1 420
+ 425 112
= 17 426
imp 427 89
all 428
imp 429 89
imp 430 89
imp 424 431
imp 432 89
imp 433 89
imp 416 434
imp 435 89
imp 436 89
imp 386 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
= 169 393
imp 446 89
all 447
imp 448 89
v n8
* 5 450
s 451
+ 452 1
= 453 399
imp 454 89
all 455
imp 456 89
+ 404 451
= 127 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 457 463
imp 464 89
imp 264 465
imp 449 466
all 467
all 468
* 286 5
s 470
= 417 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 469 485
imp 486 89
imp 487 89
imp 386 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
* 1 112
= 5 497
imp 498 89
imp 496 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 445 504
all 505
all 506
all 507
= 169 0
imp 509 89
all 510
imp 511 89
* 5 387
s 513
+ 514 1
= 515 399
imp 516 89
all 517
imp 518 89
+ 404 513
= 127 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 519 525
imp 526 89
imp 264 527
imp 512 528
all 529
all 530
= 417 373
imp 532 89
all 533
imp 534 89
+ 378 112
= 17 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 535 541
imp 542 89
imp 543 89
imp 531 544
imp 545 89
imp 546 89
imp 386 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 552 89
all 553
imp 554 89
= 1 51
imp 555 556
all 557
all 558
= 284 471
imp 560 89
all 561
imp 562 89
+ 476 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 469 572
imp 573 89
imp 574 89
imp 386 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 496 104
imp 583 584
all 585
all 586
all 587
all 588
= 216 17
imp 590 89
all 591
imp 592 89
= 216 5
imp 594 89
all 595
imp 596 89
= 216 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 216 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 285
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 285
s 689
* 690 5
* 222 285
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 279 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 337 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 227
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 222
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 337 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 285 5
= 769 343
imp 770 89
all 771
imp 772 89
imp 773 89
imp 341 774
imp 775 89
imp 768 776
imp 350 777
all 778
all 779
all 780
all 781
all 782
= 216 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 343
imp 795 89
all 796
imp 797 89
imp 798 89
imp 341 799
imp 800 89
= 169 285
imp 802 89
all 803
imp 804 89
* 168 387
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 393 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 264 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 291
= 417 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 387
imp 897 89
all 898
imp 899 89
* 168 393
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 450 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 264
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 450
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 285 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 413
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 386 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 285
s 989
+ 990 1
= 991 420
imp 992 89
all 993
imp 994 89
+ 425 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 416 1004
imp 1005 89
imp 1006 89
imp 386 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 285
s 1020
+ 1021 1
= 1022 399
imp 1023 89
all 1024
imp 1025 89
+ 404 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 264 1034
imp 512 1035
all 1036
all 1037
imp 386 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 386 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 370 5
s 1059
= 417 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 386 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
imp 556 89
+ 662 1
= 1088 5
imp 1089 89
all 1090
imp 1091 89
imp 988 1092
all 1093
all 1094
imp 1087 1095
all 1096
= 371 112
imp 1098 89
all 1099
imp 1100 89
= 1 112
imp 1087 1102
imp 791 1103
all 1104
imp 1105 89
imp 1101 1106
imp 1107 89
= 371 17
imp 1109 89
all 1110
imp 1111 89
= 1 17
imp 1087 1113
imp 725 1114
all 1115
imp 1116 89
imp 1112 1117
imp 1118 89
imp 805 528
all 1120
all 1121
+ 286 1
* 222 5
s 1124
= 1123 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 285
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1122 1139
imp 1140 89
imp 1141 89
imp 386 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 597 1151
imp 1152 89
imp 1153 89
imp 1119 1154
imp 1155 89
imp 1156 89
imp 632 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 204 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 988 1168
imp 593 1169
imp 1108 1170
all 1171
all 1172
all 1173
= 216 51
imp 1175 89
all 1176
imp 1177 89
= 371 5
imp 1179 89
all 1180
imp 1181 89
= 1 5
imp 1087 1183
imp 636 1184
all 1185
imp 1186 89
imp 1182 1187
imp 1188 89
imp 1055 528
all 1190
all 1191
imp 1192 1074
imp 1193 89
imp 1194 89
imp 386 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 1168
imp 1178 1204
imp 1119 1205
hyp
spec 1173 1 1207
spec 1172 51 1208
spec 1206 1 1209
mp 1189 1210 1207
spec 220 0 1207
mp 1178 1211 1212
spec 1085 1 1207
mp 1085 1213 1214
intro 1215
gen 1216
intro 1217
= 371 127
imp 1219 89
all 1220
imp 1221 89
= 1 127
imp 1087 1223
imp 681 1224
all 1225
imp 1226 89
imp 1222 1227
imp 1228 89
imp 805 466
all 1230
all 1231
= 284 1125
imp 1233 89
all 1234
imp 1235 89
+ 1130 127
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 1244 89
imp 1232 1245
imp 1246 89
imp 1247 89
imp 386 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 597 1257
imp 1258 89
imp 1259 89
imp 1229 1260
imp 1261 89
imp 1262 89
imp 204 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 121 1269
imp 1270 89
spec 1166 17 1207
= 113 662
imp 1273 89
all 1274
imp 1275 89
* 127 112
= 128 1277
imp 1278 89
all 1279
imp 1280 89
+ 1277 1
= 1282 5
imp 1283 89
all 1284
imp 1285 89
imp 1286 853
imp 1281 1287
+ 285 1
= 1289 17
imp 1290 89
all 1291
imp 1292 89
= 1289 5
imp 1294 89
all 1295
imp 1296 89
imp 108 1297
imp 1293 1298
all 1299
spec 125 17 1207
spec 1300 69 1301
spec 1288 1 1302
* 112 51
+ 1304 1
= 1305 662
imp 1306 89
all 1307
imp 1308 89
= 113 1304
imp 1310 89
all 1311
imp 1312 89
* 127 51
= 128 1314
imp 1315 89
all 1316
imp 1317 89
+ 1314 1
= 1319 5
imp 1320 89
all 1321
imp 1322 89
imp 1323 853
imp 1318 1324
* 17 51
spec 1300 1326 1301
spec 1325 69 1327
= 17 1326
= 112 1
imp 1330 853
spec 110 17 1207
spec 1331 1326 1332
= 1 1304
spec 53 17 1207
refl 1326
law 1336
subst 1334 1326 17 1335 1337
mp 1329 1333 1338
mp 1313 1328 1339
= 1088 662
imp 1341 89
all 1342
imp 1343 89
= 1319 1277
imp 1345 89
all 1346
imp 1347 89
imp 1286 1323
imp 1348 1349
* 285 51
+ 1351 1
= 1352 17
imp 1353 89
all 1354
imp 1355 89
= 1352 5
imp 1357 89
all 1358
imp 1359 89
imp 108 1360
imp 1356 1361
all 1362
spec 125 1326 1207
spec 1363 69 1364
spec 1350 69 1365
= 113 112
imp 1367 89
all 1368
imp 1369 89
= 128 127
imp 1371 89
all 1372
imp 1373 89
* 127 5
= 1319 1375
imp 1376 89
all 1377
imp 1378 89
imp 597 1379
imp 1374 1380
= 1289 285
imp 1382 89
all 1383
imp 1384 89
* 285 17
+ 1386 1
* 285 5
= 1387 1388
imp 1389 89
all 1390
imp 1391 89
imp 108 1392
imp 1385 1393
all 1394
+ 387 1
= 1396 112
imp 1397 89
all 1398
imp 1399 89
* 387 17
+ 1401 1
= 1402 148
imp 1403 89
all 1404
imp 1405 89
imp 108 1406
imp 1400 1407
all 1408
all 1409
spec 157 17 1207
spec 1410 17 1411
spec 1395 51 1412
spec 1381 5 1413
spec 92 17 1207
mp 1370 1414 1415
mp 593 1416 1207
mp 1309 1366 1417
= 69 69
= 662 1
imp 1420 1286
spec 110 69 1207
spec 1421 69 1422
refl 69
law 1424
mp 1419 1423 1425
mp 1344 1418 1426
mp 1309 1340 1427
mp 1276 1303 1428
imp 496 1286
* 5 939
s 1431
+ 1432 1
= 1433 399
imp 1434 89
all 1435
imp 1436 89
+ 404 1431
= 127 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1437 1443
imp 1444 89
imp 264 1445
imp 900 1446
all 1447
all 1448
imp 1449 977
imp 1450 89
imp 1451 89
imp 386 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
= 1387 5
imp 1461 89
all 1462
imp 1463 89
imp 1460 1464
all 1465
= 17 51
imp 1467 89
spec 1096 17 1207
= 51 17
= 51 1
imp 1471 89
imp 1182 1472
spec 189 51 1207
spec 1473 17 1474
mp 1101 1207 1207
intro 1476
intro 1477
mp 1107 1207 1478
intro 1479
dne 1480
mp 1101 1475 1481
refl 17
law 1483
subst 1102 17 51 1207 1484
mp 1470 1482 1485
intro 1486
mp 1468 1469 1487
spec 1466 5 1488
spec 1430 1 1489
mp 988 1490 1207
mp 1092 1429 1491
mp 121 1207 1492
imp 988 89
imp 593 1494
imp 1495 89
imp 1496 89
imp 1108 1497
imp 1498 89
imp 1499 89
imp 108 1500
imp 1501 89
spec 1266 5 1207
= 25 662
imp 1504 89
all 1505
imp 1506 89
= 113 1277
imp 1508 89
all 1509
imp 1510 89
imp 1286 121
imp 1511 1512
= 128 17
imp 1514 89
all 1515
imp 1516 89
imp 108 853
imp 1517 1518
all 1519
spec 125 5 1207
spec 1520 69 1521
spec 1513 1 1522
* 51 17
+ 1524 1
= 1525 662
imp 1526 89
all 1527
imp 1528 89
= 25 1524
imp 1530 89
all 1531
imp 1532 89
* 51 112
= 113 1534
imp 1535 89
all 1536
imp 1537 89
+ 1534 1
= 1539 5
imp 1540 89
all 1541
imp 1542 89
imp 1543 121
imp 1538 1544
spec 1520 372 1521
spec 1545 69 1546
= 5 372
= 17 1
imp 1549 121
spec 110 5 1207
spec 1550 372 1551
= 1 1524
spec 56 5 1207
refl 372
law 1555
subst 1553 372 5 1554 1556
mp 1548 1552 1557
mp 1533 1547 1558
= 1539 1277
imp 1560 89
all 1561
imp 1562 89
imp 1286 1543
imp 1563 1564
* 51 127
+ 1566 1
= 1567 17
imp 1568 89
all 1569
imp 1570 89
= 1567 5
imp 1572 89
all 1573
imp 1574 89
imp 108 1575
imp 1571 1576
all 1577
spec 125 372 1207
spec 1578 69 1579
spec 1565 69 1580
= 25 17
imp 1582 89
all 1583
imp 1584 89
= 1539 1375
imp 1586 89
all 1587
imp 1588 89
imp 121 1589
imp 673 1590
= 216 285
imp 1592 89
all 1593
imp 1594 89
= 1525 1388
imp 1596 89
all 1597
imp 1598 89
imp 108 1599
imp 1595 1600
all 1601
= 1525 148
imp 1603 89
all 1604
imp 1605 89
imp 108 1606
imp 787 1607
all 1608
all 1609
spec 157 51 1207
spec 1610 17 1611
spec 1602 5 1612
spec 1591 5 1613
= 216 370
imp 1615 89
all 1616
imp 1617 89
imp 1182 597
imp 1618 1619
imp 108 597
imp 593 1621
all 1622
spec 125 51 1207
spec 1623 370 1624
spec 1620 17 1625
spec 102 51 1207
mp 1618 1626 1627
mp 1101 1628 1481
mp 787 1614 1629
spec 92 5 1207
mp 1585 1630 1631
mp 1529 1581 1632
mp 1344 1633 1426
mp 1529 1559 1634
mp 1507 1523 1635
mp 1092 1636 1491
mp 108 1207 1637
mp 1108 1207 1207
mp 593 1207 1207
mp 988 1640 1207
intro 1641
mp 1496 1639 1642
intro 1643
mp 1499 1638 1644
intro 1645
mp 1502 1503 1646
intro 1647
mp 1268 1493 1648
intro 1649
mp 1271 1272 1650
intro 1651
intro 1652
intro 1653
intro 1654
gen 1655
gen 1656
gen 1657
mp 1174 1218 1658
intro 1659
* 112 168
+ 1661 1
= 1662 5
imp 1663 89
all 1664
imp 1665 89
imp 445 1666
all 1667
imp 1094 1668
all 1669
* 17 0
+ 1671 1
= 1672 5
imp 1673 89
all 1674
imp 1675 89
imp 555 1676
all 1677
ind 1094
= 1672 0
imp 1680 89
all 1681
imp 1682 89
* 112 0
+ 1684 1
= 1685 0
imp 1686 89
all 1687
imp 1688 89
= 1685 5
imp 1690 89
all 1691
imp 1692 89
imp 97 1693
imp 1689 1694
* 127 0
+ 1696 1
= 1697 17
imp 1698 89
all 1699
imp 1700 89
= 1697 5
imp 1702 89
all 1703
imp 1704 89
imp 108 1705
imp 1701 1706
all 1707
* 5 0
spec 125 1709 1207
spec 1708 0 1710
spec 1695 1 1711
= 1709 0
= 1671 1
imp 1714 1693
spec 110 1709 1207
spec 1715 0 1716
mul0 5
law 1718
mp 1713 1717 1719
mp 1683 1712 1720
= 2 17
imp 1722 89
all 1723
imp 1724 89
imp 108 97
imp 1725 1726
all 1727
spec 125 0 1207
spec 1728 1 1729
spec 1727 1 1730
spec 97 1 1207
mp 97 1731 1732
= 1 1
spec 110 1 1207
spec 109 1 1735
refl 1
law 1737
mp 1734 1736 1738
mp 92 1733 1739
mp 97 1721 1740
intro 1741
gen 1742
mp 1678 1679 1743
= 17 0
imp 1745 89
= 5 0
imp 1747 89
s 393
= 169 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 466
all 1754
all 1755
s 286
* 1757 5
s 1758
= 417 1759
imp 1760 89
all 1761
imp 1762 89
* 1 1759
+ 1764 112
= 17 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1763 1770
imp 1771 89
imp 1772 89
imp 1756 1773
imp 1774 89
imp 1775 89
imp 386 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
= 169 450
imp 1785 89
all 1786
imp 1787 89
imp 1788 1446
all 1789
all 1790
* 388 5
s 1792
= 417 1793
imp 1794 89
all 1795
imp 1796 89
* 1 1793
+ 1798 112
= 17 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1797 1804
imp 1805 89
imp 1806 89
imp 1791 1807
imp 1808 89
imp 1809 89
imp 386 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
* 1 127
= 5 1819
imp 1820 89
imp 1818 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1784 1826
imp 392 1446
all 1828
all 1829
imp 1830 434
imp 1831 89
imp 1832 89
imp 386 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
v n10
* 5 1842
s 1843
+ 1844 1
= 1845 399
imp 1846 89
all 1847
imp 1848 89
+ 404 1843
= 127 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1849 1855
imp 1856 89
imp 264 1857
imp 449 1858
all 1859
all 1860
imp 1861 485
imp 1862 89
imp 1863 89
imp 386 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
* 1 285
= 5 1873
imp 1874 89
imp 1872 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1841 1880
all 1881
spec 507 17 1207
spec 1882 5 1883
spec 1827 1 1884
mp 445 1885 1207
* 127 222
+ 1887 1
= 1888 17
imp 1889 89
all 1890
imp 1891 89
+ 1277 127
+ 1893 1
= 1894 17
imp 1895 89
all 1896
imp 1897 89
= 1888 1893
imp 1899 89
all 1900
imp 1901 89
* 285 283
+ 1903 1
* 285 127
+ 1905 285
= 1904 1906
imp 1907 89
all 1908
imp 1909 89
+ 1906 1
= 1911 5
imp 1912 89
all 1913
imp 1914 89
= 1904 5
imp 1916 89
all 1917
imp 1918 89
imp 1915 1919
imp 1910 1920
* 387 286
+ 1922 1
= 1923 17
imp 1924 89
all 1925
imp 1926 89
= 1923 5
imp 1928 89
all 1929
imp 1930 89
imp 108 1931
imp 1927 1932
all 1933
+ 662 112
spec 125 1661 1207
spec 1934 1935 1936
spec 1921 5 1937
= 1661 1935
= 1887 1
imp 1940 1919
spec 110 1661 1207
spec 1941 1935 1942
* 17 112
+ 1944 112
= 1 1893
+ 1 127
= 1893 1947
* 127 1
= 1949 1819
spec 66 112 1207
spec 1950 17 1951
refl 1935
law 1953
subst 1948 662 1944 1952 1954
subst 1946 1935 1945 1955 1954
+ 51 17
* 112 1957
+ 51 112
* 127 1959
= 1960 1
+ 112 1944
= 128 1947
spec 15 112 1207
spec 1963 1944 1964
+ 1304 662
+ 1314 1277
= 1967 1
+ 112 662
+ 127 1277
= 1970 128
refl 1969
law 1972
subst 1971 662 1944 1952 1973
+ 1 1277
= 1967 1975
spec 53 112 1207
refl 1966
law 1978
subst 1976 1304 112 1977 1979
subst 1968 1969 1962 1974 1980
* 127 216
+ 1314 1949
= 1982 1983
* 285 8
* 285 1
+ 1388 1986
= 1985 1987
all 1988
spec 74 112 1207
spec 1989 51 1990
spec 1984 17 1991
subst 1961 1966 1962 1981 1992
subst 1961 1962 1945 1965 1993
= 1887 1949
= 222 1
+ 17 51
+ 1 112
= 113 1998
spec 15 17 1207
spec 1999 51 2000
+ 112 51
= 1 2002
= 2002 1
+ 17 0
s 2005
+ 112 0
s 2007
= 2008 193
add0 17
law 2010
refl 2006
law 2012
subst 2009 2005 17 2011 2013
addS 17 0
law 2015
subst 2004 2006 168 2014 2016
refl 1997
law 2018
subst 2003 1997 168 2017 2019
subst 1996 1997 1957 2001 2020
refl 1661
law 2022
subst 1995 168 1957 2021 2023
subst 1940 1958 1945 1994 2024
subst 1940 1945 1935 1956 2025
mp 1939 1943 2026
mp 1902 1938 2027
* 5 127
+ 2029 1
= 2030 17
imp 2031 89
all 2032
imp 2033 89
= 1894 2029
imp 2035 89
all 2036
imp 2037 89
* 17 285
= 1911 2039
imp 2040 89
all 2041
imp 2042 89
+ 2039 1
= 2044 5
imp 2045 89
all 2046
imp 2047 89
imp 2048 1915
imp 2043 2049
* 387 285
+ 2051 387
+ 2052 1
= 2053 17
imp 2054 89
all 2055
imp 2056 89
= 2053 5
imp 2058 89
all 2059
imp 2060 89
imp 108 2061
imp 2057 2062
all 2063
spec 125 1935 1207
spec 2064 497 2065
spec 2050 5 2066
+ 5 5
+ 2068 1
= 2069 2029
imp 2070 89
all 2071
imp 2072 89
= 1894 2068
imp 2074 89
all 2075
imp 2076 89
+ 17 17
= 1911 2078
imp 2079 89
all 2080
imp 2081 89
+ 2078 1
= 2083 5
imp 2084 89
all 2085
imp 2086 89
imp 2087 1915
imp 2082 2088
+ 1 1
spec 2064 2090 2065
spec 2089 497 2091
+ 1905 1
= 2093 17
imp 2094 89
all 2095
imp 2096 89
= 1911 18
imp 2098 89
all 2099
imp 2100 89
imp 1297 2101
imp 2097 2102
+ 2051 1
= 2104 112
imp 2105 89
all 2106
imp 2107 89
+ 2051 17
+ 2109 1
= 2110 135
imp 2111 89
all 2112
imp 2113 89
imp 108 2114
imp 2108 2115
all 2116
* 393 387
+ 2118 1
= 2119 112
imp 2120 89
all 2121
imp 2122 89
+ 2118 17
+ 2124 1
= 2125 135
imp 2126 89
all 2127
imp 2128 89
imp 108 2129
imp 2123 2130
all 2131
all 2132
spec 144 662 1207
spec 2133 1 2134
spec 2117 112 2135
spec 2103 1 2136
= 2093 5
imp 2138 89
all 2139
imp 2140 89
imp 1818 2141
spec 2142 1 1207
mp 496 2143 1207
mp 1286 2137 2144
= 1289 1905
imp 2146 89
all 2147
imp 2148 89
imp 2141 1297
imp 2149 2150
= 1396 17
imp 2152 89
all 2153
imp 2154 89
= 1396 5
imp 2156 89
all 2157
imp 2158 89
imp 108 2159
imp 2155 2160
all 2161
spec 125 112 1207
spec 2162 662 2163
spec 2151 1 2164
= 1289 1351
imp 2166 89
all 2167
imp 2168 89
imp 1360 1297
imp 2169 2170
spec 2162 1304 2163
spec 2171 662 2172
= 112 1304
= 127 1
imp 2175 1297
spec 110 112 1207
spec 2176 1304 2177
= 1 1314
refl 1304
law 2180
subst 2179 1304 112 1977 2181
mp 2174 2178 2182
mp 1318 2173 2183
= 1282 1277
imp 2185 89
all 2186
imp 2187 89
= 1352 1905
imp 2189 89
all 2190
imp 2191 89
imp 2141 1360
imp 2192 2193
* 387 51
+ 2195 1
= 2196 17
imp 2197 89
all 2198
imp 2199 89
= 2196 5
imp 2201 89
all 2202
imp 2203 89
imp 108 2204
imp 2200 2205
all 2206
spec 125 1304 1207
spec 2207 662 2208
spec 2194 662 2209
= 1352 1388
imp 2211 89
all 2212
imp 2213 89
imp 597 2214
imp 1385 2215
= 1396 387
imp 2217 89
all 2218
imp 2219 89
* 387 5
= 1402 2221
imp 2222 89
all 2223
imp 2224 89
imp 108 2225
imp 2220 2226
all 2227
+ 393 1
= 2229 112
imp 2230 89
all 2231
imp 2232 89
* 393 17
+ 2234 1
= 2235 148
imp 2236 89
all 2237
imp 2238 89
imp 108 2239
imp 2233 2240
all 2241
all 2242
spec 157 112 1207
spec 2243 112 2244
spec 2228 51 2245
spec 2216 17 2246
spec 92 112 1207
mp 1374 2247 2248
= 0 17
imp 2250 89
= 2 112
imp 2252 89
all 2253
imp 2254 89
= 0 1
imp 2256 89
imp 2257 597
imp 97 2258
spec 210 0 1207
spec 2259 17 2260
spec 97 17 1207
mp 2255 2261 2262
refl 0
law 2264
subst 191 0 17 1207 2265
mp 1745 1207 2266
intro 2267
mp 2251 2263 2268
mp 787 2249 2269
mp 1348 2210 2270
= 662 662
= 1277 1
imp 2273 2141
spec 110 662 1207
spec 2274 662 2275
refl 662
law 2277
mp 2272 2276 2278
mp 2188 2271 2279
mp 1348 2184 2280
mp 1281 2165 2281
mp 1286 2282 2144
mp 853 2145 2283
mp 2077 2092 2284
* 5 370
+ 2286 1
= 2287 2029
imp 2288 89
all 2289
imp 2290 89
= 2069 2286
imp 2292 89
all 2293
imp 2294 89
* 17 370
= 2083 2296
imp 2297 89
all 2298
imp 2299 89
+ 2296 1
= 2301 5
imp 2302 89
all 2303
imp 2304 89
imp 2305 2087
imp 2300 2306
+ 112 112
+ 2308 1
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
* 1 370
spec 125 2090 1207
spec 2320 2321 2322
spec 2307 497 2323
= 2090 2321
= 2068 1
imp 2326 2087
spec 110 2090 1207
spec 2327 2321 2328
= 1 2286
= 2286 1
+ 51 51
* 1 2332
* 5 2332
= 2334 1
+ 52 52
* 5 51
+ 2337 2337
= 2338 1
+ 1 52
+ 5 2337
= 2341 8
spec 53 1 1207
refl 2340
law 2344
subst 2342 52 1 2343 2345
+ 1 2337
= 2338 2347
refl 2336
law 2349
subst 2348 52 1 2343 2350
subst 2339 2340 2090 2346 2351
* 5 216
+ 2337 59
= 2353 2354
spec 74 1 1207
spec 73 51 2356
spec 2355 51 2357
subst 2335 2336 2090 2352 2358
= 2286 59
= 1 2332
= 2332 1
+ 51 0
s 2363
= 2364 193
add0 51
law 2366
refl 2364
law 2368
subst 2365 2363 51 2367 2369
addS 51 0
law 2371
subst 2362 2364 370 2370 2372
refl 2332
law 2374
subst 2361 2332 370 2373 2375
refl 2321
law 2377
subst 2360 370 2332 2376 2378
subst 2331 2333 2090 2359 2379
subst 2330 2321 2090 2380 2378
mp 2325 2329 2381
mp 2295 2324 2382
= 2030 2029
imp 2384 89
all 2385
imp 2386 89
= 2301 2039
imp 2388 89
all 2389
imp 2390 89
imp 2048 2305
imp 2391 2392
* 112 370
+ 2394 1
= 2395 17
imp 2396 89
all 2397
imp 2398 89
= 2395 5
imp 2400 89
all 2401
imp 2402 89
imp 108 2403
imp 2399 2404
all 2405
spec 125 2321 1207
spec 2406 497 2407
spec 2393 497 2408
= 2301 69
imp 2410 89
all 2411
imp 2412 89
imp 1182 2413
imp 1585 2414
= 1088 148
imp 2416 89
all 2417
imp 2418 89
imp 108 2419
imp 1370 2420
all 2421
spec 157 1 1207
spec 156 1 2423
spec 2422 370 2424
spec 2415 112 2425
spec 92 1 1207
mp 92 2426 2427
= 51 112
imp 2429 89
imp 1472 1182
imp 597 2431
spec 210 51 1207
spec 2432 112 2433
= 0 112
imp 2435 89
= 2 127
imp 2437 89
all 2438
imp 2439 89
spec 2259 112 2260
spec 97 112 1207
mp 2440 2441 2442
= 112 0
subst 191 0 112 1207 2265
mp 2444 1207 2445
intro 2446
mp 2436 2443 2447
mp 673 2434 2448
= 112 51
refl 51
law 2451
subst 556 51 112 1207 2452
mp 2450 1207 2453
intro 2454
mp 2430 2449 2455
mp 1222 2428 2456
mp 2291 2409 2457
= 497 497
= 2029 1
imp 2460 2048
spec 110 497 1207
spec 2461 497 2462
refl 497
law 2464
mp 2459 2463 2465
mp 2387 2458 2466
mp 2291 2383 2467
mp 2073 2285 2468
mp 2038 2067 2469
= 497 5
spec 2461 5 2462
refl 5
law 2473
subst 1113 5 497 1207 2474
mp 2471 2472 2475
mp 2034 2470 2476
mp 1898 2028 2477
intro 2478
mp 498 1207 1207
intro 2480
intro 2481
mp 500 1207 2482
intro 2483
dne 2484
mp 498 2479 2485
intro 2486
mp 496 1207 1207
intro 2488
intro 2489
mp 500 1207 2490
intro 2491
dne 2492
mp 496 2487 2493
intro 2494
mp 501 2495 1207
mp 1892 1207 2496
intro 2497
gen 2498
mp 503 1886 2499
intro 2500
dne 2501
mp 1666 1207 2502
intro 2503
* 127 6
+ 2505 1
= 2506 17
imp 2507 89
all 2508
imp 2509 89
subst 1113 5 0 1207 2474
= 1326 1
= 1304 1
imp 2513 1323
spec 110 1326 1207
spec 2514 1 2515
imp 1055 413
all 2517
all 2518
= 1123 1060
imp 2520 89
all 2521
imp 2522 89
+ 1065 285
= 17 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 2531 89
imp 2519 2532
imp 2533 89
imp 2534 89
imp 386 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2519 1074
imp 2544 89
imp 2545 89
imp 386 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 1055 466
all 2555
all 2556
= 284 1060
imp 2558 89
all 2559
imp 2560 89
+ 1065 127
= 17 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 2569 89
imp 2557 2570
imp 2571 89
imp 2572 89
imp 386 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2557 1074
imp 2582 89
imp 2583 89
imp 386 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 104
imp 2581 2593
imp 1055 1446
all 2595
all 2596
imp 2597 2570
imp 2598 89
imp 2599 89
imp 386 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2597 1074
imp 2609 89
imp 2610 89
imp 386 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 104
imp 2608 2620
all 2621
imp 1861 572
imp 2623 89
imp 2624 89
imp 386 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 1872 104
imp 2633 2634
all 2635
all 2636
spec 588 17 1207
spec 2637 51 2638
spec 2622 1 2639
spec 2594 17 2640
= 193 51
subst 2642 0 5 2511 2452
subst 1256 6 51 2643 1207
mp 2554 2641 2644
spec 1085 17 1207
mp 2543 2645 2646
subst 1183 1 17 2647 1738
subst 2513 17 1 2648 1335
mp 2512 2516 2649
subst 2510 0 5 2511 2650
mp 1666 1207 2651
intro 2652
mp 1748 2504 2653
intro 2654
dne 2655
mp 1666 1207 2656
intro 2657
* 5 222
+ 2659 1
= 2660 17
imp 2661 89
all 2662
imp 2663 89
subst 1102 17 0 1207 1484
* 0 168
+ 2666 1
= 2667 0
imp 2668 89
all 2669
imp 2670 89
* 0 222
+ 2672 1
= 2673 0
imp 2674 89
all 2675
imp 2676 89
= 2673 5
imp 2678 89
all 2679
imp 2680 89
imp 97 2681
imp 2677 2682
* 0 283
+ 2684 1
= 2685 17
imp 2686 89
all 2687
imp 2688 89
= 2685 5
imp 2690 89
all 2691
imp 2692 89
imp 108 2693
imp 2689 2694
all 2695
* 0 6
spec 125 2697 1207
spec 2696 0 2698
spec 2683 1 2699
= 2697 0
= 2666 1
imp 2702 2681
spec 110 2697 1207
spec 2703 0 2704
+ 51 5
* 0 2706
spec 49 2706 1207
= 2666 48
= 168 1
+ 5 51
= 25 42
spec 15 5 1207
spec 2712 51 2713
= 1 1997
= 1997 1
+ 5 0
s 2717
= 2006 193
add0 5
law 2720
refl 2718
law 2722
subst 2719 2717 5 2721 2723
addS 5 0
law 2725
subst 2716 2718 6 2724 2726
refl 2711
law 2728
subst 2715 2711 6 2727 2729
subst 2710 2711 2706 2714 2730
refl 2697
law 2732
subst 2709 6 2706 2731 2733
subst 2702 2707 0 2708 2734
mp 2701 2705 2735
mp 2671 2700 2736
mp 97 2737 1740
subst 2664 0 17 2665 2738
mp 1666 1207 2739
intro 2740
mp 1746 2658 2741
intro 2742
dne 2743
intro 2744
gen 2745
intro 2746
gen 2747
mp 1670 1744 2748
intro 2749
gen 2750
mp 1097 1660 2751
intro 2752
spec 56 1 1207
* 112 127
s 2755
+ 2756 1
= 2757 1060
imp 2758 89
all 2759
imp 2760 89
+ 1065 2755
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
imp 2769 89
imp 1192 2770
imp 2771 89
imp 2772 89
imp 386 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 555 2781
spec 1018 1 1207
spec 1017 0 2783
spec 2782 51 2784
spec 1050 1 1207
mp 1050 2785 2786
subst 1203 55 1 2754 2787
gen 2788
mp 1086 2753 2789
intro 2790
= 51 379
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 377 2796
imp 2797 89
= 51 257
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 246 2803
imp 2804 89
s 2029
+ 2806 1
= 2807 399
imp 2808 89
all 2809
imp 2810 89
+ 404 2029
= 51 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
imp 2805 2819
imp 512 2820
all 2821
all 2822
imp 2798 89
imp 2823 2824
imp 2825 89
imp 2826 89
imp 2798 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
spec 1048 51 1207
* 51 51
s 2834
= 371 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 51
= 51 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
* 168 51
s 2849
= 7 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 5
= 51 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
* 5 112
s 2864
+ 2865 1
* 397 51
s 2867
= 2866 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 2864
= 51 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2863 2881
imp 512 2882
all 2883
all 2884
imp 2848 89
imp 2885 2886
imp 2887 89
imp 2888 89
imp 2848 2889
imp 2890 89
spec 2830 51 1207
+ 370 0
= 2893 2835
spec 2837 0 1207
= 2893 1
= 1 2835
= 2835 1
= 2835 193
spec 56 51 1207
refl 2835
law 2901
subst 2899 2834 51 2900 2902
subst 2898 370 2332 2376 2903
subst 2897 2835 2332 2904 2902
+ 2332 0
add0 2332
law 2907
+ 1 0
= 2893 2909
refl 2893
law 2911
subst 2910 370 2332 2376 2912
subst 2896 2906 2332 2908 2913
subst 2896 2332 2835 2905 2914
mp 2894 2895 2915
intro 2916
mp 2839 1207 2917
* 0 2835
+ 2919 51
= 51 2920
spec 2843 0 1207
= 1 2920
= 2920 1
+ 0 51
spec 3 51 1207
+ 1 51
= 2920 2927
= 2919 1
* 0 2332
spec 49 2332 1207
= 2919 48
refl 2919
law 2933
subst 2932 2835 2332 2904 2934
subst 2929 2930 0 2931 2935
refl 2920
law 2937
subst 2928 2919 0 2936 2938
subst 2924 2925 51 2926 2939
subst 2923 2920 51 2940 2938
mp 2921 2922 2941
intro 2942
mp 2845 2918 2943
intro 2944
mp 2848 1207 2945
= 169 17
imp 2947 89
all 2948
imp 2949 89
spec 181 5 1207
= 417 0
imp 2952 89
all 2953
imp 2954 89
= 417 5
imp 2956 89
all 2957
imp 2958 89
imp 97 2959
imp 2955 2960
= 284 17
imp 2962 89
all 2963
imp 2964 89
= 284 5
imp 2966 89
all 2967
imp 2968 89
imp 108 2969
imp 2965 2970
all 2971
spec 125 6 1207
spec 2972 0 2973
spec 2961 5 2974
mp 512 2975 1207
spec 97 5 1207
mp 1725 2976 2977
mp 2950 2951 2978
intro 2979
dne 2980
intro 2981
intro 2982
gen 2983
gen 2984
mp 2885 1207 2985
mp 2848 2986 2945
intro 2987
mp 2888 2946 2988
intro 2989
mp 2891 2892 2990
intro 2991
mp 2832 2833 2992
intro 2993
gen 2994
mp 1051 2791 2995
intro 2996
* 127 387
s 2998
+ 2999 1
= 3000 1759
imp 3001 89
all 3002
imp 3003 89
+ 1764 2998
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 89
imp 1756 3013
imp 3014 89
imp 3015 89
imp 386 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
s 450
= 169 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 1446
all 3030
all 3031
* 285 393
s 3033
+ 3034 1
s 388
* 3036 5
s 3037
= 3035 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 3033
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 89
imp 3032 3052
imp 3053 89
imp 3054 89
imp 386 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
= 7 690
imp 3064 89
all 3065
imp 3066 89
* 1 690
+ 3068 5
= 387 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
imp 3076 264
imp 3029 3077
all 3078
all 3079
imp 3080 89
imp 3051 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
s 1749
* 3089 5
s 3090
= 417 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 112
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
s 939
= 169 3105
imp 3106 89
all 3107
imp 3108 89
imp 820 264
imp 3109 3110
all 3111
all 3112
imp 3113 89
imp 3104 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
* 17 127
= 939 908
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 906 3128
imp 3129 89
imp 3130 264
imp 900 3131
all 3132
all 3133
imp 3134 89
imp 896 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
all 3143
all 3144
spec 931 5 1207
spec 3145 1 3146
spec 929 222 3147
spec 3122 3123 3148
imp 3109 1858
all 3150
all 3151
* 387 450
s 3153
+ 3154 1
= 3155 3091
imp 3156 89
all 3157
imp 3158 89
+ 3096 3153
= 17 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 3152 3168
imp 3169 89
imp 3170 89
imp 386 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
s 1842
= 169 3180
imp 3181 89
all 3182
imp 3183 89
v n11
* 5 3185
s 3186
+ 3187 1
= 3188 399
imp 3189 89
all 3190
imp 3191 89
+ 404 3186
= 127 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3192 3198
imp 3199 89
imp 264 3200
imp 3184 3201
all 3202
all 3203
* 393 939
s 3205
+ 3206 1
s 3025
* 3208 5
s 3209
= 3207 3210
imp 3211 89
all 3212
imp 3213 89
* 1 3210
+ 3215 3205
= 17 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3214 3221
imp 3222 89
imp 3223 89
imp 3204 3224
imp 3225 89
imp 3226 89
imp 386 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
= 112 379
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 377 3240
imp 3241 89
= 285 257
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 246 3247
imp 3248 89
= 285 1850
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 1849 3254
imp 3255 89
imp 3249 3256
imp 3109 3257
all 3258
all 3259
= 112 3160
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3159 3265
imp 3266 89
imp 3267 89
imp 3260 3268
imp 3269 89
imp 3270 89
imp 3242 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
spec 3233 5 1207
spec 3274 1 1207
s 1534
= 371 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 51
= 127 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
= 216 388
imp 3293 89
all 3294
imp 3295 89
= 216 1749
imp 3297 89
all 3298
imp 3299 89
s 1566
= 7 3301
imp 3302 89
all 3303
imp 3304 89
* 1 3301
+ 3306 5
= 285 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3305 3312
imp 3313 89
s 1524
= 7 3315
imp 3316 89
all 3317
imp 3318 89
* 1 3315
+ 3320 5
= 112 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3319 3326
imp 3327 89
imp 3314 3328
imp 3300 3329
spec 3079 0 1207
spec 3330 51 3331
spec 220 285 1207
mp 3296 3332 3333
mp 3292 3334 1207
mp 386 1207 3335
= 5 393
imp 3337 89
* 397 285
s 3339
= 1433 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 1431
= 387 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
+ 397 1
= 3354 3025
imp 3355 89
all 3356
imp 3357 89
s 222
+ 3359 1
= 3360 3105
imp 3361 89
all 3362
imp 3363 89
* 3359 387
s 3365
= 7 3366
imp 3367 89
all 3368
imp 3369 89
* 1 3366
+ 3371 5
= 393 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3370 3377
imp 3378 89
* 3359 127
s 3380
= 7 3381
imp 3382 89
all 3383
imp 3384 89
* 1 3381
+ 3386 5
= 285 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3385 3392
imp 3393 89
imp 3379 3394
imp 3364 3395
* 1 450
imp 915 3076
imp 3184 3398
all 3399
spec 3400 6 1207
spec 3396 3397 3401
= 3360 6
imp 3403 89
all 3404
imp 3405 89
imp 2959 3406
spec 175 6 1207
spec 3407 393 3408
mp 1788 3409 1207
mp 3358 3402 3410
= 417 939
imp 3412 89
all 3413
imp 3414 89
* 222 387
s 3416
= 7 3417
imp 3418 89
all 3419
imp 3420 89
* 1 3417
+ 3422 5
= 393 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3421 3428
imp 3429 89
= 1845 3366
imp 3431 89
all 3432
imp 3433 89
+ 3371 1843
= 393 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3434 3440
imp 3441 89
imp 3430 3442
imp 3415 3443
= 169 1842
imp 3445 89
all 3446
imp 3447 89
* 397 393
s 3449
= 3188 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 3186
= 450 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
imp 915 3463
imp 3448 3464
all 3465
spec 3466 5 1207
spec 3444 1 3467
mp 1788 3468 1207
all 3400
s 3185
= 169 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 949
all 3476
all 3477
= 417 3105
imp 3479 89
all 3480
imp 3481 89
imp 362 3430
imp 3482 3483
imp 3478 3484
v n12
s 3486
= 169 3487
imp 3488 89
all 3489
imp 3490 89
* 168 939
s 3492
= 7 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 5
= 1842 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
imp 3506 915
imp 3491 3507
all 3508
all 3509
imp 3076 915
imp 3184 3511
imp 3510 3512
all 3513
* 168 1842
s 3515
= 7 3516
imp 3517 89
all 3518
imp 3519 89
* 1 3516
+ 3521 5
= 3185 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3520 3527
imp 3528 89
imp 3529 948
imp 805 3530
all 3531
all 3532
imp 820 948
imp 956 3534
imp 3533 3535
all 3536
all 3537
* 168 3185
s 3539
= 7 3540
imp 3541 89
all 3542
imp 3543 89
* 1 3540
+ 3545 5
= 3486 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3544 3551
imp 3552 89
= 1842 813
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 811 3558
imp 3559 89
imp 3553 3560
imp 805 3561
all 3562
all 3563
= 450 861
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 859 3569
imp 3570 89
imp 3571 3506
imp 956 3572
imp 3564 3573
all 3574
all 3575
all 3576
* 168 3486
s 3578
= 7 3579
imp 3580 89
all 3581
imp 3582 89
v n13
* 1 3579
+ 3585 5
= 3584 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3583 3591
imp 3592 89
imp 3593 820
imp 805 3594
all 3595
all 3596
imp 963 3529
imp 956 3598
imp 3597 3599
all 3600
all 3601
all 3602
all 3603
v n14
= 3605 941
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 938 3610
imp 3611 89
imp 3612 820
imp 805 3613
all 3614
all 3615
= 3486 813
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 811 3621
imp 3622 89
imp 963 3623
imp 956 3624
imp 3616 3625
all 3626
all 3627
all 3628
all 3629
all 3630
spec 972 285 1207
spec 3631 127 3632
spec 3604 112 3633
spec 3577 17 3634
spec 3538 1749 3635
spec 3514 5 3636
spec 3485 1 3637
mp 3470 3638 1207
mp 3029 3639 1207
mp 264 3640 1207
mp 3076 3469 3641
mp 3353 3411 3642
intro 3643
= 25 450
imp 3645 89
all 3646
imp 3647 89
imp 1549 89
imp 3649 2959
imp 121 3650
spec 210 5 1207
spec 3651 393 3652
= 417 6
imp 3654 89
all 3655
imp 3656 89
imp 3657 121
spec 620 5 1207
spec 3658 393 3659
mp 3029 3660 1207
mp 3648 3653 3661
mp 3338 3662 1207
mp 1788 3644 3663
mp 1445 1207 3664
intro 3665
* 17 1842
s 3667
+ 3668 1
s 6
* 3670 127
s 3671
= 3669 3672
imp 3673 89
all 3674
imp 3675 89
* 1 3672
+ 3677 3667
= 285 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3676 3683
imp 3684 89
subst 1113 5 393 1207 2474
s 3105
* 3687 127
s 3688
= 1845 3689
imp 3690 89
all 3691
imp 3692 89
* 1 3689
+ 3694 1843
= 285 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3693 3700
imp 3701 89
* 3025 112
s 3703
= 7 3704
imp 3705 89
all 3706
imp 3707 89
* 1 3704
+ 3709 5
= 127 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3708 3715
imp 3716 89
+ 1749 1
= 3718 3704
imp 3719 89
all 3720
imp 3721 89
+ 3709 393
= 127 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3722 3728
imp 3729 89
+ 3025 1
* 3105 127
s 3732
= 3731 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 450
= 285 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
= 7 3733
imp 3747 89
all 3748
imp 3749 89
+ 3738 5
= 285 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3750 3756
imp 3757 89
= 393 1
imp 3758 3759
imp 3746 3760
* 3180 285
s 3762
= 169 3763
imp 3764 89
all 3765
imp 3766 89
* 1 3763
+ 3768 17
= 387 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3767 3774
imp 3775 89
= 7 3763
imp 3777 89
all 3778
imp 3779 89
+ 3768 5
= 387 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3780 3786
imp 3787 89
imp 3788 104
imp 3776 3789
all 3790
= 169 3417
imp 3792 89
all 3793
imp 3794 89
+ 3422 17
= 393 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3795 3801
imp 3802 89
imp 3430 104
imp 3803 3804
all 3805
all 3806
= 450 343
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 341 3812
imp 3813 89
= 450 355
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 354 3819
imp 3820 89
imp 3821 104
imp 3814 3822
all 3823
all 3824
all 3825
spec 368 112 1207
spec 3826 17 3827
spec 3807 393 3828
spec 3791 387 3829
spec 3761 1 3830
* 3025 285
s 3832
= 3718 3833
imp 3834 89
all 3835
imp 3836 89
* 1 3833
+ 3838 393
= 387 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3837 3844
imp 3845 89
= 3731 3025
imp 3847 89
all 3848
imp 3849 89
+ 3105 1
= 3851 3105
imp 3852 89
all 3853
imp 3854 89
* 3105 387
s 3856
= 7 3857
imp 3858 89
all 3859
imp 3860 89
* 1 3857
+ 3862 5
= 393 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3861 3868
imp 3869 89
imp 3870 3758
imp 3855 3871
spec 3400 393 1207
spec 3872 387 3873
spec 92 1749 1207
mp 3850 3874 3875
mp 3846 3876 1207
mp 3730 3831 3877
= 169 734
imp 3879 89
all 3880
imp 3881 89
* 1 734
+ 3883 17
= 285 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3882 3889
imp 3890 89
subst 3891 5 393 1207 1207
mp 3717 3878 3892
subst 3702 387 1 3893 1207
subst 3685 393 5 3686 3894
mp 1445 1207 3895
intro 3896
mp 3338 3666 3897
intro 3898
dne 3899
intro 3900
intro 3901
gen 3902
gen 3903
mp 3032 1207 3904
mp 3051 3905 1207
intro 3906
mp 3054 3336 3907
intro 3908
mp 3057 3278 3909
intro 3910
mp 3276 3277 3911
intro 3912
intro 3913
mp 3080 1207 1207
intro 3915
intro 3916
mp 3082 1207 3917
intro 3918
dne 3919
mp 3080 3914 3920
intro 3921
mp 3051 1207 1207
intro 3923
intro 3924
mp 3082 1207 3925
intro 3926
dne 3927
mp 3051 3922 3928
intro 3929
mp 3083 3930 1207
mp 3235 1207 3931
intro 3932
gen 3933
mp 3085 1207 3934
intro 3935
dne 3936
mp 3179 1207 3937
intro 3938
gen 3939
mp 3088 3149 3940
intro 3941
dne 3942
intro 3943
mp 896 1207 1207
intro 3945
intro 3946
mp 978 1207 3947
intro 3948
dne 3949
mp 896 3944 3950
intro 3951
mp 976 1207 1207
intro 3953
intro 3954
mp 978 1207 3955
intro 3956
dne 3957
mp 976 3952 3958
intro 3959
mp 979 1207 1207
intro 3961
intro 3962
mp 981 1207 3963
intro 3964
dne 3965
mp 979 3960 3966
intro 3967
mp 386 1207 1207
intro 3969
intro 3970
mp 981 1207 3971
intro 3972
dne 3973
mp 386 3968 3974
intro 3975
mp 982 3976 1207
mp 3063 1207 3977
intro 3978
gen 3979
mp 984 1207 3980
intro 3981
dne 3982
mp 3024 1207 3983
intro 3984
gen 3985
mp 987 1207 3986
intro 3987
dne 3988
intro 3989
gen 3990
gen 3991
gen 3992
mp 1019 2997 3993
intro 3994
* 222 393
s 3996
= 7 3997
imp 3998 89
all 3999
imp 4000 89
* 1 3997
+ 4002 5
= 450 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4001 4008
imp 4009 89
imp 4010 89
all 4011
imp 948 89
all 4013
imp 4014 89
= 1842 257
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 246 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
all 4025
spec 274 387 1207
spec 4026 285 4027
spec 4015 5 4028
= 169 3997
imp 4030 89
all 4031
imp 4032 89
+ 4002 17
= 450 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4033 4039
imp 4040 89
* 283 450
s 4042
= 7 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 5
= 939 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
= 169 693
imp 4057 89
all 4058
imp 4059 89
* 1 693
+ 4061 17
= 387 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
= 7 693
imp 4070 89
all 4071
imp 4072 89
+ 4061 5
= 387 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
* 283 387
s 4082
= 169 4083
imp 4084 89
all 4085
imp 4086 89
* 1 4083
+ 4088 17
= 393 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4087 4094
imp 4095 89
= 7 4083
imp 4097 89
all 4098
imp 4099 89
+ 4088 5
= 393 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4100 4106
imp 4107 89
imp 4108 104
imp 4096 4109
* 286 393
s 4111
= 169 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 17
= 450 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
= 7 4112
imp 4126 89
all 4127
imp 4128 89
+ 4117 5
= 450 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
imp 4137 104
imp 4125 4138
all 4139
* 222 450
s 4141
= 169 4142
imp 4143 89
all 4144
imp 4145 89
* 1 4142
+ 4147 17
= 939 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4146 4153
imp 4154 89
= 7 4142
imp 4156 89
all 4157
imp 4158 89
+ 4147 5
= 939 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4159 4165
imp 4166 89
imp 4167 104
imp 4155 4168
all 4169
all 4170
= 1842 343
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 341 4176
imp 4177 89
= 1842 355
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 354 4183
imp 4184 89
imp 4185 104
imp 4178 4186
all 4187
all 4188
all 4189
spec 368 285 1207
spec 4190 127 4191
spec 4171 17 4192
spec 4140 1 4193
spec 4110 5 4194
= 417 127
imp 4196 89
all 4197
imp 4198 89
= 284 285
imp 4200 89
all 4201
imp 4202 89
imp 4056 4108
imp 4203 4204
imp 900 3507
all 4206
spec 4207 17 1207
spec 4205 1 4208
mp 4199 4209 1207
mp 4010 4210 1207
mp 4081 4195 4211
mp 4069 4212 1207
subst 4056 1 5 4213 1207
mp 4041 1207 4214
intro 4215
gen 4216
mp 4012 4029 4217
intro 4218
dne 4219
intro 4220
intro 4221
intro 4222
gen 4223
gen 4224
gen 4225
gen 4226
gen 4227
gen 4228
gen 4229
mp 973 3995 4230
intro 4231
imp 677 636
imp 597 4233
all 4234
+ 285 17
+ 4236 1
= 4237 5
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4235 4242
imp 4243 89
imp 4244 89
imp 597 4245
imp 4246 89
imp 4247 89
all 4248
+ 387 112
+ 4250 1
= 4251 5
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 639 4256
imp 4257 89
imp 4258 89
imp 597 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
spec 649 113 1207
spec 4264 5 4265
imp 948 264
imp 449 4267
all 4268
all 4269
imp 4270 89
imp 571 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 915 868
imp 900 4280
all 4281
all 4282
imp 4283 89
all 4284
= 8 285
imp 4286 89
all 4287
imp 4288 89
imp 4289 636
imp 597 4290
all 4291
imp 948 868
imp 449 4293
all 4294
all 4295
imp 4296 89
all 4297
imp 4298 89
imp 2159 4299
imp 4292 4300
imp 597 4301
= 2229 5
imp 4303 89
all 4304
imp 4305 89
imp 3506 868
imp 805 4307
all 4308
all 4309
imp 4310 89
all 4311
imp 4312 89
imp 4306 4313
imp 639 4314
imp 597 4315
all 4316
+ 450 1
= 4318 5
imp 4319 89
all 4320
imp 4321 89
= 3185 813
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 811 4327
imp 4328 89
imp 4329 868
imp 805 4330
all 4331
all 4332
imp 4333 89
all 4334
imp 4335 89
imp 4322 4336
imp 639 4337
imp 597 4338
all 4339
all 4340
spec 881 127 1207
spec 4341 112 4342
spec 4317 17 4343
spec 4302 1 4344
mp 597 4345 1207
mp 4235 4346 1207
= 1289 4236
imp 4348 89
all 4349
imp 4350 89
= 1396 4250
imp 4352 89
all 4353
imp 4354 89
imp 4255 2159
imp 4355 4356
= 2229 17
imp 4358 89
all 4359
imp 4360 89
imp 108 4306
imp 4361 4362
all 4363
+ 127 5
spec 125 127 1207
spec 4364 4365 4366
spec 4357 1 4367
= 4365 4365
spec 4349 5 1207
refl 4365
law 4371
mp 4369 4370 4372
intro 4373
mp 4351 4368 4374
mp 4241 4375 1207
mp 1297 4347 4376
= 1123 1793
imp 4378 89
all 4379
imp 4380 89
+ 1798 285
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4388 89
imp 3506 264
imp 1788 4390
all 4391
all 4392
imp 4393 89
imp 4389 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
* 286 112
s 4403
= 284 4404
imp 4405 89
all 4406
imp 4407 89
* 1 4404
+ 4409 127
= 5 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
= 127 3069
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 3067 4422
imp 4423 89
= 112 3069
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 3067 4429
imp 4430 89
imp 4424 4431
imp 449 4432
all 4433
all 4434
imp 4435 89
imp 4417 4436
imp 4437 89
imp 4438 89
all 4439
imp 4289 725
imp 597 4441
all 4442
= 8 387
imp 4444 89
all 4445
imp 4446 89
imp 4447 791
imp 597 4448
all 4449
* 388 127
s 4451
= 169 4452
imp 4453 89
all 4454
imp 4455 89
* 1 4452
+ 4457 17
= 5 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4456 4463
imp 4464 89
= 285 813
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 811 4470
imp 4471 89
imp 4472 827
imp 1788 4473
all 4474
all 4475
imp 4476 89
imp 4465 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 632 4482
imp 4450 4483
imp 787 4484
imp 632 681
imp 597 4486
all 4487
= 5 4062
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4060 4493
imp 4494 89
= 387 908
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 906 4500
imp 4501 89
= 112 908
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 906 4507
imp 4508 89
imp 4502 4509
imp 805 4510
all 4511
all 4512
imp 4513 89
imp 4495 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 677 4519
imp 4488 4520
imp 673 4521
all 4522
spec 843 1 1207
spec 842 5 4524
spec 4523 112 4525
spec 4485 17 4526
mp 593 4527 1207
mp 4443 4528 1207
= 4251 17
imp 4530 89
all 4531
imp 4532 89
= 113 4250
imp 4534 89
all 4535
imp 4536 89
+ 393 127
= 128 4538
imp 4539 89
all 4540
imp 4541 89
+ 4538 1
= 4543 5
imp 4544 89
all 4545
imp 4546 89
imp 4547 853
imp 4542 4548
spec 1300 4236 1301
spec 4549 5 4550
+ 17 285
= 4552 4236
spec 4535 285 1207
spec 1999 285 2000
mp 4553 4554 4555
intro 4556
mp 4537 4551 4557
mp 4533 4558 1207
mp 117 4529 4559
+ 388 1
* 1749 5
s 4562
= 4561 4563
imp 4564 89
all 4565
imp 4566 89
* 1 4563
+ 4568 387
= 17 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
= 169 939
imp 4577 89
all 4578
imp 4579 89
imp 3529 264
imp 4580 4581
all 4582
all 4583
imp 4584 89
imp 4576 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
spec 4591 1 1207
imp 948 4431
imp 449 4595
all 4596
all 4597
imp 4598 89
imp 4417 4599
imp 4600 89
spec 4397 17 1207
mp 4417 1207 1207
= 417 450
imp 4604 89
all 4605
imp 4606 89
= 285 3423
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 3421 4612
imp 4613 89
= 127 3423
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 3421 4619
imp 4620 89
imp 4614 4621
imp 4607 4622
= 285 908
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 906 4628
imp 4629 89
imp 4502 4630
imp 4580 4631
all 4632
spec 4633 5 1207
spec 4623 1 4634
mp 449 4635 1207
* 222 939
s 4637
= 7 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 5
= 1842 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 4614
imp 4607 4652
imp 3529 4502
imp 4580 4654
all 4655
spec 4656 5 1207
spec 4653 1 4657
mp 449 4658 1207
mp 948 4659 1207
mp 4424 4636 4660
intro 4661
intro 4662
gen 4663
gen 4664
mp 4598 4603 4665
intro 4666
mp 4601 4602 4667
intro 4668
mp 4399 4594 4669
intro 4670
intro 4671
mp 4435 1207 1207
intro 4673
intro 4674
mp 4437 1207 4675
intro 4676
dne 4677
mp 4435 4672 4678
intro 4679
intro 4603
intro 4681
mp 4437 1207 4682
intro 4683
dne 4684
mp 4417 4680 4685
intro 4686
mp 4438 4687 1207
mp 4593 1207 4688
intro 4689
gen 4690
mp 4440 4560 4691
intro 4692
dne 4693
mp 4402 1207 4694
intro 4695
gen 4696
mp 4285 4377 4697
intro 4698
dne 4699
intro 4700
mp 4241 1207 1207
intro 4702
intro 4703
mp 4243 1207 4704
intro 4705
dne 4706
mp 4241 4701 4707
intro 4708
mp 4235 1207 1207
intro 4710
intro 4711
mp 4243 1207 4712
intro 4713
dne 4714
mp 4235 4709 4715
intro 4716
mp 4244 1207 1207
intro 4718
intro 4719
mp 4246 1207 4720
intro 4721
dne 4722
mp 4244 4717 4723
intro 4724
mp 597 1207 1207
intro 4726
intro 4727
mp 4246 1207 4728
intro 4729
dne 4730
mp 597 4725 4731
intro 4732
mp 4247 4733 1207
mp 4279 1207 4734
intro 4735
gen 4736
mp 4249 4266 4737
intro 4738
dne 4739
gen 4740
gen 4741
gen 4742
gen 4743
mp 932 4232 4744
intro 4745
= 169 127
imp 4747 89
all 4748
imp 4749 89
imp 915 4431
imp 4750 4751
all 4752
all 4753
imp 4754 89
all 4755
imp 4756 89
imp 632 4757
all 4758
spec 4758 5 1207
mp 1585 4760 1631
intro 4761
= 169 283
imp 4763 89
all 4764
imp 4765 89
imp 4766 4751
all 4767
all 4768
imp 4769 89
all 4770
imp 4771 89
imp 732 4772
imp 4758 4773
all 4774
imp 512 869
all 4776
all 4777
imp 4778 89
all 4779
imp 4780 89
imp 1725 4781
ind 4758
= 0 257
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 246 4788
imp 4789 89
imp 3076 4790
imp 512 4791
all 4792
all 4793
spec 4779 0 1207
mp 4794 4795 2985
intro 4796
intro 4797
mp 4782 4783 4798
mp 632 1207 1207
= 169 286
imp 4801 89
all 4802
imp 4803 89
imp 948 827
imp 4804 4805
all 4806
all 4807
imp 4808 89
all 4809
imp 4810 89
imp 3430 89
all 4812
imp 915 89
all 4814
imp 4815 89
= 939 257
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 246 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
all 4826
spec 274 285 1207
spec 4827 127 4828
spec 4816 5 4829
imp 3506 4509
imp 392 4831
all 4832
all 4833
imp 4834 89
all 4835
imp 4836 89
* 283 285
s 4838
= 169 4839
imp 4840 89
all 4841
imp 4842 89
* 1 4839
+ 4844 17
= 5 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4843 4850
imp 4851 89
imp 4630 4509
imp 900 4853
all 4854
all 4855
imp 4856 89
imp 4852 4857
imp 4858 89
imp 4859 89
all 4860
= 59 387
imp 4862 89
all 4863
imp 4864 89
imp 4289 4865
imp 597 4866
all 4867
* 286 387
s 4869
= 169 4870
imp 4871 89
all 4872
imp 4873 89
* 1 4870
+ 4875 17
= 5 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4874 4881
imp 4882 89
= 387 941
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 938 4888
imp 4889 89
= 112 941
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 938 4895
imp 4896 89
imp 4890 4897
imp 449 4898
all 4899
all 4900
imp 4901 89
imp 4883 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4289 4907
imp 4868 4908
imp 1595 4909
= 216 387
imp 4911 89
all 4912
imp 4913 89
= 59 393
imp 4915 89
all 4916
imp 4917 89
imp 632 4918
imp 597 4919
all 4920
= 5 4034
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4033 4926
imp 4927 89
= 393 3499
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 3497 4933
imp 4934 89
= 112 3499
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 3497 4940
imp 4941 89
imp 4935 4942
imp 805 4943
all 4944
all 4945
imp 4946 89
imp 4928 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4447 4952
imp 4921 4953
imp 4914 4954
all 4955
= 450 813
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 811 4961
imp 4962 89
imp 4963 827
imp 805 4964
all 4965
all 4966
imp 4967 89
imp 801 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 632 4973
imp 794 4974
imp 787 4975
all 4976
all 4977
spec 843 5 1207
spec 4978 112 4979
spec 4956 17 4980
spec 4910 1 4981
mp 673 4982 1207
= 8 393
imp 4984 89
all 4985
imp 4986 89
imp 4987 4865
imp 597 4988
spec 4989 1 1207
mp 597 4990 1207
= 128 387
imp 4992 89
all 4993
imp 4994 89
= 25 285
imp 4996 89
all 4997
imp 4998 89
imp 1297 108
imp 4999 5000
spec 125 1 1207
spec 124 112 5002
spec 5001 285 5003
mp 677 5004 1207
mp 4995 5005 1207
mp 4447 4991 5006
intro 5007
intro 5008
gen 5009
mp 684 4983 5010
= 2229 127
imp 5012 89
all 5013
imp 5014 89
imp 4322 108
imp 3648 5016
spec 124 387 5002
spec 5017 112 5018
* 283 393
s 5020
= 7 5021
imp 5022 89
all 5023
imp 5024 89
* 1 5021
+ 5026 5
= 450 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5025 5032
imp 5033 89
= 8 450
imp 5035 89
all 5036
imp 5037 89
imp 5034 5038
= 8 939
imp 5040 89
all 5041
imp 5042 89
imp 948 5043
all 5044
= 8 1842
imp 5046 89
all 5047
imp 5048 89
imp 4022 5049
all 5050
all 5051
spec 848 387 1207
spec 5052 285 5053
spec 5045 17 5054
spec 5039 1 5055
mp 3430 5056 1207
mp 4987 5019 5057
mp 5015 5058 1207
mp 677 5011 5059
imp 3529 4897
imp 1753 5061
all 5062
all 5063
imp 5064 89
all 5065
imp 5066 89
spec 5065 1 1207
= 5 285
imp 5069 89
= 417 393
imp 5071 89
all 5072
imp 5073 89
= 387 4160
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 4159 5079
imp 5080 89
= 127 4160
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 4159 5086
imp 5087 89
imp 5081 5088
imp 5074 5089
= 285 3499
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 3497 5095
imp 5096 89
imp 4935 5097
imp 1788 5098
all 5099
spec 5100 5 1207
spec 5090 1 5101
mp 900 5102 1207
* 222 1842
s 5104
= 7 5105
imp 5106 89
all 5107
imp 5108 89
* 1 5105
+ 5110 5
= 3185 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5109 5116
imp 5117 89
imp 5118 5081
imp 5074 5119
imp 3553 4935
imp 1788 5121
all 5122
spec 5123 5 1207
spec 5120 1 5124
mp 900 5125 1207
mp 3506 5126 1207
mp 4630 5103 5127
intro 5128
= 25 387
imp 5130 89
all 5131
imp 5132 89
spec 3651 285 3652
spec 3658 285 3659
mp 392 5135 1207
mp 5133 5134 5136
mp 5070 5137 1207
mp 900 5129 5138
mp 4509 1207 5139
intro 5140
* 6 450
s 5142
= 169 5143
imp 5144 89
all 5145
imp 5146 89
* 1 5143
+ 5148 17
= 127 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5147 5154
imp 5155 89
subst 1113 5 285 1207 2474
* 388 939
s 5158
= 7 5159
imp 5160 89
all 5161
imp 5162 89
* 1 5159
+ 5164 5
= 1842 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5163 5170
imp 5171 89
* 1749 450
s 5173
= 7 5174
imp 5175 89
all 5176
imp 5177 89
* 1 5174
+ 5179 5
= 127 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5178 5185
imp 5186 89
= 284 5159
imp 5188 89
all 5189
imp 5190 89
+ 5164 127
= 1842 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5191 5197
imp 5198 89
* 1749 1842
s 5200
= 1123 5201
imp 5202 89
all 5203
imp 5204 89
* 1 5201
+ 5206 285
= 3185 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5205 5212
imp 5213 89
= 7 5201
imp 5215 89
all 5216
imp 5217 89
+ 5206 5
= 3185 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 5226 2175
imp 5214 5227
* 3025 3185
s 5229
= 169 5230
imp 5231 89
all 5232
imp 5233 89
* 1 5230
+ 5235 17
= 3486 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5234 5241
imp 5242 89
= 7 5230
imp 5244 89
all 5245
imp 5246 89
+ 5235 5
= 3486 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 5247 5253
imp 5254 89
imp 5255 104
imp 5243 5256
all 5257
* 222 3486
s 5259
= 169 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 17
= 3584 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
= 7 5260
imp 5274 89
all 5275
imp 5276 89
+ 5265 5
= 3584 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 104
imp 5273 5286
all 5287
all 5288
= 3605 343
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 341 5294
imp 5295 89
= 3605 355
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 354 5301
imp 5302 89
imp 5303 104
imp 5296 5304
all 5305
all 5306
all 5307
spec 368 939 1207
spec 5308 450 5309
spec 5289 285 5310
spec 5258 112 5311
spec 5228 1 5312
mp 5199 5313 1207
mp 5172 5314 1207
subst 5187 112 1 5315 1207
intro 5316
* 6 1842
s 5318
= 169 5319
imp 5320 89
all 5321
imp 5322 89
* 1 5319
+ 5324 17
= 3185 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5323 5330
imp 5331 89
= 1 387
refl 285
law 5334
subst 5333 285 5 5157 5335
subst 5332 5 285 5336 1207
mp 5172 5317 5337
subst 5156 285 5 5157 5338
mp 4509 1207 5339
intro 5340
mp 5070 5141 5341
intro 5342
dne 5343
intro 5344
intro 5345
gen 5346
gen 5347
mp 4834 5068 5348
intro 5349
intro 5350
mp 4856 1207 1207
intro 5352
intro 5353
mp 4858 1207 5354
intro 5355
dne 5356
mp 4856 5351 5357
intro 5358
mp 4852 1207 1207
intro 5360
intro 5361
mp 4858 1207 5362
intro 5363
dne 5364
mp 4852 5359 5365
intro 5366
mp 4859 5367 1207
mp 5067 1207 5368
intro 5369
gen 5370
mp 4861 5060 5371
intro 5372
dne 5373
mp 4837 1207 5374
intro 5375
gen 5376
mp 4813 4830 5377
intro 5378
dne 5379
mp 4811 1207 5380
intro 5381
gen 5382
mp 4756 4800 5383
intro 5384
dne 5385
intro 5386
= 25 168
imp 5388 89
all 5389
imp 5390 89
imp 186 108
imp 5391 5392
spec 124 193 5002
spec 5393 17 5394
spec 102 1 1207
mp 102 5395 5396
mp 732 5397 1207
mp 632 5387 5398
intro 5399
intro 5400
gen 5401
mp 4775 4799 5402
mp 4759 4762 5403
intro 5404
intro 5405
intro 5406
gen 5407
gen 5408
gen 5409
gen 5410
mp 882 4746 5411
intro 5412
mp 261 1207 1207
intro 5414
intro 5415
mp 263 1207 5416
intro 5417
dne 5418
+ 5 256
= 5420 127
spec 4997 256 1207
* 5 337
+ 17 5423
= 5424 1
= 1 285
refl 127
law 5427
subst 5426 127 257 1207 5428
spec 2712 256 2713
subst 5425 257 127 5429 5430
mp 5421 5422 5431
intro 5432
mp 4999 1207 5433
intro 5434
gen 5435
mp 260 5419 5436
intro 5437
dne 5438
intro 5439
gen 5440
gen 5441
gen 5442
gen 5443
mp 849 5413 5444
intro 5445
= 7 127
imp 5447 89
all 5448
imp 5449 89
* 6 285
s 5451
* 5452 1
* 4839 17
s 5454
= 5453 5455
imp 5456 89
all 5457
imp 5458 89
imp 5450 5459
all 5460
imp 5461 89
all 5462
imp 204 681
imp 597 5464
all 5465
* 6 387
s 5467
* 5468 1
* 3417 17
s 5470
= 5469 5471
imp 5472 89
all 5473
imp 5474 89
imp 732 5475
all 5476
imp 5477 89
all 5478
imp 5479 89
imp 5466 5480
imp 673 5481
spec 749 17 1207
spec 5482 5 5483
mp 787 5484 1207
mp 794 5485 1207
= 417 4839
imp 5487 89
all 5488
imp 5489 89
+ 4844 112
= 5 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5490 5496
imp 5497 89
imp 915 4509
imp 900 5499
all 5500
all 5501
imp 5502 89
imp 5498 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
* 337 5
s 5509
* 336 285
+ 5511 17
* 5510 5512
+ 285 5513
= 5514 343
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 341 5519
imp 5520 89
* 4870 112
s 5522
* 4869 393
+ 5524 127
* 5523 5525
+ 393 5526
= 5527 813
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 811 5532
imp 5533 89
imp 820 5534
imp 805 5535
all 5536
all 5537
imp 5538 89
imp 5521 5539
imp 5540 89
s 247
* 241 127
+ 5543 5
* 5542 5544
+ 127 5545
spec 5506 5546 1207
= 25 336
imp 5548 89
all 5549
imp 5550 89
imp 121 3657
spec 175 5 1207
spec 5552 241 5553
= 128 336
imp 5555 89
all 5556
imp 5557 89
= 25 127
imp 5559 89
all 5560
imp 5561 89
= 113 285
imp 5563 89
all 5564
imp 5565 89
imp 1297 121
imp 5566 5567
spec 1520 112 1521
spec 5568 241 5569
mp 5562 5570 1207
= 1567 336
imp 5572 89
all 5573
imp 5574 89
= 128 1566
imp 5576 89
all 5577
imp 5578 89
* 51 285
= 1289 5580
imp 5581 89
all 5582
imp 5583 89
+ 5580 1
= 5585 5
imp 5586 89
all 5587
imp 5588 89
imp 5589 1297
imp 5584 5590
spec 2162 1534 2163
spec 5591 241 5592
= 112 1534
spec 2176 1534 2177
= 1 1566
spec 56 112 1207
refl 1534
law 5598
subst 5596 1534 112 5597 5599
mp 5594 5595 5600
mp 5579 5593 5601
= 216 222
imp 5603 89
all 5604
imp 5605 89
= 216 283
imp 5607 89
all 5608
imp 5609 89
= 5585 291
imp 5611 89
all 5612
imp 5613 89
imp 1297 5614
imp 5610 5615
= 216 286
imp 5617 89
all 5618
imp 5619 89
= 1525 470
imp 5621 89
all 5622
imp 5623 89
imp 108 5624
imp 5620 5625
all 5626
spec 1610 168 1611
spec 5627 112 5628
spec 5616 112 5629
spec 220 17 1207
mp 5606 5630 5631
mp 1374 5632 2248
mp 5575 5602 5633
mp 5558 5571 5634
mp 5551 5554 5635
mp 341 1207 5636
* 1 5544
+ 5638 127
* 5639 242
+ 5640 5
= 5546 5641
spec 5516 5639 1207
s 764
* 5644 5512
+ 285 5645
* 1 5512
+ 5647 285
* 5648 337
+ 5649 17
= 5646 5650
* 4839 1
s 5652
* 4838 387
+ 5654 5
* 5653 5655
+ 387 5656
* 1 5655
+ 5658 387
* 5659 4839
+ 5660 5
= 5657 5661
all 5662
* 4870 1
s 5664
* 4869 17
+ 5666 5
* 5665 5667
+ 17 5668
* 1 5667
+ 5670 17
* 5671 4870
+ 5672 5
= 5669 5673
all 5674
all 5675
spec 762 241 1207
spec 5676 127 5677
spec 5663 5 5678
spec 5651 1 5679
mp 5642 5643 5680
intro 5681
mp 5518 5637 5682
intro 5683
mp 5521 1207 5684
* 807 1
= 5686 5526
imp 5687 89
all 5688
imp 5689 89
* 3997 1
= 5691 5
imp 5692 89
all 5693
imp 5694 89
+ 450 5
= 5696 4034
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 4033 5701
imp 5702 89
imp 5695 5703
imp 4041 5704
+ 5654 112
* 5455 5706
= 169 4043
imp 5708 89
all 5709
imp 5710 89
+ 4048 17
= 939 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5711 5717
imp 5718 89
* 4043 1
= 5720 5
imp 5721 89
all 5722
imp 5723 89
+ 939 5
= 5725 5712
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5711 5730
imp 5731 89
imp 5724 5732
imp 5719 5733
all 5734
= 169 4638
imp 5736 89
all 5737
imp 5738 89
+ 4643 17
= 1842 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5739 5745
imp 5746 89
* 4638 1
= 5748 5
imp 5749 89
all 5750
imp 5751 89
+ 1842 5
= 5753 5740
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5739 5758
imp 5759 89
imp 5752 5760
imp 5747 5761
all 5762
all 5763
= 3185 343
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 341 5769
imp 5770 89
+ 3185 5
= 5772 343
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 341 5777
imp 5778 89
imp 768 5779
imp 5771 5780
all 5781
all 5782
all 5783
spec 782 387 1207
spec 5784 285 5785
spec 5764 5 5786
spec 5735 1 5787
spec 5705 5707 5788
mp 820 5789 1207
= 5686 5523
imp 5791 89
all 5792
imp 5793 89
* 388 393
s 5795
* 5796 127
s 5797
= 5691 5798
imp 5799 89
all 5800
imp 5801 89
* 5798 5
= 5691 5803
imp 5804 89
all 5805
imp 5806 89
imp 5802 5807
= 5720 17
imp 5809 89
all 5810
imp 5811 89
= 5720 69
imp 5813 89
all 5814
imp 5815 89
imp 5812 5816
all 5817
spec 617 5452 1207
spec 5818 5455 5819
spec 5808 5706 5820
= 7 387
imp 5822 89
all 5823
imp 5824 89
* 6 393
s 5826
* 5827 1
= 5828 5798
imp 5829 89
all 5830
imp 5831 89
imp 5825 5832
spec 5833 5 1207
mp 805 5834 1207
mp 5794 5821 5835
mp 5690 5790 5836
intro 5837
intro 5838
gen 5839
gen 5840
mp 5538 5685 5841
intro 5842
mp 5541 5547 5843
intro 5844
mp 5508 1207 5845
intro 5846
gen 5847
mp 5463 5486 5848
intro 5849
dne 5850
intro 5851
intro 5852
intro 5853
gen 5854
gen 5855
gen 5856
gen 5857
mp 844 5446 5858
intro 5859
mp 341 1207 1207
intro 5861
intro 5862
mp 349 1207 5863
intro 5864
dne 5865
mp 341 1207 5866
mp 347 1207 1207
intro 5868
intro 5869
mp 349 1207 5870
intro 5871
dne 5872
+ 387 17
= 5874 5491
imp 5875 89
all 5876
imp 5877 89
= 5652 17
imp 5879 89
all 5880
+ 393 112
+ 4875 127
= 5882 5883
imp 5884 89
all 5885
imp 5886 89
* 8 4839
+ 5888 112
= 5874 5889
spec 5885 8 1207
* 18 4870
+ 5892 127
= 1998 5893
* 5 4839
+ 5895 112
= 1 393
refl 387
law 5898
subst 5897 387 5896 1207 5899
* 17 4870
+ 5901 127
+ 5902 1
= 5903 5893
* 4870 5
= 1 5905
refl 5652
law 5907
subst 5906 5652 17 1207 5908
subst 1102 17 5652 5909 1484
+ 5902 5905
= 5911 1
* 127 285
* 1 5913
* 5 5913
+ 1020 112
+ 5915 5916
+ 5 5917
+ 1873 5918
+ 5914 5919
+ 1 5920
= 1 5893
= 5893 1
+ 5915 1020
+ 5 5924
+ 1873 5925
+ 5914 5926
+ 1 5927
+ 5928 112
* 285 387
* 5 5930
* 17 5930
* 17 387
+ 5932 5933
+ 17 5934
+ 513 5935
+ 5931 5936
+ 5 5937
+ 5938 127
= 5939 1
+ 5927 112
+ 1 5941
+ 5937 127
+ 5 5943
= 5944 8
= 5943 1
+ 5926 112
+ 5914 5947
+ 5936 127
+ 5931 5949
+ 5931 1
= 5950 5951
= 5949 1
+ 5925 112
+ 1873 5954
+ 5935 127
+ 513 5956
+ 513 1
= 5957 5958
= 5956 1
+ 5924 112
+ 5 5961
+ 5934 127
+ 17 5963
= 5964 25
+ 5934 1
+ 5933 1
+ 5932 5967
= 5966 5968
* 387 393
* 112 5970
+ 5971 5
+ 5972 1
+ 5971 8
= 5973 5974
all 5975
spec 23 5915 1207
spec 5976 1020 5977
spec 5969 112 5978
refl 5962
law 5980
subst 5965 5961 5917 5979 5981
+ 5935 1
+ 17 5966
= 5983 5984
+ 112 8
= 159 5986
all 5987
spec 23 5 1207
spec 5988 5924 5989
spec 5985 112 5990
subst 5960 5962 5918 5982 5991
refl 5955
law 5993
subst 5959 5954 5918 5992 5994
+ 5936 1
+ 513 5983
= 5996 5997
* 17 393
+ 5999 5
+ 6000 1
+ 5999 8
= 6001 6002
all 6003
spec 23 1873 1207
spec 6004 5925 6005
spec 5998 112 6006
subst 5953 5955 5919 5995 6007
refl 5948
law 6009
subst 5952 5947 5919 6008 6010
+ 5937 1
+ 5931 5996
= 6012 6013
* 17 5970
+ 6015 5
+ 6016 1
+ 6015 8
= 6017 6018
all 6019
spec 23 5914 1207
spec 6020 5926 6021
spec 6014 112 6022
subst 5946 5948 5920 6011 6023
refl 5942
law 6025
subst 5945 5941 5920 6024 6026
+ 5938 1
+ 5 6012
= 6028 6029
spec 23 1 1207
spec 22 5927 6031
spec 6030 112 6032
subst 5940 5942 5921 6027 6033
= 5893 1947
= 5892 1
+ 5913 285
+ 51 6037
* 13 6038
+ 5 17
+ 5930 387
+ 51 6041
* 6040 6042
= 6043 1
+ 5914 1873
+ 1 6045
+ 6046 5925
+ 5931 513
+ 5 6048
+ 6049 5935
= 6050 1
+ 6045 5925
+ 1 6052
+ 6048 5935
+ 5 6054
= 6055 8
+ 6048 1
+ 5931 5958
= 6057 6058
spec 6020 1873 6021
spec 6059 5925 6060
refl 6053
law 6062
subst 6056 6052 5927 6061 6063
+ 6049 1
+ 5 6057
= 6065 6066
spec 22 6045 6031
spec 6067 5925 6068
subst 6051 6053 5928 6064 6069
* 1 6038
* 5 6038
+ 6071 6072
* 5 6042
* 17 6042
+ 6074 6075
= 6076 1
+ 6046 6072
+ 6049 6075
= 6079 6065
= 6075 1
* 5 6037
+ 2337 6082
* 17 6041
+ 1326 6084
= 6085 1
+ 5 6082
+ 17 6084
= 6088 25
+ 5930 1
* 17 6090
+ 5932 70
= 6091 6092
* 112 8
+ 148 606
= 6094 6095
all 6096
spec 74 5 1207
spec 6097 5913 6098
spec 6093 285 6099
refl 6087
law 6101
subst 6089 6082 5924 6100 6102
+ 1 6084
= 6085 6104
spec 53 5 1207
refl 6083
law 6107
subst 6105 2337 5 6106 6108
subst 6086 6087 5925 6103 6109
* 17 216
+ 1326 70
= 6111 6112
spec 6097 51 6098
spec 6113 6037 6114
subst 6081 6083 5925 6110 6115
refl 6078
law 6117
subst 6080 6072 5925 6116 6118
+ 1 6075
= 6076 6120
= 6074 1
* 1 6037
+ 52 6123
* 5 6041
+ 2337 6125
= 6126 1
+ 1 6123
+ 5 6125
= 6129 8
* 5 6090
+ 5931 59
= 6131 6132
spec 73 5913 2356
spec 6133 285 6134
refl 6128
law 6136
subst 6130 6123 6045 6135 6137
+ 1 6125
= 6126 6139
refl 6124
law 6141
subst 6140 52 1 2343 6142
subst 6127 6128 6046 6138 6143
spec 2355 6037 2357
subst 6122 6124 6046 6144 6145
refl 6073
law 6147
subst 6121 6071 6046 6146 6148
subst 6077 6078 6047 6119 6149
* 6040 1
+ 59 70
= 6151 6152
spec 80 1 1207
spec 79 5 6154
spec 6153 6038 6155
subst 6044 6073 6047 6150 6156
subst 6044 6047 5928 6070 6157
* 13 4839
* 6040 4870
= 6160 6151
= 4870 1
+ 6037 51
+ 6041 51
= 6164 1
+ 51 285
+ 5913 6166
+ 5930 216
+ 51 6090
= 6168 6169
+ 5970 8
+ 5970 1
+ 5 6172
= 6171 6173
all 6174
spec 34 5913 1207
spec 6175 51 6176
spec 6170 285 6177
+ 285 51
+ 5913 6179
+ 387 51
+ 5930 6181
= 6182 6090
+ 1 387
= 1396 6184
spec 15 285 1207
spec 6185 51 6186
refl 6180
law 6188
subst 6183 6179 6166 6187 6189
+ 6041 1
+ 5930 1396
= 6191 6192
+ 5970 5
+ 6194 1
= 6195 6171
all 6196
spec 23 5913 1207
spec 6197 285 6198
spec 6193 51 6199
subst 6165 6180 6167 6190 6200
subst 6165 6167 6038 6178 6201
s 6037
= 1 6164
+ 6037 0
s 6205
+ 6041 0
s 6207
= 6208 193
add0 6037
law 6210
refl 6206
law 6212
subst 6209 6205 6037 6211 6213
addS 6037 0
law 6215
subst 6165 6206 6203 6214 6216
refl 6163
law 6218
subst 6204 6163 6203 6217 6219
= 4870 193
= 4869 1
+ 51 127
* 6223 285
* 6166 387
= 6225 1
+ 285 5913
spec 6185 5913 6186
+ 5580 5913
* 51 387
+ 6230 5930
+ 1 5930
= 6231 6232
spec 56 285 1207
refl 6229
law 6235
subst 6233 5580 285 6234 6236
* 6166 1
+ 55 1986
= 6238 6239
* 2706 1
+ 55 59
= 6241 6242
all 6243
spec 80 51 1207
spec 6244 127 6245
spec 6240 285 6246
subst 6226 6229 6227 6237 6247
subst 6226 6227 6037 6228 6248
* 1 387
= 4869 6250
= 286 1
+ 127 51
+ 1 285
= 1289 6254
spec 15 127 1207
spec 6255 51 6256
= 1 6179
= 6179 1
+ 127 0
s 6260
+ 285 0
s 6262
= 6263 193
add0 127
law 6265
refl 6261
law 6267
subst 6264 6260 127 6266 6268
addS 127 0
law 6270
subst 6259 6261 283 6269 6271
refl 6253
law 6273
subst 6258 6253 283 6272 6274
subst 6252 6253 6223 6257 6275
refl 4838
law 6277
subst 6251 283 6223 6276 6278
subst 6222 6224 6037 6249 6279
refl 4839
law 6281
subst 6221 4838 6037 6280 6282
subst 6162 6203 6163 6220 6283
subst 6162 6163 6038 6202 6284
refl 6159
law 6286
subst 6161 4839 6038 6285 6287
= 5892 4875
spec 2712 1 2713
refl 5888
law 6291
subst 6289 8 13 6290 6292
subst 6036 6159 6039 6288 6293
subst 6036 6039 5928 6158 6294
refl 5889
law 6296
subst 6035 5888 5928 6295 6297
subst 5923 5929 5921 6034 6298
subst 5922 5889 5921 6299 6297
+ 5918 6046
+ 5933 127
+ 5932 6302
+ 17 6303
+ 6304 6049
= 6305 1
+ 1873 5917
+ 5914 6307
+ 1 6308
+ 5 6309
+ 513 6303
+ 5931 6311
+ 5 6312
+ 17 6313
= 6314 1
+ 5 6308
+ 1 6316
+ 17 6312
+ 5 6318
= 6319 8
= 6318 1
+ 5 6307
+ 5914 6322
+ 17 6311
+ 5931 6324
= 6325 5951
+ 17 5958
+ 513 25
= 6327 6328
+ 5 113
= 5986 6330
all 6331
spec 34 5 1207
spec 6332 1873 6333
spec 6329 5917 6334
refl 6323
law 6336
subst 6326 6322 5919 6335 6337
+ 17 5951
+ 5931 25
= 6339 6340
spec 6332 5914 6333
spec 6341 6307 6342
subst 6321 6323 5920 6338 6343
refl 6317
law 6345
subst 6320 6316 5920 6344 6346
spec 6332 1 6333
spec 32 6308 6348
subst 6315 6317 5921 6347 6349
+ 5917 6046
+ 5 6351
+ 6303 6049
+ 17 6353
= 6354 25
= 6353 1
+ 1873 5916
+ 5914 6357
+ 1 6358
+ 5915 6359
+ 513 6302
+ 5931 6361
+ 5 6362
+ 5932 6363
= 6364 1
+ 5915 6358
+ 1 6366
+ 5932 6362
+ 5 6368
= 6369 8
= 6368 1
+ 5915 6357
+ 5914 6372
+ 5932 6361
+ 5931 6374
= 6375 5951
+ 5932 5958
+ 5932 1
+ 513 6378
= 6377 6379
+ 5971 1
+ 5 6381
= 5974 6382
all 6383
spec 34 5915 1207
spec 6384 1873 6385
spec 6380 5916 6386
refl 6373
law 6388
subst 6376 6372 6307 6387 6389
+ 5932 5951
+ 5931 6378
= 6391 6392
spec 6384 5914 6385
spec 6393 6357 6394
subst 6371 6373 6308 6390 6395
refl 6367
law 6397
subst 6370 6366 6308 6396 6398
+ 5932 8
+ 5 6378
= 6400 6401
spec 6384 1 6385
spec 6402 6358 6403
subst 6365 6367 6309 6399 6404
+ 5916 6046
+ 5915 6406
+ 6302 6049
+ 5932 6408
= 6409 6378
= 6408 1
+ 1873 112
+ 5914 6412
+ 1 6413
+ 1020 6414
+ 513 127
+ 5931 6416
+ 5 6417
+ 5933 6418
= 6419 1
+ 1020 6413
+ 1 6421
+ 5933 6417
+ 5 6423
= 6424 8
= 6423 1
+ 1020 6412
+ 5914 6427
+ 5933 6416
+ 5931 6429
= 6430 5951
+ 5933 5958
+ 513 5967
= 6432 6433
* 112 393
+ 6435 8
+ 6435 1
+ 5 6437
= 6436 6438
all 6439
spec 34 1020 1207
spec 6440 1873 6441
spec 6434 112 6442
refl 6428
law 6444
subst 6431 6427 6357 6443 6445
+ 5933 5951
+ 5931 5967
= 6447 6448
spec 6440 5914 6441
spec 6449 6412 6450
subst 6426 6428 6358 6446 6451
refl 6422
law 6453
subst 6425 6421 6358 6452 6454
+ 5933 8
+ 5 5967
= 6456 6457
spec 6440 1 6441
spec 6458 6413 6459
subst 6420 6422 6359 6455 6460
+ 112 6046
+ 1020 6462
+ 127 6049
+ 5933 6464
= 6465 5967
= 6464 1
+ 112 6045
+ 1 6468
+ 127 6048
+ 5 6470
= 6471 8
= 6470 1
+ 112 1873
+ 5914 6474
+ 127 513
+ 5931 6476
= 6477 5951
spec 1963 1873 1964
refl 6475
law 6480
subst 6478 6474 6412 6479 6481
+ 127 5951
+ 5931 128
= 6483 6484
+ 285 8
+ 5 1289
= 6486 6487
all 6488
spec 34 112 1207
spec 6489 5914 6490
spec 6485 1873 6491
subst 6473 6475 6413 6482 6492
refl 6469
law 6494
subst 6472 6468 6413 6493 6495
+ 127 8
+ 5 128
= 6497 6498
spec 6489 1 6490
spec 6499 6045 6500
subst 6467 6469 6414 6496 6501
refl 6463
law 6503
subst 6466 6462 6414 6502 6504
+ 6302 1
+ 5933 128
= 6506 6507
+ 6435 5
+ 6509 1
= 6510 6436
all 6511
spec 23 1020 1207
spec 6512 112 6513
spec 6508 6046 6514
subst 6411 6463 6415 6505 6515
subst 6411 6415 6359 6461 6516
refl 6407
law 6518
subst 6410 6406 6359 6517 6519
+ 6303 1
+ 5932 6506
= 6521 6522
spec 5976 5916 5977
spec 6523 6046 6524
subst 6356 6407 6360 6520 6525
subst 6356 6360 6309 6405 6526
refl 6352
law 6528
subst 6355 6351 6309 6527 6529
+ 6304 1
+ 17 6521
= 6531 6532
spec 5988 5917 5989
spec 6533 6046 6534
subst 6306 6352 6310 6530 6535
subst 6306 6310 5921 6350 6536
+ 5918 5652
+ 6304 5905
= 6539 6531
= 5905 1
* 6038 1
* 6042 5
= 6543 1
* 6037 1
+ 55 6545
* 6041 5
+ 372 6547
= 6548 1
+ 1 6545
+ 5 6547
= 6551 8
= 6547 1
* 5913 1
+ 6554 1986
* 5930 5
+ 6556 2221
= 6557 1
+ 5914 1986
+ 5931 2221
= 6560 5951
* 387 1
= 6562 6250
spec 66 285 1207
spec 6563 1 6564
refl 6559
law 6566
subst 6561 1986 1873 6565 6567
+ 1 2221
= 6557 6569
= 6556 1
* 127 1873
* 285 513
= 6573 1
* 1819 285
* 1020 1
* 5 1986
= 6576 6577
spec 86 1 1207
spec 85 127 6579
spec 6578 285 6580
* 1949 285
* 1388 387
= 6583 6250
= 1986 1873
spec 66 127 1207
spec 6585 1 6586
refl 6582
law 6588
subst 6584 1949 1819 6587 6589
= 1 6583
* 1388 1
* 285 59
= 6592 6593
* 2221 1
* 387 59
= 6595 6596
all 6597
spec 86 127 1207
spec 6598 1 6599
spec 6594 285 6600
subst 6591 6582 6572 6601 6589
subst 6574 6582 6575 6590 6602
subst 6574 6575 5914 6581 6603
* 127 1986
* 285 2221
= 6606 1986
refl 6605
law 6608
subst 6607 1986 1873 6565 6609
* 5930 1
* 285 6562
= 6611 6612
spec 6598 285 6599
spec 6613 1 6614
subst 6571 6605 6572 6610 6615
subst 6571 6572 5914 6604 6616
refl 6555
law 6618
subst 6570 6554 5914 6617 6619
subst 6558 6559 6045 6568 6620
* 6041 1
+ 6611 6562
= 6622 6623
* 6194 1
* 5970 1
+ 6626 59
= 6625 6627
all 6628
spec 80 5913 1207
spec 6629 285 6630
spec 6624 1 6631
subst 6553 6555 6045 6621 6632
refl 6550
law 6634
subst 6552 6545 6045 6633 6635
+ 1 6547
= 6548 6637
refl 6546
law 6639
subst 6638 55 1 2754 6640
subst 6549 6550 6046 6636 6641
* 6042 1
+ 55 6622
= 6643 6644
spec 6244 6037 6245
spec 6645 1 6646
subst 6544 6546 6046 6642 6647
= 5905 64
subst 6649 4839 6038 6285 5908
subst 6541 6542 6046 6648 6650
refl 6538
law 6652
subst 6540 5652 6046 6651 6653
+ 1 5905
= 5911 6655
= 5902 1
= 5902 1947
= 5901 1
= 5901 70
refl 5895
law 6661
subst 6660 4839 6038 6285 6662
subst 6659 6072 5925 6116 6663
refl 5896
law 6665
subst 6658 5895 5925 6664 6666
subst 6657 5954 5918 5992 6667
+ 5896 5652
refl 6669
law 6670
subst 6656 5896 5918 6668 6671
subst 5912 6538 6301 6654 6672
subst 5912 6301 5921 6537 6673
subst 5912 5921 5889 6300 6674
subst 5904 5652 17 5910 6675
subst 5894 5896 387 5900 6676
mp 5890 5891 6677
intro 6678
mp 5887 1207 6679
intro 6680
gen 6681
mp 5881 1207 6682
intro 6683
dne 6684
mp 5878 1207 6685
intro 6686
gen 6687
mp 346 5873 6688
intro 6689
dne 6690
mp 773 5867 6691
intro 6692
intro 6693
intro 6694
gen 6695
gen 6696
gen 6697
gen 6698
gen 6699
mp 783 5860 6700
intro 6701
+ 1277 17
* 883 6703
+ 112 6704
= 6705 1
* 1 2864
* 1 1944
* 112 112
* 17 6709
* 1 6710
+ 17 1944
+ 5 6712
+ 6711 6713
+ 6708 6714
+ 6707 6715
+ 64 6716
* 5 6703
+ 6718 112
* 6719 283
+ 6720 17
= 1 6721
= 6721 1
+ 6711 6712
+ 6708 6724
+ 6707 6725
+ 64 6726
+ 6727 5
* 5 17
* 5 3123
* 5 2755
* 127 127
* 112 6732
* 5 6733
+ 112 2755
+ 6734 6735
+ 6731 6736
+ 6730 6737
+ 6729 6738
+ 6739 17
= 6740 1
+ 6726 5
+ 64 6742
+ 6738 17
+ 6729 6744
+ 6729 1
= 6745 6746
= 6744 1
+ 6725 5
+ 6707 6749
+ 6737 17
+ 6730 6751
+ 6730 1
= 6752 6753
= 6751 1
+ 6724 5
+ 6708 6756
+ 6736 17
+ 6731 6758
+ 6731 1
= 6759 6760
= 6758 1
+ 6712 5
+ 6711 6763
+ 6735 17
+ 6734 6765
+ 6734 1
= 6766 6767
= 6765 1
+ 5 1944
+ 17 6770
+ 112 25
+ 17 113
= 6772 6773
all 6499
spec 34 17 1207
spec 6775 5 6776
spec 6774 1944 6777
+ 1944 5
+ 17 6779
+ 2755 17
+ 112 6781
= 6782 113
+ 2755 1
+ 1 2755
= 6784 6785
spec 15 1944 1207
spec 6786 5 6787
refl 6780
law 6789
subst 6783 6779 6770 6788 6790
+ 6735 1
+ 112 6784
= 6792 6793
+ 4365 1
= 6795 6497
all 6796
spec 23 17 1207
spec 6797 1944 6798
spec 6794 5 6799
subst 6769 6780 6771 6791 6800
subst 6769 6771 6713 6778 6801
refl 6764
law 6803
subst 6768 6763 6713 6802 6804
+ 6736 1
+ 6734 6792
= 6806 6807
* 285 285
* 127 6809
* 17 6810
+ 6811 5
+ 6812 1
+ 6811 8
= 6813 6814
all 6815
spec 23 6711 1207
spec 6816 6712 6817
spec 6808 5 6818
subst 6762 6764 6714 6805 6819
refl 6757
law 6821
subst 6761 6756 6714 6820 6822
+ 6737 1
+ 6731 6806
= 6824 6825
* 17 5913
+ 6827 5
+ 6828 1
+ 6827 8
= 6829 6830
all 6831
spec 23 6708 1207
spec 6832 6724 6833
spec 6826 5 6834
subst 6755 6757 6715 6823 6835
refl 6750
law 6837
subst 6754 6749 6715 6836 6838
+ 6738 1
+ 6730 6824
= 6840 6841
* 17 989
+ 6843 5
+ 6844 1
+ 6843 8
= 6845 6846
all 6847
spec 23 6707 1207
spec 6848 6725 6849
spec 6842 5 6850
subst 6748 6750 6716 6839 6851
refl 6743
law 6853
subst 6747 6742 6716 6852 6854
+ 6739 1
+ 6729 6840
= 6856 6857
+ 6779 1
+ 1944 8
= 6859 6860
all 6861
spec 23 64 1207
spec 6862 6726 6863
spec 6858 5 6864
subst 6741 6743 6717 6855 6865
= 6721 42
= 6720 1
+ 6708 17
+ 64 6869
* 6870 1959
+ 6731 112
+ 6729 6872
* 6873 6223
= 6874 1
+ 64 6707
+ 6876 6725
+ 6729 6730
+ 6878 1
+ 6729 6753
= 6879 6880
spec 6862 6707 6863
spec 6881 6725 6882
* 64 1959
* 6869 1959
+ 6884 6885
* 6729 6223
* 6872 6223
+ 6887 6888
= 6889 1
+ 6876 6885
+ 6878 6888
= 6892 6879
= 6888 1
+ 6708 6711
+ 6895 6712
+ 6731 6734
+ 6897 1
+ 6731 6767
= 6898 6899
spec 6832 6711 6833
spec 6900 6712 6901
* 6708 1959
* 17 1959
+ 6903 6904
* 6731 6223
* 112 6223
+ 6906 6907
= 6908 1
+ 6895 6904
+ 6897 6907
= 6911 6898
= 6907 1
+ 1326 1944
+ 1304 2755
= 6915 6785
refl 6914
law 6917
subst 6916 1326 17 1335 6918
* 112 216
+ 1304 606
= 6920 6921
* 127 8
+ 1375 1949
= 6923 6924
all 6925
spec 74 17 1207
spec 6926 51 6927
spec 6922 112 6928
subst 6913 6914 6712 6919 6929
refl 6910
law 6931
subst 6912 6904 6712 6930 6932
+ 1 6907
= 6908 6934
= 6906 1
* 6708 51
* 6708 112
+ 6937 6938
* 6731 51
* 6731 127
+ 6940 6941
= 6942 1
+ 6708 6938
+ 6731 6941
= 6945 6760
= 6941 1
* 1944 112
* 1 6948
* 2755 127
* 5 6950
= 6951 59
* 2755 1
* 112 1949
= 6953 6954
* 1375 1
* 127 59
= 6956 6957
all 6958
spec 86 17 1207
spec 6959 112 6960
spec 6955 112 6961
refl 6949
law 6963
subst 6952 6948 6710 6962 6964
* 6731 1
* 5 6953
= 6966 6967
spec 85 1944 6579
spec 6968 112 6969
subst 6947 6949 6711 6965 6970
refl 6944
law 6972
subst 6946 6938 6711 6971 6973
+ 1 6941
= 6942 6975
spec 53 6708 1207
refl 6939
law 6978
subst 6976 6937 6708 6977 6979
subst 6943 6944 6895 6974 6980
* 6731 216
+ 6940 6966
= 6982 6983
* 6827 8
* 6827 5
* 6827 1
+ 6986 6987
= 6985 6988
all 6989
spec 74 6708 1207
spec 6990 51 6991
spec 6984 112 6992
subst 6936 6939 6895 6981 6993
refl 6905
law 6995
subst 6935 6903 6895 6994 6996
subst 6909 6910 6896 6933 6997
* 6872 1
+ 6966 606
= 6999 7000
* 6828 1
+ 6987 59
= 7002 7003
all 7004
spec 80 6708 1207
spec 7005 17 7006
spec 7001 1959 7007
subst 6894 6905 6896 6998 7008
subst 6894 6896 6725 6902 7009
refl 6891
law 7011
subst 6893 6885 6725 7010 7012
+ 1 6888
= 6889 7014
= 6887 1
* 64 51
* 64 112
+ 7017 7018
* 6729 51
* 6729 127
+ 7020 7021
= 7022 1
+ 64 7018
+ 6729 7021
= 7025 6746
* 6729 1
* 5 70
= 7027 7028
spec 85 5 6579
spec 7029 112 7030
refl 7024
law 7032
subst 7026 7018 6707 7031 7033
+ 1 7021
= 7022 7035
spec 53 64 1207
refl 7019
law 7038
subst 7036 7017 64 7037 7039
subst 7023 7024 6876 7034 7040
* 6729 216
+ 7020 7027
= 7042 7043
* 1944 8
* 1944 5
* 1944 1
+ 7046 7047
= 7045 7048
all 7049
spec 74 64 1207
spec 7050 51 7051
spec 7044 112 7052
subst 7016 7019 6876 7041 7053
refl 6886
law 7055
subst 7015 6884 6876 7054 7056
subst 6890 6891 6877 7013 7057
* 6873 1
+ 7027 6999
= 7059 7060
* 6779 1
+ 7047 59
= 7062 7063
all 7064
spec 80 64 1207
spec 7065 6869 7066
spec 7061 1959 7067
subst 6875 6886 6877 7058 7068
subst 6875 6877 6727 6883 7069
* 6870 222
* 6873 283
= 7072 7059
= 283 1
spec 1963 51 1964
= 1 6253
= 6253 1
= 6261 193
add0 112
law 7079
refl 2008
law 7081
subst 7078 2007 112 7080 7082
addS 112 0
law 7084
subst 7077 2008 222 7083 7085
refl 2002
law 7087
subst 7076 2002 222 7086 7088
subst 7074 2002 1959 7075 7089
refl 7071
law 7091
subst 7073 222 1959 7090 7092
* 1 283
= 6720 7094
= 6719 1
+ 64 6708
+ 7097 17
+ 6729 6731
+ 7099 1
+ 6729 6760
= 7100 7101
spec 6862 6708 6863
spec 7102 17 7103
= 6719 1998
= 6718 1
* 1 6770
* 5 25
+ 6729 59
= 7108 7109
spec 73 5 2356
spec 7110 1944 7111
= 6718 59
= 6703 1
= 6703 42
refl 752
law 7116
subst 7115 662 1944 1952 7117
subst 7114 6779 6770 6788 7118
refl 755
law 7120
subst 7113 752 6770 7119 7121
subst 7106 7107 7097 7112 7122
refl 756
law 7124
subst 7105 755 7097 7123 7125
subst 7096 7098 6870 7104 7126
refl 757
law 7128
subst 7095 756 6870 7127 7129
subst 6868 7071 6871 7093 7130
subst 6868 6871 6727 7070 7131
refl 758
law 7133
subst 6867 757 6727 7132 7134
subst 6723 6728 6717 6866 7135
subst 6722 758 6717 7136 7134
+ 6711 6770
+ 6708 7138
+ 6707 7139
+ 64 7140
+ 17 7141
+ 17 2755
+ 6734 7143
+ 6731 7144
+ 6730 7145
+ 6729 7146
+ 112 7147
= 7148 1
+ 17 7140
+ 64 7150
+ 112 7146
+ 6729 7152
= 7153 6746
= 7152 1
+ 17 7139
+ 6707 7156
+ 112 7145
+ 6730 7158
= 7159 6753
= 7158 1
+ 17 7138
+ 6708 7162
+ 112 7144
+ 6731 7164
= 7165 6760
= 7164 1
+ 6711 6771
+ 112 7143
+ 6734 7169
= 7170 6767
refl 7168
law 7172
subst 7171 6771 6713 6778 7173
+ 112 6767
+ 6734 113
= 7175 7176
spec 6775 6711 6776
spec 7177 6770 7178
subst 7167 7168 6714 7174 7179
refl 7163
law 7181
subst 7166 7162 6714 7180 7182
+ 112 6760
+ 6731 113
= 7184 7185
spec 6775 6708 6776
spec 7186 7138 7187
subst 7161 7163 6715 7183 7188
refl 7157
law 7190
subst 7160 7156 6715 7189 7191
+ 112 6753
+ 6730 113
= 7193 7194
spec 6775 6707 6776
spec 7195 7139 7196
subst 7155 7157 6716 7192 7197
refl 7151
law 7199
subst 7154 7150 6716 7198 7200
+ 112 6746
+ 6729 113
= 7202 7203
spec 6775 64 6776
spec 7204 7140 7205
subst 7149 7151 6717 7201 7206
= 6705 113
= 6704 1
+ 1 497
+ 51 7210
* 7211 6770
+ 5 2029
+ 51 7213
* 7214 7143
= 7215 1
+ 6707 6895
+ 64 7217
+ 6770 7218
+ 6730 6897
+ 6729 7220
+ 7143 7221
= 7222 1
+ 6711 1944
+ 6708 7224
+ 6707 7225
+ 64 7226
+ 5 7227
+ 6734 2755
+ 6731 7229
+ 6730 7230
+ 6729 7231
+ 17 7232
= 7233 1
+ 5 7226
+ 64 7235
+ 17 7231
+ 6729 7237
= 7238 6746
= 7237 1
+ 5 7225
+ 6707 7241
+ 17 7230
+ 6730 7243
= 7244 6753
= 7243 1
+ 5 7224
+ 6708 7247
+ 17 7229
+ 6731 7249
= 7250 6760
+ 17 6767
+ 6734 25
= 7252 7253
spec 6332 6711 6333
spec 7254 1944 7255
refl 7248
law 7257
subst 7251 7247 7138 7256 7258
+ 17 6760
+ 6731 25
= 7260 7261
spec 6332 6708 6333
spec 7262 7224 7263
subst 7246 7248 7139 7259 7264
refl 7242
law 7266
subst 7245 7241 7139 7265 7267
+ 17 6753
+ 6730 25
= 7269 7270
spec 6332 6707 6333
spec 7271 7225 7272
subst 7240 7242 7140 7268 7273
refl 7236
law 7275
subst 7239 7235 7140 7274 7276
+ 17 6746
+ 6729 25
= 7278 7279
spec 6332 64 6333
spec 7280 7226 7281
subst 7234 7236 7141 7277 7282
+ 1944 7218
+ 5 7284
+ 2755 7221
+ 17 7286
= 7287 25
= 7286 1
+ 1944 7217
+ 64 7290
+ 2755 7220
+ 6729 7292
= 7293 6746
= 7292 1
+ 1944 6895
+ 6707 7296
+ 2755 6897
+ 6730 7298
= 7299 6753
= 7298 1
+ 1944 6711
+ 6708 7302
+ 2755 6734
+ 6731 7304
= 7305 6760
spec 6786 6711 6787
refl 7303
law 7308
subst 7306 7302 7224 7307 7309
+ 2755 6760
+ 6731 6784
= 7311 7312
+ 5913 8
+ 5913 1
+ 5 7315
= 7314 7316
all 7317
spec 34 1944 1207
spec 7318 6708 7319
spec 7313 6711 7320
subst 7301 7303 7225 7310 7321
refl 7297
law 7323
subst 7300 7296 7225 7322 7324
+ 2755 6753
+ 6730 6784
= 7326 7327
spec 7318 6707 7319
spec 7328 6895 7329
subst 7295 7297 7226 7325 7330
refl 7291
law 7332
subst 7294 7290 7226 7331 7333
+ 2755 6746
+ 6729 6784
= 7335 7336
spec 7318 64 7319
spec 7337 7217 7338
subst 7289 7291 7227 7334 7339
refl 7285
law 7341
subst 7288 7284 7227 7340 7342
+ 7143 1
+ 17 6784
= 7344 7345
spec 5988 1944 5989
spec 7346 7218 7347
subst 7223 7285 7228 7343 7348
subst 7223 7228 7141 7283 7349
* 51 6770
* 7210 6770
+ 7351 7352
* 51 7143
* 7213 7143
+ 7354 7355
= 7356 1
+ 6770 7352
+ 7143 7355
= 7359 7344
= 7355 1
+ 6707 6711
+ 7097 7362
+ 6730 6734
+ 7099 7364
= 7365 1
+ 6708 7362
+ 64 7367
+ 6731 7364
+ 6729 7369
= 7370 6746
+ 6731 6753
+ 6730 6760
= 7372 7373
+ 6827 1
+ 5 7375
= 6830 7376
all 7377
spec 34 6708 1207
spec 7378 6707 7379
spec 7374 6711 7380
refl 7368
law 7382
subst 7371 7367 7217 7381 7383
spec 7102 7362 7103
subst 7366 7368 7218 7384 7385
* 497 6770
+ 7107 7387
* 5 7143
* 2029 7143
+ 7389 7390
= 7391 1
+ 7097 7387
+ 7099 7390
= 7394 7100
= 7390 1
* 497 5
* 497 1944
+ 7397 7398
* 2029 17
* 2029 2755
+ 7400 7401
= 7402 1
+ 6707 7398
+ 6730 7401
= 7405 6753
= 7401 1
* 112 1944
* 1 7408
* 127 2755
* 5 7410
= 7411 59
= 7410 1
* 662 112
* 1277 127
= 7415 1819
refl 7414
law 7417
subst 7416 662 1944 1952 7418
= 1 7415
* 1277 1
* 127 606
= 7421 7422
all 6594
spec 86 112 1207
spec 7424 17 7425
spec 7423 112 7426
subst 7420 7414 7408 7427 7418
subst 7413 7414 6948 7419 7428
subst 7413 6948 6710 6962 7429
refl 7409
law 7431
subst 7412 7408 6710 7430 7432
* 2029 1
* 5 1949
= 7434 7435
spec 85 112 6579
spec 7436 1944 7437
subst 7407 7409 6711 7433 7438
refl 7404
law 7440
subst 7406 7398 6711 7439 7441
+ 1 7401
= 7402 7443
= 7400 1
* 1 148
* 5 146
= 7447 59
spec 1950 5 1951
refl 7446
law 7450
subst 7448 148 2864 7449 7451
spec 7436 5 7437
subst 7445 7446 6707 7452 7453
refl 7399
law 7455
subst 7444 7397 6707 7454 7456
subst 7403 7404 7362 7442 7457
* 2029 25
+ 7400 7434
= 7459 7460
* 2039 8
* 2039 5
* 2039 1
+ 7463 7464
= 7462 7465
all 7466
spec 74 497 1207
spec 7467 5 7468
spec 7461 1944 7469
subst 7396 7399 7362 7458 7470
refl 7393
law 7472
subst 7395 7387 7362 7471 7473
+ 1 7390
= 7391 7475
refl 7388
law 7477
subst 7476 7107 7097 7112 7478
subst 7392 7393 7363 7474 7479
* 7213 1
+ 59 7434
= 7481 7482
spec 79 497 6154
spec 7483 6770 7484
subst 7361 7388 7363 7480 7485
subst 7361 7363 7218 7386 7486
refl 7358
law 7488
subst 7360 7352 7218 7487 7489
+ 1 7355
= 7356 7491
= 7354 1
* 51 1944
+ 372 7494
* 51 2755
+ 1524 7496
= 7497 1
+ 5 7494
+ 17 7496
= 7500 25
spec 56 1944 1207
refl 7499
law 7503
subst 7501 7494 1944 7502 7504
+ 1 7496
= 7497 7506
refl 7495
law 7508
subst 7507 372 5 1554 7509
subst 7498 7499 6770 7505 7510
* 51 25
+ 1524 55
= 7512 7513
* 51 8
+ 372 55
= 7515 7516
all 7517
spec 74 51 1207
spec 7518 5 7519
spec 7514 1944 7520
subst 7493 7495 6770 7511 7521
refl 7353
law 7523
subst 7492 7351 6770 7522 7524
subst 7357 7358 7219 7490 7525
* 7214 1
+ 55 7481
= 7527 7528
spec 6244 7210 6245
spec 7529 6770 7530
subst 7216 7353 7219 7526 7531
subst 7216 7219 7141 7350 7532
* 7211 752
* 7214 6703
= 7535 7527
refl 7534
law 7537
subst 7536 752 6770 7119 7538
* 1 6703
= 6704 7540
= 883 1
+ 7210 51
+ 7213 51
= 7544 1
+ 51 497
+ 1 7546
+ 5 216
+ 51 8
= 7548 7549
spec 34 1 1207
spec 33 51 7551
spec 7550 497 7552
+ 497 51
+ 1 7554
+ 2029 51
+ 5 7556
= 7557 8
+ 1 2029
= 2030 7559
spec 15 497 1207
spec 7560 51 7561
refl 7555
law 7563
subst 7558 7554 7546 7562 7564
+ 7213 1
+ 5 2030
= 7566 7567
spec 22 497 6031
spec 7568 51 7569
subst 7545 7555 7547 7565 7570
subst 7545 7547 7211 7553 7571
s 7210
= 1 7544
+ 7210 0
s 7575
+ 7213 0
s 7577
= 7578 193
add0 7210
law 7580
refl 7576
law 7582
subst 7579 7575 7210 7581 7583
addS 7210 0
law 7585
subst 7545 7576 7573 7584 7586
refl 7543
law 7588
subst 7574 7543 7573 7587 7589
= 883 193
= 291 1
* 1959 1
* 6223 5
= 7594 1
+ 55 606
+ 372 1375
= 7597 1
+ 1 606
+ 5 1375
= 7600 8
spec 1950 1 1951
refl 7599
law 7603
subst 7601 606 497 7602 7604
+ 1 1375
= 7597 7606
refl 7596
law 7608
subst 7607 55 1 2754 7609
subst 7598 7599 7210 7605 7610
* 6223 1
+ 55 1949
= 7612 7613
spec 6244 112 6245
spec 7614 1 7615
subst 7595 7596 7210 7611 7616
= 291 64
refl 227
law 7619
subst 7618 222 1959 7090 7620
subst 7592 7593 7210 7617 7621
refl 751
law 7623
subst 7591 227 7210 7622 7624
subst 7542 7573 7543 7590 7625
subst 7542 7543 7211 7572 7626
refl 753
law 7628
subst 7541 751 7211 7627 7629
subst 7209 7534 7212 7539 7630
subst 7209 7212 7141 7533 7631
refl 754
law 7633
subst 7208 753 7141 7632 7634
subst 6706 7142 6717 7207 7635
subst 6706 6717 758 7137 7636
gen 7637
gen 7638
gen 7639
gen 7640
mp 763 6702 7641
intro 7642
imp 732 5459
all 7644
imp 7645 89
all 7646
imp 7647 89
imp 204 7648
all 7649
spec 7649 1 1207
mp 92 7651 2427
intro 7652
imp 226 5459
all 7654
imp 7655 89
all 7656
imp 7657 89
imp 279 7658
imp 7649 7659
all 7660
= 7 0
imp 7662 89
all 7663
imp 7664 89
imp 7665 741
all 7666
imp 7667 89
all 7668
imp 7669 89
imp 97 7670
ind 7649
* 6 112
s 7673
* 7674 1
* 242 0
s 7676
= 7675 7677
imp 7678 89
all 7679
imp 7680 89
imp 7665 7681
all 7682
spec 7668 0 1207
spec 181 1 1207
imp 97 186
imp 512 7686
= 417 17
imp 7688 89
all 7689
imp 7690 89
imp 108 2959
imp 7691 7692
all 7693
spec 125 193 1207
spec 7694 0 7695
spec 7687 1 7696
mp 7665 7697 1207
mp 97 7698 1732
mp 180 7685 7699
intro 7700
dne 7701
intro 7702
gen 7703
mp 7683 7684 7704
intro 7705
intro 7706
mp 7671 7672 7707
spec 5393 5 5394
mp 102 7709 5396
mp 279 7710 1207
mp 204 1207 7711
= 7 283
imp 7713 89
all 7714
imp 7715 89
* 4870 17
s 7717
= 5469 7718
imp 7719 89
all 7720
imp 7721 89
imp 7716 7722
all 7723
imp 7724 89
all 7725
imp 7726 89
* 693 5
= 7728 5653
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
* 807 5
= 7735 5665
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 5450 7742
imp 1374 7743
imp 4868 7744
imp 1595 7745
imp 4447 4918
imp 597 7747
all 7748
* 902 5
s 5691
= 7750 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 279 7758
imp 4999 7759
imp 7749 7760
imp 4914 7761
all 7762
= 216 393
imp 7764 89
all 7765
imp 7766 89
= 59 450
imp 7768 89
all 7769
imp 7770 89
imp 677 7771
imp 597 7772
all 7773
* 934 5
* 4142 1
s 7776
= 7775 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 279 7784
imp 688 7785
imp 7774 7786
imp 7767 7787
all 7788
all 7789
spec 709 112 1207
spec 7790 17 7791
spec 7763 17 7792
spec 7746 5 7793
mp 673 7794 1207
mp 684 7795 1207
mp 1370 7796 1415
mp 956 7797 1207
= 7 286
imp 7799 89
all 7800
imp 7801 89
* 5796 17
s 7803
= 5828 7804
imp 7805 89
all 7806
imp 7807 89
imp 7802 7808
all 7809
imp 7810 89
all 7811
imp 7812 89
= 7 388
imp 7814 89
all 7815
imp 7816 89
* 5143 1
* 5174 17
s 7819
= 7818 7820
imp 7821 89
all 7822
imp 7823 89
imp 7817 7824
all 7825
imp 7826 89
all 7827
imp 7828 89
* 127 7804
+ 7830 17
* 5796 7831
s 7832
= 5828 7833
imp 7834 89
all 7835
imp 7836 89
imp 7802 7837
all 7838
* 17 5653
+ 7840 1
spec 7827 7841 1207
* 934 1
= 7843 5
imp 7844 89
all 7845
imp 7846 89
s 5905
* 5523 7848
* 112 7848
+ 7850 5
* 4870 7851
s 7852
= 1 7833
* 5796 1
s 7855
* 127 7856
+ 7857 1
* 5796 7858
s 7859
* 5798 7856
= 7860 7861
* 5174 1
s 7863
* 5 7864
+ 7865 1
* 5174 7866
s 7867
* 5174 5
s 7869
* 7870 7864
= 7868 7871
all 7872
spec 720 4870 1207
spec 7873 112 7874
spec 7862 5 7875
refl 7853
law 7877
subst 7854 7853 7849 7876 7878
imp 1223 89
* 5798 7804
= 5828 7881
imp 7882 89
all 7883
imp 7884 89
* 5174 285
s 7886
= 7843 7887
imp 7888 89
all 7889
imp 7890 89
* 7887 5
= 7843 7892
imp 7893 89
all 7894
imp 7895 89
imp 7891 7896
= 5748 17
imp 7898 89
all 7899
imp 7900 89
= 5748 69
imp 7902 89
all 7903
imp 7904 89
imp 7901 7905
all 7906
* 193 387
s 7908
spec 617 7909 1207
spec 7907 5523 7910
spec 7897 7848 7911
= 7 285
imp 7913 89
all 7914
imp 7915 89
= 7818 7887
imp 7917 89
all 7918
imp 7919 89
imp 5825 7920
spec 7921 1 1207
spec 210 1 1207
spec 209 127 7923
spec 620 1 1207
spec 619 127 7925
mp 7802 7926 1207
mp 4289 7924 7927
mp 7880 7928 1207
mp 7916 7922 7929
mp 5832 7912 7930
mp 7885 1207 7931
intro 7932
* 5174 112
s 7934
* 7887 7935
= 7818 7936
imp 7937 89
all 7938
imp 7939 89
subst 1183 1 127 1207 1738
* 388 450
s 7942
* 7943 1
= 7944 5
imp 7945 89
all 7946
imp 7947 89
* 7848 5523
= 1 7881
* 5798 1
* 1 5798
= 7951 7952
spec 66 5523 1207
spec 7953 7848 7954
refl 7849
law 7956
subst 7950 7849 7949 7955 7957
* 4112 1
= 7959 7804
imp 7960 89
all 7961
imp 7962 89
= 7944 7935
imp 7964 89
all 7965
imp 7966 89
* 7935 5
= 7944 7968
imp 7969 89
all 7970
imp 7971 89
imp 7967 7972
* 1749 939
s 7974
* 7975 1
= 7976 17
imp 7977 89
all 7978
imp 7979 89
= 7976 69
imp 7981 89
all 7982
imp 7983 89
imp 7980 7984
all 7985
spec 617 4083 1207
spec 7986 7848 7987
spec 7973 5523 7988
* 4083 17
= 7990 7848
spec 7961 17 1207
mp 7991 7992 1207
intro 7993
mp 7963 7989 7994
subst 7948 7949 7849 7958 7995
subst 7940 127 1 7941 7996
mp 7885 1207 7997
intro 7998
mp 7880 7933 7999
intro 8000
dne 8001
subst 7847 7849 7853 7879 8002
intro 8003
gen 8004
mp 7839 7842 8005
intro 8006
mp 7829 1207 8007
intro 8008
gen 8009
mp 7731 1207 8010
intro 8011
dne 8012
mp 7813 1207 8013
intro 8014
gen 8015
mp 7734 7798 8016
intro 8017
dne 8018
mp 7727 1207 8019
intro 8020
gen 8021
mp 7647 7712 8022
intro 8023
dne 8024
intro 8025
intro 8026
gen 8027
mp 7661 7708 8028
mp 7650 7653 8029
intro 8030
intro 8031
gen 8032
gen 8033
mp 750 7643 8034
intro 8035
s 148
* 17 8037
+ 8038 5
* 112 8039
s 8040
= 8041 1
* 17 17
* 5 8043
* 1 8044
* 1 17
+ 8046 6729
+ 8045 8047
+ 51 8048
s 662
* 8050 8037
= 1 8051
= 8051 1
+ 51 6729
+ 51 8046
* 8054 8055
+ 51 1944
+ 51 2864
* 8057 8058
= 8059 1
+ 8045 6729
+ 8055 8061
* 5 6710
+ 8063 1944
+ 8058 8064
= 8065 1
+ 8046 8061
+ 51 8067
+ 2864 8064
+ 51 8069
= 8070 216
+ 8063 1
+ 2864 8072
+ 2864 1
+ 8063 8074
= 8073 8075
+ 3123 8
+ 3123 1
+ 5 8078
= 8077 8079
all 8080
spec 34 8046 1207
spec 8081 8045 8082
spec 8076 6729 8083
refl 8068
law 8085
subst 8071 8067 8048 8084 8086
+ 8058 1
+ 51 8074
= 8088 8089
+ 2706 1
= 8091 7549
all 8092
spec 23 51 1207
spec 8093 8046 8094
spec 8090 8061 8095
subst 8066 8068 8049 8087 8096
* 51 8055
* 6729 8055
+ 8098 8099
* 51 8058
* 1944 8058
+ 8101 8102
= 8103 1
+ 8055 8099
+ 8058 8102
= 8106 8088
= 8102 1
+ 6729 8045
+ 1944 1
+ 1 1944
= 8110 8111
spec 15 6729 1207
spec 8112 8045 8113
* 6729 8046
+ 7020 8115
* 1944 51
* 1944 2864
+ 8117 8118
= 8119 1
+ 6729 8115
+ 1944 8118
= 8122 8110
= 8118 1
* 1 8043
* 5 8125
* 5 6709
* 17 8127
= 8128 1
* 64 8043
spec 7029 8043 7030
* 59 8043
* 69 6709
* 1 6709
= 8133 8134
= 70 8046
spec 66 5 1207
spec 8136 1 8137
refl 8132
law 8139
subst 8135 59 64 8138 8140
= 1 8133
* 148 1
* 112 59
= 8143 8144
all 8145
spec 86 5 1207
spec 8146 1 8147
spec 84 8043 8148
subst 8142 8132 8126 8149 8140
subst 8129 8132 8130 8141 8150
subst 8129 8130 8045 8131 8151
* 17 8046
* 5 8153
* 112 2864
* 17 8155
= 8156 70
= 8155 1
* 8046 17
* 2864 1
* 5 606
= 8160 8161
spec 85 17 6579
spec 8162 17 8163
* 70 17
* 148 112
= 8166 497
= 606 497
spec 66 17 1207
spec 8168 1 8169
refl 8165
law 8171
subst 8167 70 8046 8170 8172
= 1 8166
spec 6959 1 6960
spec 8145 17 8175
subst 8174 8165 8153 8176 8172
subst 8158 8165 8159 8173 8177
subst 8158 8159 8125 8164 8178
refl 8154
law 8180
subst 8157 8153 8125 8179 8181
* 17 606
= 7047 8183
spec 8146 17 8147
spec 8184 8046 8185
subst 8124 8154 8126 8182 8186
subst 8124 8126 8045 8152 8187
refl 8121
law 8189
subst 8123 8115 8045 8188 8190
+ 1 8118
= 8119 8192
spec 53 6729 1207
refl 8116
law 8195
subst 8193 7020 6729 8194 8196
subst 8120 8121 8109 8191 8197
* 1944 216
+ 8117 7047
= 8199 8200
* 2755 8
* 2755 5
+ 8203 6953
= 8202 8204
all 8205
spec 74 6729 1207
spec 8206 51 8207
spec 8201 8046 8208
subst 8108 8116 8109 8198 8209
subst 8108 8109 8061 8114 8210
refl 8105
law 8212
subst 8107 8099 8061 8211 8213
+ 1 8102
= 8103 8215
= 8101 1
* 51 8046
+ 2834 8218
* 51 2864
+ 2834 8220
= 8221 1
+ 51 8218
+ 51 8220
= 8224 216
spec 56 8046 1207
refl 8223
law 8227
subst 8225 8218 8046 8226 8228
+ 1 8220
= 8221 8230
refl 8219
law 8232
subst 8231 2834 51 2900 8233
subst 8222 8223 8055 8229 8234
* 51 216
+ 2834 55
= 8236 8237
spec 7518 51 7519
spec 8238 8046 8239
subst 8217 8219 8055 8235 8240
refl 8100
law 8242
subst 8216 8098 8055 8241 8243
subst 8104 8105 8062 8214 8244
* 8057 1
+ 55 7047
= 8246 8247
spec 6244 6729 6245
spec 8248 8055 8249
subst 8060 8100 8062 8245 8250
subst 8060 8062 8049 8097 8251
* 8054 711
* 8057 8037
= 8254 8246
= 8037 1
+ 8046 51
+ 1 2864
= 8074 8258
spec 15 8046 1207
spec 8259 51 8260
s 8046
+ 2864 51
= 1 8263
= 8263 1
+ 8046 0
s 8266
+ 2864 0
s 8268
= 8269 193
add0 8046
law 8271
refl 8267
law 8273
subst 8270 8266 8046 8272 8274
addS 8046 0
law 8276
subst 8265 8267 8262 8275 8277
refl 8257
law 8279
subst 8264 8257 8262 8278 8280
= 8037 193
refl 711
law 8283
subst 8282 70 8046 8170 8284
subst 8256 8262 8257 8281 8285
subst 8256 8257 8055 8261 8286
refl 8253
law 8288
subst 8255 711 8055 8287 8289
* 1 8037
= 8051 8291
= 8050 1
+ 6729 51
spec 8112 51 8113
s 6729
+ 1944 51
= 1 8297
= 8297 1
+ 6729 0
s 8300
+ 1944 0
s 8302
= 8303 193
add0 6729
law 8305
refl 8301
law 8307
subst 8304 8300 6729 8306 8308
addS 6729 0
law 8310
subst 8299 8301 8296 8309 8311
refl 8294
law 8313
subst 8298 8294 8296 8312 8314
= 8050 193
spec 8168 5 8169
refl 716
law 8318
subst 8316 69 6729 8317 8319
subst 8293 8296 8294 8315 8320
subst 8293 8294 8054 8295 8321
refl 717
law 8323
subst 8292 716 8054 8322 8324
subst 8053 8253 8056 8290 8325
subst 8053 8056 8049 8252 8326
subst 8052 717 8049 8327 8324
+ 8048 51
+ 2864 1944
+ 8063 8330
+ 8331 51
= 8332 1
+ 51 8047
+ 8045 8334
+ 8063 216
+ 51 8072
= 8336 8337
* 17 6733
+ 8339 8
+ 8339 1
+ 5 8341
= 8340 8342
all 8343
spec 34 8045 1207
spec 8344 51 8345
spec 8338 8047 8346
+ 8047 51
+ 8045 8348
+ 8330 51
+ 8063 8350
= 8351 8072
= 8350 1
+ 8046 8054
+ 2864 216
= 8355 8089
spec 8081 51 8082
spec 8356 6729 8357
+ 8046 8294
+ 2864 8297
= 8360 8074
refl 8359
law 8362
subst 8361 8294 8054 8295 8363
+ 8330 1
+ 2864 8110
= 8365 8366
+ 3123 5
+ 8368 1
= 8369 8077
all 8370
spec 23 8046 1207
spec 8371 6729 8372
spec 8367 51 8373
subst 8353 8359 8354 8364 8374
subst 8353 8354 8334 8358 8375
refl 8349
law 8377
subst 8352 8348 8334 8376 8378
+ 8331 1
+ 8063 8365
= 8380 8381
+ 8339 5
+ 8383 1
= 8384 8340
all 8385
spec 23 8045 1207
spec 8386 8047 8387
spec 8382 51 8388
subst 8333 8349 8335 8379 8389
subst 8333 8335 8049 8347 8390
s 8048
= 1 8332
+ 8048 0
s 8394
+ 8331 0
s 8396
= 8397 193
add0 8048
law 8399
refl 8395
law 8401
subst 8398 8394 8048 8400 8402
addS 8048 0
law 8404
subst 8333 8395 8392 8403 8405
refl 8329
law 8407
subst 8393 8329 8392 8406 8408
= 8041 193
= 8040 1
* 1 6729
+ 8412 5
+ 1 8413
* 17 8414
* 5 1944
+ 8416 17
+ 5 8417
* 112 8418
= 8419 1
* 17 8413
+ 70 8421
* 112 8417
+ 148 8423
= 8424 1
+ 8046 8421
+ 2864 8423
= 8427 8074
= 8423 1
* 17 8412
+ 8430 69
* 112 8416
+ 8432 662
= 8433 1
+ 8045 69
+ 8063 662
= 8436 8072
refl 8435
law 8438
subst 8437 69 6729 8317 8439
+ 1 662
= 8433 8441
= 8432 1
* 17 6729
* 1 8444
* 5 7408
= 8446 59
= 7408 1
* 6729 17
spec 8184 17 8185
* 69 17
= 7414 497
refl 8451
law 8453
subst 8452 69 6729 8317 8454
= 1 7414
* 662 1
* 112 70
= 8457 8458
spec 6959 5 6960
spec 8459 17 8460
subst 8456 8451 8444 8461 8454
subst 8448 8451 8449 8455 8462
subst 8448 8449 8044 8450 8463
refl 8445
law 8465
subst 8447 8444 8044 8464 8466
* 8046 6729
spec 8162 6729 8163
* 70 6729
* 148 1944
= 8471 6708
refl 8470
law 8473
subst 8472 70 8046 8170 8474
= 1 8471
spec 8145 6729 8175
subst 8476 8470 8430 8477 8474
subst 8443 8470 8468 8475 8478
subst 8443 8468 8445 8469 8479
subst 8443 8445 8045 8467 8480
refl 8431
law 8482
subst 8442 8430 8045 8481 8483
subst 8434 8435 8061 8440 8484
+ 8416 1
* 112 8486
+ 8432 606
= 8487 8488
spec 6926 8412 6927
spec 8489 5 8490
subst 8429 8431 8061 8485 8491
refl 8426
law 8493
subst 8428 8421 8061 8492 8494
+ 1 8423
= 8424 8496
refl 8422
law 8498
subst 8497 70 8046 8170 8499
subst 8425 8426 8067 8495 8500
spec 6926 1 6927
spec 6096 8413 8502
subst 8420 8422 8067 8501 8503
subst 8420 8067 8048 8084 8504
= 8040 606
= 8039 1
+ 8413 1
+ 8417 5
= 8509 1
+ 8412 13
+ 8416 8
+ 5 8486
= 8512 8513
* 17 2755
+ 8515 8
+ 8515 1
+ 5 8517
= 8516 8518
all 8519
spec 34 8412 1207
spec 8520 1 8521
spec 8514 5 8522
+ 8412 8
+ 8416 18
= 8525 8486
refl 8524
law 8527
subst 8526 8 13 6290 8528
+ 8417 1
+ 8416 25
= 8530 8531
+ 8515 5
+ 8533 1
= 8534 8516
all 8535
spec 23 8412 1207
spec 8536 5 8537
spec 8532 1 8538
subst 8510 8524 8511 8529 8539
subst 8510 8511 8414 8523 8540
= 8039 13
= 8038 1
* 5 8055
* 17 8058
= 8545 1
+ 5 8412
spec 2712 8412 2713
* 5 8046
+ 2337 8549
* 17 2864
+ 1326 8551
= 8552 1
+ 5 8549
+ 17 8551
= 8555 25
= 8551 1
* 64 17
spec 7029 17 7030
* 59 17
* 69 112
= 8561 497
refl 8560
law 8563
subst 8562 59 64 8138 8564
= 1 8561
spec 84 17 8148
subst 8566 8560 8549 8567 8564
subst 8557 8560 8558 8565 8568
subst 8557 8558 8412 8559 8569
refl 8554
law 8571
subst 8556 8549 8412 8570 8572
+ 1 8551
= 8552 8574
refl 8550
law 8576
subst 8575 2337 5 6106 8577
subst 8553 8554 8547 8573 8578
spec 6113 8046 6114
subst 8546 8550 8547 8579 8580
subst 8546 8547 8413 8548 8581
= 8038 70
refl 712
law 8584
subst 8583 711 8055 8287 8585
subst 8543 8544 8413 8582 8586
refl 713
law 8588
subst 8542 712 8413 8587 8589
subst 8507 8508 8414 8541 8590
refl 714
law 8592
subst 8506 713 8414 8591 8593
subst 8411 8415 8048 8505 8594
refl 715
law 8596
subst 8410 714 8048 8595 8597
subst 8042 8392 8329 8409 8598
subst 8042 8329 8049 8391 8599
subst 8042 8049 717 8328 8600
gen 8601
gen 8602
gen 8603
mp 721 8036 8604
intro 8605
* 3417 5
* 4083 1
s 8608
= 8607 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
= 58 285
imp 8617 89
all 8618
spec 4867 193 1207
spec 220 1 1207
mp 220 8620 8621
= 113 127
imp 8623 89
all 8624
imp 8625 89
imp 853 186
imp 4750 8627
spec 7694 17 7695
spec 8628 112 8629
+ 193 5
= 8631 17
spec 730 5 1207
+ 6 17
= 8634 1
+ 51 13
+ 168 5
= 1 8637
= 8637 1
+ 1957 5
= 8640 1
+ 51 18
= 8642 216
refl 7549
law 8644
subst 8643 8 13 6290 8645
+ 1957 1
+ 51 25
= 8647 8648
spec 8093 5 8094
spec 8649 1 8650
subst 8641 7549 8636 8646 8651
= 8637 13
refl 7
law 8654
subst 8653 6 2706 2731 8655
subst 8639 8091 8636 8652 8656
subst 8638 7 8636 8657 8655
+ 216 5
spec 8093 1 8094
spec 8092 5 8660
= 8634 42
= 6 1
spec 15 1 1207
spec 14 51 8664
= 1 2711
= 2711 1
s 2909
= 2718 193
add0 1
law 8670
refl 8668
law 8672
subst 8669 2909 1 8671 8673
addS 1 0
law 8675
subst 8667 8668 193 8674 8676
refl 2927
law 8678
subst 8666 2927 193 8677 8679
subst 8663 2927 216 8665 8680
refl 8631
law 8682
subst 8662 193 216 8681 8683
subst 8635 8659 8636 8661 8684
subst 8635 8636 7 8658 8685
subst 8635 7 17 1207 8686
mp 8632 8633 8687
intro 8688
mp 732 8630 8689
mp 8626 8690 1207
mp 5450 8622 8691
* 5021 5
s 7959
= 8693 8694
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
* 3417 1
* 3416 3416
* 3416 8703
s 8704
= 8702 8705
imp 8706 89
all 8707
= 216 3416
imp 8709 89
all 8710
imp 8711 89
spec 660 689 1207
= 216 291
imp 8714 89
all 8715
imp 8716 89
imp 597 8717
imp 5610 8718
spec 604 168 1207
spec 8719 285 8720
mp 5606 8721 5631
mp 4914 8722 1207
mp 8712 8713 8723
* 286 450
s 8725
* 8726 5
s 7944
= 8727 8728
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
* 283 17
* 283 5020
* 8736 8737
+ 8738 5
* 5021 8739
= 8740 8694
imp 8741 89
all 8742
imp 8743 89
* 222 3416
* 1124 8745
+ 8746 1
spec 8733 8747 1207
* 3417 8747
* 4083 8746
s 8750
= 8749 8751
spec 8742 8746 1207
= 8740 1
* 3417 8746
+ 8755 8702
* 5021 8738
+ 8757 8693
= 8758 1
+ 8755 8705
* 5020 5020
* 5020 8761
s 8762
+ 8757 8763
= 8764 1
* 806 8746
s 8766
+ 8755 8767
* 3996 8738
s 8769
+ 8757 8770
= 8771 1
+ 3417 806
* 8773 8746
s 8774
+ 5021 3996
* 8776 8738
s 8777
* 1 8738
s 8779
= 8778 8780
= 1 4112
= 4112 1
+ 222 168
* 8784 387
s 8785
+ 283 222
* 8787 393
s 8788
= 8789 1
+ 3416 806
s 8791
= 1 8776
+ 5021 1
+ 5020 1
s 8795
= 8794 8796
spec 11 3416 1207
spec 8797 806 8798
refl 8773
law 8800
subst 8793 8773 8792 8799 8801
= 8789 193
* 8787 1
+ 294 227
= 8804 8805
+ 286 5
* 8807 1
* 286 1
+ 8809 59
= 8808 8810
all 8811
spec 80 222 1207
spec 8812 168 8813
spec 8806 387 8814
refl 8786
law 8816
subst 8803 8785 8791 8815 8817
subst 8790 8792 8773 8802 8818
* 1 393
s 8820
= 4112 8821
+ 222 17
s 8823
= 1 8787
addS 222 17
law 8826
refl 8784
law 8828
subst 8825 8784 8824 8827 8829
= 286 193
+ 283 112
= 1 8832
refl 8823
law 8834
subst 8833 8823 127 1207 8835
refl 283
law 8837
subst 8831 127 8823 8836 8838
subst 6252 8824 8784 8830 8839
refl 4083
law 8841
subst 8822 283 8784 8840 8842
subst 8783 8786 8773 8819 8843
subst 8782 4083 8773 8844 8842
refl 8775
law 8846
subst 8781 8773 4083 8845 8847
+ 8755 8766
s 8849
+ 8757 8769
s 8851
= 8852 193
= 1 8777
* 8776 1
* 5021 1
* 3996 1
+ 8856 8857
= 8855 8858
+ 8726 5
* 8860 1
* 8726 1
+ 8862 59
= 8861 8863
all 8864
spec 80 3417 1207
spec 8865 806 8866
spec 8859 8746 8867
refl 8774
law 8869
subst 8854 8774 8849 8868 8870
refl 8850
law 8872
subst 8853 8849 8774 8871 8873
addS 8755 8766
law 8875
subst 8772 8850 8775 8874 8876
subst 8772 8775 8751 8848 8877
+ 8757 193
= 8764 8879
= 1 8769
= 8769 1
* 168 1124
* 387 8745
* 8883 8884
* 393 8737
* 1 8886
= 8887 8762
* 222 8736
= 1 8889
= 8889 1
* 168 5
* 222 8892
* 222 17
* 283 8894
= 8895 294
refl 8893
law 8897
subst 8896 8892 387 1207 8898
+ 8416 2864
+ 6729 8900
+ 5 8901
= 1 8895
= 8895 1
+ 5 6729
* 1959 8905
* 6223 6712
= 8907 1
+ 8905 8900
+ 6712 1
+ 17 8110
= 8910 8911
spec 5988 6729 5989
spec 8912 8900 8913
* 51 8905
* 112 8905
+ 8915 8916
* 51 6712
* 127 6712
+ 8918 8919
= 8920 1
+ 8905 8916
+ 6712 8919
= 8923 8910
= 8919 1
+ 2864 8416
+ 1 3123
= 8078 8927
spec 15 2864 1207
spec 8928 8416 8929
* 112 6729
+ 148 8931
* 127 1944
+ 146 8933
= 8934 1
+ 2864 8931
+ 3123 8933
= 8937 8078
= 8933 1
* 5 662
* 17 1277
= 8941 70
refl 8940
law 8943
subst 8942 662 1944 1952 8944
* 2864 17
* 3123 1
* 17 1949
= 8947 8948
spec 8146 112 8147
spec 8949 17 8950
* 148 17
* 146 112
= 8953 497
refl 8952
law 8955
subst 8954 148 2864 7449 8956
= 1 8953
* 146 1
* 127 70
= 8959 8960
spec 7424 5 7425
spec 8961 17 8962
subst 8958 8952 8931 8963 8956
subst 8939 8952 8946 8957 8964
subst 8939 8946 8940 8951 8965
subst 8939 8940 8416 8945 8966
refl 8936
law 8968
subst 8938 8931 8416 8967 8969
+ 1 8933
= 8934 8971
refl 8932
law 8973
subst 8972 148 2864 7449 8974
subst 8935 8936 8926 8970 8975
* 127 25
+ 146 1949
= 8977 8978
spec 1989 5 1990
spec 8979 6729 8980
subst 8925 8932 8926 8976 8981
subst 8925 8926 8900 8930 8982
refl 8922
law 8984
subst 8924 8916 8900 8983 8985
+ 1 8919
= 8920 8987
= 8918 1
* 51 6729
+ 372 8990
+ 1524 7494
= 8992 1
+ 5 8990
+ 17 7494
= 8995 25
spec 56 6729 1207
refl 8994
law 8998
subst 8996 8990 6729 8997 8999
+ 1 7494
= 8992 9001
refl 8991
law 9003
subst 9002 372 5 1554 9004
subst 8993 8994 8905 9000 9005
spec 7514 6729 7520
subst 8989 8991 8905 9006 9007
refl 8917
law 9009
subst 8988 8915 8905 9008 9010
subst 8921 8922 8909 8986 9011
spec 7614 8905 7615
subst 8908 8917 8909 9012 9013
subst 8908 8909 8902 8914 9014
* 1959 8892
* 6223 8894
= 9017 7612
= 8894 1
* 1957 5
* 1959 17
= 9021 1
+ 372 69
+ 1524 662
= 9024 1
+ 5 69
+ 17 662
= 9027 25
refl 9026
law 9029
subst 9028 69 6729 8317 9030
= 9024 8441
refl 9023
law 9033
subst 9032 372 5 1554 9034
subst 9025 9026 8905 9031 9035
= 7593 7596
spec 6244 17 6245
spec 9037 5 9038
subst 9022 9023 8905 9036 9039
= 8894 8046
refl 8892
law 9042
subst 9041 168 1957 2021 9043
subst 9019 9020 8905 9040 9044
refl 9016
law 9046
subst 9018 8892 8905 9045 9047
* 1 8894
= 8895 9049
subst 9050 222 1959 7090 8898
subst 8904 9016 8906 9048 9051
subst 8904 8906 8902 9015 9052
subst 8903 8893 8902 9053 8898
+ 5 2864
* 1957 9055
+ 17 3123
* 1959 9057
= 9058 1
+ 6729 8416
+ 9055 9060
+ 1944 8515
+ 9057 9062
= 9063 1
+ 2864 9060
+ 5 9065
+ 3123 9062
+ 17 9067
= 9068 25
= 9067 1
+ 6729 8926
+ 3123 8515
+ 1944 9072
= 9073 8110
refl 9071
law 9075
subst 9074 8926 8900 8930 9076
+ 3123 8110
+ 1944 8078
= 9078 9079
+ 989 8
+ 989 1
+ 5 9082
= 9081 9083
all 9084
spec 34 2864 1207
spec 9085 6729 9086
spec 9080 8416 9087
subst 9070 9071 8901 9077 9088
refl 9066
law 9090
subst 9069 9065 8901 9089 9091
+ 9057 1
+ 17 8078
= 9093 9094
spec 5988 2864 5989
spec 9095 9060 9096
subst 9064 9066 8902 9092 9097
* 51 9055
* 17 9055
+ 9099 9100
* 51 9057
* 112 9057
+ 9102 9103
= 9104 1
+ 9055 9100
+ 9057 9103
= 9107 9093
= 9103 1
+ 69 8551
* 112 3123
+ 662 9111
= 9112 1
+ 6729 8551
+ 1944 9111
= 9115 8110
= 9111 1
* 6729 112
spec 8184 112 8185
* 662 127
= 9120 1819
refl 8561
law 9122
subst 9121 69 6729 8317 9123
= 1 9120
spec 8459 112 8460
subst 9125 8561 8551 9126 9123
subst 9117 8561 9118 9124 9127
subst 9117 9118 8416 9119 9128
refl 9114
law 9130
subst 9116 8551 8416 9129 9131
+ 1 9111
= 9112 9133
refl 9110
law 9135
subst 9134 69 6729 8317 9136
subst 9113 9114 9060 9132 9137
* 112 25
+ 662 606
= 9139 9140
spec 6926 5 6927
spec 9141 2864 9142
subst 9109 9110 9060 9138 9143
refl 9106
law 9145
subst 9108 9100 9060 9144 9146
+ 1 9103
= 9104 9148
= 9102 1
+ 372 8220
* 51 3123
+ 1524 9152
= 9153 1
+ 5 8220
+ 17 9152
= 9156 25
spec 56 2864 1207
refl 9155
law 9159
subst 9157 8220 2864 9158 9160
+ 1 9152
= 9153 9162
refl 9151
law 9164
subst 9163 372 5 1554 9165
subst 9154 9155 9055 9161 9166
spec 7514 2864 7520
subst 9150 9151 9055 9167 9168
refl 9101
law 9170
subst 9149 9099 9055 9169 9171
subst 9105 9106 9061 9147 9172
spec 9037 9055 9038
subst 9059 9101 9061 9173 9174
subst 9059 9061 8902 9098 9175
* 1957 1124
* 1959 8736
= 9178 7593
= 8736 1
* 1959 5
* 6223 17
= 9182 1
+ 372 148
+ 1524 146
= 9185 1
+ 5 148
+ 17 146
= 9188 25
refl 9187
law 9190
subst 9189 148 2864 7449 9191
+ 1 146
= 9185 9193
refl 9184
law 9195
subst 9194 372 5 1554 9196
subst 9186 9187 9055 9192 9197
spec 7614 5 7615
subst 9183 9184 9055 9198 9199
= 8736 8046
refl 1124
law 9202
subst 9201 222 1959 7090 9203
subst 9180 9181 9055 9200 9204
refl 9177
law 9206
subst 9179 1124 9055 9205 9207
* 1 8736
= 8889 9209
refl 8883
law 9211
subst 9210 168 1957 2021 9212
subst 8891 9177 9056 9208 9213
subst 8891 9056 8902 9176 9214
subst 8891 8902 8893 9054 9215
subst 8891 8893 3416 8899 9216
subst 8890 8883 3416 9217 9212
* 5020 1
= 9219 8762
= 1 8886
= 8886 1
* 387 222
* 9223 3416
* 393 283
* 9225 5020
* 1 5020
= 9226 9227
* 393 1
= 9229 8820
spec 66 387 1207
spec 9230 222 9231
refl 9224
law 9233
subst 9228 9223 3416 9232 9234
= 1 9226
* 9225 1
* 393 294
= 9237 9238
* 450 5
* 9240 1
* 450 59
= 9241 9242
all 9243
spec 86 387 1207
spec 9244 222 9245
spec 9239 3416 9246
subst 9236 9224 8884 9247 9234
subst 9222 9224 8703 9235 9248
refl 8884
law 9250
subst 9221 8884 8703 9249 9251
refl 8704
law 9253
subst 9220 8703 8884 9252 9254
subst 8888 3416 8883 9218 9255
* 8736 1
* 3996 9257
* 8889 9229
= 9258 9259
* 4042 59
* 450 1
* 291 9262
= 9261 9263
all 9264
* 286 17
* 9266 59
* 470 70
= 9267 9268
all 9269
all 9270
spec 668 168 1207
spec 9271 387 9272
spec 9265 1124 9273
spec 9260 8745 9274
subst 8882 8885 8704 9256 9275
refl 8766
law 9277
subst 8881 8766 8704 9276 9278
refl 8760
law 9280
subst 8880 8704 8766 9279 9281
subst 8765 8768 8751 8878 9282
+ 8757 1
= 8758 9284
refl 8756
law 9286
subst 9285 8702 8705 1207 9287
subst 8759 8760 8751 9283 9288
+ 8738 1
* 5021 9290
+ 8757 8856
= 9291 9292
* 8726 8
+ 8727 8862
= 9294 9295
all 9296
spec 74 3417 1207
spec 9297 8746 9298
spec 9293 1 9299
subst 8754 8756 8751 9289 9300
mp 8752 8753 9301
intro 9302
mp 8744 8748 9303
intro 9304
mp 8735 1207 9305
intro 9306
gen 9307
mp 8708 8724 9308
intro 9309
dne 9310
mp 8701 1207 9311
intro 9312
gen 9313
mp 8619 8692 9314
intro 9315
dne 9316
mp 8616 1207 9317
intro 9318
gen 9319
mp 278 1207 9320
intro 9321
dne 9322
intro 9323
intro 9324
intro 9325
intro 9326
gen 9327
gen 9328
gen 9329
gen 9330
mp 710 8606 9331
intro 9332
* 1277 69
= 9334 1
* 112 83
* 112 69
* 127 9337
= 9338 1
* 112 7028
* 146 148
= 1 9341
spec 8961 70 8962
refl 664
law 9344
subst 9342 664 9340 9343 9345
= 9338 1949
= 9337 1
* 17 148
= 1 9349
= 9349 1
= 9349 70
refl 7028
law 9353
subst 9352 70 8046 8170 9354
subst 9351 8549 8412 8570 9355
subst 9350 7028 8412 9356 9354
* 17 64
= 8931 1
* 1 69
= 8940 59
refl 9360
law 9362
subst 9361 69 6729 8317 9363
* 8046 5
spec 8162 5 8163
* 70 5
= 8952 8046
refl 9367
law 9369
subst 9368 70 8046 8170 9370
= 1 8952
spec 8145 5 8175
subst 9372 9367 9358 9373 9370
subst 9359 9367 9365 9371 9374
subst 9359 9365 9360 9366 9375
subst 9359 9360 8412 9364 9376
= 9337 606
refl 83
law 9379
subst 9378 59 64 8138 9380
subst 9348 9358 8412 9377 9381
subst 9348 8412 7028 9357 9382
refl 9336
law 9384
subst 9347 83 7028 9383 9385
subst 9339 9340 664 9346 9386
spec 7423 59 7426
subst 9335 9336 664 9387 9388
gen 9389
gen 9390
gen 9391
gen 9392
mp 669 9333 9393
intro 9394
spec 651 1 1207
mp 597 9396 1207
* 168 1
* 17 8043
s 9399
= 9398 9400
imp 9401 89
all 9402
imp 9403 89
s 59
* 6 9405
= 9406 655
spec 9402 9405 1207
s 64
* 193 9409
* 1 1
* 1 9411
s 9412
= 9410 9413
subst 1113 5 193 1207 2474
* 6 5
s 9416
* 3670 9417
= 9418 1
+ 9411 9412
+ 9411 9420
+ 9411 9421
+ 1 9422
+ 1 9423
+ 1 9424
+ 51 9425
+ 51 9426
* 193 193
* 193 9428
s 9429
* 6 6
* 6 9431
s 9432
= 1 9433
= 9433 1
+ 9426 51
+ 653 654
+ 653 9437
+ 653 9438
+ 5 9439
+ 5 9440
+ 5 9441
+ 51 9442
+ 9443 51
= 9444 1
+ 9425 51
+ 51 9446
+ 9442 51
+ 51 9448
= 9449 216
= 9448 1
+ 51 9424
+ 1 9452
spec 7550 9424 7552
+ 9424 51
+ 1 9455
+ 9441 51
+ 5 9457
= 9458 8
= 9457 1
+ 51 9423
+ 1 9461
spec 7550 9423 7552
+ 9423 51
+ 1 9464
+ 9440 51
+ 5 9466
= 9467 8
= 9466 1
+ 51 9422
+ 1 9470
spec 7550 9422 7552
+ 9422 51
+ 1 9473
+ 9439 51
+ 5 9475
= 9476 8
= 9475 1
+ 51 9421
+ 9411 9479
+ 653 216
+ 653 1
+ 51 9482
= 9481 9483
+ 8043 8
+ 8043 1
+ 5 9486
= 9485 9487
all 9488
spec 34 9411 1207
spec 9489 51 9490
spec 9484 9421 9491
+ 9421 51
+ 9411 9493
+ 9438 51
+ 653 9495
= 9496 9482
= 9495 1
+ 51 9420
+ 9411 9499
spec 9484 9420 9491
+ 9420 51
+ 9411 9502
+ 9437 51
+ 653 9504
= 9505 9482
= 9504 1
+ 51 9412
+ 9411 9508
spec 9484 9412 9491
+ 9412 51
+ 9411 9511
+ 654 51
+ 653 9513
= 9514 9482
+ 654 1
+ 1 654
= 9516 9517
spec 15 9412 1207
spec 9518 51 9519
refl 9512
law 9521
subst 9515 9511 9508 9520 9522
+ 9437 1
+ 653 9516
= 9524 9525
+ 8043 5
+ 9527 1
= 9528 9485
all 9529
spec 23 9411 1207
spec 9530 9412 9531
spec 9526 51 9532
subst 9507 9512 9509 9523 9533
subst 9507 9509 9499 9510 9534
refl 9503
law 9536
subst 9506 9502 9499 9535 9537
+ 9438 1
+ 653 9524
= 9539 9540
spec 9530 9420 9531
spec 9541 51 9542
subst 9498 9503 9500 9538 9543
subst 9498 9500 9479 9501 9544
refl 9494
law 9546
subst 9497 9493 9479 9545 9547
+ 9439 1
+ 653 9539
= 9549 9550
spec 9530 9421 9531
spec 9551 51 9552
subst 9478 9494 9480 9548 9553
subst 9478 9480 9470 9492 9554
refl 9474
law 9556
subst 9477 9473 9470 9555 9557
+ 9440 1
+ 5 9549
= 9559 9560
spec 22 9422 6031
spec 9561 51 9562
subst 9469 9474 9471 9558 9563
subst 9469 9471 9461 9472 9564
refl 9465
law 9566
subst 9468 9464 9461 9565 9567
+ 9441 1
+ 5 9559
= 9569 9570
spec 22 9423 6031
spec 9571 51 9572
subst 9460 9465 9462 9568 9573
subst 9460 9462 9452 9463 9574
refl 9456
law 9576
subst 9459 9455 9452 9575 9577
+ 9442 1
+ 5 9569
= 9579 9580
spec 22 9424 6031
spec 9581 51 9582
subst 9451 9456 9453 9578 9583
subst 9451 9453 9426 9454 9584
refl 9447
law 9586
subst 9450 9446 9426 9585 9587
+ 9443 1
+ 51 9579
= 9589 9590
spec 8093 9425 8094
spec 9591 51 9592
subst 9445 9447 9427 9588 9593
s 9426
= 1 9444
+ 9426 0
s 9597
+ 9443 0
s 9599
= 9600 193
add0 9426
law 9602
refl 9598
law 9604
subst 9601 9597 9426 9603 9605
addS 9426 0
law 9607
subst 9445 9598 9595 9606 9608
refl 9436
law 9610
subst 9596 9436 9595 9609 9611
= 9433 193
= 9432 1
+ 1 9411
+ 1 9615
+ 51 9616
* 216 9617
+ 5 653
+ 5 9619
+ 51 9620
* 2706 9621
= 9622 1
+ 1 9421
+ 9617 9624
+ 5 9438
+ 9621 9626
= 9627 1
+ 9616 9624
+ 51 9629
+ 9620 9626
+ 51 9631
= 9632 216
= 9631 1
+ 9615 9624
+ 1 9635
+ 9619 9626
+ 5 9637
= 9638 8
= 9637 1
+ 9411 9624
+ 1 9641
+ 653 9626
+ 5 9643
= 9644 8
+ 653 8
+ 5 9482
= 9646 9647
spec 9489 1 9490
spec 9648 9421 9649
refl 9642
law 9651
subst 9645 9641 9423 9650 9652
+ 9619 1
= 9654 9647
spec 22 9411 6031
spec 9655 9624 9656
subst 9640 9642 9424 9653 9657
refl 9636
law 9659
subst 9639 9635 9424 9658 9660
+ 9620 1
+ 5 9654
= 9662 9663
spec 22 9615 6031
spec 9664 9624 9665
subst 9634 9636 9425 9661 9666
refl 9630
law 9668
subst 9633 9629 9425 9667 9669
+ 9621 1
+ 51 9662
= 9671 9672
spec 8093 9616 8094
spec 9673 9624 9674
subst 9628 9630 9426 9670 9675
* 51 9617
* 1 9617
+ 9677 9678
* 51 9621
* 5 9621
+ 9680 9681
= 9682 1
+ 9617 9678
+ 9621 9681
= 9685 9671
= 9681 1
* 1 9616
+ 52 9688
* 5 9620
+ 2337 9690
= 9691 1
+ 1 9688
+ 5 9690
= 9694 8
= 9690 1
* 1 9615
+ 9411 9697
* 5 9619
+ 653 9699
= 9700 9482
* 5 8
+ 653 59
= 9702 9703
spec 73 1 2356
spec 9704 9411 9705
refl 9698
law 9707
subst 9701 9697 9420 9706 9708
spec 9704 9615 9705
subst 9696 9698 9421 9709 9710
refl 9693
law 9712
subst 9695 9688 9421 9711 9713
+ 1 9690
= 9691 9715
refl 9689
law 9717
subst 9716 52 1 2343 9718
subst 9692 9693 9624 9714 9719
spec 2355 9616 2357
subst 9687 9689 9624 9720 9721
refl 9684
law 9723
subst 9686 9678 9624 9722 9724
+ 1 9681
= 9682 9726
= 9680 1
* 51 9616
+ 2834 9729
* 51 9620
+ 2834 9731
= 9732 1
+ 51 9729
+ 51 9731
= 9735 216
= 9731 1
* 51 9615
+ 55 9738
* 51 9619
+ 372 9740
= 9741 1
+ 1 9738
+ 5 9740
= 9744 8
= 9740 1
* 51 9411
+ 55 9747
* 51 653
+ 372 9749
= 9750 1
+ 1 9747
+ 5 9749
= 9753 8
spec 56 9411 1207
refl 9752
law 9756
subst 9754 9747 9411 9755 9757
+ 1 9749
= 9750 9759
refl 9748
law 9761
subst 9760 55 1 2754 9762
subst 9751 9752 9615 9758 9763
spec 7518 1 7519
spec 7517 9411 9765
subst 9746 9748 9615 9764 9766
refl 9743
law 9768
subst 9745 9738 9615 9767 9769
+ 1 9740
= 9741 9771
refl 9739
law 9773
subst 9772 55 1 2754 9774
subst 9742 9743 9616 9770 9775
spec 7517 9615 9765
subst 9737 9739 9616 9776 9777
refl 9734
law 9779
subst 9736 9729 9616 9778 9780
+ 1 9731
= 9732 9782
refl 9730
law 9784
subst 9783 2834 51 2900 9785
subst 9733 9734 9617 9781 9786
spec 8238 9616 8239
subst 9728 9730 9617 9787 9788
refl 9679
law 9790
subst 9727 9677 9617 9789 9791
subst 9683 9684 9625 9725 9792
spec 6244 1 6245
spec 6243 9617 9794
subst 9623 9679 9625 9793 9795
subst 9623 9625 9426 9676 9796
* 216 9428
* 2706 9431
= 9799 6241
= 9431 1
* 216 216
* 2706 2706
= 9803 1
+ 216 9615
spec 8092 9615 8660
* 1 216
+ 8236 9807
* 51 2706
* 5 2706
+ 9809 9810
= 9811 1
+ 216 9807
+ 2706 9810
= 9814 8091
= 9810 1
+ 52 9411
+ 2337 653
+ 1 653
= 9818 9819
refl 9817
law 9821
subst 9820 52 1 2343 9822
spec 2355 1 2357
subst 9816 9817 9615 9823 9824
refl 9813
law 9826
subst 9815 9807 9615 9825 9827
+ 1 9810
= 9811 9829
= 9809 1
+ 2834 372
= 9832 1
+ 51 55
+ 51 372
= 9835 216
refl 9834
law 9837
subst 9836 55 1 2754 9838
+ 1 372
= 9832 9840
refl 8237
law 9842
subst 9841 2834 51 2900 9843
subst 9833 9834 216 9839 9844
spec 8238 1 8239
subst 9831 8237 216 9845 9846
refl 9808
law 9848
subst 9830 8236 216 9847 9849
subst 9812 9813 9805 9828 9850
spec 6243 216 9794
subst 9804 9808 9805 9851 9852
subst 9804 9805 9617 9806 9853
* 216 193
* 2706 6
= 9856 6241
refl 9855
law 9858
subst 9857 193 216 8681 9859
* 1 6
= 9431 9861
refl 9428
law 9863
subst 9862 193 216 8681 9864
subst 9801 9855 9802 9860 9865
subst 9801 9802 9617 9854 9866
refl 9798
law 9868
subst 9800 9428 9617 9867 9869
* 1 9431
= 9432 9871
refl 9429
law 9873
subst 9872 193 216 8681 9874
subst 9614 9798 9618 9870 9875
subst 9614 9618 9426 9797 9876
refl 9430
law 9878
subst 9613 9429 9426 9877 9879
subst 9435 9595 9436 9612 9880
subst 9435 9436 9427 9594 9881
subst 9434 9430 9427 9882 9879
+ 51 216
+ 51 9615
* 9884 9885
+ 51 2706
+ 51 9619
* 9887 9888
= 9889 1
+ 1 9624
+ 51 9891
+ 9885 9892
+ 5 9626
+ 51 9894
+ 9888 9895
= 9896 1
+ 9615 9892
+ 51 9898
+ 9619 9895
+ 51 9900
= 9901 216
= 9900 1
+ 9411 9892
+ 1 9904
+ 653 9895
+ 5 9906
= 9907 8
= 9906 1
+ 9411 9891
+ 51 9910
+ 653 9894
+ 51 9912
= 9913 216
= 9912 1
spec 9648 9624 9649
subst 9915 9642 9424 9653 9916
refl 9911
law 9918
subst 9914 9910 9424 9917 9919
spec 9484 9891 9491
subst 9909 9911 9452 9920 9921
refl 9905
law 9923
subst 9908 9904 9452 9922 9924
spec 9655 9892 9656
subst 9903 9905 9453 9925 9926
subst 9903 9453 9426 9454 9927
refl 9899
law 9929
subst 9902 9898 9426 9928 9930
+ 9888 1
+ 51 9654
= 9932 9933
spec 8093 9615 8094
spec 9934 9892 9935
subst 9897 9899 9427 9931 9936
* 51 9885
* 216 9885
+ 9938 9939
* 51 9888
* 2706 9888
+ 9941 9942
= 9943 1
+ 9885 9939
+ 9888 9942
= 9946 9932
= 9942 1
+ 1 9420
+ 9885 9949
+ 5 9437
+ 9888 9951
= 9952 1
+ 9615 9949
+ 51 9954
+ 9619 9951
+ 51 9956
= 9957 216
= 9956 1
+ 9411 9949
+ 1 9960
+ 653 9951
+ 5 9962
= 9963 8
spec 9648 9420 9649
refl 9961
law 9966
subst 9964 9960 9624 9965 9967
spec 9655 9949 9656
subst 9959 9961 9891 9968 9969
refl 9955
law 9971
subst 9958 9954 9891 9970 9972
spec 9934 9949 9935
subst 9953 9955 9892 9973 9974
* 1 9885
+ 9938 9976
* 5 9888
+ 9941 9978
= 9979 1
+ 9885 9976
+ 9888 9978
= 9982 9932
= 9978 1
+ 52 9697
+ 2337 9699
= 9986 1
+ 1 9697
+ 5 9699
= 9989 8
refl 9988
law 9991
subst 9990 9697 9420 9706 9992
+ 1 9699
= 9986 9994
refl 9985
law 9996
subst 9995 52 1 2343 9997
subst 9987 9988 9949 9993 9998
spec 2355 9615 2357
subst 9984 9985 9949 9999 10000
refl 9981
law 10002
subst 9983 9976 9949 10001 10003
+ 1 9978
= 9979 10005
= 9941 1
+ 2834 9738
+ 2834 9740
= 10009 1
+ 51 9738
+ 51 9740
= 10012 216
refl 10011
law 10014
subst 10013 9738 9615 9767 10015
= 10009 9771
refl 10008
law 10018
subst 10017 2834 51 2900 10019
subst 10010 10011 9885 10016 10020
spec 8238 9615 8239
subst 10007 10008 9885 10021 10022
refl 9977
law 10024
subst 10006 9938 9885 10023 10025
subst 9980 9981 9950 10004 10026
spec 6243 9885 9794
subst 9948 9977 9950 10027 10028
subst 9948 9950 9892 9975 10029
refl 9945
law 10031
subst 9947 9939 9892 10030 10032
+ 1 9942
= 9943 10034
refl 9940
law 10036
subst 10035 9938 9885 10023 10037
subst 9944 9945 9893 10033 10038
* 9887 1
+ 55 6241
= 10040 10041
spec 6244 216 6245
spec 10042 9885 10043
subst 9890 9940 9893 10039 10044
subst 9890 9893 9427 9937 10045
* 193 1
s 10047
* 9884 10048
* 9887 9417
= 10050 10040
= 9417 1
+ 9615 51
+ 9619 51
= 10054 1
+ 51 9411
+ 1 10056
spec 7550 9411 7552
+ 9411 51
+ 1 10059
+ 653 51
+ 5 10061
= 10062 8
= 9482 9819
spec 15 9411 1207
spec 10064 51 10065
refl 10060
law 10067
subst 10063 10059 10056 10066 10068
spec 9655 51 9656
subst 10055 10060 10057 10069 10070
subst 10055 10057 9885 10058 10071
s 9615
= 1 10054
+ 9615 0
s 10075
+ 9619 0
s 10077
= 10078 193
add0 9615
law 10080
refl 10076
law 10082
subst 10079 10075 9615 10081 10083
addS 9615 0
law 10085
subst 10055 10076 10073 10084 10086
refl 10053
law 10088
subst 10074 10053 10073 10087 10089
= 9417 193
= 9416 1
* 216 1
* 2706 5
= 10094 1
+ 55 9411
+ 372 653
= 10097 9819
refl 10096
law 10099
subst 10098 55 1 2754 10100
spec 6243 1 9794
subst 10095 10096 9615 10101 10102
= 9416 64
refl 10047
law 10105
subst 10104 193 216 8681 10106
subst 10092 10093 9615 10103 10107
refl 10048
law 10109
subst 10091 10047 9615 10108 10110
subst 10052 10073 10053 10090 10111
subst 10052 10053 9885 10072 10112
refl 10049
law 10114
subst 10051 10048 9885 10113 10115
* 1 9417
= 9418 10117
s 193
= 3670 1
+ 216 51
+ 2706 51
= 10122 1
+ 51 2927
+ 51 2711
= 10125 216
refl 10124
law 10127
subst 10126 2927 216 8665 10128
spec 8092 51 8660
subst 10123 10124 9884 10129 10130
s 216
= 1 10122
+ 216 0
s 10134
+ 2706 0
s 10136
= 10137 193
add0 216
law 10139
refl 10135
law 10141
subst 10138 10134 216 10140 10142
addS 216 0
law 10144
subst 10123 10135 10132 10143 10145
refl 10121
law 10147
subst 10133 10121 10132 10146 10148
= 3670 193
refl 10119
law 10151
subst 10150 193 216 8681 10152
subst 10120 10132 10121 10149 10153
subst 10120 10121 9884 10131 10154
* 10119 10048
refl 10156
law 10157
subst 10118 10119 9884 10155 10158
subst 9419 10049 9886 10116 10159
subst 9419 9886 9427 10046 10160
subst 9419 9427 9430 9883 10161
subst 9414 193 5 9415 10162
mp 9407 9408 10163
intro 10164
mp 9404 1207 10165
intro 10166
gen 10167
mp 196 9397 10168
intro 10169
dne 10170
intro 10171
gen 10172
mp 661 9395 10173
intro 10174
spec 198 1 1207
imp 597 2257
spec 189 0 1207
spec 10177 1 10178
mp 597 10179 1207
subst 1183 1 0 1207 1738
mp 2256 10180 10181
intro 10182
mp 192 10176 10183
intro 10184
gen 10185
mp 652 10175 10186
intro 10187
= 8 222
imp 10189 89
all 10190
imp 10191 89
imp 10192 636
imp 597 10193
all 10194
imp 10195 640
imp 10196 89
imp 10197 89
imp 597 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 648 10203
all 10204
= 8 0
imp 10206 89
all 10207
imp 10208 89
imp 10209 636
imp 597 10210
all 10211
imp 10212 200
imp 10213 89
imp 10214 89
imp 597 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
ind 648
= 59 168
imp 10222 89
all 10223
imp 10224 89
imp 10209 10225
imp 597 10226
all 10227
imp 102 89
imp 10228 10229
imp 10230 89
imp 10231 89
imp 220 10232
imp 10233 89
spec 10218 193 1207
mp 220 1207 8621
= 216 0
imp 10237 89
all 10238
imp 10239 89
spec 181 0 1207
spec 1623 1 1624
spec 1622 0 10242
mp 597 10243 1207
mp 10209 10244 1207
mp 10240 10241 10245
intro 10246
dne 10247
intro 10248
intro 10249
gen 10250
mp 10228 1207 10251
mp 102 10252 5396
intro 10253
mp 10231 10236 10254
intro 10255
mp 10234 10235 10256
intro 10257
mp 10220 10221 10258
= 8 283
imp 10260 89
all 10261
imp 10262 89
imp 10263 636
imp 597 10264
all 10265
imp 853 89
imp 10266 10267
imp 10268 89
imp 10269 89
imp 597 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
* 5 168
= 216 10276
imp 10277 89
all 10278
imp 10279 89
* 17 222
= 59 10281
imp 10282 89
all 10283
imp 10284 89
imp 10192 10285
imp 597 10286
all 10287
= 113 10276
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10288 10293
imp 10294 89
imp 10295 89
imp 10280 10296
imp 10297 89
spec 10273 9861 1207
= 216 168
imp 10300 89
all 10301
imp 10302 89
spec 604 1 1207
spec 603 6 10304
mp 597 10305 1207
spec 220 5 1207
mp 10303 10306 10307
mp 10280 1207 10308
= 1 168
imp 10310 89
= 70 112
imp 10312 89
all 10313
imp 10314 89
= 70 148
imp 10316 89
all 10317
imp 10318 89
imp 10315 10319
spec 617 1 1207
spec 616 5 10321
spec 10320 168 10322
imp 677 725
imp 597 10324
spec 10325 1 1207
mp 597 10326 1207
spec 619 17 7925
spec 209 168 7923
mp 10192 10329 1207
mp 10311 10330 1207
mp 226 10328 10331
mp 632 10327 10332
mp 636 10323 10333
mp 10285 1207 10334
intro 10335
= 64 10276
spec 10283 5 1207
= 8046 10281
subst 1183 1 168 1207 1738
* 1 222
= 227 10341
spec 66 168 1207
spec 10342 5 10343
subst 10339 168 1 10340 10344
mp 10337 10338 10345
intro 10346
mp 10285 1207 10347
intro 10348
mp 10311 10336 10349
intro 10350
dne 10351
intro 10352
intro 10353
gen 10354
mp 10288 1207 10355
= 8 10276
imp 10357 89
all 10358
imp 10359 89
spec 1300 1 1301
spec 1519 9861 10361
mp 121 10362 1207
spec 627 1 1207
spec 626 6 10364
mp 10303 10365 10307
mp 10360 10363 10366
mp 10292 10356 10367
intro 10368
mp 10295 10309 10369
intro 10370
mp 10298 10299 10371
intro 10372
intro 10373
mp 121 1207 1207
intro 10375
intro 10376
mp 641 1207 10377
intro 10378
dne 10379
mp 121 10374 10380
intro 10381
mp 639 1207 1207
intro 10383
intro 10384
mp 641 1207 10385
intro 10386
dne 10387
mp 639 10382 10388
intro 10389
mp 642 1207 1207
intro 10391
intro 10392
mp 644 1207 10393
intro 10394
dne 10395
mp 642 10390 10396
intro 10397
mp 644 1207 4728
intro 10399
dne 10400
mp 597 10398 10401
intro 10402
mp 645 10403 1207
mp 10275 1207 10404
intro 10405
gen 10406
mp 647 1207 10407
intro 10408
dne 10409
intro 10410
gen 10411
mp 10205 10259 10412
gen 10413
mp 650 10188 10414
intro 10415
+ 1326 1
= 10417 69
imp 10418 89
all 10419
imp 10420 89
= 25 1326
imp 10422 89
all 10423
imp 10424 89
= 1305 5
imp 10426 89
all 10427
imp 10428 89
imp 10429 121
imp 1313 10430
spec 1520 2337 1521
spec 10431 59 10432
= 5 2337
spec 1550 2337 1551
= 1 1326
refl 2337
law 10437
subst 10436 2337 5 6106 10438
mp 10434 10435 10439
mp 10425 10433 10440
= 1305 148
imp 10442 89
all 10443
imp 10444 89
imp 597 10445
imp 1370 10446
= 147 1375
imp 10448 89
all 10449
imp 10450 89
imp 108 10451
imp 1374 10452
all 10453
= 1289 112
imp 10455 89
all 10456
imp 10457 89
= 1387 148
imp 10459 89
all 10460
imp 10461 89
imp 108 10462
imp 10458 10463
all 10464
all 10465
spec 157 5 1207
spec 10466 5 10467
spec 10454 51 10468
spec 10447 1 10469
mp 1585 10470 1631
mp 597 10471 1207
mp 10421 10441 10472
intro 10473
gen 10474
gen 10475
mp 628 10416 10476
intro 10477
+ 1997 1
= 10479 2711
imp 10480 89
all 10481
imp 10482 89
= 6795 18
imp 10484 89
all 10485
imp 10486 89
imp 10487 1517
all 10488
spec 166 5 1207
spec 10489 1 10490
spec 164 51 10491
= 169 2711
imp 10493 89
all 10494
imp 10495 89
= 10479 168
imp 10497 89
all 10498
imp 10499 89
+ 2002 1
= 10501 222
imp 10502 89
all 10503
imp 10504 89
= 10501 5
imp 10506 89
all 10507
imp 10508 89
imp 2959 10509
imp 10505 10510
+ 6253 1
= 10512 17
imp 10513 89
all 10514
imp 10515 89
= 10512 5
imp 10517 89
all 10518
imp 10519 89
imp 108 10520
imp 10516 10521
all 10522
spec 125 2711 1207
spec 10523 6 10524
spec 10511 2927 10525
= 2711 6
imp 2716 10509
spec 110 2711 1207
spec 10528 6 10529
refl 6
law 10531
subst 10310 6 2706 2731 10532
subst 2716 2706 6 10533 2714
mp 10527 10530 10534
mp 10500 10526 10535
= 7 2711
imp 10537 89
all 10538
imp 10539 89
= 417 168
imp 10541 89
all 10542
imp 10543 89
imp 186 2959
imp 10544 10545
spec 2972 193 2973
spec 10546 2927 10547
mp 173 10548 1207
= 193 2927
imp 8663 186
spec 110 193 1207
spec 10551 2927 10552
subst 8666 2927 216 8665 8679
subst 8663 216 2927 10554 8681
mp 10550 10553 10555
mp 10540 10549 10556
mp 10496 10536 10557
mp 10483 10492 10558
intro 10559
gen 10560
gen 10561
mp 621 10478 10562
intro 10563
= 1949 662
imp 10565 89
all 10566
imp 10567 89
* 112 64
= 10569 69
spec 10566 64 1207
* 127 6729
= 10572 1
* 606 5
* 1375 17
= 10575 8046
refl 10574
law 10577
subst 10576 606 17 1207 10578
= 1 10575
spec 7424 1 7425
spec 6958 5 10581
subst 10580 10574 10569 10582 10578
subst 10573 10574 69 10579 10583
mp 10570 10571 10584
intro 10585
mp 10568 1207 10586
intro 10587
gen 10588
mp 609 1207 10589
intro 10590
dne 10591
intro 10592
gen 10593
gen 10594
gen 10595
mp 618 10564 10596
intro 10597
+ 2834 1
= 10599 69
imp 10600 89
all 10601
imp 10602 89
= 216 2834
imp 10604 89
all 10605
imp 10606 89
= 10599 5
imp 10608 89
all 10609
imp 10610 89
imp 10611 597
imp 10607 10612
spec 1623 2834 1624
spec 10613 59 10614
= 51 2834
imp 1471 597
spec 110 51 1207
spec 10617 2834 10618
= 1 2834
refl 2834
law 10621
subst 10620 2834 51 2900 10622
mp 10616 10619 10623
mp 10607 10615 10624
= 10599 148
imp 10626 89
all 10627
imp 10628 89
imp 597 10629
imp 787 10630
= 1525 1375
imp 10632 89
all 10633
imp 10634 89
imp 108 10635
imp 673 10636
all 10637
spec 1610 5 1611
spec 10638 51 10639
spec 10631 1 10640
mp 593 10641 1207
mp 597 10642 1207
mp 10603 10625 10643
intro 10644
intro 10645
gen 10646
gen 10647
mp 605 10598 10648
intro 10649
= 284 1759
imp 10651 89
all 10652
imp 10653 89
+ 1764 127
= 17 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
imp 10654 10660
imp 10661 89
imp 10662 89
imp 1756 10663
imp 10664 89
imp 10665 89
imp 386 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 1784 104
imp 10674 10675
all 10676
all 10677
imp 587 10678
all 10679
imp 512 413
all 10681
all 10682
= 284 373
imp 10684 89
all 10685
imp 10686 89
+ 378 127
= 17 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10687 10693
imp 10694 89
imp 10695 89
imp 10683 10696
imp 10697 89
imp 10698 89
imp 386 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10683 544
imp 10708 89
imp 10709 89
imp 386 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 104
imp 10707 10719
all 10720
all 10721
ind 587
imp 512 466
all 10724
all 10725
imp 10726 544
imp 10727 89
imp 10728 89
imp 386 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 556
spec 558 17 1207
spec 10738 1 10739
mp 10718 10740 1207
subst 1183 1 51 10741 1738
spec 10738 5 10739
mp 10707 10743 1207
subst 1549 51 1 10742 10744
intro 10745
intro 10746
gen 10747
gen 10748
mp 10722 10723 10749
= 17 1819
imp 10751 89
imp 1818 10752
imp 10753 89
imp 10754 89
all 10755
= 417 3038
imp 10757 89
all 10758
imp 10759 89
+ 3043 112
= 17 10761
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 10760 10766
imp 10767 89
imp 10768 89
imp 3032 10769
imp 10770 89
imp 10771 89
imp 386 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 4580 1858
all 10781
all 10782
= 417 4563
imp 10784 89
all 10785
imp 10786 89
+ 4568 112
= 17 10788
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10787 10793
imp 10794 89
imp 10795 89
imp 10783 10796
imp 10797 89
imp 10798 89
imp 386 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 1875
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10780 10812
imp 392 1858
all 10814
all 10815
imp 10816 434
imp 10817 89
imp 10818 89
imp 386 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 449 3201
all 10828
all 10829
imp 10830 485
imp 10831 89
imp 10832 89
imp 386 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
= 5 6250
imp 10842 89
imp 10841 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10827 10848
all 10849
spec 507 112 1207
spec 10850 17 10851
spec 10813 5 10852
mp 10674 10853 1207
= 17 1873
imp 10855 89
imp 10807 10856
imp 10857 89
imp 10858 89
all 10859
= 284 3038
imp 10861 89
all 10862
imp 10863 89
+ 3043 127
= 17 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10864 10870
imp 10871 89
imp 10872 89
imp 3032 10873
imp 10874 89
imp 10875 89
imp 386 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 3104 89
imp 3152 10885
imp 10886 89
imp 10887 89
imp 386 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 3448 3201
all 10897
all 10898
* 3025 5
s 10900
= 417 10901
imp 10902 89
all 10903
imp 10904 89
* 1 10901
+ 10906 112
= 17 10907
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10905 10912
imp 10913 89
imp 10914 89
imp 10899 10915
imp 10916 89
imp 10917 89
imp 386 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 10843
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10896 10931
imp 392 3201
all 10933
all 10934
imp 10935 434
imp 10936 89
imp 10937 89
imp 386 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
* 5 3486
s 10947
+ 10948 1
= 10949 399
imp 10950 89
all 10951
imp 10952 89
+ 404 10947
= 127 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 10953 10959
imp 10960 89
imp 264 10961
imp 449 10962
all 10963
all 10964
imp 10965 485
imp 10966 89
imp 10967 89
imp 386 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
= 5 8820
imp 10977 89
imp 10976 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10946 10983
all 10984
spec 507 127 1207
spec 10985 112 10986
spec 10932 5 10987
mp 10884 10988 1207
= 112 17
= 5933 1
mp 10855 1207 1207
intro 10992
intro 10993
mp 10857 1207 10994
intro 10995
dne 10996
subst 1102 17 1873 10997 1484
= 5933 6250
= 284 4563
imp 11000 89
all 11001
imp 11002 89
+ 4568 127
= 17 11004
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
imp 11003 11009
imp 11010 89
imp 11011 89
imp 10783 11012
imp 11013 89
imp 11014 89
imp 386 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
= 1123 10901
imp 11024 89
all 11025
imp 11026 89
+ 10906 285
= 17 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11027 11033
imp 11034 89
imp 11035 89
imp 10899 11036
imp 11037 89
imp 11038 89
imp 386 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 10926 1549
imp 11047 11048
= 169 3185
imp 11050 89
all 11051
imp 11052 89
imp 11053 10962
all 11054
all 11055
* 3105 5
s 11057
= 284 11058
imp 11059 89
all 11060
imp 11061 89
* 1 11058
+ 11063 127
= 17 11064
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 11062 11069
imp 11070 89
imp 11071 89
imp 11056 11072
imp 11073 89
imp 11074 89
imp 386 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
= 417 11058
imp 11084 89
all 11085
imp 11086 89
+ 11063 112
= 17 11088
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 11087 11093
imp 11094 89
imp 11095 89
imp 11056 11096
imp 11097 89
imp 11098 89
imp 386 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 104
imp 11083 11108
all 11109
spec 11110 5 1207
spec 11049 1 11111
= 112 1020
imp 11113 89
imp 11023 11114
mp 11023 1207 1207
intro 11116
intro 11117
mp 11115 1207 11118
intro 11119
dne 11120
mp 11023 11112 11121
mp 10807 1207 1207
intro 11123
intro 11124
mp 10857 1207 11125
intro 11126
dne 11127
mp 10807 11122 11128
refl 1020
law 11130
subst 10999 5 1 11129 11131
subst 10991 1873 17 10998 11132
mp 11113 1207 1207
intro 11134
intro 11135
mp 11115 1207 11136
intro 11137
dne 11138
subst 2175 1020 17 11133 11139
mp 10990 1207 11140
intro 11141
gen 11142
mp 10860 10989 11143
intro 11144
dne 11145
mp 37 1207 11146
intro 11147
gen 11148
mp 10756 10854 11149
intro 11150
dne 11151
intro 11152
intro 11153
gen 11154
gen 11155
intro 11156
gen 11157
mp 10680 10750 11158
gen 11159
mp 589 10650 11160
intro 11161
= 5 51
= 284 3315
imp 11164 89
all 11165
imp 11166 89
+ 3320 127
= 112 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11167 11173
imp 11174 89
imp 3328 1330
imp 11175 11176
= 169 3279
imp 11178 89
all 11179
imp 11180 89
+ 3284 17
= 127 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11181 11187
imp 11188 89
= 7 3279
imp 11190 89
all 11191
imp 11192 89
+ 3284 5
= 127 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 11193 11199
imp 11200 89
imp 11201 104
imp 11189 11202
all 11203
= 387 343
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 341 11209
imp 11210 89
= 387 355
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 354 11216
imp 11217 89
imp 11218 104
imp 11211 11219
all 11220
all 11221
all 11222
spec 368 5 1207
spec 11223 1 11224
spec 366 0 11225
spec 11204 17 11226
spec 11177 51 11227
mp 543 11228 1207
mp 386 11229 1207
intro 11230
mp 543 1207 1207
intro 11232
intro 11233
mp 545 1207 11234
intro 11235
dne 11236
mp 543 11231 11237
intro 11238
mp 531 1207 1207
intro 11240
intro 11241
mp 545 1207 11242
intro 11243
dne 11244
mp 531 11239 11245
intro 11246
mp 546 1207 1207
intro 11248
intro 11249
mp 548 1207 11250
intro 11251
dne 11252
mp 546 11247 11253
intro 11254
mp 548 1207 3971
intro 11256
dne 11257
mp 386 11255 11258
intro 11259
mp 549 11260 1207
mp 1467 1207 11261
intro 11262
gen 11263
mp 551 1207 11264
intro 11265
dne 11266
mp 11163 1207 11267
intro 11268
gen 11269
mp 554 1207 11270
intro 11271
dne 11272
intro 11273
gen 11274
gen 11275
mp 559 11162 11276
intro 11277
imp 10756 89
= 112 1873
imp 11280 89
imp 10807 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
s 9266
= 7 11287
imp 11288 89
all 11289
imp 11290 89
* 1 11287
+ 11292 5
= 112 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 11291 11298
imp 11299 89
imp 11300 89
all 11301
imp 3249 89
all 11303
imp 11304 89
all 11305
spec 274 5 1207
spec 11306 1 11307
spec 272 112 11308
= 127 6250
imp 11310 89
imp 10926 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
spec 11314 1 1207
= 127 379
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 377 11322
imp 11323 89
= 387 257
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 246 11329
imp 11330 89
= 387 1438
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 1437 11336
imp 11337 89
imp 11331 11338
imp 1788 11339
all 11340
all 11341
= 169 1793
imp 11343 89
all 11344
imp 11345 89
+ 1798 17
= 127 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11346 11352
imp 11353 89
imp 11354 89
imp 11342 11355
imp 11356 89
imp 11357 89
imp 11324 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
spec 10805 17 1207
= 371 3315
imp 11365 89
all 11366
imp 11367 89
+ 3320 51
= 112 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11368 11374
imp 11375 89
* 397 127
s 11377
= 453 11378
imp 11379 89
all 11380
imp 11381 89
* 1 11378
+ 11383 451
= 285 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 11382 11389
imp 11390 89
imp 963 11391
imp 449 11392
all 11393
all 11394
imp 11395 11301
imp 11396 89
imp 11397 89
imp 11376 11398
imp 11399 89
spec 11361 5 1207
mp 11376 1207 1207
= 417 3025
imp 11403 89
all 11404
imp 11405 89
* 3359 285
s 11407
= 1433 11408
imp 11409 89
all 11410
imp 11411 89
* 1 11408
+ 11413 1431
= 387 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11412 11419
imp 11420 89
imp 4081 11421
imp 11406 11422
* 397 387
s 11424
= 1845 11425
imp 11426 89
all 11427
imp 11428 89
* 1 11425
+ 11430 1843
= 393 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11429 11436
imp 11437 89
imp 820 11438
imp 3109 11439
all 11440
spec 11441 5 1207
spec 11423 1 11442
= 2229 1749
imp 11444 89
all 11445
imp 11446 89
imp 4322 2959
imp 4607 11448
spec 2972 387 2973
spec 11449 388 11450
mp 449 11451 1207
spec 102 387 1207
mp 11447 11452 11453
mp 1753 11443 11454
mp 963 11455 1207
intro 11456
intro 11457
gen 11458
gen 11459
mp 11395 1207 11460
mp 11300 11461 1207
intro 11462
mp 11397 11402 11463
intro 11464
mp 11400 11401 11465
intro 11466
mp 11363 11364 11467
intro 11468
mp 10807 1207 11469
* 1757 17
s 11471
= 515 11472
imp 11473 89
all 11474
imp 11475 89
* 1 11472
+ 11477 513
= 112 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 11476 11483
imp 11484 89
= 284 11472
imp 11486 89
all 11487
imp 11488 89
+ 11477 127
= 112 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11489 11495
imp 11496 89
* 3036 112
s 11498
= 1123 11499
imp 11500 89
all 11501
imp 11502 89
* 1 11499
+ 11504 285
= 127 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11503 11510
imp 11511 89
= 7 11499
imp 11513 89
all 11514
imp 11515 89
+ 11504 5
= 127 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11516 11522
imp 11523 89
imp 11524 2175
imp 11512 11525
* 3089 127
s 11527
= 169 11528
imp 11529 89
all 11530
imp 11531 89
* 1 11528
+ 11533 17
= 285 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 11532 11539
imp 11540 89
= 7 11528
imp 11542 89
all 11543
imp 11544 89
+ 11533 5
= 285 11546
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 11545 11551
imp 11552 89
imp 11553 104
imp 11541 11554
all 11555
imp 4081 104
imp 4069 11557
all 11558
all 11559
= 393 343
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 341 11565
imp 11566 89
= 393 355
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 354 11572
imp 11573 89
imp 11574 104
imp 11567 11575
all 11576
all 11577
all 11578
spec 368 17 1207
spec 11579 5 11580
spec 11560 283 11581
spec 11556 112 11582
spec 11526 1873 11583
mp 11497 11584 1207
= 1123 286
imp 11586 89
all 11587
imp 11588 89
= 4561 388
imp 11590 89
all 11591
imp 11592 89
* 388 112
s 11594
= 7 11595
imp 11596 89
all 11597
imp 11598 89
* 1 11595
+ 11600 5
= 127 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11599 11606
imp 11607 89
= 396 11499
imp 11609 89
all 11610
imp 11611 89
+ 11504 394
= 127 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 11612 11618
imp 11619 89
imp 11608 11620
imp 11593 11621
imp 1753 11392
all 11623
spec 11624 127 1207
spec 11622 1 11625
spec 92 283 1207
mp 11589 11626 11627
mp 11300 11628 1207
mp 11485 11585 11629
mp 11280 11470 11630
intro 11631
mp 11283 11317 11632
intro 11633
mp 11316 1207 11634
intro 11635
gen 11636
mp 11302 11309 11637
intro 11638
dne 11639
intro 11640
mp 433 1207 1207
intro 11642
intro 11643
mp 435 1207 11644
intro 11645
dne 11646
mp 433 11641 11647
intro 11648
mp 416 1207 1207
intro 11650
intro 11651
mp 435 1207 11652
intro 11653
dne 11654
mp 416 11649 11655
intro 11656
mp 436 1207 1207
intro 11658
intro 11659
mp 438 1207 11660
intro 11661
dne 11662
mp 436 11657 11663
intro 11664
mp 438 1207 3971
intro 11666
dne 11667
mp 386 11665 11668
intro 11669
mp 439 11670 1207
mp 11286 1207 11671
intro 11672
gen 11673
mp 441 1207 11674
intro 11675
dne 11676
mp 11279 1207 11677
intro 11678
gen 11679
mp 444 1207 11680
intro 11681
dne 11682
intro 11683
gen 11684
gen 11685
gen 11686
mp 508 11278 11687
intro 11688
+ 764 5
= 11690 285
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 354 11695
imp 11696 89
+ 764 17
= 11698 285
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 341 11703
imp 11704 89
+ 5652 112
= 11706 387
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 5490 11711
imp 11712 89
= 7 4839
imp 11714 89
all 11715
imp 11716 89
+ 5652 5
= 11718 387
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 11717 11723
imp 11724 89
imp 11725 1549
imp 11713 11726
+ 5664 17
= 11728 393
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 4874 11733
imp 11734 89
= 7 4870
imp 11736 89
all 11737
imp 11738 89
+ 5664 5
= 11740 393
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 11739 11745
imp 11746 89
imp 11747 104
imp 11735 11748
all 11749
= 310 450
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 309 11755
imp 11756 89
= 228 450
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
imp 226 11762
imp 11763 89
imp 11764 104
imp 11757 11765
all 11766
all 11767
spec 329 127 1207
spec 11768 241 11769
spec 11750 5 11770
spec 11727 1 11771
+ 4844 5
= 387 11773
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 11717 11778
imp 11779 89
imp 11780 11725
+ 5686 5
= 11782 393
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 811 11787
imp 11788 89
imp 820 11789
all 11790
= 450 257
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 246 11796
imp 11797 89
= 248 450
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 246 11803
imp 11804 89
imp 11798 11805
all 11806
all 11807
spec 334 127 1207
spec 11808 112 11809
spec 11791 17 11810
spec 11781 5 11811
mp 350 11812 1207
mp 11705 11772 11813
spec 11781 1 11811
mp 362 11815 1207
mp 11697 11814 11816
intro 11817
intro 11818
gen 11819
gen 11820
gen 11821
gen 11822
gen 11823
mp 369 11689 11824
intro 11825
mp 246 1207 1207
intro 11827
intro 11828
mp 263 1207 11829
intro 11830
dne 11831
mp 246 1207 11832
spec 11700 1 1207
+ 5509 17
= 11835 1
= 11835 42
= 764 342
spec 66 242 1207
spec 11838 1 11839
refl 248
law 11841
subst 11837 247 256 11840 11842
subst 11836 257 127 5429 11843
mp 249 11834 11844
intro 11845
mp 11702 1207 11846
intro 11847
gen 11848
mp 260 5419 11849
intro 11850
dne 11851
mp 252 11833 11852
intro 11853
intro 11854
gen 11855
gen 11856
gen 11857
gen 11858
mp 335 11826 11859
intro 11860
imp 296 89
all 11862
+ 291 17
= 292 11864
= 1947 1998
= 127 112
imp 11866 11867
= 6254 13
= 285 5
imp 11869 11870
all 11871
spec 46 112 1207
spec 11872 17 11873
spec 11868 291 11874
+ 9266 127
= 11876 1
= 387 1
+ 8809 112
+ 9266 112
= 11879 11880
imp 632 1549
imp 121 11882
spec 214 5 1207
spec 11883 1 11884
= 417 286
imp 11886 89
all 11887
imp 11888 89
= 284 388
imp 11890 89
all 11891
imp 11892 89
+ 470 112
= 11894 387
+ 8809 127
= 11896 387
imp 11897 204
imp 11895 11898
imp 11893 11899
= 1123 1749
imp 11901 89
all 11902
imp 11903 89
+ 1792 127
= 11905 393
* 388 1
+ 11907 285
= 11908 393
imp 11909 204
imp 11906 11910
imp 11904 11911
all 11912
= 4561 3025
imp 11914 89
all 11915
imp 11916 89
+ 4562 285
= 11918 450
* 1749 1
+ 11920 17
= 11921 450
imp 11922 204
imp 11919 11923
imp 11917 11924
all 11925
all 11926
= 284 3105
imp 11928 89
all 11929
imp 11930 89
+ 10900 112
= 11932 939
* 3025 1
+ 11934 17
= 11935 939
imp 11936 204
imp 11933 11937
imp 11931 11938
all 11939
all 11940
all 11941
= 292 1842
= 295 1842
imp 11944 204
imp 11943 11945
imp 290 11946
all 11947
all 11948
all 11949
all 11950
spec 304 285 1207
spec 11951 127 11952
spec 11942 17 11953
spec 11927 112 11954
spec 11913 1 11955
spec 11900 5 11956
mp 11889 11957 1207
mp 296 11958 1207
mp 293 11959 1207
mp 108 11885 11960
= 1123 388
imp 11962 89
all 11963
imp 11964 89
= 11876 387
= 11879 387
imp 11967 632
imp 11966 11968
imp 11965 11969
= 4561 1749
imp 11971 89
all 11972
imp 11973 89
+ 1792 285
= 11975 393
+ 11907 127
= 11977 393
imp 11978 204
imp 11976 11979
imp 11974 11980
all 11981
= 3718 3025
imp 11983 89
all 11984
imp 11985 89
+ 4562 387
= 11987 450
imp 11988 11923
imp 11986 11989
all 11990
all 11991
spec 11942 112 11953
spec 11992 17 11993
spec 11982 5 11994
spec 11970 1 11995
mp 290 11996 1207
mp 293 11997 1207
mp 296 11998 1207
mp 204 11961 11999
subst 1113 5 1 12000 2474
subst 1183 1 5 12001 1738
refl 11864
law 12003
subst 11881 5 1 12002 12004
= 1 11894
refl 295
law 12007
subst 12006 295 285 1207 12008
subst 11878 295 11864 12005 12009
subst 11877 285 11864 12010 1207
mp 11865 11875 12011
mp 10990 1207 12012
intro 12013
gen 12014
mp 11863 1207 12015
intro 12016
dne 12017
mp 37 1207 12018
intro 12019
gen 12020
mp 313 1207 12021
intro 12022
dne 12023
intro 12024
mp 321 1207 1207
intro 12026
intro 12027
mp 323 1207 12028
intro 12029
dne 12030
mp 321 12025 12031
intro 12032
mp 226 1207 1207
intro 12034
intro 12035
mp 323 1207 12036
intro 12037
dne 12038
mp 226 12033 12039
intro 12040
mp 324 12041 1207
intro 12042
mp 314 1207 1207
intro 12044
intro 12045
mp 316 1207 12046
intro 12047
dne 12048
mp 314 12043 12049
intro 12050
mp 309 1207 1207
intro 12052
intro 12053
mp 316 1207 12054
intro 12055
dne 12056
mp 309 12051 12057
intro 12058
mp 317 12059 1207
intro 12060
intro 12061
gen 12062
gen 12063
gen 12064
gen 12065
mp 330 11861 12066
intro 12067
s 11876
+ 12069 1
= 12070 11876
imp 12071 89
all 12072
imp 12073 89
spec 181 292 1207
+ 11894 1
= 12076 11876
imp 12077 89
all 12078
imp 12079 89
= 12070 11894
imp 12081 89
all 12082
imp 12083 89
+ 11594 285
s 12085
+ 12086 1
* 388 17
+ 12088 127
= 12087 12089
imp 12090 89
all 12091
imp 12092 89
+ 12089 1
= 12094 5
imp 12095 89
all 12096
imp 12097 89
= 12087 5
imp 12099 89
all 12100
imp 12101 89
imp 12098 12102
imp 12093 12103
* 1749 127
+ 12105 387
s 12106
+ 12107 1
= 12108 17
imp 12109 89
all 12110
imp 12111 89
= 12108 5
imp 12113 89
all 12114
imp 12115 89
imp 108 12116
imp 12112 12117
all 12118
s 292
spec 125 12120 1207
spec 12119 295 12121
spec 12104 292 12122
+ 9266 286
+ 12124 1
= 12125 11894
imp 12126 89
all 12127
imp 12128 89
= 12070 12124
imp 12130 89
all 12131
imp 12132 89
+ 11594 388
= 12087 12134
imp 12135 89
all 12136
imp 12137 89
+ 12134 1
= 12139 5
imp 12140 89
all 12141
imp 12142 89
imp 12143 12102
imp 12138 12144
+ 291 283
spec 12119 12146 12121
spec 12145 295 12147
+ 9266 283
+ 12149 1
= 12150 12124
imp 12151 89
all 12152
imp 12153 89
= 12070 12149
imp 12155 89
all 12156
imp 12157 89
+ 11594 286
= 12087 12159
imp 12160 89
all 12161
imp 12162 89
+ 12159 1
= 12164 5
imp 12165 89
all 12166
imp 12167 89
imp 12168 12102
imp 12163 12169
+ 291 222
spec 12119 12171 12121
spec 12170 12146 12172
= 12120 12171
= 12069 1
imp 12175 12102
spec 110 12120 1207
spec 12176 12171 12177
= 1 12149
addS 291 112
law 12180
refl 12171
law 12182
subst 12179 12171 12120 12181 12183
mp 12174 12178 12184
mp 12158 12173 12185
+ 9266 1
= 12187 9266
imp 12188 89
all 12189
imp 12190 89
+ 11594 1
= 12192 11594
imp 12193 89
all 12194
imp 12195 89
= 1123 5
imp 12197 89
all 12198
imp 12199 89
+ 11594 5
= 12164 12201
imp 12202 89
all 12203
imp 12204 89
imp 12200 12205
imp 12196 12206
+ 12105 1
= 12208 12105
imp 12209 89
all 12210
imp 12211 89
+ 12105 17
+ 12213 1
+ 12105 5
= 12214 12215
imp 12216 89
all 12217
imp 12218 89
imp 108 12219
imp 12212 12220
all 12221
+ 3832 1
= 12223 112
imp 12224 89
all 12225
imp 12226 89
+ 3832 17
+ 12228 1
= 12229 135
imp 12230 89
all 12231
imp 12232 89
imp 108 12233
imp 12227 12234
all 12235
all 12236
spec 144 291 1207
spec 12237 291 12238
spec 12222 222 12239
spec 12207 283 12240
spec 92 291 1207
mp 12191 12241 12242
mp 290 12243 1207
mp 12154 12186 12244
mp 12133 12148 12245
+ 470 1
= 12247 11894
imp 12248 89
all 12249
imp 12250 89
= 12125 470
imp 12252 89
all 12253
imp 12254 89
= 12139 12088
imp 12256 89
all 12257
imp 12258 89
+ 12088 1
= 12260 5
imp 12261 89
all 12262
imp 12263 89
imp 12264 12143
imp 12259 12265
+ 12105 1749
+ 12267 1
= 12268 17
imp 12269 89
all 12270
imp 12271 89
= 12268 5
imp 12273 89
all 12274
imp 12275 89
imp 108 12276
imp 12272 12277
all 12278
spec 125 12146 1207
spec 12279 294 12280
spec 12266 295 12281
* 286 168
+ 12283 1
= 12284 470
imp 12285 89
all 12286
imp 12287 89
= 12125 12283
imp 12289 89
all 12290
imp 12291 89
* 388 222
= 12139 12293
imp 12294 89
all 12295
imp 12296 89
+ 12293 1
= 12298 5
imp 12299 89
all 12300
imp 12301 89
imp 12302 12143
imp 12297 12303
* 283 6
spec 12279 12305 12280
spec 12304 294 12306
= 12146 12305
= 12124 1
imp 12309 12143
spec 110 12146 1207
spec 12310 12305 12311
= 1 12283
mulS 283 5
law 12314
refl 12305
law 12316
subst 12313 12305 12146 12315 12317
mp 12308 12312 12318
mp 12292 12307 12319
= 12298 1792
imp 12321 89
all 12322
imp 12323 89
imp 2959 12324
imp 11593 12325
= 3718 1749
imp 12327 89
all 12328
imp 12329 89
* 1749 17
+ 12331 1
= 12332 4562
imp 12333 89
all 12334
imp 12335 89
imp 108 12336
imp 12330 12337
all 12338
= 3731 112
imp 12340 89
all 12341
imp 12342 89
* 3025 17
+ 12344 1
= 12345 148
imp 12346 89
all 12347
imp 12348 89
imp 108 12349
imp 12343 12350
all 12351
all 12352
spec 157 283 1207
spec 12353 283 12354
spec 12339 6 12355
spec 12326 1 12356
mp 11589 12357 11627
mp 186 12358 1207
mp 12288 12320 12359
mp 12255 12282 12360
= 295 295
spec 12249 17 1207
mp 12362 12363 12008
intro 12364
mp 12251 12361 12365
mp 12129 12246 12366
mp 12084 12123 12367
= 295 292
= 11894 1
imp 12370 12098
spec 110 295 1207
spec 12371 292 12372
= 1 11876
refl 292
law 12375
subst 12374 292 285 1207 12376
subst 12370 285 292 12377 1207
mp 12369 12373 12378
mp 12080 12368 12379
mp 12074 12075 12380
intro 12381
imp 204 89
spec 281 1 1207
spec 280 5 12384
mp 12383 12385 1207
mp 186 12382 12386
intro 12387
dne 12388
intro 12389
intro 12390
intro 12391
gen 12392
gen 12393
gen 12394
gen 12395
gen 12396
gen 12397
mp 305 12068 12398
intro 12399
imp 1183 89
spec 209 5 7923
imp 640 632
spec 206 5 1207
spec 12403 1 12404
mp 200 12405 1207
mp 204 12402 12406
spec 1550 1 1551
subst 1183 1 5 1207 1738
mp 104 12408 12409
mp 108 1207 12410
intro 12411
mp 12401 12407 12412
intro 12413
gen 12414
gen 12415
mp 282 12400 12416
intro 12417
imp 255 89
all 12419
= 11690 17
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 354 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
* 193 5
spec 239 12431 1207
spec 12430 17 12432
imp 362 89
all 12434
imp 12435 89
spec 12434 1 1207
imp 11697 362
* 690 1
+ 12439 5
= 12440 387
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 3067 12445
imp 12446 89
imp 12447 3076
all 12448
= 248 393
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 246 12454
imp 12455 89
= 393 257
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
imp 246 12461
imp 12462 89
imp 12456 12463
all 12464
all 12465
spec 268 112 1207
spec 12466 17 12467
spec 12449 5 12468
spec 12438 1 12469
mp 255 12470 1207
mp 264 12437 12471
intro 12472
mp 12436 1207 12473
intro 12474
gen 12475
mp 12420 12433 12476
intro 12477
dne 12478
gen 12479
gen 12480
gen 12481
mp 275 12418 12482
intro 12483
mp 254 1207 11829
intro 12485
dne 12486
mp 246 1207 12487
mp 252 1207 1207
intro 12489
intro 12490
mp 254 1207 12491
intro 12492
dne 12493
spec 345 1 1207
= 285 1
= 1 11835
subst 12497 248 127 1207 11842
subst 12496 248 257 11843 12498
mp 258 12495 12499
intro 12500
mp 347 1207 12501
intro 12502
gen 12503
mp 251 12494 12504
intro 12505
dne 12506
mp 261 12488 12507
intro 12508
intro 12509
gen 12510
gen 12511
gen 12512
gen 12513
mp 269 12484 12514
intro 12515
= 228 168
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 226 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 238 12526
all 12527
= 7 168
imp 12529 89
all 12530
imp 12531 89
+ 9398 5
= 12533 0
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 12532 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
ind 238
+ 58 0
= 12545 0
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 220 12550
imp 12551 89
spec 12541 0 1207
* 193 0
+ 12554 0
= 12555 0
spec 12547 0 1207
* 6 0
+ 12558 0
= 12559 1
mul0 193
law 12561
add0 12554
law 12563
subst 12560 12554 0 12562 12564
mp 12556 12557 12565
intro 12566
mp 12549 10236 12567
intro 12568
mp 12552 12553 12569
intro 12570
mp 12543 12544 12571
+ 294 5
= 12573 222
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 7716 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
mp 232 1207 1207
intro 12584
intro 12585
mp 234 1207 12586
intro 12587
dne 12588
+ 8809 5
= 12590 283
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 7802 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
= 6 222
imp 12601 89
= 3354 283
imp 12603 89
all 12604
imp 12605 89
+ 294 168
= 12607 222
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12606 12612
imp 12613 89
spec 12598 6 1207
imp 2710 89
= 3360 5
imp 12617 89
all 12618
imp 12619 89
imp 12616 12620
imp 2959 12621
spec 210 6 1207
spec 12622 222 12623
mp 4766 12624 1207
mp 12602 12625 1207
mp 12606 1207 12626
+ 227 6
= 12628 168
spec 12609 1 1207
+ 291 168
= 12631 1
s 228
s 11864
= 12634 193
refl 12633
law 12636
subst 12635 228 17 1207 12637
addS 227 5
law 12639
subst 12632 12633 168 12638 12640
mp 12629 12630 12641
intro 12642
mp 12611 12627 12643
intro 12644
mp 12614 12615 12645
intro 12646
mp 12600 1207 12647
intro 12648
+ 294 0
= 12650 222
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 5610 12655
imp 12656 89
spec 12598 0 1207
spec 220 112 1207
mp 5610 1207 12659
* 222 193
+ 12661 0
= 12662 168
spec 12652 193 1207
+ 12305 0
= 12665 1
+ 227 222
= 12146 1
+ 64 1
+ 64 168
= 12669 12670
= 1 283
subst 10310 6 222 1207 10532
refl 222
law 12674
subst 12672 222 6 12673 12675
+ 58 6
refl 12677
law 12678
subst 12671 6 222 12676 12679
subst 12668 12628 168 12641 12680
mulS 222 1
law 12682
add0 12661
law 12684
subst 12666 12661 12667 12683 12685
subst 12666 12667 168 12681 12686
mp 12663 12664 12687
intro 12688
mp 12654 12660 12689
intro 12690
mp 12657 12658 12691
intro 12692
mp 12600 1207 12693
intro 12694
mp 12602 12649 12695
intro 12696
dne 12697
mp 12600 1207 12698
intro 12699
gen 12700
mp 231 12589 12701
intro 12702
dne 12703
intro 12704
mp 234 1207 12036
intro 12706
dne 12707
mp 226 12705 12708
mp 12583 1207 12709
intro 12710
gen 12711
mp 237 1207 12712
intro 12713
dne 12714
intro 12715
gen 12716
mp 12528 12572 12717
gen 12718
mp 240 12516 12719
intro 12720
imp 97 220
spec 175 0 1207
spec 12722 1 12723
mp 97 12724 1732
gen 12725
mp 221 12721 12726
intro 12727
spec 2972 1 2973
spec 7693 5 12729
spec 3651 1 3652
mp 108 12731 1207
mp 187 12732 1207
mp 186 12730 12733
mp 204 12734 1207
mp 2950 2951 12735
intro 12736
dne 12737
intro 12738
intro 12739
gen 12740
gen 12741
mp 215 12728 12742
intro 12743
mp 192 10176 1207
= 284 112
imp 12746 89
all 12747
imp 12748 89
spec 12747 1 1207
+ 283 5
= 12751 1
= 1 133
refl 135
law 12754
subst 12753 135 17 1207 12755
subst 1102 17 135 12756 1484
= 12751 128
+ 51 1998
+ 112 193
+ 127 6
= 1 12761
= 12761 1
+ 112 216
+ 127 2706
= 12765 1
+ 51 113
+ 51 4365
= 12768 216
spec 1963 1 1964
refl 12767
law 12771
subst 12769 113 1998 12770 12772
+ 127 216
+ 51 128
= 12774 12775
spec 6489 51 6490
spec 12776 1 12777
subst 12766 12767 12759 12773 12778
= 12761 128
refl 12760
law 12781
subst 12780 193 216 8681 12782
subst 12763 12764 12759 12779 12783
subst 12762 12760 12759 12784 12782
+ 1959 1
+ 6223 5
= 12787 1
+ 6223 1
= 12789 12775
spec 8093 112 8094
spec 12790 1 12791
subst 12788 12767 12759 12773 12792
= 12751 13
refl 417
law 12795
subst 12794 222 1959 7090 12796
subst 12752 12786 12759 12793 12797
subst 12752 12759 12760 12785 12798
subst 12758 193 5 9415 12799
subst 12752 135 17 12757 12800
mp 7688 12750 12801
intro 12802
mp 12749 1207 12803
intro 12804
gen 12805
mp 196 12745 12806
intro 12807
dne 12808
mp 7691 1207 12809
intro 12810
= 112 113
= 1 2007
refl 2005
law 12814
subst 12813 2005 17 2011 12815
subst 12812 0 1 10181 12816
subst 1330 25 5 1207 12817
mp 37 1207 12818
intro 12819
dne 12820
mp 7691 1207 12821
intro 12822
mp 192 12811 12823
intro 12824
dne 12825
mp 7691 1207 12826
intro 12827
gen 12828
mp 107 1207 12829
intro 12830
dne 12831
intro 12832
intro 12833
gen 12834
gen 12835
mp 211 12744 12836
intro 12837
imp 186 89
= 8 168
imp 12840 89
all 12841
imp 12842 89
imp 12839 12843
all 12844
imp 206 12845
all 12846
imp 97 89
imp 12848 10209
all 12849
ind 206
mp 97 1207 1732
intro 12852
dne 12853
intro 12854
gen 12855
mp 12850 12851 12856
= 25 222
imp 12858 89
all 12859
imp 12860 89
spec 175 1 1207
spec 174 17 12862
imp 10267 677
spec 12864 1 1207
= 284 6
imp 12866 89
all 12867
imp 12868 89
imp 853 12869
spec 175 17 1207
spec 12870 1 12871
mp 121 12872 1207
subst 2969 193 5 9415 12873
mp 7691 1207 12874
intro 12875
mp 640 12865 12876
mp 632 12863 12877
subst 10263 193 5 9415 12878
mp 12861 1207 12879
intro 12880
gen 12881
mp 196 12745 12882
intro 12883
dne 12884
mp 12843 1207 12885
intro 12886
spec 97 6 1207
subst 10192 0 1 10181 12888
mp 12843 1207 12889
intro 12890
mp 192 12887 12891
intro 12892
dne 12893
intro 12894
gen 12895
intro 12896
gen 12897
mp 12847 12857 12898
mp 207 12838 12899
intro 12900
= 193 0
imp 12902 89
= 6 193
imp 12904 89
all 12905
imp 12906 89
imp 12903 12907
imp 198 12908
all 12909
= 0 0
imp 12911 89
= 0 193
imp 12913 89
all 12914
imp 12915 89
imp 12912 12916
ind 198
mp 12911 1207 2265
intro 12919
dne 12920
intro 12921
mp 12917 12918 12922
= 193 193
spec 12905 1 1207
refl 193
law 12926
mp 12924 12925 12927
intro 12928
intro 12929
intro 12930
gen 12931
mp 12910 12923 12932
mp 199 12901 12933
intro 12934
mp 186 12730 1207
spec 109 5 1735
subst 1113 5 1 1207 2474
mp 1183 12937 12938
mp 204 12936 12939
mp 2950 2951 12940
intro 12941
intro 12942
gen 12943
gen 12944
mp 190 12935 12945
intro 12946
nz 1
law 12948
+ 5 193
= 12950 2717
+ 1 6
= 12952 2909
= 6 0
imp 12953 12954
+ 1 168
= 12956 13
= 168 5
imp 12957 12958
all 12959
spec 46 193 1207
spec 12960 0 12961
spec 12955 5 12962
+ 17 6
= 12964 1
= 1 2005
refl 2717
law 12967
subst 12966 2717 5 2721 12968
subst 8639 5 2717 12969 1207
+ 17 2706
= 12971 1
+ 17 216
= 12973 8648
spec 6332 51 6333
spec 12974 1 12975
subst 12972 7549 8636 8646 12976
= 12964 25
refl 12950
law 12979
subst 12978 193 216 8681 12980
subst 12965 7548 8636 12977 12981
subst 12965 8636 7 8658 12982
subst 12965 7 2717 12970 12983
mp 12951 12963 12984
mp 12902 12949 12985
mp 89 1207 12986
intro 12987
gen 12988
mp 179 1207 12989
intro 12990
dne 12991
intro 12992
gen 12993
mp 182 12947 12994
intro 12995
spec 10542 1 1207
+ 222 5
= 12998 193
= 1 135
refl 25
law 13001
subst 13000 25 5 1207 13002
subst 1113 5 25 13003 2474
= 12998 1
+ 51 42
s 25
s 135
= 1 13008
= 13008 1
+ 42 51
+ 5 112
+ 13012 51
= 13013 1
+ 1 1957
spec 7550 17 7552
+ 1 1997
+ 5 2002
= 13018 8
refl 13017
law 13020
subst 13019 1997 1957 2001 13021
+ 13012 1
= 13023 6330
spec 22 17 6031
spec 13024 51 13025
subst 13014 13017 13015 13022 13026
subst 13014 13015 13006 13016 13027
s 42
= 1 13013
+ 42 0
s 13031
+ 13012 0
s 13033
= 13034 193
add0 42
law 13036
refl 13032
law 13038
subst 13035 13031 42 13037 13039
addS 42 0
law 13041
subst 13014 13032 13029 13040 13042
refl 13011
law 13044
subst 13030 13011 13029 13043 13045
= 13008 193
spec 1999 1 2000
refl 13007
law 13049
subst 13047 25 42 13048 13050
subst 13010 13029 13011 13046 13051
subst 13010 13011 13006 13028 13052
subst 13009 13007 13006 13053 13050
+ 1959 5
= 13055 1
+ 51 135
= 13057 216
refl 8648
law 13059
subst 13058 25 42 13048 13060
= 12786 12767
spec 8093 17 8094
spec 13062 1 13063
subst 13056 8648 13006 13061 13064
= 12998 13
refl 169
law 13067
subst 13066 168 1957 2021 13068
subst 13005 8647 13006 13065 13069
subst 13005 13006 13007 13054 13070
subst 12999 25 5 13004 13071
mp 170 12997 13072
intro 13073
mp 10544 1207 13074
intro 13075
gen 13076
mp 107 1207 13077
intro 13078
dne 13079
intro 13080
gen 13081
gen 13082
mp 176 12996 13083
intro 13084
spec 130 1 1207
+ 113 5
= 13087 18
= 6795 113
= 4365 112
imp 13089 13090
= 4237 8
= 4236 5
imp 13092 13093
all 13094
spec 40 113 1207
spec 13095 17 13096
spec 13091 5 13097
+ 4365 17
= 13099 1
+ 1 13012
+ 133 5
= 1 13102
= 13102 1
+ 17 127
+ 13105 5
= 13106 1
+ 5 1998
spec 32 112 6348
+ 17 4365
= 13110 25
refl 6330
law 13112
subst 13111 113 1998 12770 13113
+ 13105 1
+ 17 128
= 13115 13116
spec 5988 112 5989
spec 13117 1 13118
subst 13107 6330 13108 13114 13119
subst 13107 13108 13101 13109 13120
= 13102 13
spec 1963 5 1964
refl 159
law 13124
subst 13122 135 13012 13123 13125
subst 13104 13023 13101 13121 13126
subst 13103 159 13101 13127 13125
+ 1998 5
+ 5 127
+ 13130 17
= 13131 1
+ 1 135
+ 5 133
= 13134 8
refl 13133
law 13136
subst 13135 135 13012 13123 13137
+ 13130 1
= 13139 6498
spec 22 112 6031
spec 13140 5 13141
subst 13132 13133 13101 13138 13142
= 13099 42
refl 13087
law 13145
subst 13144 113 1998 12770 13146
subst 13100 13129 13101 13143 13147
subst 13100 13101 159 13128 13148
subst 13100 159 18 1207 13149
mp 13088 13098 13150
mp 114 13086 13151
intro 13152
mp 132 1207 13153
intro 13154
gen 13155
mp 162 1207 13156
intro 13157
dne 13158
intro 13159
gen 13160
gen 13161
gen 13162
mp 167 13085 13163
intro 13164
* 285 112
+ 13166 1
= 13167 146
imp 13168 89
all 13169
imp 13170 89
* 387 127
+ 13172 1
= 13173 13166
imp 13174 89
all 13175
imp 13176 89
+ 2864 1949
+ 13166 13178
= 13179 146
spec 13175 13178 1207
+ 3123 64
+ 13172 13182
= 13183 497
= 1 5874
refl 769
law 13186
subst 13185 769 127 1207 13187
subst 5426 127 769 13188 5428
* 5874 5
+ 3123 13190
+ 13172 13191
* 5874 1
= 13192 13193
= 1 4365
refl 113
law 13196
subst 13195 113 17 1207 13197
subst 1102 17 113 13198 1484
= 13192 1
+ 2864 989
+ 1873 13201
+ 64 13202
* 769 113
* 5874 4365
= 1 13205
= 13205 1
+ 5 285
* 13208 1998
+ 17 387
* 13210 13130
= 13211 1
+ 64 2864
+ 1873 989
+ 13213 13214
+ 6729 3123
+ 513 2998
+ 13216 13217
= 13218 1
+ 2864 13214
+ 64 13220
+ 3123 13217
+ 6729 13222
= 13223 6746
+ 3123 5958
+ 513 8078
= 13225 13226
spec 9085 1873 9086
spec 13227 989 13228
refl 13221
law 13230
subst 13224 13220 13202 13229 13231
+ 13216 1
+ 6729 8078
= 13233 13234
spec 6862 2864 6863
spec 13235 13214 13236
subst 13219 13221 13203 13232 13237
* 5 1998
* 285 1998
+ 13239 13240
* 17 13130
* 387 13130
+ 13242 13243
= 13244 1
+ 13213 13240
+ 13216 13243
= 13247 13233
= 13243 1
+ 1986 13166
+ 2221 13172
= 13251 1
+ 1873 13166
+ 513 13172
= 13254 5958
spec 6563 112 6564
refl 13253
law 13257
subst 13255 13166 989 13256 13258
+ 1 13172
= 13251 13260
refl 13250
law 13262
subst 13261 1986 1873 6565 13263
subst 13252 13253 13214 13259 13264
* 387 8
+ 2221 6562
= 13266 13267
* 393 8
* 393 5
+ 13270 9229
= 13269 13271
all 13272
spec 74 285 1207
spec 13273 1 13274
spec 13268 112 13275
subst 13249 13250 13214 13265 13276
refl 13246
law 13278
subst 13248 13240 13214 13277 13279
+ 1 13243
= 13244 13281
= 13242 1
+ 59 2864
+ 69 3123
= 13285 8927
refl 13284
law 13287
subst 13286 59 64 8138 13288
spec 6097 1 6098
spec 72 112 13290
subst 13283 13284 13213 13289 13291
refl 13241
law 13293
subst 13282 13239 13213 13292 13294
subst 13245 13246 13215 13280 13295
* 13210 1
+ 70 6562
= 13297 13298
* 135 1
+ 606 59
= 13300 13301
all 13302
spec 80 5 1207
spec 13303 285 13304
spec 13299 1998 13305
subst 13212 13241 13215 13296 13306
subst 13212 13215 13203 13238 13307
* 13208 113
* 13210 4365
= 13310 13297
refl 13309
law 13312
subst 13311 113 1998 12770 13313
* 1 4365
= 13205 13315
spec 6185 5 6186
refl 13204
law 13318
subst 13316 769 13208 13317 13319
subst 13207 13309 13209 13314 13320
subst 13207 13209 13203 13308 13321
subst 13206 13204 13203 13322 13319
+ 1873 2864
+ 64 13324
+ 989 13325
+ 513 3123
+ 6729 13327
+ 2998 13328
= 13329 1
+ 989 13324
+ 64 13331
+ 2998 13327
+ 6729 13333
= 13334 6746
= 13333 1
+ 989 2864
+ 1873 13337
+ 2998 3123
+ 513 13339
= 13340 5958
+ 2998 1
+ 1 2998
= 13342 13343
spec 15 989 1207
spec 13344 2864 13345
refl 13338
law 13347
subst 13341 13337 13201 13346 13348
+ 2998 5958
+ 513 13342
= 13350 13351
+ 3033 8
+ 3033 1
+ 5 13354
= 13353 13355
all 13356
spec 34 989 1207
spec 13357 1873 13358
spec 13352 2864 13359
subst 13336 13338 13202 13349 13360
refl 13332
law 13362
subst 13335 13331 13202 13361 13363
+ 2998 6746
+ 6729 13342
= 13365 13366
spec 13357 64 13358
spec 13367 13324 13368
subst 13330 13332 13203 13364 13369
* 769 1
+ 2864 13371
+ 989 13372
+ 2998 13191
= 13374 13342
= 13191 1
+ 64 1873
+ 2864 13377
+ 6729 513
+ 3123 13379
= 13380 1
+ 2864 1873
+ 64 13382
+ 3123 513
+ 6729 13384
= 13385 6746
spec 8928 1873 8929
refl 13383
law 13388
subst 13386 13382 13324 13387 13389
+ 3123 6746
= 13391 13234
spec 9085 64 9086
spec 13392 1873 13393
subst 13381 13383 13325 13390 13394
= 13191 8078
= 13190 1
* 13208 1
* 13210 5
= 13399 1
+ 59 1986
+ 69 2221
= 13402 1
+ 64 1986
+ 6729 2221
= 13405 6746
refl 13404
law 13407
subst 13406 1986 1873 6565 13408
= 13402 6569
refl 13401
law 13411
subst 13410 59 64 8138 13412
subst 13403 13404 13377 13409 13413
spec 13299 1 13305
subst 13400 13401 13377 13414 13415
= 13190 64
refl 13371
law 13418
subst 13417 769 13208 13317 13419
subst 13397 13398 13377 13416 13420
refl 13372
law 13422
subst 13396 13371 13377 13421 13423
subst 13376 13378 13325 13395 13424
refl 13373
law 13426
subst 13375 13372 13325 13425 13427
+ 1 13191
= 13192 13429
+ 13166 13372
refl 13431
law 13432
subst 13430 13166 989 13256 13433
subst 13200 13373 13326 13428 13434
subst 13200 13326 13203 13370 13435
subst 13200 13203 13204 13323 13436
subst 13194 113 17 13199 13437
subst 13184 769 127 13189 13438
mp 13180 13181 13439
intro 13440
mp 13177 1207 13441
intro 13442
gen 13443
mp 116 1207 13444
intro 13445
dne 13446
mp 13171 1207 13447
intro 13448
gen 13449
mp 131 1207 13450
intro 13451
dne 13452
intro 13453
intro 13454
gen 13455
gen 13456
gen 13457
gen 13458
mp 158 13165 13459
intro 13460
+ 285 112
+ 13462 1
= 13463 133
imp 13464 89
all 13465
imp 13466 89
+ 387 127
+ 13468 1
= 13469 13462
imp 13470 89
all 13471
imp 13472 89
+ 13462 8
= 13474 133
spec 13471 8 1207
+ 13468 18
= 13477 1998
+ 5874 1
= 13477 13479
= 13477 1
+ 112 285
+ 5 13482
+ 1 13483
+ 769 113
+ 5874 4365
= 1 13486
= 13486 1
+ 13208 1998
+ 13210 13130
= 13490 1
+ 1 13482
+ 5 13492
spec 32 13482 6348
+ 285 1998
+ 5 13495
+ 387 13130
+ 17 13497
= 13498 25
= 13497 1
+ 1 13462
+ 5 13468
= 13502 8
spec 6185 112 6186
refl 13501
law 13505
subst 13503 13462 13482 13504 13506
+ 387 8
+ 5 1396
= 13508 13509
+ 393 8
+ 5 2229
= 13511 13512
all 13513
spec 34 285 1207
spec 13514 1 13515
spec 13510 112 13516
subst 13500 13501 13492 13507 13517
refl 13496
law 13519
subst 13499 13495 13492 13518 13520
+ 13210 1
+ 17 1396
= 13522 13523
spec 5988 285 5989
spec 13524 1998 13525
subst 13491 13496 13493 13521 13526
subst 13491 13493 13484 13494 13527
+ 13208 113
+ 13210 4365
= 13530 13522
refl 13529
law 13532
subst 13531 113 1998 12770 13533
+ 1 4365
= 13486 13535
refl 13485
law 13537
subst 13536 769 13208 13317 13538
subst 13488 13529 13489 13534 13539
subst 13488 13489 13484 13528 13540
subst 13487 13485 13484 13541 13538
+ 13482 13
+ 127 387
+ 13544 6040
= 13545 1
+ 1 13208
+ 112 13547
+ 5 13210
+ 127 13549
= 13550 1
+ 112 13208
+ 1 13552
+ 127 13210
+ 5 13554
= 13555 8
+ 127 25
= 13557 13116
spec 6489 5 6490
spec 13558 285 13559
refl 13553
law 13561
subst 13556 13552 13483 13560 13562
spec 6499 13208 6500
subst 13551 13553 13484 13563 13564
+ 285 13
+ 112 13566
+ 387 6040
+ 127 13568
= 13569 128
= 13568 1
+ 1 769
+ 5 5874
= 13573 8
refl 13572
law 13575
subst 13574 769 13208 13317 13576
spec 13510 5 13516
subst 13571 13572 13547 13577 13578
refl 13567
law 13580
subst 13570 13566 13547 13579 13581
+ 13544 1
+ 127 1396
= 13583 13584
+ 769 1
= 13586 6486
all 13587
spec 23 112 1207
spec 13588 285 13589
spec 13585 13 13590
subst 13546 13567 13548 13582 13591
subst 13546 13548 13484 13565 13592
+ 13482 8
+ 13544 18
= 13595 13583
refl 13594
law 13597
subst 13596 8 13 6290 13598
+ 1 18
= 13477 13600
refl 13474
law 13602
subst 13601 13462 13482 13504 13603
subst 13481 13594 13543 13599 13604
subst 13481 13543 13484 13593 13605
subst 13481 13484 13485 13542 13606
subst 13480 113 17 13199 13607
subst 13478 769 127 13189 13608
mp 13475 13476 13609
intro 13610
mp 13473 1207 13611
intro 13612
gen 13613
mp 116 1207 13614
intro 13615
dne 13616
mp 13467 1207 13617
intro 13618
gen 13619
mp 131 1207 13620
intro 13621
dne 13622
intro 13623
intro 13624
gen 13625
gen 13626
gen 13627
gen 13628
mp 145 13461 13629
intro 13630
= 6497 17
spec 10456 8 1207
+ 285 18
= 13634 1
= 13634 13
= 1 4236
subst 13637 4365 112 1207 4372
refl 112
law 13639
subst 1223 112 4365 13638 13640
+ 1 13130
+ 4236 5
= 1 13643
= 13643 1
+ 4552 5
= 13646 1
+ 5 1947
spec 32 127 6348
+ 17 769
= 13650 25
spec 6255 1 6256
refl 6498
law 13653
subst 13651 128 1947 13652 13654
+ 4552 1
+ 17 1289
= 13656 13657
spec 5988 127 5989
spec 13658 1 13659
subst 13647 6498 13648 13655 13660
subst 13647 13648 13642 13649 13661
= 13643 13
spec 6255 5 6256
refl 6795
law 13665
subst 13663 4365 13130 13664 13666
subst 13645 13139 13642 13662 13667
subst 13644 6795 13642 13668 13666
+ 127 13
+ 285 6040
= 13671 1
+ 5 4236
= 13673 8
refl 13535
law 13675
subst 13674 4365 13130 13664 13676
all 13510
spec 34 127 1207
spec 13678 1 13679
spec 6488 5 13680
subst 13672 13535 13642 13677 13681
= 13634 1289
refl 6497
law 13684
subst 13683 8 13 6290 13685
subst 13635 13670 13642 13682 13686
subst 13635 13642 6795 13669 13687
subst 13636 4365 112 13641 13688
subst 13635 113 17 13199 13689
mp 13632 13633 13690
intro 13691
mp 10458 1207 13692
intro 13693
gen 13694
mp 116 1207 13695
intro 13696
dne 13697
mp 1517 1207 13698
intro 13699
gen 13700
mp 116 1207 13701
intro 13702
dne 13703
intro 13704
intro 13705
gen 13706
gen 13707
gen 13708
mp 126 13631 13709
intro 13710
= 2717 1
spec 106 0 1207
= 2005 1
subst 13714 5 1 1207 2721
mp 13712 13713 13715
intro 13716
intro 13717
gen 13718
gen 13719
mp 111 13711 13720
intro 13721
= 2927 193
spec 100 51 1207
= 1 6
subst 13725 193 216 8681 12927
subst 8667 216 193 13726 8665
mp 13723 13724 13727
intro 13728
gen 13729
mp 103 13722 13730
intro 13731
spec 95 1 1207
spec 3 1 1207
mp 3 13733 13734
intro 13735
gen 13736
mp 98 13732 13737
intro 13738
= 2909 1
spec 90 0 1207
mp 13740 13741 8671
intro 13742
gen 13743
mp 93 13739 13744
intro 13745
* 69 193
* 5 193
* 17 13748
= 13747 13749
imp 84 13750
all 13751
* 59 0
* 1 0
* 5 13754
= 13753 13755
ind 84
* 69 0
= 13758 1
= 1671 70
= 1 1709
mul0 1
law 13762
refl 13754
law 13764
subst 13761 13754 0 13763 13765
refl 1709
law 13767
subst 13760 0 13754 13766 13768
= 1 1671
subst 13770 1709 0 1719 13768
subst 2256 1709 13755 13769 13771
mul0 59
law 13773
subst 13759 0 13755 13772 13774
mp 13756 13757 13775
* 662 6
= 13777 1
+ 82 69
* 662 5
+ 13780 662
= 13781 1
+ 83 69
+ 9337 662
= 13784 1
+ 59 5
* 17 13786
+ 69 17
* 112 13788
= 13789 606
* 17 6
= 1 13791
mulS 5 1
law 13793
refl 13748
law 13795
subst 13792 13748 13786 13794 13796
refl 13787
law 13798
subst 13790 13786 13748 13797 13799
= 1 13789
+ 69 1
* 112 13802
+ 9337 606
= 13803 13804
spec 6926 59 6927
spec 13805 5 13806
subst 13801 13787 13783 13807 13799
subst 13785 13787 13749 13800 13808
= 13781 8441
refl 13779
law 13811
subst 13810 82 83 1207 13812
subst 13782 13783 13749 13809 13813
mulS 69 1
law 13815
subst 13778 13779 13749 13814 13816
intro 13817
gen 13818
mp 13752 13776 13819
gen 13820
gen 13821
mp 87 13746 13822
intro 13823
+ 112 17
* 13825 5
= 13826 1
* 1 18
* 5 13825
= 13829 1
+ 8046 64
+ 2864 6729
= 13832 1
+ 70 64
+ 148 6729
+ 148 1
= 13835 13836
spec 66 1 1207
spec 65 5 13838
refl 13834
law 13840
subst 13837 64 59 13839 13841
+ 1 6729
= 13832 13843
spec 65 17 13838
refl 13831
law 13846
subst 13844 8046 70 13845 13847
subst 13833 13834 77 13842 13848
* 5 113
+ 2864 59
= 13850 13851
spec 73 17 2356
spec 13852 5 13853
subst 13830 13831 77 13849 13854
* 13825 1
* 1 13825
= 13856 13857
spec 66 18 1207
spec 13858 1 13859
subst 13827 13828 77 13855 13860
gen 13861
gen 13862
gen 13863
mp 81 13824 13864
intro 13865
* 17 12950
* 17 193
+ 69 13868
= 13867 13869
imp 72 13870
all 13871
* 5 2909
+ 59 1709
= 13873 13874
ind 72
* 17 2717
= 13877 1
= 69 1
+ 59 0
+ 69 0
= 13881 13802
refl 13880
law 13883
subst 13882 0 1709 13771 13884
= 1 13881
add0 59
law 13887
subst 13886 13880 59 13888 13884
subst 13879 13880 13874 13885 13889
= 13877 70
refl 13873
law 13892
subst 13891 2909 1 8671 13893
subst 13878 59 13874 13890 13894
mp 13875 13876 13895
* 112 12964
= 13897 1
* 17 9
s 18
* 112 13900
= 13901 1
+ 68 17
* 112 18
+ 13904 112
= 13905 1
+ 71 17
+ 662 148
+ 13908 112
= 13909 1
+ 70 17
+ 69 13911
+ 148 112
+ 662 13913
= 13914 1088
* 112 6
= 1 13916
mulS 17 1
law 13918
refl 13868
law 13920
subst 13917 13868 13911 13919 13921
refl 13912
law 13923
subst 13915 13911 13868 13922 13924
+ 13908 1
+ 662 13836
= 13926 13927
+ 1277 5
+ 13929 1
+ 1277 8
= 13930 13931
all 13932
spec 23 69 1207
spec 13933 70 13934
spec 13928 17 13935
subst 13910 13912 13869 13925 13936
= 13905 1998
refl 13903
law 13939
subst 13938 68 71 1207 13940
subst 13906 13907 13869 13937 13941
mulS 17 8
law 13943
subst 13902 13903 13869 13942 13944
= 13897 606
addS 5 1
law 13947
refl 13867
law 13949
subst 13946 12950 9 13948 13950
subst 13898 13899 13869 13945 13951
intro 13952
gen 13953
mp 13872 13896 13954
gen 13955
gen 13956
mp 75 13866 13957
intro 13958
= 13748 12431
imp 65 13960
all 13961
= 13754 48
ind 65
= 1709 1
* 0 5
= 1 13966
spec 49 1 1207
refl 48
law 13969
subst 13967 48 0 13968 13970
subst 13965 0 48 13971 13763
mp 13963 13964 13972
= 13791 1
= 13788 1
+ 64 5
* 6 17
= 1 13977
spec 62 1 1207
spec 61 5 13979
refl 12431
law 13981
subst 13978 12431 13976 13980 13982
= 13788 42
refl 13786
law 13985
subst 13984 59 64 1207 13986
subst 13975 13976 12431 13983 13987
subst 13974 13786 12431 13988 13794
intro 13989
gen 13990
mp 13962 13973 13991
gen 13992
mp 67 13959 13993
intro 13994
* 6 193
+ 13748 193
= 13996 13997
imp 61 13998
all 13999
+ 13754 0
= 12554 14001
ind 61
= 12558 1
+ 1709 0
= 1 14005
add0 13754
law 14007
refl 14001
law 14009
subst 14006 14001 13754 14008 14010
subst 2256 13754 14001 14011 13766
subst 14004 0 14001 14012 12562
mp 14002 14003 14013
* 168 6
= 14015 1
+ 8892 168
= 14017 1
+ 60 6
+ 69 5
+ 14020 168
= 14021 1
+ 60 5
s 14023
+ 14020 17
s 14025
= 14026 1
+ 13786 1
s 14028
+ 13788 5
s 14030
= 14031 1
+ 13786 193
+ 13788 6
= 14034 12952
refl 14033
law 14036
subst 14035 13786 13748 13797 14037
= 1 14034
addS 13786 1
law 14040
subst 14039 14033 14029 14041 14037
subst 14032 14033 13997 14038 14042
= 14026 193
+ 14020 1
+ 13802 5
= 14045 14046
+ 752 1
+ 1088 5
= 14048 14049
all 14050
spec 29 59 1207
spec 14051 1 14052
spec 14047 5 14053
refl 14024
law 14055
subst 14044 14023 14028 14054 14056
subst 14027 14029 13997 14043 14057
addS 60 5
law 14059
subst 14022 14024 13997 14058 14060
= 14017 12956
subst 14062 58 60 1207 12679
subst 14018 14019 13997 14061 14063
mulS 6 1
law 14065
subst 14016 12677 13997 14064 14066
intro 14067
gen 14068
mp 14000 14014 14069
gen 14070
mp 63 13995 14071
intro 14072
* 51 193
= 14074 193
imp 56 14075
all 14076
* 51 0
= 14078 0
ind 56
mul0 51
law 14081
mp 14079 14080 14082
* 51 6
= 14084 1
+ 55 51
+ 372 51
= 14087 1
+ 55 0
s 14089
+ 372 0
s 14091
= 14092 1
s 55
= 373 193
refl 14094
law 14096
subst 14095 55 1 1207 14097
= 14092 193
add0 55
law 14100
refl 14090
law 14102
subst 14099 14089 55 14101 14103
subst 14093 14094 193 14098 14104
addS 55 0
law 14106
subst 14088 14090 193 14105 14107
mulS 51 1
law 14109
subst 14085 14086 193 14108 14110
intro 14111
gen 14112
mp 14077 14083 14113
mp 57 14073 14114
intro 14115
= 2337 1
+ 13754 1
+ 1709 5
= 14119 1
= 14119 13
refl 14118
law 14122
subst 14121 13754 0 13763 14123
subst 14120 2 1 13734 14124
mulS 1 0
law 14126
subst 14117 14118 1 14125 14127
gen 14128
mp 54 14116 14129
intro 14130
* 0 193
= 14132 0
imp 49 14133
all 14134
* 0 0
= 14136 0
ind 49
mul0 0
law 14139
mp 14137 14138 14140
= 2697 1
+ 48 0
+ 13966 0
= 14144 1
add0 48
law 14146
subst 14145 48 0 1207 14147
mulS 0 1
law 14149
subst 14142 14143 0 14148 14150
intro 14151
gen 14152
mp 14135 14141 14153
mp 50 14131 14154
intro 14155
= 113 25
imp 14157 10990
= 128 8
= 127 5
imp 14159 14160
all 14161
spec 40 17 1207
spec 14162 5 14163
spec 14158 1 14164
= 135 1
= 13012 1
spec 14 5 8664
subst 14167 13 8 14168 1207
subst 14166 42 8 14169 13048
mp 36 14165 14170
intro 14171
gen 14172
gen 14173
gen 14174
mp 47 14156 14175
intro 14176
+ 17 193
= 14178 12950
imp 14179 37
imp 38 14180
all 14181
= 2717 2909
imp 14183 104
ind 38
subst 13714 2909 1 8671 1207
subst 1549 2717 1 14186 12969
intro 14187
mp 14184 14185 14188
= 13007 9
inj 25 8
law 14191
+ 112 6
= 14193 1
subst 14194 12950 9 13948 1207
= 1 14193
addS 17 1
law 14197
refl 14178
law 14199
subst 14196 14178 13007 14198 14200
subst 13010 14178 9 14195 14201
mp 14190 14192 14202
mp 36 1207 14203
intro 14204
intro 14205
gen 14206
mp 14182 14189 14207
gen 14208
gen 14209
mp 41 14177 14210
intro 14211
+ 112 18
= 14213 1
+ 13825 5
= 14215 1
+ 6040 1
+ 17 112
+ 14218 1
= 14219 6773
spec 5988 17 5989
spec 14220 1 14221
= 14215 13
spec 1999 5 2000
refl 19
law 14225
subst 14223 18 6040 14224 14226
subst 14216 14217 31 14222 14227
= 1 14215
+ 13825 1
= 14230 6772
spec 6797 5 6798
spec 14231 1 14232
subst 14229 19 20 14233 14226
subst 14214 19 31 14228 14234
gen 14235
gen 14236
gen 14237
mp 35 14212 14238
intro 14239
+ 17 13
+ 135 17
= 1 14242
spec 6797 1 6798
spec 5987 5 14244
refl 26
law 14246
subst 14243 26 14241 14245 14247
= 14213 113
refl 20
law 14250
subst 14249 8 13 6290 14251
subst 14214 14241 26 14248 14252
subst 14216 20 26 14253 14233
gen 14254
gen 14255
gen 14256
mp 30 14240 14257
intro 14258
+ 18 193
+ 17 12950
= 14260 14261
imp 21 14262
all 14263
+ 8 0
+ 5 2909
= 14265 14266
ind 21
+ 18 0
= 14269 1
= 18 25
= 1 2717
refl 2909
law 14273
subst 14272 2909 1 8671 14274
refl 8
law 14276
subst 14271 1 2909 14275 14277
add0 8
law 14279
subst 14270 8 14266 14278 14280
mp 14267 14268 14281
+ 13825 6
= 14283 1
s 19
s 14215
= 14286 1
s 20
s 14213
= 14289 1
+ 17 9
+ 112 13900
= 14292 113
= 1 12964
subst 14294 12950 9 13948 12980
refl 14291
law 14296
subst 14293 9 12950 14295 14297
= 1 14292
addS 17 8
law 14300
subst 14299 14291 14288 14301 14297
subst 14290 14291 14261 14298 14302
= 14286 193
refl 14285
law 14305
subst 14304 19 20 1207 14306
subst 14287 14288 14261 14303 14307
addS 18 1
law 14309
subst 14284 14285 14261 14308 14310
intro 14311
gen 14312
mp 14264 14282 14313
gen 14314
gen 14315
mp 24 14259 14316
intro 14317
= 12950 8631
imp 14 14319
all 14320
= 2909 2
ind 14
+ 0 5
= 1 14324
refl 2
law 14326
subst 14325 2 1 13734 14327
subst 13712 1 2 14328 8671
mp 14322 14323 14329
= 13900 1
s 13
= 1 8634
spec 11 1 1207
spec 10 5 14334
subst 14333 8631 14332 14335 8683
= 13900 193
refl 9
law 14338
subst 14337 8 13 1207 14339
subst 14331 14332 8631 14336 14340
subst 12965 9 8631 14341 13948
intro 14342
gen 14343
mp 14321 14330 14344
gen 14345
mp 16 14318 14346
intro 14347
+ 6 193
s 12950
= 14349 14350
imp 10 14351
all 14352
+ 193 0
= 14354 8668
ind 10
+ 6 0
= 14357 1
subst 12904 1 2909 14275 12927
add0 193
law 14360
subst 14358 193 8668 14359 14361
mp 14355 14356 14362
+ 168 6
= 14364 1
s 7
s 8637
= 14367 1
s 9
s 13900
= 14370 193
refl 14369
law 14372
subst 14371 9 12950 14295 14373
= 14367 193
refl 14366
law 14376
subst 14375 7 9 1207 14377
subst 14368 14369 14350 14374 14378
addS 6 1
law 14380
subst 14365 14366 14350 14379 14381
intro 14382
gen 14383
mp 14353 14363 14384
gen 14385
mp 12 14348 14386
intro 14387
+ 0 193
= 14389 193
imp 3 14390
all 14391
+ 0 0
= 14393 0
ind 3
add0 0
law 14396
mp 14394 14395 14397
+ 0 6
= 14399 1
s 2
s 14324
= 14402 193
refl 14401
law 14404
subst 14403 2 1 1207 14405
addS 0 1
law 14407
subst 14400 14401 193 14406 14408
intro 14409
gen 14410
mp 14392 14398 14411
mp 4 14388 14412"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))))) :=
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
