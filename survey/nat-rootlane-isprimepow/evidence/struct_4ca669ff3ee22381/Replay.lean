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
= 17 15
imp 153 5
all 154
imp 155 5
= 1 14
imp 156 157
= 3 14
imp 159 157
= 17 16
imp 161 5
all 162
imp 163 5
= 36 9
imp 165 5
all 166
imp 167 5
= 57 81
imp 169 5
all 170
imp 171 5
* 0 16
s 173
+ 174 1
= 175 87
imp 176 5
all 177
imp 178 5
+ 92 173
= 71 180
imp 181 5
all 182
imp 183 5
imp 184 5
imp 179 185
imp 186 5
imp 80 187
imp 172 188
all 189
all 190
+ 107 1
s 71
* 193 0
s 194
= 192 195
imp 196 5
all 197
imp 198 5
* 1 195
+ 200 9
= 3 201
imp 202 5
all 203
imp 204 5
imp 205 5
imp 199 206
imp 207 5
imp 208 5
imp 191 209
imp 210 5
imp 211 5
imp 55 212
imp 213 5
imp 214 5
all 215
imp 216 5
imp 217 5
all 218
imp 219 5
= 2 71
imp 221 5
all 222
imp 223 5
+ 193 1
= 225 173
imp 226 5
all 227
imp 228 5
imp 229 5
imp 224 230
imp 231 5
imp 232 5
imp 220 233
imp 234 5
imp 235 5
all 236
imp 237 5
imp 168 238
imp 164 239
imp 240 5
imp 160 241
imp 242 5
imp 243 5
imp 158 244
imp 245 5
+ 3 1
= 247 0
imp 248 5
all 249
imp 250 5
imp 246 251
all 252
v n7
= 57 254
imp 255 5
all 256
imp 257 5
imp 258 101
all 259
all 260
* 105 0
s 262
= 192 263
imp 264 5
all 265
imp 266 5
* 1 263
+ 268 9
= 3 269
imp 270 5
all 271
imp 272 5
imp 273 5
imp 267 274
imp 275 5
imp 276 5
imp 261 277
imp 278 5
imp 279 5
imp 55 280
imp 281 5
imp 282 5
all 283
imp 284 5
imp 285 5
all 286
imp 287 5
= 9 1
imp 288 289
all 290
= 17 0
imp 292 5
all 293
imp 294 5
= 22 3
imp 296 5
all 297
imp 298 5
= 1 0
imp 28 300
imp 299 301
all 302
imp 303 5
imp 295 304
imp 305 5
imp 306 5
imp 291 307
imp 308 5
imp 309 5
imp 13 310
imp 311 5
imp 312 5
all 313
imp 314 5
imp 315 5
imp 40 316
imp 317 5
imp 318 5
imp 253 319
imp 320 5
imp 321 5
all 322
imp 323 5
imp 152 324
imp 324 152
imp 326 5
imp 325 327
imp 328 5
all 329"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
imp 186 89
imp 894 204
all 895
all 896
= 217 112
imp 898 89
all 899
imp 900 89
= 113 51
imp 902 89
all 903
imp 904 89
imp 905 191
= 5 0
imp 907 191
* 5 747
s 909
+ 910 1
= 911 258
imp 912 89
all 913
imp 914 89
+ 263 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 251 923
imp 740 924
all 925
all 926
imp 927 834
imp 928 89
imp 929 89
imp 232 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
* 5 127
= 722 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 337 944
imp 945 89
imp 946 89
imp 938 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 298 952
imp 901 953
imp 954 89
imp 908 955
imp 956 89
imp 957 89
imp 906 958
imp 959 89
imp 960 952
imp 298 961
imp 901 962
all 963
all 964
all 965
= 70 5
imp 967 89
all 968
imp 969 89
imp 192 108
imp 970 971
all 972
all 973
* 5 569
s 975
+ 976 1
= 977 258
imp 978 89
all 979
imp 980 89
+ 263 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 251 989
imp 236 990
all 991
all 992
= 722 219
imp 994 89
all 995
imp 996 89
+ 224 112
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 993 1006
imp 1007 89
imp 1008 89
imp 232 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
= 1 51
imp 1017 1018
all 1019
all 1020
= 722 859
imp 1022 89
all 1023
imp 1024 89
+ 864 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 853 1034
imp 1035 89
imp 1036 89
imp 232 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 576
imp 1046 89
all 1047
imp 1048 89
imp 1049 924
all 1050
all 1051
* 620 5
s 1053
= 722 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 112
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
imp 1067 89
imp 1052 1068
imp 1069 89
imp 1070 89
imp 232 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
* 1 112
= 5 1080
imp 1081 89
imp 1079 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1045 1087
all 1088
all 1089
all 1090
= 619 1054
imp 1092 89
all 1093
imp 1094 89
+ 1059 127
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 1052 1104
imp 1105 89
imp 1106 89
imp 232 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1079 104
imp 1115 1116
all 1117
all 1118
all 1119
all 1120
* 5 780
s 1122
+ 1123 1
= 1124 258
imp 1125 89
all 1126
imp 1127 89
+ 263 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 251 1136
imp 740 1137
all 1138
all 1139
imp 1140 834
imp 1141 89
imp 1142 89
imp 232 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 747 569
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 252 112
s 1160
+ 1161 1
+ 569 127
s 1163
* 1164 5
s 1165
= 1162 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 1160
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1159 1180
imp 1181 89
imp 1182 89
imp 232 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1151 1191
all 1192
all 1193
imp 845 1194
all 1195
all 1196
all 1197
= 169 747
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 846 5
s 1206
= 619 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 232 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1049 1137
all 1233
all 1234
imp 1235 1068
imp 1236 89
imp 1237 89
imp 232 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 970
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 845 302
all 1255
all 1256
imp 302 1257
all 1258
= 289 252
imp 1260 89
all 1261
imp 1262 89
imp 1246 108
imp 1232 1264
imp 132 1265
imp 1263 1266
all 1267
all 1268
all 1269
all 1270
all 1271
= 217 252
imp 1273 89
all 1274
imp 1275 89
+ 252 1
= 1277 51
imp 1278 89
all 1279
imp 1280 89
= 17 0
imp 1281 1282
= 112 0
imp 1284 1282
v n10
* 5 1286
s 1287
+ 1288 1
= 1289 258
imp 1290 89
all 1291
imp 1292 89
+ 263 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 251 1301
imp 1202 1302
all 1303
all 1304
= 722 1207
imp 1306 89
all 1307
imp 1308 89
+ 1212 112
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 89
imp 1305 1318
imp 1319 89
imp 1320 89
imp 232 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 252
imp 1330 89
all 1331
imp 1332 89
+ 620 1
= 1334 975
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
imp 1341 89
imp 1329 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 417 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 722 17
imp 1356 89
all 1357
imp 1358 89
= 619 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 417 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 421 432
imp 1151 1374
imp 1355 1375
imp 1276 1376
all 1377
all 1378
all 1379
all 1380
all 1381
imp 1235 1104
imp 1383 89
imp 1384 89
imp 232 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1079 108
imp 1393 1394
all 1395
all 1396
all 1397
imp 108 1398
all 1399
all 1400
= 217 127
imp 1402 89
all 1403
imp 1404 89
imp 1018 89
= 1 127
imp 1406 1407
imp 425 1408
all 1409
imp 1410 89
imp 1405 1411
imp 1412 89
= 217 51
imp 1414 89
all 1415
imp 1416 89
imp 1417 191
= 217 216
imp 1419 89
all 1420
imp 1421 89
* 5 216
s 1423
+ 1424 1
= 1425 258
imp 1426 89
all 1427
imp 1428 89
+ 263 1423
= 127 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1429 1435
imp 1436 89
imp 251 1437
imp 740 1438
all 1439
all 1440
imp 1441 834
imp 1442 89
imp 1443 89
imp 232 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
= 722 1423
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 337 1457
imp 1458 89
imp 1459 89
imp 1452 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 298 1465
imp 1422 1466
imp 1467 89
imp 908 1468
imp 1469 89
imp 1470 89
imp 1418 1471
imp 1472 89
imp 1473 121
imp 1115 1474
imp 1413 1475
all 1476
all 1477
all 1478
all 1479
= 169 51
imp 1481 89
all 1482
imp 1483 89
imp 1484 272
all 1485
all 1486
* 216 5
s 1488
= 722 1489
imp 1490 89
all 1491
imp 1492 89
* 1 1489
+ 1494 112
= 17 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1493 1500
imp 1501 89
imp 1502 89
imp 1487 1503
imp 1504 89
imp 1505 89
imp 232 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
all 1514
+ 406 1
= 1516 5
imp 1517 89
all 1518
imp 1519 89
imp 845 1520
all 1521
all 1522
imp 1406 1523
all 1524
= 1 112
imp 1406 1526
imp 554 1527
all 1528
imp 1529 89
imp 901 1530
imp 1531 89
= 217 17
imp 1533 89
all 1534
imp 1535 89
= 1 17
imp 1406 1537
imp 473 1538
all 1539
imp 1540 89
imp 1536 1541
imp 1542 89
imp 568 990
all 1544
all 1545
* 356 5
s 1547
= 1334 1548
imp 1549 89
all 1550
imp 1551 89
* 1 1548
+ 1553 252
= 17 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1552 1559
imp 1560 89
imp 1561 89
imp 1546 1562
imp 1563 89
imp 1564 89
imp 232 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 302 1574
imp 1575 89
imp 1576 89
imp 1543 1577
imp 1578 89
imp 1579 89
imp 337 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 204 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 845 1591
imp 298 1592
imp 1532 1593
all 1594
all 1595
all 1596
imp 1282 191
= 619 1423
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 421 1603
imp 1604 89
imp 1605 89
imp 1452 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 550 1611
imp 1422 1612
imp 1613 89
imp 1598 1614
imp 1615 89
imp 1616 89
imp 1418 1617
imp 1618 89
imp 1619 108
all 1620
imp 1049 990
all 1622
all 1623
imp 1624 1068
imp 1625 89
imp 1626 89
imp 232 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
= 112 1
imp 1635 1636
all 1637
= 217 5
imp 1639 89
all 1640
imp 1641 89
= 1 5
imp 1406 1643
imp 341 1644
all 1645
imp 1646 89
imp 1642 1647
imp 1648 89
imp 1649 89
imp 1638 1650
imp 1651 89
imp 1652 89
imp 337 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 302 1659
imp 1660 89
imp 1661 89
imp 1621 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 1591
imp 1591 1667
hyp
imp 1284 191
= 1334 1423
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1333 1676
imp 1677 89
imp 1678 89
imp 1452 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 417 1684
imp 1422 1685
imp 1686 89
imp 1671 1687
imp 1688 89
imp 1689 89
imp 1418 1690
imp 1691 89
imp 1692 108
all 1693
= 127 1
imp 1635 1695
all 1696
imp 1697 1650
imp 1698 89
imp 1699 89
imp 421 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 302 1706
imp 1707 89
imp 1708 89
imp 1694 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 127 0
imp 1715 191
= 8 569
imp 1717 89
all 1718
imp 1719 89
+ 846 1
= 1721 1423
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 1728 89
imp 1452 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1263 1734
imp 1422 1735
imp 1736 89
imp 1716 1737
imp 1738 89
imp 1739 89
imp 1418 1740
imp 1741 89
imp 1742 108
all 1743
= 252 1
imp 1635 1745
all 1746
imp 1747 1650
imp 1748 89
imp 1749 89
imp 1333 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 302 1756
imp 1757 89
imp 1758 89
imp 1744 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
spec 1762 1 1670
= 1721 723
imp 1766 89
all 1767
imp 1768 89
+ 728 569
= 17 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 1777 89
imp 833 1778
imp 1779 89
imp 1780 89
imp 232 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
s 576
+ 1790 1
= 1791 1054
imp 1792 89
all 1793
imp 1794 89
+ 1059 576
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 1803 89
imp 1052 1804
imp 1805 89
imp 1806 89
imp 232 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1742 121
imp 1815 1816
imp 1413 1817
= 59 569
imp 1819 89
all 1820
imp 1821 89
= 1 252
imp 1406 1823
imp 1822 1824
all 1825
imp 1826 89
imp 1276 1827
imp 1828 89
imp 1473 692
imp 1232 1830
imp 1829 1831
all 1832
= 217 569
imp 1834 89
all 1835
imp 1836 89
= 59 576
imp 1838 89
all 1839
imp 1840 89
= 1 569
imp 1406 1842
imp 1841 1843
all 1844
imp 1845 89
imp 1837 1846
imp 1847 89
imp 1049 1302
all 1849
all 1850
imp 1851 1104
imp 1852 89
imp 1853 89
imp 232 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 1474
imp 1848 1863
all 1864
all 1865
spec 1479 17 1670
spec 1866 5 1867
spec 1833 112 1868
spec 1818 1 1869
mp 1532 1870 1670
mp 1789 1871 1670
mp 1692 1872 1670
intro 1873
gen 1874
mp 1694 1670 1875
mp 302 1670 1670
imp 845 1636
all 1878
imp 1543 89
imp 1879 1880
imp 1881 89
imp 1882 89
imp 432 1883
imp 1884 89
spec 1703 5 1670
mp 432 1670 1670
imp 1079 1695
imp 1815 1888
imp 1205 1318
imp 1890 89
imp 1891 89
imp 232 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 104
imp 1232 1901
all 1902
imp 1851 1068
imp 1904 89
imp 1905 89
imp 232 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 104
imp 1862 1915
all 1916
all 1917
spec 1120 17 1670
spec 1918 5 1919
spec 1903 112 1920
spec 1889 1 1921
mp 1789 1922 1670
mp 845 1923 1670
intro 1924
gen 1925
mp 1879 1670 1926
mp 1543 1927 1670
intro 1928
mp 1882 1887 1929
intro 1930
mp 1885 1886 1931
intro 1932
mp 1705 1877 1933
intro 1934
mp 1708 1876 1935
intro 1936
mp 1711 1765 1937
intro 1938
intro 1939
mp 1573 1670 1670
intro 1941
intro 1942
mp 1575 1670 1943
intro 1944
dne 1945
mp 1573 1940 1946
intro 1947
intro 1877
intro 1949
mp 1575 1670 1950
intro 1951
dne 1952
mp 302 1948 1953
intro 1954
mp 1576 1670 1670
intro 1956
intro 1957
mp 1578 1670 1958
intro 1959
dne 1960
mp 1576 1955 1961
intro 1962
mp 1543 1670 1670
intro 1964
intro 1965
mp 1578 1670 1966
intro 1967
dne 1968
mp 1543 1963 1969
intro 1970
mp 1579 1670 1670
intro 1972
intro 1973
mp 1581 1670 1974
intro 1975
dne 1976
mp 1579 1971 1977
intro 1978
mp 337 1670 1670
intro 1980
intro 1981
mp 1581 1670 1982
intro 1983
dne 1984
mp 337 1979 1985
intro 1986
mp 1582 1987 1670
mp 1764 1670 1988
intro 1989
gen 1990
mp 1584 1670 1991
intro 1992
dne 1993
intro 1994
mp 1585 1670 1670
intro 1996
intro 1997
mp 1587 1670 1998
intro 1999
dne 2000
mp 1585 1995 2001
intro 2002
mp 204 1670 1670
intro 2004
intro 2005
mp 1587 1670 2006
intro 2007
dne 2008
mp 204 2003 2009
intro 2010
mp 1588 2011 1670
mp 1714 1670 2012
intro 2013
gen 2014
mp 1590 1670 2015
intro 2016
dne 2017
intro 2018
mp 1669 1670 2019
= 1721 1548
imp 2021 89
all 2022
imp 2023 89
+ 1553 569
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 2032 89
imp 1546 2033
imp 2034 89
imp 2035 89
imp 232 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 302 2045
imp 2046 89
imp 2047 89
imp 1543 2048
imp 2049 89
imp 2050 89
imp 421 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 337 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
= 1791 1548
imp 2063 89
all 2064
imp 2065 89
+ 1553 576
= 17 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2066 2072
imp 2073 89
imp 2074 89
imp 1546 2075
imp 2076 89
imp 2077 89
imp 232 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 302 2087
imp 2088 89
imp 2089 89
imp 1543 2090
imp 2091 89
imp 2092 89
imp 1333 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 421 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 1635 89
all 2105
spec 892 1 1670
spec 891 5 2107
s 747
+ 2109 1
= 2110 1548
imp 2111 89
all 2112
imp 2113 89
+ 1553 747
= 17 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
imp 2122 89
imp 1546 2123
imp 2124 89
imp 2125 89
imp 232 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 302 2135
imp 2136 89
imp 2137 89
imp 1543 2138
imp 2139 89
imp 2140 89
imp 1720 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 1333 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
= 1721 1054
imp 2153 89
all 2154
imp 2155 89
+ 1059 569
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
imp 2164 89
imp 1624 2165
imp 2166 89
imp 2167 89
imp 232 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 1202 830
all 2177
all 2178
imp 2179 1318
imp 2180 89
imp 2181 89
imp 232 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 1591
imp 417 2191
imp 1532 2192
imp 938 1591
imp 298 2194
imp 1413 2195
all 2196
spec 1596 5 1670
spec 2197 17 2198
spec 2193 112 2199
mp 1543 2200 1670
mp 550 2201 1670
mp 2176 2202 1670
intro 2203
imp 2190 1695
spec 2205 1 1670
mp 1635 2206 1670
refl 112
law 2208
subst 1407 112 1 2207 2209
subst 2190 1 112 2210 1670
mp 2176 2204 2211
mp 2152 1670 2212
intro 2213
gen 2214
mp 2106 2108 2215
intro 2216
dne 2217
intro 2218
mp 1649 1670 1670
intro 2220
intro 2221
mp 1651 1670 2222
intro 2223
dne 2224
mp 1649 2219 2225
intro 2226
mp 1638 1670 1670
intro 2228
intro 2229
mp 1651 1670 2230
intro 2231
dne 2232
mp 1638 2227 2233
intro 2234
mp 1652 1670 1670
intro 2236
intro 2237
mp 1654 1670 2238
intro 2239
dne 2240
mp 1652 2235 2241
intro 2242
mp 1654 1670 1982
intro 2244
dne 2245
mp 337 2243 2246
intro 2247
mp 1655 2248 1670
mp 2104 1670 2249
intro 2250
gen 2251
mp 1657 1670 2252
intro 2253
dne 2254
intro 2255
mp 1658 1670 1670
intro 2257
intro 2258
mp 1660 1670 2259
intro 2260
dne 2261
mp 1658 2256 2262
intro 2263
mp 1660 1670 1950
intro 2265
dne 2266
mp 302 2264 2267
intro 2268
mp 1661 1670 1670
intro 2270
intro 2271
mp 1663 1670 2272
intro 2273
dne 2274
mp 1661 2269 2275
intro 2276
mp 1621 1670 1670
intro 2278
intro 2279
mp 1663 1670 2280
intro 2281
dne 2282
mp 1621 2277 2283
intro 2284
mp 1664 2285 1670
mp 2062 1670 2286
intro 2287
gen 2288
mp 1666 1670 2289
intro 2290
dne 2291
intro 2292
mp 1668 2020 2293
intro 2294
gen 2295
intro 2296
imp 568 924
all 2298
all 2299
= 619 1548
imp 2301 89
all 2302
imp 2303 89
+ 1553 127
= 17 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2304 2310
imp 2311 89
imp 2312 89
imp 2300 2313
imp 2314 89
imp 2315 89
imp 232 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 302 2325
imp 2326 89
imp 2327 89
imp 1413 2328
imp 2329 89
imp 2330 89
imp 204 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 121 2337
imp 2338 89
spec 1589 17 1670
= 113 406
imp 2341 89
all 2342
imp 2343 89
* 127 112
= 128 2345
imp 2346 89
all 2347
imp 2348 89
+ 2345 1
= 2350 5
imp 2351 89
all 2352
imp 2353 89
imp 2354 692
imp 2349 2355
= 1277 17
imp 2357 89
all 2358
imp 2359 89
= 1277 5
imp 2361 89
all 2362
imp 2363 89
imp 108 2364
imp 2360 2365
all 2366
spec 125 17 1670
spec 2367 69 2368
spec 2356 1 2369
* 112 51
+ 2371 1
= 2372 406
imp 2373 89
all 2374
imp 2375 89
= 113 2371
imp 2377 89
all 2378
imp 2379 89
* 127 51
= 128 2381
imp 2382 89
all 2383
imp 2384 89
+ 2381 1
= 2386 5
imp 2387 89
all 2388
imp 2389 89
imp 2390 692
imp 2385 2391
* 17 51
spec 2367 2393 2368
spec 2392 69 2394
= 17 2393
imp 1636 692
spec 110 17 1670
spec 2397 2393 2398
= 1 2371
spec 53 17 1670
refl 2393
law 2402
subst 2400 2393 17 2401 2403
mp 2396 2399 2404
mp 2380 2395 2405
= 1516 406
imp 2407 89
all 2408
imp 2409 89
= 2386 2345
imp 2411 89
all 2412
imp 2413 89
imp 2354 2390
imp 2414 2415
* 252 51
+ 2417 1
= 2418 17
imp 2419 89
all 2420
imp 2421 89
= 2418 5
imp 2423 89
all 2424
imp 2425 89
imp 108 2426
imp 2422 2427
all 2428
spec 125 2393 1670
spec 2429 69 2430
spec 2416 69 2431
= 113 112
imp 2433 89
all 2434
imp 2435 89
= 128 127
imp 2437 89
all 2438
imp 2439 89
* 127 5
= 2386 2441
imp 2442 89
all 2443
imp 2444 89
imp 302 2445
imp 2440 2446
= 1277 252
imp 2448 89
all 2449
imp 2450 89
* 252 17
+ 2452 1
* 252 5
= 2453 2454
imp 2455 89
all 2456
imp 2457 89
imp 108 2458
imp 2451 2459
all 2460
+ 569 1
= 2462 112
imp 2463 89
all 2464
imp 2465 89
* 569 17
+ 2467 1
= 2468 148
imp 2469 89
all 2470
imp 2471 89
imp 108 2472
imp 2466 2473
all 2474
all 2475
spec 157 17 1670
spec 2476 17 2477
spec 2461 51 2478
spec 2447 5 2479
spec 92 17 1670
mp 2436 2480 2481
mp 298 2482 1670
mp 2376 2432 2483
= 69 69
= 406 1
imp 2486 2354
spec 110 69 1670
spec 2487 69 2488
refl 69
law 2490
mp 2485 2489 2491
mp 2410 2484 2492
mp 2376 2406 2493
mp 2344 2370 2494
imp 1079 2354
= 2453 5
imp 2497 89
all 2498
imp 2499 89
imp 1151 2500
all 2501
= 17 51
imp 2503 89
spec 1524 17 1670
= 51 17
= 51 1
imp 2507 89
imp 1642 2508
spec 189 51 1670
spec 2509 17 2510
mp 901 1670 1670
intro 2512
intro 2513
mp 1531 1670 2514
intro 2515
dne 2516
mp 901 2511 2517
refl 17
law 2519
subst 1526 17 51 1670 2520
mp 2506 2518 2521
intro 2522
mp 2504 2505 2523
spec 2502 5 2524
spec 2496 1 2525
mp 845 2526 1670
mp 1520 2495 2527
mp 121 1670 2528
imp 298 889
imp 2530 89
imp 2531 89
imp 1532 2532
imp 2533 89
imp 2534 89
imp 108 2535
imp 2536 89
spec 2334 5 1670
= 25 406
imp 2539 89
all 2540
imp 2541 89
= 113 2345
imp 2543 89
all 2544
imp 2545 89
imp 2354 121
imp 2546 2547
= 128 17
imp 2549 89
all 2550
imp 2551 89
imp 108 692
imp 2552 2553
all 2554
spec 125 5 1670
spec 2555 69 2556
spec 2548 1 2557
* 51 17
+ 2559 1
= 2560 406
imp 2561 89
all 2562
imp 2563 89
= 25 2559
imp 2565 89
all 2566
imp 2567 89
* 51 112
= 113 2569
imp 2570 89
all 2571
imp 2572 89
+ 2569 1
= 2574 5
imp 2575 89
all 2576
imp 2577 89
imp 2578 121
imp 2573 2579
spec 2555 218 2556
spec 2580 69 2581
= 5 218
= 17 1
imp 2584 121
spec 110 5 1670
spec 2585 218 2586
= 1 2559
spec 56 5 1670
refl 218
law 2590
subst 2588 218 5 2589 2591
mp 2583 2587 2592
mp 2568 2582 2593
= 2574 2345
imp 2595 89
all 2596
imp 2597 89
imp 2354 2578
imp 2598 2599
* 51 127
+ 2601 1
= 2602 17
imp 2603 89
all 2604
imp 2605 89
= 2602 5
imp 2607 89
all 2608
imp 2609 89
imp 108 2610
imp 2606 2611
all 2612
spec 125 218 1670
spec 2613 69 2614
spec 2600 69 2615
= 25 17
imp 2617 89
all 2618
imp 2619 89
= 2574 2441
imp 2621 89
all 2622
imp 2623 89
imp 121 2624
imp 417 2625
= 2560 2454
imp 2627 89
all 2628
imp 2629 89
imp 108 2630
imp 1263 2631
all 2632
= 2560 148
imp 2634 89
all 2635
imp 2636 89
imp 108 2637
imp 550 2638
all 2639
all 2640
spec 157 51 1670
spec 2641 17 2642
spec 2633 5 2643
spec 2626 5 2644
= 289 216
imp 2646 89
all 2647
imp 2648 89
imp 1642 302
imp 2649 2650
imp 108 302
imp 298 2652
all 2653
spec 125 51 1670
spec 2654 216 2655
spec 2651 17 2656
spec 102 51 1670
mp 2649 2657 2658
mp 901 2659 2517
mp 550 2645 2660
spec 92 5 1670
mp 2620 2661 2662
mp 2564 2616 2663
mp 2410 2664 2492
mp 2564 2594 2665
mp 2542 2558 2666
mp 1520 2667 2527
mp 108 1670 2668
mp 1532 1670 1670
mp 298 1670 1670
mp 845 2671 1670
intro 2672
mp 2531 2670 2673
intro 2674
mp 2534 2669 2675
intro 2676
mp 2537 2538 2677
intro 2678
mp 2336 2529 2679
intro 2680
mp 2339 2340 2681
intro 2682
intro 2683
intro 2684
intro 2685
gen 2686
gen 2687
gen 2688
mp 1597 2297 2689
intro 2690
* 112 168
+ 2692 1
= 2693 5
imp 2694 89
all 2695
imp 2696 89
imp 1045 2697
all 2698
imp 1522 2699
all 2700
* 17 0
+ 2702 1
= 2703 5
imp 2704 89
all 2705
imp 2706 89
imp 1017 2707
all 2708
ind 1522
= 2703 0
imp 2711 89
all 2712
imp 2713 89
* 112 0
+ 2715 1
= 2716 0
imp 2717 89
all 2718
imp 2719 89
= 2716 5
imp 2721 89
all 2722
imp 2723 89
imp 97 2724
imp 2720 2725
* 127 0
+ 2727 1
= 2728 17
imp 2729 89
all 2730
imp 2731 89
= 2728 5
imp 2733 89
all 2734
imp 2735 89
imp 108 2736
imp 2732 2737
all 2738
* 5 0
spec 125 2740 1670
spec 2739 0 2741
spec 2726 1 2742
= 2740 0
= 2702 1
imp 2745 2724
spec 110 2740 1670
spec 2746 0 2747
mul0 5
law 2749
mp 2744 2748 2750
mp 2714 2743 2751
= 2 17
imp 2753 89
all 2754
imp 2755 89
imp 108 97
imp 2756 2757
all 2758
spec 125 0 1670
spec 2759 1 2760
spec 2758 1 2761
spec 97 1 1670
mp 97 2762 2763
= 1 1
spec 110 1 1670
spec 109 1 2766
refl 1
law 2768
mp 2765 2767 2769
mp 92 2764 2770
mp 97 2752 2771
intro 2772
gen 2773
mp 2709 2710 2774
imp 1282 89
imp 907 89
= 169 1790
imp 2778 89
all 2779
imp 2780 89
imp 2781 924
all 2782
all 2783
s 620
* 2785 5
s 2786
= 722 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 112
= 17 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
imp 2800 89
imp 2784 2801
imp 2802 89
imp 2803 89
imp 232 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
* 1 127
= 5 2813
imp 2814 89
imp 1900 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2812 2820
imp 850 1137
all 2822
all 2823
imp 2824 1034
imp 2825 89
imp 2826 89
imp 232 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
* 1 252
= 5 2836
imp 2837 89
imp 1914 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2835 2843
all 2844
spec 1090 17 1670
spec 2845 5 2846
spec 2821 1 2847
mp 1045 2848 1670
* 127 356
+ 2850 1
= 2851 17
imp 2852 89
all 2853
imp 2854 89
+ 2345 127
+ 2856 1
= 2857 17
imp 2858 89
all 2859
imp 2860 89
= 2851 2856
imp 2862 89
all 2863
imp 2864 89
* 252 618
+ 2866 1
* 252 127
+ 2868 252
= 2867 2869
imp 2870 89
all 2871
imp 2872 89
+ 2869 1
= 2874 5
imp 2875 89
all 2876
imp 2877 89
= 2867 5
imp 2879 89
all 2880
imp 2881 89
imp 2878 2882
imp 2873 2883
* 569 620
+ 2885 1
= 2886 17
imp 2887 89
all 2888
imp 2889 89
= 2886 5
imp 2891 89
all 2892
imp 2893 89
imp 108 2894
imp 2890 2895
all 2896
+ 406 112
spec 125 2692 1670
spec 2897 2898 2899
spec 2884 5 2900
= 2692 2898
= 2850 1
imp 2903 2882
spec 110 2692 1670
spec 2904 2898 2905
* 17 112
+ 2907 112
= 1 2856
+ 1 127
= 2856 2910
* 127 1
= 2912 2813
spec 66 112 1670
spec 2913 17 2914
refl 2898
law 2916
subst 2911 406 2907 2915 2917
subst 2909 2898 2908 2918 2917
+ 51 17
* 112 2920
+ 51 112
* 127 2922
= 2923 1
+ 112 2907
= 128 2910
spec 15 112 1670
spec 2926 2907 2927
+ 2371 406
+ 2381 2345
= 2930 1
+ 112 406
+ 127 2345
= 2933 128
refl 2932
law 2935
subst 2934 406 2907 2915 2936
+ 1 2345
= 2930 2938
spec 53 112 1670
refl 2929
law 2941
subst 2939 2371 112 2940 2942
subst 2931 2932 2925 2937 2943
* 127 289
+ 2381 2912
= 2945 2946
* 252 8
* 252 1
+ 2454 2949
= 2948 2950
all 2951
spec 74 112 1670
spec 2952 51 2953
spec 2947 17 2954
subst 2924 2929 2925 2944 2955
subst 2924 2925 2908 2928 2956
= 2850 2912
= 356 1
+ 17 51
+ 1 112
= 113 2961
spec 15 17 1670
spec 2962 51 2963
+ 112 51
= 1 2965
= 2965 1
+ 17 0
s 2968
+ 112 0
s 2970
= 2971 193
add0 17
law 2973
refl 2969
law 2975
subst 2972 2968 17 2974 2976
addS 17 0
law 2978
subst 2967 2969 168 2977 2979
refl 2960
law 2981
subst 2966 2960 168 2980 2982
subst 2959 2960 2920 2964 2983
refl 2692
law 2985
subst 2958 168 2920 2984 2986
subst 2903 2921 2908 2957 2987
subst 2903 2908 2898 2919 2988
mp 2902 2906 2989
mp 2865 2901 2990
+ 939 1
= 2992 17
imp 2993 89
all 2994
imp 2995 89
= 2857 939
imp 2997 89
all 2998
imp 2999 89
* 17 252
= 2874 3001
imp 3002 89
all 3003
imp 3004 89
+ 3001 1
= 3006 5
imp 3007 89
all 3008
imp 3009 89
imp 3010 2878
imp 3005 3011
* 569 252
+ 3013 569
+ 3014 1
= 3015 17
imp 3016 89
all 3017
imp 3018 89
= 3015 5
imp 3020 89
all 3021
imp 3022 89
imp 108 3023
imp 3019 3024
all 3025
spec 125 2898 1670
spec 3026 1080 3027
spec 3012 5 3028
+ 5 5
+ 3030 1
= 3031 939
imp 3032 89
all 3033
imp 3034 89
= 2857 3030
imp 3036 89
all 3037
imp 3038 89
+ 17 17
= 2874 3040
imp 3041 89
all 3042
imp 3043 89
+ 3040 1
= 3045 5
imp 3046 89
all 3047
imp 3048 89
imp 3049 2878
imp 3044 3050
+ 1 1
spec 3026 3052 3027
spec 3051 1080 3053
+ 2868 1
= 3055 17
imp 3056 89
all 3057
imp 3058 89
= 2874 18
imp 3060 89
all 3061
imp 3062 89
imp 2364 3063
imp 3059 3064
+ 3013 1
= 3066 112
imp 3067 89
all 3068
imp 3069 89
+ 3013 17
+ 3071 1
= 3072 135
imp 3073 89
all 3074
imp 3075 89
imp 108 3076
imp 3070 3077
all 3078
* 576 569
+ 3080 1
= 3081 112
imp 3082 89
all 3083
imp 3084 89
+ 3080 17
+ 3086 1
= 3087 135
imp 3088 89
all 3089
imp 3090 89
imp 108 3091
imp 3085 3092
all 3093
all 3094
spec 144 406 1670
spec 3095 1 3096
spec 3079 112 3097
spec 3065 1 3098
= 3055 5
imp 3100 89
all 3101
imp 3102 89
imp 1900 3103
spec 3104 1 1670
mp 1079 3105 1670
mp 2354 3099 3106
= 1277 2868
imp 3108 89
all 3109
imp 3110 89
imp 3103 2364
imp 3111 3112
= 2462 17
imp 3114 89
all 3115
imp 3116 89
= 2462 5
imp 3118 89
all 3119
imp 3120 89
imp 108 3121
imp 3117 3122
all 3123
spec 125 112 1670
spec 3124 406 3125
spec 3113 1 3126
= 1277 2417
imp 3128 89
all 3129
imp 3130 89
imp 2426 2364
imp 3131 3132
spec 3124 2371 3125
spec 3133 406 3134
= 112 2371
imp 1695 2364
spec 110 112 1670
spec 3137 2371 3138
= 1 2381
refl 2371
law 3141
subst 3140 2371 112 2940 3142
mp 3136 3139 3143
mp 2385 3135 3144
= 2350 2345
imp 3146 89
all 3147
imp 3148 89
= 2418 2868
imp 3150 89
all 3151
imp 3152 89
imp 3103 2426
imp 3153 3154
* 569 51
+ 3156 1
= 3157 17
imp 3158 89
all 3159
imp 3160 89
= 3157 5
imp 3162 89
all 3163
imp 3164 89
imp 108 3165
imp 3161 3166
all 3167
spec 125 2371 1670
spec 3168 406 3169
spec 3155 406 3170
= 2418 2454
imp 3172 89
all 3173
imp 3174 89
imp 302 3175
imp 2451 3176
= 2462 569
imp 3178 89
all 3179
imp 3180 89
* 569 5
= 2468 3182
imp 3183 89
all 3184
imp 3185 89
imp 108 3186
imp 3181 3187
all 3188
+ 576 1
= 3190 112
imp 3191 89
all 3192
imp 3193 89
* 576 17
+ 3195 1
= 3196 148
imp 3197 89
all 3198
imp 3199 89
imp 108 3200
imp 3194 3201
all 3202
all 3203
spec 157 112 1670
spec 3204 112 3205
spec 3189 51 3206
spec 3177 17 3207
spec 92 112 1670
mp 2440 3208 3209
= 0 17
imp 3211 89
= 2 112
imp 3213 89
all 3214
imp 3215 89
= 0 1
imp 3217 89
imp 3218 302
imp 97 3219
spec 210 0 1670
spec 3220 17 3221
spec 97 17 1670
mp 3216 3222 3223
refl 0
law 3225
subst 191 0 17 1670 3226
mp 1282 1670 3227
intro 3228
mp 3212 3224 3229
mp 550 3210 3230
mp 2414 3171 3231
= 406 406
= 2345 1
imp 3234 3103
spec 110 406 1670
spec 3235 406 3236
refl 406
law 3238
mp 3233 3237 3239
mp 3149 3232 3240
mp 2414 3145 3241
mp 2349 3127 3242
mp 2354 3243 3106
mp 692 3107 3244
mp 3039 3054 3245
+ 1423 1
= 3247 939
imp 3248 89
all 3249
imp 3250 89
= 3031 1423
imp 3252 89
all 3253
imp 3254 89
* 17 216
= 3045 3256
imp 3257 89
all 3258
imp 3259 89
+ 3256 1
= 3261 5
imp 3262 89
all 3263
imp 3264 89
imp 3265 3049
imp 3260 3266
+ 112 112
+ 3268 1
= 3269 17
imp 3270 89
all 3271
imp 3272 89
= 3269 5
imp 3274 89
all 3275
imp 3276 89
imp 108 3277
imp 3273 3278
all 3279
* 1 216
spec 125 3052 1670
spec 3280 3281 3282
spec 3267 1080 3283
= 3052 3281
= 3030 1
imp 3286 3049
spec 110 3052 1670
spec 3287 3281 3288
= 1 1423
= 1423 1
+ 51 51
* 1 3292
* 5 3292
= 3294 1
+ 52 52
* 5 51
+ 3297 3297
= 3298 1
+ 1 52
+ 5 3297
= 3301 8
spec 53 1 1670
refl 3300
law 3304
subst 3302 52 1 3303 3305
+ 1 3297
= 3298 3307
refl 3296
law 3309
subst 3308 52 1 3303 3310
subst 3299 3300 3052 3306 3311
* 5 289
+ 3297 59
= 3313 3314
spec 74 1 1670
spec 73 51 3316
spec 3315 51 3317
subst 3295 3296 3052 3312 3318
= 1423 59
= 1 3292
= 3292 1
+ 51 0
s 3323
= 3324 193
add0 51
law 3326
refl 3324
law 3328
subst 3325 3323 51 3327 3329
addS 51 0
law 3331
subst 3322 3324 216 3330 3332
refl 3292
law 3334
subst 3321 3292 216 3333 3335
refl 3281
law 3337
subst 3320 216 3292 3336 3338
subst 3291 3293 3052 3319 3339
subst 3290 3281 3052 3340 3338
mp 3285 3289 3341
mp 3255 3284 3342
= 2992 939
imp 3344 89
all 3345
imp 3346 89
= 3261 3001
imp 3348 89
all 3349
imp 3350 89
imp 3010 3265
imp 3351 3352
* 112 216
+ 3354 1
= 3355 17
imp 3356 89
all 3357
imp 3358 89
= 3355 5
imp 3360 89
all 3361
imp 3362 89
imp 108 3363
imp 3359 3364
all 3365
spec 125 3281 1670
spec 3366 1080 3367
spec 3353 1080 3368
= 3261 69
imp 3370 89
all 3371
imp 3372 89
imp 1642 3373
imp 2620 3374
= 1516 148
imp 3376 89
all 3377
imp 3378 89
imp 108 3379
imp 2436 3380
all 3381
spec 157 1 1670
spec 156 1 3383
spec 3382 216 3384
spec 3375 112 3385
spec 92 1 1670
mp 92 3386 3387
= 51 112
imp 3389 89
imp 2508 1642
imp 302 3391
spec 210 51 1670
spec 3392 112 3393
= 0 112
imp 3395 89
= 2 127
imp 3397 89
all 3398
imp 3399 89
spec 3220 112 3221
spec 97 112 1670
mp 3400 3401 3402
subst 191 0 112 1670 3226
mp 1284 1670 3404
intro 3405
mp 3396 3403 3406
mp 417 3394 3407
= 112 51
refl 51
law 3410
subst 1018 51 112 1670 3411
mp 3409 1670 3412
intro 3413
mp 3390 3408 3414
mp 1405 3388 3415
mp 3251 3369 3416
= 1080 1080
= 939 1
imp 3419 3010
spec 110 1080 1670
spec 3420 1080 3421
refl 1080
law 3423
mp 3418 3422 3424
mp 3347 3417 3425
mp 3251 3343 3426
mp 3035 3246 3427
mp 3000 3029 3428
= 1080 5
spec 3420 5 3421
refl 5
law 3432
subst 1537 5 1080 1670 3433
mp 3430 3431 3434
mp 2996 3429 3435
mp 2861 2991 3436
intro 3437
mp 1081 1670 1670
intro 3439
intro 3440
mp 1083 1670 3441
intro 3442
dne 3443
mp 1081 3438 3444
intro 3445
mp 1079 1670 1670
intro 3447
intro 3448
mp 1083 1670 3449
intro 3450
dne 3451
mp 1079 3446 3452
intro 3453
mp 1084 3454 1670
mp 2855 1670 3455
intro 3456
gen 3457
mp 1086 2849 3458
intro 3459
dne 3460
mp 2697 1670 3461
intro 3462
* 127 6
+ 3464 1
= 3465 17
imp 3466 89
all 3467
imp 3468 89
subst 1537 5 0 1670 3433
= 2393 1
= 2371 1
imp 3472 2390
spec 110 2393 1670
spec 3473 1 3474
imp 1484 830
all 3476
all 3477
= 1334 1489
imp 3479 89
all 3480
imp 3481 89
+ 1494 252
= 17 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 3490 89
imp 3478 3491
imp 3492 89
imp 3493 89
imp 232 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3478 1503
imp 3503 89
imp 3504 89
imp 232 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 1484 924
all 3514
all 3515
= 619 1489
imp 3517 89
all 3518
imp 3519 89
+ 1494 127
= 17 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3520 3526
imp 3527 89
imp 3528 89
imp 3516 3529
imp 3530 89
imp 3531 89
imp 232 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3516 1503
imp 3541 89
imp 3542 89
imp 232 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 104
imp 3540 3552
imp 1484 1137
all 3554
all 3555
imp 3556 3529
imp 3557 89
imp 3558 89
imp 232 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3556 1503
imp 3568 89
imp 3569 89
imp 232 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 104
imp 3567 3579
all 3580
spec 1918 51 1919
spec 3581 1 3582
spec 3553 17 3583
= 193 51
subst 3585 0 5 3470 3411
subst 2324 6 51 3586 1670
mp 3513 3584 3587
spec 1514 17 1670
mp 3502 3588 3589
subst 1643 1 17 3590 2769
subst 3472 17 1 3591 2401
mp 3471 3475 3592
subst 3469 0 5 3470 3593
mp 2697 1670 3594
intro 3595
mp 2777 3463 3596
intro 3597
dne 3598
mp 2697 1670 3599
intro 3600
* 5 356
+ 3602 1
= 3603 17
imp 3604 89
all 3605
imp 3606 89
subst 1526 17 0 1670 2520
* 0 168
+ 3609 1
= 3610 0
imp 3611 89
all 3612
imp 3613 89
* 0 356
+ 3615 1
= 3616 0
imp 3617 89
all 3618
imp 3619 89
= 3616 5
imp 3621 89
all 3622
imp 3623 89
imp 97 3624
imp 3620 3625
* 0 618
+ 3627 1
= 3628 17
imp 3629 89
all 3630
imp 3631 89
= 3628 5
imp 3633 89
all 3634
imp 3635 89
imp 108 3636
imp 3632 3637
all 3638
* 0 6
spec 125 3640 1670
spec 3639 0 3641
spec 3626 1 3642
= 3640 0
= 3609 1
imp 3645 3624
spec 110 3640 1670
spec 3646 0 3647
+ 51 5
* 0 3649
spec 49 3649 1670
= 3609 48
= 168 1
+ 5 51
= 25 42
spec 15 5 1670
spec 3655 51 3656
= 1 2960
= 2960 1
+ 5 0
s 3660
= 2969 193
add0 5
law 3663
refl 3661
law 3665
subst 3662 3660 5 3664 3666
addS 5 0
law 3668
subst 3659 3661 6 3667 3669
refl 3654
law 3671
subst 3658 3654 6 3670 3672
subst 3653 3654 3649 3657 3673
refl 3640
law 3675
subst 3652 6 3649 3674 3676
subst 3645 3650 0 3651 3677
mp 3644 3648 3678
mp 3614 3643 3679
mp 97 3680 2771
subst 3607 0 17 3608 3681
mp 2697 1670 3682
intro 3683
mp 2776 3601 3684
intro 3685
dne 3686
intro 3687
gen 3688
intro 3689
gen 3690
mp 2701 2775 3691
intro 3692
gen 3693
mp 1525 2691 3694
intro 3695
imp 1484 990
all 3697
all 3698
imp 3699 1503
imp 3700 89
imp 3701 89
imp 232 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
spec 56 1 1670
* 112 127
s 3712
+ 3713 1
= 3714 1489
imp 3715 89
all 3716
imp 3717 89
+ 1494 3712
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 3699 3727
imp 3728 89
imp 3729 89
imp 232 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 1017 3738
spec 887 1 1670
spec 886 0 3740
spec 3739 51 3741
spec 287 1 1670
mp 287 3742 3743
subst 3710 55 1 3711 3744
gen 3745
mp 1515 3696 3746
intro 3747
imp 1202 1438
all 3749
all 3750
imp 3751 1318
imp 3752 89
imp 3753 89
imp 232 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 1452 89
all 3765
imp 3766 89
spec 892 216 1670
spec 3767 17 3768
imp 1417 907
imp 1282 907
imp 1049 1438
all 3772
all 3773
imp 3774 1068
imp 3775 89
imp 3776 89
imp 232 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 1606
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 550 3790
imp 1422 3791
imp 3792 89
imp 3771 3793
imp 3794 89
imp 3795 89
imp 3770 3796
imp 3797 89
imp 1417 1282
imp 3762 1679
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 417 3804
imp 1422 3805
imp 3806 89
imp 1285 3807
imp 3808 89
imp 3809 89
imp 3799 3810
imp 3811 89
= 169 780
imp 3813 89
all 3814
imp 3815 89
imp 3816 1438
all 3817
all 3818
* 1790 5
s 3820
= 722 3821
imp 3822 89
all 3823
imp 3824 89
* 1 3821
+ 3826 112
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3825 3832
imp 3833 89
imp 3834 89
imp 3819 3835
imp 3836 89
imp 3837 89
imp 232 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
= 1277 112
imp 3847 89
all 3848
imp 3849 89
imp 421 3850
imp 3846 3851
imp 3812 3852
imp 1422 3853
imp 1417 1284
imp 1715 1284
imp 3846 1729
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 1263 3861
imp 1422 3862
imp 3863 89
imp 3856 3864
imp 3865 89
imp 3866 89
imp 3855 3867
imp 3868 89
= 25 127
imp 3870 89
all 3871
imp 3872 89
imp 1333 3873
imp 1452 3874
imp 3869 3875
imp 1422 3876
all 3877
= 252 0
imp 3879 1282
= 289 569
imp 3881 89
all 3882
imp 3883 89
= 8 576
imp 3885 89
all 3886
imp 3887 89
= 1791 1423
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3888 3893
imp 3894 89
imp 3895 89
imp 3762 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3884 3901
imp 1422 3902
imp 3903 89
imp 3880 3904
imp 3905 89
imp 3906 89
imp 3799 3907
imp 3908 89
imp 1720 432
imp 1452 3910
imp 3909 3911
imp 1422 3912
all 3913
all 3914
imp 1452 1374
imp 3812 3916
imp 1422 3917
all 3918
all 3919
all 3920
spec 1381 216 1670
spec 3921 17 3922
spec 3915 5 3923
spec 3878 112 3924
spec 3854 1 3925
spec 92 216 1670
mp 1422 3926 3927
mp 3798 3928 1670
mp 3762 3929 1670
= 1334 1207
imp 3931 89
all 3932
imp 3933 89
+ 1212 252
= 17 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
imp 3942 89
imp 1205 3943
imp 3944 89
imp 3945 89
imp 232 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
= 619 3821
imp 3955 89
all 3956
imp 3957 89
+ 3826 127
= 17 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
imp 3966 89
imp 3819 3967
imp 3968 89
imp 3969 89
imp 232 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3816 1302
all 3979
all 3980
imp 3981 3835
imp 3982 89
imp 3983 89
imp 232 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 108
imp 3978 3993
= 169 1286
imp 3995 89
all 3996
imp 3997 89
imp 3998 1438
all 3999
all 4000
* 2109 5
s 4002
= 619 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 127
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
imp 4016 89
imp 4001 4017
imp 4018 89
imp 4019 89
imp 232 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
v n11
* 5 4029
s 4030
+ 4031 1
= 4032 258
imp 4033 89
all 4034
imp 4035 89
+ 263 4030
= 127 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
imp 251 4044
imp 3998 4045
all 4046
all 4047
= 722 4003
imp 4049 89
all 4050
imp 4051 89
+ 4008 112
= 17 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
imp 4060 89
imp 4048 4061
imp 4062 89
imp 4063 89
imp 232 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 108
imp 4028 4073
all 4074
imp 3774 1104
imp 4076 89
imp 4077 89
imp 232 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
v n12
* 5 4087
s 4088
+ 4089 1
= 4090 258
imp 4091 89
all 4092
imp 4093 89
+ 263 4088
= 127 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4094 4100
imp 4101 89
imp 251 4102
imp 1049 4103
all 4104
all 4105
imp 4106 1068
imp 4107 89
imp 4108 89
imp 232 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 108
imp 4086 4118
all 4119
all 4120
imp 4086 1394
all 4122
all 4123
all 4124
imp 1642 4125
spec 1400 216 1670
spec 4126 127 4127
mp 1276 1670 1670
intro 4129
intro 4130
mp 1828 1670 4131
intro 4132
dne 4133
mp 1276 4128 4134
spec 4121 112 4135
spec 4075 1 4136
spec 3994 17 4137
mp 3762 4138 1670
mp 3954 4139 1670
mp 337 3930 4140
mp 2552 1670 4141
intro 4142
gen 4143
mp 3764 3769 4144
intro 4145
dne 4146
intro 4147
intro 4148
intro 4149
gen 4150
gen 4151
gen 4152
gen 4153
mp 1480 3748 4154
intro 4155
imp 2781 1137
all 4157
all 4158
= 619 2787
imp 4160 89
all 4161
imp 4162 89
+ 2792 127
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
imp 4171 89
imp 4159 4172
imp 4173 89
imp 4174 89
imp 232 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 2812 108
imp 4183 4184
all 4185
all 4186
imp 1397 4187
all 4188
imp 236 924
all 4190
all 4191
= 619 219
imp 4193 89
all 4194
imp 4195 89
+ 224 127
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
imp 4192 4205
imp 4206 89
imp 4207 89
imp 232 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 236 830
all 4217
all 4218
imp 4219 1006
imp 4220 89
imp 4221 89
imp 232 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 108
imp 4216 4231
all 4232
all 4233
ind 1397
spec 2585 1 2586
imp 236 1137
all 4237
all 4238
imp 4239 1006
imp 4240 89
imp 4241 89
imp 232 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 1018
spec 1020 112 1670
spec 4251 5 4252
mp 4216 4253 1670
subst 1537 5 51 4254 3433
imp 4192 1006
imp 4256 89
imp 4257 89
imp 232 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 1018
spec 1020 17 1670
spec 4267 1 4268
mp 4230 4269 1670
subst 1643 1 51 4270 2769
subst 2507 51 1 4271 3411
subst 1643 51 5 4255 4272
mp 104 4236 4273
intro 4274
intro 4275
gen 4276
gen 4277
mp 4234 4235 4278
= 17 2836
imp 4280 89
imp 1329 4281
imp 4282 89
imp 4283 89
all 4284
= 169 2109
imp 4286 89
all 4287
imp 4288 89
imp 4289 1302
all 4290
all 4291
s 846
* 4293 5
s 4294
= 722 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 112
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
imp 4308 89
imp 4292 4309
imp 4310 89
imp 4311 89
imp 232 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 3816 4045
all 4321
all 4322
imp 4323 3835
imp 4324 89
imp 4325 89
imp 232 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
* 1 569
= 5 4335
imp 4336 89
imp 4334 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4320 4342
imp 850 4045
all 4344
all 4345
imp 4346 1034
imp 4347 89
imp 4348 89
imp 232 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
* 1 576
= 5 4358
imp 4359 89
imp 4117 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4357 4365
all 4366
spec 1090 127 1670
spec 4367 17 4368
spec 4343 5 4369
mp 4183 4370 1670
imp 3992 4281
imp 4372 89
imp 4373 89
all 4374
imp 4289 1137
all 4376
all 4377
= 619 4295
imp 4379 89
all 4380
imp 4381 89
+ 4300 127
= 17 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4382 4388
imp 4389 89
imp 4390 89
imp 4378 4391
imp 4392 89
imp 4393 89
imp 232 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
s 780
= 169 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 1302
all 4408
all 4409
s 1790
* 4411 5
s 4412
= 722 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 112
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
imp 4426 89
imp 4410 4427
imp 4428 89
imp 4429 89
imp 232 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4072 4337
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4438 4443
spec 4367 112 4368
spec 4444 5 4445
mp 4402 4446 1670
* 17 576
+ 4448 1
= 4449 112
imp 4450 89
all 4451
imp 4452 89
= 128 4448
imp 4454 89
all 4455
imp 4456 89
* 112 747
= 1277 4458
imp 4459 89
all 4460
imp 4461 89
+ 4458 1
= 4463 5
imp 4464 89
all 4465
imp 4466 89
imp 4467 2364
imp 4462 4468
spec 3124 975 3125
spec 4469 17 4470
= 112 975
spec 3137 975 3138
mp 4472 4473 1670
mp 4457 4471 4474
+ 975 1
= 4476 112
imp 4477 89
all 4478
imp 4479 89
= 4449 975
imp 4481 89
all 4482
imp 4483 89
= 4463 4448
imp 4485 89
all 4486
imp 4487 89
= 4449 5
imp 4489 89
all 4490
imp 4491 89
imp 4492 4467
imp 4488 4493
* 127 780
+ 4495 1
= 4496 17
imp 4497 89
all 4498
imp 4499 89
= 4496 5
imp 4501 89
all 4502
imp 4503 89
imp 108 4504
imp 4500 4505
all 4506
spec 125 975 1670
spec 4507 2836 4508
spec 4494 17 4509
= 3190 569
imp 4511 89
all 4512
imp 4513 89
+ 747 1
= 4515 5
imp 4516 89
all 4517
imp 4518 89
= 4463 69
imp 4520 89
all 4521
imp 4522 89
imp 4519 4523
imp 117 4524
= 2453 148
imp 4526 89
all 4527
imp 4528 89
imp 108 4529
imp 3850 4530
all 4531
all 4532
spec 157 5 1670
spec 4533 1 4534
spec 155 569 4535
spec 4525 252 4536
imp 4323 3967
imp 4538 89
imp 4539 89
imp 232 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 3998 4103
all 4549
all 4550
= 1334 4003
imp 4552 89
all 4553
imp 4554 89
+ 4008 252
= 17 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4555 4561
imp 4562 89
imp 4563 89
imp 4551 4564
imp 4565 89
imp 4566 89
imp 232 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4072 121
imp 4575 4576
= 169 4029
imp 4578 89
all 4579
imp 4580 89
v n13
* 5 4582
s 4583
+ 4584 1
= 4585 258
imp 4586 89
all 4587
imp 4588 89
+ 263 4583
= 127 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4589 4595
imp 4596 89
imp 251 4597
imp 4581 4598
all 4599
all 4600
* 4403 5
s 4602
= 619 4603
imp 4604 89
all 4605
imp 4606 89
* 1 4603
+ 4608 127
= 17 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
imp 4616 89
imp 4601 4617
imp 4618 89
imp 4619 89
imp 232 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4581 4103
all 4629
all 4630
= 722 4603
imp 4632 89
all 4633
imp 4634 89
+ 4608 112
= 17 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4635 4641
imp 4642 89
imp 4643 89
imp 4631 4644
imp 4645 89
imp 4646 89
imp 232 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 108
imp 4628 4656
all 4657
spec 4658 5 1670
spec 4577 1 4659
mp 4548 4660 1670
mp 3992 4661 1670
mp 108 4537 4662
mp 4514 4663 1670
mp 4484 4510 4664
= 2836 17
= 975 1
imp 4667 4492
spec 110 2836 1670
spec 4668 17 4669
subst 1526 17 2836 1670 2520
mp 4666 4670 4671
mp 4480 4665 4672
mp 4453 4475 4673
intro 4674
mp 4280 1670 1670
intro 4676
intro 4677
mp 4372 1670 4678
intro 4679
dne 4680
mp 4280 4675 4681
intro 4682
mp 3992 1670 1670
intro 4684
intro 4685
mp 4372 1670 4686
intro 4687
dne 4688
mp 3992 4683 4689
intro 4690
mp 4373 4691 1670
mp 132 1670 4692
intro 4693
gen 4694
mp 4375 4447 4695
intro 4696
dne 4697
intro 4698
mp 4282 1670 4678
intro 4700
dne 4701
mp 4280 4699 4702
intro 4703
mp 1329 1670 1670
intro 4705
intro 4706
mp 4282 1670 4707
intro 4708
dne 4709
mp 1329 4704 4710
intro 4711
mp 4283 4712 1670
mp 117 1670 4713
intro 4714
gen 4715
mp 4285 4371 4716
intro 4717
dne 4718
intro 4719
intro 4720
gen 4721
gen 4722
intro 4723
gen 4724
mp 4189 4279 4725
intro 4726
gen 4727
gen 4728
mp 1401 4156 4729
intro 4730
imp 1359 89
imp 1363 89
imp 4733 421
spec 896 17 1670
spec 4734 5 4735
= 619 127
imp 4737 89
all 4738
imp 4739 89
spec 181 112 1670
= 1334 17
imp 4742 89
all 4743
imp 4744 89
= 1334 5
imp 4746 89
all 4747
imp 4748 89
imp 108 4749
imp 4745 4750
= 1721 17
imp 4752 89
all 4753
imp 4754 89
= 1721 5
imp 4756 89
all 4757
imp 4758 89
imp 108 4759
imp 4755 4760
all 4761
spec 125 356 1670
spec 4762 1 4763
spec 4751 112 4764
= 2462 51
imp 4766 89
all 4767
imp 4768 89
imp 4769 1284
= 1721 815
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 1720 4775
imp 4776 89
imp 4777 89
imp 4334 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 1263 4783
imp 1837 4784
imp 4785 89
imp 3856 4786
imp 4787 89
imp 4788 89
imp 4770 4789
imp 4790 89
= 619 112
imp 4792 89
all 4793
imp 4794 89
imp 1914 4749
imp 4795 4796
imp 4791 4797
imp 1263 4798
imp 1837 4799
= 217 576
imp 4801 89
all 4802
imp 4803 89
= 3190 51
imp 4805 89
all 4806
imp 4807 89
imp 4808 1715
imp 3879 1715
imp 4551 4061
imp 4811 89
imp 4812 89
imp 232 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
= 1791 909
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 3888 4826
imp 4827 89
imp 4828 89
imp 4821 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 3884 4834
imp 4804 4835
imp 4836 89
imp 4810 4837
imp 4838 89
imp 4839 89
imp 4809 4840
imp 4841 89
imp 740 4045
all 4843
all 4844
imp 4845 834
imp 4846 89
imp 4847 89
imp 232 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 4759
imp 4745 4857
imp 4842 4858
imp 3884 4859
imp 4804 4860
all 4861
= 217 747
imp 4863 89
all 4864
imp 4865 89
= 289 576
imp 4867 89
all 4868
imp 4869 89
= 4515 51
imp 4871 89
all 4872
imp 4873 89
imp 4874 1282
= 569 0
imp 4876 1282
imp 1202 4598
all 4878
all 4879
imp 4880 1318
imp 4881 89
imp 4882 89
imp 232 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
= 8 747
imp 4892 89
all 4893
imp 4894 89
= 2110 1122
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4895 4900
imp 4901 89
imp 4902 89
imp 4891 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4870 4908
imp 4866 4909
imp 4910 89
imp 4877 4911
imp 4912 89
imp 4913 89
imp 4875 4914
imp 4915 89
imp 740 4103
all 4917
all 4918
imp 4919 834
imp 4920 89
imp 4921 89
imp 232 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
= 1791 5
imp 4931 89
all 4932
imp 4933 89
imp 4930 4934
imp 1359 4935
imp 4916 4936
imp 4870 4937
imp 4866 4938
all 4939
all 4940
= 217 780
imp 4942 89
all 4943
imp 4944 89
+ 780 1
= 4946 51
imp 4947 89
all 4948
imp 4949 89
imp 4950 1282
v n14
* 5 4952
s 4953
+ 4954 1
= 4955 258
imp 4956 89
all 4957
imp 4958 89
+ 263 4953
= 127 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4959 4965
imp 4966 89
imp 251 4967
imp 1202 4968
all 4969
all 4970
imp 4971 1318
imp 4972 89
imp 4973 89
imp 232 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
= 1334 1287
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 1333 4987
imp 4988 89
imp 4989 89
imp 4982 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 417 4995
imp 4945 4996
imp 4997 89
imp 1285 4998
imp 4999 89
imp 5000 89
imp 4951 5001
imp 5002 89
imp 740 4598
all 5004
all 5005
imp 5006 834
imp 5007 89
imp 5008 89
imp 232 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 1363
imp 1359 5018
imp 5003 5019
imp 417 5020
imp 4945 5021
all 5022
all 5023
all 5024
spec 1372 127 1670
spec 5025 112 5026
spec 4941 17 5027
spec 4862 5 5028
spec 4800 1 5029
mp 1276 5030 1670
spec 2654 1 2655
spec 2653 112 5032
imp 1914 302
imp 4856 302
all 5035
spec 1258 127 1670
spec 2651 127 2656
mp 2649 5038 2658
mp 1276 5039 1670
mp 1263 5037 5040
spec 5036 5 5041
spec 5034 1 5042
mp 1151 5043 1670
mp 302 5033 5044
mp 421 5045 1670
mp 417 5031 5046
mp 1355 5047 1670
mp 1359 5048 1670
mp 1151 5049 1670
mp 1363 4765 5050
mp 421 5051 1670
mp 4740 4741 5052
intro 5053
mp 4732 4736 5054
intro 5055
intro 5056
intro 5057
intro 5058
gen 5059
gen 5060
gen 5061
gen 5062
gen 5063
mp 1382 4731 5064
intro 5065
imp 4769 191
imp 4856 4778
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 1263 5072
imp 1837 5073
imp 5074 89
imp 1716 5075
imp 5076 89
imp 5077 89
imp 5067 5078
imp 5079 89
imp 5080 5072
imp 1263 5081
imp 1837 5082
imp 4808 191
= 722 909
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 337 5089
imp 5090 89
imp 5091 89
imp 4930 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 298 5097
imp 4804 5098
imp 5099 89
imp 908 5100
imp 5101 89
imp 5102 89
imp 5084 5103
imp 5104 89
imp 5105 5097
imp 298 5106
imp 4804 5107
all 5108
spec 965 127 1670
spec 5109 112 5110
spec 5083 17 5111
mp 1276 5112 1670
mp 417 5113 1670
mp 1355 5114 1670
= 4476 17
imp 5116 89
all 5117
imp 5118 89
= 1721 4448
imp 5120 89
all 5121
imp 5122 89
imp 4492 4759
imp 5123 5124
= 1791 17
imp 5126 89
all 5127
imp 5128 89
imp 108 4934
imp 5129 5130
all 5131
spec 125 618 1670
spec 5132 2836 5133
spec 5125 5 5134
mp 1338 5135 1670
s 4458
+ 5137 1
= 5138 4295
imp 5139 89
all 5140
imp 5141 89
+ 4300 4458
= 17 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 5150 89
imp 4292 5151
imp 5152 89
imp 5153 89
imp 232 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
= 1334 127
imp 5163 89
all 5164
imp 5165 89
imp 4407 4045
all 5167
all 5168
s 4495
+ 5170 1
= 5171 4413
imp 5172 89
all 5173
imp 5174 89
+ 4418 4495
= 17 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5175 5181
imp 5182 89
imp 5183 89
imp 5169 5184
imp 5185 89
imp 5186 89
imp 232 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 1202 4045
all 5196
all 5197
imp 5198 1318
imp 5199 89
imp 5200 89
imp 232 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 4492
imp 5195 5210
imp 5166 5211
imp 4870 5212
= 289 747
imp 5214 89
all 5215
imp 5216 89
= 1721 252
imp 5218 89
all 5219
imp 5220 89
s 1286
= 169 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 4103
all 5227
all 5228
s 2109
* 5230 5
s 5231
= 619 5232
imp 5233 89
all 5234
imp 5235 89
* 1 5232
+ 5237 127
= 17 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5236 5243
imp 5244 89
imp 5245 89
imp 5229 5246
imp 5247 89
imp 5248 89
imp 232 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 3816 4103
all 5258
all 5259
imp 5260 3835
imp 5261 89
imp 5262 89
imp 232 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 108
imp 5257 5272
imp 5221 5273
imp 5217 5274
all 5275
= 289 780
imp 5277 89
all 5278
imp 5279 89
= 1791 112
imp 5281 89
all 5282
imp 5283 89
s 4029
= 169 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 4598
all 5290
all 5291
s 4403
* 5293 5
s 5294
= 619 5295
imp 5296 89
all 5297
imp 5298 89
* 1 5295
+ 5300 127
= 17 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5299 5306
imp 5307 89
imp 5308 89
imp 5292 5309
imp 5310 89
imp 5311 89
imp 232 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 1049 4598
all 5321
all 5322
imp 5323 1068
imp 5324 89
imp 5325 89
imp 232 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 108
imp 5320 5335
imp 5284 5336
imp 5280 5337
all 5338
all 5339
= 289 1286
imp 5341 89
all 5342
imp 5343 89
imp 4971 1221
imp 5345 89
imp 5346 89
imp 232 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 1049 4968
all 5356
all 5357
imp 5358 1068
imp 5359 89
imp 5360 89
imp 232 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 108
imp 5355 5370
imp 132 5371
imp 5344 5372
all 5373
all 5374
all 5375
spec 1271 252 1670
spec 5376 356 5377
spec 5340 17 5378
spec 5276 2836 5379
spec 5213 5 5380
spec 2651 252 2656
mp 2649 5382 2658
mp 1837 5383 1670
mp 3884 5381 5384
mp 4795 5385 1670
* 112 780
s 5387
+ 5388 1
= 5389 4413
imp 5390 89
all 5391
imp 5392 89
+ 4418 5387
= 17 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 89
imp 5169 5402
imp 5403 89
imp 5404 89
imp 232 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 4334 5413
imp 850 4103
all 5415
all 5416
* 112 1286
s 5418
+ 5419 1
= 5420 859
imp 5421 89
all 5422
imp 5423 89
+ 864 5418
= 17 5425
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 5424 5430
imp 5431 89
imp 5432 89
imp 5417 5433
imp 5434 89
imp 5435 89
imp 232 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 4930 5444
all 5445
spec 887 252 1670
spec 5446 112 5447
spec 5414 1 5448
mp 1329 5449 1670
mp 5162 5386 5450
mp 1862 5451 1670
mp 5119 5136 5452
intro 5453
mp 1338 1670 1670
intro 5455
intro 5456
mp 1340 1670 5457
intro 5458
dne 5459
mp 1338 5454 5460
intro 5461
mp 1333 1670 1670
intro 5463
intro 5464
mp 1340 1670 5465
intro 5466
dne 5467
mp 1333 5462 5468
intro 5469
mp 1341 1670 1670
intro 5471
intro 5472
mp 1343 1670 5473
intro 5474
dne 5475
mp 1341 5470 5476
intro 5477
mp 1343 1670 4707
intro 5479
dne 5480
mp 1329 5478 5481
intro 5482
mp 1344 5483 1670
mp 4745 1670 5484
intro 5485
gen 5486
mp 1346 5115 5487
intro 5488
dne 5489
intro 5490
intro 5491
intro 5492
intro 5493
intro 5494
gen 5495
gen 5496
gen 5497
gen 5498
gen 5499
mp 1373 5066 5500
intro 5501
= 311 5
imp 5503 89
all 5504
imp 5505 89
imp 192 121
imp 5506 5507
spec 973 5 1670
spec 5508 1 5509
= 1277 127
imp 5511 89
all 5512
imp 5513 89
= 1334 3821
imp 5515 89
all 5516
imp 5517 89
+ 3826 252
= 17 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 5526 89
imp 3981 5527
imp 5528 89
imp 5529 89
imp 232 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 1329 5506
imp 5538 5539
imp 5514 5540
= 2462 252
imp 5542 89
all 5543
imp 5544 89
imp 4048 4017
imp 5546 89
imp 5547 89
imp 232 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 4334 970
imp 5556 5557
imp 5545 5558
all 5559
imp 4631 4617
imp 5561 89
imp 5562 89
imp 232 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 4117 970
imp 5571 5572
imp 3194 5573
all 5574
all 5575
imp 4880 1221
imp 5577 89
imp 5578 89
imp 232 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5334 970
imp 5587 5588
imp 132 5589
all 5590
all 5591
all 5592
spec 1253 127 1670
spec 5593 112 5594
spec 5576 17 5595
spec 5560 5 5596
spec 5541 1 5597
mp 132 5598 1670
mp 1232 5599 1670
mp 1246 5600 1670
mp 970 5510 5601
imp 302 3218
spec 189 0 1670
spec 5603 1 5604
imp 1329 302
mp 1263 5037 1670
spec 5036 17 5607
spec 5606 1 5608
mp 1246 5609 1670
mp 302 5605 5610
subst 1643 1 0 1670 2769
mp 3217 5611 5612
intro 5613
mp 192 5602 5614
intro 5615
intro 5616
intro 5617
intro 5618
gen 5619
gen 5620
gen 5621
gen 5622
gen 5623
mp 1272 5502 5624
intro 5625
imp 1045 302
all 5627
imp 1256 5628
all 5629
imp 1017 302
all 5631
ind 1256
imp 4230 1018
spec 1020 5 1670
spec 5634 1 5635
mp 1017 5636 1670
subst 1643 1 51 5637 2769
spec 92 51 1670
subst 302 51 1 5638 5639
intro 5640
gen 5641
mp 5632 5633 5642
subst 1537 5 1080 3444 3433
spec 309 1 1670
spec 308 112 5645
imp 1900 302
spec 5647 1 1670
mp 1079 5648 3452
mp 302 5646 5649
mp 417 5650 1670
subst 302 1080 5 5644 5651
mp 298 1670 5652
intro 5653
gen 5654
mp 1086 2849 5655
intro 5656
dne 5657
intro 5658
gen 5659
intro 5660
gen 5661
mp 5630 5643 5662
intro 5663
gen 5664
mp 1259 5626 5665
intro 5666
imp 4856 89
all 5668
imp 4930 89
all 5670
imp 5671 89
spec 892 252 1670
spec 5672 1 5673
= 2912 112
imp 5675 89
all 5676
imp 5677 89
= 2949 5
imp 5679 89
all 5680
imp 5681 89
imp 4323 5527
imp 5683 89
imp 5684 89
imp 232 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
* 569 112
s 5694
+ 5695 1
= 5696 3821
imp 5697 89
all 5698
imp 5699 89
+ 3826 5694
= 17 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 5700 5706
imp 5707 89
imp 5708 89
imp 4323 5709
imp 5710 89
imp 5711 89
imp 232 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
* 576 127
s 5721
+ 5722 1
= 5723 4003
imp 5724 89
all 5725
imp 5726 89
+ 4008 5721
= 17 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5727 5733
imp 5734 89
imp 5735 89
imp 4551 5736
imp 5737 89
imp 5738 89
imp 232 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
= 2441 1
imp 4821 5748
imp 5747 5749
imp 4601 4644
imp 5751 89
imp 5752 89
imp 232 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 104
imp 4628 5762
all 5763
imp 5358 1104
imp 5765 89
imp 5766 89
imp 232 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5369 104
imp 5775 5776
all 5777
all 5778
spec 1120 569 1670
spec 5779 127 5780
spec 5764 311 5781
spec 5750 17 5782
imp 568 4103
all 5784
all 5785
= 5723 1548
imp 5787 89
all 5788
imp 5789 89
+ 1553 5721
= 17 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
imp 5798 89
imp 5786 5799
imp 5800 89
imp 5801 89
imp 232 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
+ 4029 576
= 169 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 4103
all 5816
all 5817
* 576 112
s 5819
+ 5820 1
+ 780 252
s 5822
* 5823 5
s 5824
= 5821 5825
imp 5826 89
all 5827
imp 5828 89
* 1 5825
+ 5830 5819
= 17 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5829 5836
imp 5837 89
imp 5838 89
imp 5818 5839
imp 5840 89
imp 5841 89
imp 232 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 4117 5850
+ 4087 569
= 169 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 4598
all 5857
all 5858
* 747 112
s 5860
+ 5861 1
+ 1286 127
s 5863
* 5864 5
s 5865
= 5862 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 5860
= 17 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
imp 5879 89
imp 5859 5880
imp 5881 89
imp 5882 89
imp 232 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5017 5891
all 5892
= 1721 4003
imp 5894 89
all 5895
imp 5896 89
+ 4008 569
= 17 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5897 5903
imp 5904 89
imp 5905 89
imp 4048 5906
imp 5907 89
imp 5908 89
imp 232 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 740 4968
all 5918
all 5919
imp 5920 834
imp 5921 89
imp 5922 89
imp 232 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
+ 4582 569
= 169 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 4968
all 5937
all 5938
+ 4029 127
s 5940
* 5941 5
s 5942
= 1162 5943
imp 5944 89
all 5945
imp 5946 89
* 1 5943
+ 5948 1160
= 17 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5947 5954
imp 5955 89
imp 5956 89
imp 5939 5957
imp 5958 89
imp 5959 89
imp 232 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5931 5968
all 5969
all 5970
imp 4655 5971
v n15
* 5 5973
s 5974
+ 5975 1
= 5976 258
imp 5977 89
all 5978
imp 5979 89
+ 263 5974
= 127 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 251 5988
imp 740 5989
all 5990
all 5991
imp 5992 834
imp 5993 89
imp 5994 89
imp 232 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 1156 5989
all 6004
all 6005
imp 6006 1180
imp 6007 89
imp 6008 89
imp 232 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6003 6017
all 6018
all 6019
imp 5017 6020
all 6021
spec 1197 569 1670
spec 6022 252 6023
spec 5972 112 6024
mp 5917 6025 1670
spec 5893 5 6026
spec 5851 1 6027
mp 4856 6028 1670
subst 5810 532 127 1670 6029
mp 5720 5783 6030
mp 5693 6031 1670
= 311 311
= 2912 2441
imp 6034 89
spec 6035 1 1670
refl 311
law 6037
mp 6033 6036 6038
intro 6039
subst 5682 311 17 6032 6040
mp 5678 1670 6041
intro 6042
gen 6043
mp 5669 5674 6044
intro 6045
dne 6046
mp 315 1670 6047
intro 6048
gen 6049
mp 131 1670 6050
intro 6051
dne 6052
intro 6053
intro 6054
intro 6055
gen 6056
gen 6057
gen 6058
gen 6059
gen 6060
mp 1254 5667 6061
intro 6062
+ 747 846
= 169 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 1137
all 6069
all 6070
+ 569 618
s 6072
* 6073 5
s 6074
= 1162 6075
imp 6076 89
all 6077
imp 6078 89
* 1 6075
+ 6080 1160
= 17 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6079 6086
imp 6087 89
imp 6088 89
imp 6071 6089
imp 6090 89
imp 6091 89
imp 232 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 2835 6100
all 6101
imp 1193 6102
all 6103
+ 576 0
= 169 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 924
all 6110
all 6111
s 2345
+ 6113 1
+ 252 0
s 6115
* 6116 5
s 6117
= 6114 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 2345
= 17 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
imp 6131 89
imp 6112 6132
imp 6133 89
imp 6134 89
imp 232 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 4266 6143
all 6144
ind 1193
+ 747 0
= 169 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 1137
all 6152
all 6153
+ 569 0
s 6155
* 6156 5
s 6157
= 722 6158
imp 6159 89
all 6160
imp 6161 89
* 1 6158
+ 6163 112
= 17 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6162 6169
imp 6170 89
imp 6171 89
imp 6154 6172
imp 6173 89
imp 6174 89
imp 232 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
= 1 69
= 70 17
spec 4251 1 4252
mp 4266 6186 1670
subst 1643 1 51 6187 2769
spec 53 5 1670
subst 6185 51 1 6188 6189
refl 59
law 6191
subst 6184 59 5 6190 6192
imp 568 1137
all 6194
all 6195
imp 6196 1562
imp 6197 89
imp 6198 89
imp 232 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
= 1 2970
refl 2968
law 6209
subst 6208 2968 17 2974 6210
subst 6207 17 2968 6211 1670
subst 6183 5 59 6193 6212
intro 6213
gen 6214
mp 6145 6146 6215
imp 2781 1302
all 6217
all 6218
imp 6219 2801
imp 6220 89
imp 6221 89
imp 232 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 5209 4337
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6230 6235
spec 4367 5 4368
spec 6236 1 6237
mp 2835 6238 1670
+ 780 1790
= 169 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 1302
all 6245
all 6246
* 569 127
s 6248
+ 6249 1
+ 576 620
s 6251
* 6252 5
s 6253
= 6250 6254
imp 6255 89
all 6256
imp 6257 89
* 1 6254
+ 6259 6248
= 17 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6258 6265
imp 6266 89
imp 6267 89
imp 6247 6268
imp 6269 89
imp 6270 89
imp 232 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
+ 1286 2109
= 169 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 4045
all 6285
all 6286
s 6064
* 6288 5
s 6289
= 722 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 112
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
imp 6303 89
imp 6287 6304
imp 6305 89
imp 6306 89
imp 232 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
* 311 252
* 2441 569
= 6317 1
* 112 2836
* 127 975
= 6320 2912
subst 1537 5 2836 1670 3433
refl 6319
law 6323
subst 6321 2836 5 6322 6324
* 1 854
= 1 6320
= 6320 1
* 1080 252
* 939 1
* 5 2912
= 6330 6331
spec 86 1 1670
spec 85 112 6333
spec 6332 252 6334
= 6317 4335
spec 2913 1 2914
refl 6316
law 6338
subst 6336 311 1080 6337 6339
= 1 6317
* 2441 1
* 127 59
= 6342 6343
* 2454 1
* 252 59
= 6345 6346
all 6347
spec 86 112 1670
spec 6348 1 6349
spec 6344 252 6350
subst 6341 6316 6319 6351 6339
subst 6328 6316 6329 6340 6352
subst 6328 6329 6326 6335 6353
subst 6327 6319 6326 6354 6324
subst 6318 6329 6326 6335 6340
subst 6318 6326 6319 6355 6356
subst 6318 6319 148 6325 6357
imp 568 4045
all 6359
all 6360
* 5721 780
s 6362
+ 6363 1
= 6364 1548
imp 6365 89
all 6366
imp 6367 89
+ 1553 6362
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6368 6374
imp 6375 89
imp 6376 89
imp 6361 6377
imp 6378 89
imp 6379 89
imp 232 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
s 133
+ 127 168
+ 252 112
s 6391
= 6392 1
+ 17 127
+ 51 6394
+ 252 356
= 1 6396
= 6396 1
+ 127 2920
+ 252 2922
= 6400 1
+ 51 133
+ 51 6391
= 6403 289
+ 1 252
= 1277 6405
spec 15 127 1670
spec 6406 17 6407
refl 6402
law 6409
subst 6404 133 6394 6408 6410
+ 252 289
+ 51 1277
= 6412 6413
+ 569 8
+ 5 2462
= 6415 6416
all 6417
spec 34 127 1670
spec 6418 51 6419
spec 6414 17 6420
subst 6401 6402 6395 6411 6421
= 6396 1277
refl 6390
law 6424
subst 6423 168 2920 2984 6425
subst 6398 6399 6395 6422 6426
subst 6397 6390 6395 6427 6425
+ 6394 51
+ 112 252
+ 6430 51
= 6431 1
+ 51 127
+ 17 6433
+ 112 289
+ 51 113
= 6435 6436
+ 127 8
+ 5 128
= 6438 6439
all 6440
spec 34 17 1670
spec 6441 51 6442
spec 6437 127 6443
+ 127 51
+ 17 6445
+ 252 51
+ 112 6447
= 6448 113
spec 6406 51 6407
refl 6446
law 6451
subst 6449 6445 6433 6450 6452
+ 6430 1
+ 112 1277
= 6454 6455
+ 127 5
+ 6457 1
= 6458 6438
all 6459
spec 23 17 1670
spec 6460 127 6461
spec 6456 51 6462
subst 6432 6446 6434 6453 6463
subst 6432 6434 6395 6444 6464
s 6394
= 1 6431
+ 6394 0
s 6468
+ 6430 0
s 6470
= 6471 193
add0 6394
law 6473
refl 6469
law 6475
subst 6472 6468 6394 6474 6476
addS 6394 0
law 6478
subst 6432 6469 6466 6477 6479
refl 6429
law 6481
subst 6467 6429 6466 6480 6482
= 6392 193
refl 6389
law 6485
subst 6484 133 6394 6408 6486
subst 6393 6466 6429 6483 6487
subst 6393 6429 6395 6465 6488
subst 6393 6395 6390 6428 6489
+ 780 576
= 169 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 1302
all 6496
all 6497
+ 576 252
s 6499
* 6500 5
s 6501
= 5696 6502
imp 6503 89
all 6504
imp 6505 89
* 1 6502
+ 6507 5694
= 17 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6506 6513
imp 6514 89
imp 6515 89
imp 6498 6516
imp 6517 89
imp 6518 89
imp 232 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
+ 1286 747
= 169 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 4045
all 6533
all 6534
s 1152
* 6536 5
s 6537
= 722 6538
imp 6539 89
all 6540
imp 6541 89
* 1 6538
+ 6543 112
= 17 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6542 6549
imp 6550 89
imp 6551 89
imp 6535 6552
imp 6553 89
imp 6554 89
imp 232 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
s 6528
= 169 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 4045
all 6569
all 6570
s 6536
* 6572 5
s 6573
= 5389 6574
imp 6575 89
all 6576
imp 6577 89
* 1 6574
+ 6579 5387
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6578 6585
imp 6586 89
imp 6587 89
imp 6571 6588
imp 6589 89
imp 6590 89
imp 232 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6563 6599
spec 5446 133 5447
spec 6600 311 6601
= 5821 6538
imp 6603 89
all 6604
imp 6605 89
+ 6543 5819
= 17 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
imp 6614 89
imp 6535 6615
imp 6616 89
imp 6617 89
imp 232 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 5209 6626
spec 6627 1 1670
mp 1914 6628 1670
mp 6527 6602 6629
subst 6388 6389 6390 6490 6630
subst 6315 6316 148 6358 6631
intro 6632
mp 2837 1670 1670
intro 6634
intro 6635
mp 2839 1670 6636
intro 6637
dne 6638
mp 2837 6633 6639
intro 6640
mp 1914 1670 1670
intro 6642
intro 6643
mp 2839 1670 6644
intro 6645
dne 6646
mp 1914 6641 6647
intro 6648
mp 2840 6649 1670
mp 6279 1670 6650
intro 6651
gen 6652
mp 2842 6239 6653
intro 6654
dne 6655
intro 6656
gen 6657
intro 6658
gen 6659
mp 6104 6216 6660
intro 6661
gen 6662
gen 6663
gen 6664
mp 1198 6063 6665
intro 6666
imp 2784 4172
imp 6668 89
imp 6669 89
imp 232 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 2812 104
imp 6678 6679
all 6680
all 6681
imp 1119 6682
all 6683
imp 4219 4205
imp 6685 89
imp 6686 89
imp 232 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 4230 104
imp 6695 6696
all 6697
all 6698
ind 1119
spec 4267 5 4268
mp 6695 6701 1670
subst 2584 51 1 4271 6702
intro 6703
intro 6704
gen 6705
gen 6706
mp 6699 6700 6707
= 17 2813
imp 6709 89
imp 1900 6710
imp 6711 89
imp 6712 89
all 6713
imp 4378 4309
imp 6715 89
imp 6716 89
imp 232 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 3992 2838
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6725 6730
imp 850 1302
all 6732
all 6733
imp 6734 1034
imp 6735 89
imp 6736 89
imp 232 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 1049 4045
all 6746
all 6747
imp 6748 1068
imp 6749 89
imp 6750 89
imp 232 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 4337
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6745 6764
all 6765
spec 1090 112 1670
spec 6766 17 6767
spec 6731 5 6768
mp 6678 6769 1670
= 112 17
* 17 569
= 6772 1
subst 1526 17 2836 4681 2520
= 6772 4335
imp 3981 3967
imp 6776 89
imp 6777 89
imp 232 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 4048 4564
imp 6787 89
imp 6788 89
imp 232 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 4072 2584
imp 6797 6798
imp 4655 104
imp 5571 6800
all 6801
spec 6802 5 1670
spec 6799 1 6803
= 112 253
imp 6805 89
imp 6786 6806
mp 6786 1670 1670
intro 6808
intro 6809
mp 6807 1670 6810
intro 6811
dne 6812
mp 6786 6804 6813
mp 3992 6814 4689
refl 253
law 6816
subst 6775 5 1 6815 6817
subst 6773 2836 17 6774 6818
mp 6805 1670 1670
intro 6820
intro 6821
mp 6807 1670 6822
intro 6823
dne 6824
subst 1695 253 17 6819 6825
mp 6771 1670 6826
intro 6827
gen 6828
mp 4375 4447 6829
intro 6830
dne 6831
mp 37 1670 6832
intro 6833
gen 6834
mp 6714 6770 6835
intro 6836
dne 6837
intro 6838
intro 6839
gen 6840
gen 6841
intro 6842
gen 6843
mp 6684 6708 6844
gen 6845
mp 1121 6667 6846
intro 6847
imp 6714 89
= 112 2836
imp 6850 89
imp 3992 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
* 620 17
s 6857
= 7 6858
imp 6859 89
all 6860
imp 6861 89
* 1 6858
+ 6863 5
= 112 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6862 6869
imp 6870 89
imp 6871 89
all 6872
= 252 244
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 242 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
all 6883
spec 393 5 1670
spec 6884 1 6885
spec 391 112 6886
= 127 4335
imp 6888 89
imp 4072 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
spec 6892 1 1670
= 127 225
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 223 6900
imp 6901 89
= 569 244
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 242 6907
imp 6908 89
= 569 1129
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 1128 6914
imp 6915 89
imp 6909 6916
imp 1202 6917
all 6918
all 6919
= 169 1207
imp 6921 89
all 6922
imp 6923 89
+ 1212 17
= 127 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6924 6930
imp 6931 89
imp 6932 89
imp 6920 6933
imp 6934 89
imp 6935 89
imp 6902 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
spec 3990 17 1670
s 2559
= 217 6943
imp 6944 89
all 6945
imp 6946 89
* 1 6943
+ 6948 51
= 112 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6947 6954
imp 6955 89
* 256 127
s 6957
= 911 6958
imp 6959 89
all 6960
imp 6961 89
* 1 6958
+ 6963 909
= 252 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6962 6969
imp 6970 89
imp 804 6971
imp 1049 6972
all 6973
all 6974
imp 6975 6872
imp 6976 89
imp 6977 89
imp 6956 6978
imp 6979 89
spec 6939 5 1670
mp 6956 1670 1670
= 722 2109
imp 6983 89
all 6984
imp 6985 89
= 7 441
imp 6987 89
all 6988
imp 6989 89
* 1 441
+ 6991 5
= 569 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
s 356
* 7000 252
s 7001
= 1124 7002
imp 7003 89
all 7004
imp 7005 89
* 1 7002
+ 7007 1122
= 569 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7006 7013
imp 7014 89
imp 6999 7015
imp 6986 7016
* 256 569
s 7018
= 1289 7019
imp 7020 89
all 7021
imp 7022 89
* 1 7019
+ 7024 1287
= 576 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7023 7030
imp 7031 89
imp 585 7032
imp 4407 7033
all 7034
spec 7035 5 1670
spec 7017 1 7036
= 3190 1790
imp 7038 89
all 7039
imp 7040 89
= 722 747
imp 7042 89
all 7043
imp 7044 89
= 722 5
imp 7046 89
all 7047
imp 7048 89
imp 4519 7049
imp 7045 7050
= 619 17
imp 7052 89
all 7053
imp 7054 89
imp 108 1363
imp 7055 7056
all 7057
spec 125 6 1670
spec 7058 569 7059
spec 7051 846 7060
mp 1049 7061 1670
spec 102 569 1670
mp 7041 7062 7063
mp 2781 7037 7064
mp 804 7065 1670
intro 7066
intro 7067
gen 7068
gen 7069
mp 6975 1670 7070
mp 6871 7071 1670
intro 7072
mp 6977 6982 7073
intro 7074
mp 6980 6981 7075
intro 7076
mp 6941 6942 7077
intro 7078
mp 3992 1670 7079
* 2785 17
s 7081
= 977 7082
imp 7083 89
all 7084
imp 7085 89
* 1 7082
+ 7087 975
= 112 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
= 619 7082
imp 7096 89
all 7097
imp 7098 89
+ 7087 127
= 112 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7099 7105
imp 7106 89
* 4293 112
s 7108
= 1334 7109
imp 7110 89
all 7111
imp 7112 89
* 1 7109
+ 7114 252
= 127 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7113 7120
imp 7121 89
= 7 7109
imp 7123 89
all 7124
imp 7125 89
+ 7114 5
= 127 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7126 7132
imp 7133 89
imp 7134 1695
imp 7122 7135
* 4411 127
s 7137
= 169 7138
imp 7139 89
all 7140
imp 7141 89
* 1 7138
+ 7143 17
= 252 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7142 7149
imp 7150 89
= 7 7138
imp 7152 89
all 7153
imp 7154 89
+ 7143 5
= 252 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 104
imp 7151 7164
all 7165
= 169 441
imp 7167 89
all 7168
imp 7169 89
+ 6991 17
= 569 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7170 7176
imp 7177 89
imp 6999 104
imp 7178 7179
all 7180
all 7181
= 576 519
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 517 7187
imp 7188 89
= 576 674
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 673 7194
imp 7195 89
imp 7196 104
imp 7189 7197
all 7198
all 7199
all 7200
spec 687 17 1670
spec 7201 5 7202
spec 7182 618 7203
spec 7166 112 7204
spec 7136 2836 7205
mp 7107 7206 1670
= 1334 620
imp 7208 89
all 7209
imp 7210 89
= 1721 846
imp 7212 89
all 7213
imp 7214 89
* 846 112
s 7216
= 7 7217
imp 7218 89
all 7219
imp 7220 89
* 1 7217
+ 7222 5
= 127 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7221 7228
imp 7229 89
= 817 7109
imp 7231 89
all 7232
imp 7233 89
+ 7114 815
= 127 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7234 7240
imp 7241 89
imp 7230 7242
imp 7215 7243
imp 2781 6972
all 7245
spec 7246 127 1670
spec 7244 1 7247
spec 92 618 1670
mp 7211 7248 7249
mp 6871 7250 1670
mp 7095 7207 7251
mp 6850 7080 7252
intro 7253
mp 6853 6895 7254
intro 7255
mp 6894 1670 7256
intro 7257
gen 7258
mp 6873 6887 7259
intro 7260
dne 7261
intro 7262
mp 1033 1670 1670
intro 7264
intro 7265
mp 1035 1670 7266
intro 7267
dne 7268
mp 1033 7263 7269
intro 7270
mp 853 1670 1670
intro 7272
intro 7273
mp 1035 1670 7274
intro 7275
dne 7276
mp 853 7271 7277
intro 7278
mp 1036 1670 1670
intro 7280
intro 7281
mp 1038 1670 7282
intro 7283
dne 7284
mp 1036 7279 7285
intro 7286
mp 232 1670 1670
intro 7288
intro 7289
mp 1038 1670 7290
intro 7291
dne 7292
mp 232 7287 7293
intro 7294
mp 1039 7295 1670
mp 6856 1670 7296
intro 7297
gen 7298
mp 1041 1670 7299
intro 7300
dne 7301
mp 6849 1670 7302
intro 7303
gen 7304
mp 1044 1670 7305
intro 7306
dne 7307
intro 7308
gen 7309
gen 7310
gen 7311
mp 1091 6848 7312
intro 7313
= 5 51
= 619 6943
imp 7316 89
all 7317
imp 7318 89
+ 6948 127
= 112 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7319 7325
imp 7326 89
= 7 6943
imp 7328 89
all 7329
imp 7330 89
+ 6948 5
= 112 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7331 7337
imp 7338 89
imp 7339 1636
imp 7327 7340
s 2569
= 169 7342
imp 7343 89
all 7344
imp 7345 89
* 1 7342
+ 7347 17
= 127 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7346 7353
imp 7354 89
= 7 7342
imp 7356 89
all 7357
imp 7358 89
+ 7347 5
= 127 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7359 7365
imp 7366 89
imp 7367 104
imp 7355 7368
all 7369
= 569 519
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 517 7375
imp 7376 89
= 569 674
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 673 7382
imp 7383 89
imp 7384 104
imp 7377 7385
all 7386
all 7387
all 7388
spec 687 5 1670
spec 7389 1 7390
spec 685 0 7391
spec 7370 17 7392
spec 7341 51 7393
mp 1005 7394 1670
mp 232 7395 1670
intro 7396
mp 1005 1670 1670
intro 7398
intro 7399
mp 1007 1670 7400
intro 7401
dne 7402
mp 1005 7397 7403
intro 7404
mp 993 1670 1670
intro 7406
intro 7407
mp 1007 1670 7408
intro 7409
dne 7410
mp 993 7405 7411
intro 7412
mp 1008 1670 1670
intro 7414
intro 7415
mp 1010 1670 7416
intro 7417
dne 7418
mp 1008 7413 7419
intro 7420
mp 1010 1670 7290
intro 7422
dne 7423
mp 232 7421 7424
intro 7425
mp 1011 7426 1670
mp 2503 1670 7427
intro 7428
gen 7429
mp 1013 1670 7430
intro 7431
dne 7432
mp 7315 1670 7433
intro 7434
gen 7435
mp 1016 1670 7436
intro 7437
dne 7438
intro 7439
gen 7440
gen 7441
mp 1021 7314 7442
intro 7443
+ 148 1
= 7445 17
imp 7446 89
all 7447
imp 7448 89
= 113 148
imp 7450 89
all 7451
imp 7452 89
= 128 146
imp 7454 89
all 7455
imp 7456 89
= 147 5
imp 7458 89
all 7459
imp 7460 89
imp 7461 692
imp 7457 7462
spec 2367 70 2368
spec 7463 5 7464
= 128 2441
imp 7466 89
all 7467
imp 7468 89
imp 302 7469
spec 332 17 1670
spec 7470 1 7471
spec 3220 1 3221
mp 97 7473 2763
subst 191 0 1 1670 3226
mp 191 1670 7475
intro 7476
mp 3218 7474 7477
mp 302 7472 7478
mp 7453 7465 7479
= 148 1
imp 7481 7461
spec 110 70 1670
spec 7482 5 7483
mp 967 7484 1670
mp 7449 7480 7485
intro 7486
mul0 17
law 7488
= 148 311
refl 70
law 7491
subst 7490 1 0 1670 7492
subst 7481 2702 0 7489 7493
= 1 148
subst 7495 70 5 1670 7492
subst 2584 70 0 7494 7496
mp 907 1670 7497
intro 7498
mp 192 7487 7499
mp 117 1670 7500
intro 7501
gen 7502
mp 969 1670 7503
intro 7504
dne 7505
intro 7506
intro 7507
gen 7508
gen 7509
mp 974 7444 7510
intro 7511
mp 957 1670 1670
intro 7513
intro 7514
mp 959 1670 7515
intro 7516
dne 7517
mp 954 1670 1670
intro 7519
intro 7520
mp 956 7518 7521
intro 7522
dne 7523
mp 901 7524 1670
mp 298 7525 1670
intro 7526
intro 7527
intro 7528
gen 7529
gen 7530
gen 7531
mp 966 7512 7532
intro 7533
imp 204 89
spec 616 1 1670
spec 615 5 7536
mp 7535 7537 1670
mp 186 1670 7538
intro 7539
dne 7540
intro 7541
gen 7542
gen 7543
mp 897 7534 7544
intro 7545
imp 1045 89
all 7547
imp 7548 89
imp 891 7549
all 7550
imp 1017 89
all 7552
imp 7553 89
ind 891
spec 7552 51 1670
mp 287 7556 3743
intro 7557
mp 7554 7555 7558
imp 2812 89
all 7560
imp 7561 89
* 1 17
spec 7560 7563 1670
* 112 569
s 7565
+ 7566 1
= 7567 2787
imp 7568 89
all 7569
imp 7570 89
+ 2792 7565
= 17 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7571 7577
imp 7578 89
imp 7579 89
imp 2784 7580
imp 7581 89
imp 7582 89
imp 232 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 1079 7591
* 112 576
s 7593
+ 7594 1
= 7595 859
imp 7596 89
all 7597
imp 7598 89
+ 864 7593
= 17 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7599 7605
imp 7606 89
imp 7607 89
imp 2824 7608
imp 7609 89
imp 7610 89
imp 232 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 1151 7619
all 7620
spec 887 17 1670
spec 7621 5 7622
spec 7592 1 7623
mp 845 7624 1670
mp 884 7564 7625
intro 7626
mp 7562 1670 7627
intro 7628
gen 7629
mp 890 1670 7630
intro 7631
dne 7632
intro 7633
gen 7634
mp 7551 7559 7635
gen 7636
mp 893 7546 7637
intro 7638
* 127 569
s 7640
+ 7641 1
= 7642 2787
imp 7643 89
all 7644
imp 7645 89
+ 2792 7640
= 17 7647
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 7646 7652
imp 7653 89
imp 7654 89
imp 2784 7655
imp 7656 89
imp 7657 89
imp 232 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
* 252 576
s 7667
+ 7668 1
= 7669 4295
imp 7670 89
all 7671
imp 7672 89
+ 4300 7667
= 17 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 7681 89
imp 4378 7682
imp 7683 89
imp 7684 89
imp 232 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
= 7 438
imp 7694 89
all 7695
imp 7696 89
* 1 438
+ 7698 5
= 569 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7697 7704
imp 7705 89
imp 7706 251
imp 4289 7707
all 7708
all 7709
imp 7710 89
imp 7681 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 585 251
imp 4407 7719
all 7720
all 7721
imp 7722 89
imp 4426 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
* 17 127
= 780 749
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 746 7737
imp 7738 89
imp 7739 251
imp 740 7740
all 7741
all 7742
imp 7743 89
imp 736 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
all 7752
all 7753
spec 772 5 1670
spec 7754 1 7755
spec 770 356 7756
spec 7731 7732 7757
* 569 747
s 7759
+ 7760 1
= 7761 4413
imp 7762 89
all 7763
imp 7764 89
+ 4418 7759
= 17 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7765 7771
imp 7772 89
imp 7773 89
imp 4410 7774
imp 7775 89
imp 7776 89
imp 232 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 5226 4045
all 7786
all 7787
* 576 780
s 7789
+ 7790 1
= 7791 5232
imp 7792 89
all 7793
imp 7794 89
+ 5237 7789
= 17 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7795 7801
imp 7802 89
imp 7803 89
imp 7788 7804
imp 7805 89
imp 7806 89
imp 232 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
= 112 225
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 223 7820
imp 7821 89
= 252 1294
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 1293 7827
imp 7828 89
imp 6880 7829
imp 4407 7830
all 7831
all 7832
= 112 7766
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7765 7838
imp 7839 89
imp 7840 89
imp 7833 7841
imp 7842 89
imp 7843 89
imp 7822 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
spec 7813 5 1670
spec 7847 1 1670
= 217 7342
imp 7852 89
all 7853
imp 7854 89
+ 7347 51
= 127 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7855 7861
imp 7862 89
= 289 846
imp 7864 89
all 7865
imp 7866 89
= 289 1790
imp 7868 89
all 7869
imp 7870 89
s 2601
= 7 7872
imp 7873 89
all 7874
imp 7875 89
* 1 7872
+ 7877 5
= 252 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7876 7883
imp 7884 89
imp 7885 7339
imp 7871 7886
spec 7709 0 1670
spec 7887 51 7888
spec 293 252 1670
mp 7867 7889 7890
mp 7863 7891 1670
mp 232 1670 7892
= 5 576
imp 7894 89
* 256 252
s 7896
= 1124 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 1122
= 569 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
+ 256 1
= 7911 2109
imp 7912 89
all 7913
imp 7914 89
+ 7000 1
= 7916 4403
imp 7917 89
all 7918
imp 7919 89
* 7000 569
s 7921
= 7 7922
imp 7923 89
all 7924
imp 7925 89
* 1 7922
+ 7927 5
= 576 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7926 7933
imp 7934 89
* 7000 127
s 7936
= 7 7937
imp 7938 89
all 7939
imp 7940 89
* 1 7937
+ 7942 5
= 252 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7941 7948
imp 7949 89
imp 7935 7950
imp 7920 7951
* 1 747
imp 756 7706
imp 5226 7954
all 7955
spec 7956 6 1670
spec 7952 7953 7957
= 7916 6
imp 7959 89
all 7960
imp 7961 89
imp 7049 7962
spec 175 6 1670
spec 7963 576 7964
mp 1202 7965 1670
mp 7915 7958 7966
= 722 780
imp 7968 89
all 7969
imp 7970 89
* 356 569
s 7972
= 7 7973
imp 7974 89
all 7975
imp 7976 89
* 1 7973
+ 7978 5
= 576 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7977 7984
imp 7985 89
= 1289 7922
imp 7987 89
all 7988
imp 7989 89
+ 7927 1287
= 576 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7990 7996
imp 7997 89
imp 7986 7998
imp 7971 7999
* 256 576
s 8001
= 4032 8002
imp 8003 89
all 8004
imp 8005 89
* 1 8002
+ 8007 4030
= 747 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8006 8013
imp 8014 89
imp 756 8015
imp 3998 8016
all 8017
spec 8018 5 1670
spec 8000 1 8019
mp 1202 8020 1670
all 7956
imp 5289 790
all 8023
all 8024
= 722 4403
imp 8026 89
all 8027
imp 8028 89
imp 681 7986
imp 8029 8030
imp 8025 8031
s 4087
= 169 8033
imp 8034 89
all 8035
imp 8036 89
* 168 780
s 8038
= 7 8039
imp 8040 89
all 8041
imp 8042 89
* 1 8039
+ 8044 5
= 1286 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8043 8050
imp 8051 89
imp 8052 756
imp 8037 8053
all 8054
all 8055
imp 7706 756
imp 5226 8057
imp 8056 8058
all 8059
* 168 1286
s 8061
= 7 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 5
= 4029 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
imp 8075 789
imp 568 8076
all 8077
all 8078
imp 585 789
imp 797 8080
imp 8079 8081
all 8082
all 8083
* 168 4029
s 8085
= 7 8086
imp 8087 89
all 8088
imp 8089 89
* 1 8086
+ 8091 5
= 4087 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8090 8097
imp 8098 89
= 1286 578
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 575 8104
imp 8105 89
imp 8099 8106
imp 568 8107
all 8108
all 8109
= 747 700
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 698 8115
imp 8116 89
imp 8117 8052
imp 797 8118
imp 8110 8119
all 8120
all 8121
all 8122
* 168 4087
s 8124
= 7 8125
imp 8126 89
all 8127
imp 8128 89
* 1 8125
+ 8130 5
= 4582 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 8129 8136
imp 8137 89
imp 8138 585
imp 568 8139
all 8140
all 8141
imp 804 8075
imp 797 8143
imp 8142 8144
all 8145
all 8146
all 8147
all 8148
= 4952 782
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 779 8154
imp 8155 89
imp 8156 585
imp 568 8157
all 8158
all 8159
= 4087 578
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 575 8165
imp 8166 89
imp 804 8167
imp 797 8168
imp 8160 8169
all 8170
all 8171
all 8172
all 8173
all 8174
spec 813 252 1670
spec 8175 127 8176
spec 8149 112 8177
spec 8123 17 8178
spec 8084 1790 8179
spec 8060 5 8180
spec 8032 1 8181
mp 8022 8182 1670
mp 4289 8183 1670
mp 251 8184 1670
mp 7706 8021 8185
mp 7910 7967 8186
intro 8187
= 25 747
imp 8189 89
all 8190
imp 8191 89
imp 2584 89
imp 8193 7049
imp 121 8194
spec 210 5 1670
spec 8195 576 8196
= 722 6
imp 8198 89
all 8199
imp 8200 89
imp 8201 121
spec 325 5 1670
spec 8202 576 8203
mp 4289 8204 1670
mp 8192 8197 8205
mp 7895 8206 1670
mp 1202 8188 8207
mp 1136 1670 8208
intro 8209
* 17 1286
s 8211
+ 8212 1
s 6
* 8214 127
s 8215
= 8213 8216
imp 8217 89
all 8218
imp 8219 89
* 1 8216
+ 8221 8211
= 252 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8220 8227
imp 8228 89
subst 1537 5 576 1670 3433
* 5293 127
s 8231
= 1289 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 1287
= 252 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
* 2109 112
s 8246
= 7 8247
imp 8248 89
all 8249
imp 8250 89
* 1 8247
+ 8252 5
= 127 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 8251 8258
imp 8259 89
= 1791 8247
imp 8261 89
all 8262
imp 8263 89
+ 8252 576
= 127 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8264 8270
imp 8271 89
* 4403 127
s 8273
= 2110 8274
imp 8275 89
all 8276
imp 8277 89
* 1 8274
+ 8279 747
= 252 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8278 8285
imp 8286 89
= 7 8274
imp 8288 89
all 8289
imp 8290 89
+ 8279 5
= 252 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8291 8297
imp 8298 89
= 576 1
imp 8299 8300
imp 8287 8301
* 5222 252
s 8303
= 169 8304
imp 8305 89
all 8306
imp 8307 89
* 1 8304
+ 8309 17
= 569 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 8308 8315
imp 8316 89
= 7 8304
imp 8318 89
all 8319
imp 8320 89
+ 8309 5
= 569 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 8321 8327
imp 8328 89
imp 8329 104
imp 8317 8330
all 8331
= 169 7973
imp 8333 89
all 8334
imp 8335 89
+ 7978 17
= 576 8337
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
imp 8336 8342
imp 8343 89
imp 7986 104
imp 8344 8345
all 8346
all 8347
= 747 519
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 517 8353
imp 8354 89
= 747 674
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 673 8360
imp 8361 89
imp 8362 104
imp 8355 8363
all 8364
all 8365
all 8366
spec 687 112 1670
spec 8367 17 8368
spec 8348 576 8369
spec 8332 569 8370
spec 8302 1 8371
* 2109 252
s 8373
= 1791 8374
imp 8375 89
all 8376
imp 8377 89
* 1 8374
+ 8379 576
= 569 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8378 8385
imp 8386 89
= 2110 2109
imp 8388 89
all 8389
imp 8390 89
+ 4403 1
= 8392 4403
imp 8393 89
all 8394
imp 8395 89
* 4403 569
s 8397
= 7 8398
imp 8399 89
all 8400
imp 8401 89
* 1 8398
+ 8403 5
= 576 8404
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 8402 8409
imp 8410 89
imp 8411 8299
imp 8396 8412
spec 7956 576 1670
spec 8413 569 8414
spec 92 1790 1670
mp 8391 8415 8416
mp 8387 8417 1670
mp 8272 8372 8418
= 169 482
imp 8420 89
all 8421
imp 8422 89
* 1 482
+ 8424 17
= 252 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8423 8430
imp 8431 89
subst 8432 5 576 1670 1670
mp 8260 8419 8433
subst 8245 569 1 8434 1670
subst 8229 576 5 8230 8435
mp 1136 1670 8436
intro 8437
mp 7895 8210 8438
intro 8439
dne 8440
intro 8441
intro 8442
gen 8443
gen 8444
mp 4378 1670 8445
mp 7681 8446 1670
intro 8447
mp 7684 7893 8448
intro 8449
mp 7687 7851 8450
intro 8451
mp 7849 7850 8452
intro 8453
intro 8454
mp 7710 1670 1670
intro 8456
intro 8457
mp 7712 1670 8458
intro 8459
dne 8460
mp 7710 8455 8461
intro 8462
mp 7681 1670 1670
intro 8464
intro 8465
mp 7712 1670 8466
intro 8467
dne 8468
mp 7681 8463 8469
intro 8470
mp 7713 8471 1670
mp 7815 1670 8472
intro 8473
gen 8474
mp 7715 1670 8475
intro 8476
dne 8477
mp 7785 1670 8478
intro 8479
gen 8480
mp 7718 7758 8481
intro 8482
dne 8483
intro 8484
mp 736 1670 1670
intro 8486
intro 8487
mp 835 1670 8488
intro 8489
dne 8490
mp 736 8485 8491
intro 8492
mp 833 1670 1670
intro 8494
intro 8495
mp 835 1670 8496
intro 8497
dne 8498
mp 833 8493 8499
intro 8500
mp 836 1670 1670
intro 8502
intro 8503
mp 838 1670 8504
intro 8505
dne 8506
mp 836 8501 8507
intro 8508
mp 838 1670 7290
intro 8510
dne 8511
mp 232 8509 8512
intro 8513
mp 839 8514 1670
mp 7693 1670 8515
intro 8516
gen 8517
mp 841 1670 8518
intro 8519
dne 8520
mp 7666 1670 8521
intro 8522
gen 8523
mp 844 1670 8524
intro 8525
dne 8526
intro 8527
gen 8528
gen 8529
gen 8530
mp 888 7639 8531
intro 8532
* 356 576
s 8534
= 7 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 5
= 747 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
imp 8548 89
all 8549
imp 789 89
all 8551
imp 8552 89
= 1286 244
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 242 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
all 8563
spec 393 569 1670
spec 8564 252 8565
spec 8553 5 8566
= 169 8535
imp 8568 89
all 8569
imp 8570 89
+ 8540 17
= 747 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8571 8577
imp 8578 89
* 618 747
s 8580
= 7 8581
imp 8582 89
all 8583
imp 8584 89
* 1 8581
+ 8586 5
= 780 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8585 8592
imp 8593 89
* 618 569
s 8595
= 169 8596
imp 8597 89
all 8598
imp 8599 89
* 1 8596
+ 8601 17
= 576 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8600 8607
imp 8608 89
= 7 8596
imp 8610 89
all 8611
imp 8612 89
+ 8601 5
= 576 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8613 8619
imp 8620 89
imp 8621 104
imp 8609 8622
* 620 576
s 8624
= 169 8625
imp 8626 89
all 8627
imp 8628 89
* 1 8625
+ 8630 17
= 747 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8629 8636
imp 8637 89
= 7 8625
imp 8639 89
all 8640
imp 8641 89
+ 8630 5
= 747 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8642 8648
imp 8649 89
imp 8650 104
imp 8638 8651
all 8652
* 356 747
s 8654
= 169 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 17
= 780 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
= 7 8655
imp 8669 89
all 8670
imp 8671 89
+ 8660 5
= 780 8673
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 8672 8678
imp 8679 89
imp 8680 104
imp 8668 8681
all 8682
all 8683
= 1286 519
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 517 8689
imp 8690 89
= 1286 674
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 673 8696
imp 8697 89
imp 8698 104
imp 8691 8699
all 8700
all 8701
all 8702
spec 687 252 1670
spec 8703 127 8704
spec 8684 17 8705
spec 8653 1 8706
spec 8623 5 8707
= 722 127
imp 8709 89
all 8710
imp 8711 89
= 619 252
imp 8713 89
all 8714
imp 8715 89
imp 8594 8621
imp 8716 8717
imp 740 8053
all 8719
spec 8720 17 1670
spec 8718 1 8721
mp 8712 8722 1670
mp 8548 8723 1670
mp 6999 8708 8724
mp 7178 8725 1670
subst 8594 1 5 8726 1670
mp 8579 1670 8727
intro 8728
gen 8729
mp 8550 8567 8730
intro 8731
dne 8732
intro 8733
intro 8734
intro 8735
gen 8736
gen 8737
gen 8738
gen 8739
gen 8740
gen 8741
gen 8742
mp 814 8533 8743
intro 8744
imp 421 341
imp 302 8746
all 8747
+ 252 17
+ 8749 1
= 8750 5
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 8748 8755
imp 8756 89
imp 8757 89
imp 302 8758
imp 8759 89
imp 8760 89
all 8761
+ 569 112
+ 8763 1
= 8764 5
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 344 8769
imp 8770 89
imp 8771 89
imp 302 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
spec 354 113 1670
spec 8777 5 8778
imp 789 251
imp 1049 8780
all 8781
all 8782
imp 8783 89
imp 1103 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 756 707
imp 740 8793
all 8794
all 8795
imp 8796 89
all 8797
imp 1333 341
imp 302 8799
all 8800
imp 789 707
imp 1049 8802
all 8803
all 8804
imp 8805 89
all 8806
imp 8807 89
imp 3121 8808
imp 8801 8809
imp 302 8810
= 3190 5
imp 8812 89
all 8813
imp 8814 89
imp 8052 707
imp 568 8816
all 8817
all 8818
imp 8819 89
all 8820
imp 8821 89
imp 8815 8822
imp 344 8823
imp 302 8824
all 8825
= 4029 578
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 575 8831
imp 8832 89
imp 8833 707
imp 568 8834
all 8835
all 8836
imp 8837 89
all 8838
imp 8839 89
imp 4519 8840
imp 344 8841
imp 302 8842
all 8843
all 8844
spec 720 127 1670
spec 8845 112 8846
spec 8826 17 8847
spec 8811 1 8848
mp 302 8849 1670
mp 8748 8850 1670
= 1277 8749
imp 8852 89
all 8853
imp 8854 89
= 2462 8763
imp 8856 89
all 8857
imp 8858 89
imp 8768 3121
imp 8859 8860
= 3190 17
imp 8862 89
all 8863
imp 8864 89
imp 108 8815
imp 8865 8866
all 8867
spec 125 127 1670
spec 8868 6457 8869
spec 8861 1 8870
= 6457 6457
spec 8853 5 1670
refl 6457
law 8874
mp 8872 8873 8875
intro 8876
mp 8855 8871 8877
mp 8754 8878 1670
mp 2364 8851 8879
imp 8052 251
imp 1202 8881
all 8882
all 8883
imp 8884 89
imp 3942 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
* 620 112
s 8894
= 619 8895
imp 8896 89
all 8897
imp 8898 89
* 1 8895
+ 8900 127
= 5 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8899 8906
imp 8907 89
= 127 7699
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 7697 8913
imp 8914 89
= 112 7699
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 7697 8920
imp 8921 89
imp 8915 8922
imp 1049 8923
all 8924
all 8925
imp 8926 89
imp 8908 8927
imp 8928 89
imp 8929 89
all 8930
imp 1333 473
imp 302 8932
all 8933
imp 1720 554
imp 302 8935
all 8936
* 846 127
s 8938
= 169 8939
imp 8940 89
all 8941
imp 8942 89
* 1 8939
+ 8944 17
= 5 8945
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 8943 8950
imp 8951 89
= 252 578
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 575 8957
imp 8958 89
imp 8959 592
imp 1202 8960
all 8961
all 8962
imp 8963 89
imp 8952 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 337 8969
imp 8937 8970
imp 550 8971
imp 337 425
imp 302 8973
all 8974
= 5 7171
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 7170 8980
imp 8981 89
= 569 749
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 746 8987
imp 8988 89
= 112 749
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 746 8994
imp 8995 89
imp 8989 8996
imp 568 8997
all 8998
all 8999
imp 9000 89
imp 8982 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 421 9006
imp 8975 9007
imp 417 9008
all 9009
spec 608 1 1670
spec 607 5 9011
spec 9010 112 9012
spec 8972 17 9013
mp 298 9014 1670
mp 8934 9015 1670
= 8764 17
imp 9017 89
all 9018
imp 9019 89
= 113 8763
imp 9021 89
all 9022
imp 9023 89
+ 576 127
= 128 9025
imp 9026 89
all 9027
imp 9028 89
+ 9025 1
= 9030 5
imp 9031 89
all 9032
imp 9033 89
imp 9034 692
imp 9029 9035
spec 2367 8749 2368
spec 9036 5 9037
+ 17 252
= 9039 8749
spec 9022 252 1670
spec 2962 252 2963
mp 9040 9041 9042
intro 9043
mp 9024 9038 9044
mp 9020 9045 1670
mp 117 9016 9046
= 1721 3821
imp 9048 89
all 9049
imp 9050 89
+ 3826 569
= 17 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9051 9057
imp 9058 89
imp 8075 251
imp 3816 9060
all 9061
all 9062
imp 9063 89
imp 9059 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
spec 9070 1 1670
imp 789 8922
imp 1049 9074
all 9075
all 9076
imp 9077 89
imp 8908 9078
imp 9079 89
spec 8888 17 1670
mp 8908 1670 1670
= 252 7979
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 7977 9087
imp 9088 89
= 127 7979
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 7977 9094
imp 9095 89
imp 9089 9096
imp 7045 9097
= 252 749
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
imp 746 9103
imp 9104 89
imp 8989 9105
imp 3816 9106
all 9107
spec 9108 5 1670
spec 9098 1 9109
mp 1049 9110 1670
* 356 780
s 9112
= 7 9113
imp 9114 89
all 9115
imp 9116 89
* 1 9113
+ 9118 5
= 1286 9119
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 9117 9124
imp 9125 89
imp 9126 9089
imp 7045 9127
imp 8075 8989
imp 3816 9129
all 9130
spec 9131 5 1670
spec 9128 1 9132
mp 1049 9133 1670
mp 789 9134 1670
mp 8915 9111 9135
intro 9136
intro 9137
gen 9138
gen 9139
mp 9077 9082 9140
intro 9141
mp 9080 9081 9142
intro 9143
mp 8890 9073 9144
intro 9145
intro 9146
mp 8926 1670 1670
intro 9148
intro 9149
mp 8928 1670 9150
intro 9151
dne 9152
mp 8926 9147 9153
intro 9154
intro 9082
intro 9156
mp 8928 1670 9157
intro 9158
dne 9159
mp 8908 9155 9160
intro 9161
mp 8929 9162 1670
mp 9072 1670 9163
intro 9164
gen 9165
mp 8931 9047 9166
intro 9167
dne 9168
mp 8893 1670 9169
intro 9170
gen 9171
mp 8798 8880 9172
intro 9173
dne 9174
intro 9175
mp 8754 1670 1670
intro 9177
intro 9178
mp 8756 1670 9179
intro 9180
dne 9181
mp 8754 9176 9182
intro 9183
mp 8748 1670 1670
intro 9185
intro 9186
mp 8756 1670 9187
intro 9188
dne 9189
mp 8748 9184 9190
intro 9191
mp 8757 1670 1670
intro 9193
intro 9194
mp 8759 1670 9195
intro 9196
dne 9197
mp 8757 9192 9198
intro 9199
mp 8759 1670 1950
intro 9201
dne 9202
mp 302 9200 9203
intro 9204
mp 8760 9205 1670
mp 8792 1670 9206
intro 9207
gen 9208
mp 8762 8779 9209
intro 9210
dne 9211
gen 9212
gen 9213
gen 9214
gen 9215
mp 773 8745 9216
intro 9217
= 169 127
imp 9219 89
all 9220
imp 9221 89
imp 756 8922
imp 9222 9223
all 9224
all 9225
imp 9226 89
all 9227
imp 9228 89
imp 337 9229
all 9230
spec 9230 5 1670
mp 2620 9232 2662
intro 9233
= 169 618
imp 9235 89
all 9236
imp 9237 89
imp 9238 9223
all 9239
all 9240
imp 9241 89
all 9242
imp 9243 89
imp 480 9244
imp 9230 9245
all 9246
imp 236 708
all 9248
all 9249
imp 9250 89
all 9251
imp 9252 89
imp 2756 9253
ind 9230
= 0 244
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 242 9260
imp 9261 89
imp 7706 9262
imp 236 9263
all 9264
all 9265
spec 9251 0 1670
= 169 17
imp 9268 89
all 9269
imp 9270 89
spec 181 5 1670
= 722 0
imp 9273 89
all 9274
imp 9275 89
imp 97 7049
imp 9276 9277
spec 7058 0 7059
spec 9278 5 9279
mp 236 9280 1670
spec 97 5 1670
mp 2756 9281 9282
mp 9271 9272 9283
intro 9284
dne 9285
intro 9286
intro 9287
gen 9288
gen 9289
mp 9266 9267 9290
intro 9291
intro 9292
mp 9254 9255 9293
= 169 620
imp 9295 89
all 9296
imp 9297 89
imp 789 592
imp 9298 9299
all 9300
all 9301
imp 9302 89
all 9303
imp 9304 89
imp 7986 89
all 9306
imp 756 89
all 9308
imp 9309 89
= 780 244
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 242 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
all 9320
spec 393 252 1670
spec 9321 127 9322
spec 9310 5 9323
imp 8052 8996
imp 850 9325
all 9326
all 9327
imp 9328 89
all 9329
imp 9330 89
* 618 252
s 9332
= 169 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 17
= 5 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
imp 9105 8996
imp 740 9347
all 9348
all 9349
imp 9350 89
imp 9346 9351
imp 9352 89
imp 9353 89
all 9354
imp 1333 1822
imp 302 9356
all 9357
* 620 569
s 9359
= 169 9360
imp 9361 89
all 9362
imp 9363 89
* 1 9360
+ 9365 17
= 5 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 9364 9371
imp 9372 89
= 569 782
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 779 9378
imp 9379 89
= 112 782
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 779 9385
imp 9386 89
imp 9380 9387
imp 1049 9388
all 9389
all 9390
imp 9391 89
imp 9373 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 1333 9397
imp 9358 9398
imp 1263 9399
imp 337 1841
imp 302 9401
all 9402
= 5 8572
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 8571 9408
imp 9409 89
= 576 8045
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 8043 9415
imp 9416 89
= 112 8045
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 8043 9422
imp 9423 89
imp 9417 9424
imp 568 9425
all 9426
all 9427
imp 9428 89
imp 9410 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 1720 9434
imp 9403 9435
imp 3884 9436
all 9437
= 747 578
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 575 9443
imp 9444 89
imp 9445 592
imp 568 9446
all 9447
all 9448
imp 9449 89
imp 564 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 337 9455
imp 557 9456
imp 550 9457
all 9458
all 9459
spec 608 5 1670
spec 9460 112 9461
spec 9438 17 9462
spec 9400 1 9463
mp 417 9464 1670
imp 3888 1822
imp 302 9466
spec 9467 1 1670
mp 302 9468 1670
= 128 569
imp 9470 89
all 9471
imp 9472 89
= 25 252
imp 9474 89
all 9475
imp 9476 89
imp 2364 108
imp 9477 9478
spec 125 1 1670
spec 124 112 9480
spec 9479 252 9481
mp 421 9482 1670
mp 9473 9483 1670
mp 1720 9469 9484
intro 9485
intro 9486
gen 9487
mp 428 9465 9488
= 3190 127
imp 9490 89
all 9491
imp 9492 89
imp 4519 108
imp 8192 9494
spec 124 569 9480
spec 9495 112 9496
* 618 576
s 9498
= 7 9499
imp 9500 89
all 9501
imp 9502 89
* 1 9499
+ 9504 5
= 747 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 9503 9510
imp 9511 89
imp 9512 4895
= 8 780
imp 9514 89
all 9515
imp 9516 89
imp 789 9517
all 9518
= 8 1286
imp 9520 89
all 9521
imp 9522 89
imp 8560 9523
all 9524
all 9525
spec 613 569 1670
spec 9526 252 9527
spec 9519 17 9528
spec 9513 1 9529
mp 7986 9530 1670
mp 3888 9497 9531
mp 9493 9532 1670
mp 421 9489 9533
imp 8075 9387
imp 2781 9535
all 9536
all 9537
imp 9538 89
all 9539
imp 9540 89
spec 9539 1 1670
= 5 252
imp 9543 89
= 722 576
imp 9545 89
all 9546
imp 9547 89
= 569 8673
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 8672 9553
imp 9554 89
= 127 8673
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 8672 9560
imp 9561 89
imp 9555 9562
imp 9548 9563
= 252 8045
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 8043 9569
imp 9570 89
imp 9417 9571
imp 1202 9572
all 9573
spec 9574 5 1670
spec 9564 1 9575
mp 740 9576 1670
* 356 1286
s 9578
= 7 9579
imp 9580 89
all 9581
imp 9582 89
* 1 9579
+ 9584 5
= 4029 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9583 9590
imp 9591 89
imp 9592 9555
imp 9548 9593
imp 8099 9417
imp 1202 9595
all 9596
spec 9597 5 1670
spec 9594 1 9598
mp 740 9599 1670
mp 8052 9600 1670
mp 9105 9577 9601
intro 9602
= 25 569
imp 9604 89
all 9605
imp 9606 89
spec 8195 252 8196
spec 8202 252 8203
mp 850 9609 1670
mp 9607 9608 9610
mp 9544 9611 1670
mp 740 9603 9612
mp 8996 1670 9613
intro 9614
* 6 747
s 9616
= 169 9617
imp 9618 89
all 9619
imp 9620 89
* 1 9617
+ 9622 17
= 127 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9621 9628
imp 9629 89
subst 1537 5 252 1670 3433
* 846 780
s 9632
= 7 9633
imp 9634 89
all 9635
imp 9636 89
* 1 9633
+ 9638 5
= 1286 9639
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 9637 9644
imp 9645 89
* 1790 747
s 9647
= 7 9648
imp 9649 89
all 9650
imp 9651 89
* 1 9648
+ 9653 5
= 127 9654
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 9652 9659
imp 9660 89
= 619 9633
imp 9662 89
all 9663
imp 9664 89
+ 9638 127
= 1286 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9665 9671
imp 9672 89
* 1790 1286
s 9674
= 1334 9675
imp 9676 89
all 9677
imp 9678 89
* 1 9675
+ 9680 252
= 4029 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9679 9686
imp 9687 89
= 7 9675
imp 9689 89
all 9690
imp 9691 89
+ 9680 5
= 4029 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9692 9698
imp 9699 89
imp 9700 1695
imp 9688 9701
* 2109 4029
s 9703
= 169 9704
imp 9705 89
all 9706
imp 9707 89
* 1 9704
+ 9709 17
= 4087 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9708 9715
imp 9716 89
= 7 9704
imp 9718 89
all 9719
imp 9720 89
+ 9709 5
= 4087 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9721 9727
imp 9728 89
imp 9729 104
imp 9717 9730
all 9731
* 356 4087
s 9733
= 169 9734
imp 9735 89
all 9736
imp 9737 89
* 1 9734
+ 9739 17
= 4582 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9738 9745
imp 9746 89
= 7 9734
imp 9748 89
all 9749
imp 9750 89
+ 9739 5
= 4582 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9751 9757
imp 9758 89
imp 9759 104
imp 9747 9760
all 9761
all 9762
= 4952 519
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 517 9768
imp 9769 89
= 4952 674
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 673 9775
imp 9776 89
imp 9777 104
imp 9770 9778
all 9779
all 9780
all 9781
spec 687 780 1670
spec 9782 747 9783
spec 9763 252 9784
spec 9732 112 9785
spec 9702 1 9786
mp 9673 9787 1670
mp 9646 9788 1670
subst 9661 112 1 9789 1670
intro 9790
* 6 1286
s 9792
= 169 9793
imp 9794 89
all 9795
imp 9796 89
* 1 9793
+ 9798 17
= 4029 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9797 9804
imp 9805 89
refl 252
law 9807
subst 1842 252 5 9631 9808
subst 9806 5 252 9809 1670
mp 9646 9791 9810
subst 9630 252 5 9631 9811
mp 8996 1670 9812
intro 9813
mp 9544 9615 9814
intro 9815
dne 9816
intro 9817
intro 9818
gen 9819
gen 9820
mp 9328 9542 9821
intro 9822
intro 9823
mp 9350 1670 1670
intro 9825
intro 9826
mp 9352 1670 9827
intro 9828
dne 9829
mp 9350 9824 9830
intro 9831
mp 9346 1670 1670
intro 9833
intro 9834
mp 9352 1670 9835
intro 9836
dne 9837
mp 9346 9832 9838
intro 9839
mp 9353 9840 1670
mp 9541 1670 9841
intro 9842
gen 9843
mp 9355 9534 9844
intro 9845
dne 9846
mp 9331 1670 9847
intro 9848
gen 9849
mp 9307 9324 9850
intro 9851
dne 9852
mp 9305 1670 9853
intro 9854
gen 9855
mp 9228 1980 9856
intro 9857
dne 9858
intro 9859
= 25 168
imp 9861 89
all 9862
imp 9863 89
imp 186 108
imp 9864 9865
spec 124 193 9480
spec 9866 17 9867
spec 102 1 1670
mp 102 9868 9869
mp 480 9870 1670
mp 337 9860 9871
intro 9872
intro 9873
gen 9874
mp 9247 9294 9875
mp 9231 9234 9876
intro 9877
intro 9878
intro 9879
gen 9880
gen 9881
gen 9882
gen 9883
mp 721 9218 9884
intro 9885
+ 527 5
= 9887 252
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
imp 673 9892
imp 9893 89
+ 527 17
= 9895 252
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 517 9900
imp 9901 89
= 722 9333
imp 9903 89
all 9904
imp 9905 89
* 9333 1
+ 9907 112
= 9908 569
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9906 9913
imp 9914 89
= 7 9333
imp 9916 89
all 9917
imp 9918 89
+ 9907 5
= 9920 569
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 9919 9925
imp 9926 89
imp 9927 2584
imp 9915 9928
* 9360 1
+ 9930 17
= 9931 576
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9364 9936
imp 9937 89
= 7 9360
imp 9939 89
all 9940
imp 9941 89
+ 9930 5
= 9943 576
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 9942 9948
imp 9949 89
imp 9950 104
imp 9938 9951
all 9952
= 644 747
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 643 9958
imp 9959 89
= 362 747
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
imp 360 9965
imp 9966 89
imp 9967 104
imp 9960 9968
all 9969
all 9970
spec 663 127 1670
spec 9971 237 9972
spec 9953 5 9973
spec 9929 1 9974
+ 9338 5
= 569 9976
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 9919 9981
imp 9982 89
imp 9983 9927
* 571 1
+ 9985 5
= 9986 576
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 575 9991
imp 9992 89
imp 585 9993
all 9994
= 747 244
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 242 10000
imp 10001 89
= 376 747
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 242 10007
imp 10008 89
imp 10002 10009
all 10010
all 10011
spec 668 127 1670
spec 10012 112 10013
spec 9995 17 10014
spec 9984 5 10015
mp 526 10016 1670
mp 9902 9975 10017
spec 9984 1 10015
mp 681 10019 1670
mp 9894 10018 10020
intro 10021
intro 10022
gen 10023
gen 10024
gen 10025
gen 10026
gen 10027
mp 688 9886 10028
intro 10029
mp 242 1670 1670
intro 10031
intro 10032
mp 250 1670 10033
intro 10034
dne 10035
mp 242 1670 10036
mp 248 1670 1670
intro 10038
intro 10039
mp 250 1670 10040
intro 10041
dne 10042
spec 9897 1 1670
* 485 5
+ 10045 17
= 10046 1
refl 127
law 10048
subst 1823 127 244 1670 10049
= 10046 42
= 527 518
spec 66 238 1670
spec 10052 1 10053
refl 376
law 10055
subst 10051 375 243 10054 10056
subst 10047 244 127 10050 10057
mp 377 10044 10058
intro 10059
mp 9899 1670 10060
intro 10061
gen 10062
mp 247 10043 10063
intro 10064
dne 10065
mp 380 10037 10066
intro 10067
intro 10068
gen 10069
gen 10070
gen 10071
gen 10072
mp 669 10030 10073
intro 10074
imp 630 89
all 10076
+ 625 17
= 626 10078
= 2910 2961
= 127 112
imp 10080 10081
= 6405 13
= 252 5
imp 10083 10084
all 10085
spec 46 112 1670
spec 10086 17 10087
spec 10082 625 10088
+ 6857 127
= 10090 1
= 569 1
* 620 1
+ 10093 112
+ 6857 112
= 10094 10095
imp 337 2584
imp 121 10097
spec 214 5 1670
spec 10098 1 10099
= 722 620
imp 10101 89
all 10102
imp 10103 89
= 619 846
imp 10105 89
all 10106
imp 10107 89
+ 1053 112
= 10109 569
+ 10093 127
= 10111 569
imp 10112 204
imp 10110 10113
imp 10108 10114
= 1334 1790
imp 10116 89
all 10117
imp 10118 89
+ 1206 127
= 10120 576
* 846 1
+ 10122 252
= 10123 576
imp 10124 204
imp 10121 10125
imp 10119 10126
all 10127
= 1721 2109
imp 10129 89
all 10130
imp 10131 89
+ 3820 252
= 10133 747
* 1790 1
+ 10135 17
= 10136 747
imp 10137 204
imp 10134 10138
imp 10132 10139
all 10140
all 10141
= 619 4403
imp 10143 89
all 10144
imp 10145 89
+ 4002 112
= 10147 780
* 2109 1
+ 10149 17
= 10150 780
imp 10151 204
imp 10148 10152
imp 10146 10153
all 10154
all 10155
all 10156
= 626 1286
= 629 1286
imp 10159 204
imp 10158 10160
imp 624 10161
all 10162
all 10163
all 10164
all 10165
spec 638 252 1670
spec 10166 127 10167
spec 10157 17 10168
spec 10142 112 10169
spec 10128 1 10170
spec 10115 5 10171
mp 10104 10172 1670
mp 630 10173 1670
mp 627 10174 1670
mp 108 10100 10175
= 1334 846
imp 10177 89
all 10178
imp 10179 89
= 10090 569
= 10094 569
imp 10182 337
imp 10181 10183
imp 10180 10184
= 1721 1790
imp 10186 89
all 10187
imp 10188 89
+ 1206 252
= 10190 576
+ 10122 127
= 10192 576
imp 10193 204
imp 10191 10194
imp 10189 10195
all 10196
= 1791 2109
imp 10198 89
all 10199
imp 10200 89
+ 3820 569
= 10202 747
imp 10203 10138
imp 10201 10204
all 10205
all 10206
spec 10157 112 10168
spec 10207 17 10208
spec 10197 5 10209
spec 10185 1 10210
mp 624 10211 1670
mp 627 10212 1670
mp 630 10213 1670
mp 204 10176 10214
subst 1537 5 1 10215 3433
subst 1643 1 5 10216 2769
refl 10078
law 10218
subst 10096 5 1 10217 10219
= 1 10109
refl 629
law 10222
subst 10221 629 252 1670 10223
subst 10092 629 10078 10220 10224
subst 10091 252 10078 10225 1670
mp 10079 10089 10226
mp 6771 1670 10227
intro 10228
gen 10229
mp 10077 1670 10230
intro 10231
dne 10232
mp 37 1670 10233
intro 10234
gen 10235
mp 647 1670 10236
intro 10237
dne 10238
intro 10239
mp 655 1670 1670
intro 10241
intro 10242
mp 657 1670 10243
intro 10244
dne 10245
mp 655 10240 10246
intro 10247
mp 360 1670 1670
intro 10249
intro 10250
mp 657 1670 10251
intro 10252
dne 10253
mp 360 10248 10254
intro 10255
mp 658 10256 1670
intro 10257
mp 648 1670 1670
intro 10259
intro 10260
mp 650 1670 10261
intro 10262
dne 10263
mp 648 10258 10264
intro 10265
mp 643 1670 1670
intro 10267
intro 10268
mp 650 1670 10269
intro 10270
dne 10271
mp 643 10266 10272
intro 10273
mp 651 10274 1670
intro 10275
intro 10276
gen 10277
gen 10278
gen 10279
gen 10280
mp 664 10075 10281
intro 10282
s 10090
+ 10284 1
= 10285 10090
imp 10286 89
all 10287
imp 10288 89
spec 181 626 1670
+ 10109 1
= 10291 10090
imp 10292 89
all 10293
imp 10294 89
= 10285 10109
imp 10296 89
all 10297
imp 10298 89
+ 7216 252
s 10300
+ 10301 1
* 846 17
+ 10303 127
= 10302 10304
imp 10305 89
all 10306
imp 10307 89
+ 10304 1
= 10309 5
imp 10310 89
all 10311
imp 10312 89
= 10302 5
imp 10314 89
all 10315
imp 10316 89
imp 10313 10317
imp 10308 10318
* 1790 127
+ 10320 569
s 10321
+ 10322 1
= 10323 17
imp 10324 89
all 10325
imp 10326 89
= 10323 5
imp 10328 89
all 10329
imp 10330 89
imp 108 10331
imp 10327 10332
all 10333
s 626
spec 125 10335 1670
spec 10334 629 10336
spec 10319 626 10337
+ 6857 620
+ 10339 1
= 10340 10109
imp 10341 89
all 10342
imp 10343 89
= 10285 10339
imp 10345 89
all 10346
imp 10347 89
+ 7216 846
= 10302 10349
imp 10350 89
all 10351
imp 10352 89
+ 10349 1
= 10354 5
imp 10355 89
all 10356
imp 10357 89
imp 10358 10317
imp 10353 10359
+ 625 618
spec 10334 10361 10336
spec 10360 629 10362
+ 6857 618
+ 10364 1
= 10365 10339
imp 10366 89
all 10367
imp 10368 89
= 10285 10364
imp 10370 89
all 10371
imp 10372 89
+ 7216 620
= 10302 10374
imp 10375 89
all 10376
imp 10377 89
+ 10374 1
= 10379 5
imp 10380 89
all 10381
imp 10382 89
imp 10383 10317
imp 10378 10384
+ 625 356
spec 10334 10386 10336
spec 10385 10361 10387
= 10335 10386
= 10284 1
imp 10390 10317
spec 110 10335 1670
spec 10391 10386 10392
= 1 10364
addS 625 112
law 10395
refl 10386
law 10397
subst 10394 10386 10335 10396 10398
mp 10389 10393 10399
mp 10373 10388 10400
+ 6857 1
= 10402 6857
imp 10403 89
all 10404
imp 10405 89
+ 7216 1
= 10407 7216
imp 10408 89
all 10409
imp 10410 89
+ 7216 5
= 10379 10412
imp 10413 89
all 10414
imp 10415 89
imp 4749 10416
imp 10411 10417
+ 10320 1
= 10419 10320
imp 10420 89
all 10421
imp 10422 89
+ 10320 17
+ 10424 1
+ 10320 5
= 10425 10426
imp 10427 89
all 10428
imp 10429 89
imp 108 10430
imp 10423 10431
all 10432
+ 8373 1
= 10434 112
imp 10435 89
all 10436
imp 10437 89
+ 8373 17
+ 10439 1
= 10440 135
imp 10441 89
all 10442
imp 10443 89
imp 108 10444
imp 10438 10445
all 10446
all 10447
spec 144 625 1670
spec 10448 625 10449
spec 10433 356 10450
spec 10418 618 10451
spec 92 625 1670
mp 10406 10452 10453
mp 624 10454 1670
mp 10369 10401 10455
mp 10348 10363 10456
+ 1053 1
= 10458 10109
imp 10459 89
all 10460
imp 10461 89
= 10340 1053
imp 10463 89
all 10464
imp 10465 89
= 10354 10303
imp 10467 89
all 10468
imp 10469 89
+ 10303 1
= 10471 5
imp 10472 89
all 10473
imp 10474 89
imp 10475 10358
imp 10470 10476
+ 10320 1790
+ 10478 1
= 10479 17
imp 10480 89
all 10481
imp 10482 89
= 10479 5
imp 10484 89
all 10485
imp 10486 89
imp 108 10487
imp 10483 10488
all 10489
spec 125 10361 1670
spec 10490 628 10491
spec 10477 629 10492
* 620 168
+ 10494 1
= 10495 1053
imp 10496 89
all 10497
imp 10498 89
= 10340 10494
imp 10500 89
all 10501
imp 10502 89
* 846 356
= 10354 10504
imp 10505 89
all 10506
imp 10507 89
+ 10504 1
= 10509 5
imp 10510 89
all 10511
imp 10512 89
imp 10513 10358
imp 10508 10514
* 618 6
spec 10490 10516 10491
spec 10515 628 10517
= 10361 10516
= 10339 1
imp 10520 10358
spec 110 10361 1670
spec 10521 10516 10522
= 1 10494
mulS 618 5
law 10525
refl 10516
law 10527
subst 10524 10516 10361 10526 10528
mp 10519 10523 10529
mp 10503 10518 10530
= 10509 1206
imp 10532 89
all 10533
imp 10534 89
imp 7049 10535
imp 7215 10536
= 1791 1790
imp 10538 89
all 10539
imp 10540 89
* 1790 17
+ 10542 1
= 10543 3820
imp 10544 89
all 10545
imp 10546 89
imp 108 10547
imp 10541 10548
all 10549
= 2110 112
imp 10551 89
all 10552
imp 10553 89
* 2109 17
+ 10555 1
= 10556 148
imp 10557 89
all 10558
imp 10559 89
imp 108 10560
imp 10554 10561
all 10562
all 10563
spec 157 618 1670
spec 10564 618 10565
spec 10550 6 10566
spec 10537 1 10567
mp 7211 10568 7249
mp 186 10569 1670
mp 10499 10531 10570
mp 10466 10493 10571
= 629 629
spec 10460 17 1670
mp 10573 10574 10223
intro 10575
mp 10462 10572 10576
mp 10344 10457 10577
mp 10299 10338 10578
= 629 626
= 10109 1
imp 10581 10313
spec 110 629 1670
spec 10582 626 10583
= 1 10090
refl 626
law 10586
subst 10585 626 252 1670 10587
subst 10581 252 626 10588 1670
mp 10580 10584 10589
mp 10295 10579 10590
mp 10289 10290 10591
intro 10592
mp 186 10593 7538
intro 10594
dne 10595
intro 10596
intro 10597
intro 10598
gen 10599
gen 10600
gen 10601
gen 10602
gen 10603
gen 10604
mp 639 10283 10605
intro 10606
imp 1643 89
spec 210 1 1670
spec 209 5 10609
imp 345 337
spec 206 5 1670
spec 10611 1 10612
mp 200 10613 1670
mp 204 10610 10614
subst 1643 1 5 1670 2769
mp 104 4236 10616
mp 108 1670 10617
intro 10618
mp 10608 10615 10619
intro 10620
gen 10621
gen 10622
mp 617 10607 10623
intro 10624
+ 5 243
= 10626 127
spec 9475 243 1670
* 5 485
+ 17 10629
= 10630 1
spec 3655 243 3656
subst 10631 244 127 10050 10632
mp 10627 10628 10633
intro 10634
mp 9477 1670 10635
intro 10636
gen 10637
mp 247 10043 10638
intro 10639
dne 10640
intro 10641
gen 10642
gen 10643
gen 10644
gen 10645
mp 614 10625 10646
intro 10647
= 7 127
imp 10649 89
all 10650
imp 10651 89
* 6 252
s 10653
* 10654 1
* 9333 17
s 10656
= 10655 10657
imp 10658 89
all 10659
imp 10660 89
imp 10652 10661
all 10662
imp 10663 89
all 10664
imp 204 425
imp 302 10666
all 10667
* 6 569
s 10669
* 10670 1
* 7973 17
s 10672
= 10671 10673
imp 10674 89
all 10675
imp 10676 89
imp 480 10677
all 10678
imp 10679 89
all 10680
imp 10681 89
imp 10668 10682
imp 417 10683
spec 499 17 1670
spec 10684 5 10685
mp 550 10686 1670
mp 557 10687 1670
+ 9338 112
= 5 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 9906 10694
imp 10695 89
imp 756 8996
imp 740 10697
all 10698
all 10699
imp 10700 89
imp 10696 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
s 10045
* 484 252
+ 10708 17
* 10707 10709
+ 252 10710
= 10711 519
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 517 10716
imp 10717 89
* 9360 112
s 10719
* 9359 576
+ 10721 127
* 10720 10722
+ 576 10723
= 10724 578
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 575 10729
imp 10730 89
imp 585 10731
imp 568 10732
all 10733
all 10734
imp 10735 89
imp 10718 10736
imp 10737 89
s 375
* 237 127
+ 10740 5
* 10739 10741
+ 127 10742
spec 10704 10743 1670
= 25 484
imp 10745 89
all 10746
imp 10747 89
imp 121 8201
spec 175 5 1670
spec 10749 237 10750
= 128 484
imp 10752 89
all 10753
imp 10754 89
= 113 252
imp 10756 89
all 10757
imp 10758 89
imp 2364 121
imp 10759 10760
spec 2555 112 2556
spec 10761 237 10762
mp 3873 10763 1670
= 2602 484
imp 10765 89
all 10766
imp 10767 89
= 128 2601
imp 10769 89
all 10770
imp 10771 89
* 51 252
= 1277 10773
imp 10774 89
all 10775
imp 10776 89
+ 10773 1
= 10778 5
imp 10779 89
all 10780
imp 10781 89
imp 10782 2364
imp 10777 10783
spec 3124 2569 3125
spec 10784 237 10785
= 112 2569
spec 3137 2569 3138
= 1 2601
spec 56 112 1670
refl 2569
law 10791
subst 10789 2569 112 10790 10792
mp 10787 10788 10793
mp 10772 10786 10794
= 289 356
imp 10796 89
all 10797
imp 10798 89
= 289 618
imp 10800 89
all 10801
imp 10802 89
= 10778 625
imp 10804 89
all 10805
imp 10806 89
imp 2364 10807
imp 10803 10808
= 289 620
imp 10810 89
all 10811
imp 10812 89
= 2560 1053
imp 10814 89
all 10815
imp 10816 89
imp 108 10817
imp 10813 10818
all 10819
spec 2641 168 2642
spec 10820 112 10821
spec 10809 112 10822
spec 293 17 1670
mp 10799 10823 10824
mp 2440 10825 3209
mp 10768 10795 10826
mp 10755 10764 10827
mp 10748 10751 10828
mp 517 1670 10829
* 1 10741
+ 10831 127
* 10832 238
+ 10833 5
= 10743 10834
spec 10713 10832 1670
s 527
* 10837 10709
+ 252 10838
* 1 10709
+ 10840 252
* 10841 485
+ 10842 17
= 10839 10843
s 9907
* 9332 569
+ 10846 5
* 10845 10847
+ 569 10848
* 1 10847
+ 10850 569
* 10851 9333
+ 10852 5
= 10849 10853
all 10854
s 9930
* 9359 17
+ 10857 5
* 10856 10858
+ 17 10859
* 1 10858
+ 10861 17
* 10862 9360
+ 10863 5
= 10860 10864
all 10865
all 10866
spec 512 237 1670
spec 10867 127 10868
spec 10855 5 10869
spec 10844 1 10870
mp 10835 10836 10871
intro 10872
mp 10715 10830 10873
intro 10874
mp 10718 1670 10875
= 9985 10723
imp 10877 89
all 10878
imp 10879 89
* 8535 1
= 10881 5
imp 10882 89
all 10883
imp 10884 89
+ 747 5
= 10886 8572
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 8571 10891
imp 10892 89
imp 10885 10893
imp 8579 10894
+ 10846 112
* 10657 10896
= 169 8581
imp 10898 89
all 10899
imp 10900 89
+ 8586 17
= 780 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10901 10907
imp 10908 89
* 8581 1
= 10910 5
imp 10911 89
all 10912
imp 10913 89
+ 780 5
= 10915 10902
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10901 10920
imp 10921 89
imp 10914 10922
imp 10909 10923
all 10924
= 169 9113
imp 10926 89
all 10927
imp 10928 89
+ 9118 17
= 1286 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10929 10935
imp 10936 89
* 9113 1
= 10938 5
imp 10939 89
all 10940
imp 10941 89
+ 1286 5
= 10943 10930
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10929 10948
imp 10949 89
imp 10942 10950
imp 10937 10951
all 10952
all 10953
= 4029 519
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 517 10959
imp 10960 89
+ 4029 5
= 10962 519
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 517 10967
imp 10968 89
imp 531 10969
imp 10961 10970
all 10971
all 10972
all 10973
spec 545 569 1670
spec 10974 252 10975
spec 10954 5 10976
spec 10925 1 10977
spec 10895 10897 10978
mp 585 10979 1670
= 9985 10720
imp 10981 89
all 10982
imp 10983 89
* 846 576
s 10985
* 10986 127
s 10987
= 10881 10988
imp 10989 89
all 10990
imp 10991 89
* 10988 5
= 10881 10993
imp 10994 89
all 10995
imp 10996 89
imp 10992 10997
= 10910 17
imp 10999 89
all 11000
imp 11001 89
= 10910 69
imp 11003 89
all 11004
imp 11005 89
imp 11002 11006
all 11007
spec 322 10654 1670
spec 11008 10657 11009
spec 10998 10896 11010
= 7 569
imp 11012 89
all 11013
imp 11014 89
* 6 576
s 11016
* 11017 1
= 11018 10988
imp 11019 89
all 11020
imp 11021 89
imp 11015 11022
spec 11023 5 1670
mp 568 11024 1670
mp 10984 11011 11025
mp 10880 10980 11026
intro 11027
intro 11028
gen 11029
gen 11030
mp 10735 10876 11031
intro 11032
mp 10738 10744 11033
intro 11034
mp 10706 1670 11035
intro 11036
gen 11037
mp 10665 10688 11038
intro 11039
dne 11040
intro 11041
intro 11042
intro 11043
gen 11044
gen 11045
gen 11046
gen 11047
mp 609 10648 11048
intro 11049
mp 517 1670 1670
intro 11051
intro 11052
mp 525 1670 11053
intro 11054
dne 11055
mp 517 1670 11056
mp 523 1670 1670
intro 11058
intro 11059
mp 525 1670 11060
intro 11061
dne 11062
+ 569 17
= 11064 10689
imp 11065 89
all 11066
imp 11067 89
= 9907 17
imp 11069 89
all 11070
+ 576 112
+ 9365 127
= 11072 11073
imp 11074 89
all 11075
imp 11076 89
* 8 9333
+ 11078 112
= 11064 11079
spec 11075 8 1670
* 18 9360
+ 11082 127
= 2961 11083
* 5 9333
+ 11085 112
= 1 576
refl 569
law 11088
subst 11087 569 11086 1670 11089
* 17 9360
+ 11091 127
+ 11092 1
= 11093 11083
* 9360 5
= 1 11095
refl 9907
law 11097
subst 11096 9907 17 1670 11098
subst 1526 17 9907 11099 2520
+ 11092 11095
= 11101 1
* 127 252
* 1 11103
* 5 11103
+ 253 112
+ 11105 11106
+ 5 11107
+ 2836 11108
+ 11104 11109
+ 1 11110
= 1 11083
= 11083 1
+ 11105 253
+ 5 11114
+ 2836 11115
+ 11104 11116
+ 1 11117
+ 11118 112
* 252 569
* 5 11120
* 17 11120
+ 11122 6772
+ 17 11123
+ 975 11124
+ 11121 11125
+ 5 11126
+ 11127 127
= 11128 1
+ 11117 112
+ 1 11130
+ 11126 127
+ 5 11132
= 11133 8
= 11132 1
+ 11116 112
+ 11104 11136
+ 11125 127
+ 11121 11138
+ 11121 1
= 11139 11140
= 11138 1
+ 11115 112
+ 2836 11143
+ 11124 127
+ 975 11145
= 11146 4476
= 11145 1
+ 11114 112
+ 5 11149
+ 11123 127
+ 17 11151
= 11152 25
+ 11123 1
+ 6772 1
+ 11122 11155
= 11154 11156
* 569 576
* 112 11158
+ 11159 5
+ 11160 1
+ 11159 8
= 11161 11162
all 11163
spec 23 11105 1670
spec 11164 253 11165
spec 11157 112 11166
refl 11150
law 11168
subst 11153 11149 11107 11167 11169
+ 11124 1
+ 17 11154
= 11171 11172
+ 112 8
= 159 11174
all 11175
spec 23 5 1670
spec 11176 11114 11177
spec 11173 112 11178
subst 11148 11150 11108 11170 11179
refl 11144
law 11181
subst 11147 11143 11108 11180 11182
+ 11125 1
+ 975 11171
= 11184 11185
+ 4448 5
+ 11187 1
+ 4448 8
= 11188 11189
all 11190
spec 23 2836 1670
spec 11191 11115 11192
spec 11186 112 11193
subst 11142 11144 11109 11183 11194
refl 11137
law 11196
subst 11141 11136 11109 11195 11197
+ 11126 1
+ 11121 11184
= 11199 11200
* 17 11158
+ 11202 5
+ 11203 1
+ 11202 8
= 11204 11205
all 11206
spec 23 11104 1670
spec 11207 11116 11208
spec 11201 112 11209
subst 11135 11137 11110 11198 11210
refl 11131
law 11212
subst 11134 11130 11110 11211 11213
+ 11127 1
+ 5 11199
= 11215 11216
spec 23 1 1670
spec 22 11117 11218
spec 11217 112 11219
subst 11129 11131 11111 11214 11220
= 11083 2910
= 11082 1
+ 11103 252
+ 51 11224
* 13 11225
+ 5 17
+ 11120 569
+ 51 11228
* 11227 11229
= 11230 1
+ 11104 2836
+ 1 11232
+ 11233 11115
+ 11121 975
+ 5 11235
+ 11236 11124
= 11237 1
+ 11232 11115
+ 1 11239
+ 11235 11124
+ 5 11241
= 11242 8
+ 11235 1
+ 11121 4476
= 11244 11245
spec 11207 2836 11208
spec 11246 11115 11247
refl 11240
law 11249
subst 11243 11239 11117 11248 11250
+ 11236 1
+ 5 11244
= 11252 11253
spec 22 11232 11218
spec 11254 11115 11255
subst 11238 11240 11118 11251 11256
* 1 11225
* 5 11225
+ 11258 11259
* 5 11229
* 17 11229
+ 11261 11262
= 11263 1
+ 11233 11259
+ 11236 11262
= 11266 11252
= 11262 1
* 5 11224
+ 3297 11269
* 17 11228
+ 2393 11271
= 11272 1
+ 5 11269
+ 17 11271
= 11275 25
+ 11120 1
* 17 11277
+ 11122 70
= 11278 11279
* 112 8
+ 148 311
= 11281 11282
all 11283
spec 74 5 1670
spec 11284 11103 11285
spec 11280 252 11286
refl 11274
law 11288
subst 11276 11269 11114 11287 11289
+ 1 11271
= 11272 11291
refl 11270
law 11293
subst 11292 3297 5 6189 11294
subst 11273 11274 11115 11290 11295
* 17 289
+ 2393 70
= 11297 11298
spec 11284 51 11285
spec 11299 11224 11300
subst 11268 11270 11115 11296 11301
refl 11265
law 11303
subst 11267 11259 11115 11302 11304
+ 1 11262
= 11263 11306
= 11261 1
* 1 11224
+ 52 11309
* 5 11228
+ 3297 11311
= 11312 1
+ 1 11309
+ 5 11311
= 11315 8
* 5 11277
+ 11121 59
= 11317 11318
spec 73 11103 3316
spec 11319 252 11320
refl 11314
law 11322
subst 11316 11309 11232 11321 11323
+ 1 11311
= 11312 11325
refl 11310
law 11327
subst 11326 52 1 3303 11328
subst 11313 11314 11233 11324 11329
spec 3315 11224 3317
subst 11308 11310 11233 11330 11331
refl 11260
law 11333
subst 11307 11258 11233 11332 11334
subst 11264 11265 11234 11305 11335
* 11227 1
+ 59 70
= 11337 11338
spec 80 1 1670
spec 79 5 11340
spec 11339 11225 11341
subst 11231 11260 11234 11336 11342
subst 11231 11234 11118 11257 11343
* 13 9333
* 11227 9360
= 11346 11337
= 9360 1
+ 11224 51
+ 11228 51
= 11350 1
+ 51 252
+ 11103 11352
+ 11120 289
+ 51 11277
= 11354 11355
+ 11158 8
+ 11158 1
+ 5 11358
= 11357 11359
all 11360
spec 34 11103 1670
spec 11361 51 11362
spec 11356 252 11363
+ 11103 6447
+ 569 51
+ 11120 11366
= 11367 11277
+ 1 569
= 2462 11369
spec 15 252 1670
spec 11370 51 11371
refl 11365
law 11373
subst 11368 6447 11352 11372 11374
+ 11228 1
+ 11120 2462
= 11376 11377
+ 11158 5
+ 11379 1
= 11380 11357
all 11381
spec 23 11103 1670
spec 11382 252 11383
spec 11378 51 11384
subst 11351 11365 11353 11375 11385
subst 11351 11353 11225 11364 11386
s 11224
= 1 11350
+ 11224 0
s 11390
+ 11228 0
s 11392
= 11393 193
add0 11224
law 11395
refl 11391
law 11397
subst 11394 11390 11224 11396 11398
addS 11224 0
law 11400
subst 11351 11391 11388 11399 11401
refl 11349
law 11403
subst 11389 11349 11388 11402 11404
= 9360 193
= 9359 1
* 6433 252
* 11352 569
= 11409 1
+ 252 11103
spec 11370 11103 11371
+ 10773 11103
* 51 569
+ 11414 11120
+ 1 11120
= 11415 11416
spec 56 252 1670
refl 11413
law 11419
subst 11417 10773 252 11418 11420
* 11352 1
+ 55 2949
= 11422 11423
* 3649 1
+ 55 59
= 11425 11426
all 11427
spec 80 51 1670
spec 11428 127 11429
spec 11424 252 11430
subst 11410 11413 11411 11421 11431
subst 11410 11411 11224 11412 11432
= 9359 4335
= 620 1
= 1 6447
= 6447 1
+ 127 0
s 11438
= 6116 193
add0 127
law 11441
refl 11439
law 11443
subst 11440 11438 127 11442 11444
addS 127 0
law 11446
subst 11437 11439 618 11445 11447
refl 6445
law 11449
subst 11436 6445 618 11448 11450
subst 11435 6445 6433 6450 11451
refl 9332
law 11453
subst 11434 618 6433 11452 11454
subst 11407 11408 11224 11433 11455
refl 9333
law 11457
subst 11406 9332 11224 11456 11458
subst 11348 11388 11349 11405 11459
subst 11348 11349 11225 11387 11460
refl 11345
law 11462
subst 11347 9333 11225 11461 11463
= 11082 9365
spec 3655 1 3656
refl 11078
law 11467
subst 11465 8 13 11466 11468
subst 11223 11345 11226 11464 11469
subst 11223 11226 11118 11344 11470
refl 11079
law 11472
subst 11222 11078 11118 11471 11473
subst 11113 11119 11111 11221 11474
subst 11112 11079 11111 11475 11473
+ 11108 11233
+ 6772 127
+ 11122 11478
+ 17 11479
+ 11480 11236
= 11481 1
+ 2836 11107
+ 11104 11483
+ 1 11484
+ 5 11485
+ 975 11479
+ 11121 11487
+ 5 11488
+ 17 11489
= 11490 1
+ 5 11484
+ 1 11492
+ 17 11488
+ 5 11494
= 11495 8
= 11494 1
+ 5 11483
+ 11104 11498
+ 17 11487
+ 11121 11500
= 11501 11140
+ 17 4476
+ 975 25
= 11503 11504
+ 5 113
= 11174 11506
all 11507
spec 34 5 1670
spec 11508 2836 11509
spec 11505 11107 11510
refl 11499
law 11512
subst 11502 11498 11109 11511 11513
+ 17 11140
+ 11121 25
= 11515 11516
spec 11508 11104 11509
spec 11517 11483 11518
subst 11497 11499 11110 11514 11519
refl 11493
law 11521
subst 11496 11492 11110 11520 11522
spec 11508 1 11509
spec 32 11484 11524
subst 11491 11493 11111 11523 11525
+ 11107 11233
+ 5 11527
+ 11479 11236
+ 17 11529
= 11530 25
= 11529 1
+ 2836 11106
+ 11104 11533
+ 1 11534
+ 11105 11535
+ 975 11478
+ 11121 11537
+ 5 11538
+ 11122 11539
= 11540 1
+ 11105 11534
+ 1 11542
+ 11122 11538
+ 5 11544
= 11545 8
= 11544 1
+ 11105 11533
+ 11104 11548
+ 11122 11537
+ 11121 11550
= 11551 11140
+ 11122 4476
+ 11122 1
+ 975 11554
= 11553 11555
+ 11159 1
+ 5 11557
= 11162 11558
all 11559
spec 34 11105 1670
spec 11560 2836 11561
spec 11556 11106 11562
refl 11549
law 11564
subst 11552 11548 11483 11563 11565
+ 11122 11140
+ 11121 11554
= 11567 11568
spec 11560 11104 11561
spec 11569 11533 11570
subst 11547 11549 11484 11566 11571
refl 11543
law 11573
subst 11546 11542 11484 11572 11574
+ 11122 8
+ 5 11554
= 11576 11577
spec 11560 1 11561
spec 11578 11534 11579
subst 11541 11543 11485 11575 11580
+ 11106 11233
+ 11105 11582
+ 11478 11236
+ 11122 11584
= 11585 11554
= 11584 1
+ 2836 112
+ 11104 11588
+ 1 11589
+ 253 11590
+ 975 127
+ 11121 11592
+ 5 11593
+ 6772 11594
= 11595 1
+ 253 11589
+ 1 11597
+ 6772 11593
+ 5 11599
= 11600 8
= 11599 1
+ 253 11588
+ 11104 11603
+ 6772 11592
+ 11121 11605
= 11606 11140
+ 6772 4476
+ 975 11155
= 11608 11609
+ 7593 8
+ 7593 1
+ 5 11612
= 11611 11613
all 11614
spec 34 253 1670
spec 11615 2836 11616
spec 11610 112 11617
refl 11604
law 11619
subst 11607 11603 11533 11618 11620
+ 6772 11140
+ 11121 11155
= 11622 11623
spec 11615 11104 11616
spec 11624 11588 11625
subst 11602 11604 11534 11621 11626
refl 11598
law 11628
subst 11601 11597 11534 11627 11629
+ 6772 8
+ 5 11155
= 11631 11632
spec 11615 1 11616
spec 11633 11589 11634
subst 11596 11598 11535 11630 11635
+ 112 11233
+ 253 11637
+ 127 11236
+ 6772 11639
= 11640 11155
= 11639 1
+ 112 11232
+ 1 11643
+ 127 11235
+ 5 11645
= 11646 8
= 11645 1
+ 112 2836
+ 11104 11649
+ 127 975
+ 11121 11651
= 11652 11140
spec 2926 2836 2927
refl 11650
law 11655
subst 11653 11649 11588 11654 11656
+ 127 11140
+ 11121 128
= 11658 11659
+ 252 8
+ 5 1277
= 11661 11662
all 11663
spec 34 112 1670
spec 11664 11104 11665
spec 11660 2836 11666
subst 11648 11650 11589 11657 11667
refl 11644
law 11669
subst 11647 11643 11589 11668 11670
spec 11664 1 11665
spec 6440 11232 11672
subst 11642 11644 11590 11671 11673
refl 11638
law 11675
subst 11641 11637 11590 11674 11676
+ 11478 1
+ 6772 128
= 11678 11679
+ 7593 5
+ 11681 1
= 11682 11611
all 11683
spec 23 253 1670
spec 11684 112 11685
spec 11680 11233 11686
subst 11587 11638 11591 11677 11687
subst 11587 11591 11535 11636 11688
refl 11583
law 11690
subst 11586 11582 11535 11689 11691
+ 11479 1
+ 11122 11678
= 11693 11694
spec 11164 11106 11165
spec 11695 11233 11696
subst 11532 11583 11536 11692 11697
subst 11532 11536 11485 11581 11698
refl 11528
law 11700
subst 11531 11527 11485 11699 11701
+ 11480 1
+ 17 11693
= 11703 11704
spec 11176 11107 11177
spec 11705 11233 11706
subst 11482 11528 11486 11702 11707
subst 11482 11486 11111 11526 11708
+ 11108 9907
+ 11480 11095
= 11711 11703
= 11095 1
* 11225 1
* 11229 5
= 11715 1
* 11224 1
+ 55 11717
* 11228 5
+ 218 11719
= 11720 1
+ 1 11717
+ 5 11719
= 11723 8
= 11719 1
* 11103 1
+ 11726 2949
* 11120 5
+ 11728 3182
= 11729 1
+ 11104 2949
+ 11121 3182
= 11732 11140
* 569 1
= 11734 4335
spec 66 252 1670
spec 11735 1 11736
refl 11731
law 11738
subst 11733 2949 2836 11737 11739
+ 1 3182
= 11729 11741
= 11728 1
* 127 2836
* 252 975
= 11745 1
* 2813 252
* 253 1
* 5 2949
= 11748 11749
spec 85 127 6333
spec 11750 252 11751
* 2912 252
* 2454 569
= 11754 4335
= 2949 2836
spec 66 127 1670
spec 11756 1 11757
refl 11753
law 11759
subst 11755 2912 2813 11758 11760
= 1 11754
* 3182 1
* 569 59
= 11763 11764
all 11765
spec 86 127 1670
spec 11766 1 11767
spec 6347 252 11768
subst 11762 11753 11744 11769 11760
subst 11746 11753 11747 11761 11770
subst 11746 11747 11104 11752 11771
* 127 2949
* 252 3182
= 11774 2949
refl 11773
law 11776
subst 11775 2949 2836 11737 11777
* 11120 1
* 252 11734
= 11779 11780
spec 11766 252 11767
spec 11781 1 11782
subst 11743 11773 11744 11778 11783
subst 11743 11744 11104 11772 11784
refl 11727
law 11786
subst 11742 11726 11104 11785 11787
subst 11730 11731 11232 11740 11788
* 11228 1
+ 11779 11734
= 11790 11791
* 11379 1
* 11158 1
+ 11794 59
= 11793 11795
all 11796
spec 80 11103 1670
spec 11797 252 11798
spec 11792 1 11799
subst 11725 11727 11232 11789 11800
refl 11722
law 11802
subst 11724 11717 11232 11801 11803
+ 1 11719
= 11720 11805
refl 11718
law 11807
subst 11806 55 1 3711 11808
subst 11721 11722 11233 11804 11809
* 11229 1
+ 55 11790
= 11811 11812
spec 11428 11224 11429
spec 11813 1 11814
subst 11716 11718 11233 11810 11815
= 11095 64
subst 11817 9333 11225 11461 11098
subst 11713 11714 11233 11816 11818
refl 11710
law 11820
subst 11712 9907 11233 11819 11821
+ 1 11095
= 11101 11823
= 11092 1
= 11092 2910
= 11091 1
= 11091 70
refl 11085
law 11829
subst 11828 9333 11225 11461 11830
subst 11827 11259 11115 11302 11831
refl 11086
law 11833
subst 11826 11085 11115 11832 11834
subst 11825 11143 11108 11180 11835
+ 11086 9907
refl 11837
law 11838
subst 11824 11086 11108 11836 11839
subst 11102 11710 11477 11822 11840
subst 11102 11477 11111 11709 11841
subst 11102 11111 11079 11476 11842
subst 11094 9907 17 11100 11843
subst 11084 11086 569 11090 11844
mp 11080 11081 11845
intro 11846
mp 11077 1670 11847
intro 11848
gen 11849
mp 11071 1670 11850
intro 11851
dne 11852
mp 11068 1670 11853
intro 11854
gen 11855
mp 522 11063 11856
intro 11857
dne 11858
mp 536 11057 11859
intro 11860
intro 11861
intro 11862
gen 11863
gen 11864
gen 11865
gen 11866
gen 11867
mp 546 11050 11868
intro 11869
+ 2345 17
* 723 11871
+ 112 11872
= 11873 1
* 5 112
* 1 11875
* 1 2907
* 112 112
* 17 11878
* 1 11879
+ 17 2907
+ 5 11881
+ 11880 11882
+ 11877 11883
+ 11876 11884
+ 64 11885
* 5 11871
+ 11887 112
* 11888 618
+ 11889 17
= 1 11890
= 11890 1
+ 11880 11881
+ 11877 11893
+ 11876 11894
+ 64 11895
+ 11896 5
* 5 17
* 5 7732
* 5 3712
* 127 127
* 112 11901
* 5 11902
+ 112 3712
+ 11903 11904
+ 11900 11905
+ 11899 11906
+ 11898 11907
+ 11908 17
= 11909 1
+ 11895 5
+ 64 11911
+ 11907 17
+ 11898 11913
+ 11898 1
= 11914 11915
= 11913 1
+ 11894 5
+ 11876 11918
+ 11906 17
+ 11899 11920
+ 11899 1
= 11921 11922
= 11920 1
+ 11893 5
+ 11877 11925
+ 11905 17
+ 11900 11927
+ 11900 1
= 11928 11929
= 11927 1
+ 11881 5
+ 11880 11932
+ 11904 17
+ 11903 11934
+ 11903 1
= 11935 11936
= 11934 1
+ 5 2907
+ 17 11939
+ 112 25
+ 17 113
= 11941 11942
spec 6441 5 6442
spec 11943 2907 11944
+ 2907 5
+ 17 11946
+ 3712 17
+ 112 11948
= 11949 113
+ 3712 1
+ 1 3712
= 11951 11952
spec 15 2907 1670
spec 11953 5 11954
refl 11947
law 11956
subst 11950 11946 11939 11955 11957
+ 11904 1
+ 112 11951
= 11959 11960
spec 6460 2907 6461
spec 11961 5 11962
subst 11938 11947 11940 11958 11963
subst 11938 11940 11882 11945 11964
refl 11933
law 11966
subst 11937 11932 11882 11965 11967
+ 11905 1
+ 11903 11959
= 11969 11970
* 252 252
* 127 11972
* 17 11973
+ 11974 5
+ 11975 1
+ 11974 8
= 11976 11977
all 11978
spec 23 11880 1670
spec 11979 11881 11980
spec 11971 5 11981
subst 11931 11933 11883 11968 11982
refl 11926
law 11984
subst 11930 11925 11883 11983 11985
+ 11906 1
+ 11900 11969
= 11987 11988
* 17 11103
+ 11990 5
+ 11991 1
+ 11990 8
= 11992 11993
all 11994
spec 23 11877 1670
spec 11995 11893 11996
spec 11989 5 11997
subst 11924 11926 11884 11986 11998
refl 11919
law 12000
subst 11923 11918 11884 11999 12001
+ 11907 1
+ 11899 11987
= 12003 12004
* 17 854
+ 12006 5
+ 12007 1
+ 12006 8
= 12008 12009
all 12010
spec 23 11876 1670
spec 12011 11894 12012
spec 12005 5 12013
subst 11917 11919 11885 12002 12014
refl 11912
law 12016
subst 11916 11911 11885 12015 12017
+ 11908 1
+ 11898 12003
= 12019 12020
+ 11946 1
+ 2907 8
= 12022 12023
all 12024
spec 23 64 1670
spec 12025 11895 12026
spec 12021 5 12027
subst 11910 11912 11886 12018 12028
= 11890 42
= 11889 1
+ 11877 17
+ 64 12032
* 12033 2922
+ 11900 112
+ 11898 12035
* 12036 6433
= 12037 1
+ 64 11876
+ 12039 11894
+ 11898 11899
+ 12041 1
+ 11898 11922
= 12042 12043
spec 12025 11876 12026
spec 12044 11894 12045
* 64 2922
* 12032 2922
+ 12047 12048
* 11898 6433
* 12035 6433
+ 12050 12051
= 12052 1
+ 12039 12048
+ 12041 12051
= 12055 12042
= 12051 1
+ 11877 11880
+ 12058 11881
+ 11900 11903
+ 12060 1
+ 11900 11936
= 12061 12062
spec 11995 11880 11996
spec 12063 11881 12064
* 11877 2922
* 17 2922
+ 12066 12067
* 11900 6433
* 112 6433
+ 12069 12070
= 12071 1
+ 12058 12067
+ 12060 12070
= 12074 12061
= 12070 1
+ 2393 2907
+ 2371 3712
= 12078 11952
refl 12077
law 12080
subst 12079 2393 17 2401 12081
* 112 289
+ 2371 311
= 12083 12084
* 127 8
+ 2441 2912
= 12086 12087
all 12088
spec 74 17 1670
spec 12089 51 12090
spec 12085 112 12091
subst 12076 12077 11881 12082 12092
refl 12073
law 12094
subst 12075 12067 11881 12093 12095
+ 1 12070
= 12071 12097
= 12069 1
* 11877 51
* 11877 112
+ 12100 12101
* 11900 51
* 11900 127
+ 12103 12104
= 12105 1
+ 11877 12101
+ 11900 12104
= 12108 11929
= 12104 1
* 2907 112
* 1 12111
* 3712 127
* 5 12113
= 12114 59
* 3712 1
* 112 2912
= 12116 12117
all 6344
spec 86 17 1670
spec 12119 112 12120
spec 12118 112 12121
refl 12112
law 12123
subst 12115 12111 11879 12122 12124
* 11900 1
* 5 12116
= 12126 12127
spec 85 2907 6333
spec 12128 112 12129
subst 12110 12112 11880 12125 12130
refl 12107
law 12132
subst 12109 12101 11880 12131 12133
+ 1 12104
= 12105 12135
spec 53 11877 1670
refl 12102
law 12138
subst 12136 12100 11877 12137 12139
subst 12106 12107 12058 12134 12140
* 11900 289
+ 12103 12126
= 12142 12143
* 11990 8
* 11990 5
* 11990 1
+ 12146 12147
= 12145 12148
all 12149
spec 74 11877 1670
spec 12150 51 12151
spec 12144 112 12152
subst 12099 12102 12058 12141 12153
refl 12068
law 12155
subst 12098 12066 12058 12154 12156
subst 12072 12073 12059 12096 12157
* 12035 1
+ 12126 311
= 12159 12160
* 11991 1
+ 12147 59
= 12162 12163
all 12164
spec 80 11877 1670
spec 12165 17 12166
spec 12161 2922 12167
subst 12057 12068 12059 12158 12168
subst 12057 12059 11894 12065 12169
refl 12054
law 12171
subst 12056 12048 11894 12170 12172
+ 1 12051
= 12052 12174
= 12050 1
* 64 51
* 64 112
+ 12177 12178
* 11898 51
* 11898 127
+ 12180 12181
= 12182 1
+ 64 12178
+ 11898 12181
= 12185 11915
* 11898 1
* 5 70
= 12187 12188
spec 85 5 6333
spec 12189 112 12190
refl 12184
law 12192
subst 12186 12178 11876 12191 12193
+ 1 12181
= 12182 12195
spec 53 64 1670
refl 12179
law 12198
subst 12196 12177 64 12197 12199
subst 12183 12184 12039 12194 12200
* 11898 289
+ 12180 12187
= 12202 12203
* 2907 8
* 2907 5
* 2907 1
+ 12206 12207
= 12205 12208
all 12209
spec 74 64 1670
spec 12210 51 12211
spec 12204 112 12212
subst 12176 12179 12039 12201 12213
refl 12049
law 12215
subst 12175 12047 12039 12214 12216
subst 12053 12054 12040 12173 12217
* 12036 1
+ 12187 12159
= 12219 12220
* 11946 1
+ 12207 59
= 12222 12223
all 12224
spec 80 64 1670
spec 12225 12032 12226
spec 12221 2922 12227
subst 12038 12049 12040 12218 12228
subst 12038 12040 11896 12046 12229
* 12033 356
* 12036 618
= 12232 12219
= 618 1
spec 2926 51 2927
= 1 6445
= 6445 1
= 11439 193
add0 112
law 12239
refl 2971
law 12241
subst 12238 2970 112 12240 12242
addS 112 0
law 12244
subst 12237 2971 356 12243 12245
refl 2965
law 12247
subst 12236 2965 356 12246 12248
subst 12234 2965 2922 12235 12249
refl 12231
law 12251
subst 12233 356 2922 12250 12252
* 1 618
= 11889 12254
= 11888 1
+ 64 11877
+ 12257 17
+ 11898 11900
+ 12259 1
+ 11898 11929
= 12260 12261
spec 12025 11877 12026
spec 12262 17 12263
= 11888 2961
= 11887 1
* 1 11939
* 5 25
+ 11898 59
= 12268 12269
spec 73 5 3316
spec 12270 2907 12271
= 11887 59
= 11871 1
= 11871 42
refl 502
law 12276
subst 12275 406 2907 2915 12277
subst 12274 11946 11939 11955 12278
refl 505
law 12280
subst 12273 502 11939 12279 12281
subst 12266 12267 12257 12272 12282
refl 506
law 12284
subst 12265 505 12257 12283 12285
subst 12256 12258 12033 12264 12286
refl 507
law 12288
subst 12255 506 12033 12287 12289
subst 12031 12231 12034 12253 12290
subst 12031 12034 11896 12230 12291
refl 508
law 12293
subst 12030 507 11896 12292 12294
subst 11892 11897 11886 12029 12295
subst 11891 508 11886 12296 12294
+ 11880 11939
+ 11877 12298
+ 11876 12299
+ 64 12300
+ 17 12301
+ 17 3712
+ 11903 12303
+ 11900 12304
+ 11899 12305
+ 11898 12306
+ 112 12307
= 12308 1
+ 17 12300
+ 64 12310
+ 112 12306
+ 11898 12312
= 12313 11915
= 12312 1
+ 17 12299
+ 11876 12316
+ 112 12305
+ 11899 12318
= 12319 11922
= 12318 1
+ 17 12298
+ 11877 12322
+ 112 12304
+ 11900 12324
= 12325 11929
= 12324 1
+ 11880 11940
+ 112 12303
+ 11903 12329
= 12330 11936
refl 12328
law 12332
subst 12331 11940 11882 11945 12333
+ 112 11936
+ 11903 113
= 12335 12336
spec 6441 11880 6442
spec 12337 11939 12338
subst 12327 12328 11883 12334 12339
refl 12323
law 12341
subst 12326 12322 11883 12340 12342
+ 112 11929
+ 11900 113
= 12344 12345
spec 6441 11877 6442
spec 12346 12298 12347
subst 12321 12323 11884 12343 12348
refl 12317
law 12350
subst 12320 12316 11884 12349 12351
+ 112 11922
+ 11899 113
= 12353 12354
spec 6441 11876 6442
spec 12355 12299 12356
subst 12315 12317 11885 12352 12357
refl 12311
law 12359
subst 12314 12310 11885 12358 12360
+ 112 11915
+ 11898 113
= 12362 12363
spec 6441 64 6442
spec 12364 12300 12365
subst 12309 12311 11886 12361 12366
= 11873 113
= 11872 1
+ 1 1080
+ 51 12370
* 12371 11939
+ 5 939
+ 51 12373
* 12374 12303
= 12375 1
+ 11876 12058
+ 64 12377
+ 11939 12378
+ 11899 12060
+ 11898 12380
+ 12303 12381
= 12382 1
+ 11880 2907
+ 11877 12384
+ 11876 12385
+ 64 12386
+ 5 12387
+ 11903 3712
+ 11900 12389
+ 11899 12390
+ 11898 12391
+ 17 12392
= 12393 1
+ 5 12386
+ 64 12395
+ 17 12391
+ 11898 12397
= 12398 11915
= 12397 1
+ 5 12385
+ 11876 12401
+ 17 12390
+ 11899 12403
= 12404 11922
= 12403 1
+ 5 12384
+ 11877 12407
+ 17 12389
+ 11900 12409
= 12410 11929
+ 17 11936
+ 11903 25
= 12412 12413
spec 11508 11880 11509
spec 12414 2907 12415
refl 12408
law 12417
subst 12411 12407 12298 12416 12418
+ 17 11929
+ 11900 25
= 12420 12421
spec 11508 11877 11509
spec 12422 12384 12423
subst 12406 12408 12299 12419 12424
refl 12402
law 12426
subst 12405 12401 12299 12425 12427
+ 17 11922
+ 11899 25
= 12429 12430
spec 11508 11876 11509
spec 12431 12385 12432
subst 12400 12402 12300 12428 12433
refl 12396
law 12435
subst 12399 12395 12300 12434 12436
+ 17 11915
+ 11898 25
= 12438 12439
spec 11508 64 11509
spec 12440 12386 12441
subst 12394 12396 12301 12437 12442
+ 2907 12378
+ 5 12444
+ 3712 12381
+ 17 12446
= 12447 25
= 12446 1
+ 2907 12377
+ 64 12450
+ 3712 12380
+ 11898 12452
= 12453 11915
= 12452 1
+ 2907 12058
+ 11876 12456
+ 3712 12060
+ 11899 12458
= 12459 11922
= 12458 1
+ 2907 11880
+ 11877 12462
+ 3712 11903
+ 11900 12464
= 12465 11929
spec 11953 11880 11954
refl 12463
law 12468
subst 12466 12462 12384 12467 12469
+ 3712 11929
+ 11900 11951
= 12471 12472
+ 11103 8
+ 11103 1
+ 5 12475
= 12474 12476
all 12477
spec 34 2907 1670
spec 12478 11877 12479
spec 12473 11880 12480
subst 12461 12463 12385 12470 12481
refl 12457
law 12483
subst 12460 12456 12385 12482 12484
+ 3712 11922
+ 11899 11951
= 12486 12487
spec 12478 11876 12479
spec 12488 12058 12489
subst 12455 12457 12386 12485 12490
refl 12451
law 12492
subst 12454 12450 12386 12491 12493
+ 3712 11915
+ 11898 11951
= 12495 12496
spec 12478 64 12479
spec 12497 12377 12498
subst 12449 12451 12387 12494 12499
refl 12445
law 12501
subst 12448 12444 12387 12500 12502
+ 12303 1
+ 17 11951
= 12504 12505
spec 11176 2907 11177
spec 12506 12378 12507
subst 12383 12445 12388 12503 12508
subst 12383 12388 12301 12443 12509
* 51 11939
* 12370 11939
+ 12511 12512
* 51 12303
* 12373 12303
+ 12514 12515
= 12516 1
+ 11939 12512
+ 12303 12515
= 12519 12504
= 12515 1
+ 11876 11880
+ 12257 12522
+ 11899 11903
+ 12259 12524
= 12525 1
+ 11877 12522
+ 64 12527
+ 11900 12524
+ 11898 12529
= 12530 11915
+ 11900 11922
+ 11899 11929
= 12532 12533
+ 11990 1
+ 5 12535
= 11993 12536
all 12537
spec 34 11877 1670
spec 12538 11876 12539
spec 12534 11880 12540
refl 12528
law 12542
subst 12531 12527 12377 12541 12543
spec 12262 12522 12263
subst 12526 12528 12378 12544 12545
* 1080 11939
+ 12267 12547
* 5 12303
* 939 12303
+ 12549 12550
= 12551 1
+ 12257 12547
+ 12259 12550
= 12554 12260
= 12550 1
* 1080 5
* 1080 2907
+ 12557 12558
* 939 17
* 939 3712
+ 12560 12561
= 12562 1
+ 11876 12558
+ 11899 12561
= 12565 11922
= 12561 1
* 112 2907
* 1 12568
* 127 3712
* 5 12570
= 12571 59
= 12570 1
* 406 112
* 2345 127
= 12575 2813
refl 12574
law 12577
subst 12576 406 2907 2915 12578
= 1 12575
* 2345 1
* 127 311
= 12581 12582
spec 6348 17 6349
spec 12583 112 12584
subst 12580 12574 12568 12585 12578
subst 12573 12574 12111 12579 12586
subst 12573 12111 11879 12122 12587
refl 12569
law 12589
subst 12572 12568 11879 12588 12590
spec 6332 2907 6334
subst 12567 12569 11880 12591 12592
refl 12564
law 12594
subst 12566 12558 11880 12593 12595
+ 1 12561
= 12562 12597
= 12560 1
* 1 148
* 5 146
= 12601 59
spec 2913 5 2914
refl 12600
law 12604
subst 12602 148 11875 12603 12605
spec 6332 5 6334
subst 12599 12600 11876 12606 12607
refl 12559
law 12609
subst 12598 12557 11876 12608 12610
subst 12563 12564 12522 12596 12611
* 939 25
+ 12560 6330
= 12613 12614
* 3001 8
* 3001 5
* 3001 1
+ 12617 12618
= 12616 12619
all 12620
spec 74 1080 1670
spec 12621 5 12622
spec 12615 2907 12623
subst 12556 12559 12522 12612 12624
refl 12553
law 12626
subst 12555 12547 12522 12625 12627
+ 1 12550
= 12551 12629
refl 12548
law 12631
subst 12630 12267 12257 12272 12632
subst 12552 12553 12523 12628 12633
* 12373 1
+ 59 6330
= 12635 12636
spec 79 1080 11340
spec 12637 11939 12638
subst 12521 12548 12523 12634 12639
subst 12521 12523 12378 12546 12640
refl 12518
law 12642
subst 12520 12512 12378 12641 12643
+ 1 12515
= 12516 12645
= 12514 1
* 51 2907
+ 218 12648
* 51 3712
+ 2559 12650
= 12651 1
+ 5 12648
+ 17 12650
= 12654 25
spec 56 2907 1670
refl 12653
law 12657
subst 12655 12648 2907 12656 12658
+ 1 12650
= 12651 12660
refl 12649
law 12662
subst 12661 218 5 2589 12663
subst 12652 12653 11939 12659 12664
* 51 25
+ 2559 55
= 12666 12667
* 51 8
+ 218 55
= 12669 12670
all 12671
spec 74 51 1670
spec 12672 5 12673
spec 12668 2907 12674
subst 12647 12649 11939 12665 12675
refl 12513
law 12677
subst 12646 12511 11939 12676 12678
subst 12517 12518 12379 12644 12679
* 12374 1
+ 55 12635
= 12681 12682
spec 11428 12370 11429
spec 12683 11939 12684
subst 12376 12513 12379 12680 12685
subst 12376 12379 12301 12510 12686
* 12371 502
* 12374 11871
= 12689 12681
refl 12688
law 12691
subst 12690 502 11939 12279 12692
* 1 11871
= 11872 12694
= 723 1
+ 12370 51
+ 12373 51
= 12698 1
+ 51 1080
+ 1 12700
+ 5 289
+ 51 8
= 12702 12703
spec 34 1 1670
spec 33 51 12705
spec 12704 1080 12706
+ 1080 51
+ 1 12708
+ 939 51
+ 5 12710
= 12711 8
+ 1 939
= 2992 12713
spec 15 1080 1670
spec 12714 51 12715
refl 12709
law 12717
subst 12712 12708 12700 12716 12718
+ 12373 1
+ 5 2992
= 12720 12721
spec 22 1080 11218
spec 12722 51 12723
subst 12699 12709 12701 12719 12724
subst 12699 12701 12371 12707 12725
s 12370
= 1 12698
+ 12370 0
s 12729
+ 12373 0
s 12731
= 12732 193
add0 12370
law 12734
refl 12730
law 12736
subst 12733 12729 12370 12735 12737
addS 12370 0
law 12739
subst 12699 12730 12727 12738 12740
refl 12697
law 12742
subst 12728 12697 12727 12741 12743
= 723 193
= 625 1
* 2922 1
* 6433 5
= 12748 1
+ 55 311
+ 218 2441
= 12751 1
+ 1 311
+ 5 2441
= 12754 8
refl 12753
law 12756
subst 12755 311 1080 6337 12757
+ 1 2441
= 12751 12759
refl 12750
law 12761
subst 12760 55 1 3711 12762
subst 12752 12753 12370 12758 12763
* 6433 1
+ 55 2912
= 12765 12766
spec 11428 112 11429
spec 12767 1 12768
subst 12749 12750 12370 12764 12769
= 625 64
refl 361
law 12772
subst 12771 356 2922 12250 12773
subst 12746 12747 12370 12770 12774
refl 501
law 12776
subst 12745 361 12370 12775 12777
subst 12696 12727 12697 12744 12778
subst 12696 12697 12371 12726 12779
refl 503
law 12781
subst 12695 501 12371 12780 12782
subst 12369 12688 12372 12693 12783
subst 12369 12372 12301 12687 12784
refl 504
law 12786
subst 12368 503 12301 12785 12787
subst 11874 12302 11886 12367 12788
subst 11874 11886 508 12297 12789
gen 12790
gen 12791
gen 12792
gen 12793
mp 513 11870 12794
intro 12795
imp 480 10661
all 12797
imp 12798 89
all 12799
imp 12800 89
imp 204 12801
all 12802
spec 12802 1 1670
mp 92 12804 3387
intro 12805
imp 360 10661
all 12807
imp 12808 89
all 12809
imp 12810 89
imp 436 12811
imp 12802 12812
all 12813
= 7 0
imp 12815 89
all 12816
imp 12817 89
imp 12818 491
all 12819
imp 12820 89
all 12821
imp 12822 89
imp 97 12823
ind 12802
* 6 112
s 12826
* 12827 1
* 238 0
s 12829
= 12828 12830
imp 12831 89
all 12832
imp 12833 89
imp 12818 12834
all 12835
spec 12821 0 1670
spec 181 1 1670
imp 97 186
imp 236 12839
imp 108 7049
imp 1359 12841
all 12842
spec 125 193 1670
spec 12843 0 12844
spec 12840 1 12845
mp 12818 12846 1670
mp 97 12847 2763
mp 180 12838 12848
intro 12849
dne 12850
intro 12851
gen 12852
mp 12836 12837 12853
intro 12854
intro 12855
mp 12824 12825 12856
spec 9866 5 9867
mp 102 12858 9869
mp 436 12859 1670
mp 204 1670 12860
= 7 618
imp 12862 89
all 12863
imp 12864 89
* 9360 17
s 12866
= 10671 12867
imp 12868 89
all 12869
imp 12870 89
imp 12865 12871
all 12872
imp 12873 89
all 12874
imp 12875 89
* 441 5
= 12877 10845
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
* 571 5
= 12884 10856
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 10652 12891
imp 2440 12892
imp 9358 12893
imp 1263 12894
imp 1720 1841
imp 302 12896
all 12897
* 742 5
s 10881
= 12899 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 436 12907
imp 9477 12908
imp 12898 12909
imp 3884 12910
all 12911
= 59 747
imp 12913 89
all 12914
imp 12915 89
imp 421 12916
imp 302 12917
all 12918
* 775 5
* 8655 1
s 12921
= 12920 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 436 12929
imp 432 12930
imp 12919 12931
imp 4870 12932
all 12933
all 12934
spec 457 112 1670
spec 12935 17 12936
spec 12912 17 12937
spec 12895 5 12938
mp 417 12939 1670
mp 428 12940 1670
mp 2436 12941 2481
mp 797 12942 1670
= 7 620
imp 12944 89
all 12945
imp 12946 89
* 10986 17
s 12948
= 11018 12949
imp 12950 89
all 12951
imp 12952 89
imp 12947 12953
all 12954
imp 12955 89
all 12956
imp 12957 89
= 7 846
imp 12959 89
all 12960
imp 12961 89
* 9617 1
* 9648 17
s 12964
= 12963 12965
imp 12966 89
all 12967
imp 12968 89
imp 12962 12969
all 12970
imp 12971 89
all 12972
imp 12973 89
* 127 12949
+ 12975 17
* 10986 12976
s 12977
= 11018 12978
imp 12979 89
all 12980
imp 12981 89
imp 12947 12982
all 12983
* 17 10845
+ 12985 1
spec 12972 12986 1670
* 775 1
= 12988 5
imp 12989 89
all 12990
imp 12991 89
s 11095
* 10720 12993
* 112 12993
+ 12995 5
* 9360 12996
s 12997
= 1 12978
* 10986 1
s 13000
* 127 13001
+ 13002 1
* 10986 13003
s 13004
* 10988 13001
= 13005 13006
* 9648 1
s 13008
* 5 13009
+ 13010 1
* 9648 13011
s 13012
* 9648 5
s 13014
* 13015 13009
= 13013 13016
all 13017
spec 468 9360 1670
spec 13018 112 13019
spec 13007 5 13020
refl 12998
law 13022
subst 12999 12998 12994 13021 13023
imp 1407 89
* 10988 12949
= 11018 13026
imp 13027 89
all 13028
imp 13029 89
* 9648 252
s 13031
= 12988 13032
imp 13033 89
all 13034
imp 13035 89
* 13032 5
= 12988 13037
imp 13038 89
all 13039
imp 13040 89
imp 13036 13041
= 10938 17
imp 13043 89
all 13044
imp 13045 89
= 10938 69
imp 13047 89
all 13048
imp 13049 89
imp 13046 13050
all 13051
* 193 569
s 13053
spec 322 13054 1670
spec 13052 10720 13055
spec 13042 12993 13056
= 7 252
imp 13058 89
all 13059
imp 13060 89
= 12963 13032
imp 13062 89
all 13063
imp 13064 89
imp 11015 13065
spec 13066 1 1670
spec 209 127 10609
spec 325 1 1670
spec 324 127 13069
mp 12947 13070 1670
mp 1333 13068 13071
mp 13025 13072 1670
mp 13061 13067 13073
mp 11022 13057 13074
mp 13030 1670 13075
intro 13076
* 9648 112
s 13078
* 13032 13079
= 12963 13080
imp 13081 89
all 13082
imp 13083 89
subst 1643 1 127 1670 2769
* 846 747
s 13086
* 13087 1
= 13088 5
imp 13089 89
all 13090
imp 13091 89
* 12993 10720
= 1 13026
* 10988 1
* 1 10988
= 13095 13096
spec 66 10720 1670
spec 13097 12993 13098
refl 12994
law 13100
subst 13094 12994 13093 13099 13101
* 8625 1
= 13103 12949
imp 13104 89
all 13105
imp 13106 89
= 13088 13079
imp 13108 89
all 13109
imp 13110 89
* 13079 5
= 13088 13112
imp 13113 89
all 13114
imp 13115 89
imp 13111 13116
* 1790 780
s 13118
* 13119 1
= 13120 17
imp 13121 89
all 13122
imp 13123 89
= 13120 69
imp 13125 89
all 13126
imp 13127 89
imp 13124 13128
all 13129
spec 322 8596 1670
spec 13130 12993 13131
spec 13117 10720 13132
* 8596 17
= 13134 12993
spec 13105 17 1670
mp 13135 13136 1670
intro 13137
mp 13107 13133 13138
subst 13092 13093 12994 13102 13139
subst 13084 127 1 13085 13140
mp 13030 1670 13141
intro 13142
mp 13025 13077 13143
intro 13144
dne 13145
subst 12992 12994 12998 13024 13146
intro 13147
gen 13148
mp 12984 12987 13149
intro 13150
mp 12974 1670 13151
intro 13152
gen 13153
mp 12880 1670 13154
intro 13155
dne 13156
mp 12958 1670 13157
intro 13158
gen 13159
mp 12883 12943 13160
intro 13161
dne 13162
mp 12876 1670 13163
intro 13164
gen 13165
mp 12800 12861 13166
intro 13167
dne 13168
intro 13169
intro 13170
gen 13171
mp 12814 12857 13172
mp 12803 12806 13173
intro 13174
intro 13175
gen 13176
gen 13177
mp 500 12796 13178
intro 13179
s 148
* 17 13181
+ 13182 5
* 112 13183
s 13184
= 13185 1
* 17 17
* 5 13187
* 1 13188
+ 7563 11898
+ 13189 13190
+ 51 13191
s 406
* 13193 13181
= 1 13194
= 13194 1
+ 51 11898
+ 51 7563
* 13197 13198
+ 51 2907
+ 51 11875
* 13200 13201
= 13202 1
+ 13189 11898
+ 13198 13204
* 5 11879
+ 13206 2907
+ 13201 13207
= 13208 1
+ 7563 13204
+ 51 13210
+ 11875 13207
+ 51 13212
= 13213 289
+ 13206 1
+ 11875 13215
+ 11875 1
+ 13206 13217
= 13216 13218
+ 7732 8
+ 7732 1
+ 5 13221
= 13220 13222
all 13223
spec 34 7563 1670
spec 13224 13189 13225
spec 13219 11898 13226
refl 13211
law 13228
subst 13214 13210 13191 13227 13229
+ 13201 1
+ 51 13217
= 13231 13232
+ 3649 1
= 13234 12703
all 13235
spec 23 51 1670
spec 13236 7563 13237
spec 13233 13204 13238
subst 13209 13211 13192 13230 13239
* 51 13198
* 11898 13198
+ 13241 13242
* 51 13201
* 2907 13201
+ 13244 13245
= 13246 1
+ 13198 13242
+ 13201 13245
= 13249 13231
= 13245 1
+ 11898 13189
+ 2907 1
+ 1 2907
= 13253 13254
spec 15 11898 1670
spec 13255 13189 13256
* 11898 7563
+ 12180 13258
* 2907 51
* 2907 11875
+ 13260 13261
= 13262 1
+ 11898 13258
+ 2907 13261
= 13265 13253
= 13261 1
* 1 13187
* 5 13268
* 5 11878
* 17 13270
= 13271 1
* 64 13187
spec 12189 13187 12190
* 59 13187
* 69 11878
* 1 11878
= 13276 13277
= 70 7563
spec 66 5 1670
spec 13279 1 13280
refl 13275
law 13282
subst 13278 59 64 13281 13283
= 1 13276
* 148 1
* 112 59
= 13286 13287
all 13288
spec 86 5 1670
spec 13289 1 13290
spec 84 13187 13291
subst 13285 13275 13269 13292 13283
subst 13272 13275 13273 13284 13293
subst 13272 13273 13189 13274 13294
* 17 7563
* 5 13296
* 112 11875
* 17 13298
= 13299 70
= 13298 1
* 7563 17
* 11875 1
* 5 311
= 13303 13304
spec 85 17 6333
spec 13305 17 13306
* 70 17
* 148 112
= 13309 1080
= 311 1080
spec 66 17 1670
spec 13311 1 13312
refl 13308
law 13314
subst 13310 70 7563 13313 13315
= 1 13309
spec 12119 1 12120
spec 13288 17 13318
subst 13317 13308 13296 13319 13315
subst 13301 13308 13302 13316 13320
subst 13301 13302 13268 13307 13321
refl 13297
law 13323
subst 13300 13296 13268 13322 13324
* 17 311
= 12207 13326
spec 13289 17 13290
spec 13327 7563 13328
subst 13267 13297 13269 13325 13329
subst 13267 13269 13189 13295 13330
refl 13264
law 13332
subst 13266 13258 13189 13331 13333
+ 1 13261
= 13262 13335
spec 53 11898 1670
refl 13259
law 13338
subst 13336 12180 11898 13337 13339
subst 13263 13264 13252 13334 13340
* 2907 289
+ 13260 12207
= 13342 13343
* 3712 8
* 3712 5
+ 13346 12116
= 13345 13347
all 13348
spec 74 11898 1670
spec 13349 51 13350
spec 13344 7563 13351
subst 13251 13259 13252 13341 13352
subst 13251 13252 13204 13257 13353
refl 13248
law 13355
subst 13250 13242 13204 13354 13356
+ 1 13245
= 13246 13358
= 13244 1
* 51 51
* 51 7563
+ 13361 13362
* 51 11875
+ 13361 13364
= 13365 1
+ 51 13362
+ 51 13364
= 13368 289
spec 56 7563 1670
refl 13367
law 13371
subst 13369 13362 7563 13370 13372
+ 1 13364
= 13365 13374
spec 56 51 1670
refl 13363
law 13377
subst 13375 13361 51 13376 13378
subst 13366 13367 13198 13373 13379
* 51 289
+ 13361 55
= 13381 13382
spec 12672 51 12673
spec 13383 7563 13384
subst 13360 13363 13198 13380 13385
refl 13243
law 13387
subst 13359 13241 13198 13386 13388
subst 13247 13248 13205 13357 13389
* 13200 1
+ 55 12207
= 13391 13392
spec 11428 11898 11429
spec 13393 13198 13394
subst 13203 13243 13205 13390 13395
subst 13203 13205 13192 13240 13396
* 13197 459
* 13200 13181
= 13399 13391
= 13181 1
+ 7563 51
+ 1 11875
= 13217 13403
spec 15 7563 1670
spec 13404 51 13405
s 7563
+ 11875 51
= 1 13408
= 13408 1
+ 7563 0
s 13411
+ 11875 0
s 13413
= 13414 193
add0 7563
law 13416
refl 13412
law 13418
subst 13415 13411 7563 13417 13419
addS 7563 0
law 13421
subst 13410 13412 13407 13420 13422
refl 13402
law 13424
subst 13409 13402 13407 13423 13425
= 13181 193
refl 459
law 13428
subst 13427 70 7563 13313 13429
subst 13401 13407 13402 13426 13430
subst 13401 13402 13198 13406 13431
refl 13398
law 13433
subst 13400 459 13198 13432 13434
* 1 13181
= 13194 13436
= 13193 1
+ 11898 51
spec 13255 51 13256
s 11898
+ 2907 51
= 1 13442
= 13442 1
+ 11898 0
s 13445
+ 2907 0
s 13447
= 13448 193
add0 11898
law 13450
refl 13446
law 13452
subst 13449 13445 11898 13451 13453
addS 11898 0
law 13455
subst 13444 13446 13441 13454 13456
refl 13439
law 13458
subst 13443 13439 13441 13457 13459
= 13193 193
spec 13311 5 13312
refl 464
law 13463
subst 13461 69 11898 13462 13464
subst 13438 13441 13439 13460 13465
subst 13438 13439 13197 13440 13466
refl 465
law 13468
subst 13437 464 13197 13467 13469
subst 13196 13398 13199 13435 13470
subst 13196 13199 13192 13397 13471
subst 13195 465 13192 13472 13469
+ 13191 51
+ 11875 2907
+ 13206 13475
+ 13476 51
= 13477 1
+ 51 13190
+ 13189 13479
+ 13206 289
+ 51 13215
= 13481 13482
* 17 11902
+ 13484 8
+ 13484 1
+ 5 13486
= 13485 13487
all 13488
spec 34 13189 1670
spec 13489 51 13490
spec 13483 13190 13491
+ 13190 51
+ 13189 13493
+ 13475 51
+ 13206 13495
= 13496 13215
= 13495 1
+ 7563 13197
+ 11875 289
= 13500 13232
spec 13224 51 13225
spec 13501 11898 13502
+ 7563 13439
+ 11875 13442
= 13505 13217
refl 13504
law 13507
subst 13506 13439 13197 13440 13508
+ 13475 1
+ 11875 13253
= 13510 13511
+ 7732 5
+ 13513 1
= 13514 13220
all 13515
spec 23 7563 1670
spec 13516 11898 13517
spec 13512 51 13518
subst 13498 13504 13499 13509 13519
subst 13498 13499 13479 13503 13520
refl 13494
law 13522
subst 13497 13493 13479 13521 13523
+ 13476 1
+ 13206 13510
= 13525 13526
+ 13484 5
+ 13528 1
= 13529 13485
all 13530
spec 23 13189 1670
spec 13531 13190 13532
spec 13527 51 13533
subst 13478 13494 13480 13524 13534
subst 13478 13480 13192 13492 13535
s 13191
= 1 13477
+ 13191 0
s 13539
+ 13476 0
s 13541
= 13542 193
add0 13191
law 13544
refl 13540
law 13546
subst 13543 13539 13191 13545 13547
addS 13191 0
law 13549
subst 13478 13540 13537 13548 13550
refl 13474
law 13552
subst 13538 13474 13537 13551 13553
= 13185 193
= 13184 1
* 1 11898
+ 13557 5
+ 1 13558
* 17 13559
* 5 2907
+ 13561 17
+ 5 13562
* 112 13563
= 13564 1
* 17 13558
+ 70 13566
* 112 13562
+ 148 13568
= 13569 1
+ 7563 13566
+ 11875 13568
= 13572 13217
= 13568 1
* 17 13557
+ 13575 69
* 112 13561
+ 13577 406
= 13578 1
+ 13189 69
+ 13206 406
= 13581 13215
refl 13580
law 13583
subst 13582 69 11898 13462 13584
+ 1 406
= 13578 13586
= 13577 1
* 17 11898
* 1 13589
* 5 12568
= 13591 59
= 12568 1
* 11898 17
spec 13327 17 13328
* 69 17
= 12574 1080
refl 13596
law 13598
subst 13597 69 11898 13462 13599
= 1 12574
* 406 1
* 112 70
= 13602 13603
spec 12119 5 12120
spec 13604 17 13605
subst 13601 13596 13589 13606 13599
subst 13593 13596 13594 13600 13607
subst 13593 13594 13188 13595 13608
refl 13590
law 13610
subst 13592 13589 13188 13609 13611
* 7563 11898
spec 13305 11898 13306
* 70 11898
* 148 2907
= 13616 11877
refl 13615
law 13618
subst 13617 70 7563 13313 13619
= 1 13616
spec 13288 11898 13318
subst 13621 13615 13575 13622 13619
subst 13588 13615 13613 13620 13623
subst 13588 13613 13590 13614 13624
subst 13588 13590 13189 13612 13625
refl 13576
law 13627
subst 13587 13575 13189 13626 13628
subst 13579 13580 13204 13585 13629
+ 13561 1
* 112 13631
+ 13577 311
= 13632 13633
spec 12089 13557 12090
spec 13634 5 13635
subst 13574 13576 13204 13630 13636
refl 13571
law 13638
subst 13573 13566 13204 13637 13639
+ 1 13568
= 13569 13641
refl 13567
law 13643
subst 13642 70 7563 13313 13644
subst 13570 13571 13210 13640 13645
spec 12089 1 12090
spec 11283 13558 13647
subst 13565 13567 13210 13646 13648
subst 13565 13210 13191 13227 13649
= 13184 311
= 13183 1
+ 13558 1
+ 13562 5
= 13654 1
+ 13557 13
+ 13561 8
+ 5 13631
= 13657 13658
* 17 3712
+ 13660 8
+ 13660 1
+ 5 13662
= 13661 13663
all 13664
spec 34 13557 1670
spec 13665 1 13666
spec 13659 5 13667
+ 13557 8
+ 13561 18
= 13670 13631
refl 13669
law 13672
subst 13671 8 13 11466 13673
+ 13562 1
+ 13561 25
= 13675 13676
+ 13660 5
+ 13678 1
= 13679 13661
all 13680
spec 23 13557 1670
spec 13681 5 13682
spec 13677 1 13683
subst 13655 13669 13656 13674 13684
subst 13655 13656 13559 13668 13685
= 13183 13
= 13182 1
* 5 13198
* 17 13201
= 13690 1
+ 5 13557
spec 3655 13557 3656
* 5 7563
+ 3297 13694
* 17 11875
+ 2393 13696
= 13697 1
+ 5 13694
+ 17 13696
= 13700 25
= 13696 1
* 64 17
spec 12189 17 12190
* 59 17
* 69 112
= 13706 1080
refl 13705
law 13708
subst 13707 59 64 13281 13709
= 1 13706
spec 84 17 13291
subst 13711 13705 13694 13712 13709
subst 13702 13705 13703 13710 13713
subst 13702 13703 13557 13704 13714
refl 13699
law 13716
subst 13701 13694 13557 13715 13717
+ 1 13696
= 13697 13719
refl 13695
law 13721
subst 13720 3297 5 6189 13722
subst 13698 13699 13692 13718 13723
spec 11299 7563 11300
subst 13691 13695 13692 13724 13725
subst 13691 13692 13558 13693 13726
= 13182 70
refl 460
law 13729
subst 13728 459 13198 13432 13730
subst 13688 13689 13558 13727 13731
refl 461
law 13733
subst 13687 460 13558 13732 13734
subst 13652 13653 13559 13686 13735
refl 462
law 13737
subst 13651 461 13559 13736 13738
subst 13556 13560 13191 13650 13739
refl 463
law 13741
subst 13555 462 13191 13740 13742
subst 13186 13537 13474 13554 13743
subst 13186 13474 13192 13536 13744
subst 13186 13192 465 13473 13745
gen 13746
gen 13747
gen 13748
mp 469 13180 13749
intro 13750
* 7973 5
* 8596 1
s 13753
= 13752 13754
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
= 58 252
imp 13762 89
all 13763
spec 9357 193 1670
spec 293 1 1670
mp 293 13765 13766
= 113 127
imp 13768 89
all 13769
imp 13770 89
imp 692 186
imp 9222 13772
spec 12843 17 12844
spec 13773 112 13774
+ 193 5
= 13776 17
spec 478 5 1670
+ 6 17
= 13779 1
+ 51 13
+ 168 5
= 1 13782
= 13782 1
+ 2920 5
= 13785 1
+ 51 18
= 13787 289
refl 12703
law 13789
subst 13788 8 13 11466 13790
+ 2920 1
+ 51 25
= 13792 13793
spec 13236 5 13237
spec 13794 1 13795
subst 13786 12703 13781 13791 13796
= 13782 13
refl 7
law 13799
subst 13798 6 3649 3674 13800
subst 13784 13234 13781 13797 13801
subst 13783 7 13781 13802 13800
+ 289 5
spec 13236 1 13237
spec 13235 5 13805
= 13779 42
= 6 1
+ 1 51
spec 15 1 1670
spec 14 51 13810
= 1 3654
= 3654 1
+ 1 0
s 13814
= 3661 193
add0 1
law 13817
refl 13815
law 13819
subst 13816 13814 1 13818 13820
addS 1 0
law 13822
subst 13813 13815 193 13821 13823
refl 13809
law 13825
subst 13812 13809 193 13824 13826
subst 13808 13809 289 13811 13827
refl 13776
law 13829
subst 13807 193 289 13828 13830
subst 13780 13804 13781 13806 13831
subst 13780 13781 7 13803 13832
subst 13780 7 17 1670 13833
mp 13777 13778 13834
intro 13835
mp 480 13775 13836
mp 13771 13837 1670
mp 10652 13767 13838
* 9499 5
s 13103
= 13840 13841
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
* 7973 1
* 7972 7972
* 7972 13850
s 13851
= 13849 13852
imp 13853 89
all 13854
= 289 7972
imp 13856 89
all 13857
imp 13858 89
spec 404 437 1670
= 289 625
imp 13861 89
all 13862
imp 13863 89
imp 302 13864
imp 10803 13865
spec 309 168 1670
spec 13866 252 13867
mp 10799 13868 10824
mp 3884 13869 1670
mp 13859 13860 13870
* 620 747
s 13872
* 13873 5
s 13088
= 13874 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
* 618 17
* 618 9498
* 13883 13884
+ 13885 5
* 9499 13886
= 13887 13841
imp 13888 89
all 13889
imp 13890 89
* 356 7972
* 1547 13892
+ 13893 1
spec 13880 13894 1670
* 7973 13894
* 8596 13893
s 13897
= 13896 13898
spec 13889 13893 1670
= 13887 1
* 7973 13893
+ 13902 13849
* 9499 13885
+ 13904 13840
= 13905 1
+ 13902 13852
* 9498 9498
* 9498 13908
s 13909
+ 13904 13910
= 13911 1
* 570 13893
s 13913
+ 13902 13914
* 8534 13885
s 13916
+ 13904 13917
= 13918 1
+ 7973 570
* 13920 13893
s 13921
+ 9499 8534
* 13923 13885
s 13924
* 1 13885
s 13926
= 13925 13927
= 1 8625
= 8625 1
+ 356 168
* 13931 569
s 13932
+ 618 356
* 13934 576
s 13935
= 13936 1
+ 7972 570
s 13938
= 1 13923
+ 9499 1
+ 9498 1
s 13942
= 13941 13943
spec 11 7972 1670
spec 13944 570 13945
refl 13920
law 13947
subst 13940 13920 13939 13946 13948
= 13936 193
* 13934 1
+ 628 361
= 13951 13952
+ 620 5
* 13954 1
+ 10093 59
= 13955 13956
all 13957
spec 80 356 1670
spec 13958 168 13959
spec 13953 569 13960
refl 13933
law 13962
subst 13950 13932 13938 13961 13963
subst 13937 13939 13920 13949 13964
s 4358
= 8625 13966
+ 356 17
s 13968
= 1 13934
addS 356 17
law 13971
refl 13931
law 13973
subst 13970 13931 13969 13972 13974
= 620 193
+ 618 112
= 1 13977
refl 13968
law 13979
subst 13978 13968 127 1670 13980
refl 618
law 13982
subst 13976 127 13968 13981 13983
subst 11435 13969 13931 13975 13984
refl 8596
law 13986
subst 13967 618 13931 13985 13987
subst 13930 13933 13920 13965 13988
subst 13929 8596 13920 13989 13987
refl 13922
law 13991
subst 13928 13920 8596 13990 13992
+ 13902 13913
s 13994
+ 13904 13916
s 13996
= 13997 193
= 1 13924
* 13923 1
* 9499 1
* 8534 1
+ 14001 14002
= 14000 14003
+ 13873 5
* 14005 1
* 13873 1
+ 14007 59
= 14006 14008
all 14009
spec 80 7973 1670
spec 14010 570 14011
spec 14004 13893 14012
refl 13921
law 14014
subst 13999 13921 13994 14013 14015
refl 13995
law 14017
subst 13998 13994 13921 14016 14018
addS 13902 13913
law 14020
subst 13919 13995 13922 14019 14021
subst 13919 13922 13898 13993 14022
+ 13904 193
= 13911 14024
= 1 13916
= 13916 1
* 168 1547
* 569 13892
* 14028 14029
* 576 13884
* 1 14031
= 14032 13909
* 356 13883
= 1 14034
= 14034 1
* 168 5
* 356 14037
* 356 17
* 618 14039
= 14040 628
refl 14038
law 14042
subst 14041 14037 569 1670 14043
+ 13561 11875
+ 11898 14045
+ 5 14046
= 1 14040
= 14040 1
+ 5 11898
* 2922 14050
* 6433 11881
= 14052 1
+ 14050 14045
+ 11881 1
+ 17 13253
= 14055 14056
spec 11176 11898 11177
spec 14057 14045 14058
* 51 14050
* 112 14050
+ 14060 14061
* 51 11881
* 127 11881
+ 14063 14064
= 14065 1
+ 14050 14061
+ 11881 14064
= 14068 14055
= 14064 1
+ 11875 13561
+ 1 7732
= 13221 14072
spec 15 11875 1670
spec 14073 13561 14074
* 112 11898
+ 148 14076
* 127 2907
+ 146 14078
= 14079 1
+ 11875 14076
+ 7732 14078
= 14082 13221
= 14078 1
* 5 406
* 17 2345
= 14086 70
refl 14085
law 14088
subst 14087 406 2907 2915 14089
* 11875 17
* 7732 1
* 17 2912
= 14092 14093
spec 13289 112 13290
spec 14094 17 14095
* 148 17
* 146 112
= 14098 1080
refl 14097
law 14100
subst 14099 148 11875 12603 14101
= 1 14098
* 146 1
* 127 70
= 14104 14105
spec 6348 5 6349
spec 14106 17 14107
subst 14103 14097 14076 14108 14101
subst 14084 14097 14091 14102 14109
subst 14084 14091 14085 14096 14110
subst 14084 14085 13561 14090 14111
refl 14081
law 14113
subst 14083 14076 13561 14112 14114
+ 1 14078
= 14079 14116
refl 14077
law 14118
subst 14117 148 11875 12603 14119
subst 14080 14081 14071 14115 14120
* 127 25
+ 146 2912
= 14122 14123
spec 2952 5 2953
spec 14124 11898 14125
subst 14070 14077 14071 14121 14126
subst 14070 14071 14045 14075 14127
refl 14067
law 14129
subst 14069 14061 14045 14128 14130
+ 1 14064
= 14065 14132
= 14063 1
* 51 11898
+ 218 14135
+ 2559 12648
= 14137 1
+ 5 14135
+ 17 12648
= 14140 25
spec 56 11898 1670
refl 14139
law 14143
subst 14141 14135 11898 14142 14144
+ 1 12648
= 14137 14146
refl 14136
law 14148
subst 14147 218 5 2589 14149
subst 14138 14139 14050 14145 14150
spec 12668 11898 12674
subst 14134 14136 14050 14151 14152
refl 14062
law 14154
subst 14133 14060 14050 14153 14155
subst 14066 14067 14054 14131 14156
spec 12767 14050 12768
subst 14053 14062 14054 14157 14158
subst 14053 14054 14047 14059 14159
* 2922 14037
* 6433 14039
= 14162 12765
= 14039 1
* 2920 5
* 2922 17
= 14166 1
+ 218 69
+ 2559 406
= 14169 1
+ 5 69
+ 17 406
= 14172 25
refl 14171
law 14174
subst 14173 69 11898 13462 14175
= 14169 13586
refl 14168
law 14178
subst 14177 218 5 2589 14179
subst 14170 14171 14050 14176 14180
= 12747 12750
spec 11428 17 11429
spec 14182 5 14183
subst 14167 14168 14050 14181 14184
= 14039 7563
refl 14037
law 14187
subst 14186 168 2920 2984 14188
subst 14164 14165 14050 14185 14189
refl 14161
law 14191
subst 14163 14037 14050 14190 14192
* 1 14039
= 14040 14194
subst 14195 356 2922 12250 14043
subst 14049 14161 14051 14193 14196
subst 14049 14051 14047 14160 14197
subst 14048 14038 14047 14198 14043
+ 5 11875
* 2920 14200
+ 17 7732
* 2922 14202
= 14203 1
+ 11898 13561
+ 14200 14205
+ 2907 13660
+ 14202 14207
= 14208 1
+ 11875 14205
+ 5 14210
+ 7732 14207
+ 17 14212
= 14213 25
= 14212 1
+ 11898 14071
+ 7732 13660
+ 2907 14217
= 14218 13253
refl 14216
law 14220
subst 14219 14071 14045 14075 14221
+ 7732 13253
+ 2907 13221
= 14223 14224
+ 854 8
+ 854 1
+ 5 14227
= 14226 14228
all 14229
spec 34 11875 1670
spec 14230 11898 14231
spec 14225 13561 14232
subst 14215 14216 14046 14222 14233
refl 14211
law 14235
subst 14214 14210 14046 14234 14236
+ 14202 1
+ 17 13221
= 14238 14239
spec 11176 11875 11177
spec 14240 14205 14241
subst 14209 14211 14047 14237 14242
* 51 14200
* 17 14200
+ 14244 14245
* 51 14202
* 112 14202
+ 14247 14248
= 14249 1
+ 14200 14245
+ 14202 14248
= 14252 14238
= 14248 1
+ 69 13696
* 112 7732
+ 406 14256
= 14257 1
+ 11898 13696
+ 2907 14256
= 14260 13253
= 14256 1
* 11898 112
spec 13327 112 13328
* 406 127
= 14265 2813
refl 13706
law 14267
subst 14266 69 11898 13462 14268
= 1 14265
spec 13604 112 13605
subst 14270 13706 13696 14271 14268
subst 14262 13706 14263 14269 14272
subst 14262 14263 13561 14264 14273
refl 14259
law 14275
subst 14261 13696 13561 14274 14276
+ 1 14256
= 14257 14278
refl 14255
law 14280
subst 14279 69 11898 13462 14281
subst 14258 14259 14205 14277 14282
* 112 25
+ 406 311
= 14284 14285
spec 12089 5 12090
spec 14286 11875 14287
subst 14254 14255 14205 14283 14288
refl 14251
law 14290
subst 14253 14245 14205 14289 14291
+ 1 14248
= 14249 14293
= 14247 1
+ 218 13364
* 51 7732
+ 2559 14297
= 14298 1
+ 5 13364
+ 17 14297
= 14301 25
spec 56 11875 1670
refl 14300
law 14304
subst 14302 13364 11875 14303 14305
+ 1 14297
= 14298 14307
refl 14296
law 14309
subst 14308 218 5 2589 14310
subst 14299 14300 14200 14306 14311
spec 12668 11875 12674
subst 14295 14296 14200 14312 14313
refl 14246
law 14315
subst 14294 14244 14200 14314 14316
subst 14250 14251 14206 14292 14317
spec 14182 14200 14183
subst 14204 14246 14206 14318 14319
subst 14204 14206 14047 14243 14320
* 2920 1547
* 2922 13883
= 14323 12747
= 13883 1
* 2922 5
* 6433 17
= 14327 1
+ 218 148
+ 2559 146
= 14330 1
+ 5 148
+ 17 146
= 14333 25
refl 14332
law 14335
subst 14334 148 11875 12603 14336
+ 1 146
= 14330 14338
refl 14329
law 14340
subst 14339 218 5 2589 14341
subst 14331 14332 14200 14337 14342
spec 12767 5 12768
subst 14328 14329 14200 14343 14344
= 13883 7563
refl 1547
law 14347
subst 14346 356 2922 12250 14348
subst 14325 14326 14200 14345 14349
refl 14322
law 14351
subst 14324 1547 14200 14350 14352
* 1 13883
= 14034 14354
refl 14028
law 14356
subst 14355 168 2920 2984 14357
subst 14036 14322 14201 14353 14358
subst 14036 14201 14047 14321 14359
subst 14036 14047 14038 14199 14360
subst 14036 14038 7972 14044 14361
subst 14035 14028 7972 14362 14357
* 9498 1
= 14364 13909
= 1 14031
= 14031 1
* 569 356
* 14368 7972
* 576 618
* 14370 9498
* 1 9498
= 14371 14372
* 576 1
= 14374 4358
spec 66 569 1670
spec 14375 356 14376
refl 14369
law 14378
subst 14373 14368 7972 14377 14379
= 1 14371
* 14370 1
* 576 628
= 14382 14383
* 747 5
* 14385 1
* 747 59
= 14386 14387
all 14388
spec 86 569 1670
spec 14389 356 14390
spec 14384 7972 14391
subst 14381 14369 14029 14392 14379
subst 14367 14369 13850 14380 14393
refl 14029
law 14395
subst 14366 14029 13850 14394 14396
refl 13851
law 14398
subst 14365 13850 14029 14397 14399
subst 14033 7972 14028 14363 14400
* 13883 1
* 8534 14402
* 14034 14374
= 14403 14404
* 8580 59
* 747 1
* 625 14407
= 14406 14408
all 14409
* 6857 59
* 1053 70
= 14411 14412
all 14413
all 14414
spec 412 168 1670
spec 14415 569 14416
spec 14410 1547 14417
spec 14405 13892 14418
subst 14027 14030 13851 14401 14419
refl 13913
law 14421
subst 14026 13913 13851 14420 14422
refl 13907
law 14424
subst 14025 13851 13913 14423 14425
subst 13912 13915 13898 14023 14426
+ 13904 1
= 13905 14428
refl 13903
law 14430
subst 14429 13849 13852 1670 14431
subst 13906 13907 13898 14427 14432
+ 13885 1
* 9499 14434
+ 13904 14001
= 14435 14436
* 13873 8
+ 13874 14007
= 14438 14439
all 14440
spec 74 7973 1670
spec 14441 13893 14442
spec 14437 1 14443
subst 13901 13903 13898 14433 14444
mp 13899 13900 14445
intro 14446
mp 13891 13895 14447
intro 14448
mp 13882 1670 14449
intro 14450
gen 14451
mp 13855 13871 14452
intro 14453
dne 14454
mp 13848 1670 14455
intro 14456
gen 14457
mp 13764 13839 14458
intro 14459
dne 14460
mp 13761 1670 14461
intro 14462
gen 14463
mp 435 1670 14464
intro 14465
dne 14466
intro 14467
intro 14468
intro 14469
intro 14470
gen 14471
gen 14472
gen 14473
gen 14474
mp 458 13751 14475
intro 14476
* 2345 69
= 14478 1
* 112 83
* 112 69
* 127 14481
= 14482 1
* 112 12188
* 146 148
= 1 14485
spec 14106 70 14107
refl 408
law 14488
subst 14486 408 14484 14487 14489
= 14482 2912
= 14481 1
* 17 148
= 1 14493
= 14493 1
= 14493 70
refl 12188
law 14497
subst 14496 70 7563 13313 14498
subst 14495 13694 13557 13715 14499
subst 14494 12188 13557 14500 14498
* 17 64
= 14076 1
* 1 69
= 14085 59
refl 14504
law 14506
subst 14505 69 11898 13462 14507
* 7563 5
spec 13305 5 13306
* 70 5
= 14097 7563
refl 14511
law 14513
subst 14512 70 7563 13313 14514
= 1 14097
spec 13288 5 13318
subst 14516 14511 14502 14517 14514
subst 14503 14511 14509 14515 14518
subst 14503 14509 14504 14510 14519
subst 14503 14504 13557 14508 14520
= 14481 311
refl 83
law 14523
subst 14522 59 64 13281 14524
subst 14492 14502 13557 14521 14525
subst 14492 13557 12188 14501 14526
refl 14480
law 14528
subst 14491 83 12188 14527 14529
subst 14483 14484 408 14490 14530
spec 12583 59 12584
subst 14479 14480 408 14531 14532
gen 14533
gen 14534
gen 14535
gen 14536
mp 413 14477 14537
intro 14538
spec 395 1 1670
mp 302 14540 1670
* 168 1
* 17 13187
s 14543
= 14542 14544
imp 14545 89
all 14546
imp 14547 89
s 59
* 6 14549
= 14550 399
spec 14546 14549 1670
s 64
* 193 14553
* 1 1
* 1 14555
s 14556
= 14554 14557
subst 1537 5 193 1670 3433
* 6 5
s 14560
* 8214 14561
= 14562 1
+ 14555 14556
+ 14555 14564
+ 14555 14565
+ 1 14566
+ 1 14567
+ 1 14568
+ 51 14569
+ 51 14570
* 193 193
* 193 14572
s 14573
* 6 6
* 6 14575
s 14576
= 1 14577
= 14577 1
+ 14570 51
+ 397 398
+ 397 14581
+ 397 14582
+ 5 14583
+ 5 14584
+ 5 14585
+ 51 14586
+ 14587 51
= 14588 1
+ 14569 51
+ 51 14590
+ 14586 51
+ 51 14592
= 14593 289
= 14592 1
+ 51 14568
+ 1 14596
spec 12704 14568 12706
+ 14568 51
+ 1 14599
+ 14585 51
+ 5 14601
= 14602 8
= 14601 1
+ 51 14567
+ 1 14605
spec 12704 14567 12706
+ 14567 51
+ 1 14608
+ 14584 51
+ 5 14610
= 14611 8
= 14610 1
+ 51 14566
+ 1 14614
spec 12704 14566 12706
+ 14566 51
+ 1 14617
+ 14583 51
+ 5 14619
= 14620 8
= 14619 1
+ 51 14565
+ 14555 14623
+ 397 289
+ 397 1
+ 51 14626
= 14625 14627
+ 13187 8
+ 13187 1
+ 5 14630
= 14629 14631
all 14632
spec 34 14555 1670
spec 14633 51 14634
spec 14628 14565 14635
+ 14565 51
+ 14555 14637
+ 14582 51
+ 397 14639
= 14640 14626
= 14639 1
+ 51 14564
+ 14555 14643
spec 14628 14564 14635
+ 14564 51
+ 14555 14646
+ 14581 51
+ 397 14648
= 14649 14626
= 14648 1
+ 51 14556
+ 14555 14652
spec 14628 14556 14635
+ 14556 51
+ 14555 14655
+ 398 51
+ 397 14657
= 14658 14626
+ 398 1
+ 1 398
= 14660 14661
spec 15 14556 1670
spec 14662 51 14663
refl 14656
law 14665
subst 14659 14655 14652 14664 14666
+ 14581 1
+ 397 14660
= 14668 14669
+ 13187 5
+ 14671 1
= 14672 14629
all 14673
spec 23 14555 1670
spec 14674 14556 14675
spec 14670 51 14676
subst 14651 14656 14653 14667 14677
subst 14651 14653 14643 14654 14678
refl 14647
law 14680
subst 14650 14646 14643 14679 14681
+ 14582 1
+ 397 14668
= 14683 14684
spec 14674 14564 14675
spec 14685 51 14686
subst 14642 14647 14644 14682 14687
subst 14642 14644 14623 14645 14688
refl 14638
law 14690
subst 14641 14637 14623 14689 14691
+ 14583 1
+ 397 14683
= 14693 14694
spec 14674 14565 14675
spec 14695 51 14696
subst 14622 14638 14624 14692 14697
subst 14622 14624 14614 14636 14698
refl 14618
law 14700
subst 14621 14617 14614 14699 14701
+ 14584 1
+ 5 14693
= 14703 14704
spec 22 14566 11218
spec 14705 51 14706
subst 14613 14618 14615 14702 14707
subst 14613 14615 14605 14616 14708
refl 14609
law 14710
subst 14612 14608 14605 14709 14711
+ 14585 1
+ 5 14703
= 14713 14714
spec 22 14567 11218
spec 14715 51 14716
subst 14604 14609 14606 14712 14717
subst 14604 14606 14596 14607 14718
refl 14600
law 14720
subst 14603 14599 14596 14719 14721
+ 14586 1
+ 5 14713
= 14723 14724
spec 22 14568 11218
spec 14725 51 14726
subst 14595 14600 14597 14722 14727
subst 14595 14597 14570 14598 14728
refl 14591
law 14730
subst 14594 14590 14570 14729 14731
+ 14587 1
+ 51 14723
= 14733 14734
spec 13236 14569 13237
spec 14735 51 14736
subst 14589 14591 14571 14732 14737
s 14570
= 1 14588
+ 14570 0
s 14741
+ 14587 0
s 14743
= 14744 193
add0 14570
law 14746
refl 14742
law 14748
subst 14745 14741 14570 14747 14749
addS 14570 0
law 14751
subst 14589 14742 14739 14750 14752
refl 14580
law 14754
subst 14740 14580 14739 14753 14755
= 14577 193
= 14576 1
+ 1 14555
+ 1 14759
+ 51 14760
* 289 14761
+ 5 397
+ 5 14763
+ 51 14764
* 3649 14765
= 14766 1
+ 1 14565
+ 14761 14768
+ 5 14582
+ 14765 14770
= 14771 1
+ 14760 14768
+ 51 14773
+ 14764 14770
+ 51 14775
= 14776 289
= 14775 1
+ 14759 14768
+ 1 14779
+ 14763 14770
+ 5 14781
= 14782 8
= 14781 1
+ 14555 14768
+ 1 14785
+ 397 14770
+ 5 14787
= 14788 8
+ 397 8
+ 5 14626
= 14790 14791
spec 14633 1 14634
spec 14792 14565 14793
refl 14786
law 14795
subst 14789 14785 14567 14794 14796
+ 14763 1
= 14798 14791
spec 22 14555 11218
spec 14799 14768 14800
subst 14784 14786 14568 14797 14801
refl 14780
law 14803
subst 14783 14779 14568 14802 14804
+ 14764 1
+ 5 14798
= 14806 14807
spec 22 14759 11218
spec 14808 14768 14809
subst 14778 14780 14569 14805 14810
refl 14774
law 14812
subst 14777 14773 14569 14811 14813
+ 14765 1
+ 51 14806
= 14815 14816
spec 13236 14760 13237
spec 14817 14768 14818
subst 14772 14774 14570 14814 14819
* 51 14761
* 1 14761
+ 14821 14822
* 51 14765
* 5 14765
+ 14824 14825
= 14826 1
+ 14761 14822
+ 14765 14825
= 14829 14815
= 14825 1
* 1 14760
+ 52 14832
* 5 14764
+ 3297 14834
= 14835 1
+ 1 14832
+ 5 14834
= 14838 8
= 14834 1
* 1 14759
+ 14555 14841
* 5 14763
+ 397 14843
= 14844 14626
* 5 8
+ 397 59
= 14846 14847
spec 73 1 3316
spec 14848 14555 14849
refl 14842
law 14851
subst 14845 14841 14564 14850 14852
spec 14848 14759 14849
subst 14840 14842 14565 14853 14854
refl 14837
law 14856
subst 14839 14832 14565 14855 14857
+ 1 14834
= 14835 14859
refl 14833
law 14861
subst 14860 52 1 3303 14862
subst 14836 14837 14768 14858 14863
spec 3315 14760 3317
subst 14831 14833 14768 14864 14865
refl 14828
law 14867
subst 14830 14822 14768 14866 14868
+ 1 14825
= 14826 14870
= 14824 1
* 51 14760
+ 13361 14873
* 51 14764
+ 13361 14875
= 14876 1
+ 51 14873
+ 51 14875
= 14879 289
= 14875 1
* 51 14759
+ 55 14882
* 51 14763
+ 218 14884
= 14885 1
+ 1 14882
+ 5 14884
= 14888 8
= 14884 1
* 51 14555
+ 55 14891
* 51 397
+ 218 14893
= 14894 1
+ 1 14891
+ 5 14893
= 14897 8
spec 56 14555 1670
refl 14896
law 14900
subst 14898 14891 14555 14899 14901
+ 1 14893
= 14894 14903
refl 14892
law 14905
subst 14904 55 1 3711 14906
subst 14895 14896 14759 14902 14907
spec 12672 1 12673
spec 12671 14555 14909
subst 14890 14892 14759 14908 14910
refl 14887
law 14912
subst 14889 14882 14759 14911 14913
+ 1 14884
= 14885 14915
refl 14883
law 14917
subst 14916 55 1 3711 14918
subst 14886 14887 14760 14914 14919
spec 12671 14759 14909
subst 14881 14883 14760 14920 14921
refl 14878
law 14923
subst 14880 14873 14760 14922 14924
+ 1 14875
= 14876 14926
refl 14874
law 14928
subst 14927 13361 51 13376 14929
subst 14877 14878 14761 14925 14930
spec 13383 14760 13384
subst 14872 14874 14761 14931 14932
refl 14823
law 14934
subst 14871 14821 14761 14933 14935
subst 14827 14828 14769 14869 14936
spec 11428 1 11429
spec 11427 14761 14938
subst 14767 14823 14769 14937 14939
subst 14767 14769 14570 14820 14940
* 289 14572
* 3649 14575
= 14943 11425
= 14575 1
* 289 289
* 3649 3649
= 14947 1
+ 289 14759
spec 13235 14759 13805
* 1 289
+ 13381 14951
* 51 3649
* 5 3649
+ 14953 14954
= 14955 1
+ 289 14951
+ 3649 14954
= 14958 13234
= 14954 1
+ 52 14555
+ 3297 397
+ 1 397
= 14962 14963
refl 14961
law 14965
subst 14964 52 1 3303 14966
spec 3315 1 3317
subst 14960 14961 14759 14967 14968
refl 14957
law 14970
subst 14959 14951 14759 14969 14971
+ 1 14954
= 14955 14973
= 14953 1
+ 13361 218
= 14976 1
+ 51 55
+ 51 218
= 14979 289
refl 14978
law 14981
subst 14980 55 1 3711 14982
+ 1 218
= 14976 14984
refl 13382
law 14986
subst 14985 13361 51 13376 14987
subst 14977 14978 289 14983 14988
spec 13383 1 13384
subst 14975 13382 289 14989 14990
refl 14952
law 14992
subst 14974 13381 289 14991 14993
subst 14956 14957 14949 14972 14994
spec 11427 289 14938
subst 14948 14952 14949 14995 14996
subst 14948 14949 14761 14950 14997
* 289 193
* 3649 6
= 15000 11425
refl 14999
law 15002
subst 15001 193 289 13828 15003
* 1 6
= 14575 15005
refl 14572
law 15007
subst 15006 193 289 13828 15008
subst 14945 14999 14946 15004 15009
subst 14945 14946 14761 14998 15010
refl 14942
law 15012
subst 14944 14572 14761 15011 15013
* 1 14575
= 14576 15015
refl 14573
law 15017
subst 15016 193 289 13828 15018
subst 14758 14942 14762 15014 15019
subst 14758 14762 14570 14941 15020
refl 14574
law 15022
subst 14757 14573 14570 15021 15023
subst 14579 14739 14580 14756 15024
subst 14579 14580 14571 14738 15025
subst 14578 14574 14571 15026 15023
+ 51 289
+ 51 14759
* 15028 15029
+ 51 3649
+ 51 14763
* 15031 15032
= 15033 1
+ 1 14768
+ 51 15035
+ 15029 15036
+ 5 14770
+ 51 15038
+ 15032 15039
= 15040 1
+ 14759 15036
+ 51 15042
+ 14763 15039
+ 51 15044
= 15045 289
= 15044 1
+ 14555 15036
+ 1 15048
+ 397 15039
+ 5 15050
= 15051 8
= 15050 1
+ 14555 15035
+ 51 15054
+ 397 15038
+ 51 15056
= 15057 289
= 15056 1
spec 14792 14768 14793
subst 15059 14786 14568 14797 15060
refl 15055
law 15062
subst 15058 15054 14568 15061 15063
spec 14628 15035 14635
subst 15053 15055 14596 15064 15065
refl 15049
law 15067
subst 15052 15048 14596 15066 15068
spec 14799 15036 14800
subst 15047 15049 14597 15069 15070
subst 15047 14597 14570 14598 15071
refl 15043
law 15073
subst 15046 15042 14570 15072 15074
+ 15032 1
+ 51 14798
= 15076 15077
spec 13236 14759 13237
spec 15078 15036 15079
subst 15041 15043 14571 15075 15080
* 51 15029
* 289 15029
+ 15082 15083
* 51 15032
* 3649 15032
+ 15085 15086
= 15087 1
+ 15029 15083
+ 15032 15086
= 15090 15076
= 15086 1
+ 1 14564
+ 15029 15093
+ 5 14581
+ 15032 15095
= 15096 1
+ 14759 15093
+ 51 15098
+ 14763 15095
+ 51 15100
= 15101 289
= 15100 1
+ 14555 15093
+ 1 15104
+ 397 15095
+ 5 15106
= 15107 8
spec 14792 14564 14793
refl 15105
law 15110
subst 15108 15104 14768 15109 15111
spec 14799 15093 14800
subst 15103 15105 15035 15112 15113
refl 15099
law 15115
subst 15102 15098 15035 15114 15116
spec 15078 15093 15079
subst 15097 15099 15036 15117 15118
* 1 15029
+ 15082 15120
* 5 15032
+ 15085 15122
= 15123 1
+ 15029 15120
+ 15032 15122
= 15126 15076
= 15122 1
+ 52 14841
+ 3297 14843
= 15130 1
+ 1 14841
+ 5 14843
= 15133 8
refl 15132
law 15135
subst 15134 14841 14564 14850 15136
+ 1 14843
= 15130 15138
refl 15129
law 15140
subst 15139 52 1 3303 15141
subst 15131 15132 15093 15137 15142
spec 3315 14759 3317
subst 15128 15129 15093 15143 15144
refl 15125
law 15146
subst 15127 15120 15093 15145 15147
+ 1 15122
= 15123 15149
= 15085 1
+ 13361 14882
+ 13361 14884
= 15153 1
+ 51 14882
+ 51 14884
= 15156 289
refl 15155
law 15158
subst 15157 14882 14759 14911 15159
= 15153 14915
refl 15152
law 15162
subst 15161 13361 51 13376 15163
subst 15154 15155 15029 15160 15164
spec 13383 14759 13384
subst 15151 15152 15029 15165 15166
refl 15121
law 15168
subst 15150 15082 15029 15167 15169
subst 15124 15125 15094 15148 15170
spec 11427 15029 14938
subst 15092 15121 15094 15171 15172
subst 15092 15094 15036 15119 15173
refl 15089
law 15175
subst 15091 15083 15036 15174 15176
+ 1 15086
= 15087 15178
refl 15084
law 15180
subst 15179 15082 15029 15167 15181
subst 15088 15089 15037 15177 15182
* 15031 1
+ 55 11425
= 15184 15185
spec 11428 289 11429
spec 15186 15029 15187
subst 15034 15084 15037 15183 15188
subst 15034 15037 14571 15081 15189
* 193 1
s 15191
* 15028 15192
* 15031 14561
= 15194 15184
= 14561 1
+ 14759 51
+ 14763 51
= 15198 1
+ 51 14555
+ 1 15200
spec 12704 14555 12706
+ 14555 51
+ 1 15203
+ 397 51
+ 5 15205
= 15206 8
= 14626 14963
spec 15 14555 1670
spec 15208 51 15209
refl 15204
law 15211
subst 15207 15203 15200 15210 15212
spec 14799 51 14800
subst 15199 15204 15201 15213 15214
subst 15199 15201 15029 15202 15215
s 14759
= 1 15198
+ 14759 0
s 15219
+ 14763 0
s 15221
= 15222 193
add0 14759
law 15224
refl 15220
law 15226
subst 15223 15219 14759 15225 15227
addS 14759 0
law 15229
subst 15199 15220 15217 15228 15230
refl 15197
law 15232
subst 15218 15197 15217 15231 15233
= 14561 193
= 14560 1
* 289 1
* 3649 5
= 15238 1
+ 55 14555
+ 218 397
= 15241 14963
refl 15240
law 15243
subst 15242 55 1 3711 15244
spec 11427 1 14938
subst 15239 15240 14759 15245 15246
= 14560 64
refl 15191
law 15249
subst 15248 193 289 13828 15250
subst 15236 15237 14759 15247 15251
refl 15192
law 15253
subst 15235 15191 14759 15252 15254
subst 15196 15217 15197 15234 15255
subst 15196 15197 15029 15216 15256
refl 15193
law 15258
subst 15195 15192 15029 15257 15259
* 1 14561
= 14562 15261
s 193
= 8214 1
+ 289 51
+ 3649 51
= 15266 1
+ 51 13809
+ 51 3654
= 15269 289
refl 15268
law 15271
subst 15270 13809 289 13811 15272
spec 13235 51 13805
subst 15267 15268 15028 15273 15274
s 289
= 1 15266
+ 289 0
s 15278
+ 3649 0
s 15280
= 15281 193
add0 289
law 15283
refl 15279
law 15285
subst 15282 15278 289 15284 15286
addS 289 0
law 15288
subst 15267 15279 15276 15287 15289
refl 15265
law 15291
subst 15277 15265 15276 15290 15292
= 8214 193
refl 15263
law 15295
subst 15294 193 289 13828 15296
subst 15264 15276 15265 15293 15297
subst 15264 15265 15028 15275 15298
* 15263 15192
refl 15300
law 15301
subst 15262 15263 15028 15299 15302
subst 14563 15193 15030 15260 15303
subst 14563 15030 14571 15190 15304
subst 14563 14571 14574 15027 15305
subst 14558 193 5 14559 15306
mp 14551 14552 15307
intro 15308
mp 14548 1670 15309
intro 15310
gen 15311
mp 196 14541 15312
intro 15313
dne 15314
intro 15315
gen 15316
mp 405 14539 15317
intro 15318
spec 198 1 1670
mp 302 5605 1670
mp 3217 15321 5612
intro 15322
mp 192 15320 15323
intro 15324
gen 15325
mp 396 15319 15326
intro 15327
imp 383 89
all 15329
= 9887 17
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
imp 673 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
* 193 5
spec 373 15341 1670
spec 15340 17 15342
imp 681 89
all 15344
imp 15345 89
spec 15344 1 1670
imp 9894 681
* 438 1
+ 15349 5
= 15350 569
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 7697 15355
imp 15356 89
imp 15357 7706
all 15358
= 376 576
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 242 15364
imp 15365 89
= 576 244
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
imp 242 15371
imp 15372 89
imp 15366 15373
all 15374
all 15375
spec 387 112 1670
spec 15376 17 15377
spec 15359 5 15378
spec 15348 1 15379
mp 383 15380 1670
mp 251 15347 15381
intro 15382
mp 15346 1670 15383
intro 15384
gen 15385
mp 15330 15343 15386
intro 15387
dne 15388
gen 15389
gen 15390
gen 15391
mp 394 15328 15392
intro 15393
mp 382 1670 10033
intro 15395
dne 15396
mp 242 1670 15397
mp 380 1670 1670
intro 15399
intro 15400
mp 382 1670 15401
intro 15402
dne 15403
spec 521 1 1670
= 1 10046
subst 15406 376 127 1670 10056
subst 1745 376 244 10057 15407
mp 245 15405 15408
intro 15409
mp 523 1670 15410
intro 15411
gen 15412
mp 379 15404 15413
intro 15414
dne 15415
mp 248 15398 15416
intro 15417
intro 15418
gen 15419
gen 15420
gen 15421
gen 15422
mp 388 15394 15423
intro 15424
= 362 168
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
imp 360 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 372 15435
all 15436
= 7 168
imp 15438 89
all 15439
imp 15440 89
+ 14542 5
= 15442 0
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 15441 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
ind 372
+ 58 0
= 15454 0
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
imp 293 15459
imp 15460 89
spec 15450 0 1670
mp 293 1670 13766
* 193 0
+ 15464 0
= 15465 0
spec 15456 0 1670
* 6 0
+ 15468 0
= 15469 1
mul0 193
law 15471
add0 15464
law 15473
subst 15470 15464 0 15472 15474
mp 15466 15467 15475
intro 15476
mp 15458 15463 15477
intro 15478
mp 15461 15462 15479
intro 15480
mp 15452 15453 15481
+ 628 5
= 15483 356
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
imp 12865 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
mp 366 1670 1670
intro 15494
intro 15495
mp 368 1670 15496
intro 15497
dne 15498
+ 10093 5
= 15500 618
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 12947 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
= 6 356
imp 15511 89
= 7911 618
imp 15513 89
all 15514
imp 15515 89
+ 628 168
= 15517 356
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
imp 15516 15522
imp 15523 89
spec 15508 6 1670
imp 3653 89
= 7916 5
imp 15527 89
all 15528
imp 15529 89
imp 15526 15530
imp 7049 15531
spec 210 6 1670
spec 15532 356 15533
mp 9238 15534 1670
mp 15512 15535 1670
mp 15516 1670 15536
+ 361 6
= 15538 168
spec 15519 1 1670
+ 625 168
= 15541 1
s 362
s 10078
= 15544 193
refl 15543
law 15546
subst 15545 362 17 1670 15547
addS 361 5
law 15549
subst 15542 15543 168 15548 15550
mp 15539 15540 15551
intro 15552
mp 15521 15537 15553
intro 15554
mp 15524 15525 15555
intro 15556
mp 15510 1670 15557
intro 15558
+ 628 0
= 15560 356
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 10803 15565
imp 15566 89
spec 15508 0 1670
spec 293 112 1670
mp 10803 1670 15569
* 356 193
+ 15571 0
= 15572 168
spec 15562 193 1670
+ 10516 0
= 15575 1
+ 361 356
= 10361 1
+ 64 1
+ 64 168
= 15579 15580
= 1 618
= 1 168
refl 6
law 15584
subst 15583 6 356 1670 15585
refl 356
law 15587
subst 15582 356 6 15586 15588
+ 58 6
refl 15590
law 15591
subst 15581 6 356 15589 15592
subst 15578 15538 168 15551 15593
mulS 356 1
law 15595
add0 15571
law 15597
subst 15576 15571 15577 15596 15598
subst 15576 15577 168 15594 15599
mp 15573 15574 15600
intro 15601
mp 15564 15570 15602
intro 15603
mp 15567 15568 15604
intro 15605
mp 15510 1670 15606
intro 15607
mp 15512 15559 15608
intro 15609
dne 15610
mp 15510 1670 15611
intro 15612
gen 15613
mp 365 15499 15614
intro 15615
dne 15616
intro 15617
mp 368 1670 10251
intro 15619
dne 15620
mp 360 15618 15621
mp 15493 1670 15622
intro 15623
gen 15624
mp 371 1670 15625
intro 15626
dne 15627
intro 15628
gen 15629
mp 15437 15482 15630
gen 15631
mp 374 15425 15632
intro 15633
= 8 356
imp 15635 89
all 15636
imp 15637 89
imp 15638 341
imp 302 15639
all 15640
imp 15641 345
imp 15642 89
imp 15643 89
imp 302 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 353 15649
all 15650
= 8 0
imp 15652 89
all 15653
imp 15654 89
imp 15655 341
imp 302 15656
all 15657
imp 15658 200
imp 15659 89
imp 15660 89
imp 302 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
ind 353
= 59 168
imp 15668 89
all 15669
imp 15670 89
imp 15655 15671
imp 302 15672
all 15673
imp 102 89
imp 15674 15675
imp 15676 89
imp 15677 89
imp 293 15678
imp 15679 89
spec 15664 193 1670
= 289 0
imp 15682 89
all 15683
imp 15684 89
spec 181 0 1670
spec 2653 0 5032
mp 302 15687 1670
mp 15655 15688 1670
mp 15685 15686 15689
intro 15690
dne 15691
intro 15692
intro 15693
gen 15694
mp 15674 1670 15695
mp 102 15696 9869
intro 15697
mp 15677 15463 15698
intro 15699
mp 15680 15681 15700
intro 15701
mp 15666 15667 15702
= 8 618
imp 15704 89
all 15705
imp 15706 89
imp 15707 341
imp 302 15708
all 15709
imp 692 89
imp 15710 15711
imp 15712 89
imp 15713 89
imp 302 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
* 5 168
= 289 15720
imp 15721 89
all 15722
imp 15723 89
* 17 356
= 59 15725
imp 15726 89
all 15727
imp 15728 89
imp 15638 15729
imp 302 15730
all 15731
= 113 15720
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
imp 15732 15737
imp 15738 89
imp 15739 89
imp 15724 15740
imp 15741 89
spec 15717 15005 1670
= 289 168
imp 15744 89
all 15745
imp 15746 89
spec 308 6 5645
mp 302 15748 1670
spec 293 5 1670
mp 15747 15749 15750
mp 15724 1670 15751
imp 15583 89
= 70 112
imp 15754 89
all 15755
imp 15756 89
= 70 148
imp 15758 89
all 15759
imp 15760 89
imp 15757 15761
spec 322 1 1670
spec 321 5 15763
spec 15762 168 15764
imp 421 473
imp 302 15766
spec 15767 1 1670
mp 302 15768 1670
spec 324 17 13069
spec 209 168 10609
mp 15638 15771 1670
mp 15753 15772 1670
mp 360 15770 15773
mp 337 15769 15774
mp 341 15765 15775
mp 15729 1670 15776
intro 15777
= 64 15720
spec 15727 5 1670
= 7563 15725
subst 1643 1 168 1670 2769
* 1 356
= 361 15783
spec 66 168 1670
spec 15784 5 15785
subst 15781 168 1 15782 15786
mp 15779 15780 15787
intro 15788
mp 15729 1670 15789
intro 15790
mp 15753 15778 15791
intro 15792
dne 15793
intro 15794
intro 15795
gen 15796
mp 15732 1670 15797
= 8 15720
imp 15799 89
all 15800
imp 15801 89
spec 2367 1 2368
spec 2554 15005 15803
mp 121 15804 1670
spec 332 1 1670
spec 331 6 15806
mp 15747 15807 15750
mp 15802 15805 15808
mp 15736 15798 15809
intro 15810
mp 15739 15752 15811
intro 15812
mp 15742 15743 15813
intro 15814
intro 15815
mp 121 1670 1670
intro 15817
intro 15818
mp 346 1670 15819
intro 15820
dne 15821
mp 121 15816 15822
intro 15823
mp 344 1670 1670
intro 15825
intro 15826
mp 346 1670 15827
intro 15828
dne 15829
mp 344 15824 15830
intro 15831
mp 347 1670 1670
intro 15833
intro 15834
mp 349 1670 15835
intro 15836
dne 15837
mp 347 15832 15838
intro 15839
mp 349 1670 1950
intro 15841
dne 15842
mp 302 15840 15843
intro 15844
mp 350 15845 1670
mp 15719 1670 15846
intro 15847
gen 15848
mp 352 1670 15849
intro 15850
dne 15851
intro 15852
gen 15853
mp 15651 15703 15854
gen 15855
mp 355 15634 15856
intro 15857
+ 2393 1
= 15859 69
imp 15860 89
all 15861
imp 15862 89
= 25 2393
imp 15864 89
all 15865
imp 15866 89
= 2372 5
imp 15868 89
all 15869
imp 15870 89
imp 15871 121
imp 2380 15872
spec 2555 3297 2556
spec 15873 59 15874
= 5 3297
spec 2585 3297 2586
= 1 2393
refl 3297
law 15879
subst 15878 3297 5 6189 15880
mp 15876 15877 15881
mp 15867 15875 15882
= 2372 148
imp 15884 89
all 15885
imp 15886 89
imp 302 15887
imp 2436 15888
= 147 2441
imp 15890 89
all 15891
imp 15892 89
imp 108 15893
imp 2440 15894
all 15895
spec 4533 5 4534
spec 15896 51 15897
spec 15889 1 15898
mp 2620 15899 2662
mp 302 15900 1670
mp 15863 15883 15901
intro 15902
gen 15903
gen 15904
mp 333 15858 15905
intro 15906
+ 2960 1
= 15908 3654
imp 15909 89
all 15910
imp 15911 89
= 6458 18
imp 15913 89
all 15914
imp 15915 89
imp 15916 2552
all 15917
spec 166 5 1670
spec 15918 1 15919
spec 164 51 15920
= 169 3654
imp 15922 89
all 15923
imp 15924 89
= 15908 168
imp 15926 89
all 15927
imp 15928 89
+ 2965 1
= 15930 356
imp 15931 89
all 15932
imp 15933 89
= 15930 5
imp 15935 89
all 15936
imp 15937 89
imp 7049 15938
imp 15934 15939
+ 6445 1
= 15941 17
imp 15942 89
all 15943
imp 15944 89
= 15941 5
imp 15946 89
all 15947
imp 15948 89
imp 108 15949
imp 15945 15950
all 15951
spec 125 3654 1670
spec 15952 6 15953
spec 15940 13809 15954
= 3654 6
imp 3659 15938
spec 110 3654 1670
spec 15957 6 15958
subst 15583 6 3649 3674 15585
subst 3659 3649 6 15960 3657
mp 15956 15959 15961
mp 15929 15955 15962
= 7 3654
imp 15964 89
all 15965
imp 15966 89
= 722 168
imp 15968 89
all 15969
imp 15970 89
imp 186 7049
imp 15971 15972
spec 7058 193 7059
spec 15973 13809 15974
mp 173 15975 1670
= 193 13809
imp 13808 186
spec 110 193 1670
spec 15978 13809 15979
subst 13812 13809 289 13811 13826
subst 13808 289 13809 15981 13828
mp 15977 15980 15982
mp 15967 15976 15983
mp 15925 15963 15984
mp 15912 15921 15985
intro 15986
gen 15987
gen 15988
mp 326 15907 15989
intro 15990
= 2912 406
imp 15992 89
all 15993
imp 15994 89
* 112 64
= 15996 69
spec 15993 64 1670
* 127 11898
= 15999 1
* 311 5
* 2441 17
= 16002 7563
refl 16001
law 16004
subst 16003 311 17 1670 16005
= 1 16002
spec 6344 5 6350
subst 16007 16001 15996 16008 16005
subst 16000 16001 69 16006 16009
mp 15997 15998 16010
intro 16011
mp 15995 1670 16012
intro 16013
gen 16014
mp 314 1670 16015
intro 16016
dne 16017
intro 16018
gen 16019
gen 16020
gen 16021
mp 323 15991 16022
intro 16023
+ 13361 1
= 16025 69
imp 16026 89
all 16027
imp 16028 89
= 289 13361
imp 16030 89
all 16031
imp 16032 89
= 16025 5
imp 16034 89
all 16035
imp 16036 89
imp 16037 302
imp 16033 16038
spec 2654 13361 2655
spec 16039 59 16040
= 51 13361
imp 2507 302
spec 110 51 1670
spec 16043 13361 16044
= 1 13361
refl 13361
law 16047
subst 16046 13361 51 13376 16048
mp 16042 16045 16049
mp 16033 16041 16050
= 16025 148
imp 16052 89
all 16053
imp 16054 89
imp 302 16055
imp 550 16056
= 2560 2441
imp 16058 89
all 16059
imp 16060 89
imp 108 16061
imp 417 16062
all 16063
spec 2641 5 2642
spec 16064 51 16065
spec 16057 1 16066
mp 298 16067 1670
mp 302 16068 1670
mp 16029 16051 16069
intro 16070
intro 16071
gen 16072
gen 16073
mp 310 16024 16074
intro 16075
imp 97 293
spec 175 0 1670
spec 16077 1 16078
mp 97 16079 2763
gen 16080
mp 294 16076 16081
intro 16082
= 51 225
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 223 16088
imp 16089 89
= 51 244
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 242 16095
imp 16096 89
s 939
+ 16098 1
= 16099 258
imp 16100 89
all 16101
imp 16102 89
+ 263 939
= 51 16104
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
imp 16103 16109
imp 16110 89
imp 16097 16111
imp 236 16112
all 16113
all 16114
imp 16090 89
imp 16115 16116
imp 16117 89
imp 16118 89
imp 16090 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
spec 285 51 1670
s 13361
= 217 16126
imp 16127 89
all 16128
imp 16129 89
* 1 16126
+ 16131 51
= 51 16132
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
imp 16130 16137
imp 16138 89
* 168 51
s 16140
= 7 16141
imp 16142 89
all 16143
imp 16144 89
* 1 16141
+ 16146 5
= 51 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16145 16152
imp 16153 89
s 11875
+ 16155 1
* 256 51
s 16157
= 16156 16158
imp 16159 89
all 16160
imp 16161 89
* 1 16158
+ 16163 11875
= 51 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16162 16169
imp 16170 89
imp 16154 16171
imp 236 16172
all 16173
all 16174
imp 16139 89
imp 16175 16176
imp 16177 89
imp 16178 89
imp 16139 16179
imp 16180 89
spec 16122 51 1670
+ 216 0
= 16183 16126
spec 16128 0 1670
= 16183 1
= 1 16126
= 16126 1
= 16126 193
refl 16126
law 16190
subst 16189 13361 51 13376 16191
subst 16188 216 3292 3336 16192
subst 16187 16126 3292 16193 16191
+ 3292 0
add0 3292
law 16196
= 16183 13814
refl 16183
law 16199
subst 16198 216 3292 3336 16200
subst 16186 16195 3292 16197 16201
subst 16186 3292 16126 16194 16202
mp 16184 16185 16203
intro 16204
mp 16130 1670 16205
* 0 16126
+ 16207 51
= 51 16208
spec 16134 0 1670
= 1 16208
= 16208 1
+ 0 51
spec 3 51 1670
= 16208 13809
= 16207 1
* 0 3292
spec 49 3292 1670
= 16207 48
refl 16207
law 16220
subst 16219 16126 3292 16193 16221
subst 16216 16217 0 16218 16222
refl 16208
law 16224
subst 16215 16207 0 16223 16225
subst 16212 16213 51 16214 16226
subst 16211 16208 51 16227 16225
mp 16209 16210 16228
intro 16229
mp 16136 16206 16230
intro 16231
mp 16139 1670 16232
mp 16175 1670 9290
mp 16139 16234 16232
intro 16235
mp 16178 16233 16236
intro 16237
mp 16181 16182 16238
intro 16239
mp 16124 16125 16240
intro 16241
gen 16242
mp 288 16083 16243
intro 16244
spec 7058 1 7059
spec 12842 5 16246
spec 8195 1 8196
mp 108 16248 1670
mp 187 16249 1670
mp 186 16247 16250
mp 204 16251 1670
mp 9271 9272 16252
intro 16253
dne 16254
intro 16255
intro 16256
gen 16257
gen 16258
mp 215 16245 16259
intro 16260
mp 192 15320 1670
spec 4793 1 1670
+ 618 5
= 16264 1
= 1 133
refl 135
law 16267
subst 16266 135 17 1670 16268
subst 1526 17 135 16269 2520
= 16264 128
+ 51 2961
+ 112 193
+ 127 6
= 1 16274
= 16274 1
+ 127 3649
= 16277 1
+ 51 6457
= 16279 289
spec 2926 1 2927
refl 6436
law 16282
subst 16280 113 2961 16281 16283
+ 127 289
+ 51 128
= 16285 16286
spec 11664 51 11665
spec 16287 1 16288
subst 16278 6436 16272 16284 16289
= 16274 128
refl 16273
law 16292
subst 16291 193 289 13828 16293
subst 16276 6435 16272 16290 16294
subst 16275 16273 16272 16295 16293
+ 2922 1
+ 6433 5
= 16298 1
+ 6433 1
= 16300 16286
spec 13236 112 13237
spec 16301 1 16302
subst 16299 6436 16272 16284 16303
= 16264 13
refl 722
law 16306
subst 16305 356 2922 12250 16307
subst 16265 16297 16272 16304 16308
subst 16265 16272 16273 16296 16309
subst 16271 193 5 14559 16310
subst 16265 135 17 16270 16311
mp 1356 16263 16312
intro 16313
mp 4795 1670 16314
intro 16315
gen 16316
mp 196 16262 16317
intro 16318
dne 16319
mp 1359 1670 16320
intro 16321
= 112 113
subst 16323 0 1 5612 6211
subst 1636 25 5 1670 16324
mp 37 1670 16325
intro 16326
dne 16327
mp 1359 1670 16328
intro 16329
mp 192 16322 16330
intro 16331
dne 16332
mp 1359 1670 16333
intro 16334
gen 16335
mp 107 1670 16336
intro 16337
dne 16338
intro 16339
intro 16340
gen 16341
gen 16342
mp 211 16261 16343
intro 16344
= 8 168
imp 16346 89
all 16347
imp 16348 89
imp 894 16349
all 16350
imp 206 16351
all 16352
imp 97 89
imp 16354 15655
all 16355
ind 206
mp 97 1670 2763
intro 16358
dne 16359
intro 16360
gen 16361
mp 16356 16357 16362
= 25 356
imp 16364 89
all 16365
imp 16366 89
spec 175 1 1670
spec 174 17 16368
imp 15711 421
spec 16370 1 1670
= 619 6
imp 16372 89
all 16373
imp 16374 89
imp 692 16375
spec 175 17 1670
spec 16376 1 16377
mp 121 16378 1670
subst 1363 193 5 14559 16379
mp 1359 1670 16380
intro 16381
mp 345 16371 16382
mp 337 16369 16383
subst 15707 193 5 14559 16384
mp 16367 1670 16385
intro 16386
gen 16387
mp 196 16262 16388
intro 16389
dne 16390
mp 16349 1670 16391
intro 16392
spec 97 6 1670
subst 15638 0 1 5612 16394
mp 16349 1670 16395
intro 16396
mp 192 16393 16397
intro 16398
dne 16399
intro 16400
gen 16401
intro 16402
gen 16403
mp 16353 16363 16404
mp 207 16345 16405
intro 16406
= 193 0
imp 16408 89
= 6 193
imp 16410 89
all 16411
imp 16412 89
imp 16409 16413
imp 198 16414
all 16415
= 0 0
imp 16417 89
= 0 193
imp 16419 89
all 16420
imp 16421 89
imp 16418 16422
ind 198
mp 16417 1670 3226
intro 16425
dne 16426
intro 16427
mp 16423 16424 16428
= 193 193
spec 16411 1 1670
refl 193
law 16432
mp 16430 16431 16433
intro 16434
intro 16435
intro 16436
gen 16437
mp 16416 16429 16438
mp 199 16407 16439
intro 16440
mp 186 16247 1670
spec 109 5 2766
subst 1537 5 1 1670 3433
mp 1643 16443 16444
mp 204 16442 16445
mp 9271 9272 16446
intro 16447
intro 16448
gen 16449
gen 16450
mp 190 16441 16451
intro 16452
nz 1
law 16454
+ 5 193
= 16456 3660
+ 1 6
= 16458 13814
= 6 0
imp 16459 16460
+ 1 168
= 16462 13
= 168 5
imp 16463 16464
all 16465
spec 46 193 1670
spec 16466 0 16467
spec 16461 5 16468
+ 17 6
= 16470 1
= 1 2968
refl 3660
law 16473
subst 16472 3660 5 3664 16474
subst 13784 5 3660 16475 1670
+ 17 3649
= 16477 1
+ 17 289
= 16479 13793
spec 11508 51 11509
spec 16480 1 16481
subst 16478 12703 13781 13791 16482
= 16470 25
refl 16456
law 16485
subst 16484 193 289 13828 16486
subst 16471 12702 13781 16483 16487
subst 16471 13781 7 13803 16488
subst 16471 7 3660 16476 16489
mp 16457 16469 16490
mp 16408 16455 16491
mp 89 1670 16492
intro 16493
gen 16494
mp 179 1670 16495
intro 16496
dne 16497
intro 16498
gen 16499
mp 182 16453 16500
intro 16501
spec 15969 1 1670
+ 356 5
= 16504 193
= 1 135
refl 25
law 16507
subst 16506 25 5 1670 16508
subst 1537 5 25 16509 3433
= 16504 1
+ 51 42
s 25
s 135
= 1 16514
= 16514 1
+ 42 51
+ 5 112
+ 16518 51
= 16519 1
+ 1 2920
spec 12704 17 12706
+ 1 2960
+ 5 2965
= 16524 8
refl 16523
law 16526
subst 16525 2960 2920 2964 16527
+ 16518 1
= 16529 11506
spec 22 17 11218
spec 16530 51 16531
subst 16520 16523 16521 16528 16532
subst 16520 16521 16512 16522 16533
s 42
= 1 16519
+ 42 0
s 16537
+ 16518 0
s 16539
= 16540 193
add0 42
law 16542
refl 16538
law 16544
subst 16541 16537 42 16543 16545
addS 42 0
law 16547
subst 16520 16538 16535 16546 16548
refl 16517
law 16550
subst 16536 16517 16535 16549 16551
= 16514 193
spec 2962 1 2963
refl 16513
law 16555
subst 16553 25 42 16554 16556
subst 16516 16535 16517 16552 16557
subst 16516 16517 16512 16534 16558
subst 16515 16513 16512 16559 16556
+ 2922 5
= 16561 1
+ 51 135
= 16563 289
refl 13793
law 16565
subst 16564 25 42 16554 16566
= 16297 6436
spec 13236 17 13237
spec 16568 1 16569
subst 16562 13793 16512 16567 16570
= 16504 13
refl 169
law 16573
subst 16572 168 2920 2984 16574
subst 16511 13792 16512 16571 16575
subst 16511 16512 16513 16560 16576
subst 16505 25 5 16510 16577
mp 170 16503 16578
intro 16579
mp 15971 1670 16580
intro 16581
gen 16582
mp 107 1670 16583
intro 16584
dne 16585
intro 16586
gen 16587
gen 16588
mp 176 16502 16589
intro 16590
spec 130 1 1670
+ 113 5
= 16593 18
= 6458 113
= 6457 112
imp 16595 16596
= 8750 8
= 8749 5
imp 16598 16599
all 16600
spec 40 113 1670
spec 16601 17 16602
spec 16597 5 16603
+ 6457 17
= 16605 1
+ 1 16518
+ 133 5
= 1 16608
= 16608 1
+ 6394 5
= 16611 1
+ 5 2961
spec 32 112 11524
+ 17 6457
= 16615 25
refl 11506
law 16617
subst 16616 113 2961 16281 16618
+ 6394 1
+ 17 128
= 16620 16621
spec 11176 112 11177
spec 16622 1 16623
subst 16612 11506 16613 16619 16624
subst 16612 16613 16607 16614 16625
= 16608 13
spec 2926 5 2927
refl 159
law 16629
subst 16627 135 16518 16628 16630
subst 16610 16529 16607 16626 16631
subst 16609 159 16607 16632 16630
+ 2961 5
+ 5 127
+ 16635 17
= 16636 1
+ 1 135
+ 5 133
= 16639 8
refl 16638
law 16641
subst 16640 135 16518 16628 16642
+ 16635 1
= 16644 6439
spec 22 112 11218
spec 16645 5 16646
subst 16637 16638 16607 16643 16647
= 16605 42
refl 16593
law 16650
subst 16649 113 2961 16281 16651
subst 16606 16634 16607 16648 16652
subst 16606 16607 159 16633 16653
subst 16606 159 18 1670 16654
mp 16594 16604 16655
mp 114 16592 16656
intro 16657
mp 132 1670 16658
intro 16659
gen 16660
mp 162 1670 16661
intro 16662
dne 16663
intro 16664
gen 16665
gen 16666
gen 16667
mp 167 16591 16668
intro 16669
+ 1160 1
= 16671 146
imp 16672 89
all 16673
imp 16674 89
+ 6248 1
= 16676 1160
imp 16677 89
all 16678
imp 16679 89
+ 11875 2912
+ 1160 16681
= 16682 146
spec 16678 16681 1670
+ 7732 64
+ 6248 16685
= 16686 1080
= 1 11064
refl 532
law 16689
subst 16688 532 127 1670 16690
subst 1823 127 532 16691 10049
* 11064 5
+ 7732 16693
+ 6248 16694
* 11064 1
= 16695 16696
= 1 6457
refl 113
law 16699
subst 16698 113 17 1670 16700
subst 1526 17 113 16701 2520
= 16695 1
+ 11875 854
+ 2836 16704
+ 64 16705
* 532 113
* 11064 6457
= 1 16708
= 16708 1
+ 5 252
* 16711 2961
+ 17 569
* 16713 16635
= 16714 1
+ 64 11875
+ 2836 854
+ 16716 16717
+ 11898 7732
+ 975 7640
+ 16719 16720
= 16721 1
+ 11875 16717
+ 64 16723
+ 7732 16720
+ 11898 16725
= 16726 11915
+ 7732 4476
+ 975 13221
= 16728 16729
spec 14230 2836 14231
spec 16730 854 16731
refl 16724
law 16733
subst 16727 16723 16705 16732 16734
+ 16719 1
+ 11898 13221
= 16736 16737
spec 12025 11875 12026
spec 16738 16717 16739
subst 16722 16724 16706 16735 16740
* 5 2961
* 252 2961
+ 16742 16743
* 17 16635
* 569 16635
+ 16745 16746
= 16747 1
+ 16716 16743
+ 16719 16746
= 16750 16736
= 16746 1
+ 2949 1160
+ 3182 6248
= 16754 1
+ 2836 1160
+ 975 6248
= 16757 4476
spec 11735 112 11736
refl 16756
law 16760
subst 16758 1160 854 16759 16761
+ 1 6248
= 16754 16763
refl 16753
law 16765
subst 16764 2949 2836 11737 16766
subst 16755 16756 16717 16762 16767
* 569 8
+ 3182 11734
= 16769 16770
* 576 8
* 576 5
+ 16773 14374
= 16772 16774
all 16775
spec 74 252 1670
spec 16776 1 16777
spec 16771 112 16778
subst 16752 16753 16717 16768 16779
refl 16749
law 16781
subst 16751 16743 16717 16780 16782
+ 1 16746
= 16747 16784
= 16745 1
+ 59 11875
+ 69 7732
= 16788 14072
refl 16787
law 16790
subst 16789 59 64 13281 16791
spec 11284 1 11285
spec 72 112 16793
subst 16786 16787 16716 16792 16794
refl 16744
law 16796
subst 16785 16742 16716 16795 16797
subst 16748 16749 16718 16783 16798
* 16713 1
+ 70 11734
= 16800 16801
* 135 1
+ 311 59
= 16803 16804
all 16805
spec 80 5 1670
spec 16806 252 16807
spec 16802 2961 16808
subst 16715 16744 16718 16799 16809
subst 16715 16718 16706 16741 16810
* 16711 113
* 16713 6457
= 16813 16800
refl 16812
law 16815
subst 16814 113 2961 16281 16816
* 1 6457
= 16708 16818
spec 11370 5 11371
refl 16707
law 16821
subst 16819 532 16711 16820 16822
subst 16710 16812 16712 16817 16823
subst 16710 16712 16706 16811 16824
subst 16709 16707 16706 16825 16822
+ 2836 11875
+ 64 16827
+ 854 16828
+ 975 7732
+ 11898 16830
+ 7640 16831
= 16832 1
+ 854 16827
+ 64 16834
+ 7640 16830
+ 11898 16836
= 16837 11915
= 16836 1
+ 854 11875
+ 2836 16840
+ 7640 7732
+ 975 16842
= 16843 4476
+ 7640 1
+ 1 7640
= 16845 16846
spec 15 854 1670
spec 16847 11875 16848
refl 16841
law 16850
subst 16844 16840 16704 16849 16851
+ 7640 4476
+ 975 16845
= 16853 16854
+ 7667 8
+ 7667 1
+ 5 16857
= 16856 16858
all 16859
spec 34 854 1670
spec 16860 2836 16861
spec 16855 11875 16862
subst 16839 16841 16705 16852 16863
refl 16835
law 16865
subst 16838 16834 16705 16864 16866
+ 7640 11915
+ 11898 16845
= 16868 16869
spec 16860 64 16861
spec 16870 16827 16871
subst 16833 16835 16706 16867 16872
* 532 1
+ 11875 16874
+ 854 16875
+ 7640 16694
= 16877 16845
= 16694 1
+ 64 2836
+ 11875 16880
+ 11898 975
+ 7732 16882
= 16883 1
+ 11875 2836
+ 64 16885
+ 7732 975
+ 11898 16887
= 16888 11915
spec 14073 2836 14074
refl 16886
law 16891
subst 16889 16885 16827 16890 16892
+ 7732 11915
= 16894 16737
spec 14230 64 14231
spec 16895 2836 16896
subst 16884 16886 16828 16893 16897
= 16694 13221
= 16693 1
* 16711 1
* 16713 5
= 16902 1
+ 59 2949
+ 69 3182
= 16905 1
+ 64 2949
+ 11898 3182
= 16908 11915
refl 16907
law 16910
subst 16909 2949 2836 11737 16911
= 16905 11741
refl 16904
law 16914
subst 16913 59 64 13281 16915
subst 16906 16907 16880 16912 16916
spec 16802 1 16808
subst 16903 16904 16880 16917 16918
= 16693 64
refl 16874
law 16921
subst 16920 532 16711 16820 16922
subst 16900 16901 16880 16919 16923
refl 16875
law 16925
subst 16899 16874 16880 16924 16926
subst 16879 16881 16828 16898 16927
refl 16876
law 16929
subst 16878 16875 16828 16928 16930
+ 1 16694
= 16695 16932
+ 1160 16875
refl 16934
law 16935
subst 16933 1160 854 16759 16936
subst 16703 16876 16829 16931 16937
subst 16703 16829 16706 16873 16938
subst 16703 16706 16707 16826 16939
subst 16697 113 17 16702 16940
subst 16687 532 127 16692 16941
mp 16683 16684 16942
intro 16943
mp 16680 1670 16944
intro 16945
gen 16946
mp 116 1670 16947
intro 16948
dne 16949
mp 16675 1670 16950
intro 16951
gen 16952
mp 131 1670 16953
intro 16954
dne 16955
intro 16956
intro 16957
gen 16958
gen 16959
gen 16960
gen 16961
mp 158 16670 16962
intro 16963
+ 6391 1
= 16965 133
imp 16966 89
all 16967
imp 16968 89
+ 1163 1
= 16970 6391
imp 16971 89
all 16972
imp 16973 89
+ 6391 8
= 16975 133
spec 16972 8 1670
+ 1163 18
= 16978 2961
+ 11064 1
= 16978 16980
= 16978 1
+ 5 6430
+ 1 16983
+ 532 113
+ 11064 6457
= 1 16986
= 16986 1
+ 16711 2961
+ 16713 16635
= 16990 1
+ 1 6430
+ 5 16992
spec 32 6430 11524
+ 252 2961
+ 5 16995
+ 569 16635
+ 17 16997
= 16998 25
= 16997 1
+ 1 6391
+ 5 1163
= 17002 8
spec 11370 112 11371
refl 17001
law 17005
subst 17003 6391 6430 17004 17006
+ 576 8
+ 5 3190
= 17008 17009
all 17010
spec 34 252 1670
spec 17011 1 17012
spec 6417 112 17013
subst 17000 17001 16992 17007 17014
refl 16996
law 17016
subst 16999 16995 16992 17015 17017
+ 16713 1
+ 17 2462
= 17019 17020
spec 11176 252 11177
spec 17021 2961 17022
subst 16991 16996 16993 17018 17023
subst 16991 16993 16984 16994 17024
+ 16711 113
+ 16713 6457
= 17027 17019
refl 17026
law 17029
subst 17028 113 2961 16281 17030
+ 1 6457
= 16986 17032
refl 16985
law 17034
subst 17033 532 16711 16820 17035
subst 16988 17026 16989 17031 17036
subst 16988 16989 16984 17025 17037
subst 16987 16985 16984 17038 17035
+ 6430 13
+ 127 569
+ 17041 11227
= 17042 1
+ 1 16711
+ 112 17044
+ 5 16713
+ 127 17046
= 17047 1
+ 112 16711
+ 1 17049
+ 127 16713
+ 5 17051
= 17052 8
+ 127 25
= 17054 16621
spec 11664 5 11665
spec 17055 252 17056
refl 17050
law 17058
subst 17053 17049 16983 17057 17059
spec 6440 16711 11672
subst 17048 17050 16984 17060 17061
+ 252 13
+ 112 17063
+ 569 11227
+ 127 17065
= 17066 128
= 17065 1
+ 1 532
+ 5 11064
= 17070 8
refl 17069
law 17072
subst 17071 532 16711 16820 17073
spec 6417 5 17013
subst 17068 17069 17044 17074 17075
refl 17064
law 17077
subst 17067 17063 17044 17076 17078
+ 17041 1
+ 127 2462
= 17080 17081
+ 532 1
= 17083 11661
all 17084
spec 23 112 1670
spec 17085 252 17086
spec 17082 13 17087
subst 17043 17064 17045 17079 17088
subst 17043 17045 16984 17062 17089
+ 6430 8
+ 17041 18
= 17092 17080
refl 17091
law 17094
subst 17093 8 13 11466 17095
+ 1 18
= 16978 17097
refl 16975
law 17099
subst 17098 6391 6430 17004 17100
subst 16982 17091 17040 17096 17101
subst 16982 17040 16984 17090 17102
subst 16982 16984 16985 17039 17103
subst 16981 113 17 16702 17104
subst 16979 532 127 16692 17105
mp 16976 16977 17106
intro 17107
mp 16974 1670 17108
intro 17109
gen 17110
mp 116 1670 17111
intro 17112
dne 17113
mp 16969 1670 17114
intro 17115
gen 17116
mp 131 1670 17117
intro 17118
dne 17119
intro 17120
intro 17121
gen 17122
gen 17123
gen 17124
gen 17125
mp 145 16964 17126
intro 17127
= 6438 17
spec 3848 8 1670
+ 252 18
= 17131 1
= 17131 13
= 1 8749
subst 17134 6457 112 1670 8875
subst 1407 112 6457 17135 2209
+ 1 16635
+ 8749 5
= 1 17138
= 17138 1
+ 9039 5
= 17141 1
+ 5 2910
spec 32 127 11524
+ 17 532
= 17145 25
spec 6406 1 6407
refl 6439
law 17148
subst 17146 128 2910 17147 17149
+ 9039 1
+ 17 1277
= 17151 17152
spec 11176 127 11177
spec 17153 1 17154
subst 17142 6439 17143 17150 17155
subst 17142 17143 17137 17144 17156
= 17138 13
spec 6406 5 6407
refl 6458
law 17160
subst 17158 6457 16635 17159 17161
subst 17140 16644 17137 17157 17162
subst 17139 6458 17137 17163 17161
+ 127 13
+ 252 11227
= 17166 1
+ 5 8749
= 17168 8
refl 17032
law 17170
subst 17169 6457 16635 17159 17171
spec 6418 1 6419
spec 11663 5 17173
subst 17167 17032 17137 17172 17174
= 17131 1277
refl 6438
law 17177
subst 17176 8 13 11466 17178
subst 17132 17165 17137 17175 17179
subst 17132 17137 6458 17164 17180
subst 17133 6457 112 17136 17181
subst 17132 113 17 16702 17182
mp 17129 17130 17183
intro 17184
mp 3850 1670 17185
intro 17186
gen 17187
mp 116 1670 17188
intro 17189
dne 17190
mp 2552 1670 17191
intro 17192
gen 17193
mp 116 1670 17194
intro 17195
dne 17196
intro 17197
intro 17198
gen 17199
gen 17200
gen 17201
mp 126 17128 17202
intro 17203
= 3660 1
spec 106 0 1670
= 2968 1
subst 17207 5 1 1670 3664
mp 17205 17206 17208
intro 17209
intro 17210
gen 17211
gen 17212
mp 111 17204 17213
intro 17214
= 13809 193
spec 100 51 1670
= 1 6
subst 17218 193 289 13828 16433
subst 13813 289 193 17219 13811
mp 17216 17217 17220
intro 17221
gen 17222
mp 103 17215 17223
intro 17224
spec 95 1 1670
spec 3 1 1670
mp 3 17226 17227
intro 17228
gen 17229
mp 98 17225 17230
intro 17231
= 13814 1
spec 90 0 1670
mp 17233 17234 13818
intro 17235
gen 17236
mp 93 17232 17237
intro 17238
* 69 193
* 5 193
* 17 17241
= 17240 17242
imp 84 17243
all 17244
* 59 0
* 1 0
* 5 17247
= 17246 17248
ind 84
* 69 0
= 17251 1
= 2702 70
= 1 2740
mul0 1
law 17255
refl 17247
law 17257
subst 17254 17247 0 17256 17258
refl 2740
law 17260
subst 17253 0 17247 17259 17261
= 1 2702
subst 17263 2740 0 2750 17261
subst 3217 2740 17248 17262 17264
mul0 59
law 17266
subst 17252 0 17248 17265 17267
mp 17249 17250 17268
* 406 6
= 17270 1
+ 82 69
* 406 5
+ 17273 406
= 17274 1
+ 83 69
+ 14481 406
= 17277 1
+ 59 5
* 17 17279
+ 69 17
* 112 17281
= 17282 311
* 17 6
= 1 17284
mulS 5 1
law 17286
refl 17241
law 17288
subst 17285 17241 17279 17287 17289
refl 17280
law 17291
subst 17283 17279 17241 17290 17292
= 1 17282
+ 69 1
* 112 17295
+ 14481 311
= 17296 17297
spec 12089 59 12090
spec 17298 5 17299
subst 17294 17280 17276 17300 17292
subst 17278 17280 17242 17293 17301
= 17274 13586
refl 17272
law 17304
subst 17303 82 83 1670 17305
subst 17275 17276 17242 17302 17306
mulS 69 1
law 17308
subst 17271 17272 17242 17307 17309
intro 17310
gen 17311
mp 17245 17269 17312
gen 17313
gen 17314
mp 87 17239 17315
intro 17316
+ 112 17
* 17318 5
= 17319 1
* 1 18
* 5 17318
= 17322 1
+ 7563 64
+ 11875 11898
= 17325 1
+ 70 64
+ 148 11898
= 17328 7445
spec 66 1 1670
spec 65 5 17330
refl 17327
law 17332
subst 17329 64 59 17331 17333
+ 1 11898
= 17325 17335
spec 65 17 17330
refl 17324
law 17338
subst 17336 7563 70 17337 17339
subst 17326 17327 77 17334 17340
* 5 113
+ 11875 59
= 17342 17343
spec 73 17 3316
spec 17344 5 17345
subst 17323 17324 77 17341 17346
* 17318 1
* 1 17318
= 17348 17349
spec 66 18 1670
spec 17350 1 17351
subst 17320 17321 77 17347 17352
gen 17353
gen 17354
gen 17355
mp 81 17317 17356
intro 17357
* 17 16456
* 17 193
+ 69 17360
= 17359 17361
imp 72 17362
all 17363
* 5 13814
+ 59 2740
= 17365 17366
ind 72
* 17 3660
= 17369 1
= 69 1
+ 59 0
+ 69 0
= 17373 17295
refl 17372
law 17375
subst 17374 0 2740 17264 17376
= 1 17373
add0 59
law 17379
subst 17378 17372 59 17380 17376
subst 17371 17372 17366 17377 17381
= 17369 70
refl 17365
law 17384
subst 17383 13814 1 13818 17385
subst 17370 59 17366 17382 17386
mp 17367 17368 17387
* 112 16470
= 17389 1
* 17 9
s 18
* 112 17392
= 17393 1
+ 68 17
* 112 18
+ 17396 112
= 17397 1
+ 71 17
+ 406 148
+ 17400 112
= 17401 1
+ 70 17
+ 69 17403
+ 148 112
+ 406 17405
= 17406 1516
* 112 6
= 1 17408
mulS 17 1
law 17410
refl 17360
law 17412
subst 17409 17360 17403 17411 17413
refl 17404
law 17415
subst 17407 17403 17360 17414 17416
+ 17400 1
+ 406 7445
= 17418 17419
+ 2345 5
+ 17421 1
+ 2345 8
= 17422 17423
all 17424
spec 23 69 1670
spec 17425 70 17426
spec 17420 17 17427
subst 17402 17404 17361 17417 17428
= 17397 2961
refl 17395
law 17431
subst 17430 68 71 1670 17432
subst 17398 17399 17361 17429 17433
mulS 17 8
law 17435
subst 17394 17395 17361 17434 17436
= 17389 311
addS 5 1
law 17439
refl 17359
law 17441
subst 17438 16456 9 17440 17442
subst 17390 17391 17361 17437 17443
intro 17444
gen 17445
mp 17364 17388 17446
gen 17447
gen 17448
mp 75 17358 17449
intro 17450
= 17241 15341
imp 65 17452
all 17453
= 17247 48
ind 65
= 2740 1
* 0 5
= 1 17458
spec 49 1 1670
refl 48
law 17461
subst 17459 48 0 17460 17462
subst 17457 0 48 17463 17256
mp 17455 17456 17464
= 17284 1
= 17281 1
+ 64 5
* 6 17
= 1 17469
spec 62 1 1670
spec 61 5 17471
refl 15341
law 17473
subst 17470 15341 17468 17472 17474
= 17281 42
refl 17279
law 17477
subst 17476 59 64 1670 17478
subst 17467 17468 15341 17475 17479
subst 17466 17279 15341 17480 17287
intro 17481
gen 17482
mp 17454 17465 17483
gen 17484
mp 67 17451 17485
intro 17486
* 6 193
+ 17241 193
= 17488 17489
imp 61 17490
all 17491
+ 17247 0
= 15464 17493
ind 61
= 15468 1
+ 2740 0
= 1 17497
add0 17247
law 17499
refl 17493
law 17501
subst 17498 17493 17247 17500 17502
subst 3217 17247 17493 17503 17259
subst 17496 0 17493 17504 15472
mp 17494 17495 17505
* 168 6
= 17507 1
+ 14037 168
= 17509 1
+ 60 6
+ 69 5
+ 17512 168
= 17513 1
+ 60 5
s 17515
+ 17512 17
s 17517
= 17518 1
+ 17279 1
s 17520
+ 17281 5
s 17522
= 17523 1
+ 17279 193
+ 17281 6
= 17526 16458
refl 17525
law 17528
subst 17527 17279 17241 17290 17529
= 1 17526
addS 17279 1
law 17532
subst 17531 17525 17521 17533 17529
subst 17524 17525 17489 17530 17534
= 17518 193
+ 17512 1
+ 17295 5
= 17537 17538
+ 502 1
+ 1516 5
= 17540 17541
all 17542
spec 29 59 1670
spec 17543 1 17544
spec 17539 5 17545
refl 17516
law 17547
subst 17536 17515 17520 17546 17548
subst 17519 17521 17489 17535 17549
addS 60 5
law 17551
subst 17514 17516 17489 17550 17552
= 17509 16462
subst 17554 58 60 1670 15592
subst 17510 17511 17489 17553 17555
mulS 6 1
law 17557
subst 17508 15590 17489 17556 17558
intro 17559
gen 17560
mp 17492 17506 17561
gen 17562
mp 63 17487 17563
intro 17564
* 51 193
= 17566 193
imp 56 17567
all 17568
* 51 0
= 17570 0
ind 56
mul0 51
law 17573
mp 17571 17572 17574
* 51 6
= 17576 1
+ 55 51
+ 218 51
= 17579 1
+ 55 0
s 17581
+ 218 0
s 17583
= 17584 1
s 55
= 219 193
refl 17586
law 17588
subst 17587 55 1 1670 17589
= 17584 193
add0 55
law 17592
refl 17582
law 17594
subst 17591 17581 55 17593 17595
subst 17585 17586 193 17590 17596
addS 55 0
law 17598
subst 17580 17582 193 17597 17599
mulS 51 1
law 17601
subst 17577 17578 193 17600 17602
intro 17603
gen 17604
mp 17569 17575 17605
mp 57 17565 17606
intro 17607
= 3297 1
+ 17247 1
+ 2740 5
= 17611 1
= 17611 13
refl 17610
law 17614
subst 17613 17247 0 17256 17615
subst 17612 2 1 17227 17616
mulS 1 0
law 17618
subst 17609 17610 1 17617 17619
gen 17620
mp 54 17608 17621
intro 17622
* 0 193
= 17624 0
imp 49 17625
all 17626
* 0 0
= 17628 0
ind 49
mul0 0
law 17631
mp 17629 17630 17632
= 3640 1
+ 48 0
+ 17458 0
= 17636 1
add0 48
law 17638
subst 17637 48 0 1670 17639
mulS 0 1
law 17641
subst 17634 17635 0 17640 17642
intro 17643
gen 17644
mp 17627 17633 17645
mp 50 17623 17646
intro 17647
= 113 25
imp 17649 6771
= 128 8
= 127 5
imp 17651 17652
all 17653
spec 40 17 1670
spec 17654 5 17655
spec 17650 1 17656
= 135 1
= 16518 1
spec 14 5 13810
subst 17659 13 8 17660 1670
subst 17658 42 8 17661 16554
mp 36 17657 17662
intro 17663
gen 17664
gen 17665
gen 17666
mp 47 17648 17667
intro 17668
+ 17 193
= 17670 16456
imp 17671 37
imp 38 17672
all 17673
= 3660 13814
imp 17675 104
ind 38
subst 17207 13814 1 13818 1670
subst 2584 3660 1 17678 16475
intro 17679
mp 17676 17677 17680
= 16513 9
inj 25 8
law 17683
+ 112 6
= 17685 1
subst 17686 16456 9 17440 1670
= 1 17685
addS 17 1
law 17689
refl 17670
law 17691
subst 17688 17670 16513 17690 17692
subst 16516 17670 9 17687 17693
mp 17682 17684 17694
mp 36 1670 17695
intro 17696
intro 17697
gen 17698
mp 17674 17681 17699
gen 17700
gen 17701
mp 41 17669 17702
intro 17703
+ 112 18
= 17705 1
+ 17318 5
= 17707 1
+ 11227 1
+ 17 112
+ 17710 1
= 17711 11942
spec 11176 17 11177
spec 17712 1 17713
= 17707 13
spec 2962 5 2963
refl 19
law 17717
subst 17715 18 11227 17716 17718
subst 17708 17709 31 17714 17719
= 1 17707
+ 17318 1
= 17722 11941
spec 6460 5 6461
spec 17723 1 17724
subst 17721 19 20 17725 17718
subst 17706 19 31 17720 17726
gen 17727
gen 17728
gen 17729
mp 35 17704 17730
intro 17731
+ 17 13
+ 135 17
= 1 17734
spec 6460 1 6461
spec 11175 5 17736
refl 26
law 17738
subst 17735 26 17733 17737 17739
= 17705 113
refl 20
law 17742
subst 17741 8 13 11466 17743
subst 17706 17733 26 17740 17744
subst 17708 20 26 17745 17725
gen 17746
gen 17747
gen 17748
mp 30 17732 17749
intro 17750
+ 18 193
+ 17 16456
= 17752 17753
imp 21 17754
all 17755
+ 8 0
+ 5 13814
= 17757 17758
ind 21
+ 18 0
= 17761 1
= 18 25
= 1 3660
refl 13814
law 17765
subst 17764 13814 1 13818 17766
refl 8
law 17768
subst 17763 1 13814 17767 17769
add0 8
law 17771
subst 17762 8 17758 17770 17772
mp 17759 17760 17773
+ 17318 6
= 17775 1
s 19
s 17707
= 17778 1
s 20
s 17705
= 17781 1
+ 17 9
+ 112 17392
= 17784 113
= 1 16470
subst 17786 16456 9 17440 16486
refl 17783
law 17788
subst 17785 9 16456 17787 17789
= 1 17784
addS 17 8
law 17792
subst 17791 17783 17780 17793 17789
subst 17782 17783 17753 17790 17794
= 17778 193
refl 17777
law 17797
subst 17796 19 20 1670 17798
subst 17779 17780 17753 17795 17799
addS 18 1
law 17801
subst 17776 17777 17753 17800 17802
intro 17803
gen 17804
mp 17756 17774 17805
gen 17806
gen 17807
mp 24 17751 17808
intro 17809
= 16456 13776
imp 14 17811
all 17812
= 13814 2
ind 14
+ 0 5
= 1 17816
refl 2
law 17818
subst 17817 2 1 17227 17819
subst 17205 1 2 17820 13818
mp 17814 17815 17821
= 17392 1
s 13
= 1 13779
spec 11 1 1670
spec 10 5 17826
subst 17825 13776 17824 17827 13830
= 17392 193
refl 9
law 17830
subst 17829 8 13 1670 17831
subst 17823 17824 13776 17828 17832
subst 16471 9 13776 17833 17440
intro 17834
gen 17835
mp 17813 17822 17836
gen 17837
mp 16 17810 17838
intro 17839
+ 6 193
s 16456
= 17841 17842
imp 10 17843
all 17844
+ 193 0
= 17846 13815
ind 10
+ 6 0
= 17849 1
subst 16410 1 13814 17767 16433
add0 193
law 17852
subst 17850 193 13815 17851 17853
mp 17847 17848 17854
+ 168 6
= 17856 1
s 7
s 13782
= 17859 1
s 9
s 17392
= 17862 193
refl 17861
law 17864
subst 17863 9 16456 17787 17865
= 17859 193
refl 17858
law 17868
subst 17867 7 9 1670 17869
subst 17860 17861 17842 17866 17870
addS 6 1
law 17872
subst 17857 17858 17842 17871 17873
intro 17874
gen 17875
mp 17845 17855 17876
gen 17877
mp 12 17840 17878
intro 17879
+ 0 193
= 17881 193
imp 3 17882
all 17883
+ 0 0
= 17885 0
ind 3
add0 0
law 17888
mp 17886 17887 17889
+ 0 6
= 17891 1
s 2
s 17816
= 17894 193
refl 17893
law 17896
subst 17895 2 1 1670 17897
addS 0 1
law 17899
subst 17892 17893 193 17898 17900
intro 17901
gen 17902
mp 17884 17890 17903
mp 4 17880 17904"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = n3))) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = n3))) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∃ n1 : Nat, ((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (∃ n3 : Nat, ((n1 + n3) = n2)))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n0 = n3))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))))))))))) ∧ ((∃ n1 : Nat, ((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (∃ n3 : Nat, ((n1 + n3) = n2)))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n0 = n3))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))))))))) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))) :=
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
