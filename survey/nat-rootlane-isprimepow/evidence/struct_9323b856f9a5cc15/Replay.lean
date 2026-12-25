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
= 57 81
imp 153 5
all 154
imp 155 5
v n7
* 0 157
s 158
+ 159 1
= 160 87
imp 161 5
all 162
imp 163 5
+ 92 158
= 71 165
imp 166 5
all 167
imp 168 5
imp 169 5
imp 164 170
imp 171 5
imp 80 172
imp 156 173
all 174
all 175
+ 107 1
s 71
* 178 0
s 179
= 177 180
imp 181 5
all 182
imp 183 5
* 1 180
+ 185 9
= 3 186
imp 187 5
all 188
imp 189 5
imp 190 5
imp 184 191
imp 192 5
imp 193 5
imp 176 194
imp 195 5
imp 196 5
imp 55 197
imp 198 5
imp 199 5
all 200
imp 201 5
imp 202 5
all 203
imp 204 5
= 1 9
imp 205 206
all 207
imp 208 5
imp 40 209
imp 210 5
imp 211 5
imp 35 212
imp 213 5
imp 214 5
imp 13 215
imp 216 5
imp 217 5
all 218
imp 219 5
imp 220 5
imp 8 221
imp 222 5
imp 223 5
all 224
imp 225 5
imp 152 226
imp 226 152
imp 228 5
imp 227 229
imp 230 5
all 231"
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
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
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
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
* 5 225
s 590
+ 591 1
= 592 368
imp 593 89
all 594
imp 595 89
+ 373 590
= 127 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
imp 292 604
imp 361 605
all 606
all 607
imp 357 89
imp 608 609
imp 610 89
imp 611 89
imp 357 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
all 620
= 415 17
imp 622 89
all 623
imp 624 89
= 415 5
imp 626 89
all 627
imp 628 89
= 415 69
imp 630 89
all 631
imp 632 89
imp 629 633
imp 625 634
all 635
all 636
* 112 1
= 638 17
imp 639 89
all 640
imp 641 89
= 638 69
imp 643 89
all 644
imp 645 89
imp 642 646
all 647
all 648
all 649
imp 173 108
all 651
all 652
= 25 69
imp 654 89
all 655
imp 656 89
imp 629 657
all 658
all 659
= 8 112
imp 661 89
all 662
imp 663 89
= 59 17
imp 665 89
all 666
imp 667 89
imp 664 668
imp 629 669
all 670
imp 121 89
imp 671 672
imp 673 89
imp 674 89
imp 629 675
imp 676 89
imp 677 89
all 678
imp 679 89
all 680
all 681
imp 629 197
all 683
* 5 5
* 5 685
s 686
= 58 687
imp 688 89
all 689
imp 690 89
imp 629 691
all 692
* 112 17
* 694 59
* 148 70
= 695 696
all 697
all 698
all 699
all 700
= 415 127
imp 702 89
all 703
imp 704 89
= 8 127
imp 706 89
all 707
imp 708 89
= 59 225
imp 710 89
all 711
imp 712 89
imp 709 713
imp 629 714
all 715
= 25 112
imp 717 89
all 718
imp 719 89
* 168 225
s 721
* 722 5
* 246 225
s 724
* 725 1
s 726
= 723 727
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 219 734
imp 720 735
imp 716 736
imp 705 737
all 738
all 739
all 740
all 741
s 70
* 5 743
+ 744 1
* 17 745
s 746
s 69
* 748 743
= 747 749
all 750
all 751
all 752
= 59 112
imp 754 89
all 755
imp 756 89
imp 204 757
imp 629 758
all 759
= 7 112
imp 761 89
all 762
imp 763 89
* 6 127
s 765
* 766 1
* 308 17
s 768
= 767 769
imp 770 89
all 771
imp 772 89
imp 764 773
all 774
imp 775 89
all 776
imp 777 89
imp 760 778
imp 625 779
all 780
all 781
s 251
+ 694 5
* 783 784
+ 17 785
* 1 784
+ 787 17
* 788 246
+ 789 5
= 786 790
all 791
all 792
all 793
all 794
* 308 1
= 796 5
imp 797 89
all 798
imp 799 89
+ 225 5
= 801 314
imp 802 89
all 803
imp 804 89
imp 805 89
imp 312 806
imp 807 89
imp 800 808
imp 321 809
all 810
all 811
all 812
all 813
all 814
= 415 112
imp 816 89
all 817
imp 818 89
= 59 127
imp 820 89
all 821
imp 822 89
imp 664 823
imp 629 824
all 825
= 5 314
imp 827 89
all 828
imp 829 89
imp 830 89
imp 312 831
imp 832 89
= 169 225
imp 834 89
all 835
imp 836 89
* 168 362
s 838
= 7 839
imp 840 89
all 841
imp 842 89
* 1 839
+ 844 5
= 449 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
= 112 845
imp 853 89
all 854
imp 855 89
imp 856 89
imp 843 857
imp 858 89
imp 852 859
imp 837 860
all 861
all 862
imp 863 89
imp 833 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 664 869
imp 826 870
imp 819 871
all 872
all 873
all 874
all 875
imp 292 709
all 877
all 878
all 879
all 880
= 128 5
imp 882 89
all 883
imp 884 89
* 168 127
s 886
= 7 887
imp 888 89
all 889
imp 890 89
* 1 887
+ 892 5
= 112 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 891 898
imp 899 89
imp 852 900
imp 837 901
all 902
all 903
imp 904 89
all 905
imp 906 89
imp 885 907
imp 671 908
imp 629 909
all 910
all 911
all 912
all 913
s 231
= 386 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
= 169 362
imp 929 89
all 930
imp 931 89
* 168 449
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 501 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 292
imp 932 948
all 949
all 950
imp 951 89
imp 928 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
all 960
all 961
all 962
all 963
* 168 501
s 965
= 7 966
imp 967 89
all 968
imp 969 89
v n9
* 1 966
+ 972 5
= 971 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 970 978
imp 979 89
imp 980 852
imp 837 981
all 982
all 983
= 169 112
imp 985 89
all 986
imp 987 89
= 225 893
imp 989 89
all 990
imp 991 89
imp 992 89
imp 891 993
imp 994 89
imp 995 852
imp 988 996
imp 984 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
imp 932 465
all 1006
all 1007
imp 928 89
imp 1008 1009
imp 1010 89
imp 1011 89
imp 357 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
* 112 225
s 1021
+ 1022 1
= 1023 471
imp 1024 89
all 1025
imp 1026 89
+ 476 1021
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1027 1033
imp 1034 89
imp 1035 89
imp 468 1036
imp 1037 89
imp 1038 89
imp 357 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1020 1047
all 1048
all 1049
all 1050
imp 1020 89
all 1052
imp 1053 89
all 1054
all 1055
= 169 51
imp 1057 89
all 1058
imp 1059 89
imp 1060 605
all 1061
all 1062
* 341 5
s 1064
= 386 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 112
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
imp 1078 89
imp 1063 1079
imp 1080 89
imp 1081 89
imp 357 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
all 1090
imp 411 89
+ 694 1
= 1093 5
imp 1094 89
all 1095
imp 1096 89
imp 1020 1097
all 1098
all 1099
imp 1092 1100
all 1101
= 342 112
imp 1103 89
all 1104
imp 1105 89
= 1 112
imp 1092 1107
imp 823 1108
all 1109
imp 1110 89
imp 1106 1111
imp 1112 89
= 342 17
imp 1114 89
all 1115
imp 1116 89
= 1 17
imp 1092 1118
imp 757 1119
all 1120
imp 1121 89
imp 1117 1122
imp 1123 89
imp 837 382
all 1125
all 1126
+ 226 1
* 246 5
s 1129
= 1128 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 225
= 17 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1143 89
imp 1127 1144
imp 1145 89
imp 1146 89
imp 357 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 629 1156
imp 1157 89
imp 1158 89
imp 1124 1159
imp 1160 89
imp 1161 89
imp 664 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 204 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1020 1173
imp 625 1174
imp 1113 1175
all 1176
all 1177
all 1178
imp 1020 1107
all 1180
imp 1181 89
imp 629 1182
imp 1183 89
imp 1184 89
imp 1124 1185
imp 1186 89
imp 1187 89
imp 664 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 204 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 1173
imp 1173 1199
hyp
= 1 127
imp 1020 1203
all 1204
imp 1205 89
imp 629 1206
imp 1207 89
imp 1208 89
imp 1124 1209
imp 1210 89
imp 1211 89
imp 709 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 664 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
= 8 225
imp 1224 89
all 1225
imp 1226 89
= 1 225
imp 1020 1228
all 1229
imp 1230 89
imp 629 1231
imp 1232 89
imp 1233 89
imp 1124 1234
imp 1235 89
imp 1236 89
imp 1227 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 709 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 932 517
all 1249
all 1250
imp 1251 1009
imp 1252 89
imp 1253 89
imp 357 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 1203
all 1263
imp 1264 89
imp 629 1265
imp 1266 89
imp 1267 89
imp 1113 1268
imp 1269 89
imp 1270 89
imp 709 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 720 1277
imp 1278 89
spec 1246 5 1202
mp 720 1202 1202
spec 1274 1 1202
mp 664 1202 1202
mp 1124 1202 1202
mp 629 1202 1202
+ 444 1
= 1286 915
imp 1287 89
all 1288
imp 1289 89
+ 920 362
= 17 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1290 1296
imp 1297 89
imp 1298 89
imp 1008 1299
imp 1300 89
imp 1301 89
imp 357 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
= 169 501
imp 1311 89
all 1312
imp 1313 89
* 5 971
s 1315
+ 1316 1
= 1317 368
imp 1318 89
all 1319
imp 1320 89
+ 373 1315
= 127 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 292 1329
imp 1314 1330
all 1331
all 1332
* 444 5
s 1334
= 224 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 127
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 1348 89
imp 1333 1349
imp 1350 89
imp 1351 89
imp 357 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
= 386 1335
imp 1361 89
all 1362
imp 1363 89
+ 1340 112
= 17 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 1372 89
imp 1333 1373
imp 1374 89
imp 1375 89
imp 357 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 104
imp 1360 1385
all 1386
v n10
* 5 1388
s 1389
+ 1390 1
= 1391 368
imp 1392 89
all 1393
imp 1394 89
+ 373 1389
= 127 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 292 1403
imp 500 1404
all 1405
all 1406
imp 1407 572
imp 1408 89
imp 1409 89
imp 357 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1407 536
imp 1419 89
imp 1420 89
imp 357 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 104
imp 1418 1430
all 1431
all 1432
spec 588 17 1202
spec 1433 5 1434
spec 1387 1 1435
spec 585 112 1436
mp 1020 1437 1202
mp 1310 1438 1202
intro 1439
gen 1440
mp 1181 1285 1441
intro 1442
mp 1184 1284 1443
intro 1444
mp 1187 1283 1445
intro 1446
mp 1190 1282 1447
intro 1448
mp 1276 1281 1449
intro 1450
mp 1279 1280 1451
intro 1452
intro 1453
mp 1155 1202 1202
intro 1455
intro 1456
mp 1157 1202 1457
intro 1458
dne 1459
mp 1155 1454 1460
intro 1461
intro 1285
intro 1463
mp 1157 1202 1464
intro 1465
dne 1466
mp 629 1462 1467
intro 1468
mp 1158 1202 1202
intro 1470
intro 1471
mp 1160 1202 1472
intro 1473
dne 1474
mp 1158 1469 1475
intro 1476
intro 1284
intro 1478
mp 1160 1202 1479
intro 1480
dne 1481
mp 1124 1477 1482
intro 1483
mp 1161 1202 1202
intro 1485
intro 1486
mp 1163 1202 1487
intro 1488
dne 1489
mp 1161 1484 1490
intro 1491
intro 1283
intro 1493
mp 1163 1202 1494
intro 1495
dne 1496
mp 664 1492 1497
intro 1498
mp 1164 1499 1202
mp 1248 1202 1500
intro 1501
gen 1502
mp 1166 1202 1503
intro 1504
dne 1505
intro 1506
mp 1167 1202 1202
intro 1508
intro 1509
mp 1169 1202 1510
intro 1511
dne 1512
mp 1167 1507 1513
intro 1514
mp 204 1202 1202
intro 1516
intro 1517
mp 1169 1202 1518
intro 1519
dne 1520
mp 204 1515 1521
intro 1522
mp 1170 1523 1202
mp 1223 1202 1524
intro 1525
gen 1526
mp 1172 1202 1527
intro 1528
dne 1529
intro 1530
mp 1201 1202 1531
= 1286 1130
imp 1533 89
all 1534
imp 1535 89
+ 1135 362
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1536 1542
imp 1543 89
imp 1544 89
imp 1127 1545
imp 1546 89
imp 1547 89
imp 357 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 629 1557
imp 1558 89
imp 1559 89
imp 1124 1560
imp 1561 89
imp 1562 89
imp 709 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 664 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
s 449
+ 1575 1
= 1576 1130
imp 1577 89
all 1578
imp 1579 89
+ 1135 449
= 17 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1580 1586
imp 1587 89
imp 1588 89
imp 1127 1589
imp 1590 89
imp 1591 89
imp 357 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 629 1601
imp 1602 89
imp 1603 89
imp 1124 1604
imp 1605 89
imp 1606 89
imp 1227 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 709 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1262 89
all 1619
imp 1620 89
spec 1055 5 1202
spec 1621 1 1622
= 8 362
imp 1624 89
all 1625
imp 1626 89
s 501
+ 1628 1
= 1629 1130
imp 1630 89
all 1631
imp 1632 89
+ 1135 501
= 17 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 1641 89
imp 1127 1642
imp 1643 89
imp 1644 89
imp 357 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 629 1654
imp 1655 89
imp 1656 89
imp 1124 1657
imp 1658 89
imp 1659 89
imp 1627 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1227 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
= 342 127
imp 1672 89
all 1673
imp 1674 89
imp 1092 1203
imp 713 1676
all 1677
imp 1678 89
imp 1675 1679
imp 1680 89
imp 547 1173
imp 819 1682
imp 1681 1683
= 342 225
imp 1685 89
all 1686
imp 1687 89
= 59 362
imp 1689 89
all 1690
imp 1691 89
imp 1092 1228
imp 1692 1693
all 1694
imp 1695 89
imp 1688 1696
imp 1697 89
imp 932 1330
all 1699
all 1700
imp 1701 1009
imp 1702 89
imp 1703 89
imp 357 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 1173
imp 625 1713
imp 1698 1714
all 1715
spec 1178 17 1202
spec 1716 5 1717
spec 1684 112 1718
mp 1113 1719 1202
mp 625 1720 1202
mp 1310 1721 1202
intro 1722
imp 547 1203
spec 1724 1 1202
mp 1020 1725 1202
subst 547 1 112 1726 1202
mp 1310 1723 1727
mp 1671 1202 1728
intro 1729
gen 1730
mp 1053 1623 1731
intro 1732
dne 1733
intro 1734
mp 1181 1202 1202
intro 1736
intro 1737
mp 1183 1202 1738
intro 1739
dne 1740
mp 1181 1735 1741
intro 1742
mp 1183 1202 1464
intro 1744
dne 1745
mp 629 1743 1746
intro 1747
mp 1184 1202 1202
intro 1749
intro 1750
mp 1186 1202 1751
intro 1752
dne 1753
mp 1184 1748 1754
intro 1755
mp 1186 1202 1479
intro 1757
dne 1758
mp 1124 1756 1759
intro 1760
mp 1187 1202 1202
intro 1762
intro 1763
mp 1189 1202 1764
intro 1765
dne 1766
mp 1187 1761 1767
intro 1768
mp 1189 1202 1494
intro 1770
dne 1771
mp 664 1769 1772
intro 1773
mp 1190 1774 1202
mp 1618 1202 1775
intro 1776
gen 1777
mp 1192 1202 1778
intro 1779
dne 1780
intro 1781
mp 1193 1202 1202
intro 1783
intro 1784
mp 1195 1202 1785
intro 1786
dne 1787
mp 1193 1782 1788
intro 1789
mp 1195 1202 1518
intro 1791
dne 1792
mp 204 1790 1793
intro 1794
mp 1196 1795 1202
mp 1574 1202 1796
intro 1797
gen 1798
mp 1198 1202 1799
intro 1800
dne 1801
intro 1802
mp 1200 1532 1803
intro 1804
gen 1805
intro 1806
imp 837 517
all 1808
all 1809
= 224 1130
imp 1811 89
all 1812
imp 1813 89
+ 1135 127
= 17 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 89
imp 1810 1823
imp 1824 89
imp 1825 89
imp 357 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 629 1835
imp 1836 89
imp 1837 89
imp 1681 1838
imp 1839 89
imp 1840 89
imp 204 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 121 1847
imp 1848 89
spec 1171 17 1202
= 113 694
imp 1851 89
all 1852
imp 1853 89
* 127 112
= 128 1855
imp 1856 89
all 1857
imp 1858 89
+ 1855 1
= 1860 5
imp 1861 89
all 1862
imp 1863 89
imp 1864 885
imp 1859 1865
+ 225 1
= 1867 17
imp 1868 89
all 1869
imp 1870 89
= 1867 5
imp 1872 89
all 1873
imp 1874 89
imp 108 1875
imp 1871 1876
all 1877
spec 125 17 1202
spec 1878 69 1879
spec 1866 1 1880
* 112 51
+ 1882 1
= 1883 694
imp 1884 89
all 1885
imp 1886 89
= 113 1882
imp 1888 89
all 1889
imp 1890 89
* 127 51
= 128 1892
imp 1893 89
all 1894
imp 1895 89
+ 1892 1
= 1897 5
imp 1898 89
all 1899
imp 1900 89
imp 1901 885
imp 1896 1902
* 17 51
spec 1878 1904 1879
spec 1903 69 1905
= 17 1904
= 112 1
imp 1908 885
spec 110 17 1202
spec 1909 1904 1910
= 1 1882
spec 53 17 1202
refl 1904
law 1914
subst 1912 1904 17 1913 1915
mp 1907 1911 1916
mp 1891 1906 1917
= 1093 694
imp 1919 89
all 1920
imp 1921 89
= 1897 1855
imp 1923 89
all 1924
imp 1925 89
imp 1864 1901
imp 1926 1927
* 225 51
+ 1929 1
= 1930 17
imp 1931 89
all 1932
imp 1933 89
= 1930 5
imp 1935 89
all 1936
imp 1937 89
imp 108 1938
imp 1934 1939
all 1940
spec 125 1904 1202
spec 1941 69 1942
spec 1928 69 1943
= 113 112
imp 1945 89
all 1946
imp 1947 89
= 128 127
imp 1949 89
all 1950
imp 1951 89
* 127 5
= 1897 1953
imp 1954 89
all 1955
imp 1956 89
imp 629 1957
imp 1952 1958
= 1867 225
imp 1960 89
all 1961
imp 1962 89
* 225 17
+ 1964 1
* 225 5
= 1965 1966
imp 1967 89
all 1968
imp 1969 89
imp 108 1970
imp 1963 1971
all 1972
+ 362 1
= 1974 112
imp 1975 89
all 1976
imp 1977 89
* 362 17
+ 1979 1
= 1980 148
imp 1981 89
all 1982
imp 1983 89
imp 108 1984
imp 1978 1985
all 1986
all 1987
spec 157 17 1202
spec 1988 17 1989
spec 1973 51 1990
spec 1959 5 1991
spec 92 17 1202
mp 1948 1992 1993
mp 625 1994 1202
mp 1887 1944 1995
= 69 69
= 694 1
imp 1998 1864
spec 110 69 1202
spec 1999 69 2000
refl 69
law 2002
mp 1997 2001 2003
mp 1922 1996 2004
mp 1887 1918 2005
mp 1854 1881 2006
imp 547 1864
= 1965 5
imp 2009 89
all 2010
imp 2011 89
imp 1712 2012
all 2013
= 17 51
imp 2015 89
spec 1101 17 1202
= 51 17
= 342 5
imp 2019 89
all 2020
imp 2021 89
= 51 1
imp 2023 89
imp 2022 2024
spec 189 51 1202
spec 2025 17 2026
mp 1106 1202 1202
intro 2028
intro 2029
mp 1112 1202 2030
intro 2031
dne 2032
mp 1106 2027 2033
refl 17
law 2035
subst 1107 17 51 1202 2036
mp 2018 2034 2037
intro 2038
mp 2016 2017 2039
spec 2014 5 2040
spec 2008 1 2041
mp 1020 2042 1202
mp 1097 2007 2043
mp 121 1202 2044
imp 625 1052
imp 2046 89
imp 2047 89
imp 1113 2048
imp 2049 89
imp 2050 89
imp 108 2051
imp 2052 89
spec 1844 5 1202
= 25 694
imp 2055 89
all 2056
imp 2057 89
= 113 1855
imp 2059 89
all 2060
imp 2061 89
imp 1864 121
imp 2062 2063
= 128 17
imp 2065 89
all 2066
imp 2067 89
imp 108 885
imp 2068 2069
all 2070
spec 125 5 1202
spec 2071 69 2072
spec 2064 1 2073
* 51 17
+ 2075 1
= 2076 694
imp 2077 89
all 2078
imp 2079 89
= 25 2075
imp 2081 89
all 2082
imp 2083 89
* 51 112
= 113 2085
imp 2086 89
all 2087
imp 2088 89
+ 2085 1
= 2090 5
imp 2091 89
all 2092
imp 2093 89
imp 2094 121
imp 2089 2095
spec 2071 343 2072
spec 2096 69 2097
= 5 343
= 17 1
imp 2100 121
spec 110 5 1202
spec 2101 343 2102
= 1 2075
spec 56 5 1202
refl 343
law 2106
subst 2104 343 5 2105 2107
mp 2099 2103 2108
mp 2084 2098 2109
= 2090 1855
imp 2111 89
all 2112
imp 2113 89
imp 1864 2094
imp 2114 2115
* 51 127
+ 2117 1
= 2118 17
imp 2119 89
all 2120
imp 2121 89
= 2118 5
imp 2123 89
all 2124
imp 2125 89
imp 108 2126
imp 2122 2127
all 2128
spec 125 343 1202
spec 2129 69 2130
spec 2116 69 2131
= 25 17
imp 2133 89
all 2134
imp 2135 89
= 2090 1953
imp 2137 89
all 2138
imp 2139 89
imp 121 2140
imp 705 2141
= 415 225
imp 2143 89
all 2144
imp 2145 89
= 2076 1966
imp 2147 89
all 2148
imp 2149 89
imp 108 2150
imp 2146 2151
all 2152
= 2076 148
imp 2154 89
all 2155
imp 2156 89
imp 108 2157
imp 819 2158
all 2159
all 2160
spec 157 51 1202
spec 2161 17 2162
spec 2153 5 2163
spec 2142 5 2164
= 415 341
imp 2166 89
all 2167
imp 2168 89
imp 2022 629
imp 2169 2170
imp 108 629
imp 625 2172
all 2173
spec 125 51 1202
spec 2174 341 2175
spec 2171 17 2176
spec 102 51 1202
mp 2169 2177 2178
mp 1106 2179 2033
mp 819 2165 2180
spec 92 5 1202
mp 2136 2181 2182
mp 2080 2132 2183
mp 1922 2184 2004
mp 2080 2110 2185
mp 2058 2074 2186
mp 1097 2187 2043
mp 108 1202 2188
mp 1113 1202 1202
mp 625 1202 1202
mp 1020 2191 1202
intro 2192
mp 2047 2190 2193
intro 2194
mp 2050 2189 2195
intro 2196
mp 2053 2054 2197
intro 2198
mp 1846 2045 2199
intro 2200
mp 1849 1850 2201
intro 2202
intro 2203
intro 2204
intro 2205
gen 2206
gen 2207
gen 2208
mp 1179 1807 2209
intro 2210
* 112 168
+ 2212 1
= 2213 5
imp 2214 89
all 2215
imp 2216 89
imp 496 2217
all 2218
imp 1099 2219
all 2220
* 17 0
+ 2222 1
= 2223 5
imp 2224 89
all 2225
imp 2226 89
imp 410 2227
all 2228
ind 1099
= 2223 0
imp 2231 89
all 2232
imp 2233 89
* 112 0
+ 2235 1
= 2236 0
imp 2237 89
all 2238
imp 2239 89
= 2236 5
imp 2241 89
all 2242
imp 2243 89
imp 97 2244
imp 2240 2245
* 127 0
+ 2247 1
= 2248 17
imp 2249 89
all 2250
imp 2251 89
= 2248 5
imp 2253 89
all 2254
imp 2255 89
imp 108 2256
imp 2252 2257
all 2258
* 5 0
spec 125 2260 1202
spec 2259 0 2261
spec 2246 1 2262
= 2260 0
= 2222 1
imp 2265 2244
spec 110 2260 1202
spec 2266 0 2267
mul0 5
law 2269
mp 2264 2268 2270
mp 2234 2263 2271
= 2 17
imp 2273 89
all 2274
imp 2275 89
imp 108 97
imp 2276 2277
all 2278
spec 125 0 1202
spec 2279 1 2280
spec 2278 1 2281
spec 97 1 1202
mp 97 2282 2283
= 1 1
spec 110 1 1202
spec 109 1 2286
refl 1
law 2288
mp 2285 2287 2289
mp 92 2284 2290
mp 97 2272 2291
intro 2292
gen 2293
mp 2229 2230 2294
= 17 0
imp 2296 89
= 5 0
imp 2298 89
= 169 1575
imp 2300 89
all 2301
imp 2302 89
imp 2303 517
all 2304
all 2305
s 226
* 2307 5
s 2308
= 386 2309
imp 2310 89
all 2311
imp 2312 89
* 1 2309
+ 2314 112
= 17 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2313 2320
imp 2321 89
imp 2322 89
imp 2306 2323
imp 2324 89
imp 2325 89
imp 357 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
* 1 127
= 5 2335
imp 2336 89
imp 1384 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2334 2342
imp 448 1330
all 2344
all 2345
imp 2346 485
imp 2347 89
imp 2348 89
imp 357 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
* 1 225
= 5 2358
imp 2359 89
imp 1429 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2357 2365
all 2366
spec 558 17 1202
spec 2367 5 2368
spec 2343 1 2369
mp 496 2370 1202
* 127 246
+ 2372 1
= 2373 17
imp 2374 89
all 2375
imp 2376 89
+ 1855 127
+ 2378 1
= 2379 17
imp 2380 89
all 2381
imp 2382 89
= 2373 2378
imp 2384 89
all 2385
imp 2386 89
* 225 223
+ 2388 1
* 225 127
+ 2390 225
= 2389 2391
imp 2392 89
all 2393
imp 2394 89
+ 2391 1
= 2396 5
imp 2397 89
all 2398
imp 2399 89
= 2389 5
imp 2401 89
all 2402
imp 2403 89
imp 2400 2404
imp 2395 2405
* 362 226
+ 2407 1
= 2408 17
imp 2409 89
all 2410
imp 2411 89
= 2408 5
imp 2413 89
all 2414
imp 2415 89
imp 108 2416
imp 2412 2417
all 2418
+ 694 112
spec 125 2212 1202
spec 2419 2420 2421
spec 2406 5 2422
= 2212 2420
= 2372 1
imp 2425 2404
spec 110 2212 1202
spec 2426 2420 2427
* 17 112
+ 2429 112
= 1 2378
+ 1 127
= 2378 2432
* 127 1
= 2434 2335
spec 66 112 1202
spec 2435 17 2436
refl 2420
law 2438
subst 2433 694 2429 2437 2439
subst 2431 2420 2430 2440 2439
+ 51 17
* 112 2442
+ 51 112
* 127 2444
= 2445 1
+ 112 2429
= 128 2432
spec 15 112 1202
spec 2448 2429 2449
+ 1882 694
+ 1892 1855
= 2452 1
+ 112 694
+ 127 1855
= 2455 128
refl 2454
law 2457
subst 2456 694 2429 2437 2458
+ 1 1855
= 2452 2460
spec 53 112 1202
refl 2451
law 2463
subst 2461 1882 112 2462 2464
subst 2453 2454 2447 2459 2465
* 127 415
+ 1892 2434
= 2467 2468
* 225 8
* 225 1
+ 1966 2471
= 2470 2472
all 2473
spec 74 112 1202
spec 2474 51 2475
spec 2469 17 2476
subst 2446 2451 2447 2466 2477
subst 2446 2447 2430 2450 2478
= 2372 2434
= 246 1
+ 17 51
+ 1 112
= 113 2483
spec 15 17 1202
spec 2484 51 2485
+ 112 51
= 1 2487
= 2487 1
+ 17 0
s 2490
+ 112 0
s 2492
= 2493 193
add0 17
law 2495
refl 2491
law 2497
subst 2494 2490 17 2496 2498
addS 17 0
law 2500
subst 2489 2491 168 2499 2501
refl 2482
law 2503
subst 2488 2482 168 2502 2504
subst 2481 2482 2442 2486 2505
refl 2212
law 2507
subst 2480 168 2442 2506 2508
subst 2425 2443 2430 2479 2509
subst 2425 2430 2420 2441 2510
mp 2424 2428 2511
mp 2387 2423 2512
* 5 127
+ 2514 1
= 2515 17
imp 2516 89
all 2517
imp 2518 89
= 2379 2514
imp 2520 89
all 2521
imp 2522 89
* 17 225
= 2396 2524
imp 2525 89
all 2526
imp 2527 89
+ 2524 1
= 2529 5
imp 2530 89
all 2531
imp 2532 89
imp 2533 2400
imp 2528 2534
* 362 225
+ 2536 362
+ 2537 1
= 2538 17
imp 2539 89
all 2540
imp 2541 89
= 2538 5
imp 2543 89
all 2544
imp 2545 89
imp 108 2546
imp 2542 2547
all 2548
spec 125 2420 1202
spec 2549 548 2550
spec 2535 5 2551
+ 5 5
+ 2553 1
= 2554 2514
imp 2555 89
all 2556
imp 2557 89
= 2379 2553
imp 2559 89
all 2560
imp 2561 89
+ 17 17
= 2396 2563
imp 2564 89
all 2565
imp 2566 89
+ 2563 1
= 2568 5
imp 2569 89
all 2570
imp 2571 89
imp 2572 2400
imp 2567 2573
+ 1 1
spec 2549 2575 2550
spec 2574 548 2576
+ 2390 1
= 2578 17
imp 2579 89
all 2580
imp 2581 89
= 2396 18
imp 2583 89
all 2584
imp 2585 89
imp 1875 2586
imp 2582 2587
+ 2536 1
= 2589 112
imp 2590 89
all 2591
imp 2592 89
+ 2536 17
+ 2594 1
= 2595 135
imp 2596 89
all 2597
imp 2598 89
imp 108 2599
imp 2593 2600
all 2601
* 449 362
+ 2603 1
= 2604 112
imp 2605 89
all 2606
imp 2607 89
+ 2603 17
+ 2609 1
= 2610 135
imp 2611 89
all 2612
imp 2613 89
imp 108 2614
imp 2608 2615
all 2616
all 2617
spec 144 694 1202
spec 2618 1 2619
spec 2602 112 2620
spec 2588 1 2621
= 2578 5
imp 2623 89
all 2624
imp 2625 89
imp 1384 2626
spec 2627 1 1202
mp 547 2628 1202
mp 1864 2622 2629
= 1867 2390
imp 2631 89
all 2632
imp 2633 89
imp 2626 1875
imp 2634 2635
= 1974 17
imp 2637 89
all 2638
imp 2639 89
= 1974 5
imp 2641 89
all 2642
imp 2643 89
imp 108 2644
imp 2640 2645
all 2646
spec 125 112 1202
spec 2647 694 2648
spec 2636 1 2649
= 1867 1929
imp 2651 89
all 2652
imp 2653 89
imp 1938 1875
imp 2654 2655
spec 2647 1882 2648
spec 2656 694 2657
= 112 1882
= 127 1
imp 2660 1875
spec 110 112 1202
spec 2661 1882 2662
= 1 1892
refl 1882
law 2665
subst 2664 1882 112 2462 2666
mp 2659 2663 2667
mp 1896 2658 2668
= 1860 1855
imp 2670 89
all 2671
imp 2672 89
= 1930 2390
imp 2674 89
all 2675
imp 2676 89
imp 2626 1938
imp 2677 2678
* 362 51
+ 2680 1
= 2681 17
imp 2682 89
all 2683
imp 2684 89
= 2681 5
imp 2686 89
all 2687
imp 2688 89
imp 108 2689
imp 2685 2690
all 2691
spec 125 1882 1202
spec 2692 694 2693
spec 2679 694 2694
= 1930 1966
imp 2696 89
all 2697
imp 2698 89
imp 629 2699
imp 1963 2700
= 1974 362
imp 2702 89
all 2703
imp 2704 89
* 362 5
= 1980 2706
imp 2707 89
all 2708
imp 2709 89
imp 108 2710
imp 2705 2711
all 2712
+ 449 1
= 2714 112
imp 2715 89
all 2716
imp 2717 89
* 449 17
+ 2719 1
= 2720 148
imp 2721 89
all 2722
imp 2723 89
imp 108 2724
imp 2718 2725
all 2726
all 2727
spec 157 112 1202
spec 2728 112 2729
spec 2713 51 2730
spec 2701 17 2731
spec 92 112 1202
mp 1952 2732 2733
= 0 17
imp 2735 89
= 2 112
imp 2737 89
all 2738
imp 2739 89
= 0 1
imp 2741 89
imp 2742 629
imp 97 2743
spec 210 0 1202
spec 2744 17 2745
spec 97 17 1202
mp 2740 2746 2747
refl 0
law 2749
subst 191 0 17 1202 2750
mp 2296 1202 2751
intro 2752
mp 2736 2748 2753
mp 819 2734 2754
mp 1926 2695 2755
= 694 694
= 1855 1
imp 2758 2626
spec 110 694 1202
spec 2759 694 2760
refl 694
law 2762
mp 2757 2761 2763
mp 2673 2756 2764
mp 1926 2669 2765
mp 1859 2650 2766
mp 1864 2767 2629
mp 885 2630 2768
mp 2562 2577 2769
* 5 341
+ 2771 1
= 2772 2514
imp 2773 89
all 2774
imp 2775 89
= 2554 2771
imp 2777 89
all 2778
imp 2779 89
* 17 341
= 2568 2781
imp 2782 89
all 2783
imp 2784 89
+ 2781 1
= 2786 5
imp 2787 89
all 2788
imp 2789 89
imp 2790 2572
imp 2785 2791
+ 112 112
+ 2793 1
= 2794 17
imp 2795 89
all 2796
imp 2797 89
= 2794 5
imp 2799 89
all 2800
imp 2801 89
imp 108 2802
imp 2798 2803
all 2804
* 1 341
spec 125 2575 1202
spec 2805 2806 2807
spec 2792 548 2808
= 2575 2806
= 2553 1
imp 2811 2572
spec 110 2575 1202
spec 2812 2806 2813
= 1 2771
= 2771 1
+ 51 51
* 1 2817
* 5 2817
= 2819 1
+ 52 52
* 5 51
+ 2822 2822
= 2823 1
+ 1 52
+ 5 2822
= 2826 8
spec 53 1 1202
refl 2825
law 2829
subst 2827 52 1 2828 2830
+ 1 2822
= 2823 2832
refl 2821
law 2834
subst 2833 52 1 2828 2835
subst 2824 2825 2575 2831 2836
* 5 415
+ 2822 59
= 2838 2839
spec 74 1 1202
spec 73 51 2841
spec 2840 51 2842
subst 2820 2821 2575 2837 2843
= 2771 59
= 1 2817
= 2817 1
+ 51 0
s 2848
= 2849 193
add0 51
law 2851
refl 2849
law 2853
subst 2850 2848 51 2852 2854
addS 51 0
law 2856
subst 2847 2849 341 2855 2857
refl 2817
law 2859
subst 2846 2817 341 2858 2860
refl 2806
law 2862
subst 2845 341 2817 2861 2863
subst 2816 2818 2575 2844 2864
subst 2815 2806 2575 2865 2863
mp 2810 2814 2866
mp 2780 2809 2867
= 2515 2514
imp 2869 89
all 2870
imp 2871 89
= 2786 2524
imp 2873 89
all 2874
imp 2875 89
imp 2533 2790
imp 2876 2877
* 112 341
+ 2879 1
= 2880 17
imp 2881 89
all 2882
imp 2883 89
= 2880 5
imp 2885 89
all 2886
imp 2887 89
imp 108 2888
imp 2884 2889
all 2890
spec 125 2806 1202
spec 2891 548 2892
spec 2878 548 2893
= 2786 69
imp 2895 89
all 2896
imp 2897 89
imp 2022 2898
imp 2136 2899
= 1093 148
imp 2901 89
all 2902
imp 2903 89
imp 108 2904
imp 1948 2905
all 2906
spec 157 1 1202
spec 156 1 2908
spec 2907 341 2909
spec 2900 112 2910
spec 92 1 1202
mp 92 2911 2912
= 51 112
imp 2914 89
imp 2024 2022
imp 629 2916
spec 210 51 1202
spec 2917 112 2918
= 0 112
imp 2920 89
= 2 127
imp 2922 89
all 2923
imp 2924 89
spec 2744 112 2745
spec 97 112 1202
mp 2925 2926 2927
= 112 0
subst 191 0 112 1202 2750
mp 2929 1202 2930
intro 2931
mp 2921 2928 2932
mp 705 2919 2933
= 112 51
refl 51
law 2936
subst 411 51 112 1202 2937
mp 2935 1202 2938
intro 2939
mp 2915 2934 2940
mp 1675 2913 2941
mp 2776 2894 2942
= 548 548
= 2514 1
imp 2945 2533
spec 110 548 1202
spec 2946 548 2947
refl 548
law 2949
mp 2944 2948 2950
mp 2872 2943 2951
mp 2776 2868 2952
mp 2558 2770 2953
mp 2523 2552 2954
= 548 5
spec 2946 5 2947
refl 5
law 2958
subst 1118 5 548 1202 2959
mp 2956 2957 2960
mp 2519 2955 2961
mp 2383 2513 2962
intro 2963
mp 549 1202 1202
intro 2965
intro 2966
mp 551 1202 2967
intro 2968
dne 2969
mp 549 2964 2970
intro 2971
mp 547 1202 1202
intro 2973
intro 2974
mp 551 1202 2975
intro 2976
dne 2977
mp 547 2972 2978
intro 2979
mp 552 2980 1202
mp 2377 1202 2981
intro 2982
gen 2983
mp 554 2371 2984
intro 2985
dne 2986
mp 2217 1202 2987
intro 2988
* 127 6
+ 2990 1
= 2991 17
imp 2992 89
all 2993
imp 2994 89
subst 1118 5 0 1202 2959
= 1904 1
= 1882 1
imp 2998 1901
spec 110 1904 1202
spec 2999 1 3000
= 1 5
imp 1060 465
all 3003
all 3004
= 1128 1065
imp 3006 89
all 3007
imp 3008 89
+ 1070 225
= 17 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 3017 89
imp 3005 3018
imp 3019 89
imp 3020 89
imp 357 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3005 1079
imp 3030 89
imp 3031 89
imp 357 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 1060 517
all 3041
all 3042
= 224 1065
imp 3044 89
all 3045
imp 3046 89
+ 1070 127
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 3055 89
imp 3043 3056
imp 3057 89
imp 3058 89
imp 357 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3043 1079
imp 3068 89
imp 3069 89
imp 357 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 104
imp 3067 3079
imp 1060 1330
all 3081
all 3082
imp 3083 3056
imp 3084 89
imp 3085 89
imp 357 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3083 1079
imp 3095 89
imp 3096 89
imp 357 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 104
imp 3094 3106
all 3107
spec 1433 51 1434
spec 3108 1 3109
spec 3080 17 3110
= 193 51
subst 3112 0 5 2996 2937
subst 1834 6 51 3113 1202
mp 3040 3111 3114
spec 1090 17 1202
mp 3029 3115 3116
subst 3002 1 17 3117 2289
subst 2998 17 1 3118 1913
mp 2997 3001 3119
subst 2995 0 5 2996 3120
mp 2217 1202 3121
intro 3122
mp 2299 2989 3123
intro 3124
dne 3125
mp 2217 1202 3126
intro 3127
* 5 246
+ 3129 1
= 3130 17
imp 3131 89
all 3132
imp 3133 89
subst 1107 17 0 1202 2036
* 0 168
+ 3136 1
= 3137 0
imp 3138 89
all 3139
imp 3140 89
* 0 246
+ 3142 1
= 3143 0
imp 3144 89
all 3145
imp 3146 89
= 3143 5
imp 3148 89
all 3149
imp 3150 89
imp 97 3151
imp 3147 3152
* 0 223
+ 3154 1
= 3155 17
imp 3156 89
all 3157
imp 3158 89
= 3155 5
imp 3160 89
all 3161
imp 3162 89
imp 108 3163
imp 3159 3164
all 3165
* 0 6
spec 125 3167 1202
spec 3166 0 3168
spec 3153 1 3169
= 3167 0
= 3136 1
imp 3172 3151
spec 110 3167 1202
spec 3173 0 3174
+ 51 5
* 0 3176
spec 49 3176 1202
= 3136 48
= 168 1
+ 5 51
= 25 42
spec 15 5 1202
spec 3182 51 3183
= 1 2482
= 2482 1
+ 5 0
s 3187
= 2491 193
add0 5
law 3190
refl 3188
law 3192
subst 3189 3187 5 3191 3193
addS 5 0
law 3195
subst 3186 3188 6 3194 3196
refl 3181
law 3198
subst 3185 3181 6 3197 3199
subst 3180 3181 3176 3184 3200
refl 3167
law 3202
subst 3179 6 3176 3201 3203
subst 3172 3177 0 3178 3204
mp 3171 3175 3205
mp 3141 3170 3206
mp 97 3207 2291
subst 3134 0 17 3135 3208
mp 2217 1202 3209
intro 3210
mp 2297 3128 3211
intro 3212
dne 3213
intro 3214
gen 3215
intro 3216
gen 3217
mp 2221 2295 3218
intro 3219
gen 3220
mp 1102 2211 3221
intro 3222
imp 1060 382
all 3224
all 3225
imp 3226 1079
imp 3227 89
imp 3228 89
imp 357 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
spec 56 1 1202
* 112 127
s 3239
+ 3240 1
= 3241 1065
imp 3242 89
all 3243
imp 3244 89
+ 1070 3239
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 3253 89
imp 3226 3254
imp 3255 89
imp 3256 89
imp 357 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 410 3265
spec 1050 1 1202
spec 1049 0 3267
spec 3266 51 3268
spec 620 1 1202
mp 620 3269 3270
subst 3237 55 1 3238 3271
gen 3272
mp 1091 3223 3273
intro 3274
imp 496 89
all 3276
imp 3277 89
imp 1054 3278
all 3279
imp 410 89
all 3281
imp 3282 89
ind 1054
spec 3281 51 1202
mp 620 3285 3270
intro 3286
mp 3283 3284 3287
imp 2334 89
all 3289
imp 3290 89
* 1 17
spec 3289 3292 1202
* 112 362
s 3294
+ 3295 1
= 3296 2309
imp 3297 89
all 3298
imp 3299 89
+ 2314 3294
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3300 3306
imp 3307 89
imp 3308 89
imp 2306 3309
imp 3310 89
imp 3311 89
imp 357 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 547 3320
* 112 449
s 3322
+ 3323 1
= 3324 471
imp 3325 89
all 3326
imp 3327 89
+ 476 3322
= 17 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
imp 3336 89
imp 2346 3337
imp 3338 89
imp 3339 89
imp 357 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 1712 3348
all 3349
spec 1050 17 1202
spec 3350 5 3351
spec 3321 1 3352
mp 1020 3353 1202
mp 1047 3293 3354
intro 3355
mp 3291 1202 3356
intro 3357
gen 3358
mp 1053 1202 3359
intro 3360
dne 3361
intro 3362
gen 3363
mp 3280 3288 3364
gen 3365
mp 1056 3275 3366
intro 3367
* 127 362
s 3369
+ 3370 1
= 3371 2309
imp 3372 89
all 3373
imp 3374 89
+ 2314 3369
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 3383 89
imp 2306 3384
imp 3385 89
imp 3386 89
imp 357 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
= 169 1628
imp 3396 89
all 3397
imp 3398 89
imp 3399 1330
all 3400
all 3401
* 225 449
s 3403
+ 3404 1
s 444
* 3406 5
s 3407
= 3405 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 3403
= 17 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
imp 3421 89
imp 3402 3422
imp 3423 89
imp 3424 89
imp 357 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
= 7 722
imp 3434 89
all 3435
imp 3436 89
* 1 722
+ 3438 5
= 362 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
imp 3446 292
imp 3399 3447
all 3448
all 3449
imp 3450 89
imp 3421 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
s 1575
* 3459 5
s 3460
= 386 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 112
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
s 971
= 169 3475
imp 3476 89
all 3477
imp 3478 89
imp 852 292
imp 3479 3480
all 3481
all 3482
imp 3483 89
imp 3474 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
* 17 127
= 971 940
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 938 3498
imp 3499 89
imp 3500 292
imp 932 3501
all 3502
all 3503
imp 3504 89
imp 928 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
all 3513
all 3514
spec 963 5 1202
spec 3515 1 3516
spec 961 246 3517
spec 3492 3493 3518
imp 3479 1404
all 3520
all 3521
* 362 501
s 3523
+ 3524 1
= 3525 3461
imp 3526 89
all 3527
imp 3528 89
+ 3466 3523
= 17 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3529 3535
imp 3536 89
imp 3537 89
imp 3522 3538
imp 3539 89
imp 3540 89
imp 357 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
s 1388
= 169 3550
imp 3551 89
all 3552
imp 3553 89
v n11
* 5 3555
s 3556
+ 3557 1
= 3558 368
imp 3559 89
all 3560
imp 3561 89
+ 373 3556
= 127 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3562 3568
imp 3569 89
imp 292 3570
imp 3554 3571
all 3572
all 3573
* 449 971
s 3575
+ 3576 1
s 1628
* 3578 5
s 3579
= 3577 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 3575
= 17 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
imp 3593 89
imp 3574 3594
imp 3595 89
imp 3596 89
imp 357 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
= 112 350
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 348 3610
imp 3611 89
= 225 285
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 283 3617
imp 3618 89
= 225 1396
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 1395 3624
imp 3625 89
imp 3619 3626
imp 3479 3627
all 3628
all 3629
= 112 3530
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3529 3635
imp 3636 89
imp 3637 89
imp 3630 3638
imp 3639 89
imp 3640 89
imp 3612 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
spec 3603 5 1202
spec 3644 1 1202
s 2085
= 342 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 51
= 127 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
= 415 444
imp 3663 89
all 3664
imp 3665 89
= 415 1575
imp 3667 89
all 3668
imp 3669 89
s 2117
= 7 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 5
= 225 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
s 2075
= 7 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 5
= 112 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
imp 3684 3698
imp 3670 3699
spec 3449 0 1202
spec 3700 51 3701
spec 419 225 1202
mp 3666 3702 3703
mp 3662 3704 1202
mp 357 1202 3705
= 5 449
imp 3707 89
* 366 225
s 3709
= 1317 3710
imp 3711 89
all 3712
imp 3713 89
* 1 3710
+ 3715 1315
= 362 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3714 3721
imp 3722 89
+ 366 1
= 3724 1628
imp 3725 89
all 3726
imp 3727 89
s 246
+ 3729 1
= 3730 3475
imp 3731 89
all 3732
imp 3733 89
* 3729 362
s 3735
= 7 3736
imp 3737 89
all 3738
imp 3739 89
* 1 3736
+ 3741 5
= 449 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3740 3747
imp 3748 89
* 3729 127
s 3750
= 7 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 5
= 225 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 3749 3764
imp 3734 3765
* 1 501
imp 947 3446
imp 3554 3768
all 3769
spec 3770 6 1202
spec 3766 3767 3771
= 386 5
imp 3773 89
all 3774
imp 3775 89
= 3730 6
imp 3777 89
all 3778
imp 3779 89
imp 3776 3780
spec 175 6 1202
spec 3781 449 3782
mp 1314 3783 1202
mp 3728 3772 3784
= 386 971
imp 3786 89
all 3787
imp 3788 89
* 246 362
s 3790
= 7 3791
imp 3792 89
all 3793
imp 3794 89
* 1 3791
+ 3796 5
= 449 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3795 3802
imp 3803 89
= 1391 3736
imp 3805 89
all 3806
imp 3807 89
+ 3741 1389
= 449 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3808 3814
imp 3815 89
imp 3804 3816
imp 3789 3817
= 169 1388
imp 3819 89
all 3820
imp 3821 89
* 366 449
s 3823
= 3558 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 3556
= 501 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 947 3837
imp 3822 3838
all 3839
spec 3840 5 1202
spec 3818 1 3841
mp 1314 3842 1202
all 3770
s 3555
= 169 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 981
all 3850
all 3851
= 386 3475
imp 3853 89
all 3854
imp 3855 89
imp 333 3804
imp 3856 3857
imp 3852 3858
v n12
s 3860
= 169 3861
imp 3862 89
all 3863
imp 3864 89
* 168 971
s 3866
= 7 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 5
= 1388 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 947
imp 3865 3881
all 3882
all 3883
imp 3446 947
imp 3554 3885
imp 3884 3886
all 3887
* 168 1388
s 3889
= 7 3890
imp 3891 89
all 3892
imp 3893 89
* 1 3890
+ 3895 5
= 3555 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3894 3901
imp 3902 89
imp 3903 980
imp 837 3904
all 3905
all 3906
imp 852 980
imp 988 3908
imp 3907 3909
all 3910
all 3911
* 168 3555
s 3913
= 7 3914
imp 3915 89
all 3916
imp 3917 89
* 1 3914
+ 3919 5
= 3860 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3918 3925
imp 3926 89
= 1388 845
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 843 3932
imp 3933 89
imp 3927 3934
imp 837 3935
all 3936
all 3937
= 501 893
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 891 3943
imp 3944 89
imp 3945 3880
imp 988 3946
imp 3938 3947
all 3948
all 3949
all 3950
* 168 3860
s 3952
= 7 3953
imp 3954 89
all 3955
imp 3956 89
v n13
* 1 3953
+ 3959 5
= 3958 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3957 3965
imp 3966 89
imp 3967 852
imp 837 3968
all 3969
all 3970
imp 995 3903
imp 988 3972
imp 3971 3973
all 3974
all 3975
all 3976
all 3977
v n14
= 3979 973
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 970 3984
imp 3985 89
imp 3986 852
imp 837 3987
all 3988
all 3989
= 3860 845
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 843 3995
imp 3996 89
imp 995 3997
imp 988 3998
imp 3990 3999
all 4000
all 4001
all 4002
all 4003
all 4004
spec 1004 225 1202
spec 4005 127 4006
spec 3978 112 4007
spec 3951 17 4008
spec 3912 1575 4009
spec 3888 5 4010
spec 3859 1 4011
mp 3844 4012 1202
mp 3399 4013 1202
mp 292 4014 1202
mp 3446 3843 4015
mp 3723 3785 4016
intro 4017
= 25 501
imp 4019 89
all 4020
imp 4021 89
imp 2100 89
imp 4023 3776
imp 121 4024
spec 210 5 1202
spec 4025 449 4026
= 386 6
imp 4028 89
all 4029
imp 4030 89
imp 4031 121
spec 652 5 1202
spec 4032 449 4033
mp 3399 4034 1202
mp 4022 4027 4035
mp 3708 4036 1202
mp 1314 4018 4037
mp 1329 1202 4038
intro 4039
* 17 1388
s 4041
+ 4042 1
s 6
* 4044 127
s 4045
= 4043 4046
imp 4047 89
all 4048
imp 4049 89
* 1 4046
+ 4051 4041
= 225 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4050 4057
imp 4058 89
subst 1118 5 449 1202 2959
s 3475
* 4061 127
s 4062
= 1391 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 1389
= 225 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
* 1628 112
s 4077
= 7 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 5
= 127 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
= 1576 4078
imp 4092 89
all 4093
imp 4094 89
+ 4083 449
= 127 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4095 4101
imp 4102 89
* 3475 127
s 4104
= 1629 4105
imp 4106 89
all 4107
imp 4108 89
* 1 4105
+ 4110 501
= 225 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4109 4116
imp 4117 89
= 7 4105
imp 4119 89
all 4120
imp 4121 89
+ 4110 5
= 225 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4122 4128
imp 4129 89
= 449 1
imp 4130 4131
imp 4118 4132
* 3550 225
s 4134
= 169 4135
imp 4136 89
all 4137
imp 4138 89
* 1 4135
+ 4140 17
= 362 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
= 7 4135
imp 4149 89
all 4150
imp 4151 89
+ 4140 5
= 362 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4152 4158
imp 4159 89
imp 4160 104
imp 4148 4161
all 4162
= 169 3791
imp 4164 89
all 4165
imp 4166 89
+ 3796 17
= 449 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
imp 3804 104
imp 4175 4176
all 4177
all 4178
= 501 314
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 312 4184
imp 4185 89
= 501 326
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 325 4191
imp 4192 89
imp 4193 104
imp 4186 4194
all 4195
all 4196
all 4197
spec 339 112 1202
spec 4198 17 4199
spec 4179 449 4200
spec 4163 362 4201
spec 4133 1 4202
* 1628 225
s 4204
= 1576 4205
imp 4206 89
all 4207
imp 4208 89
* 1 4205
+ 4210 449
= 362 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 4209 4216
imp 4217 89
= 1629 1628
imp 4219 89
all 4220
imp 4221 89
+ 3475 1
= 4223 3475
imp 4224 89
all 4225
imp 4226 89
* 3475 362
s 4228
= 7 4229
imp 4230 89
all 4231
imp 4232 89
* 1 4229
+ 4234 5
= 449 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4233 4240
imp 4241 89
imp 4242 4130
imp 4227 4243
spec 3770 449 1202
spec 4244 362 4245
spec 92 1575 1202
mp 4222 4246 4247
mp 4218 4248 1202
mp 4103 4203 4249
= 169 766
imp 4251 89
all 4252
imp 4253 89
* 1 766
+ 4255 17
= 225 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
subst 4263 5 449 1202 1202
mp 4091 4250 4264
subst 4076 362 1 4265 1202
subst 4059 449 5 4060 4266
mp 1329 1202 4267
intro 4268
mp 3708 4040 4269
intro 4270
dne 4271
intro 4272
intro 4273
gen 4274
gen 4275
mp 3402 1202 4276
mp 3421 4277 1202
intro 4278
mp 3424 3706 4279
intro 4280
mp 3427 3648 4281
intro 4282
mp 3646 3647 4283
intro 4284
intro 4285
mp 3450 1202 1202
intro 4287
intro 4288
mp 3452 1202 4289
intro 4290
dne 4291
mp 3450 4286 4292
intro 4293
mp 3421 1202 1202
intro 4295
intro 4296
mp 3452 1202 4297
intro 4298
dne 4299
mp 3421 4294 4300
intro 4301
mp 3453 4302 1202
mp 3605 1202 4303
intro 4304
gen 4305
mp 3455 1202 4306
intro 4307
dne 4308
mp 3549 1202 4309
intro 4310
gen 4311
mp 3458 3519 4312
intro 4313
dne 4314
intro 4315
mp 928 1202 1202
intro 4317
intro 4318
mp 1010 1202 4319
intro 4320
dne 4321
mp 928 4316 4322
intro 4323
mp 1008 1202 1202
intro 4325
intro 4326
mp 1010 1202 4327
intro 4328
dne 4329
mp 1008 4324 4330
intro 4331
mp 1011 1202 1202
intro 4333
intro 4334
mp 1013 1202 4335
intro 4336
dne 4337
mp 1011 4332 4338
intro 4339
mp 357 1202 1202
intro 4341
intro 4342
mp 1013 1202 4343
intro 4344
dne 4345
mp 357 4340 4346
intro 4347
mp 1014 4348 1202
mp 3433 1202 4349
intro 4350
gen 4351
mp 1016 1202 4352
intro 4353
dne 4354
mp 3395 1202 4355
intro 4356
gen 4357
mp 1019 1202 4358
intro 4359
dne 4360
intro 4361
gen 4362
gen 4363
gen 4364
mp 1051 3368 4365
intro 4366
* 246 449
s 4368
= 7 4369
imp 4370 89
all 4371
imp 4372 89
* 1 4369
+ 4374 5
= 501 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4373 4380
imp 4381 89
imp 4382 89
all 4383
imp 980 89
all 4385
imp 4386 89
= 1388 285
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 283 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
all 4397
spec 442 362 1202
spec 4398 225 4399
spec 4387 5 4400
= 169 4369
imp 4402 89
all 4403
imp 4404 89
+ 4374 17
= 501 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4405 4411
imp 4412 89
* 223 501
s 4414
= 7 4415
imp 4416 89
all 4417
imp 4418 89
* 1 4415
+ 4420 5
= 971 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4419 4426
imp 4427 89
= 169 725
imp 4429 89
all 4430
imp 4431 89
* 1 725
+ 4433 17
= 362 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4432 4439
imp 4440 89
= 7 725
imp 4442 89
all 4443
imp 4444 89
+ 4433 5
= 362 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
* 223 362
s 4454
= 169 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 17
= 449 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
= 7 4455
imp 4469 89
all 4470
imp 4471 89
+ 4460 5
= 449 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4472 4478
imp 4479 89
imp 4480 104
imp 4468 4481
* 226 449
s 4483
= 169 4484
imp 4485 89
all 4486
imp 4487 89
* 1 4484
+ 4489 17
= 501 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4488 4495
imp 4496 89
= 7 4484
imp 4498 89
all 4499
imp 4500 89
+ 4489 5
= 501 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4501 4507
imp 4508 89
imp 4509 104
imp 4497 4510
all 4511
* 246 501
s 4513
= 169 4514
imp 4515 89
all 4516
imp 4517 89
* 1 4514
+ 4519 17
= 971 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4518 4525
imp 4526 89
= 7 4514
imp 4528 89
all 4529
imp 4530 89
+ 4519 5
= 971 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4531 4537
imp 4538 89
imp 4539 104
imp 4527 4540
all 4541
all 4542
= 1388 314
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 312 4548
imp 4549 89
= 1388 326
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 325 4555
imp 4556 89
imp 4557 104
imp 4550 4558
all 4559
all 4560
all 4561
spec 339 225 1202
spec 4562 127 4563
spec 4543 17 4564
spec 4512 1 4565
spec 4482 5 4566
= 386 127
imp 4568 89
all 4569
imp 4570 89
= 224 225
imp 4572 89
all 4573
imp 4574 89
imp 4428 4480
imp 4575 4576
imp 932 3881
all 4578
spec 4579 17 1202
spec 4577 1 4580
mp 4571 4581 1202
mp 4382 4582 1202
mp 4453 4567 4583
mp 4441 4584 1202
subst 4428 1 5 4585 1202
mp 4413 1202 4586
intro 4587
gen 4588
mp 4384 4401 4589
intro 4590
dne 4591
intro 4592
intro 4593
intro 4594
gen 4595
gen 4596
gen 4597
gen 4598
gen 4599
gen 4600
gen 4601
mp 1005 4367 4602
intro 4603
imp 709 668
imp 629 4605
all 4606
+ 225 17
+ 4608 1
= 4609 5
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
imp 4616 89
imp 629 4617
imp 4618 89
imp 4619 89
all 4620
+ 362 112
+ 4622 1
= 4623 5
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 671 4628
imp 4629 89
imp 4630 89
imp 629 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
spec 681 113 1202
spec 4636 5 4637
imp 980 292
imp 500 4639
all 4640
all 4641
imp 4642 89
imp 571 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 947 900
imp 932 4652
all 4653
all 4654
imp 4655 89
all 4656
imp 1227 668
imp 629 4658
all 4659
imp 980 900
imp 500 4661
all 4662
all 4663
imp 4664 89
all 4665
imp 4666 89
imp 2644 4667
imp 4660 4668
imp 629 4669
= 2714 5
imp 4671 89
all 4672
imp 4673 89
imp 3880 900
imp 837 4675
all 4676
all 4677
imp 4678 89
all 4679
imp 4680 89
imp 4674 4681
imp 671 4682
imp 629 4683
all 4684
+ 501 1
= 4686 5
imp 4687 89
all 4688
imp 4689 89
= 3555 845
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 843 4695
imp 4696 89
imp 4697 900
imp 837 4698
all 4699
all 4700
imp 4701 89
all 4702
imp 4703 89
imp 4690 4704
imp 671 4705
imp 629 4706
all 4707
all 4708
spec 913 127 1202
spec 4709 112 4710
spec 4685 17 4711
spec 4670 1 4712
mp 629 4713 1202
mp 4607 4714 1202
= 1867 4608
imp 4716 89
all 4717
imp 4718 89
= 1974 4622
imp 4720 89
all 4721
imp 4722 89
imp 4627 2644
imp 4723 4724
= 2714 17
imp 4726 89
all 4727
imp 4728 89
imp 108 4674
imp 4729 4730
all 4731
+ 127 5
spec 125 127 1202
spec 4732 4733 4734
spec 4725 1 4735
= 4733 4733
spec 4717 5 1202
refl 4733
law 4739
mp 4737 4738 4740
intro 4741
mp 4719 4736 4742
mp 4613 4743 1202
mp 1875 4715 4744
= 1128 1335
imp 4746 89
all 4747
imp 4748 89
+ 1340 225
= 17 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 3880 292
imp 1314 4758
all 4759
all 4760
imp 4761 89
imp 4757 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
* 226 112
s 4771
= 224 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 127
= 5 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
= 127 3439
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 3437 4790
imp 4791 89
= 112 3439
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 3437 4797
imp 4798 89
imp 4792 4799
imp 500 4800
all 4801
all 4802
imp 4803 89
imp 4785 4804
imp 4805 89
imp 4806 89
all 4807
imp 1227 757
imp 629 4809
all 4810
imp 1627 823
imp 629 4812
all 4813
* 444 127
s 4815
= 169 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 17
= 5 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
= 225 845
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 843 4834
imp 4835 89
imp 4836 859
imp 1314 4837
all 4838
all 4839
imp 4840 89
imp 4829 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 664 4846
imp 4814 4847
imp 819 4848
imp 664 713
imp 629 4850
all 4851
= 5 4434
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4432 4857
imp 4858 89
= 362 940
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 938 4864
imp 4865 89
= 112 940
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 938 4871
imp 4872 89
imp 4866 4873
imp 837 4874
all 4875
all 4876
imp 4877 89
imp 4859 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 709 4883
imp 4852 4884
imp 705 4885
all 4886
spec 875 1 1202
spec 874 5 4888
spec 4887 112 4889
spec 4849 17 4890
mp 625 4891 1202
mp 4811 4892 1202
= 4623 17
imp 4894 89
all 4895
imp 4896 89
= 113 4622
imp 4898 89
all 4899
imp 4900 89
+ 449 127
= 128 4902
imp 4903 89
all 4904
imp 4905 89
+ 4902 1
= 4907 5
imp 4908 89
all 4909
imp 4910 89
imp 4911 885
imp 4906 4912
spec 1878 4608 1879
spec 4913 5 4914
+ 17 225
= 4916 4608
spec 4899 225 1202
spec 2484 225 2485
mp 4917 4918 4919
intro 4920
mp 4901 4915 4921
mp 4897 4922 1202
mp 117 4893 4923
* 1575 5
s 4925
= 1286 4926
imp 4927 89
all 4928
imp 4929 89
* 1 4926
+ 4931 362
= 17 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4930 4937
imp 4938 89
= 169 971
imp 4940 89
all 4941
imp 4942 89
imp 3903 292
imp 4943 4944
all 4945
all 4946
imp 4947 89
imp 4939 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
spec 4954 1 1202
imp 980 4799
imp 500 4958
all 4959
all 4960
imp 4961 89
imp 4785 4962
imp 4963 89
spec 4765 17 1202
mp 4785 1202 1202
= 386 501
imp 4967 89
all 4968
imp 4969 89
= 225 3797
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 3795 4975
imp 4976 89
= 127 3797
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 3795 4982
imp 4983 89
imp 4977 4984
imp 4970 4985
= 225 940
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 938 4991
imp 4992 89
imp 4866 4993
imp 4943 4994
all 4995
spec 4996 5 1202
spec 4986 1 4997
mp 500 4998 1202
* 246 971
s 5000
= 7 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 5
= 1388 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
imp 5014 4977
imp 4970 5015
imp 3903 4866
imp 4943 5017
all 5018
spec 5019 5 1202
spec 5016 1 5020
mp 500 5021 1202
mp 980 5022 1202
mp 4792 4999 5023
intro 5024
intro 5025
gen 5026
gen 5027
mp 4961 4966 5028
intro 5029
mp 4964 4965 5030
intro 5031
mp 4767 4957 5032
intro 5033
intro 5034
mp 4803 1202 1202
intro 5036
intro 5037
mp 4805 1202 5038
intro 5039
dne 5040
mp 4803 5035 5041
intro 5042
intro 4966
intro 5044
mp 4805 1202 5045
intro 5046
dne 5047
mp 4785 5043 5048
intro 5049
mp 4806 5050 1202
mp 4956 1202 5051
intro 5052
gen 5053
mp 4808 4924 5054
intro 5055
dne 5056
mp 4770 1202 5057
intro 5058
gen 5059
mp 4657 4745 5060
intro 5061
dne 5062
intro 5063
mp 4613 1202 1202
intro 5065
intro 5066
mp 4615 1202 5067
intro 5068
dne 5069
mp 4613 5064 5070
intro 5071
mp 4607 1202 1202
intro 5073
intro 5074
mp 4615 1202 5075
intro 5076
dne 5077
mp 4607 5072 5078
intro 5079
mp 4616 1202 1202
intro 5081
intro 5082
mp 4618 1202 5083
intro 5084
dne 5085
mp 4616 5080 5086
intro 5087
mp 4618 1202 1464
intro 5089
dne 5090
mp 629 5088 5091
intro 5092
mp 4619 5093 1202
mp 4651 1202 5094
intro 5095
gen 5096
mp 4621 4638 5097
intro 5098
dne 5099
gen 5100
gen 5101
gen 5102
gen 5103
mp 964 4604 5104
intro 5105
= 169 127
imp 5107 89
all 5108
imp 5109 89
imp 947 4799
imp 5110 5111
all 5112
all 5113
imp 5114 89
all 5115
imp 5116 89
imp 664 5117
all 5118
spec 5118 5 1202
mp 2136 5120 2182
intro 5121
= 169 223
imp 5123 89
all 5124
imp 5125 89
imp 5126 5111
all 5127
all 5128
imp 5129 89
all 5130
imp 5131 89
imp 764 5132
imp 5118 5133
all 5134
imp 361 901
all 5136
all 5137
imp 5138 89
all 5139
imp 5140 89
imp 2276 5141
ind 5118
= 0 285
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 283 5148
imp 5149 89
imp 3446 5150
imp 361 5151
all 5152
all 5153
spec 5139 0 1202
= 169 17
imp 5156 89
all 5157
imp 5158 89
spec 181 5 1202
= 386 0
imp 5161 89
all 5162
imp 5163 89
imp 97 3776
imp 5164 5165
= 224 17
imp 5167 89
all 5168
imp 5169 89
= 224 5
imp 5171 89
all 5172
imp 5173 89
imp 108 5174
imp 5170 5175
all 5176
spec 125 6 1202
spec 5177 0 5178
spec 5166 5 5179
mp 361 5180 1202
spec 97 5 1202
mp 2276 5181 5182
mp 5159 5160 5183
intro 5184
dne 5185
intro 5186
intro 5187
gen 5188
gen 5189
mp 5154 5155 5190
intro 5191
intro 5192
mp 5142 5143 5193
= 169 226
imp 5195 89
all 5196
imp 5197 89
imp 980 859
imp 5198 5199
all 5200
all 5201
imp 5202 89
all 5203
imp 5204 89
imp 3804 89
all 5206
imp 947 89
all 5208
imp 5209 89
= 971 285
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 283 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
all 5220
spec 442 225 1202
spec 5221 127 5222
spec 5210 5 5223
imp 3880 4873
imp 448 5225
all 5226
all 5227
imp 5228 89
all 5229
imp 5230 89
* 223 225
s 5232
= 169 5233
imp 5234 89
all 5235
imp 5236 89
* 1 5233
+ 5238 17
= 5 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
imp 4993 4873
imp 932 5247
all 5248
all 5249
imp 5250 89
imp 5246 5251
imp 5252 89
imp 5253 89
all 5254
imp 1227 1692
imp 629 5256
all 5257
* 226 362
s 5259
= 169 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 17
= 5 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
= 362 973
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 970 5278
imp 5279 89
= 112 973
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 970 5285
imp 5286 89
imp 5280 5287
imp 500 5288
all 5289
all 5290
imp 5291 89
imp 5273 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 1227 5297
imp 5258 5298
imp 2146 5299
= 415 362
imp 5301 89
all 5302
imp 5303 89
= 59 449
imp 5305 89
all 5306
imp 5307 89
imp 664 5308
imp 629 5309
all 5310
= 5 4406
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 4405 5316
imp 5317 89
= 449 3873
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 3871 5323
imp 5324 89
= 112 3873
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 3871 5330
imp 5331 89
imp 5325 5332
imp 837 5333
all 5334
all 5335
imp 5336 89
imp 5318 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 1627 5342
imp 5311 5343
imp 5304 5344
all 5345
= 501 845
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 843 5351
imp 5352 89
imp 5353 859
imp 837 5354
all 5355
all 5356
imp 5357 89
imp 833 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 664 5363
imp 826 5364
imp 819 5365
all 5366
all 5367
spec 875 5 1202
spec 5368 112 5369
spec 5346 17 5370
spec 5300 1 5371
mp 705 5372 1202
= 8 449
imp 5374 89
all 5375
imp 5376 89
imp 5377 1692
imp 629 5378
spec 5379 1 1202
mp 629 5380 1202
= 128 362
imp 5382 89
all 5383
imp 5384 89
= 25 225
imp 5386 89
all 5387
imp 5388 89
imp 1875 108
imp 5389 5390
spec 125 1 1202
spec 124 112 5392
spec 5391 225 5393
mp 709 5394 1202
mp 5385 5395 1202
mp 1627 5381 5396
intro 5397
intro 5398
gen 5399
mp 716 5373 5400
= 2714 127
imp 5402 89
all 5403
imp 5404 89
imp 4690 108
imp 4022 5406
spec 124 362 5392
spec 5407 112 5408
* 223 449
s 5410
= 7 5411
imp 5412 89
all 5413
imp 5414 89
* 1 5411
+ 5416 5
= 501 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5415 5422
imp 5423 89
= 8 501
imp 5425 89
all 5426
imp 5427 89
imp 5424 5428
= 8 971
imp 5430 89
all 5431
imp 5432 89
imp 980 5433
all 5434
= 8 1388
imp 5436 89
all 5437
imp 5438 89
imp 4394 5439
all 5440
all 5441
spec 880 362 1202
spec 5442 225 5443
spec 5435 17 5444
spec 5429 1 5445
mp 3804 5446 1202
mp 5377 5409 5447
mp 5405 5448 1202
mp 709 5401 5449
imp 3903 5287
imp 2303 5451
all 5452
all 5453
imp 5454 89
all 5455
imp 5456 89
spec 5455 1 1202
= 5 225
imp 5459 89
= 386 449
imp 5461 89
all 5462
imp 5463 89
= 362 4532
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 4531 5469
imp 5470 89
= 127 4532
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 4531 5476
imp 5477 89
imp 5471 5478
imp 5464 5479
= 225 3873
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 3871 5485
imp 5486 89
imp 5325 5487
imp 1314 5488
all 5489
spec 5490 5 1202
spec 5480 1 5491
mp 932 5492 1202
* 246 1388
s 5494
= 7 5495
imp 5496 89
all 5497
imp 5498 89
* 1 5495
+ 5500 5
= 3555 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5499 5506
imp 5507 89
imp 5508 5471
imp 5464 5509
imp 3927 5325
imp 1314 5511
all 5512
spec 5513 5 1202
spec 5510 1 5514
mp 932 5515 1202
mp 3880 5516 1202
mp 4993 5493 5517
intro 5518
= 25 362
imp 5520 89
all 5521
imp 5522 89
spec 4025 225 4026
spec 4032 225 4033
mp 448 5525 1202
mp 5523 5524 5526
mp 5460 5527 1202
mp 932 5519 5528
mp 4873 1202 5529
intro 5530
* 6 501
s 5532
= 169 5533
imp 5534 89
all 5535
imp 5536 89
* 1 5533
+ 5538 17
= 127 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
subst 1118 5 225 1202 2959
* 444 971
s 5548
= 7 5549
imp 5550 89
all 5551
imp 5552 89
* 1 5549
+ 5554 5
= 1388 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5553 5560
imp 5561 89
* 1575 501
s 5563
= 7 5564
imp 5565 89
all 5566
imp 5567 89
* 1 5564
+ 5569 5
= 127 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5568 5575
imp 5576 89
= 224 5549
imp 5578 89
all 5579
imp 5580 89
+ 5554 127
= 1388 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
* 1575 1388
s 5590
= 1128 5591
imp 5592 89
all 5593
imp 5594 89
* 1 5591
+ 5596 225
= 3555 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5595 5602
imp 5603 89
= 7 5591
imp 5605 89
all 5606
imp 5607 89
+ 5596 5
= 3555 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5608 5614
imp 5615 89
imp 5616 2660
imp 5604 5617
* 1628 3555
s 5619
= 169 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 17
= 3860 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
= 7 5620
imp 5634 89
all 5635
imp 5636 89
+ 5625 5
= 3860 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5637 5643
imp 5644 89
imp 5645 104
imp 5633 5646
all 5647
* 246 3860
s 5649
= 169 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 17
= 3958 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
= 7 5650
imp 5664 89
all 5665
imp 5666 89
+ 5655 5
= 3958 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5667 5673
imp 5674 89
imp 5675 104
imp 5663 5676
all 5677
all 5678
= 3979 314
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 312 5684
imp 5685 89
= 3979 326
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 325 5691
imp 5692 89
imp 5693 104
imp 5686 5694
all 5695
all 5696
all 5697
spec 339 971 1202
spec 5698 501 5699
spec 5679 225 5700
spec 5648 112 5701
spec 5618 1 5702
mp 5589 5703 1202
mp 5562 5704 1202
subst 5577 112 1 5705 1202
intro 5706
* 6 1388
s 5708
= 169 5709
imp 5710 89
all 5711
imp 5712 89
* 1 5709
+ 5714 17
= 3555 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5713 5720
imp 5721 89
= 1 362
refl 225
law 5724
subst 5723 225 5 5547 5725
subst 5722 5 225 5726 1202
mp 5562 5707 5727
subst 5546 225 5 5547 5728
mp 4873 1202 5729
intro 5730
mp 5460 5531 5731
intro 5732
dne 5733
intro 5734
intro 5735
gen 5736
gen 5737
mp 5228 5458 5738
intro 5739
intro 5740
mp 5250 1202 1202
intro 5742
intro 5743
mp 5252 1202 5744
intro 5745
dne 5746
mp 5250 5741 5747
intro 5748
mp 5246 1202 1202
intro 5750
intro 5751
mp 5252 1202 5752
intro 5753
dne 5754
mp 5246 5749 5755
intro 5756
mp 5253 5757 1202
mp 5457 1202 5758
intro 5759
gen 5760
mp 5255 5450 5761
intro 5762
dne 5763
mp 5231 1202 5764
intro 5765
gen 5766
mp 5207 5224 5767
intro 5768
dne 5769
mp 5205 1202 5770
intro 5771
gen 5772
mp 5116 1283 5773
intro 5774
dne 5775
intro 5776
= 25 168
imp 5778 89
all 5779
imp 5780 89
imp 186 108
imp 5781 5782
spec 124 193 5392
spec 5783 17 5784
spec 102 1 1202
mp 102 5785 5786
mp 764 5787 1202
mp 664 5777 5788
intro 5789
intro 5790
gen 5791
mp 5135 5194 5792
mp 5119 5122 5793
intro 5794
intro 5795
intro 5796
gen 5797
gen 5798
gen 5799
gen 5800
mp 914 5106 5801
intro 5802
mp 289 1202 1202
intro 5804
intro 5805
mp 291 1202 5806
intro 5807
dne 5808
+ 5 284
= 5810 127
spec 5387 284 1202
* 5 308
+ 17 5813
= 5814 1
refl 127
law 5816
subst 1228 127 285 1202 5817
spec 3182 284 3183
subst 5815 285 127 5818 5819
mp 5811 5812 5820
intro 5821
mp 5389 1202 5822
intro 5823
gen 5824
mp 288 5809 5825
intro 5826
dne 5827
intro 5828
gen 5829
gen 5830
gen 5831
gen 5832
mp 881 5803 5833
intro 5834
= 7 127
imp 5836 89
all 5837
imp 5838 89
* 6 225
s 5840
* 5841 1
* 5233 17
s 5843
= 5842 5844
imp 5845 89
all 5846
imp 5847 89
imp 5839 5848
all 5849
imp 5850 89
all 5851
imp 204 713
imp 629 5853
all 5854
* 6 362
s 5856
* 5857 1
* 3791 17
s 5859
= 5858 5860
imp 5861 89
all 5862
imp 5863 89
imp 764 5864
all 5865
imp 5866 89
all 5867
imp 5868 89
imp 5855 5869
imp 705 5870
spec 781 17 1202
spec 5871 5 5872
mp 819 5873 1202
mp 826 5874 1202
= 386 5233
imp 5876 89
all 5877
imp 5878 89
+ 5238 112
= 5 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5879 5885
imp 5886 89
imp 947 4873
imp 932 5888
all 5889
all 5890
imp 5891 89
imp 5887 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
* 308 5
s 5898
* 307 225
+ 5900 17
* 5899 5901
+ 225 5902
= 5903 314
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 312 5908
imp 5909 89
* 5260 112
s 5911
* 5259 449
+ 5913 127
* 5912 5914
+ 449 5915
= 5916 845
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 843 5921
imp 5922 89
imp 852 5923
imp 837 5924
all 5925
all 5926
imp 5927 89
imp 5910 5928
imp 5929 89
s 293
* 278 127
+ 5932 5
* 5931 5933
+ 127 5934
spec 5895 5935 1202
= 25 307
imp 5937 89
all 5938
imp 5939 89
imp 121 4031
spec 175 5 1202
spec 5941 278 5942
= 128 307
imp 5944 89
all 5945
imp 5946 89
= 25 127
imp 5948 89
all 5949
imp 5950 89
= 113 225
imp 5952 89
all 5953
imp 5954 89
imp 1875 121
imp 5955 5956
spec 2071 112 2072
spec 5957 278 5958
mp 5951 5959 1202
= 2118 307
imp 5961 89
all 5962
imp 5963 89
= 128 2117
imp 5965 89
all 5966
imp 5967 89
* 51 225
= 1867 5969
imp 5970 89
all 5971
imp 5972 89
+ 5969 1
= 5974 5
imp 5975 89
all 5976
imp 5977 89
imp 5978 1875
imp 5973 5979
spec 2647 2085 2648
spec 5980 278 5981
= 112 2085
spec 2661 2085 2662
= 1 2117
spec 56 112 1202
refl 2085
law 5987
subst 5985 2085 112 5986 5988
mp 5983 5984 5989
mp 5968 5982 5990
= 415 246
imp 5992 89
all 5993
imp 5994 89
= 415 223
imp 5996 89
all 5997
imp 5998 89
= 5974 231
imp 6000 89
all 6001
imp 6002 89
imp 1875 6003
imp 5999 6004
= 415 226
imp 6006 89
all 6007
imp 6008 89
= 2076 521
imp 6010 89
all 6011
imp 6012 89
imp 108 6013
imp 6009 6014
all 6015
spec 2161 168 2162
spec 6016 112 6017
spec 6005 112 6018
spec 419 17 1202
mp 5995 6019 6020
mp 1952 6021 2733
mp 5964 5991 6022
mp 5947 5960 6023
mp 5940 5943 6024
mp 312 1202 6025
* 1 5933
+ 6027 127
* 6028 279
+ 6029 5
= 5935 6030
spec 5905 6028 1202
s 796
* 6033 5901
+ 225 6034
* 1 5901
+ 6036 225
* 6037 308
+ 6038 17
= 6035 6039
* 5233 1
s 6041
* 5232 362
+ 6043 5
* 6042 6044
+ 362 6045
* 1 6044
+ 6047 362
* 6048 5233
+ 6049 5
= 6046 6050
all 6051
* 5260 1
s 6053
* 5259 17
+ 6055 5
* 6054 6056
+ 17 6057
* 1 6056
+ 6059 17
* 6060 5260
+ 6061 5
= 6058 6062
all 6063
all 6064
spec 794 278 1202
spec 6065 127 6066
spec 6052 5 6067
spec 6040 1 6068
mp 6031 6032 6069
intro 6070
mp 5907 6026 6071
intro 6072
mp 5910 1202 6073
* 839 1
= 6075 5915
imp 6076 89
all 6077
imp 6078 89
* 4369 1
= 6080 5
imp 6081 89
all 6082
imp 6083 89
+ 501 5
= 6085 4406
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 4405 6090
imp 6091 89
imp 6084 6092
imp 4413 6093
+ 6043 112
* 5844 6095
= 169 4415
imp 6097 89
all 6098
imp 6099 89
+ 4420 17
= 971 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6100 6106
imp 6107 89
* 4415 1
= 6109 5
imp 6110 89
all 6111
imp 6112 89
+ 971 5
= 6114 6101
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6100 6119
imp 6120 89
imp 6113 6121
imp 6108 6122
all 6123
= 169 5001
imp 6125 89
all 6126
imp 6127 89
+ 5006 17
= 1388 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6128 6134
imp 6135 89
* 5001 1
= 6137 5
imp 6138 89
all 6139
imp 6140 89
+ 1388 5
= 6142 6129
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6128 6147
imp 6148 89
imp 6141 6149
imp 6136 6150
all 6151
all 6152
= 3555 314
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 312 6158
imp 6159 89
+ 3555 5
= 6161 314
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 312 6166
imp 6167 89
imp 800 6168
imp 6160 6169
all 6170
all 6171
all 6172
spec 814 362 1202
spec 6173 225 6174
spec 6153 5 6175
spec 6124 1 6176
spec 6094 6096 6177
mp 852 6178 1202
= 6075 5912
imp 6180 89
all 6181
imp 6182 89
* 444 449
s 6184
* 6185 127
s 6186
= 6080 6187
imp 6188 89
all 6189
imp 6190 89
* 6187 5
= 6080 6192
imp 6193 89
all 6194
imp 6195 89
imp 6191 6196
= 6109 17
imp 6198 89
all 6199
imp 6200 89
= 6109 69
imp 6202 89
all 6203
imp 6204 89
imp 6201 6205
all 6206
spec 649 5841 1202
spec 6207 5844 6208
spec 6197 6095 6209
= 7 362
imp 6211 89
all 6212
imp 6213 89
* 6 449
s 6215
* 6216 1
= 6217 6187
imp 6218 89
all 6219
imp 6220 89
imp 6214 6221
spec 6222 5 1202
mp 837 6223 1202
mp 6183 6210 6224
mp 6079 6179 6225
intro 6226
intro 6227
gen 6228
gen 6229
mp 5927 6074 6230
intro 6231
mp 5930 5936 6232
intro 6233
mp 5897 1202 6234
intro 6235
gen 6236
mp 5852 5875 6237
intro 6238
dne 6239
intro 6240
intro 6241
intro 6242
gen 6243
gen 6244
gen 6245
gen 6246
mp 876 5835 6247
intro 6248
mp 312 1202 1202
intro 6250
intro 6251
mp 320 1202 6252
intro 6253
dne 6254
mp 312 1202 6255
mp 318 1202 1202
intro 6257
intro 6258
mp 320 1202 6259
intro 6260
dne 6261
+ 362 17
= 6263 5880
imp 6264 89
all 6265
imp 6266 89
= 6041 17
imp 6268 89
all 6269
+ 449 112
+ 5265 127
= 6271 6272
imp 6273 89
all 6274
imp 6275 89
* 8 5233
+ 6277 112
= 6263 6278
spec 6274 8 1202
* 18 5260
+ 6281 127
= 2483 6282
* 5 5233
+ 6284 112
= 1 449
refl 362
law 6287
subst 6286 362 6285 1202 6288
* 17 5260
+ 6290 127
+ 6291 1
= 6292 6282
* 5260 5
= 1 6294
refl 6041
law 6296
subst 6295 6041 17 1202 6297
subst 1107 17 6041 6298 2036
+ 6291 6294
= 6300 1
* 127 225
* 1 6302
* 5 6302
+ 590 112
+ 6304 6305
+ 5 6306
+ 2358 6307
+ 6303 6308
+ 1 6309
= 1 6282
= 6282 1
+ 6304 590
+ 5 6313
+ 2358 6314
+ 6303 6315
+ 1 6316
+ 6317 112
* 225 362
* 5 6319
* 17 6319
* 17 362
+ 6321 6322
+ 17 6323
+ 363 6324
+ 6320 6325
+ 5 6326
+ 6327 127
= 6328 1
+ 6316 112
+ 1 6330
+ 6326 127
+ 5 6332
= 6333 8
= 6332 1
+ 6315 112
+ 6303 6336
+ 6325 127
+ 6320 6338
+ 6320 1
= 6339 6340
= 6338 1
+ 6314 112
+ 2358 6343
+ 6324 127
+ 363 6345
+ 363 1
= 6346 6347
= 6345 1
+ 6313 112
+ 5 6350
+ 6323 127
+ 17 6352
= 6353 25
+ 6323 1
+ 6322 1
+ 6321 6356
= 6355 6357
* 362 449
* 112 6359
+ 6360 5
+ 6361 1
+ 6360 8
= 6362 6363
all 6364
spec 23 6304 1202
spec 6365 590 6366
spec 6358 112 6367
refl 6351
law 6369
subst 6354 6350 6306 6368 6370
+ 6324 1
+ 17 6355
= 6372 6373
+ 112 8
= 159 6375
all 6376
spec 23 5 1202
spec 6377 6313 6378
spec 6374 112 6379
subst 6349 6351 6307 6371 6380
refl 6344
law 6382
subst 6348 6343 6307 6381 6383
+ 6325 1
+ 363 6372
= 6385 6386
* 17 449
+ 6388 5
+ 6389 1
+ 6388 8
= 6390 6391
all 6392
spec 23 2358 1202
spec 6393 6314 6394
spec 6387 112 6395
subst 6342 6344 6308 6384 6396
refl 6337
law 6398
subst 6341 6336 6308 6397 6399
+ 6326 1
+ 6320 6385
= 6401 6402
* 17 6359
+ 6404 5
+ 6405 1
+ 6404 8
= 6406 6407
all 6408
spec 23 6303 1202
spec 6409 6315 6410
spec 6403 112 6411
subst 6335 6337 6309 6400 6412
refl 6331
law 6414
subst 6334 6330 6309 6413 6415
+ 6327 1
+ 5 6401
= 6417 6418
spec 23 1 1202
spec 22 6316 6420
spec 6419 112 6421
subst 6329 6331 6310 6416 6422
= 6282 2432
= 6281 1
+ 6302 225
+ 51 6426
* 13 6427
+ 5 17
+ 6319 362
+ 51 6430
* 6429 6431
= 6432 1
+ 6303 2358
+ 1 6434
+ 6435 6314
+ 6320 363
+ 5 6437
+ 6438 6324
= 6439 1
+ 6434 6314
+ 1 6441
+ 6437 6324
+ 5 6443
= 6444 8
+ 6437 1
+ 6320 6347
= 6446 6447
spec 6409 2358 6410
spec 6448 6314 6449
refl 6442
law 6451
subst 6445 6441 6316 6450 6452
+ 6438 1
+ 5 6446
= 6454 6455
spec 22 6434 6420
spec 6456 6314 6457
subst 6440 6442 6317 6453 6458
* 1 6427
* 5 6427
+ 6460 6461
* 5 6431
* 17 6431
+ 6463 6464
= 6465 1
+ 6435 6461
+ 6438 6464
= 6468 6454
= 6464 1
* 5 6426
+ 2822 6471
* 17 6430
+ 1904 6473
= 6474 1
+ 5 6471
+ 17 6473
= 6477 25
+ 6319 1
* 17 6479
+ 6321 70
= 6480 6481
* 112 8
+ 148 638
= 6483 6484
all 6485
spec 74 5 1202
spec 6486 6302 6487
spec 6482 225 6488
refl 6476
law 6490
subst 6478 6471 6313 6489 6491
+ 1 6473
= 6474 6493
spec 53 5 1202
refl 6472
law 6496
subst 6494 2822 5 6495 6497
subst 6475 6476 6314 6492 6498
* 17 415
+ 1904 70
= 6500 6501
spec 6486 51 6487
spec 6502 6426 6503
subst 6470 6472 6314 6499 6504
refl 6467
law 6506
subst 6469 6461 6314 6505 6507
+ 1 6464
= 6465 6509
= 6463 1
* 1 6426
+ 52 6512
* 5 6430
+ 2822 6514
= 6515 1
+ 1 6512
+ 5 6514
= 6518 8
* 5 6479
+ 6320 59
= 6520 6521
spec 73 6302 2841
spec 6522 225 6523
refl 6517
law 6525
subst 6519 6512 6434 6524 6526
+ 1 6514
= 6515 6528
refl 6513
law 6530
subst 6529 52 1 2828 6531
subst 6516 6517 6435 6527 6532
spec 2840 6426 2842
subst 6511 6513 6435 6533 6534
refl 6462
law 6536
subst 6510 6460 6435 6535 6537
subst 6466 6467 6436 6508 6538
* 6429 1
+ 59 70
= 6540 6541
spec 80 1 1202
spec 79 5 6543
spec 6542 6427 6544
subst 6433 6462 6436 6539 6545
subst 6433 6436 6317 6459 6546
* 13 5233
* 6429 5260
= 6549 6540
= 5260 1
+ 6426 51
+ 6430 51
= 6553 1
+ 51 225
+ 6302 6555
+ 6319 415
+ 51 6479
= 6557 6558
+ 6359 8
+ 6359 1
+ 5 6561
= 6560 6562
all 6563
spec 34 6302 1202
spec 6564 51 6565
spec 6559 225 6566
+ 225 51
+ 6302 6568
+ 362 51
+ 6319 6570
= 6571 6479
+ 1 362
= 1974 6573
spec 15 225 1202
spec 6574 51 6575
refl 6569
law 6577
subst 6572 6568 6555 6576 6578
+ 6430 1
+ 6319 1974
= 6580 6581
+ 6359 5
+ 6583 1
= 6584 6560
all 6585
spec 23 6302 1202
spec 6586 225 6587
spec 6582 51 6588
subst 6554 6569 6556 6579 6589
subst 6554 6556 6427 6567 6590
s 6426
= 1 6553
+ 6426 0
s 6594
+ 6430 0
s 6596
= 6597 193
add0 6426
law 6599
refl 6595
law 6601
subst 6598 6594 6426 6600 6602
addS 6426 0
law 6604
subst 6554 6595 6592 6603 6605
refl 6552
law 6607
subst 6593 6552 6592 6606 6608
= 5260 193
= 5259 1
+ 51 127
* 6612 225
* 6555 362
= 6614 1
+ 225 6302
spec 6574 6302 6575
+ 5969 6302
* 51 362
+ 6619 6319
+ 1 6319
= 6620 6621
spec 56 225 1202
refl 6618
law 6624
subst 6622 5969 225 6623 6625
* 6555 1
+ 55 2471
= 6627 6628
* 3176 1
+ 55 59
= 6630 6631
all 6632
spec 80 51 1202
spec 6633 127 6634
spec 6629 225 6635
subst 6615 6618 6616 6626 6636
subst 6615 6616 6426 6617 6637
* 1 362
= 5259 6639
= 226 1
+ 127 51
+ 1 225
= 1867 6643
spec 15 127 1202
spec 6644 51 6645
= 1 6568
= 6568 1
+ 127 0
s 6649
+ 225 0
s 6651
= 6652 193
add0 127
law 6654
refl 6650
law 6656
subst 6653 6649 127 6655 6657
addS 127 0
law 6659
subst 6648 6650 223 6658 6660
refl 6642
law 6662
subst 6647 6642 223 6661 6663
subst 6641 6642 6612 6646 6664
refl 5232
law 6666
subst 6640 223 6612 6665 6667
subst 6611 6613 6426 6638 6668
refl 5233
law 6670
subst 6610 5232 6426 6669 6671
subst 6551 6592 6552 6609 6672
subst 6551 6552 6427 6591 6673
refl 6548
law 6675
subst 6550 5233 6427 6674 6676
= 6281 5265
spec 3182 1 3183
refl 6277
law 6680
subst 6678 8 13 6679 6681
subst 6425 6548 6428 6677 6682
subst 6425 6428 6317 6547 6683
refl 6278
law 6685
subst 6424 6277 6317 6684 6686
subst 6312 6318 6310 6423 6687
subst 6311 6278 6310 6688 6686
+ 6307 6435
+ 6322 127
+ 6321 6691
+ 17 6692
+ 6693 6438
= 6694 1
+ 2358 6306
+ 6303 6696
+ 1 6697
+ 5 6698
+ 363 6692
+ 6320 6700
+ 5 6701
+ 17 6702
= 6703 1
+ 5 6697
+ 1 6705
+ 17 6701
+ 5 6707
= 6708 8
= 6707 1
+ 5 6696
+ 6303 6711
+ 17 6700
+ 6320 6713
= 6714 6340
+ 17 6347
+ 363 25
= 6716 6717
+ 5 113
= 6375 6719
all 6720
spec 34 5 1202
spec 6721 2358 6722
spec 6718 6306 6723
refl 6712
law 6725
subst 6715 6711 6308 6724 6726
+ 17 6340
+ 6320 25
= 6728 6729
spec 6721 6303 6722
spec 6730 6696 6731
subst 6710 6712 6309 6727 6732
refl 6706
law 6734
subst 6709 6705 6309 6733 6735
spec 6721 1 6722
spec 32 6697 6737
subst 6704 6706 6310 6736 6738
+ 6306 6435
+ 5 6740
+ 6692 6438
+ 17 6742
= 6743 25
= 6742 1
+ 2358 6305
+ 6303 6746
+ 1 6747
+ 6304 6748
+ 363 6691
+ 6320 6750
+ 5 6751
+ 6321 6752
= 6753 1
+ 6304 6747
+ 1 6755
+ 6321 6751
+ 5 6757
= 6758 8
= 6757 1
+ 6304 6746
+ 6303 6761
+ 6321 6750
+ 6320 6763
= 6764 6340
+ 6321 6347
+ 6321 1
+ 363 6767
= 6766 6768
+ 6360 1
+ 5 6770
= 6363 6771
all 6772
spec 34 6304 1202
spec 6773 2358 6774
spec 6769 6305 6775
refl 6762
law 6777
subst 6765 6761 6696 6776 6778
+ 6321 6340
+ 6320 6767
= 6780 6781
spec 6773 6303 6774
spec 6782 6746 6783
subst 6760 6762 6697 6779 6784
refl 6756
law 6786
subst 6759 6755 6697 6785 6787
+ 6321 8
+ 5 6767
= 6789 6790
spec 6773 1 6774
spec 6791 6747 6792
subst 6754 6756 6698 6788 6793
+ 6305 6435
+ 6304 6795
+ 6691 6438
+ 6321 6797
= 6798 6767
= 6797 1
+ 2358 112
+ 6303 6801
+ 1 6802
+ 590 6803
+ 363 127
+ 6320 6805
+ 5 6806
+ 6322 6807
= 6808 1
+ 590 6802
+ 1 6810
+ 6322 6806
+ 5 6812
= 6813 8
= 6812 1
+ 590 6801
+ 6303 6816
+ 6322 6805
+ 6320 6818
= 6819 6340
+ 6322 6347
+ 363 6356
= 6821 6822
+ 3322 8
+ 3322 1
+ 5 6825
= 6824 6826
all 6827
spec 34 590 1202
spec 6828 2358 6829
spec 6823 112 6830
refl 6817
law 6832
subst 6820 6816 6746 6831 6833
+ 6322 6340
+ 6320 6356
= 6835 6836
spec 6828 6303 6829
spec 6837 6801 6838
subst 6815 6817 6747 6834 6839
refl 6811
law 6841
subst 6814 6810 6747 6840 6842
+ 6322 8
+ 5 6356
= 6844 6845
spec 6828 1 6829
spec 6846 6802 6847
subst 6809 6811 6748 6843 6848
+ 112 6435
+ 590 6850
+ 127 6438
+ 6322 6852
= 6853 6356
= 6852 1
+ 112 6434
+ 1 6856
+ 127 6437
+ 5 6858
= 6859 8
= 6858 1
+ 112 2358
+ 6303 6862
+ 127 363
+ 6320 6864
= 6865 6340
spec 2448 2358 2449
refl 6863
law 6868
subst 6866 6862 6801 6867 6869
+ 127 6340
+ 6320 128
= 6871 6872
+ 225 8
+ 5 1867
= 6874 6875
all 6876
spec 34 112 1202
spec 6877 6303 6878
spec 6873 2358 6879
subst 6861 6863 6802 6870 6880
refl 6857
law 6882
subst 6860 6856 6802 6881 6883
+ 127 8
+ 5 128
= 6885 6886
spec 6877 1 6878
spec 6887 6434 6888
subst 6855 6857 6803 6884 6889
refl 6851
law 6891
subst 6854 6850 6803 6890 6892
+ 6691 1
+ 6322 128
= 6894 6895
+ 3322 5
+ 6897 1
= 6898 6824
all 6899
spec 23 590 1202
spec 6900 112 6901
spec 6896 6435 6902
subst 6800 6851 6804 6893 6903
subst 6800 6804 6748 6849 6904
refl 6796
law 6906
subst 6799 6795 6748 6905 6907
+ 6692 1
+ 6321 6894
= 6909 6910
spec 6365 6305 6366
spec 6911 6435 6912
subst 6745 6796 6749 6908 6913
subst 6745 6749 6698 6794 6914
refl 6741
law 6916
subst 6744 6740 6698 6915 6917
+ 6693 1
+ 17 6909
= 6919 6920
spec 6377 6306 6378
spec 6921 6435 6922
subst 6695 6741 6699 6918 6923
subst 6695 6699 6310 6739 6924
+ 6307 6041
+ 6693 6294
= 6927 6919
= 6294 1
* 6427 1
* 6431 5
= 6931 1
* 6426 1
+ 55 6933
* 6430 5
+ 343 6935
= 6936 1
+ 1 6933
+ 5 6935
= 6939 8
= 6935 1
* 6302 1
+ 6942 2471
* 6319 5
+ 6944 2706
= 6945 1
+ 6303 2471
+ 6320 2706
= 6948 6340
* 362 1
= 6950 6639
spec 66 225 1202
spec 6951 1 6952
refl 6947
law 6954
subst 6949 2471 2358 6953 6955
+ 1 2706
= 6945 6957
= 6944 1
* 127 2358
* 225 363
= 6961 1
* 2335 225
* 590 1
* 5 2471
= 6964 6965
spec 86 1 1202
spec 85 127 6967
spec 6966 225 6968
* 2434 225
* 1966 362
= 6971 6639
= 2471 2358
spec 66 127 1202
spec 6973 1 6974
refl 6970
law 6976
subst 6972 2434 2335 6975 6977
= 1 6971
* 1966 1
* 225 59
= 6980 6981
* 2706 1
* 362 59
= 6983 6984
all 6985
spec 86 127 1202
spec 6986 1 6987
spec 6982 225 6988
subst 6979 6970 6960 6989 6977
subst 6962 6970 6963 6978 6990
subst 6962 6963 6303 6969 6991
* 127 2471
* 225 2706
= 6994 2471
refl 6993
law 6996
subst 6995 2471 2358 6953 6997
* 6319 1
* 225 6950
= 6999 7000
spec 6986 225 6987
spec 7001 1 7002
subst 6959 6993 6960 6998 7003
subst 6959 6960 6303 6992 7004
refl 6943
law 7006
subst 6958 6942 6303 7005 7007
subst 6946 6947 6434 6956 7008
* 6430 1
+ 6999 6950
= 7010 7011
* 6583 1
* 6359 1
+ 7014 59
= 7013 7015
all 7016
spec 80 6302 1202
spec 7017 225 7018
spec 7012 1 7019
subst 6941 6943 6434 7009 7020
refl 6938
law 7022
subst 6940 6933 6434 7021 7023
+ 1 6935
= 6936 7025
refl 6934
law 7027
subst 7026 55 1 3238 7028
subst 6937 6938 6435 7024 7029
* 6431 1
+ 55 7010
= 7031 7032
spec 6633 6426 6634
spec 7033 1 7034
subst 6932 6934 6435 7030 7035
= 6294 64
subst 7037 5233 6427 6674 6297
subst 6929 6930 6435 7036 7038
refl 6926
law 7040
subst 6928 6041 6435 7039 7041
+ 1 6294
= 6300 7043
= 6291 1
= 6291 2432
= 6290 1
= 6290 70
refl 6284
law 7049
subst 7048 5233 6427 6674 7050
subst 7047 6461 6314 6505 7051
refl 6285
law 7053
subst 7046 6284 6314 7052 7054
subst 7045 6343 6307 6381 7055
+ 6285 6041
refl 7057
law 7058
subst 7044 6285 6307 7056 7059
subst 6301 6926 6690 7042 7060
subst 6301 6690 6310 6925 7061
subst 6301 6310 6278 6689 7062
subst 6293 6041 17 6299 7063
subst 6283 6285 362 6289 7064
mp 6279 6280 7065
intro 7066
mp 6276 1202 7067
intro 7068
gen 7069
mp 6270 1202 7070
intro 7071
dne 7072
mp 6267 1202 7073
intro 7074
gen 7075
mp 317 6262 7076
intro 7077
dne 7078
mp 805 6256 7079
intro 7080
intro 7081
intro 7082
gen 7083
gen 7084
gen 7085
gen 7086
gen 7087
mp 815 6249 7088
intro 7089
+ 1855 17
* 915 7091
+ 112 7092
= 7093 1
* 5 112
* 1 7095
* 1 2429
* 112 112
* 17 7098
* 1 7099
+ 17 2429
+ 5 7101
+ 7100 7102
+ 7097 7103
+ 7096 7104
+ 64 7105
* 5 7091
+ 7107 112
* 7108 223
+ 7109 17
= 1 7110
= 7110 1
+ 7100 7101
+ 7097 7113
+ 7096 7114
+ 64 7115
+ 7116 5
* 5 17
* 5 3493
* 5 3239
* 127 127
* 112 7121
* 5 7122
+ 112 3239
+ 7123 7124
+ 7120 7125
+ 7119 7126
+ 7118 7127
+ 7128 17
= 7129 1
+ 7115 5
+ 64 7131
+ 7127 17
+ 7118 7133
+ 7118 1
= 7134 7135
= 7133 1
+ 7114 5
+ 7096 7138
+ 7126 17
+ 7119 7140
+ 7119 1
= 7141 7142
= 7140 1
+ 7113 5
+ 7097 7145
+ 7125 17
+ 7120 7147
+ 7120 1
= 7148 7149
= 7147 1
+ 7101 5
+ 7100 7152
+ 7124 17
+ 7123 7154
+ 7123 1
= 7155 7156
= 7154 1
+ 5 2429
+ 17 7159
+ 112 25
+ 17 113
= 7161 7162
all 6887
spec 34 17 1202
spec 7164 5 7165
spec 7163 2429 7166
+ 2429 5
+ 17 7168
+ 3239 17
+ 112 7170
= 7171 113
+ 3239 1
+ 1 3239
= 7173 7174
spec 15 2429 1202
spec 7175 5 7176
refl 7169
law 7178
subst 7172 7168 7159 7177 7179
+ 7124 1
+ 112 7173
= 7181 7182
+ 4733 1
= 7184 6885
all 7185
spec 23 17 1202
spec 7186 2429 7187
spec 7183 5 7188
subst 7158 7169 7160 7180 7189
subst 7158 7160 7102 7167 7190
refl 7153
law 7192
subst 7157 7152 7102 7191 7193
+ 7125 1
+ 7123 7181
= 7195 7196
* 225 225
* 127 7198
* 17 7199
+ 7200 5
+ 7201 1
+ 7200 8
= 7202 7203
all 7204
spec 23 7100 1202
spec 7205 7101 7206
spec 7197 5 7207
subst 7151 7153 7103 7194 7208
refl 7146
law 7210
subst 7150 7145 7103 7209 7211
+ 7126 1
+ 7120 7195
= 7213 7214
* 17 6302
+ 7216 5
+ 7217 1
+ 7216 8
= 7218 7219
all 7220
spec 23 7097 1202
spec 7221 7113 7222
spec 7215 5 7223
subst 7144 7146 7104 7212 7224
refl 7139
law 7226
subst 7143 7138 7104 7225 7227
+ 7127 1
+ 7119 7213
= 7229 7230
* 17 1021
+ 7232 5
+ 7233 1
+ 7232 8
= 7234 7235
all 7236
spec 23 7096 1202
spec 7237 7114 7238
spec 7231 5 7239
subst 7137 7139 7105 7228 7240
refl 7132
law 7242
subst 7136 7131 7105 7241 7243
+ 7128 1
+ 7118 7229
= 7245 7246
+ 7168 1
+ 2429 8
= 7248 7249
all 7250
spec 23 64 1202
spec 7251 7115 7252
spec 7247 5 7253
subst 7130 7132 7106 7244 7254
= 7110 42
= 7109 1
+ 7097 17
+ 64 7258
* 7259 2444
+ 7120 112
+ 7118 7261
* 7262 6612
= 7263 1
+ 64 7096
+ 7265 7114
+ 7118 7119
+ 7267 1
+ 7118 7142
= 7268 7269
spec 7251 7096 7252
spec 7270 7114 7271
* 64 2444
* 7258 2444
+ 7273 7274
* 7118 6612
* 7261 6612
+ 7276 7277
= 7278 1
+ 7265 7274
+ 7267 7277
= 7281 7268
= 7277 1
+ 7097 7100
+ 7284 7101
+ 7120 7123
+ 7286 1
+ 7120 7156
= 7287 7288
spec 7221 7100 7222
spec 7289 7101 7290
* 7097 2444
* 17 2444
+ 7292 7293
* 7120 6612
* 112 6612
+ 7295 7296
= 7297 1
+ 7284 7293
+ 7286 7296
= 7300 7287
= 7296 1
+ 1904 2429
+ 1882 3239
= 7304 7174
refl 7303
law 7306
subst 7305 1904 17 1913 7307
* 112 415
+ 1882 638
= 7309 7310
* 127 8
+ 1953 2434
= 7312 7313
all 7314
spec 74 17 1202
spec 7315 51 7316
spec 7311 112 7317
subst 7302 7303 7101 7308 7318
refl 7299
law 7320
subst 7301 7293 7101 7319 7321
+ 1 7296
= 7297 7323
= 7295 1
* 7097 51
* 7097 112
+ 7326 7327
* 7120 51
* 7120 127
+ 7329 7330
= 7331 1
+ 7097 7327
+ 7120 7330
= 7334 7149
= 7330 1
* 2429 112
* 1 7337
* 3239 127
* 5 7339
= 7340 59
* 3239 1
* 112 2434
= 7342 7343
* 1953 1
* 127 59
= 7345 7346
all 7347
spec 86 17 1202
spec 7348 112 7349
spec 7344 112 7350
refl 7338
law 7352
subst 7341 7337 7099 7351 7353
* 7120 1
* 5 7342
= 7355 7356
spec 85 2429 6967
spec 7357 112 7358
subst 7336 7338 7100 7354 7359
refl 7333
law 7361
subst 7335 7327 7100 7360 7362
+ 1 7330
= 7331 7364
spec 53 7097 1202
refl 7328
law 7367
subst 7365 7326 7097 7366 7368
subst 7332 7333 7284 7363 7369
* 7120 415
+ 7329 7355
= 7371 7372
* 7216 8
* 7216 5
* 7216 1
+ 7375 7376
= 7374 7377
all 7378
spec 74 7097 1202
spec 7379 51 7380
spec 7373 112 7381
subst 7325 7328 7284 7370 7382
refl 7294
law 7384
subst 7324 7292 7284 7383 7385
subst 7298 7299 7285 7322 7386
* 7261 1
+ 7355 638
= 7388 7389
* 7217 1
+ 7376 59
= 7391 7392
all 7393
spec 80 7097 1202
spec 7394 17 7395
spec 7390 2444 7396
subst 7283 7294 7285 7387 7397
subst 7283 7285 7114 7291 7398
refl 7280
law 7400
subst 7282 7274 7114 7399 7401
+ 1 7277
= 7278 7403
= 7276 1
* 64 51
* 64 112
+ 7406 7407
* 7118 51
* 7118 127
+ 7409 7410
= 7411 1
+ 64 7407
+ 7118 7410
= 7414 7135
* 7118 1
* 5 70
= 7416 7417
spec 85 5 6967
spec 7418 112 7419
refl 7413
law 7421
subst 7415 7407 7096 7420 7422
+ 1 7410
= 7411 7424
spec 53 64 1202
refl 7408
law 7427
subst 7425 7406 64 7426 7428
subst 7412 7413 7265 7423 7429
* 7118 415
+ 7409 7416
= 7431 7432
* 2429 8
* 2429 5
* 2429 1
+ 7435 7436
= 7434 7437
all 7438
spec 74 64 1202
spec 7439 51 7440
spec 7433 112 7441
subst 7405 7408 7265 7430 7442
refl 7275
law 7444
subst 7404 7273 7265 7443 7445
subst 7279 7280 7266 7402 7446
* 7262 1
+ 7416 7388
= 7448 7449
* 7168 1
+ 7436 59
= 7451 7452
all 7453
spec 80 64 1202
spec 7454 7258 7455
spec 7450 2444 7456
subst 7264 7275 7266 7447 7457
subst 7264 7266 7116 7272 7458
* 7259 246
* 7262 223
= 7461 7448
= 223 1
spec 2448 51 2449
= 1 6642
= 6642 1
= 6650 193
add0 112
law 7468
refl 2493
law 7470
subst 7467 2492 112 7469 7471
addS 112 0
law 7473
subst 7466 2493 246 7472 7474
refl 2487
law 7476
subst 7465 2487 246 7475 7477
subst 7463 2487 2444 7464 7478
refl 7460
law 7480
subst 7462 246 2444 7479 7481
* 1 223
= 7109 7483
= 7108 1
+ 64 7097
+ 7486 17
+ 7118 7120
+ 7488 1
+ 7118 7149
= 7489 7490
spec 7251 7097 7252
spec 7491 17 7492
= 7108 2483
= 7107 1
* 1 7159
* 5 25
+ 7118 59
= 7497 7498
spec 73 5 2841
spec 7499 2429 7500
= 7107 59
= 7091 1
= 7091 42
refl 784
law 7505
subst 7504 694 2429 2437 7506
subst 7503 7168 7159 7177 7507
refl 787
law 7509
subst 7502 784 7159 7508 7510
subst 7495 7496 7486 7501 7511
refl 788
law 7513
subst 7494 787 7486 7512 7514
subst 7485 7487 7259 7493 7515
refl 789
law 7517
subst 7484 788 7259 7516 7518
subst 7257 7460 7260 7482 7519
subst 7257 7260 7116 7459 7520
refl 790
law 7522
subst 7256 789 7116 7521 7523
subst 7112 7117 7106 7255 7524
subst 7111 790 7106 7525 7523
+ 7100 7159
+ 7097 7527
+ 7096 7528
+ 64 7529
+ 17 7530
+ 17 3239
+ 7123 7532
+ 7120 7533
+ 7119 7534
+ 7118 7535
+ 112 7536
= 7537 1
+ 17 7529
+ 64 7539
+ 112 7535
+ 7118 7541
= 7542 7135
= 7541 1
+ 17 7528
+ 7096 7545
+ 112 7534
+ 7119 7547
= 7548 7142
= 7547 1
+ 17 7527
+ 7097 7551
+ 112 7533
+ 7120 7553
= 7554 7149
= 7553 1
+ 7100 7160
+ 112 7532
+ 7123 7558
= 7559 7156
refl 7557
law 7561
subst 7560 7160 7102 7167 7562
+ 112 7156
+ 7123 113
= 7564 7565
spec 7164 7100 7165
spec 7566 7159 7567
subst 7556 7557 7103 7563 7568
refl 7552
law 7570
subst 7555 7551 7103 7569 7571
+ 112 7149
+ 7120 113
= 7573 7574
spec 7164 7097 7165
spec 7575 7527 7576
subst 7550 7552 7104 7572 7577
refl 7546
law 7579
subst 7549 7545 7104 7578 7580
+ 112 7142
+ 7119 113
= 7582 7583
spec 7164 7096 7165
spec 7584 7528 7585
subst 7544 7546 7105 7581 7586
refl 7540
law 7588
subst 7543 7539 7105 7587 7589
+ 112 7135
+ 7118 113
= 7591 7592
spec 7164 64 7165
spec 7593 7529 7594
subst 7538 7540 7106 7590 7595
= 7093 113
= 7092 1
+ 1 548
+ 51 7599
* 7600 7159
+ 5 2514
+ 51 7602
* 7603 7532
= 7604 1
+ 7096 7284
+ 64 7606
+ 7159 7607
+ 7119 7286
+ 7118 7609
+ 7532 7610
= 7611 1
+ 7100 2429
+ 7097 7613
+ 7096 7614
+ 64 7615
+ 5 7616
+ 7123 3239
+ 7120 7618
+ 7119 7619
+ 7118 7620
+ 17 7621
= 7622 1
+ 5 7615
+ 64 7624
+ 17 7620
+ 7118 7626
= 7627 7135
= 7626 1
+ 5 7614
+ 7096 7630
+ 17 7619
+ 7119 7632
= 7633 7142
= 7632 1
+ 5 7613
+ 7097 7636
+ 17 7618
+ 7120 7638
= 7639 7149
+ 17 7156
+ 7123 25
= 7641 7642
spec 6721 7100 6722
spec 7643 2429 7644
refl 7637
law 7646
subst 7640 7636 7527 7645 7647
+ 17 7149
+ 7120 25
= 7649 7650
spec 6721 7097 6722
spec 7651 7613 7652
subst 7635 7637 7528 7648 7653
refl 7631
law 7655
subst 7634 7630 7528 7654 7656
+ 17 7142
+ 7119 25
= 7658 7659
spec 6721 7096 6722
spec 7660 7614 7661
subst 7629 7631 7529 7657 7662
refl 7625
law 7664
subst 7628 7624 7529 7663 7665
+ 17 7135
+ 7118 25
= 7667 7668
spec 6721 64 6722
spec 7669 7615 7670
subst 7623 7625 7530 7666 7671
+ 2429 7607
+ 5 7673
+ 3239 7610
+ 17 7675
= 7676 25
= 7675 1
+ 2429 7606
+ 64 7679
+ 3239 7609
+ 7118 7681
= 7682 7135
= 7681 1
+ 2429 7284
+ 7096 7685
+ 3239 7286
+ 7119 7687
= 7688 7142
= 7687 1
+ 2429 7100
+ 7097 7691
+ 3239 7123
+ 7120 7693
= 7694 7149
spec 7175 7100 7176
refl 7692
law 7697
subst 7695 7691 7613 7696 7698
+ 3239 7149
+ 7120 7173
= 7700 7701
+ 6302 8
+ 6302 1
+ 5 7704
= 7703 7705
all 7706
spec 34 2429 1202
spec 7707 7097 7708
spec 7702 7100 7709
subst 7690 7692 7614 7699 7710
refl 7686
law 7712
subst 7689 7685 7614 7711 7713
+ 3239 7142
+ 7119 7173
= 7715 7716
spec 7707 7096 7708
spec 7717 7284 7718
subst 7684 7686 7615 7714 7719
refl 7680
law 7721
subst 7683 7679 7615 7720 7722
+ 3239 7135
+ 7118 7173
= 7724 7725
spec 7707 64 7708
spec 7726 7606 7727
subst 7678 7680 7616 7723 7728
refl 7674
law 7730
subst 7677 7673 7616 7729 7731
+ 7532 1
+ 17 7173
= 7733 7734
spec 6377 2429 6378
spec 7735 7607 7736
subst 7612 7674 7617 7732 7737
subst 7612 7617 7530 7672 7738
* 51 7159
* 7599 7159
+ 7740 7741
* 51 7532
* 7602 7532
+ 7743 7744
= 7745 1
+ 7159 7741
+ 7532 7744
= 7748 7733
= 7744 1
+ 7096 7100
+ 7486 7751
+ 7119 7123
+ 7488 7753
= 7754 1
+ 7097 7751
+ 64 7756
+ 7120 7753
+ 7118 7758
= 7759 7135
+ 7120 7142
+ 7119 7149
= 7761 7762
+ 7216 1
+ 5 7764
= 7219 7765
all 7766
spec 34 7097 1202
spec 7767 7096 7768
spec 7763 7100 7769
refl 7757
law 7771
subst 7760 7756 7606 7770 7772
spec 7491 7751 7492
subst 7755 7757 7607 7773 7774
* 548 7159
+ 7496 7776
* 5 7532
* 2514 7532
+ 7778 7779
= 7780 1
+ 7486 7776
+ 7488 7779
= 7783 7489
= 7779 1
* 548 5
* 548 2429
+ 7786 7787
* 2514 17
* 2514 3239
+ 7789 7790
= 7791 1
+ 7096 7787
+ 7119 7790
= 7794 7142
= 7790 1
* 112 2429
* 1 7797
* 127 3239
* 5 7799
= 7800 59
= 7799 1
* 694 112
* 1855 127
= 7804 2335
refl 7803
law 7806
subst 7805 694 2429 2437 7807
= 1 7804
* 1855 1
* 127 638
= 7810 7811
all 6982
spec 86 112 1202
spec 7813 17 7814
spec 7812 112 7815
subst 7809 7803 7797 7816 7807
subst 7802 7803 7337 7808 7817
subst 7802 7337 7099 7351 7818
refl 7798
law 7820
subst 7801 7797 7099 7819 7821
* 2514 1
* 5 2434
= 7823 7824
spec 85 112 6967
spec 7825 2429 7826
subst 7796 7798 7100 7822 7827
refl 7793
law 7829
subst 7795 7787 7100 7828 7830
+ 1 7790
= 7791 7832
= 7789 1
* 1 148
* 5 146
= 7836 59
spec 2435 5 2436
refl 7835
law 7839
subst 7837 148 7095 7838 7840
spec 7825 5 7826
subst 7834 7835 7096 7841 7842
refl 7788
law 7844
subst 7833 7786 7096 7843 7845
subst 7792 7793 7751 7831 7846
* 2514 25
+ 7789 7823
= 7848 7849
* 2524 8
* 2524 5
* 2524 1
+ 7852 7853
= 7851 7854
all 7855
spec 74 548 1202
spec 7856 5 7857
spec 7850 2429 7858
subst 7785 7788 7751 7847 7859
refl 7782
law 7861
subst 7784 7776 7751 7860 7862
+ 1 7779
= 7780 7864
refl 7777
law 7866
subst 7865 7496 7486 7501 7867
subst 7781 7782 7752 7863 7868
* 7602 1
+ 59 7823
= 7870 7871
spec 79 548 6543
spec 7872 7159 7873
subst 7750 7777 7752 7869 7874
subst 7750 7752 7607 7775 7875
refl 7747
law 7877
subst 7749 7741 7607 7876 7878
+ 1 7744
= 7745 7880
= 7743 1
* 51 2429
+ 343 7883
* 51 3239
+ 2075 7885
= 7886 1
+ 5 7883
+ 17 7885
= 7889 25
spec 56 2429 1202
refl 7888
law 7892
subst 7890 7883 2429 7891 7893
+ 1 7885
= 7886 7895
refl 7884
law 7897
subst 7896 343 5 2105 7898
subst 7887 7888 7159 7894 7899
* 51 25
+ 2075 55
= 7901 7902
* 51 8
+ 343 55
= 7904 7905
all 7906
spec 74 51 1202
spec 7907 5 7908
spec 7903 2429 7909
subst 7882 7884 7159 7900 7910
refl 7742
law 7912
subst 7881 7740 7159 7911 7913
subst 7746 7747 7608 7879 7914
* 7603 1
+ 55 7870
= 7916 7917
spec 6633 7599 6634
spec 7918 7159 7919
subst 7605 7742 7608 7915 7920
subst 7605 7608 7530 7739 7921
* 7600 784
* 7603 7091
= 7924 7916
refl 7923
law 7926
subst 7925 784 7159 7508 7927
* 1 7091
= 7092 7929
= 915 1
+ 7599 51
+ 7602 51
= 7933 1
+ 51 548
+ 1 7935
+ 5 415
+ 51 8
= 7937 7938
spec 34 1 1202
spec 33 51 7940
spec 7939 548 7941
+ 548 51
+ 1 7943
+ 2514 51
+ 5 7945
= 7946 8
+ 1 2514
= 2515 7948
spec 15 548 1202
spec 7949 51 7950
refl 7944
law 7952
subst 7947 7943 7935 7951 7953
+ 7602 1
+ 5 2515
= 7955 7956
spec 22 548 6420
spec 7957 51 7958
subst 7934 7944 7936 7954 7959
subst 7934 7936 7600 7942 7960
s 7599
= 1 7933
+ 7599 0
s 7964
+ 7602 0
s 7966
= 7967 193
add0 7599
law 7969
refl 7965
law 7971
subst 7968 7964 7599 7970 7972
addS 7599 0
law 7974
subst 7934 7965 7962 7973 7975
refl 7932
law 7977
subst 7963 7932 7962 7976 7978
= 915 193
= 231 1
* 2444 1
* 6612 5
= 7983 1
+ 55 638
+ 343 1953
= 7986 1
+ 1 638
+ 5 1953
= 7989 8
spec 2435 1 2436
refl 7988
law 7992
subst 7990 638 548 7991 7993
+ 1 1953
= 7986 7995
refl 7985
law 7997
subst 7996 55 1 3238 7998
subst 7987 7988 7599 7994 7999
* 6612 1
+ 55 2434
= 8001 8002
spec 6633 112 6634
spec 8003 1 8004
subst 7984 7985 7599 8000 8005
= 231 64
refl 251
law 8008
subst 8007 246 2444 7479 8009
subst 7981 7982 7599 8006 8010
refl 783
law 8012
subst 7980 251 7599 8011 8013
subst 7931 7962 7932 7979 8014
subst 7931 7932 7600 7961 8015
refl 785
law 8017
subst 7930 783 7600 8016 8018
subst 7598 7923 7601 7928 8019
subst 7598 7601 7530 7922 8020
refl 786
law 8022
subst 7597 785 7530 8021 8023
subst 7094 7531 7106 7596 8024
subst 7094 7106 790 7526 8025
gen 8026
gen 8027
gen 8028
gen 8029
mp 795 7090 8030
intro 8031
imp 764 5848
all 8033
imp 8034 89
all 8035
imp 8036 89
imp 204 8037
all 8038
spec 8038 1 1202
mp 92 8040 2912
intro 8041
imp 263 5848
all 8043
imp 8044 89
all 8045
imp 8046 89
imp 219 8047
imp 8038 8048
all 8049
= 7 0
imp 8051 89
all 8052
imp 8053 89
imp 8054 773
all 8055
imp 8056 89
all 8057
imp 8058 89
imp 97 8059
ind 8038
* 6 112
s 8062
* 8063 1
* 279 0
s 8065
= 8064 8066
imp 8067 89
all 8068
imp 8069 89
imp 8054 8070
all 8071
spec 8057 0 1202
spec 181 1 1202
imp 97 186
imp 361 8075
= 386 17
imp 8077 89
all 8078
imp 8079 89
imp 108 3776
imp 8080 8081
all 8082
spec 125 193 1202
spec 8083 0 8084
spec 8076 1 8085
mp 8054 8086 1202
mp 97 8087 2283
mp 180 8074 8088
intro 8089
dne 8090
intro 8091
gen 8092
mp 8072 8073 8093
intro 8094
intro 8095
mp 8060 8061 8096
spec 5783 5 5784
mp 102 8098 5786
mp 219 8099 1202
mp 204 1202 8100
= 7 223
imp 8102 89
all 8103
imp 8104 89
* 5260 17
s 8106
= 5858 8107
imp 8108 89
all 8109
imp 8110 89
imp 8105 8111
all 8112
imp 8113 89
all 8114
imp 8115 89
* 725 5
= 8117 6042
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
* 839 5
= 8124 6054
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 5839 8131
imp 1952 8132
imp 5258 8133
imp 2146 8134
imp 1627 5308
imp 629 8136
all 8137
* 934 5
s 6080
= 8139 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 219 8147
imp 5389 8148
imp 8138 8149
imp 5304 8150
all 8151
= 415 449
imp 8153 89
all 8154
imp 8155 89
= 59 501
imp 8157 89
all 8158
imp 8159 89
imp 709 8160
imp 629 8161
all 8162
* 966 5
* 4514 1
s 8165
= 8164 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 219 8173
imp 720 8174
imp 8163 8175
imp 8156 8176
all 8177
all 8178
spec 741 112 1202
spec 8179 17 8180
spec 8152 17 8181
spec 8135 5 8182
mp 705 8183 1202
mp 716 8184 1202
mp 1948 8185 1993
mp 988 8186 1202
= 7 226
imp 8188 89
all 8189
imp 8190 89
* 6185 17
s 8192
= 6217 8193
imp 8194 89
all 8195
imp 8196 89
imp 8191 8197
all 8198
imp 8199 89
all 8200
imp 8201 89
= 7 444
imp 8203 89
all 8204
imp 8205 89
* 5533 1
* 5564 17
s 8208
= 8207 8209
imp 8210 89
all 8211
imp 8212 89
imp 8206 8213
all 8214
imp 8215 89
all 8216
imp 8217 89
* 127 8193
+ 8219 17
* 6185 8220
s 8221
= 6217 8222
imp 8223 89
all 8224
imp 8225 89
imp 8191 8226
all 8227
* 17 6042
+ 8229 1
spec 8216 8230 1202
* 966 1
= 8232 5
imp 8233 89
all 8234
imp 8235 89
s 6294
* 5912 8237
* 112 8237
+ 8239 5
* 5260 8240
s 8241
= 1 8222
* 6185 1
s 8244
* 127 8245
+ 8246 1
* 6185 8247
s 8248
* 6187 8245
= 8249 8250
* 5564 1
s 8252
* 5 8253
+ 8254 1
* 5564 8255
s 8256
* 5564 5
s 8258
* 8259 8253
= 8257 8260
all 8261
spec 752 5260 1202
spec 8262 112 8263
spec 8251 5 8264
refl 8242
law 8266
subst 8243 8242 8238 8265 8267
imp 1203 89
* 6187 8193
= 6217 8270
imp 8271 89
all 8272
imp 8273 89
* 5564 225
s 8275
= 8232 8276
imp 8277 89
all 8278
imp 8279 89
* 8276 5
= 8232 8281
imp 8282 89
all 8283
imp 8284 89
imp 8280 8285
= 6137 17
imp 8287 89
all 8288
imp 8289 89
= 6137 69
imp 8291 89
all 8292
imp 8293 89
imp 8290 8294
all 8295
* 193 362
s 8297
spec 649 8298 1202
spec 8296 5912 8299
spec 8286 8237 8300
= 7 225
imp 8302 89
all 8303
imp 8304 89
= 8207 8276
imp 8306 89
all 8307
imp 8308 89
imp 6214 8309
spec 8310 1 1202
spec 210 1 1202
spec 209 127 8312
spec 652 1 1202
spec 651 127 8314
mp 8191 8315 1202
mp 1227 8313 8316
mp 8269 8317 1202
mp 8305 8311 8318
mp 6221 8301 8319
mp 8274 1202 8320
intro 8321
* 5564 112
s 8323
* 8276 8324
= 8207 8325
imp 8326 89
all 8327
imp 8328 89
subst 3002 1 127 1202 2289
* 444 501
s 8331
* 8332 1
= 8333 5
imp 8334 89
all 8335
imp 8336 89
* 8237 5912
= 1 8270
* 6187 1
* 1 6187
= 8340 8341
spec 66 5912 1202
spec 8342 8237 8343
refl 8238
law 8345
subst 8339 8238 8338 8344 8346
* 4484 1
= 8348 8193
imp 8349 89
all 8350
imp 8351 89
= 8333 8324
imp 8353 89
all 8354
imp 8355 89
* 8324 5
= 8333 8357
imp 8358 89
all 8359
imp 8360 89
imp 8356 8361
* 1575 971
s 8363
* 8364 1
= 8365 17
imp 8366 89
all 8367
imp 8368 89
= 8365 69
imp 8370 89
all 8371
imp 8372 89
imp 8369 8373
all 8374
spec 649 4455 1202
spec 8375 8237 8376
spec 8362 5912 8377
* 4455 17
= 8379 8237
spec 8350 17 1202
mp 8380 8381 1202
intro 8382
mp 8352 8378 8383
subst 8337 8338 8238 8347 8384
subst 8329 127 1 8330 8385
mp 8274 1202 8386
intro 8387
mp 8269 8322 8388
intro 8389
dne 8390
subst 8236 8238 8242 8268 8391
intro 8392
gen 8393
mp 8228 8231 8394
intro 8395
mp 8218 1202 8396
intro 8397
gen 8398
mp 8120 1202 8399
intro 8400
dne 8401
mp 8202 1202 8402
intro 8403
gen 8404
mp 8123 8187 8405
intro 8406
dne 8407
mp 8116 1202 8408
intro 8409
gen 8410
mp 8036 8101 8411
intro 8412
dne 8413
intro 8414
intro 8415
gen 8416
mp 8050 8097 8417
mp 8039 8042 8418
intro 8419
intro 8420
gen 8421
gen 8422
mp 782 8032 8423
intro 8424
s 148
* 17 8426
+ 8427 5
* 112 8428
s 8429
= 8430 1
* 17 17
* 5 8432
* 1 8433
+ 3292 7118
+ 8434 8435
+ 51 8436
s 694
* 8438 8426
= 1 8439
= 8439 1
+ 51 7118
+ 51 3292
* 8442 8443
+ 51 2429
+ 51 7095
* 8445 8446
= 8447 1
+ 8434 7118
+ 8443 8449
* 5 7099
+ 8451 2429
+ 8446 8452
= 8453 1
+ 3292 8449
+ 51 8455
+ 7095 8452
+ 51 8457
= 8458 415
+ 8451 1
+ 7095 8460
+ 7095 1
+ 8451 8462
= 8461 8463
+ 3493 8
+ 3493 1
+ 5 8466
= 8465 8467
all 8468
spec 34 3292 1202
spec 8469 8434 8470
spec 8464 7118 8471
refl 8456
law 8473
subst 8459 8455 8436 8472 8474
+ 8446 1
+ 51 8462
= 8476 8477
+ 3176 1
= 8479 7938
all 8480
spec 23 51 1202
spec 8481 3292 8482
spec 8478 8449 8483
subst 8454 8456 8437 8475 8484
* 51 8443
* 7118 8443
+ 8486 8487
* 51 8446
* 2429 8446
+ 8489 8490
= 8491 1
+ 8443 8487
+ 8446 8490
= 8494 8476
= 8490 1
+ 7118 8434
+ 2429 1
+ 1 2429
= 8498 8499
spec 15 7118 1202
spec 8500 8434 8501
* 7118 3292
+ 7409 8503
* 2429 51
* 2429 7095
+ 8505 8506
= 8507 1
+ 7118 8503
+ 2429 8506
= 8510 8498
= 8506 1
* 1 8432
* 5 8513
* 5 7098
* 17 8515
= 8516 1
* 64 8432
spec 7418 8432 7419
* 59 8432
* 69 7098
* 1 7098
= 8521 8522
= 70 3292
spec 66 5 1202
spec 8524 1 8525
refl 8520
law 8527
subst 8523 59 64 8526 8528
= 1 8521
* 148 1
* 112 59
= 8531 8532
all 8533
spec 86 5 1202
spec 8534 1 8535
spec 84 8432 8536
subst 8530 8520 8514 8537 8528
subst 8517 8520 8518 8529 8538
subst 8517 8518 8434 8519 8539
* 17 3292
* 5 8541
* 112 7095
* 17 8543
= 8544 70
= 8543 1
* 3292 17
* 7095 1
* 5 638
= 8548 8549
spec 85 17 6967
spec 8550 17 8551
* 70 17
* 148 112
= 8554 548
= 638 548
spec 66 17 1202
spec 8556 1 8557
refl 8553
law 8559
subst 8555 70 3292 8558 8560
= 1 8554
spec 7348 1 7349
spec 8533 17 8563
subst 8562 8553 8541 8564 8560
subst 8546 8553 8547 8561 8565
subst 8546 8547 8513 8552 8566
refl 8542
law 8568
subst 8545 8541 8513 8567 8569
* 17 638
= 7436 8571
spec 8534 17 8535
spec 8572 3292 8573
subst 8512 8542 8514 8570 8574
subst 8512 8514 8434 8540 8575
refl 8509
law 8577
subst 8511 8503 8434 8576 8578
+ 1 8506
= 8507 8580
spec 53 7118 1202
refl 8504
law 8583
subst 8581 7409 7118 8582 8584
subst 8508 8509 8497 8579 8585
* 2429 415
+ 8505 7436
= 8587 8588
* 3239 8
* 3239 5
+ 8591 7342
= 8590 8592
all 8593
spec 74 7118 1202
spec 8594 51 8595
spec 8589 3292 8596
subst 8496 8504 8497 8586 8597
subst 8496 8497 8449 8502 8598
refl 8493
law 8600
subst 8495 8487 8449 8599 8601
+ 1 8490
= 8491 8603
= 8489 1
* 51 51
* 51 3292
+ 8606 8607
* 51 7095
+ 8606 8609
= 8610 1
+ 51 8607
+ 51 8609
= 8613 415
spec 56 3292 1202
refl 8612
law 8616
subst 8614 8607 3292 8615 8617
+ 1 8609
= 8610 8619
spec 56 51 1202
refl 8608
law 8622
subst 8620 8606 51 8621 8623
subst 8611 8612 8443 8618 8624
* 51 415
+ 8606 55
= 8626 8627
spec 7907 51 7908
spec 8628 3292 8629
subst 8605 8608 8443 8625 8630
refl 8488
law 8632
subst 8604 8486 8443 8631 8633
subst 8492 8493 8450 8602 8634
* 8445 1
+ 55 7436
= 8636 8637
spec 6633 7118 6634
spec 8638 8443 8639
subst 8448 8488 8450 8635 8640
subst 8448 8450 8437 8485 8641
* 8442 743
* 8445 8426
= 8644 8636
= 8426 1
+ 3292 51
+ 1 7095
= 8462 8648
spec 15 3292 1202
spec 8649 51 8650
s 3292
+ 7095 51
= 1 8653
= 8653 1
+ 3292 0
s 8656
+ 7095 0
s 8658
= 8659 193
add0 3292
law 8661
refl 8657
law 8663
subst 8660 8656 3292 8662 8664
addS 3292 0
law 8666
subst 8655 8657 8652 8665 8667
refl 8647
law 8669
subst 8654 8647 8652 8668 8670
= 8426 193
refl 743
law 8673
subst 8672 70 3292 8558 8674
subst 8646 8652 8647 8671 8675
subst 8646 8647 8443 8651 8676
refl 8643
law 8678
subst 8645 743 8443 8677 8679
* 1 8426
= 8439 8681
= 8438 1
+ 7118 51
spec 8500 51 8501
s 7118
+ 2429 51
= 1 8687
= 8687 1
+ 7118 0
s 8690
+ 2429 0
s 8692
= 8693 193
add0 7118
law 8695
refl 8691
law 8697
subst 8694 8690 7118 8696 8698
addS 7118 0
law 8700
subst 8689 8691 8686 8699 8701
refl 8684
law 8703
subst 8688 8684 8686 8702 8704
= 8438 193
spec 8556 5 8557
refl 748
law 8708
subst 8706 69 7118 8707 8709
subst 8683 8686 8684 8705 8710
subst 8683 8684 8442 8685 8711
refl 749
law 8713
subst 8682 748 8442 8712 8714
subst 8441 8643 8444 8680 8715
subst 8441 8444 8437 8642 8716
subst 8440 749 8437 8717 8714
+ 8436 51
+ 7095 2429
+ 8451 8720
+ 8721 51
= 8722 1
+ 51 8435
+ 8434 8724
+ 8451 415
+ 51 8460
= 8726 8727
* 17 7122
+ 8729 8
+ 8729 1
+ 5 8731
= 8730 8732
all 8733
spec 34 8434 1202
spec 8734 51 8735
spec 8728 8435 8736
+ 8435 51
+ 8434 8738
+ 8720 51
+ 8451 8740
= 8741 8460
= 8740 1
+ 3292 8442
+ 7095 415
= 8745 8477
spec 8469 51 8470
spec 8746 7118 8747
+ 3292 8684
+ 7095 8687
= 8750 8462
refl 8749
law 8752
subst 8751 8684 8442 8685 8753
+ 8720 1
+ 7095 8498
= 8755 8756
+ 3493 5
+ 8758 1
= 8759 8465
all 8760
spec 23 3292 1202
spec 8761 7118 8762
spec 8757 51 8763
subst 8743 8749 8744 8754 8764
subst 8743 8744 8724 8748 8765
refl 8739
law 8767
subst 8742 8738 8724 8766 8768
+ 8721 1
+ 8451 8755
= 8770 8771
+ 8729 5
+ 8773 1
= 8774 8730
all 8775
spec 23 8434 1202
spec 8776 8435 8777
spec 8772 51 8778
subst 8723 8739 8725 8769 8779
subst 8723 8725 8437 8737 8780
s 8436
= 1 8722
+ 8436 0
s 8784
+ 8721 0
s 8786
= 8787 193
add0 8436
law 8789
refl 8785
law 8791
subst 8788 8784 8436 8790 8792
addS 8436 0
law 8794
subst 8723 8785 8782 8793 8795
refl 8719
law 8797
subst 8783 8719 8782 8796 8798
= 8430 193
= 8429 1
* 1 7118
+ 8802 5
+ 1 8803
* 17 8804
* 5 2429
+ 8806 17
+ 5 8807
* 112 8808
= 8809 1
* 17 8803
+ 70 8811
* 112 8807
+ 148 8813
= 8814 1
+ 3292 8811
+ 7095 8813
= 8817 8462
= 8813 1
* 17 8802
+ 8820 69
* 112 8806
+ 8822 694
= 8823 1
+ 8434 69
+ 8451 694
= 8826 8460
refl 8825
law 8828
subst 8827 69 7118 8707 8829
+ 1 694
= 8823 8831
= 8822 1
* 17 7118
* 1 8834
* 5 7797
= 8836 59
= 7797 1
* 7118 17
spec 8572 17 8573
* 69 17
= 7803 548
refl 8841
law 8843
subst 8842 69 7118 8707 8844
= 1 7803
* 694 1
* 112 70
= 8847 8848
spec 7348 5 7349
spec 8849 17 8850
subst 8846 8841 8834 8851 8844
subst 8838 8841 8839 8845 8852
subst 8838 8839 8433 8840 8853
refl 8835
law 8855
subst 8837 8834 8433 8854 8856
* 3292 7118
spec 8550 7118 8551
* 70 7118
* 148 2429
= 8861 7097
refl 8860
law 8863
subst 8862 70 3292 8558 8864
= 1 8861
spec 8533 7118 8563
subst 8866 8860 8820 8867 8864
subst 8833 8860 8858 8865 8868
subst 8833 8858 8835 8859 8869
subst 8833 8835 8434 8857 8870
refl 8821
law 8872
subst 8832 8820 8434 8871 8873
subst 8824 8825 8449 8830 8874
+ 8806 1
* 112 8876
+ 8822 638
= 8877 8878
spec 7315 8802 7316
spec 8879 5 8880
subst 8819 8821 8449 8875 8881
refl 8816
law 8883
subst 8818 8811 8449 8882 8884
+ 1 8813
= 8814 8886
refl 8812
law 8888
subst 8887 70 3292 8558 8889
subst 8815 8816 8455 8885 8890
spec 7315 1 7316
spec 6485 8803 8892
subst 8810 8812 8455 8891 8893
subst 8810 8455 8436 8472 8894
= 8429 638
= 8428 1
+ 8803 1
+ 8807 5
= 8899 1
+ 8802 13
+ 8806 8
+ 5 8876
= 8902 8903
* 17 3239
+ 8905 8
+ 8905 1
+ 5 8907
= 8906 8908
all 8909
spec 34 8802 1202
spec 8910 1 8911
spec 8904 5 8912
+ 8802 8
+ 8806 18
= 8915 8876
refl 8914
law 8917
subst 8916 8 13 6679 8918
+ 8807 1
+ 8806 25
= 8920 8921
+ 8905 5
+ 8923 1
= 8924 8906
all 8925
spec 23 8802 1202
spec 8926 5 8927
spec 8922 1 8928
subst 8900 8914 8901 8919 8929
subst 8900 8901 8804 8913 8930
= 8428 13
= 8427 1
* 5 8443
* 17 8446
= 8935 1
+ 5 8802
spec 3182 8802 3183
* 5 3292
+ 2822 8939
* 17 7095
+ 1904 8941
= 8942 1
+ 5 8939
+ 17 8941
= 8945 25
= 8941 1
* 64 17
spec 7418 17 7419
* 59 17
* 69 112
= 8951 548
refl 8950
law 8953
subst 8952 59 64 8526 8954
= 1 8951
spec 84 17 8536
subst 8956 8950 8939 8957 8954
subst 8947 8950 8948 8955 8958
subst 8947 8948 8802 8949 8959
refl 8944
law 8961
subst 8946 8939 8802 8960 8962
+ 1 8941
= 8942 8964
refl 8940
law 8966
subst 8965 2822 5 6495 8967
subst 8943 8944 8937 8963 8968
spec 6502 3292 6503
subst 8936 8940 8937 8969 8970
subst 8936 8937 8803 8938 8971
= 8427 70
refl 744
law 8974
subst 8973 743 8443 8677 8975
subst 8933 8934 8803 8972 8976
refl 745
law 8978
subst 8932 744 8803 8977 8979
subst 8897 8898 8804 8931 8980
refl 746
law 8982
subst 8896 745 8804 8981 8983
subst 8801 8805 8436 8895 8984
refl 747
law 8986
subst 8800 746 8436 8985 8987
subst 8431 8782 8719 8799 8988
subst 8431 8719 8437 8781 8989
subst 8431 8437 749 8718 8990
gen 8991
gen 8992
gen 8993
mp 753 8425 8994
intro 8995
* 3791 5
* 4455 1
s 8998
= 8997 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
= 58 225
imp 9007 89
all 9008
spec 5257 193 1202
spec 419 1 1202
mp 419 9010 9011
= 113 127
imp 9013 89
all 9014
imp 9015 89
imp 885 186
imp 5110 9017
spec 8083 17 8084
spec 9018 112 9019
+ 193 5
= 9021 17
spec 762 5 1202
+ 6 17
= 9024 1
+ 51 13
+ 168 5
= 1 9027
= 9027 1
+ 2442 5
= 9030 1
+ 51 18
= 9032 415
refl 7938
law 9034
subst 9033 8 13 6679 9035
+ 2442 1
+ 51 25
= 9037 9038
spec 8481 5 8482
spec 9039 1 9040
subst 9031 7938 9026 9036 9041
= 9027 13
refl 7
law 9044
subst 9043 6 3176 3201 9045
subst 9029 8479 9026 9042 9046
subst 9028 7 9026 9047 9045
+ 415 5
spec 8481 1 8482
spec 8480 5 9050
= 9024 42
= 6 1
+ 1 51
spec 15 1 1202
spec 14 51 9055
= 1 3181
= 3181 1
+ 1 0
s 9059
= 3188 193
add0 1
law 9062
refl 9060
law 9064
subst 9061 9059 1 9063 9065
addS 1 0
law 9067
subst 9058 9060 193 9066 9068
refl 9054
law 9070
subst 9057 9054 193 9069 9071
subst 9053 9054 415 9056 9072
refl 9021
law 9074
subst 9052 193 415 9073 9075
subst 9025 9049 9026 9051 9076
subst 9025 9026 7 9048 9077
subst 9025 7 17 1202 9078
mp 9022 9023 9079
intro 9080
mp 764 9020 9081
mp 9016 9082 1202
mp 5839 9012 9083
* 5411 5
s 8348
= 9085 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
* 3791 1
* 3790 3790
* 3790 9095
s 9096
= 9094 9097
imp 9098 89
all 9099
= 415 3790
imp 9101 89
all 9102
imp 9103 89
spec 692 721 1202
= 415 231
imp 9106 89
all 9107
imp 9108 89
imp 629 9109
imp 5999 9110
spec 636 168 1202
spec 9111 225 9112
mp 5995 9113 6020
mp 5304 9114 1202
mp 9104 9105 9115
* 226 501
s 9117
* 9118 5
s 8333
= 9119 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
* 223 17
* 223 5410
* 9128 9129
+ 9130 5
* 5411 9131
= 9132 9086
imp 9133 89
all 9134
imp 9135 89
* 246 3790
* 1129 9137
+ 9138 1
spec 9125 9139 1202
* 3791 9139
* 4455 9138
s 9142
= 9141 9143
spec 9134 9138 1202
= 9132 1
* 3791 9138
+ 9147 9094
* 5411 9130
+ 9149 9085
= 9150 1
+ 9147 9097
* 5410 5410
* 5410 9153
s 9154
+ 9149 9155
= 9156 1
* 838 9138
s 9158
+ 9147 9159
* 4368 9130
s 9161
+ 9149 9162
= 9163 1
+ 3791 838
* 9165 9138
s 9166
+ 5411 4368
* 9168 9130
s 9169
* 1 9130
s 9171
= 9170 9172
= 1 4484
= 4484 1
+ 246 168
* 9176 362
s 9177
+ 223 246
* 9179 449
s 9180
= 9181 1
+ 3790 838
s 9183
= 1 9168
+ 5411 1
+ 5410 1
s 9187
= 9186 9188
spec 11 3790 1202
spec 9189 838 9190
refl 9165
law 9192
subst 9185 9165 9184 9191 9193
= 9181 193
* 9179 1
+ 234 251
= 9196 9197
+ 226 5
* 9199 1
* 226 1
+ 9201 59
= 9200 9202
all 9203
spec 80 246 1202
spec 9204 168 9205
spec 9198 362 9206
refl 9178
law 9208
subst 9195 9177 9183 9207 9209
subst 9182 9184 9165 9194 9210
* 1 449
s 9212
= 4484 9213
+ 246 17
s 9215
= 1 9179
addS 246 17
law 9218
refl 9176
law 9220
subst 9217 9176 9216 9219 9221
= 226 193
+ 223 112
= 1 9224
refl 9215
law 9226
subst 9225 9215 127 1202 9227
refl 223
law 9229
subst 9223 127 9215 9228 9230
subst 6641 9216 9176 9222 9231
refl 4455
law 9233
subst 9214 223 9176 9232 9234
subst 9175 9178 9165 9211 9235
subst 9174 4455 9165 9236 9234
refl 9167
law 9238
subst 9173 9165 4455 9237 9239
+ 9147 9158
s 9241
+ 9149 9161
s 9243
= 9244 193
= 1 9169
* 9168 1
* 5411 1
* 4368 1
+ 9248 9249
= 9247 9250
+ 9118 5
* 9252 1
* 9118 1
+ 9254 59
= 9253 9255
all 9256
spec 80 3791 1202
spec 9257 838 9258
spec 9251 9138 9259
refl 9166
law 9261
subst 9246 9166 9241 9260 9262
refl 9242
law 9264
subst 9245 9241 9166 9263 9265
addS 9147 9158
law 9267
subst 9164 9242 9167 9266 9268
subst 9164 9167 9143 9240 9269
+ 9149 193
= 9156 9271
= 1 9161
= 9161 1
* 168 1129
* 362 9137
* 9275 9276
* 449 9129
* 1 9278
= 9279 9154
* 246 9128
= 1 9281
= 9281 1
* 168 5
* 246 9284
* 246 17
* 223 9286
= 9287 234
refl 9285
law 9289
subst 9288 9284 362 1202 9290
+ 8806 7095
+ 7118 9292
+ 5 9293
= 1 9287
= 9287 1
+ 5 7118
* 2444 9297
* 6612 7101
= 9299 1
+ 9297 9292
+ 7101 1
+ 17 8498
= 9302 9303
spec 6377 7118 6378
spec 9304 9292 9305
* 51 9297
* 112 9297
+ 9307 9308
* 51 7101
* 127 7101
+ 9310 9311
= 9312 1
+ 9297 9308
+ 7101 9311
= 9315 9302
= 9311 1
+ 7095 8806
+ 1 3493
= 8466 9319
spec 15 7095 1202
spec 9320 8806 9321
* 112 7118
+ 148 9323
* 127 2429
+ 146 9325
= 9326 1
+ 7095 9323
+ 3493 9325
= 9329 8466
= 9325 1
* 5 694
* 17 1855
= 9333 70
refl 9332
law 9335
subst 9334 694 2429 2437 9336
* 7095 17
* 3493 1
* 17 2434
= 9339 9340
spec 8534 112 8535
spec 9341 17 9342
* 148 17
* 146 112
= 9345 548
refl 9344
law 9347
subst 9346 148 7095 7838 9348
= 1 9345
* 146 1
* 127 70
= 9351 9352
spec 7813 5 7814
spec 9353 17 9354
subst 9350 9344 9323 9355 9348
subst 9331 9344 9338 9349 9356
subst 9331 9338 9332 9343 9357
subst 9331 9332 8806 9337 9358
refl 9328
law 9360
subst 9330 9323 8806 9359 9361
+ 1 9325
= 9326 9363
refl 9324
law 9365
subst 9364 148 7095 7838 9366
subst 9327 9328 9318 9362 9367
* 127 25
+ 146 2434
= 9369 9370
spec 2474 5 2475
spec 9371 7118 9372
subst 9317 9324 9318 9368 9373
subst 9317 9318 9292 9322 9374
refl 9314
law 9376
subst 9316 9308 9292 9375 9377
+ 1 9311
= 9312 9379
= 9310 1
* 51 7118
+ 343 9382
+ 2075 7883
= 9384 1
+ 5 9382
+ 17 7883
= 9387 25
spec 56 7118 1202
refl 9386
law 9390
subst 9388 9382 7118 9389 9391
+ 1 7883
= 9384 9393
refl 9383
law 9395
subst 9394 343 5 2105 9396
subst 9385 9386 9297 9392 9397
spec 7903 7118 7909
subst 9381 9383 9297 9398 9399
refl 9309
law 9401
subst 9380 9307 9297 9400 9402
subst 9313 9314 9301 9378 9403
spec 8003 9297 8004
subst 9300 9309 9301 9404 9405
subst 9300 9301 9294 9306 9406
* 2444 9284
* 6612 9286
= 9409 8001
= 9286 1
* 2442 5
* 2444 17
= 9413 1
+ 343 69
+ 2075 694
= 9416 1
+ 5 69
+ 17 694
= 9419 25
refl 9418
law 9421
subst 9420 69 7118 8707 9422
= 9416 8831
refl 9415
law 9425
subst 9424 343 5 2105 9426
subst 9417 9418 9297 9423 9427
= 7982 7985
spec 6633 17 6634
spec 9429 5 9430
subst 9414 9415 9297 9428 9431
= 9286 3292
refl 9284
law 9434
subst 9433 168 2442 2506 9435
subst 9411 9412 9297 9432 9436
refl 9408
law 9438
subst 9410 9284 9297 9437 9439
* 1 9286
= 9287 9441
subst 9442 246 2444 7479 9290
subst 9296 9408 9298 9440 9443
subst 9296 9298 9294 9407 9444
subst 9295 9285 9294 9445 9290
+ 5 7095
* 2442 9447
+ 17 3493
* 2444 9449
= 9450 1
+ 7118 8806
+ 9447 9452
+ 2429 8905
+ 9449 9454
= 9455 1
+ 7095 9452
+ 5 9457
+ 3493 9454
+ 17 9459
= 9460 25
= 9459 1
+ 7118 9318
+ 3493 8905
+ 2429 9464
= 9465 8498
refl 9463
law 9467
subst 9466 9318 9292 9322 9468
+ 3493 8498
+ 2429 8466
= 9470 9471
+ 1021 8
+ 1021 1
+ 5 9474
= 9473 9475
all 9476
spec 34 7095 1202
spec 9477 7118 9478
spec 9472 8806 9479
subst 9462 9463 9293 9469 9480
refl 9458
law 9482
subst 9461 9457 9293 9481 9483
+ 9449 1
+ 17 8466
= 9485 9486
spec 6377 7095 6378
spec 9487 9452 9488
subst 9456 9458 9294 9484 9489
* 51 9447
* 17 9447
+ 9491 9492
* 51 9449
* 112 9449
+ 9494 9495
= 9496 1
+ 9447 9492
+ 9449 9495
= 9499 9485
= 9495 1
+ 69 8941
* 112 3493
+ 694 9503
= 9504 1
+ 7118 8941
+ 2429 9503
= 9507 8498
= 9503 1
* 7118 112
spec 8572 112 8573
* 694 127
= 9512 2335
refl 8951
law 9514
subst 9513 69 7118 8707 9515
= 1 9512
spec 8849 112 8850
subst 9517 8951 8941 9518 9515
subst 9509 8951 9510 9516 9519
subst 9509 9510 8806 9511 9520
refl 9506
law 9522
subst 9508 8941 8806 9521 9523
+ 1 9503
= 9504 9525
refl 9502
law 9527
subst 9526 69 7118 8707 9528
subst 9505 9506 9452 9524 9529
* 112 25
+ 694 638
= 9531 9532
spec 7315 5 7316
spec 9533 7095 9534
subst 9501 9502 9452 9530 9535
refl 9498
law 9537
subst 9500 9492 9452 9536 9538
+ 1 9495
= 9496 9540
= 9494 1
+ 343 8609
* 51 3493
+ 2075 9544
= 9545 1
+ 5 8609
+ 17 9544
= 9548 25
spec 56 7095 1202
refl 9547
law 9551
subst 9549 8609 7095 9550 9552
+ 1 9544
= 9545 9554
refl 9543
law 9556
subst 9555 343 5 2105 9557
subst 9546 9547 9447 9553 9558
spec 7903 7095 7909
subst 9542 9543 9447 9559 9560
refl 9493
law 9562
subst 9541 9491 9447 9561 9563
subst 9497 9498 9453 9539 9564
spec 9429 9447 9430
subst 9451 9493 9453 9565 9566
subst 9451 9453 9294 9490 9567
* 2442 1129
* 2444 9128
= 9570 7982
= 9128 1
* 2444 5
* 6612 17
= 9574 1
+ 343 148
+ 2075 146
= 9577 1
+ 5 148
+ 17 146
= 9580 25
refl 9579
law 9582
subst 9581 148 7095 7838 9583
+ 1 146
= 9577 9585
refl 9576
law 9587
subst 9586 343 5 2105 9588
subst 9578 9579 9447 9584 9589
spec 8003 5 8004
subst 9575 9576 9447 9590 9591
= 9128 3292
refl 1129
law 9594
subst 9593 246 2444 7479 9595
subst 9572 9573 9447 9592 9596
refl 9569
law 9598
subst 9571 1129 9447 9597 9599
* 1 9128
= 9281 9601
refl 9275
law 9603
subst 9602 168 2442 2506 9604
subst 9283 9569 9448 9600 9605
subst 9283 9448 9294 9568 9606
subst 9283 9294 9285 9446 9607
subst 9283 9285 3790 9291 9608
subst 9282 9275 3790 9609 9604
* 5410 1
= 9611 9154
= 1 9278
= 9278 1
* 362 246
* 9615 3790
* 449 223
* 9617 5410
* 1 5410
= 9618 9619
* 449 1
= 9621 9212
spec 66 362 1202
spec 9622 246 9623
refl 9616
law 9625
subst 9620 9615 3790 9624 9626
= 1 9618
* 9617 1
* 449 234
= 9629 9630
* 501 5
* 9632 1
* 501 59
= 9633 9634
all 9635
spec 86 362 1202
spec 9636 246 9637
spec 9631 3790 9638
subst 9628 9616 9276 9639 9626
subst 9614 9616 9095 9627 9640
refl 9276
law 9642
subst 9613 9276 9095 9641 9643
refl 9096
law 9645
subst 9612 9095 9276 9644 9646
subst 9280 3790 9275 9610 9647
* 9128 1
* 4368 9649
* 9281 9621
= 9650 9651
* 4414 59
* 501 1
* 231 9654
= 9653 9655
all 9656
* 226 17
* 9658 59
* 521 70
= 9659 9660
all 9661
all 9662
spec 700 168 1202
spec 9663 362 9664
spec 9657 1129 9665
spec 9652 9137 9666
subst 9274 9277 9096 9648 9667
refl 9158
law 9669
subst 9273 9158 9096 9668 9670
refl 9152
law 9672
subst 9272 9096 9158 9671 9673
subst 9157 9160 9143 9270 9674
+ 9149 1
= 9150 9676
refl 9148
law 9678
subst 9677 9094 9097 1202 9679
subst 9151 9152 9143 9675 9680
+ 9130 1
* 5411 9682
+ 9149 9248
= 9683 9684
* 9118 8
+ 9119 9254
= 9686 9687
all 9688
spec 74 3791 1202
spec 9689 9138 9690
spec 9685 1 9691
subst 9146 9148 9143 9681 9692
mp 9144 9145 9693
intro 9694
mp 9136 9140 9695
intro 9696
mp 9127 1202 9697
intro 9698
gen 9699
mp 9100 9116 9700
intro 9701
dne 9702
mp 9093 1202 9703
intro 9704
gen 9705
mp 9009 9084 9706
intro 9707
dne 9708
mp 9006 1202 9709
intro 9710
gen 9711
mp 218 1202 9712
intro 9713
dne 9714
intro 9715
intro 9716
intro 9717
intro 9718
gen 9719
gen 9720
gen 9721
gen 9722
mp 742 8996 9723
intro 9724
* 1855 69
= 9726 1
* 112 83
* 112 69
* 127 9729
= 9730 1
* 112 7417
* 146 148
= 1 9733
spec 9353 70 9354
refl 696
law 9736
subst 9734 696 9732 9735 9737
= 9730 2434
= 9729 1
* 17 148
= 1 9741
= 9741 1
= 9741 70
refl 7417
law 9745
subst 9744 70 3292 8558 9746
subst 9743 8939 8802 8960 9747
subst 9742 7417 8802 9748 9746
* 17 64
= 9323 1
* 1 69
= 9332 59
refl 9752
law 9754
subst 9753 69 7118 8707 9755
* 3292 5
spec 8550 5 8551
* 70 5
= 9344 3292
refl 9759
law 9761
subst 9760 70 3292 8558 9762
= 1 9344
spec 8533 5 8563
subst 9764 9759 9750 9765 9762
subst 9751 9759 9757 9763 9766
subst 9751 9757 9752 9758 9767
subst 9751 9752 8802 9756 9768
= 9729 638
refl 83
law 9771
subst 9770 59 64 8526 9772
subst 9740 9750 8802 9769 9773
subst 9740 8802 7417 9749 9774
refl 9728
law 9776
subst 9739 83 7417 9775 9777
subst 9731 9732 696 9738 9778
spec 7812 59 7815
subst 9727 9728 696 9779 9780
gen 9781
gen 9782
gen 9783
gen 9784
mp 701 9725 9785
intro 9786
spec 683 1 1202
mp 629 9788 1202
* 168 1
* 17 8432
s 9791
= 9790 9792
imp 9793 89
all 9794
imp 9795 89
s 59
* 6 9797
= 9798 687
spec 9794 9797 1202
s 64
* 193 9801
* 1 1
* 1 9803
s 9804
= 9802 9805
subst 1118 5 193 1202 2959
* 6 5
s 9808
* 4044 9809
= 9810 1
+ 9803 9804
+ 9803 9812
+ 9803 9813
+ 1 9814
+ 1 9815
+ 1 9816
+ 51 9817
+ 51 9818
* 193 193
* 193 9820
s 9821
* 6 6
* 6 9823
s 9824
= 1 9825
= 9825 1
+ 9818 51
+ 685 686
+ 685 9829
+ 685 9830
+ 5 9831
+ 5 9832
+ 5 9833
+ 51 9834
+ 9835 51
= 9836 1
+ 9817 51
+ 51 9838
+ 9834 51
+ 51 9840
= 9841 415
= 9840 1
+ 51 9816
+ 1 9844
spec 7939 9816 7941
+ 9816 51
+ 1 9847
+ 9833 51
+ 5 9849
= 9850 8
= 9849 1
+ 51 9815
+ 1 9853
spec 7939 9815 7941
+ 9815 51
+ 1 9856
+ 9832 51
+ 5 9858
= 9859 8
= 9858 1
+ 51 9814
+ 1 9862
spec 7939 9814 7941
+ 9814 51
+ 1 9865
+ 9831 51
+ 5 9867
= 9868 8
= 9867 1
+ 51 9813
+ 9803 9871
+ 685 415
+ 685 1
+ 51 9874
= 9873 9875
+ 8432 8
+ 8432 1
+ 5 9878
= 9877 9879
all 9880
spec 34 9803 1202
spec 9881 51 9882
spec 9876 9813 9883
+ 9813 51
+ 9803 9885
+ 9830 51
+ 685 9887
= 9888 9874
= 9887 1
+ 51 9812
+ 9803 9891
spec 9876 9812 9883
+ 9812 51
+ 9803 9894
+ 9829 51
+ 685 9896
= 9897 9874
= 9896 1
+ 51 9804
+ 9803 9900
spec 9876 9804 9883
+ 9804 51
+ 9803 9903
+ 686 51
+ 685 9905
= 9906 9874
+ 686 1
+ 1 686
= 9908 9909
spec 15 9804 1202
spec 9910 51 9911
refl 9904
law 9913
subst 9907 9903 9900 9912 9914
+ 9829 1
+ 685 9908
= 9916 9917
+ 8432 5
+ 9919 1
= 9920 9877
all 9921
spec 23 9803 1202
spec 9922 9804 9923
spec 9918 51 9924
subst 9899 9904 9901 9915 9925
subst 9899 9901 9891 9902 9926
refl 9895
law 9928
subst 9898 9894 9891 9927 9929
+ 9830 1
+ 685 9916
= 9931 9932
spec 9922 9812 9923
spec 9933 51 9934
subst 9890 9895 9892 9930 9935
subst 9890 9892 9871 9893 9936
refl 9886
law 9938
subst 9889 9885 9871 9937 9939
+ 9831 1
+ 685 9931
= 9941 9942
spec 9922 9813 9923
spec 9943 51 9944
subst 9870 9886 9872 9940 9945
subst 9870 9872 9862 9884 9946
refl 9866
law 9948
subst 9869 9865 9862 9947 9949
+ 9832 1
+ 5 9941
= 9951 9952
spec 22 9814 6420
spec 9953 51 9954
subst 9861 9866 9863 9950 9955
subst 9861 9863 9853 9864 9956
refl 9857
law 9958
subst 9860 9856 9853 9957 9959
+ 9833 1
+ 5 9951
= 9961 9962
spec 22 9815 6420
spec 9963 51 9964
subst 9852 9857 9854 9960 9965
subst 9852 9854 9844 9855 9966
refl 9848
law 9968
subst 9851 9847 9844 9967 9969
+ 9834 1
+ 5 9961
= 9971 9972
spec 22 9816 6420
spec 9973 51 9974
subst 9843 9848 9845 9970 9975
subst 9843 9845 9818 9846 9976
refl 9839
law 9978
subst 9842 9838 9818 9977 9979
+ 9835 1
+ 51 9971
= 9981 9982
spec 8481 9817 8482
spec 9983 51 9984
subst 9837 9839 9819 9980 9985
s 9818
= 1 9836
+ 9818 0
s 9989
+ 9835 0
s 9991
= 9992 193
add0 9818
law 9994
refl 9990
law 9996
subst 9993 9989 9818 9995 9997
addS 9818 0
law 9999
subst 9837 9990 9987 9998 10000
refl 9828
law 10002
subst 9988 9828 9987 10001 10003
= 9825 193
= 9824 1
+ 1 9803
+ 1 10007
+ 51 10008
* 415 10009
+ 5 685
+ 5 10011
+ 51 10012
* 3176 10013
= 10014 1
+ 1 9813
+ 10009 10016
+ 5 9830
+ 10013 10018
= 10019 1
+ 10008 10016
+ 51 10021
+ 10012 10018
+ 51 10023
= 10024 415
= 10023 1
+ 10007 10016
+ 1 10027
+ 10011 10018
+ 5 10029
= 10030 8
= 10029 1
+ 9803 10016
+ 1 10033
+ 685 10018
+ 5 10035
= 10036 8
+ 685 8
+ 5 9874
= 10038 10039
spec 9881 1 9882
spec 10040 9813 10041
refl 10034
law 10043
subst 10037 10033 9815 10042 10044
+ 10011 1
= 10046 10039
spec 22 9803 6420
spec 10047 10016 10048
subst 10032 10034 9816 10045 10049
refl 10028
law 10051
subst 10031 10027 9816 10050 10052
+ 10012 1
+ 5 10046
= 10054 10055
spec 22 10007 6420
spec 10056 10016 10057
subst 10026 10028 9817 10053 10058
refl 10022
law 10060
subst 10025 10021 9817 10059 10061
+ 10013 1
+ 51 10054
= 10063 10064
spec 8481 10008 8482
spec 10065 10016 10066
subst 10020 10022 9818 10062 10067
* 51 10009
* 1 10009
+ 10069 10070
* 51 10013
* 5 10013
+ 10072 10073
= 10074 1
+ 10009 10070
+ 10013 10073
= 10077 10063
= 10073 1
* 1 10008
+ 52 10080
* 5 10012
+ 2822 10082
= 10083 1
+ 1 10080
+ 5 10082
= 10086 8
= 10082 1
* 1 10007
+ 9803 10089
* 5 10011
+ 685 10091
= 10092 9874
* 5 8
+ 685 59
= 10094 10095
spec 73 1 2841
spec 10096 9803 10097
refl 10090
law 10099
subst 10093 10089 9812 10098 10100
spec 10096 10007 10097
subst 10088 10090 9813 10101 10102
refl 10085
law 10104
subst 10087 10080 9813 10103 10105
+ 1 10082
= 10083 10107
refl 10081
law 10109
subst 10108 52 1 2828 10110
subst 10084 10085 10016 10106 10111
spec 2840 10008 2842
subst 10079 10081 10016 10112 10113
refl 10076
law 10115
subst 10078 10070 10016 10114 10116
+ 1 10073
= 10074 10118
= 10072 1
* 51 10008
+ 8606 10121
* 51 10012
+ 8606 10123
= 10124 1
+ 51 10121
+ 51 10123
= 10127 415
= 10123 1
* 51 10007
+ 55 10130
* 51 10011
+ 343 10132
= 10133 1
+ 1 10130
+ 5 10132
= 10136 8
= 10132 1
* 51 9803
+ 55 10139
* 51 685
+ 343 10141
= 10142 1
+ 1 10139
+ 5 10141
= 10145 8
spec 56 9803 1202
refl 10144
law 10148
subst 10146 10139 9803 10147 10149
+ 1 10141
= 10142 10151
refl 10140
law 10153
subst 10152 55 1 3238 10154
subst 10143 10144 10007 10150 10155
spec 7907 1 7908
spec 7906 9803 10157
subst 10138 10140 10007 10156 10158
refl 10135
law 10160
subst 10137 10130 10007 10159 10161
+ 1 10132
= 10133 10163
refl 10131
law 10165
subst 10164 55 1 3238 10166
subst 10134 10135 10008 10162 10167
spec 7906 10007 10157
subst 10129 10131 10008 10168 10169
refl 10126
law 10171
subst 10128 10121 10008 10170 10172
+ 1 10123
= 10124 10174
refl 10122
law 10176
subst 10175 8606 51 8621 10177
subst 10125 10126 10009 10173 10178
spec 8628 10008 8629
subst 10120 10122 10009 10179 10180
refl 10071
law 10182
subst 10119 10069 10009 10181 10183
subst 10075 10076 10017 10117 10184
spec 6633 1 6634
spec 6632 10009 10186
subst 10015 10071 10017 10185 10187
subst 10015 10017 9818 10068 10188
* 415 9820
* 3176 9823
= 10191 6630
= 9823 1
* 415 415
* 3176 3176
= 10195 1
+ 415 10007
spec 8480 10007 9050
* 1 415
+ 8626 10199
* 51 3176
* 5 3176
+ 10201 10202
= 10203 1
+ 415 10199
+ 3176 10202
= 10206 8479
= 10202 1
+ 52 9803
+ 2822 685
+ 1 685
= 10210 10211
refl 10209
law 10213
subst 10212 52 1 2828 10214
spec 2840 1 2842
subst 10208 10209 10007 10215 10216
refl 10205
law 10218
subst 10207 10199 10007 10217 10219
+ 1 10202
= 10203 10221
= 10201 1
+ 8606 343
= 10224 1
+ 51 55
+ 51 343
= 10227 415
refl 10226
law 10229
subst 10228 55 1 3238 10230
+ 1 343
= 10224 10232
refl 8627
law 10234
subst 10233 8606 51 8621 10235
subst 10225 10226 415 10231 10236
spec 8628 1 8629
subst 10223 8627 415 10237 10238
refl 10200
law 10240
subst 10222 8626 415 10239 10241
subst 10204 10205 10197 10220 10242
spec 6632 415 10186
subst 10196 10200 10197 10243 10244
subst 10196 10197 10009 10198 10245
* 415 193
* 3176 6
= 10248 6630
refl 10247
law 10250
subst 10249 193 415 9073 10251
* 1 6
= 9823 10253
refl 9820
law 10255
subst 10254 193 415 9073 10256
subst 10193 10247 10194 10252 10257
subst 10193 10194 10009 10246 10258
refl 10190
law 10260
subst 10192 9820 10009 10259 10261
* 1 9823
= 9824 10263
refl 9821
law 10265
subst 10264 193 415 9073 10266
subst 10006 10190 10010 10262 10267
subst 10006 10010 9818 10189 10268
refl 9822
law 10270
subst 10005 9821 9818 10269 10271
subst 9827 9987 9828 10004 10272
subst 9827 9828 9819 9986 10273
subst 9826 9822 9819 10274 10271
+ 51 415
+ 51 10007
* 10276 10277
+ 51 3176
+ 51 10011
* 10279 10280
= 10281 1
+ 1 10016
+ 51 10283
+ 10277 10284
+ 5 10018
+ 51 10286
+ 10280 10287
= 10288 1
+ 10007 10284
+ 51 10290
+ 10011 10287
+ 51 10292
= 10293 415
= 10292 1
+ 9803 10284
+ 1 10296
+ 685 10287
+ 5 10298
= 10299 8
= 10298 1
+ 9803 10283
+ 51 10302
+ 685 10286
+ 51 10304
= 10305 415
= 10304 1
spec 10040 10016 10041
subst 10307 10034 9816 10045 10308
refl 10303
law 10310
subst 10306 10302 9816 10309 10311
spec 9876 10283 9883
subst 10301 10303 9844 10312 10313
refl 10297
law 10315
subst 10300 10296 9844 10314 10316
spec 10047 10284 10048
subst 10295 10297 9845 10317 10318
subst 10295 9845 9818 9846 10319
refl 10291
law 10321
subst 10294 10290 9818 10320 10322
+ 10280 1
+ 51 10046
= 10324 10325
spec 8481 10007 8482
spec 10326 10284 10327
subst 10289 10291 9819 10323 10328
* 51 10277
* 415 10277
+ 10330 10331
* 51 10280
* 3176 10280
+ 10333 10334
= 10335 1
+ 10277 10331
+ 10280 10334
= 10338 10324
= 10334 1
+ 1 9812
+ 10277 10341
+ 5 9829
+ 10280 10343
= 10344 1
+ 10007 10341
+ 51 10346
+ 10011 10343
+ 51 10348
= 10349 415
= 10348 1
+ 9803 10341
+ 1 10352
+ 685 10343
+ 5 10354
= 10355 8
spec 10040 9812 10041
refl 10353
law 10358
subst 10356 10352 10016 10357 10359
spec 10047 10341 10048
subst 10351 10353 10283 10360 10361
refl 10347
law 10363
subst 10350 10346 10283 10362 10364
spec 10326 10341 10327
subst 10345 10347 10284 10365 10366
* 1 10277
+ 10330 10368
* 5 10280
+ 10333 10370
= 10371 1
+ 10277 10368
+ 10280 10370
= 10374 10324
= 10370 1
+ 52 10089
+ 2822 10091
= 10378 1
+ 1 10089
+ 5 10091
= 10381 8
refl 10380
law 10383
subst 10382 10089 9812 10098 10384
+ 1 10091
= 10378 10386
refl 10377
law 10388
subst 10387 52 1 2828 10389
subst 10379 10380 10341 10385 10390
spec 2840 10007 2842
subst 10376 10377 10341 10391 10392
refl 10373
law 10394
subst 10375 10368 10341 10393 10395
+ 1 10370
= 10371 10397
= 10333 1
+ 8606 10130
+ 8606 10132
= 10401 1
+ 51 10130
+ 51 10132
= 10404 415
refl 10403
law 10406
subst 10405 10130 10007 10159 10407
= 10401 10163
refl 10400
law 10410
subst 10409 8606 51 8621 10411
subst 10402 10403 10277 10408 10412
spec 8628 10007 8629
subst 10399 10400 10277 10413 10414
refl 10369
law 10416
subst 10398 10330 10277 10415 10417
subst 10372 10373 10342 10396 10418
spec 6632 10277 10186
subst 10340 10369 10342 10419 10420
subst 10340 10342 10284 10367 10421
refl 10337
law 10423
subst 10339 10331 10284 10422 10424
+ 1 10334
= 10335 10426
refl 10332
law 10428
subst 10427 10330 10277 10415 10429
subst 10336 10337 10285 10425 10430
* 10279 1
+ 55 6630
= 10432 10433
spec 6633 415 6634
spec 10434 10277 10435
subst 10282 10332 10285 10431 10436
subst 10282 10285 9819 10329 10437
* 193 1
s 10439
* 10276 10440
* 10279 9809
= 10442 10432
= 9809 1
+ 10007 51
+ 10011 51
= 10446 1
+ 51 9803
+ 1 10448
spec 7939 9803 7941
+ 9803 51
+ 1 10451
+ 685 51
+ 5 10453
= 10454 8
= 9874 10211
spec 15 9803 1202
spec 10456 51 10457
refl 10452
law 10459
subst 10455 10451 10448 10458 10460
spec 10047 51 10048
subst 10447 10452 10449 10461 10462
subst 10447 10449 10277 10450 10463
s 10007
= 1 10446
+ 10007 0
s 10467
+ 10011 0
s 10469
= 10470 193
add0 10007
law 10472
refl 10468
law 10474
subst 10471 10467 10007 10473 10475
addS 10007 0
law 10477
subst 10447 10468 10465 10476 10478
refl 10445
law 10480
subst 10466 10445 10465 10479 10481
= 9809 193
= 9808 1
* 415 1
* 3176 5
= 10486 1
+ 55 9803
+ 343 685
= 10489 10211
refl 10488
law 10491
subst 10490 55 1 3238 10492
spec 6632 1 10186
subst 10487 10488 10007 10493 10494
= 9808 64
refl 10439
law 10497
subst 10496 193 415 9073 10498
subst 10484 10485 10007 10495 10499
refl 10440
law 10501
subst 10483 10439 10007 10500 10502
subst 10444 10465 10445 10482 10503
subst 10444 10445 10277 10464 10504
refl 10441
law 10506
subst 10443 10440 10277 10505 10507
* 1 9809
= 9810 10509
s 193
= 4044 1
+ 415 51
+ 3176 51
= 10514 1
+ 51 9054
+ 51 3181
= 10517 415
refl 10516
law 10519
subst 10518 9054 415 9056 10520
spec 8480 51 9050
subst 10515 10516 10276 10521 10522
s 415
= 1 10514
+ 415 0
s 10526
+ 3176 0
s 10528
= 10529 193
add0 415
law 10531
refl 10527
law 10533
subst 10530 10526 415 10532 10534
addS 415 0
law 10536
subst 10515 10527 10524 10535 10537
refl 10513
law 10539
subst 10525 10513 10524 10538 10540
= 4044 193
refl 10511
law 10543
subst 10542 193 415 9073 10544
subst 10512 10524 10513 10541 10545
subst 10512 10513 10276 10523 10546
* 10511 10440
refl 10548
law 10549
subst 10510 10511 10276 10547 10550
subst 9811 10441 10278 10508 10551
subst 9811 10278 9819 10438 10552
subst 9811 9819 9822 10275 10553
subst 9806 193 5 9807 10554
mp 9799 9800 10555
intro 10556
mp 9796 1202 10557
intro 10558
gen 10559
mp 196 9789 10560
intro 10561
dne 10562
intro 10563
gen 10564
mp 693 9787 10565
intro 10566
spec 198 1 1202
imp 629 2742
spec 189 0 1202
spec 10569 1 10570
mp 629 10571 1202
subst 3002 1 0 1202 2289
mp 2741 10572 10573
intro 10574
mp 192 10568 10575
intro 10576
gen 10577
mp 684 10567 10578
intro 10579
= 8 246
imp 10581 89
all 10582
imp 10583 89
imp 10584 668
imp 629 10585
all 10586
imp 10587 672
imp 10588 89
imp 10589 89
imp 629 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 680 10595
all 10596
= 8 0
imp 10598 89
all 10599
imp 10600 89
imp 10601 668
imp 629 10602
all 10603
imp 10604 200
imp 10605 89
imp 10606 89
imp 629 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
ind 680
= 59 168
imp 10614 89
all 10615
imp 10616 89
imp 10601 10617
imp 629 10618
all 10619
imp 102 89
imp 10620 10621
imp 10622 89
imp 10623 89
imp 419 10624
imp 10625 89
spec 10610 193 1202
mp 419 1202 9011
= 415 0
imp 10629 89
all 10630
imp 10631 89
spec 181 0 1202
spec 2174 1 2175
spec 2173 0 10634
mp 629 10635 1202
mp 10601 10636 1202
mp 10632 10633 10637
intro 10638
dne 10639
intro 10640
intro 10641
gen 10642
mp 10620 1202 10643
mp 102 10644 5786
intro 10645
mp 10623 10628 10646
intro 10647
mp 10626 10627 10648
intro 10649
mp 10612 10613 10650
= 8 223
imp 10652 89
all 10653
imp 10654 89
imp 10655 668
imp 629 10656
all 10657
imp 885 89
imp 10658 10659
imp 10660 89
imp 10661 89
imp 629 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
* 5 168
= 415 10668
imp 10669 89
all 10670
imp 10671 89
* 17 246
= 59 10673
imp 10674 89
all 10675
imp 10676 89
imp 10584 10677
imp 629 10678
all 10679
= 113 10668
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10680 10685
imp 10686 89
imp 10687 89
imp 10672 10688
imp 10689 89
spec 10665 10253 1202
= 415 168
imp 10692 89
all 10693
imp 10694 89
spec 636 1 1202
spec 635 6 10696
mp 629 10697 1202
spec 419 5 1202
mp 10695 10698 10699
mp 10672 1202 10700
= 1 168
imp 10702 89
= 70 112
imp 10704 89
all 10705
imp 10706 89
= 70 148
imp 10708 89
all 10709
imp 10710 89
imp 10707 10711
spec 649 1 1202
spec 648 5 10713
spec 10712 168 10714
imp 709 757
imp 629 10716
spec 10717 1 1202
mp 629 10718 1202
spec 651 17 8314
spec 209 168 8312
mp 10584 10721 1202
mp 10703 10722 1202
mp 263 10720 10723
mp 664 10719 10724
mp 668 10715 10725
mp 10677 1202 10726
intro 10727
= 64 10668
spec 10675 5 1202
= 3292 10673
subst 3002 1 168 1202 2289
* 1 246
= 251 10733
spec 66 168 1202
spec 10734 5 10735
subst 10731 168 1 10732 10736
mp 10729 10730 10737
intro 10738
mp 10677 1202 10739
intro 10740
mp 10703 10728 10741
intro 10742
dne 10743
intro 10744
intro 10745
gen 10746
mp 10680 1202 10747
= 8 10668
imp 10749 89
all 10750
imp 10751 89
spec 1878 1 1879
spec 2070 10253 10753
mp 121 10754 1202
spec 659 1 1202
spec 658 6 10756
mp 10695 10757 10699
mp 10752 10755 10758
mp 10684 10748 10759
intro 10760
mp 10687 10701 10761
intro 10762
mp 10690 10691 10763
intro 10764
intro 10765
mp 121 1202 1202
intro 10767
intro 10768
mp 673 1202 10769
intro 10770
dne 10771
mp 121 10766 10772
intro 10773
mp 671 1202 1202
intro 10775
intro 10776
mp 673 1202 10777
intro 10778
dne 10779
mp 671 10774 10780
intro 10781
mp 674 1202 1202
intro 10783
intro 10784
mp 676 1202 10785
intro 10786
dne 10787
mp 674 10782 10788
intro 10789
mp 676 1202 1464
intro 10791
dne 10792
mp 629 10790 10793
intro 10794
mp 677 10795 1202
mp 10667 1202 10796
intro 10797
gen 10798
mp 679 1202 10799
intro 10800
dne 10801
intro 10802
gen 10803
mp 10597 10651 10804
gen 10805
mp 682 10580 10806
intro 10807
+ 1904 1
= 10809 69
imp 10810 89
all 10811
imp 10812 89
= 25 1904
imp 10814 89
all 10815
imp 10816 89
= 1883 5
imp 10818 89
all 10819
imp 10820 89
imp 10821 121
imp 1891 10822
spec 2071 2822 2072
spec 10823 59 10824
= 5 2822
spec 2101 2822 2102
= 1 1904
refl 2822
law 10829
subst 10828 2822 5 6495 10830
mp 10826 10827 10831
mp 10817 10825 10832
= 1883 148
imp 10834 89
all 10835
imp 10836 89
imp 629 10837
imp 1948 10838
= 147 1953
imp 10840 89
all 10841
imp 10842 89
imp 108 10843
imp 1952 10844
all 10845
= 1867 112
imp 10847 89
all 10848
imp 10849 89
= 1965 148
imp 10851 89
all 10852
imp 10853 89
imp 108 10854
imp 10850 10855
all 10856
all 10857
spec 157 5 1202
spec 10858 5 10859
spec 10846 51 10860
spec 10839 1 10861
mp 2136 10862 2182
mp 629 10863 1202
mp 10813 10833 10864
intro 10865
gen 10866
gen 10867
mp 660 10808 10868
intro 10869
+ 2482 1
= 10871 3181
imp 10872 89
all 10873
imp 10874 89
= 7184 18
imp 10876 89
all 10877
imp 10878 89
imp 10879 2068
all 10880
spec 166 5 1202
spec 10881 1 10882
spec 164 51 10883
= 169 3181
imp 10885 89
all 10886
imp 10887 89
= 10871 168
imp 10889 89
all 10890
imp 10891 89
+ 2487 1
= 10893 246
imp 10894 89
all 10895
imp 10896 89
= 10893 5
imp 10898 89
all 10899
imp 10900 89
imp 3776 10901
imp 10897 10902
+ 6642 1
= 10904 17
imp 10905 89
all 10906
imp 10907 89
= 10904 5
imp 10909 89
all 10910
imp 10911 89
imp 108 10912
imp 10908 10913
all 10914
spec 125 3181 1202
spec 10915 6 10916
spec 10903 9054 10917
= 3181 6
imp 3186 10901
spec 110 3181 1202
spec 10920 6 10921
refl 6
law 10923
subst 10702 6 3176 3201 10924
subst 3186 3176 6 10925 3184
mp 10919 10922 10926
mp 10892 10918 10927
= 7 3181
imp 10929 89
all 10930
imp 10931 89
= 386 168
imp 10933 89
all 10934
imp 10935 89
imp 186 3776
imp 10936 10937
spec 5177 193 5178
spec 10938 9054 10939
mp 173 10940 1202
= 193 9054
imp 9053 186
spec 110 193 1202
spec 10943 9054 10944
subst 9057 9054 415 9056 9071
subst 9053 415 9054 10946 9073
mp 10942 10945 10947
mp 10932 10941 10948
mp 10888 10928 10949
mp 10875 10884 10950
intro 10951
gen 10952
gen 10953
mp 653 10870 10954
intro 10955
= 2434 694
imp 10957 89
all 10958
imp 10959 89
* 112 64
= 10961 69
spec 10958 64 1202
* 127 7118
= 10964 1
* 638 5
* 1953 17
= 10967 3292
refl 10966
law 10969
subst 10968 638 17 1202 10970
= 1 10967
spec 7813 1 7814
spec 7347 5 10973
subst 10972 10966 10961 10974 10970
subst 10965 10966 69 10971 10975
mp 10962 10963 10976
intro 10977
mp 10960 1202 10978
intro 10979
gen 10980
mp 641 1202 10981
intro 10982
dne 10983
intro 10984
gen 10985
gen 10986
gen 10987
mp 650 10956 10988
intro 10989
+ 8606 1
= 10991 69
imp 10992 89
all 10993
imp 10994 89
= 415 8606
imp 10996 89
all 10997
imp 10998 89
= 10991 5
imp 11000 89
all 11001
imp 11002 89
imp 11003 629
imp 10999 11004
spec 2174 8606 2175
spec 11005 59 11006
= 51 8606
imp 2023 629
spec 110 51 1202
spec 11009 8606 11010
= 1 8606
refl 8606
law 11013
subst 11012 8606 51 8621 11014
mp 11008 11011 11015
mp 10999 11007 11016
= 10991 148
imp 11018 89
all 11019
imp 11020 89
imp 629 11021
imp 819 11022
= 2076 1953
imp 11024 89
all 11025
imp 11026 89
imp 108 11027
imp 705 11028
all 11029
spec 2161 5 2162
spec 11030 51 11031
spec 11023 1 11032
mp 625 11033 1202
mp 629 11034 1202
mp 10995 11017 11035
intro 11036
intro 11037
gen 11038
gen 11039
mp 637 10990 11040
intro 11041
= 51 350
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 348 11047
imp 11048 89
= 51 285
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 283 11054
imp 11055 89
s 2514
+ 11057 1
= 11058 368
imp 11059 89
all 11060
imp 11061 89
+ 373 2514
= 51 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11062 11068
imp 11069 89
imp 11056 11070
imp 361 11071
all 11072
all 11073
imp 11049 89
imp 11074 11075
imp 11076 89
imp 11077 89
imp 11049 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
spec 618 51 1202
s 8606
= 342 11085
imp 11086 89
all 11087
imp 11088 89
* 1 11085
+ 11090 51
= 51 11091
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 11089 11096
imp 11097 89
* 168 51
s 11099
= 7 11100
imp 11101 89
all 11102
imp 11103 89
* 1 11100
+ 11105 5
= 51 11106
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 11104 11111
imp 11112 89
s 7095
+ 11114 1
* 366 51
s 11116
= 11115 11117
imp 11118 89
all 11119
imp 11120 89
* 1 11117
+ 11122 7095
= 51 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 11121 11128
imp 11129 89
imp 11113 11130
imp 361 11131
all 11132
all 11133
imp 11098 89
imp 11134 11135
imp 11136 89
imp 11137 89
imp 11098 11138
imp 11139 89
spec 11081 51 1202
+ 341 0
= 11142 11085
spec 11087 0 1202
= 11142 1
= 1 11085
= 11085 1
= 11085 193
refl 11085
law 11149
subst 11148 8606 51 8621 11150
subst 11147 341 2817 2861 11151
subst 11146 11085 2817 11152 11150
+ 2817 0
add0 2817
law 11155
= 11142 9059
refl 11142
law 11158
subst 11157 341 2817 2861 11159
subst 11145 11154 2817 11156 11160
subst 11145 2817 11085 11153 11161
mp 11143 11144 11162
intro 11163
mp 11089 1202 11164
* 0 11085
+ 11166 51
= 51 11167
spec 11093 0 1202
= 1 11167
= 11167 1
+ 0 51
spec 3 51 1202
= 11167 9054
= 11166 1
* 0 2817
spec 49 2817 1202
= 11166 48
refl 11166
law 11179
subst 11178 11085 2817 11152 11180
subst 11175 11176 0 11177 11181
refl 11167
law 11183
subst 11174 11166 0 11182 11184
subst 11171 11172 51 11173 11185
subst 11170 11167 51 11186 11184
mp 11168 11169 11187
intro 11188
mp 11095 11165 11189
intro 11190
mp 11098 1202 11191
mp 11134 1202 5190
mp 11098 11193 11191
intro 11194
mp 11137 11192 11195
intro 11196
mp 11140 11141 11197
intro 11198
mp 11083 11084 11199
intro 11200
gen 11201
mp 621 11042 11202
intro 11203
= 224 2309
imp 11205 89
all 11206
imp 11207 89
+ 2314 127
= 17 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11208 11214
imp 11215 89
imp 11216 89
imp 2306 11217
imp 11218 89
imp 11219 89
imp 357 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 2334 104
imp 11228 11229
all 11230
all 11231
imp 587 11232
all 11233
imp 361 465
all 11235
all 11236
= 224 344
imp 11238 89
all 11239
imp 11240 89
+ 349 127
= 17 11242
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 11241 11247
imp 11248 89
imp 11249 89
imp 11237 11250
imp 11251 89
imp 11252 89
imp 357 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11237 399
imp 11262 89
imp 11263 89
imp 357 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 104
imp 11261 11273
all 11274
all 11275
ind 587
imp 361 517
all 11278
all 11279
imp 11280 399
imp 11281 89
imp 11282 89
imp 357 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 11291 411
spec 413 17 1202
spec 11292 1 11293
mp 11272 11294 1202
subst 3002 1 51 11295 2289
spec 11292 5 11293
mp 11261 11297 1202
subst 2100 51 1 11296 11298
intro 11299
intro 11300
gen 11301
gen 11302
mp 11276 11277 11303
= 17 2335
imp 11305 89
imp 1384 11306
imp 11307 89
imp 11308 89
all 11309
= 386 3408
imp 11311 89
all 11312
imp 11313 89
+ 3413 112
= 17 11315
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 11314 11320
imp 11321 89
imp 11322 89
imp 3402 11323
imp 11324 89
imp 11325 89
imp 357 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 4943 1404
all 11335
all 11336
= 386 4926
imp 11338 89
all 11339
imp 11340 89
+ 4931 112
= 17 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11349 89
imp 11337 11350
imp 11351 89
imp 11352 89
imp 357 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 2360
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11334 11366
imp 448 1404
all 11368
all 11369
imp 11370 485
imp 11371 89
imp 11372 89
imp 357 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 500 3571
all 11382
all 11383
imp 11384 536
imp 11385 89
imp 11386 89
imp 357 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
= 5 6639
imp 11396 89
imp 11395 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11381 11402
all 11403
spec 558 112 1202
spec 11404 17 11405
spec 11367 5 11406
mp 11228 11407 1202
= 17 2358
imp 11409 89
imp 11361 11410
imp 11411 89
imp 11412 89
all 11413
= 224 3408
imp 11415 89
all 11416
imp 11417 89
+ 3413 127
= 17 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
imp 11418 11424
imp 11425 89
imp 11426 89
imp 3402 11427
imp 11428 89
imp 11429 89
imp 357 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 3474 89
imp 3522 11439
imp 11440 89
imp 11441 89
imp 357 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 3822 3571
all 11451
all 11452
* 1628 5
s 11454
= 386 11455
imp 11456 89
all 11457
imp 11458 89
* 1 11455
+ 11460 112
= 17 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11459 11466
imp 11467 89
imp 11468 89
imp 11453 11469
imp 11470 89
imp 11471 89
imp 357 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 11397
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11450 11485
imp 448 3571
all 11487
all 11488
imp 11489 485
imp 11490 89
imp 11491 89
imp 357 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
* 5 3860
s 11501
+ 11502 1
= 11503 368
imp 11504 89
all 11505
imp 11506 89
+ 373 11501
= 127 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11507 11513
imp 11514 89
imp 292 11515
imp 500 11516
all 11517
all 11518
imp 11519 536
imp 11520 89
imp 11521 89
imp 357 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
= 5 9212
imp 11531 89
imp 11530 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11500 11537
all 11538
spec 558 127 1202
spec 11539 112 11540
spec 11486 5 11541
mp 11438 11542 1202
= 112 17
= 6322 1
mp 11409 1202 1202
intro 11546
intro 11547
mp 11411 1202 11548
intro 11549
dne 11550
subst 1107 17 2358 11551 2036
= 6322 6639
= 224 4926
imp 11554 89
all 11555
imp 11556 89
+ 4931 127
= 17 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 11557 11563
imp 11564 89
imp 11565 89
imp 11337 11566
imp 11567 89
imp 11568 89
imp 357 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
= 1128 11455
imp 11578 89
all 11579
imp 11580 89
+ 11460 225
= 17 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 11589 89
imp 11453 11590
imp 11591 89
imp 11592 89
imp 357 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11480 2100
imp 11601 11602
= 169 3555
imp 11604 89
all 11605
imp 11606 89
imp 11607 11516
all 11608
all 11609
* 3475 5
s 11611
= 224 11612
imp 11613 89
all 11614
imp 11615 89
* 1 11612
+ 11617 127
= 17 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11616 11623
imp 11624 89
imp 11625 89
imp 11610 11626
imp 11627 89
imp 11628 89
imp 357 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
= 386 11612
imp 11638 89
all 11639
imp 11640 89
+ 11617 112
= 17 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11641 11647
imp 11648 89
imp 11649 89
imp 11610 11650
imp 11651 89
imp 11652 89
imp 357 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 104
imp 11637 11662
all 11663
spec 11664 5 1202
spec 11603 1 11665
= 112 590
imp 11667 89
imp 11577 11668
mp 11577 1202 1202
intro 11670
intro 11671
mp 11669 1202 11672
intro 11673
dne 11674
mp 11577 11666 11675
mp 11361 1202 1202
intro 11677
intro 11678
mp 11411 1202 11679
intro 11680
dne 11681
mp 11361 11676 11682
refl 590
law 11684
subst 11553 5 1 11683 11685
subst 11545 2358 17 11552 11686
mp 11667 1202 1202
intro 11688
intro 11689
mp 11669 1202 11690
intro 11691
dne 11692
subst 2660 590 17 11687 11693
mp 11544 1202 11694
intro 11695
gen 11696
mp 11414 11543 11697
intro 11698
dne 11699
mp 37 1202 11700
intro 11701
gen 11702
mp 11310 11408 11703
intro 11704
dne 11705
intro 11706
intro 11707
gen 11708
gen 11709
intro 11710
gen 11711
mp 11234 11304 11712
gen 11713
mp 589 11204 11714
intro 11715
imp 11310 89
= 112 2358
imp 11718 89
imp 11361 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
s 9658
= 7 11725
imp 11726 89
all 11727
imp 11728 89
* 1 11725
+ 11730 5
= 112 11731
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 11729 11736
imp 11737 89
imp 11738 89
all 11739
imp 3619 89
all 11741
imp 11742 89
all 11743
spec 442 5 1202
spec 11744 1 11745
spec 440 112 11746
= 127 6639
imp 11748 89
imp 11480 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
spec 11752 1 1202
= 127 350
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 348 11760
imp 11761 89
= 362 285
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 283 11767
imp 11768 89
= 362 1322
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
imp 1321 11774
imp 11775 89
imp 11769 11776
imp 1314 11777
all 11778
all 11779
= 169 1335
imp 11781 89
all 11782
imp 11783 89
+ 1340 17
= 127 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11784 11790
imp 11791 89
imp 11792 89
imp 11780 11793
imp 11794 89
imp 11795 89
imp 11762 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
spec 11359 17 1202
= 342 3685
imp 11803 89
all 11804
imp 11805 89
+ 3690 51
= 112 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11806 11812
imp 11813 89
* 366 127
s 11815
= 504 11816
imp 11817 89
all 11818
imp 11819 89
* 1 11816
+ 11821 502
= 225 11822
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 11820 11827
imp 11828 89
imp 995 11829
imp 500 11830
all 11831
all 11832
imp 11833 11739
imp 11834 89
imp 11835 89
imp 11814 11836
imp 11837 89
spec 11799 5 1202
mp 11814 1202 1202
= 386 1628
imp 11841 89
all 11842
imp 11843 89
* 3729 225
s 11845
= 1317 11846
imp 11847 89
all 11848
imp 11849 89
* 1 11846
+ 11851 1315
= 362 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11850 11857
imp 11858 89
imp 4453 11859
imp 11844 11860
* 366 362
s 11862
= 1391 11863
imp 11864 89
all 11865
imp 11866 89
* 1 11863
+ 11868 1389
= 449 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11867 11874
imp 11875 89
imp 852 11876
imp 3479 11877
all 11878
spec 11879 5 1202
spec 11861 1 11880
= 2714 1575
imp 11882 89
all 11883
imp 11884 89
imp 4690 3776
imp 4970 11886
spec 5177 362 5178
spec 11887 444 11888
mp 500 11889 1202
spec 102 362 1202
mp 11885 11890 11891
mp 2303 11881 11892
mp 995 11893 1202
intro 11894
intro 11895
gen 11896
gen 11897
mp 11833 1202 11898
mp 11738 11899 1202
intro 11900
mp 11835 11840 11901
intro 11902
mp 11838 11839 11903
intro 11904
mp 11801 11802 11905
intro 11906
mp 11361 1202 11907
* 2307 17
s 11909
= 365 11910
imp 11911 89
all 11912
imp 11913 89
* 1 11910
+ 11915 363
= 112 11916
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 11914 11921
imp 11922 89
= 224 11910
imp 11924 89
all 11925
imp 11926 89
+ 11915 127
= 112 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 11927 11933
imp 11934 89
* 3406 112
s 11936
= 1128 11937
imp 11938 89
all 11939
imp 11940 89
* 1 11937
+ 11942 225
= 127 11943
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11941 11948
imp 11949 89
= 7 11937
imp 11951 89
all 11952
imp 11953 89
+ 11942 5
= 127 11955
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
imp 11954 11960
imp 11961 89
imp 11962 2660
imp 11950 11963
* 3459 127
s 11965
= 169 11966
imp 11967 89
all 11968
imp 11969 89
* 1 11966
+ 11971 17
= 225 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11970 11977
imp 11978 89
= 7 11966
imp 11980 89
all 11981
imp 11982 89
+ 11971 5
= 225 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11983 11989
imp 11990 89
imp 11991 104
imp 11979 11992
all 11993
imp 4453 104
imp 4441 11995
all 11996
all 11997
= 449 314
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 312 12003
imp 12004 89
= 449 326
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
imp 325 12010
imp 12011 89
imp 12012 104
imp 12005 12013
all 12014
all 12015
all 12016
spec 339 17 1202
spec 12017 5 12018
spec 11998 223 12019
spec 11994 112 12020
spec 11964 2358 12021
mp 11935 12022 1202
= 1128 226
imp 12024 89
all 12025
imp 12026 89
= 1286 444
imp 12028 89
all 12029
imp 12030 89
* 444 112
s 12032
= 7 12033
imp 12034 89
all 12035
imp 12036 89
* 1 12033
+ 12038 5
= 127 12039
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 12037 12044
imp 12045 89
= 452 11937
imp 12047 89
all 12048
imp 12049 89
+ 11942 450
= 127 12051
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
imp 12050 12056
imp 12057 89
imp 12046 12058
imp 12031 12059
imp 2303 11830
all 12061
spec 12062 127 1202
spec 12060 1 12063
spec 92 223 1202
mp 12027 12064 12065
mp 11738 12066 1202
mp 11923 12023 12067
mp 11718 11908 12068
intro 12069
mp 11721 11755 12070
intro 12071
mp 11754 1202 12072
intro 12073
gen 12074
mp 11740 11747 12075
intro 12076
dne 12077
intro 12078
mp 484 1202 1202
intro 12080
intro 12081
mp 486 1202 12082
intro 12083
dne 12084
mp 484 12079 12085
intro 12086
mp 468 1202 1202
intro 12088
intro 12089
mp 486 1202 12090
intro 12091
dne 12092
mp 468 12087 12093
intro 12094
mp 487 1202 1202
intro 12096
intro 12097
mp 489 1202 12098
intro 12099
dne 12100
mp 487 12095 12101
intro 12102
mp 489 1202 4343
intro 12104
dne 12105
mp 357 12103 12106
intro 12107
mp 490 12108 1202
mp 11724 1202 12109
intro 12110
gen 12111
mp 492 1202 12112
intro 12113
dne 12114
mp 11717 1202 12115
intro 12116
gen 12117
mp 495 1202 12118
intro 12119
dne 12120
intro 12121
gen 12122
gen 12123
gen 12124
mp 559 11716 12125
intro 12126
imp 301 89
all 12128
+ 796 5
= 12130 17
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 325 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
* 193 5
spec 431 12141 1202
spec 12140 17 12142
imp 333 89
all 12144
imp 12145 89
spec 12144 1 1202
= 12130 225
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 325 12152
imp 12153 89
imp 12154 333
* 722 1
+ 12156 5
= 12157 362
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 3437 12162
imp 12163 89
imp 12164 3446
all 12165
= 294 449
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 283 12171
imp 12172 89
= 449 285
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 283 12178
imp 12179 89
imp 12173 12180
all 12181
all 12182
spec 436 112 1202
spec 12183 17 12184
spec 12166 5 12185
spec 12155 1 12186
mp 301 12187 1202
mp 292 12147 12188
intro 12189
mp 12146 1202 12190
intro 12191
gen 12192
mp 12129 12143 12193
intro 12194
dne 12195
gen 12196
gen 12197
gen 12198
mp 443 12127 12199
intro 12200
mp 283 1202 1202
intro 12202
intro 12203
mp 300 1202 12204
intro 12205
dne 12206
mp 283 1202 12207
mp 298 1202 1202
intro 12209
intro 12210
mp 300 1202 12211
intro 12212
dne 12213
spec 316 1 1202
= 225 1
+ 5898 17
= 12217 42
= 796 313
spec 66 279 1202
spec 12219 1 12220
refl 294
law 12222
subst 12218 293 284 12221 12223
= 1 12217
subst 12225 294 127 1202 12223
subst 12216 294 285 12224 12226
mp 286 12215 12227
intro 12228
mp 318 1202 12229
intro 12230
gen 12231
mp 297 12214 12232
intro 12233
dne 12234
mp 289 12208 12235
intro 12236
intro 12237
gen 12238
gen 12239
gen 12240
gen 12241
mp 437 12201 12242
intro 12243
= 264 168
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 263 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 430 12254
all 12255
= 7 168
imp 12257 89
all 12258
imp 12259 89
+ 9790 5
= 12261 0
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12260 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
ind 430
+ 58 0
= 12273 0
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 419 12278
imp 12279 89
spec 12269 0 1202
* 193 0
+ 12282 0
= 12283 0
spec 12275 0 1202
* 6 0
+ 12286 0
= 12287 1
mul0 193
law 12289
add0 12282
law 12291
subst 12288 12282 0 12290 12292
mp 12284 12285 12293
intro 12294
mp 12277 10628 12295
intro 12296
mp 12280 12281 12297
intro 12298
mp 12271 12272 12299
+ 234 5
= 12301 246
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 8105 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
mp 424 1202 1202
intro 12312
intro 12313
mp 426 1202 12314
intro 12315
dne 12316
+ 9201 5
= 12318 223
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 8191 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
= 6 246
imp 12329 89
= 3724 223
imp 12331 89
all 12332
imp 12333 89
+ 234 168
= 12335 246
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 12334 12340
imp 12341 89
spec 12326 6 1202
imp 3180 89
= 3730 5
imp 12345 89
all 12346
imp 12347 89
imp 12344 12348
imp 3776 12349
spec 210 6 1202
spec 12350 246 12351
mp 5126 12352 1202
mp 12330 12353 1202
mp 12334 1202 12354
+ 251 6
= 12356 168
spec 12337 1 1202
+ 231 168
= 12359 1
s 264
+ 231 17
s 12362
= 12363 193
refl 12361
law 12365
subst 12364 264 17 1202 12366
addS 251 5
law 12368
subst 12360 12361 168 12367 12369
mp 12357 12358 12370
intro 12371
mp 12339 12355 12372
intro 12373
mp 12342 12343 12374
intro 12375
mp 12328 1202 12376
intro 12377
+ 234 0
= 12379 246
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 5999 12384
imp 12385 89
spec 12326 0 1202
spec 419 112 1202
mp 5999 1202 12388
* 246 193
+ 12390 0
= 12391 168
spec 12381 193 1202
* 223 6
+ 12394 0
= 12395 1
+ 251 246
+ 231 223
= 12398 1
+ 64 1
+ 64 168
= 12400 12401
= 1 223
subst 10702 6 246 1202 10924
refl 246
law 12405
subst 12403 246 6 12404 12406
+ 58 6
refl 12408
law 12409
subst 12402 6 246 12407 12410
subst 12399 12356 168 12370 12411
mulS 246 1
law 12413
add0 12390
law 12415
subst 12396 12390 12397 12414 12416
subst 12396 12397 168 12412 12417
mp 12392 12393 12418
intro 12419
mp 12383 12389 12420
intro 12421
mp 12386 12387 12422
intro 12423
mp 12328 1202 12424
intro 12425
mp 12330 12378 12426
intro 12427
dne 12428
mp 12328 1202 12429
intro 12430
gen 12431
mp 423 12317 12432
intro 12433
dne 12434
intro 12435
mp 263 1202 1202
intro 12437
intro 12438
mp 426 1202 12439
intro 12440
dne 12441
mp 263 12436 12442
mp 12311 1202 12443
intro 12444
gen 12445
mp 429 1202 12446
intro 12447
dne 12448
intro 12449
gen 12450
mp 12256 12300 12451
gen 12452
mp 432 12244 12453
intro 12454
imp 97 419
spec 175 0 1202
spec 12456 1 12457
mp 97 12458 2283
gen 12459
mp 420 12455 12460
intro 12461
= 5 51
= 224 3685
imp 12464 89
all 12465
imp 12466 89
+ 3690 127
= 112 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12467 12473
imp 12474 89
imp 3698 1908
imp 12475 12476
= 169 3649
imp 12478 89
all 12479
imp 12480 89
+ 3654 17
= 127 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12481 12487
imp 12488 89
= 7 3649
imp 12490 89
all 12491
imp 12492 89
+ 3654 5
= 127 12494
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 12493 12499
imp 12500 89
imp 12501 104
imp 12489 12502
all 12503
= 362 314
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 312 12509
imp 12510 89
= 362 326
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 325 12516
imp 12517 89
imp 12518 104
imp 12511 12519
all 12520
all 12521
all 12522
spec 339 5 1202
spec 12523 1 12524
spec 337 0 12525
spec 12504 17 12526
spec 12477 51 12527
mp 398 12528 1202
mp 357 12529 1202
intro 12530
mp 398 1202 1202
intro 12532
intro 12533
mp 400 1202 12534
intro 12535
dne 12536
mp 398 12531 12537
intro 12538
mp 385 1202 1202
intro 12540
intro 12541
mp 400 1202 12542
intro 12543
dne 12544
mp 385 12539 12545
intro 12546
mp 401 1202 1202
intro 12548
intro 12549
mp 403 1202 12550
intro 12551
dne 12552
mp 401 12547 12553
intro 12554
mp 403 1202 4343
intro 12556
dne 12557
mp 357 12555 12558
intro 12559
mp 404 12560 1202
mp 2015 1202 12561
intro 12562
gen 12563
mp 406 1202 12564
intro 12565
dne 12566
mp 12463 1202 12567
intro 12568
gen 12569
mp 409 1202 12570
intro 12571
dne 12572
intro 12573
gen 12574
gen 12575
mp 414 12462 12576
intro 12577
+ 796 17
= 12579 225
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 312 12584
imp 12585 89
+ 6041 112
= 12587 362
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 5879 12592
imp 12593 89
= 7 5233
imp 12595 89
all 12596
imp 12597 89
+ 6041 5
= 12599 362
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
imp 12598 12604
imp 12605 89
imp 12606 2100
imp 12594 12607
+ 6053 17
= 12609 449
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
imp 5264 12614
imp 12615 89
= 7 5260
imp 12617 89
all 12618
imp 12619 89
+ 6053 5
= 12621 449
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
imp 12620 12626
imp 12627 89
imp 12628 104
imp 12616 12629
all 12630
= 252 501
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 250 12636
imp 12637 89
= 264 501
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 263 12643
imp 12644 89
imp 12645 104
imp 12638 12646
all 12647
all 12648
spec 276 127 1202
spec 12649 278 12650
spec 12631 5 12651
spec 12608 1 12652
+ 5238 5
= 362 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 12598 12659
imp 12660 89
imp 12661 12606
+ 6075 5
= 12663 449
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 843 12668
imp 12669 89
imp 852 12670
all 12671
= 501 285
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 283 12677
imp 12678 89
= 294 501
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 283 12684
imp 12685 89
imp 12679 12686
all 12687
all 12688
spec 305 127 1202
spec 12689 112 12690
spec 12672 17 12691
spec 12662 5 12692
mp 321 12693 1202
mp 12586 12653 12694
spec 12662 1 12692
mp 333 12696 1202
mp 12154 12695 12697
intro 12698
intro 12699
gen 12700
gen 12701
gen 12702
gen 12703
gen 12704
mp 340 12578 12705
intro 12706
mp 291 1202 12204
intro 12708
dne 12709
mp 283 1202 12710
spec 12581 1 1202
= 12217 1
subst 12713 285 127 5818 12224
mp 295 12712 12714
intro 12715
mp 12583 1202 12716
intro 12717
gen 12718
mp 288 5809 12719
intro 12720
dne 12721
mp 298 12711 12722
intro 12723
intro 12724
gen 12725
gen 12726
gen 12727
gen 12728
mp 306 12707 12729
intro 12730
imp 236 89
all 12732
= 232 12362
= 2432 2483
= 127 112
imp 12735 12736
= 6643 13
= 225 5
imp 12738 12739
all 12740
spec 46 112 1202
spec 12741 17 12742
spec 12737 231 12743
+ 9658 127
= 12745 1
= 362 1
+ 9201 112
+ 9658 112
= 12748 12749
imp 664 2100
imp 121 12751
spec 214 5 1202
spec 12752 1 12753
= 386 226
imp 12755 89
all 12756
imp 12757 89
= 224 444
imp 12759 89
all 12760
imp 12761 89
+ 521 112
= 12763 362
+ 9201 127
= 12765 362
imp 12766 204
imp 12764 12767
imp 12762 12768
= 1128 1575
imp 12770 89
all 12771
imp 12772 89
+ 1334 127
= 12774 449
* 444 1
+ 12776 225
= 12777 449
imp 12778 204
imp 12775 12779
imp 12773 12780
all 12781
= 1286 1628
imp 12783 89
all 12784
imp 12785 89
+ 4925 225
= 12787 501
* 1575 1
+ 12789 17
= 12790 501
imp 12791 204
imp 12788 12792
imp 12786 12793
all 12794
all 12795
= 224 3475
imp 12797 89
all 12798
imp 12799 89
+ 11454 112
= 12801 971
* 1628 1
+ 12803 17
= 12804 971
imp 12805 204
imp 12802 12806
imp 12800 12807
all 12808
all 12809
all 12810
= 232 1388
= 235 1388
imp 12813 204
imp 12812 12814
imp 230 12815
all 12816
all 12817
all 12818
all 12819
spec 244 225 1202
spec 12820 127 12821
spec 12811 17 12822
spec 12796 112 12823
spec 12782 1 12824
spec 12769 5 12825
mp 12758 12826 1202
mp 236 12827 1202
mp 233 12828 1202
mp 108 12754 12829
= 1128 444
imp 12831 89
all 12832
imp 12833 89
= 12745 362
= 12748 362
imp 12836 664
imp 12835 12837
imp 12834 12838
= 1286 1575
imp 12840 89
all 12841
imp 12842 89
+ 1334 225
= 12844 449
+ 12776 127
= 12846 449
imp 12847 204
imp 12845 12848
imp 12843 12849
all 12850
= 1576 1628
imp 12852 89
all 12853
imp 12854 89
+ 4925 362
= 12856 501
imp 12857 12792
imp 12855 12858
all 12859
all 12860
spec 12811 112 12822
spec 12861 17 12862
spec 12851 5 12863
spec 12839 1 12864
mp 230 12865 1202
mp 233 12866 1202
mp 236 12867 1202
mp 204 12830 12868
subst 1118 5 1 12869 2959
subst 3002 1 5 12870 2289
refl 12362
law 12872
subst 12750 5 1 12871 12873
= 1 12763
refl 235
law 12876
subst 12875 235 225 1202 12877
subst 12747 235 12362 12874 12878
subst 12746 225 12362 12879 1202
mp 12734 12744 12880
mp 11544 1202 12881
intro 12882
gen 12883
mp 12733 1202 12884
intro 12885
dne 12886
mp 37 1202 12887
intro 12888
gen 12889
mp 255 1202 12890
intro 12891
dne 12892
intro 12893
mp 268 1202 1202
intro 12895
intro 12896
mp 270 1202 12897
intro 12898
dne 12899
mp 268 12894 12900
intro 12901
mp 270 1202 12439
intro 12903
dne 12904
mp 263 12902 12905
intro 12906
mp 271 12907 1202
intro 12908
mp 256 1202 1202
intro 12910
intro 12911
mp 258 1202 12912
intro 12913
dne 12914
mp 256 12909 12915
intro 12916
mp 250 1202 1202
intro 12918
intro 12919
mp 258 1202 12920
intro 12921
dne 12922
mp 250 12917 12923
intro 12924
mp 259 12925 1202
intro 12926
intro 12927
gen 12928
gen 12929
gen 12930
gen 12931
mp 277 12731 12932
intro 12933
s 12745
+ 12935 1
= 12936 12745
imp 12937 89
all 12938
imp 12939 89
spec 181 232 1202
+ 12763 1
= 12942 12745
imp 12943 89
all 12944
imp 12945 89
= 12936 12763
imp 12947 89
all 12948
imp 12949 89
+ 12032 225
s 12951
+ 12952 1
* 444 17
+ 12954 127
= 12953 12955
imp 12956 89
all 12957
imp 12958 89
+ 12955 1
= 12960 5
imp 12961 89
all 12962
imp 12963 89
= 12953 5
imp 12965 89
all 12966
imp 12967 89
imp 12964 12968
imp 12959 12969
* 1575 127
+ 12971 362
s 12972
+ 12973 1
= 12974 17
imp 12975 89
all 12976
imp 12977 89
= 12974 5
imp 12979 89
all 12980
imp 12981 89
imp 108 12982
imp 12978 12983
all 12984
s 232
spec 125 12986 1202
spec 12985 235 12987
spec 12970 232 12988
+ 9658 226
+ 12990 1
= 12991 12763
imp 12992 89
all 12993
imp 12994 89
= 12936 12990
imp 12996 89
all 12997
imp 12998 89
+ 12032 444
= 12953 13000
imp 13001 89
all 13002
imp 13003 89
+ 13000 1
= 13005 5
imp 13006 89
all 13007
imp 13008 89
imp 13009 12968
imp 13004 13010
spec 12985 12398 12987
spec 13011 235 13012
+ 9658 223
+ 13014 1
= 13015 12990
imp 13016 89
all 13017
imp 13018 89
= 12936 13014
imp 13020 89
all 13021
imp 13022 89
+ 12032 226
= 12953 13024
imp 13025 89
all 13026
imp 13027 89
+ 13024 1
= 13029 5
imp 13030 89
all 13031
imp 13032 89
imp 13033 12968
imp 13028 13034
+ 231 246
spec 12985 13036 12987
spec 13035 12398 13037
= 12986 13036
= 12935 1
imp 13040 12968
spec 110 12986 1202
spec 13041 13036 13042
= 1 13014
addS 231 112
law 13045
refl 13036
law 13047
subst 13044 13036 12986 13046 13048
mp 13039 13043 13049
mp 13023 13038 13050
+ 9658 1
= 13052 9658
imp 13053 89
all 13054
imp 13055 89
+ 12032 1
= 13057 12032
imp 13058 89
all 13059
imp 13060 89
= 1128 5
imp 13062 89
all 13063
imp 13064 89
+ 12032 5
= 13029 13066
imp 13067 89
all 13068
imp 13069 89
imp 13065 13070
imp 13061 13071
+ 12971 1
= 13073 12971
imp 13074 89
all 13075
imp 13076 89
+ 12971 17
+ 13078 1
+ 12971 5
= 13079 13080
imp 13081 89
all 13082
imp 13083 89
imp 108 13084
imp 13077 13085
all 13086
+ 4204 1
= 13088 112
imp 13089 89
all 13090
imp 13091 89
+ 4204 17
+ 13093 1
= 13094 135
imp 13095 89
all 13096
imp 13097 89
imp 108 13098
imp 13092 13099
all 13100
all 13101
spec 144 231 1202
spec 13102 231 13103
spec 13087 246 13104
spec 13072 223 13105
spec 92 231 1202
mp 13056 13106 13107
mp 230 13108 1202
mp 13019 13051 13109
mp 12999 13013 13110
+ 521 1
= 13112 12763
imp 13113 89
all 13114
imp 13115 89
= 12991 521
imp 13117 89
all 13118
imp 13119 89
= 13005 12954
imp 13121 89
all 13122
imp 13123 89
+ 12954 1
= 13125 5
imp 13126 89
all 13127
imp 13128 89
imp 13129 13009
imp 13124 13130
+ 12971 1575
+ 13132 1
= 13133 17
imp 13134 89
all 13135
imp 13136 89
= 13133 5
imp 13138 89
all 13139
imp 13140 89
imp 108 13141
imp 13137 13142
all 13143
spec 125 12398 1202
spec 13144 234 13145
spec 13131 235 13146
* 226 168
+ 13148 1
= 13149 521
imp 13150 89
all 13151
imp 13152 89
= 12991 13148
imp 13154 89
all 13155
imp 13156 89
* 444 246
= 13005 13158
imp 13159 89
all 13160
imp 13161 89
+ 13158 1
= 13163 5
imp 13164 89
all 13165
imp 13166 89
imp 13167 13009
imp 13162 13168
spec 13144 12394 13145
spec 13169 234 13170
= 12398 12394
= 12990 1
imp 13173 13009
spec 110 12398 1202
spec 13174 12394 13175
= 1 13148
mulS 223 5
law 13178
refl 12394
law 13180
subst 13177 12394 12398 13179 13181
mp 13172 13176 13182
mp 13157 13171 13183
= 13163 1334
imp 13185 89
all 13186
imp 13187 89
imp 3776 13188
imp 12031 13189
= 1576 1575
imp 13191 89
all 13192
imp 13193 89
* 1575 17
+ 13195 1
= 13196 4925
imp 13197 89
all 13198
imp 13199 89
imp 108 13200
imp 13194 13201
all 13202
= 1629 112
imp 13204 89
all 13205
imp 13206 89
* 1628 17
+ 13208 1
= 13209 148
imp 13210 89
all 13211
imp 13212 89
imp 108 13213
imp 13207 13214
all 13215
all 13216
spec 157 223 1202
spec 13217 223 13218
spec 13203 6 13219
spec 13190 1 13220
mp 12027 13221 12065
mp 186 13222 1202
mp 13153 13184 13223
mp 13120 13147 13224
= 235 235
spec 13114 17 1202
mp 13226 13227 12877
intro 13228
mp 13116 13225 13229
mp 12995 13111 13230
mp 12950 12989 13231
= 235 232
= 12763 1
imp 13234 12964
spec 110 235 1202
spec 13235 232 13236
= 1 12745
refl 232
law 13239
subst 13238 232 225 1202 13240
subst 13234 225 232 13241 1202
mp 13233 13237 13242
mp 12946 13232 13243
mp 12940 12941 13244
intro 13245
imp 204 89
spec 221 1 1202
spec 220 5 13248
mp 13247 13249 1202
mp 186 13246 13250
intro 13251
dne 13252
intro 13253
intro 13254
intro 13255
gen 13256
gen 13257
gen 13258
gen 13259
gen 13260
gen 13261
mp 245 12934 13262
intro 13263
imp 3002 89
spec 209 5 8312
imp 672 664
spec 206 5 1202
spec 13267 1 13268
mp 200 13269 1202
mp 204 13266 13270
spec 2101 1 2102
subst 3002 1 5 1202 2289
mp 104 13272 13273
mp 108 1202 13274
intro 13275
mp 13265 13271 13276
intro 13277
gen 13278
gen 13279
mp 222 13264 13280
intro 13281
spec 5177 1 5178
spec 8082 5 13283
spec 4025 1 4026
mp 108 13285 1202
mp 187 13286 1202
mp 186 13284 13287
mp 204 13288 1202
mp 5159 5160 13289
intro 13290
dne 13291
intro 13292
intro 13293
gen 13294
gen 13295
mp 215 13282 13296
intro 13297
mp 192 10568 1202
= 224 112
imp 13300 89
all 13301
imp 13302 89
spec 13301 1 1202
+ 223 5
= 13305 1
= 1 133
refl 135
law 13308
subst 13307 135 17 1202 13309
subst 1107 17 135 13310 2036
= 13305 128
+ 51 2483
+ 112 193
+ 127 6
= 1 13315
= 13315 1
+ 112 415
+ 127 3176
= 13319 1
+ 51 113
+ 51 4733
= 13322 415
spec 2448 1 2449
refl 13321
law 13325
subst 13323 113 2483 13324 13326
+ 127 415
+ 51 128
= 13328 13329
spec 6877 51 6878
spec 13330 1 13331
subst 13320 13321 13313 13327 13332
= 13315 128
refl 13314
law 13335
subst 13334 193 415 9073 13336
subst 13317 13318 13313 13333 13337
subst 13316 13314 13313 13338 13336
+ 2444 1
+ 6612 5
= 13341 1
+ 6612 1
= 13343 13329
spec 8481 112 8482
spec 13344 1 13345
subst 13342 13321 13313 13327 13346
= 13305 13
refl 386
law 13349
subst 13348 246 2444 7479 13350
subst 13306 13340 13313 13347 13351
subst 13306 13313 13314 13339 13352
subst 13312 193 5 9807 13353
subst 13306 135 17 13311 13354
mp 8077 13304 13355
intro 13356
mp 13303 1202 13357
intro 13358
gen 13359
mp 196 13299 13360
intro 13361
dne 13362
mp 8080 1202 13363
intro 13364
= 112 113
= 1 2492
refl 2490
law 13368
subst 13367 2490 17 2496 13369
subst 13366 0 1 10573 13370
subst 1908 25 5 1202 13371
mp 37 1202 13372
intro 13373
dne 13374
mp 8080 1202 13375
intro 13376
mp 192 13365 13377
intro 13378
dne 13379
mp 8080 1202 13380
intro 13381
gen 13382
mp 107 1202 13383
intro 13384
dne 13385
intro 13386
intro 13387
gen 13388
gen 13389
mp 211 13298 13390
intro 13391
imp 186 89
= 8 168
imp 13394 89
all 13395
imp 13396 89
imp 13393 13397
all 13398
imp 206 13399
all 13400
imp 97 89
imp 13402 10601
all 13403
ind 206
mp 97 1202 2283
intro 13406
dne 13407
intro 13408
gen 13409
mp 13404 13405 13410
= 25 246
imp 13412 89
all 13413
imp 13414 89
spec 175 1 1202
spec 174 17 13416
imp 10659 709
spec 13418 1 1202
= 224 6
imp 13420 89
all 13421
imp 13422 89
imp 885 13423
spec 175 17 1202
spec 13424 1 13425
mp 121 13426 1202
subst 5174 193 5 9807 13427
mp 8080 1202 13428
intro 13429
mp 672 13419 13430
mp 664 13417 13431
subst 10655 193 5 9807 13432
mp 13415 1202 13433
intro 13434
gen 13435
mp 196 13299 13436
intro 13437
dne 13438
mp 13397 1202 13439
intro 13440
spec 97 6 1202
subst 10584 0 1 10573 13442
mp 13397 1202 13443
intro 13444
mp 192 13441 13445
intro 13446
dne 13447
intro 13448
gen 13449
intro 13450
gen 13451
mp 13401 13411 13452
mp 207 13392 13453
intro 13454
= 193 0
imp 13456 89
= 6 193
imp 13458 89
all 13459
imp 13460 89
imp 13457 13461
imp 198 13462
all 13463
= 0 0
imp 13465 89
= 0 193
imp 13467 89
all 13468
imp 13469 89
imp 13466 13470
ind 198
mp 13465 1202 2750
intro 13473
dne 13474
intro 13475
mp 13471 13472 13476
= 193 193
spec 13459 1 1202
refl 193
law 13480
mp 13478 13479 13481
intro 13482
intro 13483
intro 13484
gen 13485
mp 13464 13477 13486
mp 199 13455 13487
intro 13488
mp 186 13284 1202
spec 109 5 2286
subst 1118 5 1 1202 2959
mp 3002 13491 13492
mp 204 13490 13493
mp 5159 5160 13494
intro 13495
intro 13496
gen 13497
gen 13498
mp 190 13489 13499
intro 13500
nz 1
law 13502
+ 5 193
= 13504 3187
+ 1 6
= 13506 9059
= 6 0
imp 13507 13508
+ 1 168
= 13510 13
= 168 5
imp 13511 13512
all 13513
spec 46 193 1202
spec 13514 0 13515
spec 13509 5 13516
+ 17 6
= 13518 1
= 1 2490
refl 3187
law 13521
subst 13520 3187 5 3191 13522
subst 9029 5 3187 13523 1202
+ 17 3176
= 13525 1
+ 17 415
= 13527 9038
spec 6721 51 6722
spec 13528 1 13529
subst 13526 7938 9026 9036 13530
= 13518 25
refl 13504
law 13533
subst 13532 193 415 9073 13534
subst 13519 7937 9026 13531 13535
subst 13519 9026 7 9048 13536
subst 13519 7 3187 13524 13537
mp 13505 13517 13538
mp 13456 13503 13539
mp 89 1202 13540
intro 13541
gen 13542
mp 179 1202 13543
intro 13544
dne 13545
intro 13546
gen 13547
mp 182 13501 13548
intro 13549
spec 10934 1 1202
+ 246 5
= 13552 193
= 1 135
refl 25
law 13555
subst 13554 25 5 1202 13556
subst 1118 5 25 13557 2959
= 13552 1
+ 51 42
s 25
s 135
= 1 13562
= 13562 1
+ 42 51
+ 5 112
+ 13566 51
= 13567 1
+ 1 2442
spec 7939 17 7941
+ 1 2482
+ 5 2487
= 13572 8
refl 13571
law 13574
subst 13573 2482 2442 2486 13575
+ 13566 1
= 13577 6719
spec 22 17 6420
spec 13578 51 13579
subst 13568 13571 13569 13576 13580
subst 13568 13569 13560 13570 13581
s 42
= 1 13567
+ 42 0
s 13585
+ 13566 0
s 13587
= 13588 193
add0 42
law 13590
refl 13586
law 13592
subst 13589 13585 42 13591 13593
addS 42 0
law 13595
subst 13568 13586 13583 13594 13596
refl 13565
law 13598
subst 13584 13565 13583 13597 13599
= 13562 193
spec 2484 1 2485
refl 13561
law 13603
subst 13601 25 42 13602 13604
subst 13564 13583 13565 13600 13605
subst 13564 13565 13560 13582 13606
subst 13563 13561 13560 13607 13604
+ 2444 5
= 13609 1
+ 51 135
= 13611 415
refl 9038
law 13613
subst 13612 25 42 13602 13614
= 13340 13321
spec 8481 17 8482
spec 13616 1 13617
subst 13610 9038 13560 13615 13618
= 13552 13
refl 169
law 13621
subst 13620 168 2442 2506 13622
subst 13559 9037 13560 13619 13623
subst 13559 13560 13561 13608 13624
subst 13553 25 5 13558 13625
mp 170 13551 13626
intro 13627
mp 10936 1202 13628
intro 13629
gen 13630
mp 107 1202 13631
intro 13632
dne 13633
intro 13634
gen 13635
gen 13636
mp 176 13550 13637
intro 13638
spec 130 1 1202
+ 113 5
= 13641 18
= 7184 113
= 4733 112
imp 13643 13644
= 4609 8
= 4608 5
imp 13646 13647
all 13648
spec 40 113 1202
spec 13649 17 13650
spec 13645 5 13651
+ 4733 17
= 13653 1
+ 1 13566
+ 133 5
= 1 13656
= 13656 1
+ 17 127
+ 13659 5
= 13660 1
+ 5 2483
spec 32 112 6737
+ 17 4733
= 13664 25
refl 6719
law 13666
subst 13665 113 2483 13324 13667
+ 13659 1
+ 17 128
= 13669 13670
spec 6377 112 6378
spec 13671 1 13672
subst 13661 6719 13662 13668 13673
subst 13661 13662 13655 13663 13674
= 13656 13
spec 2448 5 2449
refl 159
law 13678
subst 13676 135 13566 13677 13679
subst 13658 13577 13655 13675 13680
subst 13657 159 13655 13681 13679
+ 2483 5
+ 5 127
+ 13684 17
= 13685 1
+ 1 135
+ 5 133
= 13688 8
refl 13687
law 13690
subst 13689 135 13566 13677 13691
+ 13684 1
= 13693 6886
spec 22 112 6420
spec 13694 5 13695
subst 13686 13687 13655 13692 13696
= 13653 42
refl 13641
law 13699
subst 13698 113 2483 13324 13700
subst 13654 13683 13655 13697 13701
subst 13654 13655 159 13682 13702
subst 13654 159 18 1202 13703
mp 13642 13652 13704
mp 114 13640 13705
intro 13706
mp 132 1202 13707
intro 13708
gen 13709
mp 162 1202 13710
intro 13711
dne 13712
intro 13713
gen 13714
gen 13715
gen 13716
mp 167 13639 13717
intro 13718
* 225 112
+ 13720 1
= 13721 146
imp 13722 89
all 13723
imp 13724 89
* 362 127
+ 13726 1
= 13727 13720
imp 13728 89
all 13729
imp 13730 89
+ 7095 2434
+ 13720 13732
= 13733 146
spec 13729 13732 1202
+ 3493 64
+ 13726 13736
= 13737 548
= 1 6263
refl 801
law 13740
subst 13739 801 127 1202 13741
subst 1228 127 801 13742 5817
* 6263 5
+ 3493 13744
+ 13726 13745
* 6263 1
= 13746 13747
= 1 4733
refl 113
law 13750
subst 13749 113 17 1202 13751
subst 1107 17 113 13752 2036
= 13746 1
+ 7095 1021
+ 2358 13755
+ 64 13756
* 801 113
* 6263 4733
= 1 13759
= 13759 1
+ 5 225
* 13762 2483
+ 17 362
* 13764 13684
= 13765 1
+ 64 7095
+ 2358 1021
+ 13767 13768
+ 7118 3493
+ 363 3369
+ 13770 13771
= 13772 1
+ 7095 13768
+ 64 13774
+ 3493 13771
+ 7118 13776
= 13777 7135
+ 3493 6347
+ 363 8466
= 13779 13780
spec 9477 2358 9478
spec 13781 1021 13782
refl 13775
law 13784
subst 13778 13774 13756 13783 13785
+ 13770 1
+ 7118 8466
= 13787 13788
spec 7251 7095 7252
spec 13789 13768 13790
subst 13773 13775 13757 13786 13791
* 5 2483
* 225 2483
+ 13793 13794
* 17 13684
* 362 13684
+ 13796 13797
= 13798 1
+ 13767 13794
+ 13770 13797
= 13801 13787
= 13797 1
+ 2471 13720
+ 2706 13726
= 13805 1
+ 2358 13720
+ 363 13726
= 13808 6347
spec 6951 112 6952
refl 13807
law 13811
subst 13809 13720 1021 13810 13812
+ 1 13726
= 13805 13814
refl 13804
law 13816
subst 13815 2471 2358 6953 13817
subst 13806 13807 13768 13813 13818
* 362 8
+ 2706 6950
= 13820 13821
* 449 8
* 449 5
+ 13824 9621
= 13823 13825
all 13826
spec 74 225 1202
spec 13827 1 13828
spec 13822 112 13829
subst 13803 13804 13768 13819 13830
refl 13800
law 13832
subst 13802 13794 13768 13831 13833
+ 1 13797
= 13798 13835
= 13796 1
+ 59 7095
+ 69 3493
= 13839 9319
refl 13838
law 13841
subst 13840 59 64 8526 13842
spec 6486 1 6487
spec 72 112 13844
subst 13837 13838 13767 13843 13845
refl 13795
law 13847
subst 13836 13793 13767 13846 13848
subst 13799 13800 13769 13834 13849
* 13764 1
+ 70 6950
= 13851 13852
* 135 1
+ 638 59
= 13854 13855
all 13856
spec 80 5 1202
spec 13857 225 13858
spec 13853 2483 13859
subst 13766 13795 13769 13850 13860
subst 13766 13769 13757 13792 13861
* 13762 113
* 13764 4733
= 13864 13851
refl 13863
law 13866
subst 13865 113 2483 13324 13867
* 1 4733
= 13759 13869
spec 6574 5 6575
refl 13758
law 13872
subst 13870 801 13762 13871 13873
subst 13761 13863 13763 13868 13874
subst 13761 13763 13757 13862 13875
subst 13760 13758 13757 13876 13873
+ 2358 7095
+ 64 13878
+ 1021 13879
+ 363 3493
+ 7118 13881
+ 3369 13882
= 13883 1
+ 1021 13878
+ 64 13885
+ 3369 13881
+ 7118 13887
= 13888 7135
= 13887 1
+ 1021 7095
+ 2358 13891
+ 3369 3493
+ 363 13893
= 13894 6347
+ 3369 1
+ 1 3369
= 13896 13897
spec 15 1021 1202
spec 13898 7095 13899
refl 13892
law 13901
subst 13895 13891 13755 13900 13902
+ 3369 6347
+ 363 13896
= 13904 13905
+ 3403 8
+ 3403 1
+ 5 13908
= 13907 13909
all 13910
spec 34 1021 1202
spec 13911 2358 13912
spec 13906 7095 13913
subst 13890 13892 13756 13903 13914
refl 13886
law 13916
subst 13889 13885 13756 13915 13917
+ 3369 7135
+ 7118 13896
= 13919 13920
spec 13911 64 13912
spec 13921 13878 13922
subst 13884 13886 13757 13918 13923
* 801 1
+ 7095 13925
+ 1021 13926
+ 3369 13745
= 13928 13896
= 13745 1
+ 64 2358
+ 7095 13931
+ 7118 363
+ 3493 13933
= 13934 1
+ 7095 2358
+ 64 13936
+ 3493 363
+ 7118 13938
= 13939 7135
spec 9320 2358 9321
refl 13937
law 13942
subst 13940 13936 13878 13941 13943
+ 3493 7135
= 13945 13788
spec 9477 64 9478
spec 13946 2358 13947
subst 13935 13937 13879 13944 13948
= 13745 8466
= 13744 1
* 13762 1
* 13764 5
= 13953 1
+ 59 2471
+ 69 2706
= 13956 1
+ 64 2471
+ 7118 2706
= 13959 7135
refl 13958
law 13961
subst 13960 2471 2358 6953 13962
= 13956 6957
refl 13955
law 13965
subst 13964 59 64 8526 13966
subst 13957 13958 13931 13963 13967
spec 13853 1 13859
subst 13954 13955 13931 13968 13969
= 13744 64
refl 13925
law 13972
subst 13971 801 13762 13871 13973
subst 13951 13952 13931 13970 13974
refl 13926
law 13976
subst 13950 13925 13931 13975 13977
subst 13930 13932 13879 13949 13978
refl 13927
law 13980
subst 13929 13926 13879 13979 13981
+ 1 13745
= 13746 13983
+ 13720 13926
refl 13985
law 13986
subst 13984 13720 1021 13810 13987
subst 13754 13927 13880 13982 13988
subst 13754 13880 13757 13924 13989
subst 13754 13757 13758 13877 13990
subst 13748 113 17 13753 13991
subst 13738 801 127 13743 13992
mp 13734 13735 13993
intro 13994
mp 13731 1202 13995
intro 13996
gen 13997
mp 116 1202 13998
intro 13999
dne 14000
mp 13725 1202 14001
intro 14002
gen 14003
mp 131 1202 14004
intro 14005
dne 14006
intro 14007
intro 14008
gen 14009
gen 14010
gen 14011
gen 14012
mp 158 13719 14013
intro 14014
+ 225 112
+ 14016 1
= 14017 133
imp 14018 89
all 14019
imp 14020 89
+ 362 127
+ 14022 1
= 14023 14016
imp 14024 89
all 14025
imp 14026 89
+ 14016 8
= 14028 133
spec 14025 8 1202
+ 14022 18
= 14031 2483
+ 6263 1
= 14031 14033
= 14031 1
+ 112 225
+ 5 14036
+ 1 14037
+ 801 113
+ 6263 4733
= 1 14040
= 14040 1
+ 13762 2483
+ 13764 13684
= 14044 1
+ 1 14036
+ 5 14046
spec 32 14036 6737
+ 225 2483
+ 5 14049
+ 362 13684
+ 17 14051
= 14052 25
= 14051 1
+ 1 14016
+ 5 14022
= 14056 8
spec 6574 112 6575
refl 14055
law 14059
subst 14057 14016 14036 14058 14060
+ 362 8
+ 5 1974
= 14062 14063
+ 449 8
+ 5 2714
= 14065 14066
all 14067
spec 34 225 1202
spec 14068 1 14069
spec 14064 112 14070
subst 14054 14055 14046 14061 14071
refl 14050
law 14073
subst 14053 14049 14046 14072 14074
+ 13764 1
+ 17 1974
= 14076 14077
spec 6377 225 6378
spec 14078 2483 14079
subst 14045 14050 14047 14075 14080
subst 14045 14047 14038 14048 14081
+ 13762 113
+ 13764 4733
= 14084 14076
refl 14083
law 14086
subst 14085 113 2483 13324 14087
+ 1 4733
= 14040 14089
refl 14039
law 14091
subst 14090 801 13762 13871 14092
subst 14042 14083 14043 14088 14093
subst 14042 14043 14038 14082 14094
subst 14041 14039 14038 14095 14092
+ 14036 13
+ 127 362
+ 14098 6429
= 14099 1
+ 1 13762
+ 112 14101
+ 5 13764
+ 127 14103
= 14104 1
+ 112 13762
+ 1 14106
+ 127 13764
+ 5 14108
= 14109 8
+ 127 25
= 14111 13670
spec 6877 5 6878
spec 14112 225 14113
refl 14107
law 14115
subst 14110 14106 14037 14114 14116
spec 6887 13762 6888
subst 14105 14107 14038 14117 14118
+ 225 13
+ 112 14120
+ 362 6429
+ 127 14122
= 14123 128
= 14122 1
+ 1 801
+ 5 6263
= 14127 8
refl 14126
law 14129
subst 14128 801 13762 13871 14130
spec 14064 5 14070
subst 14125 14126 14101 14131 14132
refl 14121
law 14134
subst 14124 14120 14101 14133 14135
+ 14098 1
+ 127 1974
= 14137 14138
+ 801 1
= 14140 6874
all 14141
spec 23 112 1202
spec 14142 225 14143
spec 14139 13 14144
subst 14100 14121 14102 14136 14145
subst 14100 14102 14038 14119 14146
+ 14036 8
+ 14098 18
= 14149 14137
refl 14148
law 14151
subst 14150 8 13 6679 14152
+ 1 18
= 14031 14154
refl 14028
law 14156
subst 14155 14016 14036 14058 14157
subst 14035 14148 14097 14153 14158
subst 14035 14097 14038 14147 14159
subst 14035 14038 14039 14096 14160
subst 14034 113 17 13753 14161
subst 14032 801 127 13743 14162
mp 14029 14030 14163
intro 14164
mp 14027 1202 14165
intro 14166
gen 14167
mp 116 1202 14168
intro 14169
dne 14170
mp 14021 1202 14171
intro 14172
gen 14173
mp 131 1202 14174
intro 14175
dne 14176
intro 14177
intro 14178
gen 14179
gen 14180
gen 14181
gen 14182
mp 145 14015 14183
intro 14184
= 6885 17
spec 10848 8 1202
+ 225 18
= 14188 1
= 14188 13
= 1 4608
subst 14191 4733 112 1202 4740
refl 112
law 14193
subst 1203 112 4733 14192 14194
+ 1 13684
+ 4608 5
= 1 14197
= 14197 1
+ 4916 5
= 14200 1
+ 5 2432
spec 32 127 6737
+ 17 801
= 14204 25
spec 6644 1 6645
refl 6886
law 14207
subst 14205 128 2432 14206 14208
+ 4916 1
+ 17 1867
= 14210 14211
spec 6377 127 6378
spec 14212 1 14213
subst 14201 6886 14202 14209 14214
subst 14201 14202 14196 14203 14215
= 14197 13
spec 6644 5 6645
refl 7184
law 14219
subst 14217 4733 13684 14218 14220
subst 14199 13693 14196 14216 14221
subst 14198 7184 14196 14222 14220
+ 127 13
+ 225 6429
= 14225 1
+ 5 4608
= 14227 8
refl 14089
law 14229
subst 14228 4733 13684 14218 14230
all 14064
spec 34 127 1202
spec 14232 1 14233
spec 6876 5 14234
subst 14226 14089 14196 14231 14235
= 14188 1867
refl 6885
law 14238
subst 14237 8 13 6679 14239
subst 14189 14224 14196 14236 14240
subst 14189 14196 7184 14223 14241
subst 14190 4733 112 14195 14242
subst 14189 113 17 13753 14243
mp 14186 14187 14244
intro 14245
mp 10850 1202 14246
intro 14247
gen 14248
mp 116 1202 14249
intro 14250
dne 14251
mp 2068 1202 14252
intro 14253
gen 14254
mp 116 1202 14255
intro 14256
dne 14257
intro 14258
intro 14259
gen 14260
gen 14261
gen 14262
mp 126 14185 14263
intro 14264
= 3187 1
spec 106 0 1202
= 2490 1
subst 14268 5 1 1202 3191
mp 14266 14267 14269
intro 14270
intro 14271
gen 14272
gen 14273
mp 111 14265 14274
intro 14275
= 9054 193
spec 100 51 1202
= 1 6
subst 14279 193 415 9073 13481
subst 9058 415 193 14280 9056
mp 14277 14278 14281
intro 14282
gen 14283
mp 103 14276 14284
intro 14285
spec 95 1 1202
spec 3 1 1202
mp 3 14287 14288
intro 14289
gen 14290
mp 98 14286 14291
intro 14292
= 9059 1
spec 90 0 1202
mp 14294 14295 9063
intro 14296
gen 14297
mp 93 14293 14298
intro 14299
* 69 193
* 5 193
* 17 14302
= 14301 14303
imp 84 14304
all 14305
* 59 0
* 1 0
* 5 14308
= 14307 14309
ind 84
* 69 0
= 14312 1
= 2222 70
= 1 2260
mul0 1
law 14316
refl 14308
law 14318
subst 14315 14308 0 14317 14319
refl 2260
law 14321
subst 14314 0 14308 14320 14322
= 1 2222
subst 14324 2260 0 2270 14322
subst 2741 2260 14309 14323 14325
mul0 59
law 14327
subst 14313 0 14309 14326 14328
mp 14310 14311 14329
* 694 6
= 14331 1
+ 82 69
* 694 5
+ 14334 694
= 14335 1
+ 83 69
+ 9729 694
= 14338 1
+ 59 5
* 17 14340
+ 69 17
* 112 14342
= 14343 638
* 17 6
= 1 14345
mulS 5 1
law 14347
refl 14302
law 14349
subst 14346 14302 14340 14348 14350
refl 14341
law 14352
subst 14344 14340 14302 14351 14353
= 1 14343
+ 69 1
* 112 14356
+ 9729 638
= 14357 14358
spec 7315 59 7316
spec 14359 5 14360
subst 14355 14341 14337 14361 14353
subst 14339 14341 14303 14354 14362
= 14335 8831
refl 14333
law 14365
subst 14364 82 83 1202 14366
subst 14336 14337 14303 14363 14367
mulS 69 1
law 14369
subst 14332 14333 14303 14368 14370
intro 14371
gen 14372
mp 14306 14330 14373
gen 14374
gen 14375
mp 87 14300 14376
intro 14377
+ 112 17
* 14379 5
= 14380 1
* 1 18
* 5 14379
= 14383 1
+ 3292 64
+ 7095 7118
= 14386 1
+ 70 64
+ 148 7118
+ 148 1
= 14389 14390
spec 66 1 1202
spec 65 5 14392
refl 14388
law 14394
subst 14391 64 59 14393 14395
+ 1 7118
= 14386 14397
spec 65 17 14392
refl 14385
law 14400
subst 14398 3292 70 14399 14401
subst 14387 14388 77 14396 14402
* 5 113
+ 7095 59
= 14404 14405
spec 73 17 2841
spec 14406 5 14407
subst 14384 14385 77 14403 14408
* 14379 1
* 1 14379
= 14410 14411
spec 66 18 1202
spec 14412 1 14413
subst 14381 14382 77 14409 14414
gen 14415
gen 14416
gen 14417
mp 81 14378 14418
intro 14419
* 17 13504
* 17 193
+ 69 14422
= 14421 14423
imp 72 14424
all 14425
* 5 9059
+ 59 2260
= 14427 14428
ind 72
* 17 3187
= 14431 1
= 69 1
+ 59 0
+ 69 0
= 14435 14356
refl 14434
law 14437
subst 14436 0 2260 14325 14438
= 1 14435
add0 59
law 14441
subst 14440 14434 59 14442 14438
subst 14433 14434 14428 14439 14443
= 14431 70
refl 14427
law 14446
subst 14445 9059 1 9063 14447
subst 14432 59 14428 14444 14448
mp 14429 14430 14449
* 112 13518
= 14451 1
* 17 9
s 18
* 112 14454
= 14455 1
+ 68 17
* 112 18
+ 14458 112
= 14459 1
+ 71 17
+ 694 148
+ 14462 112
= 14463 1
+ 70 17
+ 69 14465
+ 148 112
+ 694 14467
= 14468 1093
* 112 6
= 1 14470
mulS 17 1
law 14472
refl 14422
law 14474
subst 14471 14422 14465 14473 14475
refl 14466
law 14477
subst 14469 14465 14422 14476 14478
+ 14462 1
+ 694 14390
= 14480 14481
+ 1855 5
+ 14483 1
+ 1855 8
= 14484 14485
all 14486
spec 23 69 1202
spec 14487 70 14488
spec 14482 17 14489
subst 14464 14466 14423 14479 14490
= 14459 2483
refl 14457
law 14493
subst 14492 68 71 1202 14494
subst 14460 14461 14423 14491 14495
mulS 17 8
law 14497
subst 14456 14457 14423 14496 14498
= 14451 638
addS 5 1
law 14501
refl 14421
law 14503
subst 14500 13504 9 14502 14504
subst 14452 14453 14423 14499 14505
intro 14506
gen 14507
mp 14426 14450 14508
gen 14509
gen 14510
mp 75 14420 14511
intro 14512
= 14302 12141
imp 65 14514
all 14515
= 14308 48
ind 65
= 2260 1
* 0 5
= 1 14520
spec 49 1 1202
refl 48
law 14523
subst 14521 48 0 14522 14524
subst 14519 0 48 14525 14317
mp 14517 14518 14526
= 14345 1
= 14342 1
+ 64 5
* 6 17
= 1 14531
spec 62 1 1202
spec 61 5 14533
refl 12141
law 14535
subst 14532 12141 14530 14534 14536
= 14342 42
refl 14340
law 14539
subst 14538 59 64 1202 14540
subst 14529 14530 12141 14537 14541
subst 14528 14340 12141 14542 14348
intro 14543
gen 14544
mp 14516 14527 14545
gen 14546
mp 67 14513 14547
intro 14548
* 6 193
+ 14302 193
= 14550 14551
imp 61 14552
all 14553
+ 14308 0
= 12282 14555
ind 61
= 12286 1
+ 2260 0
= 1 14559
add0 14308
law 14561
refl 14555
law 14563
subst 14560 14555 14308 14562 14564
subst 2741 14308 14555 14565 14320
subst 14558 0 14555 14566 12290
mp 14556 14557 14567
* 168 6
= 14569 1
+ 9284 168
= 14571 1
+ 60 6
+ 69 5
+ 14574 168
= 14575 1
+ 60 5
s 14577
+ 14574 17
s 14579
= 14580 1
+ 14340 1
s 14582
+ 14342 5
s 14584
= 14585 1
+ 14340 193
+ 14342 6
= 14588 13506
refl 14587
law 14590
subst 14589 14340 14302 14351 14591
= 1 14588
addS 14340 1
law 14594
subst 14593 14587 14583 14595 14591
subst 14586 14587 14551 14592 14596
= 14580 193
+ 14574 1
+ 14356 5
= 14599 14600
+ 784 1
+ 1093 5
= 14602 14603
all 14604
spec 29 59 1202
spec 14605 1 14606
spec 14601 5 14607
refl 14578
law 14609
subst 14598 14577 14582 14608 14610
subst 14581 14583 14551 14597 14611
addS 60 5
law 14613
subst 14576 14578 14551 14612 14614
= 14571 13510
subst 14616 58 60 1202 12410
subst 14572 14573 14551 14615 14617
mulS 6 1
law 14619
subst 14570 12408 14551 14618 14620
intro 14621
gen 14622
mp 14554 14568 14623
gen 14624
mp 63 14549 14625
intro 14626
* 51 193
= 14628 193
imp 56 14629
all 14630
* 51 0
= 14632 0
ind 56
mul0 51
law 14635
mp 14633 14634 14636
* 51 6
= 14638 1
+ 55 51
+ 343 51
= 14641 1
+ 55 0
s 14643
+ 343 0
s 14645
= 14646 1
s 55
= 344 193
refl 14648
law 14650
subst 14649 55 1 1202 14651
= 14646 193
add0 55
law 14654
refl 14644
law 14656
subst 14653 14643 55 14655 14657
subst 14647 14648 193 14652 14658
addS 55 0
law 14660
subst 14642 14644 193 14659 14661
mulS 51 1
law 14663
subst 14639 14640 193 14662 14664
intro 14665
gen 14666
mp 14631 14637 14667
mp 57 14627 14668
intro 14669
= 2822 1
+ 14308 1
+ 2260 5
= 14673 1
= 14673 13
refl 14672
law 14676
subst 14675 14308 0 14317 14677
subst 14674 2 1 14288 14678
mulS 1 0
law 14680
subst 14671 14672 1 14679 14681
gen 14682
mp 54 14670 14683
intro 14684
* 0 193
= 14686 0
imp 49 14687
all 14688
* 0 0
= 14690 0
ind 49
mul0 0
law 14693
mp 14691 14692 14694
= 3167 1
+ 48 0
+ 14520 0
= 14698 1
add0 48
law 14700
subst 14699 48 0 1202 14701
mulS 0 1
law 14703
subst 14696 14697 0 14702 14704
intro 14705
gen 14706
mp 14689 14695 14707
mp 50 14685 14708
intro 14709
= 113 25
imp 14711 11544
= 128 8
= 127 5
imp 14713 14714
all 14715
spec 40 17 1202
spec 14716 5 14717
spec 14712 1 14718
= 135 1
= 13566 1
spec 14 5 9055
subst 14721 13 8 14722 1202
subst 14720 42 8 14723 13602
mp 36 14719 14724
intro 14725
gen 14726
gen 14727
gen 14728
mp 47 14710 14729
intro 14730
+ 17 193
= 14732 13504
imp 14733 37
imp 38 14734
all 14735
= 3187 9059
imp 14737 104
ind 38
subst 14268 9059 1 9063 1202
subst 2100 3187 1 14740 13523
intro 14741
mp 14738 14739 14742
= 13561 9
inj 25 8
law 14745
+ 112 6
= 14747 1
subst 14748 13504 9 14502 1202
= 1 14747
addS 17 1
law 14751
refl 14732
law 14753
subst 14750 14732 13561 14752 14754
subst 13564 14732 9 14749 14755
mp 14744 14746 14756
mp 36 1202 14757
intro 14758
intro 14759
gen 14760
mp 14736 14743 14761
gen 14762
gen 14763
mp 41 14731 14764
intro 14765
+ 112 18
= 14767 1
+ 14379 5
= 14769 1
+ 6429 1
+ 17 112
+ 14772 1
= 14773 7162
spec 6377 17 6378
spec 14774 1 14775
= 14769 13
spec 2484 5 2485
refl 19
law 14779
subst 14777 18 6429 14778 14780
subst 14770 14771 31 14776 14781
= 1 14769
+ 14379 1
= 14784 7161
spec 7186 5 7187
spec 14785 1 14786
subst 14783 19 20 14787 14780
subst 14768 19 31 14782 14788
gen 14789
gen 14790
gen 14791
mp 35 14766 14792
intro 14793
+ 17 13
+ 135 17
= 1 14796
spec 7186 1 7187
spec 6376 5 14798
refl 26
law 14800
subst 14797 26 14795 14799 14801
= 14767 113
refl 20
law 14804
subst 14803 8 13 6679 14805
subst 14768 14795 26 14802 14806
subst 14770 20 26 14807 14787
gen 14808
gen 14809
gen 14810
mp 30 14794 14811
intro 14812
+ 18 193
+ 17 13504
= 14814 14815
imp 21 14816
all 14817
+ 8 0
+ 5 9059
= 14819 14820
ind 21
+ 18 0
= 14823 1
= 18 25
= 1 3187
refl 9059
law 14827
subst 14826 9059 1 9063 14828
refl 8
law 14830
subst 14825 1 9059 14829 14831
add0 8
law 14833
subst 14824 8 14820 14832 14834
mp 14821 14822 14835
+ 14379 6
= 14837 1
s 19
s 14769
= 14840 1
s 20
s 14767
= 14843 1
+ 17 9
+ 112 14454
= 14846 113
= 1 13518
subst 14848 13504 9 14502 13534
refl 14845
law 14850
subst 14847 9 13504 14849 14851
= 1 14846
addS 17 8
law 14854
subst 14853 14845 14842 14855 14851
subst 14844 14845 14815 14852 14856
= 14840 193
refl 14839
law 14859
subst 14858 19 20 1202 14860
subst 14841 14842 14815 14857 14861
addS 18 1
law 14863
subst 14838 14839 14815 14862 14864
intro 14865
gen 14866
mp 14818 14836 14867
gen 14868
gen 14869
mp 24 14813 14870
intro 14871
= 13504 9021
imp 14 14873
all 14874
= 9059 2
ind 14
+ 0 5
= 1 14878
refl 2
law 14880
subst 14879 2 1 14288 14881
subst 14266 1 2 14882 9063
mp 14876 14877 14883
= 14454 1
s 13
= 1 9024
spec 11 1 1202
spec 10 5 14888
subst 14887 9021 14886 14889 9075
= 14454 193
refl 9
law 14892
subst 14891 8 13 1202 14893
subst 14885 14886 9021 14890 14894
subst 13519 9 9021 14895 14502
intro 14896
gen 14897
mp 14875 14884 14898
gen 14899
mp 16 14872 14900
intro 14901
+ 6 193
s 13504
= 14903 14904
imp 10 14905
all 14906
+ 193 0
= 14908 9060
ind 10
+ 6 0
= 14911 1
subst 13458 1 9059 14829 13481
add0 193
law 14914
subst 14912 193 9060 14913 14915
mp 14909 14910 14916
+ 168 6
= 14918 1
s 7
s 9027
= 14921 1
s 9
s 14454
= 14924 193
refl 14923
law 14926
subst 14925 9 13504 14849 14927
= 14921 193
refl 14920
law 14930
subst 14929 7 9 1202 14931
subst 14922 14923 14904 14928 14932
addS 6 1
law 14934
subst 14919 14920 14904 14933 14935
intro 14936
gen 14937
mp 14907 14917 14938
gen 14939
mp 12 14902 14940
intro 14941
+ 0 193
= 14943 193
imp 3 14944
all 14945
+ 0 0
= 14947 0
ind 3
add0 0
law 14950
mp 14948 14949 14951
+ 0 6
= 14953 1
s 2
s 14878
= 14956 193
refl 14955
law 14958
subst 14957 2 1 1202 14959
addS 0 1
law 14961
subst 14954 14955 193 14960 14962
intro 14963
gen 14964
mp 14946 14952 14965
mp 4 14942 14966"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n0)))))))))) ∧ ((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n0))))))))) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))) :=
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
