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


namespace Replay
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
imp 152 40
all 153"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
v n3
+ 82 1
= 83 17
imp 84 77
all 85
imp 86 77
= 25 5
imp 88 77
all 89
imp 90 77
= 83 5
imp 92 77
all 93
imp 94 77
imp 91 95
imp 87 96
all 97
all 98
all 99
s 17
+ 101 1
= 102 6
imp 103 77
all 104
imp 105 77
imp 91 106
all 107
all 108
= 8 17
imp 110 77
all 111
imp 112 77
= 8 82
imp 114 77
all 115
imp 116 77
s 39
+ 118 1
= 119 17
imp 120 77
all 121
imp 122 77
= 47 82
imp 124 77
all 125
imp 126 77
= 1 39
imp 128 77
= 1 17
imp 129 130
imp 127 131
all 132
imp 133 77
imp 123 134
imp 135 77
+ 39 1
= 137 5
imp 138 77
all 139
imp 140 77
* 39 5
s 142
= 119 143
imp 144 77
all 145
imp 146 77
* 1 143
+ 148 39
= 17 149
imp 150 77
all 151
imp 152 77
imp 153 77
imp 147 154
imp 155 77
v n5
= 102 157
imp 158 77
all 159
imp 160 77
* 101 82
s 162
= 7 163
imp 164 77
all 165
imp 166 77
v n4
* 1 163
+ 169 5
= 168 170
imp 171 77
all 172
imp 173 77
imp 174 77
imp 167 175
imp 176 77
v n6
* 5 178
s 179
+ 180 1
s 101
* 182 82
s 183
= 181 184
imp 185 77
all 186
imp 187 77
* 1 184
+ 189 179
= 168 190
imp 191 77
all 192
imp 193 77
imp 194 77
imp 188 195
imp 196 77
imp 177 197
imp 161 198
all 199
all 200
s 157
+ 202 1
s 82
* 204 5
s 205
= 203 206
imp 207 77
all 208
imp 209 77
* 1 206
+ 211 157
= 17 212
imp 213 77
all 214
imp 215 77
imp 216 77
imp 210 217
imp 218 77
imp 219 77
imp 201 220
imp 221 77
imp 222 77
imp 156 223
imp 224 77
imp 225 77
all 226
imp 227 77
imp 228 77
all 229
imp 230 77
imp 231 77
imp 141 232
imp 233 77
imp 234 77
imp 136 235
imp 236 77
imp 237 77
imp 117 238
imp 239 77
imp 240 77
all 241
imp 242 77
imp 243 77
imp 113 244
imp 245 77
imp 246 77
all 247
imp 248 77
= 119 5
imp 250 77
all 251
imp 252 77
imp 249 253
all 254
= 137 118
imp 256 77
all 257
imp 258 77
imp 253 141
imp 259 260
= 137 17
imp 262 77
all 263
imp 264 77
imp 91 141
imp 265 266
all 267
hyp
spec 99 39 269
spec 268 118 270
spec 261 1 271
= 2 39
imp 273 77
all 274
imp 275 77
= 137 6
imp 277 77
all 278
imp 279 77
imp 80 280
spec 108 0 269
spec 281 39 282
spec 80 39 269
mp 276 283 284
mp 259 272 285
spec 254 1 269
mp 249 287 269
mp 253 286 288
intro 289
gen 290
intro 291
= 119 82
imp 293 77
all 294
imp 295 77
= 25 82
imp 297 77
all 298
imp 299 77
imp 95 253
imp 296 301
imp 91 253
imp 123 303
all 304
spec 99 118 269
spec 305 5 306
spec 302 17 307
mp 123 269 269
intro 309
intro 310
mp 135 269 311
intro 312
dne 313
mp 123 308 314
mp 300 315 269
intro 316
mp 231 269 269
intro 318
intro 319
mp 233 269 320
intro 321
dne 322
mp 231 317 323
intro 324
mp 141 269 269
intro 326
intro 327
mp 233 269 328
intro 329
dne 330
mp 141 325 331
intro 332
mp 234 269 269
intro 334
intro 335
mp 236 269 336
intro 337
dne 338
mp 234 333 339
intro 340
mp 136 269 269
intro 342
intro 343
mp 236 269 344
intro 345
dne 346
mp 136 341 347
intro 348
mp 237 269 269
intro 350
intro 351
mp 239 269 352
intro 353
dne 354
mp 237 349 355
intro 356
mp 117 269 269
intro 358
intro 359
mp 239 269 360
intro 361
dne 362
mp 117 357 363
intro 364
mp 240 365 269
mp 296 269 366
intro 367
gen 368
mp 242 269 369
intro 370
dne 371
intro 372
mp 243 269 269
intro 374
intro 375
mp 245 269 376
intro 377
dne 378
mp 243 373 379
intro 380
mp 113 269 269
intro 382
intro 383
mp 245 269 384
intro 385
dne 386
mp 113 381 387
intro 388
mp 246 389 269
mp 123 269 390
intro 391
gen 392
mp 248 269 393
intro 394
dne 395
intro 396
gen 397
mp 255 292 398
intro 399
+ 204 1
= 401 101
imp 402 77
all 403
imp 404 77
spec 403 1 269
+ 204 5
s 1
= 407 408
+ 82 5
= 1 410
refl 25
law 412
subst 411 25 5 269 413
refl 5
law 415
subst 130 5 25 414 416
= 407 1
+ 1 17
+ 39 419
s 25
s 410
= 1 422
= 422 1
+ 419 39
+ 5 82
+ 426 39
= 427 1
+ 39 17
+ 1 429
+ 5 137
+ 39 8
= 431 432
spec 34 1 269
spec 33 39 434
spec 433 17 435
+ 17 39
+ 1 437
+ 82 39
+ 5 439
= 440 8
+ 1 82
= 83 442
spec 15 17 269
spec 443 39 444
refl 438
law 446
subst 441 437 429 445 447
+ 426 1
+ 5 83
= 449 450
spec 23 1 269
spec 22 17 452
spec 451 39 453
subst 428 438 430 448 454
subst 428 430 420 436 455
s 419
= 1 427
+ 419 0
s 459
+ 426 0
s 461
= 462 408
add0 419
law 464
refl 460
law 466
subst 463 459 419 465 467
addS 419 0
law 469
subst 428 460 457 468 470
refl 425
law 472
subst 458 425 457 471 473
= 422 408
spec 443 1 444
refl 421
law 477
subst 475 25 419 476 478
subst 424 457 425 474 479
subst 424 425 420 456 480
subst 423 421 420 481 478
+ 429 1
+ 39 82
+ 484 5
= 485 1
+ 39 25
+ 39 410
= 488 137
refl 487
law 490
subst 489 25 419 476 491
+ 484 1
+ 39 83
= 493 494
+ 39 5
+ 496 1
= 497 432
all 498
spec 23 39 269
spec 499 17 500
spec 495 1 501
subst 486 487 420 492 502
= 407 13
= 204 1
= 1 439
= 439 1
+ 17 0
s 508
+ 82 0
s 510
= 511 408
add0 17
law 513
refl 509
law 515
subst 512 508 17 514 516
addS 17 0
law 518
subst 507 509 101 517 519
refl 437
law 521
subst 506 437 101 520 522
subst 505 437 429 445 523
refl 102
law 525
subst 504 101 429 524 526
subst 418 483 420 503 527
subst 418 420 421 482 528
subst 409 25 5 417 529
mp 103 406 530
intro 531
mp 405 269 532
intro 533
gen 534
mp 90 269 535
intro 536
dne 537
intro 538
gen 539
gen 540
mp 109 400 541
intro 542
+ 168 1
= 544 17
imp 545 77
all 546
imp 547 77
+ 157 1
= 549 82
imp 550 77
all 551
imp 552 77
+ 168 8
= 554 17
spec 551 8 269
+ 157 18
= 557 1
= 1 82
+ 168 5
= 1 560
refl 83
law 562
subst 561 83 17 269 563
refl 17
law 565
subst 559 17 83 564 566
= 557 13
= 1 168
+ 157 17
= 1 570
refl 560
law 572
subst 571 560 82 269 573
refl 82
law 575
subst 569 82 560 574 576
+ 5 168
+ 1 578
+ 560 1
+ 570 5
= 1 581
= 581 1
+ 578 1
+ 17 157
+ 585 5
= 586 1
+ 1 168
+ 5 588
+ 82 8
= 590 450
all 591
spec 34 5 269
spec 592 1 593
spec 32 168 594
+ 5 544
+ 157 5
+ 17 597
= 598 25
+ 1 157
= 549 600
spec 15 168 269
spec 601 1 602
refl 596
law 604
subst 599 544 588 603 605
+ 585 1
+ 17 549
= 607 608
+ 410 1
= 610 590
all 611
spec 23 5 269
spec 612 168 613
spec 609 1 614
subst 587 596 589 606 615
subst 587 589 579 595 616
= 581 13
spec 601 5 602
refl 580
law 620
subst 618 560 578 619 621
subst 583 584 579 617 622
subst 582 580 579 623 621
+ 168 13
+ 5 17
+ 157 626
= 627 1
+ 1 560
+ 5 570
= 630 8
refl 629
law 632
subst 631 560 578 619 633
+ 157 8
+ 5 549
= 635 636
+ 178 8
+ 178 1
+ 5 639
= 638 640
all 641
spec 34 168 269
spec 642 1 643
spec 637 5 644
subst 628 629 579 634 645
= 557 549
= 25 419
spec 15 5 269
spec 648 1 649
refl 554
law 651
subst 647 8 13 650 652
subst 558 625 579 646 653
subst 558 579 580 624 654
subst 568 560 82 577 655
subst 558 83 17 567 656
mp 555 556 657
intro 658
mp 553 269 659
intro 660
gen 661
mp 86 269 662
intro 663
dne 664
mp 548 269 665
intro 666
gen 667
mp 86 269 668
intro 669
dne 670
intro 671
intro 672
gen 673
gen 674
gen 675
mp 100 543 676
intro 677
spec 78 1 269
spec 3 1 269
mp 3 679 680
intro 681
gen 682
mp 81 678 683
intro 684
* 57 408
* 5 408
* 17 687
= 686 688
imp 72 689
all 690
* 47 0
* 1 0
* 5 693
= 692 694
ind 72
* 57 0
= 697 1
= 0 1
* 5 0
* 17 0
= 701 58
= 1 700
mul0 1
law 704
refl 693
law 706
subst 703 693 0 705 707
refl 700
law 709
subst 702 0 693 708 710
= 1 701
mul0 5
law 713
subst 712 700 0 714 710
subst 699 700 694 711 715
mul0 47
law 717
subst 698 0 694 716 718
mp 695 696 719
* 82 17
* 721 6
= 722 1
+ 70 57
* 721 5
+ 725 721
= 726 1
+ 71 57
* 82 57
+ 729 721
= 730 1
+ 47 5
* 17 732
+ 57 17
* 82 734
* 82 1
= 735 736
* 17 6
= 1 738
mulS 5 1
law 740
refl 687
law 742
subst 739 687 732 741 743
refl 733
law 745
subst 737 732 687 744 746
= 1 735
+ 57 1
* 82 749
+ 729 736
= 750 751
* 168 8
* 168 5
* 168 1
+ 754 755
= 753 756
all 757
spec 62 17 269
spec 758 47 759
spec 752 5 760
subst 748 733 728 761 746
subst 731 733 688 747 762
+ 1 721
= 726 764
refl 724
law 766
subst 765 70 71 269 767
subst 727 728 688 763 768
mulS 57 1
law 770
subst 723 724 688 769 771
intro 772
gen 773
mp 691 720 774
gen 775
gen 776
mp 75 685 777
intro 778
+ 82 17
* 780 5
= 781 1
* 1 18
* 5 780
= 784 1
* 1 17
+ 786 52
* 5 82
* 5 17
+ 788 789
= 790 1
+ 58 52
* 82 5
+ 793 789
+ 793 1
= 794 795
spec 54 1 269
spec 53 5 797
refl 792
law 799
subst 796 52 47 798 800
+ 1 789
= 790 802
spec 53 17 797
refl 787
law 805
subst 803 786 58 804 806
subst 791 792 65 801 807
* 5 83
+ 788 47
= 809 810
spec 62 1 269
spec 61 17 812
spec 811 5 813
subst 785 787 65 808 814
* 780 1
* 1 780
= 816 817
spec 54 18 269
spec 818 1 819
subst 782 783 65 815 820
gen 821
gen 822
gen 823
mp 69 779 824
intro 825
+ 5 408
* 17 827
* 17 408
+ 57 829
= 828 830
imp 60 831
all 832
+ 1 0
* 5 834
+ 47 700
= 835 836
ind 60
+ 5 0
* 17 839
= 840 1
= 57 1
+ 47 0
+ 57 0
= 844 749
refl 843
law 846
subst 845 0 700 715 847
= 1 844
add0 47
law 850
subst 849 843 47 851 847
subst 842 843 836 848 852
= 840 58
add0 1
law 855
refl 835
law 857
subst 854 834 1 856 858
subst 841 47 836 853 859
mp 837 838 860
+ 17 6
* 82 862
= 863 1
* 17 9
s 18
* 82 866
= 867 1
+ 56 17
* 82 18
+ 870 82
= 871 1
+ 59 17
+ 721 793
+ 874 82
= 875 1
+ 58 17
+ 57 877
+ 793 82
+ 721 879
+ 721 1
= 880 881
* 82 6
= 1 883
mulS 17 1
law 885
refl 829
law 887
subst 884 829 877 886 888
refl 878
law 890
subst 882 877 829 889 891
+ 874 1
+ 721 795
= 893 894
* 168 82
+ 896 5
+ 897 1
+ 896 8
= 898 899
all 900
spec 23 57 269
spec 901 58 902
spec 895 17 903
subst 876 878 830 892 904
= 871 442
refl 869
law 907
subst 906 56 59 269 908
subst 872 873 830 905 909
mulS 17 8
law 911
subst 868 869 830 910 912
= 863 736
addS 5 1
law 915
refl 828
law 917
subst 914 827 9 916 918
subst 864 865 830 913 919
intro 920
gen 921
mp 833 861 922
gen 923
gen 924
mp 63 826 925
intro 926
* 408 5
= 687 928
imp 53 929
all 930
= 693 36
ind 53
= 700 1
* 0 5
= 1 935
spec 37 1 269
refl 36
law 938
subst 936 36 0 937 939
subst 934 0 36 940 705
mp 932 933 941
= 738 1
= 734 1
+ 52 5
* 6 17
= 1 946
spec 50 1 269
spec 49 5 948
refl 928
law 950
subst 947 928 945 949 951
= 734 419
refl 732
law 954
subst 953 47 52 269 955
subst 944 945 928 952 956
subst 943 732 928 957 741
intro 958
gen 959
mp 931 942 960
gen 961
mp 55 927 962
intro 963
* 6 408
+ 687 408
= 965 966
imp 49 967
all 968
* 408 0
+ 693 0
= 970 971
ind 49
* 6 0
= 974 1
+ 700 0
= 1 976
add0 693
law 978
refl 971
law 980
subst 977 971 693 979 981
subst 699 693 971 982 708
mul0 408
law 984
subst 975 0 971 983 985
mp 972 973 986
* 101 6
= 988 1
+ 46 6
* 101 5
+ 991 101
= 992 1
+ 48 6
+ 57 5
+ 995 101
= 996 1
+ 48 5
s 998
+ 995 17
s 1000
= 1001 1
+ 732 1
s 1003
+ 734 5
s 1005
= 1006 1
+ 732 408
+ 734 6
+ 1 6
= 1009 1010
refl 1008
law 1012
subst 1011 732 687 744 1013
= 1 1009
addS 732 1
law 1016
subst 1015 1008 1004 1017 1013
subst 1007 1008 966 1014 1018
= 1001 408
+ 995 1
+ 749 5
= 1021 1022
+ 721 5
+ 1024 1
+ 881 5
= 1025 1026
all 1027
spec 29 47 269
spec 1028 1 1029
spec 1023 5 1030
refl 999
law 1032
subst 1020 998 1003 1031 1033
subst 1002 1004 966 1019 1034
addS 48 5
law 1036
subst 997 999 966 1035 1037
+ 1 101
= 992 1039
refl 990
law 1041
subst 1040 46 48 269 1042
subst 993 994 966 1038 1043
mulS 6 1
law 1045
subst 989 990 966 1044 1046
intro 1047
gen 1048
mp 969 987 1049
gen 1050
mp 51 964 1051
intro 1052
* 39 408
= 1054 408
imp 44 1055
all 1056
* 39 0
= 1058 0
ind 44
mul0 39
law 1061
mp 1059 1060 1062
* 39 6
= 1064 1
+ 43 39
+ 142 39
= 1067 1
+ 43 0
s 1069
+ 142 0
s 1071
= 1072 1
s 43
= 143 408
refl 1074
law 1076
subst 1075 43 1 269 1077
= 1072 408
add0 43
law 1080
refl 1070
law 1082
subst 1079 1069 43 1081 1083
subst 1073 1074 408 1078 1084
addS 43 0
law 1086
subst 1068 1070 408 1085 1087
mulS 39 1
law 1089
subst 1065 1066 408 1088 1090
intro 1091
gen 1092
mp 1057 1063 1093
mp 45 1053 1094
intro 1095
* 5 39
= 1097 1
+ 693 1
+ 700 5
= 1100 1
= 1100 13
refl 1099
law 1103
subst 1102 693 0 705 1104
subst 1101 2 1 680 1105
mulS 1 0
law 1107
subst 1098 1099 1 1106 1108
gen 1109
mp 42 1096 1110
intro 1111
* 0 408
= 1113 0
imp 37 1114
all 1115
* 0 0
= 1117 0
ind 37
mul0 0
law 1120
mp 1118 1119 1121
* 0 6
= 1123 1
+ 36 0
+ 935 0
= 1126 1
add0 36
law 1128
subst 1127 36 0 269 1129
mulS 0 1
law 1131
subst 1124 1125 0 1130 1132
intro 1133
gen 1134
mp 1116 1122 1135
mp 38 1112 1136
intro 1137
+ 82 18
= 1139 1
+ 780 5
= 1141 1
+ 626 1
+ 17 82
+ 1144 1
+ 17 83
= 1145 1146
spec 612 17 613
spec 1147 1 1148
= 1141 13
spec 443 5 444
refl 19
law 1152
subst 1150 18 626 1151 1153
subst 1142 1143 31 1149 1154
= 1 1141
+ 780 1
+ 82 25
= 1157 1158
= 580 554
all 1160
spec 23 17 269
spec 1161 5 1162
spec 1159 1 1163
subst 1156 19 20 1164 1153
subst 1140 19 31 1155 1165
gen 1166
gen 1167
gen 1168
mp 35 1138 1169
intro 1170
+ 17 13
+ 410 17
= 1 1173
spec 1161 1 1162
spec 611 5 1175
refl 26
law 1177
subst 1174 26 1172 1176 1178
= 1139 83
refl 20
law 1181
subst 1180 8 13 650 1182
subst 1140 1172 26 1179 1183
subst 1142 20 26 1184 1164
gen 1185
gen 1186
gen 1187
mp 30 1171 1188
intro 1189
+ 18 408
+ 17 827
= 1191 1192
imp 21 1193
all 1194
+ 8 0
+ 5 834
= 1196 1197
ind 21
+ 18 0
= 1200 1
= 18 25
= 1 839
refl 834
law 1204
subst 1203 834 1 856 1205
refl 8
law 1207
subst 1202 1 834 1206 1208
add0 8
law 1210
subst 1201 8 1197 1209 1211
mp 1198 1199 1212
+ 780 6
= 1214 1
s 19
s 1141
= 1217 1
s 20
s 1139
= 1220 1
+ 17 9
+ 82 866
= 1223 83
= 1 862
refl 827
law 1226
subst 1225 827 9 916 1227
refl 1222
law 1229
subst 1224 9 827 1228 1230
= 1 1223
addS 17 8
law 1233
subst 1232 1222 1219 1234 1230
subst 1221 1222 1192 1231 1235
= 1217 408
refl 1216
law 1238
subst 1237 19 20 269 1239
subst 1218 1219 1192 1236 1240
addS 18 1
law 1242
subst 1215 1216 1192 1241 1243
intro 1244
gen 1245
mp 1195 1213 1246
gen 1247
gen 1248
mp 24 1190 1249
intro 1250
+ 408 5
= 827 1252
imp 14 1253
all 1254
= 834 2
ind 14
= 839 1
+ 0 5
= 1 1259
refl 2
law 1261
subst 1260 2 1 680 1262
subst 1258 1 2 1263 856
mp 1256 1257 1264
= 862 1
= 866 1
s 13
+ 6 17
= 1 1269
spec 11 1 269
spec 10 5 1271
refl 1252
law 1273
subst 1270 1252 1268 1272 1274
= 866 408
refl 9
law 1277
subst 1276 8 13 269 1278
subst 1267 1268 1252 1275 1279
subst 1266 9 1252 1280 916
intro 1281
gen 1282
mp 1255 1265 1283
gen 1284
mp 16 1251 1285
intro 1286
+ 6 408
s 827
= 1288 1289
imp 10 1290
all 1291
+ 408 0
s 834
= 1293 1294
ind 10
+ 6 0
= 1297 1
= 6 408
refl 408
law 1300
subst 1299 1 834 1206 1301
add0 408
law 1303
subst 1298 408 1294 1302 1304
mp 1295 1296 1305
+ 101 6
= 1307 1
s 7
+ 101 5
s 1310
= 1311 1
s 9
s 866
= 1314 408
refl 1313
law 1316
subst 1315 9 827 1228 1317
= 1311 408
refl 1309
law 1320
subst 1319 7 9 269 1321
subst 1312 1313 1289 1318 1322
addS 6 1
law 1324
subst 1308 1309 1289 1323 1325
intro 1326
gen 1327
mp 1292 1306 1328
gen 1329
mp 12 1287 1330
intro 1331
+ 0 408
= 1333 408
imp 3 1334
all 1335
+ 0 0
= 1337 0
ind 3
add0 0
law 1340
mp 1338 1339 1341
+ 0 6
= 1343 1
s 2
s 1259
= 1346 408
refl 1345
law 1348
subst 1347 2 1 269 1349
addS 0 1
law 1351
subst 1344 1345 408 1350 1352
intro 1353
gen 1354
mp 1336 1342 1355
mp 4 1332 1356"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))) :=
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
