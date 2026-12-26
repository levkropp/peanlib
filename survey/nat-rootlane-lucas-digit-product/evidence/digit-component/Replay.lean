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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
= 85 6
imp 86 10
all 87
imp 88 10
* 6 2
= 90 14
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 6
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
s 26
+ 104 2
= 105 40
imp 106 10
all 107
imp 108 10
+ 5 2
= 110 40
imp 111 10
all 112
imp 113 10
* 40 33
+ 115 26
s 116
+ 117 2
v n5
* 40 119
+ 120 4
= 118 121
imp 122 10
all 123
imp 124 10
= 14 82
imp 125 126
+ 121 2
= 128 116
imp 129 10
all 130
imp 131 10
v n11
* 133 40
+ 134 33
+ 135 0
v n10
* 133 137
v n9
+ 138 139
= 136 140
* 83 6
s 142
= 85 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 83
= 14 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
v n16
v n15
* 157 158
v n14
+ 159 160
= 25 161
imp 162 10
all 163
imp 164 10
* 24 6
s 166
+ 167 2
s 24
* 169 0
s 170
= 168 171
imp 172 10
all 173
imp 174 10
* 2 171
+ 176 166
= 4 177
imp 178 10
all 179
imp 180 10
imp 181 10
imp 175 182
imp 183 10
imp 64 184
imp 165 185
all 186
all 187
s 119
+ 189 2
v n13
* 160 191
v n12
+ 192 193
s 194
* 195 6
s 196
= 190 197
imp 198 10
all 199
imp 200 10
* 2 197
+ 202 119
= 14 203
imp 204 10
all 205
imp 206 10
imp 207 10
imp 201 208
imp 209 10
imp 210 10
imp 188 211
imp 212 10
imp 213 10
imp 156 214
imp 215 10
imp 216 10
all 217
imp 218 10
imp 219 10
all 220
imp 221 10
* 157 191
+ 223 193
= 25 224
imp 225 10
all 226
imp 227 10
imp 228 185
all 229
all 230
* 160 133
+ 232 137
s 233
* 234 6
s 235
= 110 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 4
= 14 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 231 250
imp 251 10
imp 252 10
imp 156 253
imp 254 10
imp 255 10
all 256
imp 257 10
imp 258 10
all 259
imp 260 10
= 25 40
imp 262 10
all 263
imp 264 10
imp 265 185
all 266
all 267
* 104 6
s 269
= 3 270
imp 271 10
all 272
imp 273 10
* 2 270
+ 275 0
= 14 276
imp 277 10
all 278
imp 279 10
imp 280 10
imp 274 281
imp 282 10
imp 283 10
imp 268 284
imp 285 10
imp 286 10
imp 156 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
* 90 26
= 296 14
imp 297 10
imp 295 298
imp 299 10
imp 300 10
imp 261 301
imp 302 10
imp 303 10
imp 222 304
imp 305 10
imp 306 10
imp 141 307
imp 308 10
imp 309 10
all 310
imp 311 10
imp 312 10
all 313
imp 314 10
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 132 321
imp 322 10
imp 127 323
imp 324 10
= 105 4
imp 326 10
all 327
imp 328 10
= 6 82
imp 329 330
+ 4 2
= 332 26
imp 333 10
all 334
imp 335 10
+ 33 0
= 337 139
= 25 160
imp 339 10
all 340
imp 341 10
imp 342 185
all 343
all 344
s 193
* 346 6
s 347
= 190 348
imp 349 10
all 350
imp 351 10
* 2 348
+ 353 119
= 14 354
imp 355 10
all 356
imp 357 10
imp 358 10
imp 352 359
imp 360 10
imp 361 10
imp 345 362
imp 363 10
imp 364 10
imp 156 365
imp 366 10
imp 367 10
all 368
imp 369 10
imp 370 10
all 371
imp 372 10
= 25 193
imp 374 10
all 375
imp 376 10
imp 377 185
all 378
all 379
s 137
* 381 6
s 382
= 110 383
imp 384 10
all 385
imp 386 10
* 2 383
+ 388 4
= 14 389
imp 390 10
all 391
imp 392 10
imp 393 10
imp 387 394
imp 395 10
imp 396 10
imp 380 397
imp 398 10
imp 399 10
imp 156 400
imp 401 10
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
* 90 119
= 409 14
imp 410 10
imp 295 411
imp 412 10
imp 413 10
imp 408 414
imp 415 10
imp 416 10
imp 373 417
imp 418 10
imp 419 10
imp 338 420
imp 421 10
imp 422 10
all 423
imp 424 10
imp 425 10
all 426
imp 427 10
imp 428 10
all 429
imp 430 10
imp 431 10
all 432
imp 433 10
imp 336 434
imp 435 10
imp 331 436
imp 437 10
s 33
+ 439 2
= 440 119
imp 441 10
all 442
imp 443 10
= 2 82
imp 444 445
+ 119 2
= 447 33
imp 448 10
all 449
imp 450 10
+ 40 0
= 452 137
= 25 158
imp 454 10
all 455
imp 456 10
imp 457 185
all 458
all 459
s 191
* 461 6
s 462
= 190 463
imp 464 10
all 465
imp 466 10
* 2 463
+ 468 119
= 14 469
imp 470 10
all 471
imp 472 10
imp 473 10
imp 467 474
imp 475 10
imp 476 10
imp 460 477
imp 478 10
imp 479 10
imp 156 480
imp 481 10
imp 482 10
all 483
imp 484 10
imp 485 10
all 486
imp 487 10
= 25 191
imp 489 10
all 490
imp 491 10
imp 492 185
all 493
all 494
s 133
* 496 6
s 497
= 110 498
imp 499 10
all 500
imp 501 10
* 2 498
+ 503 4
= 14 504
imp 505 10
all 506
imp 507 10
imp 508 10
imp 502 509
imp 510 10
imp 511 10
imp 495 512
imp 513 10
imp 514 10
imp 156 515
imp 516 10
imp 517 10
all 518
imp 519 10
imp 520 10
all 521
imp 522 10
* 90 4
= 524 14
imp 525 10
imp 295 526
imp 527 10
imp 528 10
imp 523 529
imp 530 10
imp 531 10
imp 488 532
imp 533 10
imp 534 10
imp 453 535
imp 536 10
imp 537 10
all 538
imp 539 10
imp 540 10
all 541
imp 542 10
imp 543 10
all 544
imp 545 10
imp 546 10
all 547
imp 548 10
imp 451 549
imp 550 10
imp 446 551
imp 552 10
* 139 6
+ 4 554
* 0 14
* 139 2
+ 556 557
= 555 558
imp 559 10
all 560
imp 561 10
imp 562 10
all 563
imp 564 10
imp 553 565
imp 438 566
imp 325 567
imp 114 568
imp 109 569
all 570
all 571
all 572
all 573
all 574
all 575
all 576
imp 103 577
all 578
imp 579 10
imp 81 580
imp 581 10
= 85 0
imp 583 10
all 584
imp 585 10
= 90 4
imp 587 10
all 588
imp 589 10
= 2 0
imp 96 591
imp 590 592
all 593
imp 594 10
imp 586 595
imp 596 10
= 25 133
imp 598 10
all 599
imp 600 10
* 6 160
s 602
+ 603 2
= 604 171
imp 605 10
all 606
imp 607 10
+ 176 602
= 4 609
imp 610 10
all 611
imp 612 10
imp 613 10
imp 608 614
imp 615 10
imp 64 616
imp 601 617
all 618
all 619
s 40
+ 621 2
s 139
* 623 6
s 624
= 622 625
imp 626 10
all 627
imp 628 10
* 2 625
+ 630 40
= 14 631
imp 632 10
all 633
imp 634 10
imp 635 10
imp 629 636
imp 637 10
imp 638 10
imp 620 639
imp 640 10
imp 641 10
imp 156 642
imp 643 10
imp 644 10
all 645
imp 646 10
imp 647 10
all 648
imp 649 10
= 119 82
= 4 82
imp 651 652
+ 83 2
= 654 26
imp 655 10
all 656
imp 657 10
= 32 33
imp 659 10
all 660
imp 661 10
* 26 119
+ 663 2
= 664 139
imp 665 10
imp 662 666
imp 667 10
imp 668 10
all 669
imp 670 10
imp 658 671
imp 672 10
imp 653 673
imp 674 10
= 0 82
imp 651 676
* 26 4
+ 678 2
= 679 40
imp 680 10
imp 662 681
imp 682 10
imp 683 10
all 684
imp 685 10
imp 658 686
imp 687 10
imp 677 688
imp 689 10
+ 623 2
= 691 40
imp 692 10
all 693
imp 694 10
imp 695 126
+ 40 2
= 697 139
imp 698 10
all 699
imp 700 10
+ 133 0
= 702 193
v n17
= 25 704
imp 705 10
all 706
imp 707 10
imp 708 185
all 709
all 710
s 158
* 712 6
s 713
= 190 714
imp 715 10
all 716
imp 717 10
* 2 714
+ 719 119
= 14 720
imp 721 10
all 722
imp 723 10
imp 724 10
imp 718 725
imp 726 10
imp 727 10
imp 711 728
imp 729 10
imp 730 10
imp 156 731
imp 732 10
imp 733 10
all 734
imp 735 10
imp 736 10
all 737
imp 738 10
= 25 157
imp 740 10
all 741
imp 742 10
imp 743 185
all 744
all 745
s 160
* 747 6
s 748
= 110 749
imp 750 10
all 751
imp 752 10
* 2 749
+ 754 4
= 14 755
imp 756 10
all 757
imp 758 10
imp 759 10
imp 753 760
imp 761 10
imp 762 10
imp 746 763
imp 764 10
imp 765 10
imp 156 766
imp 767 10
imp 768 10
all 769
imp 770 10
imp 771 10
all 772
imp 773 10
imp 774 301
imp 775 10
imp 776 10
imp 739 777
imp 778 10
imp 779 10
imp 703 780
imp 781 10
imp 782 10
all 783
imp 784 10
imp 785 10
all 786
imp 787 10
imp 788 10
all 789
imp 790 10
imp 791 10
all 792
imp 793 10
imp 701 794
imp 795 10
imp 696 796
imp 797 10
= 190 4
imp 799 10
all 800
imp 801 10
imp 802 330
= 332 119
imp 804 10
all 805
imp 806 10
= 337 40
= 190 498
imp 809 10
all 810
imp 811 10
+ 503 119
= 14 813
imp 814 10
all 815
imp 816 10
imp 817 10
imp 812 818
imp 819 10
imp 820 10
imp 495 821
imp 822 10
imp 823 10
imp 156 824
imp 825 10
imp 826 10
all 827
imp 828 10
imp 829 10
all 830
imp 831 10
imp 832 417
imp 833 10
imp 834 10
imp 808 835
imp 836 10
imp 837 10
all 838
imp 839 10
imp 840 10
all 841
imp 842 10
imp 843 10
all 844
imp 845 10
imp 846 10
all 847
imp 848 10
imp 807 849
imp 850 10
imp 803 851
imp 852 10
= 3 625
imp 854 10
all 855
imp 856 10
+ 630 0
= 14 858
imp 859 10
all 860
imp 861 10
imp 862 10
imp 857 863
imp 864 10
= 32 137
imp 866 10
all 867
imp 868 10
* 1 4
s 870
= 25 871
imp 872 10
all 873
imp 874 10
* 2 871
+ 876 14
= 119 877
imp 878 10
all 879
imp 880 10
imp 881 10
imp 875 882
imp 883 10
v n24
* 6 885
s 886
+ 887 2
= 888 171
imp 889 10
all 890
imp 891 10
+ 176 886
= 4 893
imp 894 10
all 895
imp 896 10
imp 897 10
imp 892 898
imp 899 10
imp 64 900
imp 377 901
all 902
all 903
= 440 383
imp 905 10
all 906
imp 907 10
+ 388 33
= 14 909
imp 910 10
all 911
imp 912 10
imp 913 10
imp 908 914
imp 915 10
imp 916 10
imp 904 917
imp 918 10
imp 919 10
imp 156 920
imp 921 10
imp 922 10
all 923
imp 924 10
imp 925 10
all 926
imp 927 10
imp 652 676
= 654 119
imp 930 10
all 931
imp 932 10
= 32 26
imp 934 10
all 935
imp 936 10
* 119 4
+ 938 2
v n19
= 939 940
imp 941 10
imp 937 942
imp 943 10
imp 944 10
all 945
imp 946 10
imp 933 947
imp 948 10
imp 929 949
imp 950 10
imp 652 126
* 119 0
+ 953 2
v n18
= 954 955
imp 956 10
imp 937 957
imp 958 10
imp 959 10
all 960
imp 961 10
imp 933 962
imp 963 10
imp 952 964
imp 965 10
= 940 82
= 6 0
imp 967 968
v n20
= 654 970
imp 971 10
all 972
imp 973 10
= 25 970
imp 975 10
all 976
imp 977 10
* 970 2
+ 979 14
= 980 4
imp 981 10
all 982
imp 983 10
imp 984 10
imp 978 985
imp 986 10
imp 974 987
imp 988 10
imp 969 989
imp 990 10
= 2 14
imp 967 992
= 32 970
imp 994 10
all 995
imp 996 10
+ 979 6
= 998 0
imp 999 10
all 1000
imp 1001 10
imp 1002 10
imp 997 1003
imp 1004 10
imp 974 1005
imp 1006 10
imp 993 1007
imp 1008 10
= 25 6
imp 1010 10
all 1011
imp 1012 10
imp 1013 651
+ 6 2
= 1015 14
imp 1016 10
all 1017
imp 1018 10
+ 4 0
= 1020 119
= 25 137
imp 1022 10
all 1023
imp 1024 10
imp 1025 185
all 1026
all 1027
* 621 6
s 1029
= 190 1030
imp 1031 10
all 1032
imp 1033 10
* 2 1030
+ 1035 119
= 14 1036
imp 1037 10
all 1038
imp 1039 10
imp 1040 10
imp 1034 1041
imp 1042 10
imp 1043 10
imp 1028 1044
imp 1045 10
imp 1046 10
imp 156 1047
imp 1048 10
imp 1049 10
all 1050
imp 1051 10
imp 1052 10
all 1053
imp 1054 10
= 25 139
imp 1056 10
all 1057
imp 1058 10
imp 1059 185
all 1060
all 1061
* 439 6
s 1063
= 110 1064
imp 1065 10
all 1066
imp 1067 10
* 2 1064
+ 1069 4
= 14 1070
imp 1071 10
all 1072
imp 1073 10
imp 1074 10
imp 1068 1075
imp 1076 10
imp 1077 10
imp 1062 1078
imp 1079 10
imp 1080 10
imp 156 1081
imp 1082 10
imp 1083 10
all 1084
imp 1085 10
imp 1086 10
all 1087
imp 1088 10
* 90 139
= 1090 14
imp 1091 10
imp 295 1092
imp 1093 10
imp 1094 10
imp 1089 1095
imp 1096 10
imp 1097 10
imp 1055 1098
imp 1099 10
imp 1100 10
imp 1021 1101
imp 1102 10
imp 1103 10
all 1104
imp 1105 10
imp 1106 10
all 1107
imp 1108 10
imp 1109 10
all 1110
imp 1111 10
imp 1112 10
all 1113
imp 1114 10
imp 1019 1115
imp 1116 10
imp 1014 1117
imp 1118 10
imp 1119 10
imp 1009 1120
imp 1121 10
imp 1122 10
imp 991 1123
imp 1124 10
imp 1125 10
imp 966 1126
imp 1127 10
imp 1128 10
imp 951 1129
imp 1130 10
imp 1131 10
imp 928 1132
imp 1133 10
imp 1134 10
all 1135
imp 1136 10
imp 1137 10
all 1138
imp 1139 10
imp 1140 10
all 1141
imp 1142 10
imp 1143 10
all 1144
imp 1145 10
imp 1146 10
all 1147
imp 1148 10
* 14 6
s 1150
+ 1151 2
s 1
* 1153 4
s 1154
= 1152 1155
imp 1156 10
all 1157
imp 1158 10
* 2 1155
+ 1160 1150
= 119 1161
imp 1162 10
all 1163
imp 1164 10
imp 1165 10
imp 1159 1166
imp 1167 10
imp 1168 10
imp 1149 1169
imp 1170 10
imp 1171 10
imp 884 1172
imp 1173 10
imp 1174 10
all 1175
imp 1176 10
imp 1177 10
all 1178
imp 1179 10
imp 869 1180
all 1181
imp 1182 10
imp 865 1183
imp 1184 10
imp 1185 10
imp 156 1186
imp 1187 10
imp 1188 10
all 1189
imp 1190 10
imp 1191 10
all 1192
imp 1193 10
* 133 6
+ 4 1195
* 133 2
+ 556 1197
= 1196 1198
imp 1199 10
all 1200
imp 1201 10
imp 1202 10
all 1203
imp 1204 10
imp 1194 1205
imp 853 1206
imp 798 1207
imp 690 1208
imp 675 1209
imp 650 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
imp 597 1218
all 1219
all 1220
all 1221
imp 582 1222"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 740 446
imp 1434 89
all 1435
imp 1436 89
* 127 112
+ 1438 17
= 1439 446
imp 1440 89
imp 1437 1441
imp 1442 89
= 7 446
imp 1444 89
all 1445
imp 1446 89
* 127 5
+ 1448 1
= 1449 446
imp 1450 89
imp 1447 1451
imp 1452 89
= 112 5
= 17 1
imp 1455 89
imp 1454 1456
imp 1457 89
imp 1453 1458
imp 1443 1459
all 1460
all 1461
all 1462
all 1463
all 1464
all 1465
= 17 0
imp 1467 1306
= 7 127
imp 1469 89
all 1470
imp 1471 89
+ 430 1
= 1473 127
imp 1474 89
imp 1472 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 571 1480
imp 1481 89
imp 1468 1482
imp 1483 89
imp 1467 191
+ 148 1
= 1486 127
imp 1487 89
imp 1472 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 571 1493
imp 1494 89
imp 1485 1495
imp 1496 89
imp 1497 104
imp 1484 1498
all 1499
all 1500
all 1501
all 1502
* 5 590
s 1504
+ 1505 1
= 1506 283
imp 1507 89
all 1508
imp 1509 89
+ 288 1504
= 127 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1510 1516
imp 1517 89
imp 277 1518
imp 262 1519
all 1520
all 1521
imp 1522 906
imp 1523 89
imp 1524 89
imp 258 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 918
all 1534
all 1535
+ 69 1
= 1537 112
imp 1538 89
imp 501 1539
imp 1540 89
imp 1541 1484
all 1542
all 1543
all 1544
all 1545
= 7 0
imp 1547 89
all 1548
imp 1549 89
v n18
* 5 1551
s 1552
+ 1553 1
= 1554 283
imp 1555 89
all 1556
imp 1557 89
+ 288 1552
= 127 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1558 1564
imp 1565 89
imp 277 1566
imp 1317 1567
all 1568
all 1569
= 1023 1323
imp 1571 89
all 1572
imp 1573 89
+ 1328 597
= 17 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1574 1580
imp 1581 89
imp 1582 89
imp 1570 1583
imp 1584 89
imp 1585 89
imp 258 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
= 112 0
imp 1028 1595
= 313 446
imp 1597 89
all 1598
imp 1599 89
= 7 590
imp 1601 89
all 1602
imp 1603 89
* 446 127
+ 1605 1
= 1606 1047
imp 1607 89
imp 1604 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1600 1613
imp 1614 89
imp 1596 1615
imp 1616 89
imp 1028 1467
* 446 112
+ 1619 1
= 1620 1084
imp 1621 89
imp 1604 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1600 1627
imp 1628 89
imp 1618 1629
imp 1630 89
= 1047 0
= 5 112
imp 1632 1633
= 313 1076
imp 1635 89
all 1636
imp 1637 89
* 1076 1
+ 1639 17
= 1640 127
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1080 1645
imp 1646 89
imp 1638 1647
imp 1648 89
imp 1634 1649
imp 1650 89
= 1 17
imp 1632 1652
= 7 1076
imp 1654 89
all 1655
imp 1656 89
+ 1639 5
= 1658 112
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1657 1663
imp 1664 89
imp 1638 1665
imp 1666 89
imp 1653 1667
imp 1668 89
= 446 0
imp 186 1670
+ 127 112
= 1672 446
= 1046 1224
imp 1674 89
all 1675
imp 1676 89
+ 1229 446
= 17 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1677 1683
imp 1684 89
imp 1685 89
imp 1221 1686
imp 1687 89
imp 1688 89
imp 258 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
= 169 798
imp 1698 89
all 1699
imp 1700 89
imp 1701 297
all 1702
all 1703
* 1022 5
s 1705
= 637 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 127
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1704 1720
imp 1721 89
imp 1722 89
imp 258 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
* 59 798
= 1732 17
imp 1733 89
imp 1146 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 1739 89
imp 1697 1740
imp 1741 89
imp 1742 89
imp 1673 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 204 1757
imp 1758 89
imp 1671 1759
imp 1760 89
imp 1761 89
imp 1669 1762
imp 1763 89
imp 1764 89
imp 1651 1765
imp 1766 89
imp 1767 89
imp 1631 1768
imp 1769 89
imp 1770 89
imp 1617 1771
imp 1772 89
imp 1773 89
imp 1594 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
+ 485 1
s 380
* 1793 127
s 1794
= 1792 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 69
= 446 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
imp 1808 89
imp 1791 1809
imp 1810 89
imp 1811 89
imp 547 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1550 1820
all 1821
imp 1822 89
imp 905 1823
imp 1824 89
imp 1825 89
imp 258 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 918
all 1835
all 1836
all 1837
all 1838
+ 17 148
+ 17 335
= 1840 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
all 1848
all 1849
= 7 638
imp 1851 89
all 1852
imp 1853 89
v n19
* 5 1855
s 1856
+ 1857 1
= 1858 283
imp 1859 89
all 1860
imp 1861 89
+ 288 1856
= 127 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1862 1868
imp 1869 89
imp 277 1870
imp 1317 1871
all 1872
all 1873
imp 1874 1583
imp 1875 89
imp 1876 89
imp 258 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 1606 1076
imp 1886 89
imp 1604 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1600 1892
imp 1893 89
imp 1596 1894
imp 1895 89
= 1620 1047
imp 1897 89
imp 1604 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1600 1903
imp 1904 89
imp 1618 1905
imp 1906 89
= 1076 0
imp 1908 1633
= 313 1038
imp 1910 89
all 1911
imp 1912 89
* 1038 1
+ 1914 17
= 1915 127
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1042 1920
imp 1921 89
imp 1913 1922
imp 1923 89
imp 1909 1924
imp 1925 89
imp 1908 1652
= 7 1038
imp 1928 89
all 1929
imp 1930 89
+ 1914 5
= 1932 112
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1913 1939
imp 1940 89
imp 1927 1941
imp 1942 89
imp 1943 1762
imp 1944 89
imp 1945 89
imp 1926 1946
imp 1947 89
imp 1948 89
imp 1907 1949
imp 1950 89
imp 1951 89
imp 1896 1952
imp 1953 89
imp 1954 89
imp 1885 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 1809
imp 1973 89
imp 1974 89
imp 547 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1854 1983
all 1984
imp 1985 89
imp 932 1986
imp 1987 89
imp 1988 89
imp 258 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
= 637 1121
imp 1998 89
all 1999
imp 2000 89
+ 1126 127
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
= 7 597
imp 2010 89
all 2011
imp 2012 89
v n21
* 5 2014
s 2015
+ 2016 1
= 2017 283
imp 2018 89
all 2019
imp 2020 89
+ 288 2015
= 127 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2021 2027
imp 2028 89
imp 277 2029
imp 1317 2030
all 2031
all 2032
imp 2033 1583
imp 2034 89
imp 2035 89
imp 258 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
v n16
= 1606 2045
imp 2046 89
imp 1604 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 1600 2052
imp 2053 89
imp 1596 2054
imp 2055 89
= 1620 1038
imp 2057 89
imp 1604 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1600 2063
imp 2064 89
imp 1618 2065
imp 2066 89
= 2045 0
imp 2068 1633
v n17
= 313 2070
imp 2071 89
all 2072
imp 2073 89
= 169 2070
imp 2075 89
all 2076
imp 2077 89
* 2070 1
+ 2079 17
= 2080 127
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
imp 2074 2087
imp 2088 89
imp 2069 2089
imp 2090 89
imp 2068 1652
= 7 2070
imp 2093 89
all 2094
imp 2095 89
+ 2079 5
= 2097 112
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2096 2102
imp 2103 89
imp 2074 2104
imp 2105 89
imp 2092 2106
imp 2107 89
imp 2108 1762
imp 2109 89
imp 2110 89
imp 2091 2111
imp 2112 89
imp 2113 89
imp 2067 2114
imp 2115 89
imp 2116 89
imp 2056 2117
imp 2118 89
imp 2119 89
imp 2044 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 1809
imp 2138 89
imp 2139 89
imp 547 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2013 2148
all 2149
imp 2150 89
imp 2009 2151
imp 2152 89
imp 2153 89
imp 258 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
= 169 1047
imp 2163 89
all 2164
imp 2165 89
* 5 2045
s 2167
+ 2168 1
= 2169 283
imp 2170 89
all 2171
imp 2172 89
+ 288 2167
= 127 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2173 2179
imp 2180 89
imp 277 2181
imp 2166 2182
all 2183
all 2184
s 1179
* 2186 5
s 2187
= 1023 2188
imp 2189 89
all 2190
imp 2191 89
* 1 2188
+ 2193 597
= 17 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2192 2199
imp 2200 89
imp 2201 89
imp 2185 2202
imp 2203 89
imp 2204 89
imp 258 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
= 1606 1179
imp 2214 89
imp 1604 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 1600 2220
imp 2221 89
imp 1596 2222
imp 2223 89
= 1620 1036
imp 2225 89
imp 1604 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 1600 2231
imp 2232 89
imp 1618 2233
imp 2234 89
= 1179 0
imp 2236 1633
= 313 1084
imp 2238 89
all 2239
imp 2240 89
* 1084 1
+ 2242 17
= 2243 127
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 1317 2248
imp 2249 89
imp 2241 2250
imp 2251 89
imp 2237 2252
imp 2253 89
imp 2236 1652
= 7 1084
imp 2256 89
all 2257
imp 2258 89
+ 2242 5
= 2260 112
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2259 2265
imp 2266 89
imp 2241 2267
imp 2268 89
imp 2255 2269
imp 2270 89
imp 2271 1762
imp 2272 89
imp 2273 89
imp 2254 2274
imp 2275 89
imp 2276 89
imp 2235 2277
imp 2278 89
imp 2279 89
imp 2224 2280
imp 2281 89
imp 2282 89
imp 2213 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
= 17 59
imp 2301 89
imp 2300 2302
imp 2303 89
imp 2304 89
imp 2162 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 1997 2313
all 2314
all 2315
all 2316
all 2317
all 2318
imp 1541 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 326 2325
all 2326
all 2327
imp 1306 191
imp 322 2322
imp 2330 89
imp 2329 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
all 2336
all 2337
* 5 597
s 2339
+ 2340 1
= 2341 283
imp 2342 89
all 2343
imp 2344 89
+ 288 2339
= 127 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
imp 277 2353
imp 852 2354
all 2355
all 2356
imp 2357 933
imp 2358 89
imp 2359 89
imp 258 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
* 5 765
s 2369
+ 2370 1
= 2371 283
imp 2372 89
all 2373
imp 2374 89
+ 288 2369
= 127 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2375 2381
imp 2382 89
imp 277 2383
imp 948 2384
all 2385
all 2386
imp 2387 967
imp 2388 89
imp 2389 89
imp 258 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
* 1 112
= 5 2399
imp 2400 89
imp 2398 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2368 2406
all 2407
all 2408
all 2409
imp 2387 1005
imp 2411 89
imp 2412 89
imp 258 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2398 104
imp 2421 2422
all 2423
all 2424
all 2425
all 2426
imp 758 2354
all 2428
all 2429
imp 2430 836
imp 2431 89
imp 2432 89
imp 258 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
* 112 446
s 2442
+ 2443 1
= 2444 861
imp 2445 89
all 2446
imp 2447 89
+ 866 2442
= 17 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2448 2454
imp 2455 89
imp 2456 89
imp 2357 2457
imp 2458 89
imp 2459 89
imp 258 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2441 2468
all 2469
all 2470
all 2471
= 169 1022
imp 2473 89
all 2474
imp 2475 89
imp 2476 2384
all 2477
all 2478
s 638
* 2480 5
s 2481
= 740 2482
imp 2483 89
all 2484
imp 2485 89
* 1 2482
+ 2487 112
= 17 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
imp 2495 89
imp 2479 2496
imp 2497 89
imp 2498 89
imp 258 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
* 5 112
= 1 2508
imp 2507 2509
imp 2421 2510
all 2511
all 2512
all 2513
all 2514
s 133
+ 2516 1
= 2517 135
imp 2518 89
all 2519
imp 2520 89
imp 108 2521
imp 1305 2522
all 2523
all 2524
all 2525
all 2526
imp 1595 1306
= 147 446
imp 2529 89
imp 1447 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 441 2535
imp 2536 89
imp 2528 2537
imp 2538 89
= 1486 17
imp 2540 89
imp 1472 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 571 2546
imp 2547 89
imp 1485 2548
imp 2549 89
= 430 0
imp 2551 191
= 313 1438
imp 2553 89
all 2554
imp 2555 89
= 7 1605
imp 2557 89
all 2558
imp 2559 89
* 1438 5
+ 2561 1
= 2562 446
imp 2563 89
imp 2560 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2556 2569
imp 2570 89
imp 2552 2571
imp 2572 89
imp 2550 2573
imp 2539 2574
imp 571 2575
imp 441 2576
all 2577
all 2578
all 2579
all 2580
all 2581
imp 2441 326
all 2583
all 2584
imp 326 2585
all 2586
= 243 5
imp 2588 89
all 2589
imp 2590 89
imp 918 89
= 1 5
imp 2592 2593
imp 365 2594
all 2595
imp 2596 89
imp 2591 2597
imp 2598 89
imp 2599 326
all 2600
= 0 0
imp 186 2602
* 59 0
= 2604 17
imp 2605 89
imp 1146 2606
imp 2607 89
imp 2608 89
imp 1731 2609
imp 2610 89
imp 2611 89
imp 1697 2612
imp 2613 89
imp 2614 89
imp 1673 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 204 2629
imp 2630 89
imp 2603 2631
imp 2632 89
imp 186 2633
all 2634
all 2635
imp 1251 1176
imp 1146 2637
imp 1249 2638
imp 1214 2639
imp 1178 2640
all 2641
all 2642
all 2643
all 2644
all 2645
all 2646
all 2647
= 51 0
imp 1550 2649
+ 0 112
= 2651 127
= 1046 1706
imp 2653 89
all 2654
imp 2655 89
+ 1711 446
= 17 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2656 2662
imp 2663 89
imp 2664 89
imp 1704 2665
imp 2666 89
imp 2667 89
imp 258 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
= 637 245
imp 2677 89
all 2678
imp 2679 89
+ 250 127
= 17 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2680 2686
imp 2687 89
imp 2688 89
imp 300 2689
imp 2690 89
imp 2691 89
imp 258 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
* 59 51
= 2701 17
imp 2702 89
imp 1146 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 2708 89
imp 2676 2709
imp 2710 89
imp 2711 89
imp 2652 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 97 2726
imp 2727 89
imp 2650 2728
imp 2729 89
all 2730
+ 380 17
= 2732 127
= 1046 127
imp 2734 89
all 2735
imp 2736 89
imp 2737 1306
= 128 446
imp 2739 89
all 2740
imp 2741 89
+ 597 112
= 2743 765
imp 2166 297
all 2745
all 2746
= 1046 2188
imp 2748 89
all 2749
imp 2750 89
+ 2193 446
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2751 2757
imp 2758 89
imp 2759 89
imp 2747 2760
imp 2761 89
imp 2762 89
imp 258 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
= 637 1323
imp 2772 89
all 2773
imp 2774 89
+ 1328 127
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2775 2781
imp 2782 89
imp 2783 89
imp 1320 2784
imp 2785 89
imp 2786 89
imp 258 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 1378
imp 2796 89
imp 2797 89
imp 2771 2798
imp 2799 89
imp 2800 89
imp 2744 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2742 2815
imp 2816 89
imp 2738 2817
imp 2818 89
= 1046 636
imp 2820 89
all 2821
imp 2822 89
imp 2823 191
= 637 446
imp 2825 89
all 2826
imp 2827 89
+ 1022 112
= 2829 765
= 169 1085
imp 2831 89
all 2832
imp 2833 89
imp 2834 297
all 2835
all 2836
s 1321
* 2838 5
s 2839
= 637 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 127
= 17 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2853 89
imp 2837 2854
imp 2855 89
imp 2856 89
imp 258 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 1272
imp 2866 89
imp 2867 89
imp 2771 2868
imp 2869 89
imp 2870 89
imp 2830 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2828 2885
imp 2886 89
imp 2824 2887
imp 2888 89
+ 2480 1
= 2890 636
imp 2891 89
all 2892
imp 2893 89
imp 2894 216
= 2829 1222
= 169 1048
imp 2897 89
all 2898
imp 2899 89
imp 2900 297
all 2901
all 2902
s 2186
* 2904 5
s 2905
= 1046 2906
imp 2907 89
all 2908
imp 2909 89
* 1 2906
+ 2911 446
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2910 2917
imp 2918 89
imp 2919 89
imp 2903 2920
imp 2921 89
imp 2922 89
imp 258 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
+ 446 127
* 59 2932
= 2933 17
imp 2934 89
imp 1146 2935
imp 2936 89
imp 2937 89
imp 2865 2938
imp 2939 89
imp 2940 89
imp 2931 2941
imp 2942 89
imp 2943 89
imp 2896 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 642 2958
imp 2959 89
imp 2895 2960
imp 2961 89
imp 2889 2962
imp 2819 2963
imp 2733 2964
all 2965
all 2966
all 2967
all 2968
all 2969
imp 180 2649
= 1672 127
imp 1731 2706
imp 2973 89
imp 2974 89
imp 2676 2975
imp 2976 89
imp 2977 89
imp 2972 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 92 2992
imp 2993 89
imp 2971 2994
imp 2995 89
all 2996
= 637 380
imp 2998 89
all 2999
imp 3000 89
imp 3001 191
= 740 127
imp 3003 89
all 3004
imp 3005 89
+ 848 112
= 3007 597
= 169 2186
imp 3009 89
all 3010
imp 3011 89
imp 3012 297
all 3013
all 3014
s 1187
* 3016 5
s 3017
= 637 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 127
= 17 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
imp 3031 89
imp 3015 3032
imp 3033 89
imp 3034 89
imp 258 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 1272
imp 3044 89
imp 3045 89
imp 1348 3046
imp 3047 89
imp 3048 89
imp 3008 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3006 3063
imp 3064 89
imp 3002 3065
imp 3066 89
+ 859 1
= 3068 380
imp 3069 89
all 3070
imp 3071 89
imp 3072 216
= 740 636
imp 3074 89
all 3075
imp 3076 89
= 3007 1022
= 1046 2840
imp 3079 89
all 3080
imp 3081 89
+ 2845 446
= 17 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3089 89
imp 3090 89
imp 2837 3091
imp 3092 89
imp 3093 89
imp 258 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3043 2938
imp 3103 89
imp 3104 89
imp 3102 3105
imp 3106 89
imp 3107 89
imp 3078 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3077 3122
imp 3123 89
imp 3073 3124
imp 3125 89
imp 3067 3126
imp 1402 3127
all 3128
all 3129
all 3130
all 3131
imp 1296 89
all 3133
imp 3134 89
all 3135
all 3136
* 446 5
+ 127 3138
* 446 1
+ 112 3140
= 3139 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
+ 112 3138
+ 17 3140
= 3149 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
= 3139 3150
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3157 3164
imp 3148 3165
all 3166
all 3167
all 3168
all 3169
+ 146 3138
+ 430 3140
= 3171 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3148 3179
all 3180
all 3181
all 3182
all 3183
= 1 112
imp 1467 3185
+ 335 5
= 3187 127
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 501 3192
imp 3193 89
imp 571 3194
imp 3195 89
imp 3186 3196
imp 3197 89
imp 3198 1541
imp 1484 3199
imp 571 3200
all 3201
all 3202
all 3203
all 3204
* 5 1076
s 3206
+ 3207 1
= 3208 283
imp 3209 89
all 3210
imp 3211 89
+ 288 3206
= 127 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
imp 277 3220
imp 1183 3221
all 3222
all 3223
+ 1222 1
= 3225 1189
imp 3226 89
all 3227
imp 3228 89
+ 1194 765
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 89
imp 3224 3238
imp 3239 89
imp 3240 89
imp 258 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 1670 1028
= 313 590
imp 3251 89
all 3252
imp 3253 89
* 590 446
+ 3255 1
= 3256 798
imp 3257 89
imp 2013 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3254 3263
imp 3264 89
imp 3250 3265
imp 3266 89
imp 1670 1595
* 590 127
+ 3269 1
= 3270 765
imp 3271 89
imp 2013 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3254 3277
imp 3278 89
imp 3268 3279
imp 3280 89
+ 1187 1
= 3282 765
imp 3283 89
all 3284
imp 3285 89
imp 3286 1467
+ 765 1
= 3288 798
imp 3289 89
all 3290
imp 3291 89
+ 1179 112
= 3293 1084
imp 2078 297
all 3295
all 3296
s 1038
* 3298 5
s 3299
= 1046 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 446
= 17 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
imp 3313 89
imp 3297 3314
imp 3315 89
imp 3316 89
imp 258 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
= 169 2045
imp 3326 89
all 3327
imp 3328 89
imp 3329 297
all 3330
all 3331
s 1076
* 3333 5
s 3334
= 637 3335
imp 3336 89
all 3337
imp 3338 89
* 1 3335
+ 3340 127
= 17 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3339 3346
imp 3347 89
imp 3348 89
imp 3332 3349
imp 3350 89
imp 3351 89
imp 258 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
* 59 590
= 3361 17
imp 3362 89
imp 1146 3363
imp 3364 89
imp 3365 89
imp 3360 3366
imp 3367 89
imp 3368 89
imp 3325 3369
imp 3370 89
imp 3371 89
imp 3294 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3292 3386
imp 3387 89
imp 3287 3388
imp 3389 89
= 740 1189
imp 3391 89
all 3392
imp 3393 89
+ 1194 112
= 17 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3394 3400
imp 3401 89
= 7 1036
imp 3403 89
all 3404
imp 3405 89
v n24
* 5 3407
s 3408
+ 3409 1
= 3410 283
imp 3411 89
all 3412
imp 3413 89
+ 288 3408
= 127 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
imp 277 3422
imp 1317 3423
all 3424
all 3425
imp 3426 1583
imp 3427 89
imp 3428 89
imp 258 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
= 1606 1855
imp 3438 89
imp 1604 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 1600 3444
imp 3445 89
imp 1596 3446
imp 3447 89
= 1620 1551
imp 3449 89
imp 1604 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 1600 3455
imp 3456 89
imp 1618 3457
imp 3458 89
= 1855 0
imp 3460 1633
v n20
= 313 3462
imp 3463 89
all 3464
imp 3465 89
= 169 3462
imp 3467 89
all 3468
imp 3469 89
* 3462 1
+ 3471 17
= 3472 127
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
imp 3466 3479
imp 3480 89
imp 3461 3481
imp 3482 89
imp 3460 1652
= 7 3462
imp 3485 89
all 3486
imp 3487 89
+ 3471 5
= 3489 112
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3488 3494
imp 3495 89
imp 3466 3496
imp 3497 89
imp 3484 3498
imp 3499 89
imp 3500 1762
imp 3501 89
imp 3502 89
imp 3483 3503
imp 3504 89
imp 3505 89
imp 3459 3506
imp 3507 89
imp 3508 89
imp 3448 3509
imp 3510 89
imp 3511 89
imp 3437 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 1809
imp 3530 89
imp 3531 89
imp 547 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3406 3540
all 3541
imp 3542 89
imp 3402 3543
imp 3544 89
imp 3545 89
imp 258 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
* 1179 5
+ 127 3555
* 1179 1
+ 430 3557
= 3556 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3554 3565
imp 2819 3566
imp 3390 3567
imp 3281 3568
imp 3267 3569
imp 3249 3570
all 3571
all 3572
all 3573
all 3574
all 3575
all 3576
imp 3012 3221
all 3578
all 3579
= 3225 3018
imp 3581 89
all 3582
imp 3583 89
+ 3023 765
= 17 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 3592 89
imp 3580 3593
imp 3594 89
imp 3595 89
imp 258 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
= 740 3018
imp 3605 89
all 3606
imp 3607 89
+ 3023 112
= 17 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3608 3614
imp 3615 89
= 7 1321
imp 3617 89
all 3618
imp 3619 89
imp 3620 3540
all 3621
imp 3622 89
imp 3616 3623
imp 3624 89
imp 3625 89
imp 258 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 3565
imp 2819 3635
imp 3390 3636
imp 3281 3637
imp 3267 3638
imp 3604 3639
all 3640
all 3641
all 3642
all 3643
all 3644
all 3645
imp 3577 3646
all 3647
* 5 1047
s 3649
+ 3650 1
= 3651 283
imp 3652 89
all 3653
imp 3654 89
+ 288 3649
= 127 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 277 3663
imp 262 3664
all 3665
all 3666
= 3225 245
imp 3668 89
all 3669
imp 3670 89
+ 250 765
= 17 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3671 3677
imp 3678 89
imp 3679 89
imp 3667 3680
imp 3681 89
imp 3682 89
imp 258 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
= 3256 765
imp 3692 89
imp 2013 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3254 3698
imp 3699 89
imp 3250 3700
imp 3701 89
= 3270 597
imp 3703 89
imp 2013 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3254 3709
imp 3710 89
imp 3268 3711
imp 3712 89
= 3225 597
imp 3714 89
all 3715
imp 3716 89
imp 3717 1467
+ 597 1
= 3719 765
imp 3720 89
all 3721
imp 3722 89
+ 1036 112
= 3724 1179
= 1046 3335
imp 3726 89
all 3727
imp 3728 89
+ 3340 446
= 17 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3729 3735
imp 3736 89
imp 3737 89
imp 3332 3738
imp 3739 89
imp 3740 89
imp 258 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
= 637 1050
imp 3750 89
all 3751
imp 3752 89
+ 1055 127
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 89
imp 1045 3762
imp 3763 89
imp 3764 89
imp 258 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 3366
imp 3774 89
imp 3775 89
imp 3749 3776
imp 3777 89
imp 3778 89
imp 3725 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3723 3793
imp 3794 89
imp 3718 3795
imp 3796 89
v n23
* 5 3798
s 3799
+ 3800 1
= 3801 283
imp 3802 89
all 3803
imp 3804 89
+ 288 3799
= 127 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3805 3811
imp 3812 89
imp 277 3813
imp 1317 3814
all 3815
all 3816
imp 3817 1583
imp 3818 89
imp 3819 89
imp 258 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
= 1606 1551
imp 3829 89
imp 1604 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 1600 3835
imp 3836 89
imp 1596 3837
imp 3838 89
= 1620 2070
imp 3840 89
imp 1604 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 1600 3846
imp 3847 89
imp 1618 3848
imp 3849 89
= 1551 0
imp 3851 1633
= 313 1855
imp 3853 89
all 3854
imp 3855 89
= 169 1855
imp 3857 89
all 3858
imp 3859 89
* 1855 1
+ 3861 17
= 3862 127
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
imp 3856 3869
imp 3870 89
imp 3852 3871
imp 3872 89
imp 3851 1652
= 7 1855
imp 3875 89
all 3876
imp 3877 89
+ 3861 5
= 3879 112
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3878 3884
imp 3885 89
imp 3856 3886
imp 3887 89
imp 3874 3888
imp 3889 89
imp 3890 1762
imp 3891 89
imp 3892 89
imp 3873 3893
imp 3894 89
imp 3895 89
imp 3850 3896
imp 3897 89
imp 3898 89
imp 3839 3899
imp 3900 89
imp 3901 89
imp 3828 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 1809
imp 3920 89
imp 3921 89
imp 547 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 1550 3930
all 3931
imp 3932 89
imp 905 3933
imp 3934 89
imp 3935 89
imp 258 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
* 1036 5
+ 127 3945
* 1036 1
+ 430 3947
= 3946 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3944 3955
imp 2819 3956
imp 3797 3957
imp 3713 3958
imp 3702 3959
imp 3691 3960
all 3961
all 3962
all 3963
all 3964
all 3965
all 3966
ind 3577
+ 446 3555
+ 17 3557
= 3969 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
= 112 1
* 5 51
* 17 51
= 3980 70
imp 1550 3540
all 3982
imp 3983 89
imp 905 3984
imp 3985 89
imp 3986 89
imp 258 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 918
v n25
* 5 3997
s 3998
+ 3999 1
= 4000 283
imp 4001 89
all 4002
imp 4003 89
+ 288 3998
= 127 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4004 4010
imp 4011 89
imp 277 4012
imp 1317 4013
all 4014
all 4015
imp 4016 1583
imp 4017 89
imp 4018 89
imp 258 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
= 1606 3462
imp 4028 89
imp 1604 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 1600 4034
imp 4035 89
imp 1596 4036
imp 4037 89
= 3462 0
imp 4039 1633
= 313 2014
imp 4041 89
all 4042
imp 4043 89
= 169 2014
imp 4045 89
all 4046
imp 4047 89
* 2014 1
+ 4049 17
= 4050 127
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4048 4055
imp 4056 89
imp 4044 4057
imp 4058 89
imp 4040 4059
imp 4060 89
imp 4039 1652
= 7 2014
imp 4063 89
all 4064
imp 4065 89
+ 4049 5
= 4067 112
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4044 4074
imp 4075 89
imp 4062 4076
imp 4077 89
imp 4078 1762
imp 4079 89
imp 4080 89
imp 4061 4081
imp 4082 89
imp 4083 89
imp 1631 4084
imp 4085 89
imp 4086 89
imp 4038 4087
imp 4088 89
imp 4089 89
imp 4027 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 1809
imp 4108 89
imp 4109 89
imp 547 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 1550 4118
all 4119
imp 4120 89
imp 905 4121
imp 4122 89
imp 4123 89
imp 258 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 918
all 4133
v n26
* 5 4135
s 4136
+ 4137 1
= 4138 283
imp 4139 89
all 4140
imp 4141 89
+ 288 4136
= 127 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 277 4150
imp 1317 4151
all 4152
all 4153
imp 4154 1583
imp 4155 89
imp 4156 89
imp 258 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
= 2014 0
imp 4166 1633
v n22
= 313 4168
imp 4169 89
all 4170
imp 4171 89
= 169 4168
imp 4173 89
all 4174
imp 4175 89
* 4168 1
+ 4177 17
= 4178 127
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
imp 4172 4185
imp 4186 89
imp 4167 4187
imp 4188 89
imp 4166 1652
= 7 4168
imp 4191 89
all 4192
imp 4193 89
+ 4177 5
= 4195 112
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4194 4200
imp 4201 89
imp 4172 4202
imp 4203 89
imp 4190 4204
imp 4205 89
imp 4206 1762
imp 4207 89
imp 4208 89
imp 4189 4209
imp 4210 89
imp 4211 89
imp 1631 4212
imp 4213 89
imp 4214 89
imp 1617 4215
imp 4216 89
imp 4217 89
imp 4165 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 1809
imp 4236 89
imp 4237 89
imp 547 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 1550 4246
all 4247
imp 4248 89
imp 905 4249
imp 4250 89
imp 4251 89
imp 258 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 918
all 4261
all 4262
hyp
spec 1838 765 4264
spec 4263 597 4265
spec 4134 590 4266
spec 3996 1 4267
mp 3944 4268 4264
refl 1
law 4270
subst 2593 1 51 4269 4271
refl 3979
law 4273
subst 3981 51 1 4272 4274
= 1 3980
spec 53 5 4264
subst 4276 3979 5 4277 4274
subst 1455 3979 59 4275 4278
imp 3717 1306
imp 3773 1378
imp 4281 89
imp 4282 89
imp 3749 4283
imp 4284 89
imp 4285 89
imp 3725 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 3723 4300
imp 4301 89
imp 4280 4302
imp 4303 89
imp 3286 1595
* 59 597
= 4306 17
imp 4307 89
imp 1146 4308
imp 4309 89
imp 4310 89
imp 3360 4311
imp 4312 89
imp 4313 89
imp 3325 4314
imp 4315 89
imp 4316 89
imp 3294 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 3292 4331
imp 4332 89
imp 4305 4333
imp 4334 89
imp 3286 191
imp 3360 1272
imp 4337 89
imp 4338 89
imp 3325 4339
imp 4340 89
imp 4341 89
imp 3294 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 3292 4356
imp 4357 89
imp 4336 4358
imp 4359 89
imp 4360 3978
imp 4335 4361
+ 1321 1
= 4363 798
imp 4364 89
all 4365
imp 4366 89
imp 4367 1306
+ 798 1
= 4369 1036
imp 4370 89
all 4371
imp 4372 89
+ 1084 112
= 4374 1047
= 169 1551
imp 4376 89
all 4377
imp 4378 89
imp 4379 297
all 4380
all 4381
s 2045
* 4383 5
s 4384
= 1046 4385
imp 4386 89
all 4387
imp 4388 89
* 1 4385
+ 4390 446
= 17 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4389 4396
imp 4397 89
imp 4398 89
imp 4382 4399
imp 4400 89
imp 4401 89
imp 258 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
= 637 3300
imp 4411 89
all 4412
imp 4413 89
+ 3305 127
= 17 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4414 4420
imp 4421 89
imp 4422 89
imp 3297 4423
imp 4424 89
imp 4425 89
imp 258 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 1378
imp 4435 89
imp 4436 89
imp 4410 4437
imp 4438 89
imp 4439 89
imp 4375 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4373 4454
imp 4455 89
imp 4368 4456
imp 4457 89
imp 4367 191
imp 4434 1272
imp 4460 89
imp 4461 89
imp 4410 4462
imp 4463 89
imp 4464 89
imp 4375 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4373 4479
imp 4480 89
imp 4459 4481
imp 4482 89
imp 4483 104
imp 4458 4484
all 4485
+ 2186 1
= 4487 112
imp 4488 89
all 4489
imp 4490 89
imp 4491 1306
= 113 1179
imp 4493 89
all 4494
imp 4495 89
= 1312 1076
imp 3860 297
all 4498
all 4499
s 2070
* 4501 5
s 4502
= 1046 4503
imp 4504 89
all 4505
imp 4506 89
* 1 4503
+ 4508 446
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4507 4514
imp 4515 89
imp 4516 89
imp 4500 4517
imp 4518 89
imp 4519 89
imp 258 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 1381
imp 4529 89
imp 4530 89
imp 4497 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4496 4545
imp 4546 89
imp 4492 4547
imp 4548 89
imp 4491 191
imp 4528 1406
imp 4551 89
imp 4552 89
imp 4497 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4496 4567
imp 4568 89
imp 4550 4569
imp 4570 89
imp 4571 104
imp 4549 4572
all 4573
all 4574
spec 1432 597 4264
spec 4575 590 4576
spec 4486 17 4577
spec 4362 5 4578
mp 3797 4579 4264
= 3282 5
imp 4581 89
all 4582
imp 4583 89
imp 4584 1467
= 8 798
imp 4586 89
all 4587
imp 4588 89
= 1672 1084
imp 1731 3366
imp 4591 89
imp 4592 89
imp 3325 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4589 4610
imp 4611 89
imp 4585 4612
imp 4613 89
= 590 0
imp 2649 4615
= 313 51
imp 4617 89
all 4618
imp 4619 89
= 7 51
imp 4621 89
all 4622
imp 4623 89
* 51 597
+ 4625 1
= 4626 597
imp 4627 89
imp 4624 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4620 4633
imp 4634 89
imp 4616 4635
imp 4636 89
imp 2649 1595
* 51 127
+ 4639 1
= 4640 597
imp 4641 89
imp 4624 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4620 4647
imp 4648 89
imp 4638 4649
imp 4650 89
imp 2649 1028
* 51 446
+ 4653 1
= 4654 765
imp 4655 89
imp 4624 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4620 4661
imp 4662 89
imp 4652 4663
imp 4664 89
imp 2649 191
+ 244 1
= 4667 765
imp 4668 89
imp 4624 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4620 4674
imp 4675 89
imp 4666 4676
imp 4677 89
= 127 1
imp 4678 4679
imp 4665 4680
imp 2649 1306
* 51 17
+ 4683 1
= 4684 798
imp 4685 89
imp 4624 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4620 4691
imp 4692 89
imp 4682 4693
imp 4694 89
= 4667 798
imp 4696 89
imp 4624 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4620 4702
imp 4703 89
imp 4666 4704
imp 4705 89
imp 4706 104
imp 4695 4707
all 4708
= 1473 1036
imp 4710 89
imp 1472 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 571 4716
imp 4717 89
imp 1468 4718
imp 4719 89
= 1486 1036
imp 4721 89
imp 1472 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 571 4727
imp 4728 89
imp 1485 4729
imp 4730 89
imp 4731 104
imp 4720 4732
all 4733
all 4734
spec 1502 590 4264
spec 4735 51 4736
spec 4709 112 4737
spec 4681 590 4738
imp 191 1028
* 5 446
+ 4741 1
= 4742 765
imp 4743 89
imp 234 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 326 4749
imp 4750 89
imp 4740 4751
imp 4752 89
imp 262 3221
all 4754
all 4755
imp 4756 906
imp 4757 89
imp 4758 89
imp 258 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 918
spec 1535 765 4264
spec 4768 446 4769
mp 3691 4770 4264
subst 4753 446 51 4771 4264
mp 4651 4739 4772
* 51 590
+ 4774 0
= 4775 590
imp 4776 89
imp 4620 4777
imp 4778 89
= 597 0
imp 2649 4780
* 51 765
+ 4782 1
= 4783 765
imp 4784 89
imp 4624 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4620 4790
imp 4791 89
imp 4781 4792
imp 4793 89
imp 4630 4794
imp 4671 4695
all 4796
= 1537 798
imp 4798 89
imp 501 4799
imp 4800 89
imp 4801 4720
all 4802
all 4803
spec 1545 590 4264
spec 4804 51 4805
spec 4797 590 4806
spec 4795 0 4807
spec 317 0 4264
mp 4620 4264 4809
+ 4625 0
= 4811 1
+ 590 0
add0 590
law 4814
+ 1 0
= 4811 4816
spec 56 590 4264
refl 4775
law 4819
subst 4817 4774 590 4818 4820
subst 4812 4813 590 4815 4821
mp 4776 4810 4822
intro 4823
mp 4779 4808 4824
mp 4637 4773 4825
imp 1447 1467
+ 446 1
= 4828 5
imp 4829 89
all 4830
imp 4831 89
+ 765 112
= 4833 127
= 637 2188
imp 4835 89
all 4836
imp 4837 89
+ 2193 127
= 17 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4838 4844
imp 4845 89
imp 4846 89
imp 2747 4847
imp 4848 89
imp 4849 89
imp 258 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 3366
imp 4859 89
imp 4860 89
imp 2676 4861
imp 4862 89
imp 4863 89
imp 4834 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4832 4878
imp 4879 89
imp 4827 4880
imp 4881 89
imp 2649 1670
+ 4774 1
= 4884 798
imp 4885 89
imp 4624 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4620 4891
imp 4892 89
imp 4883 4893
imp 4894 89
= 446 1
imp 4706 4896
imp 4895 4897
= 4684 1036
imp 4899 89
imp 4624 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4620 4905
imp 4906 89
imp 4682 4907
imp 4908 89
= 4667 1036
imp 4910 89
imp 4624 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4620 4916
imp 4917 89
imp 4666 4918
imp 4919 89
imp 4920 104
imp 4909 4921
all 4922
= 1473 1179
imp 4924 89
imp 1472 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 571 4930
imp 4931 89
imp 1468 4932
imp 4933 89
= 1486 1179
imp 4935 89
imp 1472 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 571 4941
imp 4942 89
imp 1485 4943
imp 4944 89
imp 4945 104
imp 4934 4946
all 4947
all 4948
spec 1502 597 4264
spec 4949 51 4950
spec 4923 127 4951
spec 4898 597 4952
imp 191 1670
+ 1504 1
= 4955 798
imp 4956 89
imp 234 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 326 4962
imp 4963 89
imp 4954 4964
imp 4965 89
subst 4966 446 51 4771 4264
mp 4665 4953 4967
= 4811 597
imp 4969 89
imp 4620 4970
imp 4971 89
= 765 0
imp 2649 4973
* 51 798
+ 4975 1
= 4976 798
imp 4977 89
imp 4624 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4620 4983
imp 4984 89
imp 4974 4985
imp 4986 89
imp 4787 4987
imp 4699 4909
all 4989
= 1537 1036
imp 4991 89
imp 501 4992
imp 4993 89
imp 4994 4934
all 4995
all 4996
spec 1545 597 4264
spec 4997 51 4998
spec 4990 597 4999
spec 4988 0 5000
+ 4782 0
= 5002 1
+ 597 0
add0 597
law 5005
= 5002 4816
spec 56 597 4264
refl 4811
law 5009
subst 5007 4625 597 5008 5010
subst 5003 5004 597 5006 5011
mp 4969 4810 5012
intro 5013
mp 4972 5001 5014
mp 4794 4968 5015
subst 4882 127 597 5016 4264
subst 4614 112 590 4826 5017
mp 4304 4580 5018
subst 3978 5 59 4279 5019
+ 17 3555
= 5021 3970
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
spec 1849 765 4264
spec 5028 17 5029
subst 3977 17 59 5020 5030
intro 5031
intro 5032
intro 5033
intro 5034
intro 5035
intro 5036
gen 5037
gen 5038
gen 5039
gen 5040
gen 5041
gen 5042
mp 3967 3968 5043
= 1606 2014
imp 5045 89
imp 1604 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 1600 5051
imp 5052 89
imp 1596 5053
imp 5054 89
= 1620 3462
imp 5056 89
imp 1604 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 1600 5062
imp 5063 89
imp 1618 5064
imp 5065 89
imp 5066 4212
imp 5067 89
imp 5068 89
imp 5055 5069
imp 5070 89
imp 5071 89
imp 4165 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 1809
imp 5090 89
imp 5091 89
imp 547 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 2259 5100
all 5101
imp 5102 89
imp 4846 5103
imp 5104 89
imp 5105 89
imp 258 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 4379 2030
all 5115
all 5116
= 1023 4385
imp 5118 89
all 5119
imp 5120 89
+ 4390 597
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
imp 5129 89
imp 5117 5130
imp 5131 89
imp 5132 89
imp 258 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 2120
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 2302
imp 5159 89
imp 5160 89
imp 5114 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
= 740 2840
imp 5169 89
all 5170
imp 5171 89
+ 2845 112
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
= 7 2186
imp 5181 89
all 5182
imp 5183 89
= 1620 1855
imp 5185 89
imp 1604 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 1600 5191
imp 5192 89
imp 1618 5193
imp 5194 89
imp 5195 4084
imp 5196 89
imp 5197 89
imp 4038 5198
imp 5199 89
imp 5200 89
imp 4027 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 1809
imp 5219 89
imp 5220 89
imp 547 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5184 5229
all 5230
imp 5231 89
imp 5180 5232
imp 5233 89
imp 5234 89
imp 258 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
= 7 1047
imp 5244 89
all 5245
imp 5246 89
v n27
* 5 5248
s 5249
+ 5250 1
= 5251 283
imp 5252 89
all 5253
imp 5254 89
+ 288 5249
= 127 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 277 5263
imp 1317 5264
all 5265
all 5266
imp 5267 1583
imp 5268 89
imp 5269 89
imp 258 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
= 1606 4168
imp 5279 89
imp 1604 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 1600 5285
imp 5286 89
imp 1596 5287
imp 5288 89
= 1620 2014
imp 5290 89
imp 1604 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 1600 5296
imp 5297 89
imp 1618 5298
imp 5299 89
= 4168 0
imp 5301 1633
= 313 3798
imp 5303 89
all 5304
imp 5305 89
= 169 3798
imp 5307 89
all 5308
imp 5309 89
* 3798 1
+ 5311 17
= 5312 127
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
imp 5306 5319
imp 5320 89
imp 5302 5321
imp 5322 89
imp 5301 1652
= 7 3798
imp 5325 89
all 5326
imp 5327 89
+ 5311 5
= 5329 112
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
imp 5306 5336
imp 5337 89
imp 5324 5338
imp 5339 89
imp 5340 1762
imp 5341 89
imp 5342 89
imp 5323 5343
imp 5344 89
imp 5345 89
imp 5300 5346
imp 5347 89
imp 5348 89
imp 5289 5349
imp 5350 89
imp 5351 89
imp 5278 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 1809
imp 5370 89
imp 5371 89
imp 547 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5247 5380
all 5381
imp 5382 89
imp 1100 5383
imp 5384 89
imp 5385 89
imp 258 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
* 5 4168
s 5395
+ 5396 1
= 5397 283
imp 5398 89
all 5399
imp 5400 89
+ 288 5395
= 127 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 277 5409
imp 3860 5410
all 5411
all 5412
= 1023 4503
imp 5414 89
all 5415
imp 5416 89
+ 4508 597
= 17 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 5425 89
imp 5413 5426
imp 5427 89
imp 5428 89
imp 258 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
= 1606 2070
imp 5438 89
imp 1604 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 1600 5444
imp 5445 89
imp 1596 5446
imp 5447 89
= 1620 2045
imp 5449 89
imp 1604 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 1600 5455
imp 5456 89
imp 1618 5457
imp 5458 89
= 2070 0
imp 5460 1633
= 313 1551
imp 5462 89
all 5463
imp 5464 89
* 1551 1
+ 5466 17
= 5467 127
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 4379 5472
imp 5473 89
imp 5465 5474
imp 5475 89
imp 5461 5476
imp 5477 89
imp 5460 1652
= 7 1551
imp 5480 89
all 5481
imp 5482 89
+ 5466 5
= 5484 112
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5483 5489
imp 5490 89
imp 5465 5491
imp 5492 89
imp 5479 5493
imp 5494 89
imp 5495 1762
imp 5496 89
imp 5497 89
imp 5478 5498
imp 5499 89
imp 5500 89
imp 5459 5501
imp 5502 89
imp 5503 89
imp 5448 5504
imp 5505 89
imp 5506 89
imp 5437 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 2302
imp 5525 89
imp 5526 89
imp 5394 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5243 5535
imp 1854 5100
all 5537
imp 5538 89
imp 932 5539
imp 5540 89
imp 5541 89
imp 258 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
v n28
* 5 5551
s 5552
+ 5553 1
= 5554 283
imp 5555 89
all 5556
imp 5557 89
+ 288 5552
= 127 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
imp 277 5566
imp 1317 5567
all 5568
all 5569
imp 5570 1583
imp 5571 89
imp 5572 89
imp 258 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
= 1606 3798
imp 5582 89
imp 1604 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 1600 5588
imp 5589 89
imp 1596 5590
imp 5591 89
= 1620 4168
imp 5593 89
imp 1604 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 1600 5599
imp 5600 89
imp 1618 5601
imp 5602 89
= 3798 0
imp 5604 1633
= 313 3407
imp 5606 89
all 5607
imp 5608 89
= 169 3407
imp 5610 89
all 5611
imp 5612 89
* 3407 1
+ 5614 17
= 5615 127
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
imp 5609 5622
imp 5623 89
imp 5605 5624
imp 5625 89
imp 5604 1652
= 7 3407
imp 5628 89
all 5629
imp 5630 89
+ 5614 5
= 5632 112
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
imp 5609 5639
imp 5640 89
imp 5627 5641
imp 5642 89
imp 5643 1762
imp 5644 89
imp 5645 89
imp 5626 5646
imp 5647 89
imp 5648 89
imp 5603 5649
imp 5650 89
imp 5651 89
imp 5592 5652
imp 5653 89
imp 5654 89
imp 5581 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 1809
imp 5673 89
imp 5674 89
imp 547 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 2013 5683
all 5684
imp 5685 89
imp 2009 5686
imp 5687 89
imp 5688 89
imp 258 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 2166 3814
all 5698
all 5699
imp 5700 2202
imp 5701 89
imp 5702 89
imp 258 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 3902
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 2302
imp 5729 89
imp 5730 89
imp 5697 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5550 5739
all 5740
imp 1907 5346
imp 5742 89
imp 5743 89
imp 5289 5744
imp 5745 89
imp 5746 89
imp 5278 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 1809
imp 5765 89
imp 5766 89
imp 547 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 1854 5775
all 5776
imp 5777 89
imp 932 5778
imp 5779 89
imp 5780 89
imp 258 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
v n29
* 5 5790
s 5791
+ 5792 1
= 5793 283
imp 5794 89
all 5795
imp 5796 89
+ 288 5791
= 127 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5797 5803
imp 5804 89
imp 277 5805
imp 1317 5806
all 5807
all 5808
imp 5809 1583
imp 5810 89
imp 5811 89
imp 258 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
= 1606 3407
imp 5821 89
imp 1604 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 1600 5827
imp 5828 89
imp 1596 5829
imp 5830 89
= 3407 0
imp 5832 1633
= 313 3997
imp 5834 89
all 5835
imp 5836 89
= 169 3997
imp 5838 89
all 5839
imp 5840 89
* 3997 1
+ 5842 17
= 5843 127
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
imp 5837 5850
imp 5851 89
imp 5833 5852
imp 5853 89
imp 5832 1652
= 7 3997
imp 5856 89
all 5857
imp 5858 89
+ 5842 5
= 5860 112
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5859 5865
imp 5866 89
imp 5837 5867
imp 5868 89
imp 5855 5869
imp 5870 89
imp 5871 1762
imp 5872 89
imp 5873 89
imp 5854 5874
imp 5875 89
imp 5876 89
imp 2067 5877
imp 5878 89
imp 5879 89
imp 5831 5880
imp 5881 89
imp 5882 89
imp 5820 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 1809
imp 5901 89
imp 5902 89
imp 547 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 2013 5911
all 5912
imp 5913 89
imp 2009 5914
imp 5915 89
imp 5916 89
imp 258 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 2166 3423
all 5926
all 5927
imp 5928 2202
imp 5929 89
imp 5930 89
imp 258 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 2235 3506
imp 5940 89
imp 5941 89
imp 3448 5942
imp 5943 89
imp 5944 89
imp 5939 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 2302
imp 5963 89
imp 5964 89
imp 5925 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5789 5973
all 5974
all 5975
imp 1907 5649
imp 5977 89
imp 5978 89
imp 1896 5979
imp 5980 89
imp 5981 89
imp 5581 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 1809
imp 6000 89
imp 6001 89
imp 547 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 1854 6010
all 6011
imp 6012 89
imp 932 6013
imp 6014 89
imp 6015 89
imp 258 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
v n30
* 5 6025
s 6026
+ 6027 1
= 6028 283
imp 6029 89
all 6030
imp 6031 89
+ 288 6026
= 127 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6032 6038
imp 6039 89
imp 277 6040
imp 1317 6041
all 6042
all 6043
imp 6044 1583
imp 6045 89
imp 6046 89
imp 258 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
= 3997 0
imp 6056 1633
= 313 4135
imp 6058 89
all 6059
imp 6060 89
= 169 4135
imp 6062 89
all 6063
imp 6064 89
* 4135 1
+ 6066 17
= 6067 127
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
imp 6061 6074
imp 6075 89
imp 6057 6076
imp 6077 89
imp 6056 1652
= 7 4135
imp 6080 89
all 6081
imp 6082 89
+ 6066 5
= 6084 112
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6083 6089
imp 6090 89
imp 6061 6091
imp 6092 89
imp 6079 6093
imp 6094 89
imp 6095 1762
imp 6096 89
imp 6097 89
imp 6078 6098
imp 6099 89
imp 6100 89
imp 2067 6101
imp 6102 89
imp 6103 89
imp 2056 6104
imp 6105 89
imp 6106 89
imp 6055 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 1809
imp 6125 89
imp 6126 89
imp 547 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 2013 6135
all 6136
imp 6137 89
imp 2009 6138
imp 6139 89
imp 6140 89
imp 258 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 2166 4013
all 6150
all 6151
imp 6152 2202
imp 6153 89
imp 6154 89
imp 258 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 2235 4084
imp 6164 89
imp 6165 89
imp 2224 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 2302
imp 6187 89
imp 6188 89
imp 6149 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6024 6197
all 6198
all 6199
all 6200
spec 2318 798 4264
spec 6201 765 6202
spec 5976 597 6203
spec 5741 590 6204
spec 5536 1 6205
mp 3634 6206 4264
* 1084 5
+ 446 6208
+ 1438 2242
= 6209 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
* 1047 5
+ 590 6218
* 1047 1
+ 1605 6220
= 6219 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
* 1076 5
+ 597 6229
+ 3255 1639
= 6230 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
* 1038 5
+ 765 6239
* 597 590
+ 6241 1914
= 6240 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
* 2045 5
+ 798 6250
* 765 597
* 2045 1
+ 6252 6253
= 6251 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
* 2070 5
+ 1036 6262
* 798 765
+ 6264 2079
= 6263 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
* 1551 5
+ 1179 6273
* 1036 798
+ 6275 5466
= 6274 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 5460 191
+ 6273 1
= 6285 446
imp 6286 89
imp 3878 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 5465 6292
imp 6293 89
imp 6284 6294
imp 6295 89
imp 6296 89
all 6297
= 1537 590
imp 6299 89
imp 501 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 322 6305
imp 6306 89
imp 2329 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
spec 2337 112 4264
spec 6312 2045 6313
* 1855 5
+ 1084 6315
* 1179 1036
+ 6317 3861
= 6316 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 3851 191
+ 6315 1
= 6327 446
imp 6328 89
imp 3488 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 3856 6334
imp 6335 89
imp 6326 6336
imp 6337 89
imp 6338 89
all 6339
spec 6312 2070 6313
* 3462 5
+ 1047 6342
* 1084 1179
+ 6344 3471
= 6343 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 3851 1632
* 1855 1076
+ 6354 1
= 6355 590
imp 6356 89
imp 3488 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 3856 6362
imp 6363 89
imp 6353 6364
imp 6365 89
= 1084 0
imp 3851 6367
* 1855 1047
+ 6369 1
= 6370 446
imp 6371 89
imp 3488 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 3856 6377
imp 6378 89
imp 6368 6379
imp 6380 89
imp 1027 191
imp 1112 1272
imp 6383 89
imp 6384 89
imp 1075 6385
imp 6386 89
imp 6387 89
imp 1037 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 1034 6402
imp 6403 89
imp 6382 6404
imp 6405 89
imp 6406 89
all 6407
= 3225 17
imp 6409 89
all 6410
imp 6411 89
imp 6412 191
= 25 765
imp 6414 89
all 6415
imp 6416 89
= 1177 1179
imp 3749 1275
imp 6419 89
imp 6420 89
imp 6418 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6417 6435
imp 6436 89
imp 6413 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
spec 3136 446 4264
spec 6442 127 6443
* 2014 5
+ 1076 6445
* 1047 1084
+ 6447 4049
= 6446 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
* 4168 5
+ 1038 6456
+ 17 4177
= 6457 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
* 765 1179
* 6466 798
* 798 1084
* 6468 1036
= 6469 1
* 1179 6264
* 1084 6275
= 6472 2242
= 1 1179
refl 1036
law 6475
subst 6474 1036 6264 4264 6476
refl 6471
law 6478
subst 6473 6264 1036 6477 6479
* 798 1179
* 765 6481
= 1 6472
= 6472 1
* 765 798
* 1179 6485
* 798 1036
* 1084 6487
= 6488 1
* 1179 798
* 765 6490
* 1084 1036
* 798 6492
* 798 1
= 6493 6494
* 1 1084
= 2242 6496
spec 66 1179 4264
spec 6497 798 6498
refl 6491
law 6500
subst 6495 6490 6481 6499 6501
* 6468 1
* 798 2242
= 6503 6504
* 3945 1
* 1036 59
= 6506 6507
all 6508
spec 86 765 4264
spec 6509 1179 6510
spec 6505 798 6511
* 1179 765
* 6513 798
* 1084 798
* 6515 1036
* 1 1036
= 6516 6517
spec 6497 765 6498
refl 6514
law 6520
subst 6518 6513 6466 6519 6521
= 1 6516
* 6515 1
* 1084 6494
= 6524 6525
* 6218 1
* 1047 59
= 6527 6528
all 6529
spec 86 1179 4264
spec 6530 765 6531
spec 6526 798 6532
subst 6523 6514 6486 6533 6521
subst 6489 6514 6467 6522 6534
subst 6489 6467 6491 6512 6535
subst 6489 6491 6482 6502 6536
= 3947 6517
spec 66 798 4264
spec 6538 765 6539
subst 6473 6264 6485 6540 6479
subst 6484 6486 6482 6537 6541
subst 6483 6471 6482 6542 6479
subst 6470 6491 6482 6502 6512
subst 6470 6482 6471 6543 6544
subst 6470 6471 6317 6480 6545
* 17 1179
+ 6547 6445
* 1036 1047
* 6549 1179
+ 6550 4049
= 6548 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
+ 6547 4049
= 6446 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
* 112 1084
+ 6567 4177
= 6457 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
+ 6567 6456
= 6576 6458
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 6465
imp 6575 6584
* 3798 5
+ 2045 6586
+ 112 5311
= 6587 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
+ 112 6586
+ 17 5311
= 6596 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
= 6587 6597
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6604 6611
imp 6595 6612
all 6613
* 1 798
* 3407 5
+ 127 6616
+ 112 5614
= 6617 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
+ 112 6616
+ 17 5614
= 6626 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
= 6617 6627
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6634 6641
imp 6625 6642
all 6643
all 6644
spec 3169 1855 4264
spec 6645 1084 6646
spec 6614 6615 6647
spec 6585 6467 6648
+ 1085 1
s 1855
* 6651 5
s 6652
= 6650 6653
imp 6654 89
all 6655
imp 6656 89
* 1 6653
+ 6658 1084
= 17 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6657 6664
imp 6665 89
v n34
* 5 6667
s 6668
+ 6669 1
= 6670 283
imp 6671 89
all 6672
imp 6673 89
+ 288 6668
= 127 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
imp 277 6682
imp 1317 6683
all 6684
all 6685
imp 6686 1583
imp 6687 89
imp 6688 89
imp 258 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
= 1606 5790
imp 6698 89
imp 1604 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 1600 6704
imp 6705 89
imp 1596 6706
imp 6707 89
= 1620 5551
imp 6709 89
imp 1604 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 1600 6715
imp 6716 89
imp 1618 6717
imp 6718 89
= 5790 0
imp 6720 1633
= 313 6025
imp 6722 89
all 6723
imp 6724 89
= 169 6025
imp 6726 89
all 6727
imp 6728 89
* 6025 1
+ 6730 17
= 6731 127
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6729 6736
imp 6737 89
imp 6725 6738
imp 6739 89
imp 6721 6740
imp 6741 89
imp 6720 1652
= 7 6025
imp 6744 89
all 6745
imp 6746 89
+ 6730 5
= 6748 112
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6747 6753
imp 6754 89
imp 6725 6755
imp 6756 89
imp 6743 6757
imp 6758 89
imp 6759 1762
imp 6760 89
imp 6761 89
imp 6742 6762
imp 6763 89
imp 6764 89
imp 6719 6765
imp 6766 89
imp 6767 89
imp 6708 6768
imp 6769 89
imp 6770 89
imp 6697 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 1809
imp 6789 89
imp 6790 89
imp 547 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 3488 6799
all 6800
imp 6801 89
imp 6666 6802
imp 6803 89
imp 6804 89
imp 258 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
+ 6651 1
= 6814 1551
imp 6815 89
all 6816
imp 6817 89
imp 6818 6367
+ 1551 1
= 6820 1855
imp 6821 89
all 6822
imp 6823 89
+ 2014 112
= 6825 4168
= 169 5248
imp 6827 89
all 6828
imp 6829 89
imp 6830 297
all 6831
all 6832
s 3997
* 6834 5
s 6835
= 1046 6836
imp 6837 89
all 6838
imp 6839 89
* 1 6836
+ 6841 446
= 17 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
imp 6849 89
imp 6833 6850
imp 6851 89
imp 6852 89
imp 258 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6065 297
all 6862
all 6863
s 3407
* 6865 5
s 6866
= 637 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 127
= 17 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
imp 6880 89
imp 6864 6881
imp 6882 89
imp 6883 89
imp 258 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
* 59 2045
= 6893 17
imp 6894 89
imp 1146 6895
imp 6896 89
imp 6897 89
imp 6892 6898
imp 6899 89
imp 6900 89
imp 6861 6901
imp 6902 89
imp 6903 89
imp 6826 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6824 6918
imp 6919 89
imp 6819 6920
imp 6921 89
imp 4780 1670
= 313 765
imp 6924 89
all 6925
imp 6926 89
= 7 798
imp 6928 89
all 6929
imp 6930 89
* 765 590
+ 6932 1
= 6933 1551
imp 6934 89
imp 6931 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6927 6940
imp 6941 89
imp 6923 6942
imp 6943 89
imp 4780 4615
+ 6252 1
= 6946 1855
imp 6947 89
imp 6931 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6927 6953
imp 6954 89
imp 6945 6955
imp 6956 89
imp 4048 3423
all 6958
all 6959
= 4363 6653
imp 6961 89
all 6962
imp 6963 89
+ 6658 1036
= 17 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6972 89
imp 6960 6973
imp 6974 89
imp 6975 89
imp 258 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 4176 4013
all 6985
all 6986
s 3462
* 6988 5
s 6989
= 4487 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 1179
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
imp 7003 89
imp 6987 7004
imp 7005 89
imp 7006 89
imp 258 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 4973 4780
= 313 798
imp 7017 89
all 7018
imp 7019 89
+ 6264 1
= 7021 3462
imp 7022 89
imp 3406 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7020 7028
imp 7029 89
imp 7016 7030
imp 7031 89
imp 4973 4615
* 798 597
+ 7034 1
= 7035 1855
imp 7036 89
imp 3406 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7020 7042
imp 7043 89
imp 7033 7044
imp 7045 89
+ 6988 1
= 7047 1855
imp 7048 89
all 7049
imp 7050 89
imp 7051 1632
+ 1855 1
= 7053 3462
imp 7054 89
all 7055
imp 7056 89
+ 4168 112
= 7058 3798
= 169 5551
imp 7060 89
all 7061
imp 7062 89
imp 7063 297
all 7064
all 7065
s 4135
* 7067 5
s 7068
= 1046 7069
imp 7070 89
all 7071
imp 7072 89
* 1 7069
+ 7074 446
= 17 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7073 7080
imp 7081 89
imp 7082 89
imp 7066 7083
imp 7084 89
imp 7085 89
imp 258 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
= 637 6836
imp 7095 89
all 7096
imp 7097 89
+ 6841 127
= 17 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 7106 89
imp 6833 7107
imp 7108 89
imp 7109 89
imp 258 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
* 59 2070
= 7119 17
imp 7120 89
imp 1146 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7126 89
imp 7094 7127
imp 7128 89
imp 7129 89
imp 7059 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7057 7144
imp 7145 89
imp 7052 7146
imp 7147 89
= 740 6990
imp 7149 89
all 7150
imp 7151 89
+ 6995 112
= 17 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7152 7158
imp 7159 89
v n35
* 5 7161
s 7162
+ 7163 1
= 7164 283
imp 7165 89
all 7166
imp 7167 89
+ 288 7162
= 127 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
imp 277 7176
imp 1317 7177
all 7178
all 7179
imp 7180 1583
imp 7181 89
imp 7182 89
imp 258 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
= 1606 6025
imp 7192 89
imp 1604 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 1600 7198
imp 7199 89
imp 1596 7200
imp 7201 89
= 1620 5790
imp 7203 89
imp 1604 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 1600 7209
imp 7210 89
imp 1618 7211
imp 7212 89
= 6025 0
imp 7214 1633
v n31
= 313 7216
imp 7217 89
all 7218
imp 7219 89
= 169 7216
imp 7221 89
all 7222
imp 7223 89
* 7216 1
+ 7225 17
= 7226 127
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7224 7231
imp 7232 89
imp 7220 7233
imp 7234 89
imp 7215 7235
imp 7236 89
imp 7214 1652
= 7 7216
imp 7239 89
all 7240
imp 7241 89
+ 7225 5
= 7243 112
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7242 7248
imp 7249 89
imp 7220 7250
imp 7251 89
imp 7238 7252
imp 7253 89
imp 7254 1762
imp 7255 89
imp 7256 89
imp 7237 7257
imp 7258 89
imp 7259 89
imp 7213 7260
imp 7261 89
imp 7262 89
imp 7202 7263
imp 7264 89
imp 7265 89
imp 7191 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 1809
imp 7284 89
imp 7285 89
imp 547 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 4066 7294
all 7295
imp 7296 89
imp 7160 7297
imp 7298 89
imp 7299 89
imp 258 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
+ 430 4177
= 6457 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7308 7316
imp 4304 7317
imp 7148 7318
imp 7046 7319
imp 7032 7320
imp 7015 7321
imp 5310 4151
all 7323
all 7324
s 2014
* 7326 5
s 7327
= 6650 7328
imp 7329 89
all 7330
imp 7331 89
* 1 7328
+ 7333 1084
= 17 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7332 7339
imp 7340 89
imp 7341 89
imp 7325 7342
imp 7343 89
imp 7344 89
imp 258 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
= 798 0
imp 7354 4973
= 313 1036
imp 7356 89
all 7357
imp 7358 89
= 7 1179
imp 7360 89
all 7361
imp 7362 89
+ 6275 1
= 7364 2014
imp 7365 89
imp 7363 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7359 7371
imp 7372 89
imp 7355 7373
imp 7374 89
imp 7354 4780
* 1036 765
+ 7377 1
= 7378 3462
imp 7379 89
imp 7363 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7359 7385
imp 7386 89
imp 7376 7387
imp 7388 89
+ 7326 1
= 7390 3462
imp 7391 89
all 7392
imp 7393 89
imp 7394 1908
+ 3462 1
= 7396 2014
imp 7397 89
all 7398
imp 7399 89
+ 3798 112
= 7401 3407
= 169 5790
imp 7403 89
all 7404
imp 7405 89
imp 7406 297
all 7407
all 7408
s 5248
* 7410 5
s 7411
= 1046 7412
imp 7413 89
all 7414
imp 7415 89
* 1 7412
+ 7417 446
= 17 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 7416 7423
imp 7424 89
imp 7425 89
imp 7409 7426
imp 7427 89
imp 7428 89
imp 258 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
= 637 7069
imp 7438 89
all 7439
imp 7440 89
+ 7074 127
= 17 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7441 7447
imp 7448 89
imp 7449 89
imp 7066 7450
imp 7451 89
imp 7452 89
imp 258 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
* 59 1551
= 7462 17
imp 7463 89
imp 1146 7464
imp 7465 89
imp 7466 89
imp 7461 7467
imp 7468 89
imp 7469 89
imp 7437 7470
imp 7471 89
imp 7472 89
imp 7402 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7400 7487
imp 7488 89
imp 7395 7489
imp 7490 89
imp 3286 1306
imp 3360 1378
imp 7493 89
imp 7494 89
imp 3325 7495
imp 7496 89
imp 7497 89
imp 3294 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 3292 7512
imp 7513 89
imp 7492 7514
imp 7515 89
= 740 7328
imp 7517 89
all 7518
imp 7519 89
+ 7333 112
= 17 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7520 7526
imp 7527 89
v n36
* 5 7529
s 7530
+ 7531 1
= 7532 283
imp 7533 89
all 7534
imp 7535 89
+ 288 7530
= 127 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 277 7544
imp 1317 7545
all 7546
all 7547
imp 7548 1583
imp 7549 89
imp 7550 89
imp 258 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
= 1606 7216
imp 7560 89
imp 1604 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 1600 7566
imp 7567 89
imp 1596 7568
imp 7569 89
= 1620 6025
imp 7571 89
imp 1604 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 1600 7577
imp 7578 89
imp 1618 7579
imp 7580 89
= 7216 0
imp 7582 1633
v n32
= 313 7584
imp 7585 89
all 7586
imp 7587 89
= 169 7584
imp 7589 89
all 7590
imp 7591 89
* 7584 1
+ 7593 17
= 7594 127
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
imp 7588 7601
imp 7602 89
imp 7583 7603
imp 7604 89
imp 7582 1652
= 7 7584
imp 7607 89
all 7608
imp 7609 89
+ 7593 5
= 7611 112
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7610 7616
imp 7617 89
imp 7588 7618
imp 7619 89
imp 7606 7620
imp 7621 89
imp 7622 1762
imp 7623 89
imp 7624 89
imp 7605 7625
imp 7626 89
imp 7627 89
imp 7581 7628
imp 7629 89
imp 7630 89
imp 7570 7631
imp 7632 89
imp 7633 89
imp 7559 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 1809
imp 7652 89
imp 7653 89
imp 547 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 4194 7662
all 7663
imp 7664 89
imp 7528 7665
imp 7666 89
imp 7667 89
imp 258 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
+ 430 5311
= 6587 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7676 7684
imp 7516 7685
imp 7491 7686
imp 7389 7687
imp 7375 7688
imp 7353 7689
all 7690
imp 5613 5264
all 7692
all 7693
+ 1048 1
s 4168
* 7696 5
s 7697
= 7695 7698
imp 7699 89
all 7700
imp 7701 89
* 1 7698
+ 7703 1047
= 17 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7702 7709
imp 7710 89
imp 7711 89
imp 7694 7712
imp 7713 89
imp 7714 89
imp 258 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
= 1036 0
imp 7724 7354
= 313 1179
imp 7726 89
all 7727
imp 7728 89
+ 6317 1
= 7730 4168
imp 7731 89
imp 2259 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7729 7737
imp 7738 89
imp 7725 7739
imp 7740 89
imp 7724 4973
+ 6490 1
= 7743 2014
imp 7744 89
imp 2259 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7729 7750
imp 7751 89
imp 7742 7752
imp 7753 89
+ 7696 1
= 7755 2014
imp 7756 89
all 7757
imp 7758 89
imp 7759 1467
+ 2014 1
= 7761 4168
imp 7762 89
all 7763
imp 7764 89
+ 3407 112
= 7766 3997
imp 6729 297
all 7768
all 7769
s 5551
* 7771 5
s 7772
= 1046 7773
imp 7774 89
all 7775
imp 7776 89
* 1 7773
+ 7778 446
= 17 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7777 7784
imp 7785 89
imp 7786 89
imp 7770 7787
imp 7788 89
imp 7789 89
imp 258 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
= 637 7412
imp 7799 89
all 7800
imp 7801 89
+ 7417 127
= 17 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7802 7808
imp 7809 89
imp 7810 89
imp 7409 7811
imp 7812 89
imp 7813 89
imp 258 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 3366
imp 7823 89
imp 7824 89
imp 7798 7825
imp 7826 89
imp 7827 89
imp 7767 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7765 7842
imp 7843 89
imp 7760 7844
imp 7845 89
= 740 7698
imp 7847 89
all 7848
imp 7849 89
+ 7703 112
= 17 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7850 7856
imp 7857 89
v n37
* 5 7859
s 7860
+ 7861 1
= 7862 283
imp 7863 89
all 7864
imp 7865 89
+ 288 7860
= 127 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7866 7872
imp 7873 89
imp 277 7874
imp 1317 7875
all 7876
all 7877
imp 7878 1583
imp 7879 89
imp 7880 89
imp 258 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
= 1606 7584
imp 7890 89
imp 1604 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 1600 7896
imp 7897 89
imp 1596 7898
imp 7899 89
= 1620 7216
imp 7901 89
imp 1604 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 1600 7907
imp 7908 89
imp 1618 7909
imp 7910 89
= 7584 0
imp 7912 1633
v n33
= 313 7914
imp 7915 89
all 7916
imp 7917 89
= 169 7914
imp 7919 89
all 7920
imp 7921 89
* 7914 1
+ 7923 17
= 7924 127
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7922 7929
imp 7930 89
imp 7918 7931
imp 7932 89
imp 7913 7933
imp 7934 89
imp 7912 1652
= 7 7914
imp 7937 89
all 7938
imp 7939 89
+ 7923 5
= 7941 112
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7940 7946
imp 7947 89
imp 7918 7948
imp 7949 89
imp 7936 7950
imp 7951 89
imp 7952 1762
imp 7953 89
imp 7954 89
imp 7935 7955
imp 7956 89
imp 7957 89
imp 7911 7958
imp 7959 89
imp 7960 89
imp 7900 7961
imp 7962 89
imp 7963 89
imp 7889 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 1809
imp 7982 89
imp 7983 89
imp 547 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 5328 7992
all 7993
imp 7994 89
imp 7858 7995
imp 7996 89
imp 7997 89
imp 258 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
+ 430 5614
= 6617 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8006 8014
imp 4458 8015
imp 7846 8016
imp 7754 8017
imp 7741 8018
imp 7723 8019
all 8020
all 8021
imp 5841 5567
all 8023
all 8024
+ 3333 1
s 3798
* 8027 5
s 8028
= 8026 8029
imp 8030 89
all 8031
imp 8032 89
* 1 8029
+ 8034 1076
= 17 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
imp 8042 89
imp 8025 8043
imp 8044 89
imp 8045 89
imp 258 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 2236 7724
+ 6344 1
= 8056 3798
imp 8057 89
imp 5247 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 2241 8063
imp 8064 89
imp 8055 8065
imp 8066 89
imp 2236 1595
* 1084 127
+ 8069 1
= 8070 4168
imp 8071 89
imp 5247 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 2241 8077
imp 8078 89
imp 8068 8079
imp 8080 89
+ 8027 1
= 8082 4168
imp 8083 89
all 8084
imp 8085 89
imp 8086 1467
+ 4168 1
= 8088 3798
imp 8089 89
all 8090
imp 8091 89
+ 3997 112
= 8093 4135
imp 7224 297
all 8095
all 8096
s 5790
* 8098 5
s 8099
= 1046 8100
imp 8101 89
all 8102
imp 8103 89
* 1 8100
+ 8105 446
= 17 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8104 8111
imp 8112 89
imp 8113 89
imp 8097 8114
imp 8115 89
imp 8116 89
imp 258 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
= 637 7773
imp 8126 89
all 8127
imp 8128 89
+ 7778 127
= 17 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8129 8135
imp 8136 89
imp 8137 89
imp 7770 8138
imp 8139 89
imp 8140 89
imp 258 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 3366
imp 8150 89
imp 8151 89
imp 8125 8152
imp 8153 89
imp 8154 89
imp 8094 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8092 8169
imp 8170 89
imp 8087 8171
imp 8172 89
= 4487 127
imp 8174 89
all 8175
imp 8176 89
imp 8177 1306
= 128 1179
imp 8179 89
all 8180
imp 8181 89
= 2743 1076
imp 4528 2798
imp 8184 89
imp 8185 89
imp 8183 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8182 8200
imp 8201 89
imp 8178 8202
imp 8203 89
= 740 8029
imp 8205 89
all 8206
imp 8207 89
+ 8034 112
= 17 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8208 8214
imp 8215 89
v n38
* 5 8217
s 8218
+ 8219 1
= 8220 283
imp 8221 89
all 8222
imp 8223 89
+ 288 8218
= 127 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8224 8230
imp 8231 89
imp 277 8232
imp 1317 8233
all 8234
all 8235
imp 8236 1583
imp 8237 89
imp 8238 89
imp 258 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
= 1606 7914
imp 8248 89
imp 1604 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 1600 8254
imp 8255 89
imp 1596 8256
imp 8257 89
= 1620 7584
imp 8259 89
imp 1604 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 1600 8265
imp 8266 89
imp 1618 8267
imp 8268 89
= 7914 0
imp 8270 1633
= 313 6667
imp 8272 89
all 8273
imp 8274 89
= 169 6667
imp 8276 89
all 8277
imp 8278 89
* 6667 1
+ 8280 17
= 8281 127
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8279 8286
imp 8287 89
imp 8275 8288
imp 8289 89
imp 8271 8290
imp 8291 89
imp 8270 1652
= 7 6667
imp 8294 89
all 8295
imp 8296 89
+ 8280 5
= 8298 112
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 8297 8303
imp 8304 89
imp 8275 8305
imp 8306 89
imp 8293 8307
imp 8308 89
imp 8309 1762
imp 8310 89
imp 8311 89
imp 8292 8312
imp 8313 89
imp 8314 89
imp 8269 8315
imp 8316 89
imp 8317 89
imp 8258 8318
imp 8319 89
imp 8320 89
imp 8247 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 1809
imp 8339 89
imp 8340 89
imp 547 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 5631 8349
all 8350
imp 8351 89
imp 8216 8352
imp 8353 89
imp 8354 89
imp 258 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
* 3997 5
+ 127 8364
+ 430 5842
= 8365 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8363 8373
imp 8204 8374
imp 8173 8375
imp 8081 8376
imp 8067 8377
imp 8054 8378
all 8379
all 8380
all 8381
imp 6065 5806
all 8383
all 8384
+ 3298 1
= 8386 6867
imp 8387 89
all 8388
imp 8389 89
+ 6872 1038
= 17 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8390 8396
imp 8397 89
imp 8398 89
imp 8385 8399
imp 8400 89
imp 8401 89
imp 258 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 6367 1028
= 313 1047
imp 8412 89
all 8413
imp 8414 89
* 1047 446
+ 8416 1
= 8417 3407
imp 8418 89
imp 1657 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8415 8424
imp 8425 89
imp 8411 8426
imp 8427 89
imp 6367 1595
* 1047 127
+ 8430 1
= 8431 3798
imp 8432 89
imp 1657 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8415 8438
imp 8439 89
imp 8429 8440
imp 8441 89
+ 6865 1
= 8443 3798
imp 8444 89
all 8445
imp 8446 89
imp 8447 1467
+ 3798 1
= 8449 3407
imp 8450 89
all 8451
imp 8452 89
+ 4135 112
= 8454 5248
imp 7592 297
all 8456
all 8457
s 6025
* 8459 5
s 8460
= 1046 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 446
= 17 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
imp 8474 89
imp 8458 8475
imp 8476 89
imp 8477 89
imp 258 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
= 637 8100
imp 8487 89
all 8488
imp 8489 89
+ 8105 127
= 17 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 8490 8496
imp 8497 89
imp 8498 89
imp 8097 8499
imp 8500 89
imp 8501 89
imp 258 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 3366
imp 8511 89
imp 8512 89
imp 8486 8513
imp 8514 89
imp 8515 89
imp 8455 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8453 8530
imp 8531 89
imp 8448 8532
imp 8533 89
= 740 6867
imp 8535 89
all 8536
imp 8537 89
+ 6872 112
= 17 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8538 8544
imp 8545 89
v n39
* 5 8547
s 8548
+ 8549 1
= 8550 283
imp 8551 89
all 8552
imp 8553 89
+ 288 8548
= 127 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8554 8560
imp 8561 89
imp 277 8562
imp 1317 8563
all 8564
all 8565
imp 8566 1583
imp 8567 89
imp 8568 89
imp 258 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
= 1606 6667
imp 8578 89
imp 1604 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 1600 8584
imp 8585 89
imp 1596 8586
imp 8587 89
= 1620 7914
imp 8589 89
imp 1604 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 1600 8595
imp 8596 89
imp 1618 8597
imp 8598 89
= 6667 0
imp 8600 1633
= 313 7161
imp 8602 89
all 8603
imp 8604 89
= 169 7161
imp 8606 89
all 8607
imp 8608 89
* 7161 1
+ 8610 17
= 8611 127
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8609 8616
imp 8617 89
imp 8605 8618
imp 8619 89
imp 8601 8620
imp 8621 89
imp 8600 1652
= 7 7161
imp 8624 89
all 8625
imp 8626 89
+ 8610 5
= 8628 112
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8627 8633
imp 8634 89
imp 8605 8635
imp 8636 89
imp 8623 8637
imp 8638 89
imp 8639 1762
imp 8640 89
imp 8641 89
imp 8622 8642
imp 8643 89
imp 8644 89
imp 8599 8645
imp 8646 89
imp 8647 89
imp 8588 8648
imp 8649 89
imp 8650 89
imp 8577 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 1809
imp 8669 89
imp 8670 89
imp 547 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 5859 8679
all 8680
imp 8681 89
imp 8546 8682
imp 8683 89
imp 8684 89
imp 258 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
* 4135 5
+ 127 8694
+ 430 6066
= 8695 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8693 8703
imp 2819 8704
imp 8534 8705
imp 8442 8706
imp 8428 8707
imp 8410 8708
all 8709
all 8710
all 8711
all 8712
imp 6830 6041
all 8714
all 8715
= 3225 6836
imp 8717 89
all 8718
imp 8719 89
+ 6841 765
= 17 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8720 8726
imp 8727 89
imp 8728 89
imp 8716 8729
imp 8730 89
imp 8731 89
imp 258 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
= 3256 3997
imp 8741 89
imp 2013 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 3254 8747
imp 8748 89
imp 3250 8749
imp 8750 89
= 3270 3407
imp 8752 89
imp 2013 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 3254 8758
imp 8759 89
imp 3268 8760
imp 8761 89
+ 6834 1
= 8763 3407
imp 8764 89
all 8765
imp 8766 89
imp 8767 1467
+ 3407 1
= 8769 3997
imp 8770 89
all 8771
imp 8772 89
+ 5248 112
= 8774 5551
imp 7922 297
all 8776
all 8777
s 7216
* 8779 5
s 8780
= 1046 8781
imp 8782 89
all 8783
imp 8784 89
* 1 8781
+ 8786 446
= 17 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8785 8792
imp 8793 89
imp 8794 89
imp 8778 8795
imp 8796 89
imp 8797 89
imp 258 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
= 637 8461
imp 8807 89
all 8808
imp 8809 89
+ 8466 127
= 17 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 8810 8816
imp 8817 89
imp 8818 89
imp 8458 8819
imp 8820 89
imp 8821 89
imp 258 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 3366
imp 8831 89
imp 8832 89
imp 8806 8833
imp 8834 89
imp 8835 89
imp 8775 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8773 8850
imp 8851 89
imp 8768 8852
imp 8853 89
= 740 6836
imp 8855 89
all 8856
imp 8857 89
+ 6841 112
= 17 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8858 8864
imp 8865 89
v n40
* 5 8867
s 8868
+ 8869 1
= 8870 283
imp 8871 89
all 8872
imp 8873 89
+ 288 8868
= 127 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8874 8880
imp 8881 89
imp 277 8882
imp 1317 8883
all 8884
all 8885
imp 8886 1583
imp 8887 89
imp 8888 89
imp 258 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
= 1606 7161
imp 8898 89
imp 1604 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 1600 8904
imp 8905 89
imp 1596 8906
imp 8907 89
= 1620 6667
imp 8909 89
imp 1604 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 1600 8915
imp 8916 89
imp 1618 8917
imp 8918 89
= 7161 0
imp 8920 1633
= 313 7529
imp 8922 89
all 8923
imp 8924 89
= 169 7529
imp 8926 89
all 8927
imp 8928 89
* 7529 1
+ 8930 17
= 8931 127
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8929 8936
imp 8937 89
imp 8925 8938
imp 8939 89
imp 8921 8940
imp 8941 89
imp 8920 1652
= 7 7529
imp 8944 89
all 8945
imp 8946 89
+ 8930 5
= 8948 112
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8947 8953
imp 8954 89
imp 8925 8955
imp 8956 89
imp 8943 8957
imp 8958 89
imp 8959 1762
imp 8960 89
imp 8961 89
imp 8942 8962
imp 8963 89
imp 8964 89
imp 8919 8965
imp 8966 89
imp 8967 89
imp 8908 8968
imp 8969 89
imp 8970 89
imp 8897 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 1809
imp 8989 89
imp 8990 89
imp 547 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 6083 8999
all 9000
imp 9001 89
imp 8866 9002
imp 9003 89
imp 9004 89
imp 258 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
* 5248 5
+ 127 9014
* 5248 1
+ 430 9016
= 9015 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9013 9024
imp 2819 9025
imp 8854 9026
imp 8762 9027
imp 8751 9028
imp 8740 9029
all 9030
all 9031
all 9032
all 9033
all 9034
spec 9035 597 4264
spec 8713 590 9036
spec 8382 446 9037
spec 8022 1084 9038
spec 7691 1 9039
spec 7322 798 9040
mp 6984 9041 4264
mp 6957 9042 4264
mp 6944 9043 4264
mp 6922 9044 4264
mp 6406 9045 4264
mp 6813 9046 4264
mp 6566 6649 9047
+ 17 6445
+ 6549 4049
= 9049 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
+ 112 6456
* 1179 1076
+ 9059 4177
= 9058 9060
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
+ 430 6456
* 9059 17
+ 9069 4177
= 9068 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9067 9077
+ 127 6586
= 9079 6588
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
+ 146 6586
= 9087 7677
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9086 9094
all 9095
+ 146 6616
= 9097 8007
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 6625 9104
all 9105
all 9106
spec 3183 1855 4264
spec 9107 1 9108
spec 9096 6466 9109
spec 9078 798 9110
= 8386 1076
imp 9112 89
all 9113
imp 9114 89
imp 9115 2236
+ 1076 1
= 9117 1038
imp 9118 89
all 9119
imp 9120 89
+ 2070 112
= 9122 1551
imp 5310 297
all 9124
all 9125
= 1046 7328
imp 9127 89
all 9128
imp 9129 89
+ 7333 446
= 17 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
imp 9138 89
imp 9126 9139
imp 9140 89
imp 9141 89
imp 258 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 4176 297
all 9151
all 9152
= 637 6990
imp 9154 89
all 9155
imp 9156 89
+ 6995 127
= 17 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9157 9163
imp 9164 89
imp 9165 89
imp 9153 9166
imp 9167 89
imp 9168 89
imp 258 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
* 59 1038
= 9178 17
imp 9179 89
imp 1146 9180
imp 9181 89
imp 9182 89
imp 9177 9183
imp 9184 89
imp 9185 89
imp 9150 9186
imp 9187 89
imp 9188 89
imp 9123 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9121 9203
imp 9204 89
imp 9116 9205
imp 9206 89
imp 2737 4973
* 59 1084
= 9209 17
imp 9210 89
imp 1146 9211
imp 9212 89
imp 9213 89
imp 2795 9214
imp 9215 89
imp 9216 89
imp 2771 9217
imp 9218 89
imp 9219 89
imp 2744 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 2742 9234
imp 9235 89
imp 9208 9236
imp 9237 89
* 3462 1038
+ 9239 446
s 9240
+ 9241 1
* 3462 1076
+ 9243 127
= 9242 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 191
+ 9244 1
= 9250 9240
imp 9251 89
all 9252
imp 9253 89
* 3798 2070
+ 9255 597
+ 9256 112
* 3798 1551
+ 9258 765
= 9257 9259
* 5551 3798
+ 9261 1047
= 169 9262
imp 9263 89
all 9264
imp 9265 89
imp 9266 297
all 9267
all 9268
* 4135 2014
+ 9270 1179
s 9271
* 9272 5
s 9273
= 1046 9274
imp 9275 89
all 9276
imp 9277 89
* 1 9274
+ 9279 446
= 17 9280
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 9278 9285
imp 9286 89
imp 9287 89
imp 9269 9288
imp 9289 89
imp 9290 89
imp 258 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
* 5551 4168
+ 9300 1084
= 169 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 297
all 9306
all 9307
* 4135 3462
+ 9309 1036
s 9310
* 9311 5
s 9312
= 637 9313
imp 9314 89
all 9315
imp 9316 89
* 1 9313
+ 9318 127
= 17 9319
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9317 9324
imp 9325 89
imp 9326 89
imp 9308 9327
imp 9328 89
imp 9329 89
imp 258 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 1272
imp 9339 89
imp 9340 89
imp 9299 9341
imp 9342 89
imp 9343 89
imp 9260 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9254 9358
imp 9359 89
imp 9249 9360
imp 9361 89
= 637 3462
imp 9363 89
all 9364
imp 9365 89
= 1046 3462
imp 9367 89
all 9368
imp 9369 89
+ 848 1
= 9371 2014
imp 9372 89
all 9373
imp 9374 89
= 1046 2014
imp 9376 89
all 9377
imp 9378 89
* 2014 2045
+ 9380 590
s 9381
+ 9382 1
* 2014 1038
+ 9384 446
= 9383 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 1306
+ 9385 1
= 9391 9381
imp 9392 89
all 9393
imp 9394 89
* 3407 1551
+ 9396 765
+ 9397 112
* 3407 1855
+ 9399 798
= 9398 9400
* 5790 3407
+ 9402 1076
= 169 9403
imp 9404 89
all 9405
imp 9406 89
imp 9407 297
all 9408
all 9409
* 5248 4168
+ 9411 1084
s 9412
* 9413 5
s 9414
= 1046 9415
imp 9416 89
all 9417
imp 9418 89
* 1 9415
+ 9420 446
= 17 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9419 9426
imp 9427 89
imp 9428 89
imp 9410 9429
imp 9430 89
imp 9431 89
imp 258 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
* 5790 3798
+ 9441 1047
= 169 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 297
all 9447
all 9448
* 5248 2014
+ 9450 1179
s 9451
* 9452 5
s 9453
= 637 9454
imp 9455 89
all 9456
imp 9457 89
* 1 9454
+ 9459 127
= 17 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9458 9465
imp 9466 89
imp 9467 89
imp 9449 9468
imp 9469 89
imp 9470 89
imp 258 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 1378
imp 9480 89
imp 9481 89
imp 9440 9482
imp 9483 89
imp 9484 89
imp 9401 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9395 9499
imp 9500 89
imp 9390 9501
imp 9502 89
= 9371 446
imp 9504 89
all 9505
imp 9506 89
imp 9507 7354
= 4828 590
imp 9509 89
all 9510
imp 9511 89
= 4833 798
= 1046 1087
imp 9514 89
all 9515
imp 9516 89
+ 1092 446
= 17 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9517 9523
imp 9524 89
imp 9525 89
imp 1083 9526
imp 9527 89
imp 9528 89
imp 258 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
* 59 1047
= 9538 17
imp 9539 89
imp 1146 9540
imp 9541 89
imp 9542 89
imp 4858 9543
imp 9544 89
imp 9545 89
imp 9537 9546
imp 9547 89
imp 9548 89
imp 9513 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9512 9563
imp 9564 89
imp 9508 9565
imp 9566 89
+ 4383 1
= 9568 1038
imp 9569 89
all 9570
imp 9571 89
imp 9572 191
+ 1038 1
= 9574 2045
imp 9575 89
all 9576
imp 9577 89
+ 1551 112
= 9579 1855
imp 5613 297
all 9581
all 9582
= 1046 7698
imp 9584 89
all 9585
imp 9586 89
+ 7703 446
= 17 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9587 9593
imp 9594 89
imp 9595 89
imp 9583 9596
imp 9597 89
imp 9598 89
imp 258 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
= 637 7328
imp 9608 89
all 9609
imp 9610 89
+ 7333 127
= 17 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9611 9617
imp 9618 89
imp 9619 89
imp 9126 9620
imp 9621 89
imp 9622 89
imp 258 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 1272
imp 9632 89
imp 9633 89
imp 9607 9634
imp 9635 89
imp 9636 89
imp 9580 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9578 9651
imp 9652 89
imp 9573 9653
imp 9654 89
* 1179 17
+ 9656 4177
= 9058 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9655 9664
imp 9567 9665
imp 9503 9666
imp 9379 9667
imp 9375 9668
= 1023 4168
imp 9670 89
all 9671
imp 9672 89
= 9371 4168
imp 9674 89
all 9675
imp 9676 89
* 4168 2070
+ 9678 597
s 9679
+ 9680 1
* 4168 2045
+ 9682 590
= 9681 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 1467
+ 9683 1
= 9689 9679
imp 9690 89
all 9691
imp 9692 89
* 3997 1855
+ 9694 798
+ 9695 112
* 3997 3462
+ 9697 1036
= 9696 9698
* 6025 3997
+ 9700 1038
= 169 9701
imp 9702 89
all 9703
imp 9704 89
imp 9705 297
all 9706
all 9707
s 9262
* 9709 5
s 9710
= 1046 9711
imp 9712 89
all 9713
imp 9714 89
* 1 9711
+ 9716 446
= 17 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 9715 9722
imp 9723 89
imp 9724 89
imp 9708 9725
imp 9726 89
imp 9727 89
imp 258 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
* 6025 3407
+ 9737 1076
= 169 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 297
all 9743
all 9744
s 9301
* 9746 5
s 9747
= 637 9748
imp 9749 89
all 9750
imp 9751 89
* 1 9748
+ 9753 127
= 17 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9752 9759
imp 9760 89
imp 9761 89
imp 9745 9762
imp 9763 89
imp 9764 89
imp 258 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 3366
imp 9774 89
imp 9775 89
imp 9736 9776
imp 9777 89
imp 9778 89
imp 9699 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9693 9793
imp 9794 89
imp 9688 9795
imp 9796 89
imp 1027 1306
imp 1112 1378
imp 9799 89
imp 9800 89
imp 1075 9801
imp 9802 89
imp 9803 89
imp 1037 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 1034 9818
imp 9819 89
imp 9798 9820
imp 9821 89
+ 4501 1
= 9823 2045
imp 9824 89
all 9825
imp 9826 89
imp 9827 191
+ 2045 1
= 9829 2070
imp 9830 89
all 9831
imp 9832 89
+ 1855 112
= 9834 3462
imp 5841 297
all 9836
all 9837
= 1046 8029
imp 9839 89
all 9840
imp 9841 89
+ 8034 446
= 17 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9842 9848
imp 9849 89
imp 9850 89
imp 9838 9851
imp 9852 89
imp 9853 89
imp 258 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
= 637 7698
imp 9863 89
all 9864
imp 9865 89
+ 7703 127
= 17 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9866 9872
imp 9873 89
imp 9874 89
imp 9583 9875
imp 9876 89
imp 9877 89
imp 258 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 1272
imp 9887 89
imp 9888 89
imp 9862 9889
imp 9890 89
imp 9891 89
imp 9835 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9833 9906
imp 9907 89
imp 9828 9908
imp 9909 89
= 9079 7677
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9910 9917
imp 9822 9918
imp 9797 9919
imp 9677 9920
imp 9673 9921
all 9922
= 3225 3798
imp 9924 89
all 9925
imp 9926 89
= 1023 3798
imp 9928 89
all 9929
imp 9930 89
s 9259
+ 9932 1
= 9933 9256
imp 9934 89
all 9935
imp 9936 89
imp 9937 1467
+ 9256 1
= 9939 9259
imp 9940 89
all 9941
imp 9942 89
+ 9310 112
= 9944 9271
* 7216 4135
+ 9946 2045
= 169 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 297
all 9952
all 9953
s 9403
* 9955 5
s 9956
= 1046 9957
imp 9958 89
all 9959
imp 9960 89
* 1 9957
+ 9962 446
= 17 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9961 9968
imp 9969 89
imp 9970 89
imp 9954 9971
imp 9972 89
imp 9973 89
imp 258 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
* 7216 3997
+ 9983 1038
= 169 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 297
all 9989
all 9990
s 9442
* 9992 5
s 9993
= 637 9994
imp 9995 89
all 9996
imp 9997 89
* 1 9994
+ 9999 127
= 17 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9998 10005
imp 10006 89
imp 10007 89
imp 9991 10008
imp 10009 89
imp 10010 89
imp 258 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 3366
imp 10020 89
imp 10021 89
imp 9982 10022
imp 10023 89
imp 10024 89
imp 9945 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 9943 10039
imp 10040 89
imp 9938 10041
imp 10042 89
s 1551
+ 10044 1
= 10045 2070
imp 10046 89
all 10047
imp 10048 89
imp 10049 191
+ 2070 1
= 10051 1551
imp 10052 89
all 10053
imp 10054 89
+ 3462 112
= 10056 2014
= 1046 6867
imp 10058 89
all 10059
imp 10060 89
+ 6872 446
= 17 10062
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10061 10067
imp 10068 89
imp 10069 89
imp 6864 10070
imp 10071 89
imp 10072 89
imp 258 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
= 637 8029
imp 10082 89
all 10083
imp 10084 89
+ 8034 127
= 17 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10085 10091
imp 10092 89
imp 10093 89
imp 9838 10094
imp 10095 89
imp 10096 89
imp 258 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 1272
imp 10106 89
imp 10107 89
imp 10081 10108
imp 10109 89
imp 10110 89
imp 10057 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10055 10125
imp 10126 89
imp 10050 10127
imp 10128 89
imp 10129 8014
imp 4304 10130
imp 10043 10131
imp 9931 10132
imp 9927 10133
all 10134
all 10135
= 3282 3407
imp 10137 89
all 10138
imp 10139 89
= 637 3407
imp 10141 89
all 10142
imp 10143 89
s 9400
+ 10145 1
+ 9396 127
= 10146 10147
imp 10148 89
all 10149
imp 10150 89
imp 10151 1467
+ 10147 1
= 10153 9400
imp 10154 89
all 10155
imp 10156 89
+ 9450 597
+ 10158 112
= 10159 9412
* 7584 5248
+ 10161 2070
= 169 10162
imp 10163 89
all 10164
imp 10165 89
imp 10166 297
all 10167
all 10168
s 9701
* 10170 5
s 10171
= 1046 10172
imp 10173 89
all 10174
imp 10175 89
* 1 10172
+ 10177 446
= 17 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10176 10183
imp 10184 89
imp 10185 89
imp 10169 10186
imp 10187 89
imp 10188 89
imp 258 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
* 7584 4135
+ 10198 1084
= 169 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 297
all 10204
all 10205
+ 9737 1036
s 10207
* 10208 5
s 10209
= 637 10210
imp 10211 89
all 10212
imp 10213 89
* 1 10210
+ 10215 127
= 17 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10214 10221
imp 10222 89
imp 10223 89
imp 10206 10224
imp 10225 89
imp 10226 89
imp 258 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 3366
imp 10236 89
imp 10237 89
imp 10197 10238
imp 10239 89
imp 10240 89
imp 10160 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10157 10255
imp 10256 89
imp 10152 10257
imp 10258 89
= 3282 127
imp 10260 89
all 10261
imp 10262 89
imp 10263 1306
= 128 798
imp 10265 89
all 10266
imp 10267 89
= 2743 1084
imp 3325 2798
imp 10270 89
imp 10271 89
imp 10269 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10268 10286
imp 10287 89
imp 10264 10288
imp 10289 89
imp 6818 191
imp 6892 1272
imp 10292 89
imp 10293 89
imp 6861 10294
imp 10295 89
imp 10296 89
imp 6826 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 6824 10311
imp 10312 89
imp 10291 10313
imp 10314 89
imp 10315 8373
imp 10290 10316
imp 10259 10317
imp 10144 10318
imp 10140 10319
all 10320
all 10321
all 10322
= 4363 3997
imp 10324 89
all 10325
imp 10326 89
= 637 3997
imp 10328 89
all 10329
imp 10330 89
s 9698
+ 10332 1
* 3997 446
+ 10334 127
= 10333 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 1467
+ 10335 1
= 10341 9698
imp 10342 89
all 10343
imp 10344 89
* 5551 765
+ 10346 597
+ 10347 112
= 10348 9262
* 7914 5551
+ 10350 1551
= 169 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 297
all 10356
all 10357
s 9947
* 10359 5
s 10360
= 1046 10361
imp 10362 89
all 10363
imp 10364 89
* 1 10361
+ 10366 446
= 17 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10365 10372
imp 10373 89
imp 10374 89
imp 10358 10375
imp 10376 89
imp 10377 89
imp 258 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
* 7914 1047
+ 10387 1084
= 169 10388
imp 10389 89
all 10390
imp 10391 89
imp 10392 297
all 10393
all 10394
* 7216 1179
+ 10396 1036
s 10397
* 10398 5
s 10399
= 637 10400
imp 10401 89
all 10402
imp 10403 89
* 1 10400
+ 10405 127
= 17 10406
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 10404 10411
imp 10412 89
imp 10413 89
imp 10395 10414
imp 10415 89
imp 10416 89
imp 258 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 3366
imp 10426 89
imp 10427 89
imp 10386 10428
imp 10429 89
imp 10430 89
imp 10349 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10345 10445
imp 10446 89
imp 10340 10447
imp 10448 89
= 4363 127
imp 10450 89
all 10451
imp 10452 89
imp 10453 1306
= 128 1036
imp 10455 89
all 10456
imp 10457 89
= 2743 1047
imp 4410 2798
imp 10460 89
imp 10461 89
imp 10459 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10458 10476
imp 10477 89
imp 10454 10478
imp 10479 89
= 7047 446
imp 10481 89
all 10482
imp 10483 89
imp 10484 191
= 4828 3462
imp 10486 89
all 10487
imp 10488 89
= 4833 3798
imp 4858 1272
imp 10491 89
imp 10492 89
imp 7094 10493
imp 10494 89
imp 10495 89
imp 10490 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10489 10510
imp 10511 89
imp 10485 10512
imp 10513 89
imp 10514 8703
imp 10480 10515
imp 10449 10516
imp 10331 10517
imp 10327 10518
all 10519
all 10520
all 10521
all 10522
= 9371 4135
imp 10524 89
all 10525
imp 10526 89
= 637 4135
imp 10528 89
all 10529
imp 10530 89
+ 9270 590
s 10532
+ 10533 1
* 4135 446
+ 10535 127
= 10534 10536
imp 10537 89
all 10538
imp 10539 89
imp 10540 1467
+ 10536 1
= 10542 10532
imp 10543 89
all 10544
imp 10545 89
* 5790 765
+ 10547 597
+ 10548 112
+ 9402 798
= 10549 10550
* 6667 5790
+ 10552 1076
= 169 10553
imp 10554 89
all 10555
imp 10556 89
imp 10557 297
all 10558
all 10559
+ 10161 1084
s 10561
* 10562 5
s 10563
= 1046 10564
imp 10565 89
all 10566
imp 10567 89
* 1 10564
+ 10569 446
= 17 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10568 10575
imp 10576 89
imp 10577 89
imp 10560 10578
imp 10579 89
imp 10580 89
imp 258 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
* 6667 1047
+ 10590 1084
= 169 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 297
all 10596
all 10597
* 7584 1179
+ 10599 1036
s 10600
* 10601 5
s 10602
= 637 10603
imp 10604 89
all 10605
imp 10606 89
* 1 10603
+ 10608 127
= 17 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 10607 10614
imp 10615 89
imp 10616 89
imp 10598 10617
imp 10618 89
imp 10619 89
imp 258 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 3366
imp 10629 89
imp 10630 89
imp 10589 10631
imp 10632 89
imp 10633 89
imp 10551 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10546 10648
imp 10649 89
imp 10541 10650
imp 10651 89
= 9371 127
imp 10653 89
all 10654
imp 10655 89
imp 10656 1306
= 128 590
imp 10658 89
all 10659
imp 10660 89
= 2743 798
imp 9537 2798
imp 10663 89
imp 10664 89
imp 10662 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10661 10679
imp 10680 89
imp 10657 10681
imp 10682 89
= 7390 446
imp 10684 89
all 10685
imp 10686 89
imp 10687 191
= 4828 2014
imp 10689 89
all 10690
imp 10691 89
= 4833 3407
imp 7437 10493
imp 10694 89
imp 10695 89
imp 10693 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10692 10710
imp 10711 89
imp 10688 10712
imp 10713 89
imp 10714 9024
imp 10683 10715
imp 10652 10716
imp 10531 10717
imp 10527 10718
all 10719
all 10720
all 10721
all 10722
all 10723
= 9371 5248
imp 10725 89
all 10726
imp 10727 89
= 637 5248
imp 10729 89
all 10730
imp 10731 89
* 5248 597
+ 10733 590
s 10734
+ 10735 1
* 5248 446
+ 10737 127
= 10736 10738
imp 10739 89
all 10740
imp 10741 89
imp 10742 1467
+ 10738 1
= 10744 10734
imp 10745 89
all 10746
imp 10747 89
* 6025 765
+ 10749 597
+ 10750 112
* 6025 1036
+ 10752 798
= 10751 10753
* 7161 1038
+ 10755 1076
= 169 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 297
all 10761
all 10762
s 10388
* 10764 5
s 10765
= 1046 10766
imp 10767 89
all 10768
imp 10769 89
* 1 10766
+ 10771 446
= 17 10772
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 10770 10777
imp 10778 89
imp 10779 89
imp 10763 10780
imp 10781 89
imp 10782 89
imp 258 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
* 7161 1047
+ 10792 1084
= 169 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 297
all 10798
all 10799
* 7914 1179
+ 10801 1036
s 10802
* 10803 5
s 10804
= 637 10805
imp 10806 89
all 10807
imp 10808 89
* 1 10805
+ 10810 127
= 17 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 10809 10816
imp 10817 89
imp 10818 89
imp 10800 10819
imp 10820 89
imp 10821 89
imp 258 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 3366
imp 10831 89
imp 10832 89
imp 10791 10833
imp 10834 89
imp 10835 89
imp 10754 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10748 10850
imp 10851 89
imp 10743 10852
imp 10853 89
= 1023 446
imp 10855 89
all 10856
imp 10857 89
imp 10858 191
= 4828 597
imp 10860 89
all 10861
imp 10862 89
= 4833 1036
imp 1075 10493
imp 10865 89
imp 10866 89
imp 10864 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10863 10881
imp 10882 89
imp 10859 10883
imp 10884 89
* 5551 5
+ 127 10886
* 5551 1
+ 430 10888
= 10887 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10885 10896
imp 10683 10897
imp 10854 10898
imp 10732 10899
imp 10728 10900
all 10901
all 10902
all 10903
all 10904
all 10905
all 10906
= 243 3462
imp 10908 89
all 10909
imp 10910 89
= 59 2014
imp 10912 89
all 10913
imp 10914 89
= 1 3462
imp 2592 10916
imp 10915 10917
all 10918
imp 10919 89
imp 10911 10920
imp 10921 89
= 9371 765
imp 10923 89
all 10924
imp 10925 89
= 637 765
imp 10927 89
all 10928
imp 10929 89
+ 6252 590
s 10931
+ 10932 1
* 765 446
+ 10934 127
= 10933 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 1467
+ 10935 1
= 10941 10931
imp 10942 89
all 10943
imp 10944 89
+ 6513 597
+ 10946 112
+ 6317 798
= 10947 10948
* 2045 1038
+ 10950 1076
= 169 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 297
all 10956
all 10957
* 1076 1047
+ 10959 1084
s 10960
* 10961 5
s 10962
= 1046 10963
imp 10964 89
all 10965
imp 10966 89
* 1 10963
+ 10968 446
= 17 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10967 10974
imp 10975 89
imp 10976 89
imp 10958 10977
imp 10978 89
imp 10979 89
imp 258 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
* 2045 1047
+ 10989 1084
= 169 10990
imp 10991 89
all 10992
imp 10993 89
imp 10994 297
all 10995
all 10996
* 1076 1179
+ 10998 1036
s 10999
* 11000 5
s 11001
= 637 11002
imp 11003 89
all 11004
imp 11005 89
* 1 11002
+ 11007 127
= 17 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11006 11013
imp 11014 89
imp 11015 89
imp 10997 11016
imp 11017 89
imp 11018 89
imp 258 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 3366
imp 11028 89
imp 11029 89
imp 10988 11030
imp 11031 89
imp 11032 89
imp 10949 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 10945 11047
imp 11048 89
imp 10940 11049
imp 11050 89
* 798 5
+ 127 11052
+ 430 6494
= 11053 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 10885 11061
imp 10683 11062
imp 11051 11063
imp 10930 11064
imp 10926 11065
all 11066
all 11067
all 11068
all 11069
all 11070
all 11071
all 11072
imp 2599 11073
all 11074
imp 11075 89
imp 791 11076
mp 11075 4264 4264
intro 11078
intro 11079
mp 11077 4264 11080
intro 11081
dne 11082
spec 11074 1855 11083
mp 10922 11084 4264
spec 10907 1076 11085
spec 10724 127 11086
spec 10523 1047 11087
spec 10323 112 11088
spec 10136 1 11089
spec 9923 765 11090
spec 9669 1179 11091
+ 6354 127
= 11093 590
imp 11094 89
imp 9370 11095
= 127 590
imp 3460 11097
+ 3471 446
= 11099 597
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 9370 11104
imp 11105 89
imp 3466 11106
imp 11107 89
imp 11098 11108
imp 11109 89
imp 3460 1908
+ 9239 1
= 11112 597
imp 11113 89
imp 4066 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 3466 11119
imp 11120 89
imp 11111 11121
imp 11122 89
= 1038 0
imp 4039 11124
+ 9380 1
= 11126 765
imp 11127 89
imp 4194 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 4044 11133
imp 11134 89
imp 11125 11135
imp 11136 89
= 1 597
imp 4039 11138
= 4067 765
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 4066 11144
imp 11145 89
imp 4044 11146
imp 11147 89
imp 11139 11148
imp 11149 89
imp 11150 11116
imp 11137 11151
imp 4044 11152
imp 4166 1306
* 4168 17
+ 11155 1
= 11156 798
imp 11157 89
imp 5328 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 4172 11163
imp 11164 89
imp 11154 11165
imp 11166 89
= 1 765
imp 4166 11168
= 4195 798
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 4194 11174
imp 11175 89
imp 4172 11176
imp 11177 89
imp 11169 11178
imp 11179 89
+ 6445 1
= 11181 765
imp 11182 89
imp 4194 11183
imp 11184 89
imp 11180 11185
imp 11167 11186
imp 4172 11187
all 11188
= 1 798
imp 1467 11190
= 3187 1036
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 501 11196
imp 11197 89
imp 571 11198
imp 11199 89
imp 11191 11200
imp 11201 89
imp 11202 4801
imp 4720 11203
imp 571 11204
all 11205
all 11206
spec 3204 590 4264
spec 11207 1855 11208
spec 11189 1076 11209
spec 11153 127 11210
spec 2600 1855 4264
mp 10922 11212 4264
mp 3466 11211 11213
mp 11123 11214 4264
mp 11110 11215 4264
mp 9370 4264 4264
intro 11217
intro 11218
mp 11096 11216 11219
intro 11220
dne 11221
mp 9370 11092 11222
+ 6369 112
= 11224 446
imp 11225 89
imp 9366 11226
= 112 446
imp 3460 11228
+ 3471 127
= 11230 590
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 9366 11235
imp 11236 89
imp 3466 11237
imp 11238 89
imp 11229 11239
imp 11240 89
imp 3460 1632
+ 9243 1
= 11243 590
imp 11244 89
imp 4066 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 3466 11250
imp 11251 89
imp 11242 11252
imp 11253 89
imp 4039 1908
+ 9384 1
= 11256 597
imp 11257 89
imp 4194 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 4044 11263
imp 11264 89
imp 11255 11265
imp 11266 89
= 1 590
imp 4039 11268
= 4067 597
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 4066 11274
imp 11275 89
imp 4044 11276
imp 11277 89
imp 11269 11278
imp 11279 89
imp 11280 11247
imp 11267 11281
imp 4044 11282
= 11156 765
imp 11284 89
imp 5328 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 4172 11290
imp 11291 89
imp 11154 11292
imp 11293 89
imp 4166 11138
= 4195 765
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 4194 11300
imp 11301 89
imp 4172 11302
imp 11303 89
imp 11295 11304
imp 11305 89
= 11181 597
imp 11307 89
imp 4194 11308
imp 11309 89
imp 11306 11310
imp 11294 11311
imp 4172 11312
all 11313
= 1473 798
imp 11315 89
imp 1472 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 571 11321
imp 11322 89
imp 1468 11323
imp 11324 89
imp 1467 11168
= 3187 798
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 501 11331
imp 11332 89
imp 571 11333
imp 11334 89
imp 11326 11335
imp 11336 89
= 1537 765
imp 11338 89
imp 501 11339
imp 11340 89
imp 11337 11341
imp 11325 11342
imp 571 11343
all 11344
all 11345
spec 3204 446 4264
spec 11346 1855 11347
spec 11314 1047 11348
spec 11283 112 11349
mp 3466 11350 11213
mp 11254 11351 4264
mp 11241 11352 4264
mp 9366 4264 4264
intro 11354
intro 11355
mp 11227 11353 11356
intro 11357
dne 11358
mp 9366 11223 11359
= 9383 5
imp 11361 89
all 11362
imp 11363 89
imp 11364 1306
= 8 9381
imp 11366 89
all 11367
imp 11368 89
= 1672 9400
imp 1731 1378
imp 11371 89
imp 11372 89
imp 9440 11373
imp 11374 89
imp 11375 89
imp 11370 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11369 11390
imp 11391 89
imp 11365 11392
imp 11393 89
= 1 9244
mp 11225 4264 4264
intro 11396
intro 11397
mp 11227 11353 11398
intro 11399
dne 11400
refl 11224
law 11402
subst 11395 11224 446 11401 11403
imp 2013 1306
= 3719 5
imp 11406 89
all 11407
imp 11408 89
= 3724 127
imp 2676 4283
imp 11411 89
imp 11412 89
imp 11410 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11409 11427
imp 11428 89
imp 11405 11429
imp 11430 89
= 1 9240
mp 11094 4264 4264
intro 11433
intro 11434
mp 11096 11216 11435
intro 11436
dne 11437
refl 11093
law 11439
subst 11432 11093 590 11438 11440
subst 11431 590 11093 11441 4264
subst 11394 446 11224 11404 11442
mp 9362 11360 11443
mp 9238 11444 4264
mp 9207 11445 4264
mp 9057 9111 11446
mp 6558 9048 11447
subst 6465 6467 6317 6546 11448
mp 6455 4264 11449
intro 11450
gen 11451
mp 6408 6444 11452
intro 11453
dne 11454
intro 11455
imp 3460 191
+ 6342 1
= 11458 590
imp 11459 89
imp 4066 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 3466 11465
imp 11466 89
imp 11457 11467
imp 11468 89
imp 1908 6367
= 7 2045
imp 11471 89
all 11472
imp 11473 89
* 1038 1047
+ 11475 1
= 11476 2070
imp 11477 89
imp 11474 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 1913 11483
imp 11484 89
imp 11470 11485
imp 11486 89
imp 1908 191
+ 6239 1
= 11489 2070
imp 11490 89
imp 11474 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 1913 11496
imp 11497 89
imp 11488 11498
imp 11499 89
imp 11124 1306
= 313 2045
imp 11502 89
all 11503
imp 11504 89
* 2045 17
+ 11506 1
= 11507 1551
imp 11508 89
imp 2096 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 11505 11514
imp 11515 89
imp 11501 11516
imp 11517 89
imp 11124 191
+ 6250 1
= 11520 1551
imp 11521 89
imp 2096 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11505 11527
imp 11528 89
imp 11519 11529
imp 11530 89
imp 11531 104
imp 11518 11532
imp 2068 1306
* 2070 17
+ 11535 1
= 11536 1855
imp 11537 89
imp 5483 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 2074 11543
imp 11544 89
imp 11534 11545
imp 11546 89
imp 2068 191
+ 6262 1
= 11549 1855
imp 11550 89
imp 5483 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 2074 11556
imp 11557 89
imp 11548 11558
imp 11559 89
imp 11560 104
imp 11547 11561
all 11562
= 1473 3462
imp 11564 89
imp 1472 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 571 11570
imp 11571 89
imp 1468 11572
imp 11573 89
= 1486 3462
imp 11575 89
imp 1472 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 571 11581
imp 11582 89
imp 1485 11583
imp 11584 89
imp 11585 104
imp 11574 11586
all 11587
all 11588
spec 1502 2045 4264
spec 11589 1076 11590
spec 11563 1 11591
spec 11533 1084 11592
imp 191 1306
* 5 17
+ 11595 1
= 11596 1551
imp 11597 89
imp 234 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 326 11603
imp 11604 89
imp 11594 11605
imp 11606 89
* 590 1551
= 1 1038
= 169 6988
imp 11610 89
all 11611
imp 11612 89
imp 11613 3814
all 11614
all 11615
s 10044
* 11617 5
s 11618
= 9823 11619
imp 11620 89
all 11621
imp 11622 89
* 1 11619
+ 11624 2070
= 17 11625
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 11623 11630
imp 11631 89
imp 11632 89
imp 11616 11633
imp 11634 89
imp 11635 89
imp 258 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 3470 3814
all 11645
all 11646
* 10044 5
s 11648
= 3282 11649
imp 11650 89
all 11651
imp 11652 89
* 1 11649
+ 11654 798
= 17 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 11653 11660
imp 11661 89
imp 11662 89
imp 11647 11663
imp 11664 89
imp 11665 89
imp 258 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
= 169 7326
imp 11675 89
all 11676
imp 11677 89
imp 11678 3423
all 11679
all 11680
s 6651
* 11682 5
s 11683
= 740 11684
imp 11685 89
all 11686
imp 11687 89
* 1 11684
+ 11689 112
= 17 11690
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 11688 11695
imp 11696 89
imp 11697 89
imp 11681 11698
imp 11699 89
imp 11700 89
imp 258 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
* 597 1855
= 1 11710
imp 11709 11711
imp 6984 11712
imp 6987 9166
imp 11714 89
imp 11715 89
imp 258 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
= 169 7696
imp 11725 89
all 11726
imp 11727 89
imp 11728 4013
all 11729
all 11730
s 6988
* 11732 5
s 11733
= 740 11734
imp 11735 89
all 11736
imp 11737 89
* 1 11734
+ 11739 112
= 17 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 11738 11745
imp 11746 89
imp 11747 89
imp 11731 11748
imp 11749 89
imp 11750 89
imp 258 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
* 5 3462
= 1 11760
imp 11759 11761
imp 11724 11762
all 11763
imp 948 4151
all 11765
all 11766
imp 11767 1005
imp 11768 89
imp 11769 89
imp 258 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 2476 4151
all 11779
all 11780
imp 11781 2496
imp 11782 89
imp 11783 89
imp 258 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
= 1 2015
imp 11792 11793
imp 11778 11794
all 11795
all 11796
spec 2514 1551 4264
spec 11797 1038 11798
spec 11764 590 11799
spec 11713 1076 11800
mp 11674 11801 4264
mp 11644 11802 4264
refl 1076
law 11804
subst 11609 1076 11608 11803 11805
imp 4615 1028
= 313 597
imp 11808 89
all 11809
imp 11810 89
= 7 765
imp 11812 89
all 11813
imp 11814 89
* 597 446
+ 11816 1
= 11817 2070
imp 11818 89
imp 11815 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
imp 11811 11824
imp 11825 89
imp 11807 11826
imp 11827 89
= 11710 0
imp 11829 191
* 765 3462
= 313 11831
imp 11832 89
all 11833
imp 11834 89
* 798 2014
= 7 11836
imp 11837 89
all 11838
imp 11839 89
* 11831 5
+ 11841 1
= 11842 1551
imp 11843 89
imp 11840 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11835 11849
imp 11850 89
imp 11830 11851
imp 11852 89
imp 11469 11853
imp 6944 11854
imp 3466 11855
imp 6927 11856
imp 4973 1306
* 798 17
+ 11859 1
= 11860 1855
imp 11861 89
imp 3406 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 7020 11867
imp 11868 89
imp 11858 11869
imp 11870 89
imp 4039 191
= 11181 17
imp 11873 89
imp 4194 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 4044 11879
imp 11880 89
imp 11872 11881
imp 11882 89
= 11831 0
imp 11884 191
= 313 11836
imp 11886 89
all 11887
imp 11888 89
* 1036 4168
= 7 11890
imp 11891 89
all 11892
imp 11893 89
* 11836 5
+ 11895 1
= 11896 1855
imp 11897 89
imp 11894 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11889 11903
imp 11904 89
imp 11885 11905
imp 11906 89
imp 11883 11907
imp 11871 11908
imp 4044 11909
imp 7020 11910
all 11911
imp 7354 1306
* 1036 17
+ 11914 1
= 11915 3462
imp 11916 89
imp 7363 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 7359 11922
imp 11923 89
imp 11913 11924
imp 11925 89
= 11859 0
imp 11927 191
* 1036 112
= 313 11929
imp 11930 89
all 11931
imp 11932 89
* 1179 127
= 7 11934
imp 11935 89
all 11936
imp 11937 89
* 11929 5
+ 11939 1
= 11940 3462
imp 11941 89
imp 11938 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11933 11947
imp 11948 89
imp 11928 11949
imp 11950 89
imp 2550 11951
imp 11926 11952
imp 571 11953
imp 7359 11954
all 11955
all 11956
= 147 2014
imp 11958 89
imp 1447 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 441 11964
imp 11965 89
imp 2528 11966
imp 11967 89
= 2562 2014
imp 11969 89
imp 2560 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 2556 11975
imp 11976 89
imp 2552 11977
imp 11978 89
imp 2550 11979
imp 11968 11980
imp 571 11981
imp 441 11982
all 11983
all 11984
all 11985
spec 2581 2045 4264
spec 11986 590 11987
spec 11957 1551 11988
spec 11912 127 11989
spec 11857 1 11990
= 740 6653
imp 11992 89
all 11993
imp 11994 89
+ 6658 112
= 17 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11995 12001
imp 12002 89
imp 12003 89
imp 6960 12004
imp 12005 89
imp 12006 89
imp 258 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 326
imp 758 4013
all 12017
all 12018
imp 12019 836
imp 12020 89
imp 12021 89
imp 258 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 326
all 12031
spec 2586 1551 4264
= 243 1855
imp 12034 89
all 12035
imp 12036 89
= 59 3462
imp 12038 89
all 12039
imp 12040 89
= 1 1855
imp 2592 12042
imp 12041 12043
all 12044
imp 12045 89
imp 12037 12046
imp 12047 89
spec 2600 1551 4264
mp 12048 12049 4264
mp 3856 12033 12050
spec 12032 1038 12051
spec 12016 590 12052
mp 11674 12053 4264
mp 11811 11991 12054
mp 3856 12055 12050
mp 11828 12056 4264
mp 6338 12057 4264
subst 11607 11608 1076 11806 12058
mp 11500 11593 12059
mp 11487 12060 4264
subst 11469 1 1084 12061 4264
mp 6381 11456 12062
intro 12063
= 11458 597
imp 12065 89
imp 4066 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 3466 12071
imp 12072 89
imp 11457 12073
imp 12074 89
imp 1908 1632
* 1038 1076
+ 12077 1
= 12078 1551
imp 12079 89
imp 11474 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 1913 12085
imp 12086 89
imp 12076 12087
imp 12088 89
imp 1908 1306
* 1038 17
+ 12091 1
= 12092 1551
imp 12093 89
imp 11474 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 1913 12099
imp 12100 89
imp 12090 12101
imp 12102 89
imp 11124 1467
* 2045 112
+ 12105 1
= 12106 1855
imp 12107 89
imp 2096 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 11505 12113
imp 12114 89
imp 12104 12115
imp 12116 89
= 11520 1855
imp 12118 89
imp 2096 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 11505 12124
imp 12125 89
imp 11519 12126
imp 12127 89
imp 12128 1455
imp 12117 12129
= 11536 3462
imp 12131 89
imp 5483 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 2074 12137
imp 12138 89
imp 11534 12139
imp 12140 89
= 11549 3462
imp 12142 89
imp 5483 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 2074 12148
imp 12149 89
imp 11548 12150
imp 12151 89
imp 12152 104
imp 12141 12153
all 12154
= 1473 2014
imp 12156 89
imp 1472 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 571 12162
imp 12163 89
imp 1468 12164
imp 12165 89
= 1486 2014
imp 12167 89
imp 1472 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 571 12173
imp 12174 89
imp 1485 12175
imp 12176 89
imp 12177 104
imp 12166 12178
all 12179
all 12180
spec 1502 2070 4264
spec 12181 1076 12182
spec 12155 5 12183
spec 12130 1047 12184
imp 191 1467
+ 2508 1
= 12187 1855
imp 12188 89
imp 234 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 326 12194
imp 12195 89
imp 12186 12196
imp 12197 89
imp 3851 1306
* 1855 17
+ 12200 1
= 12201 590
imp 12202 89
imp 3488 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 3856 12208
imp 12209 89
imp 12199 12210
imp 12211 89
imp 4615 1670
+ 6241 1
= 12214 1551
imp 12215 89
imp 11815 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 11811 12221
imp 12222 89
imp 12213 12223
imp 12224 89
= 11842 1855
imp 12226 89
imp 11840 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 11835 12232
imp 12233 89
imp 11830 12234
imp 12235 89
imp 12075 12236
imp 6957 12237
imp 3466 12238
imp 6927 12239
= 11860 3462
imp 12241 89
imp 3406 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 7020 12247
imp 12248 89
imp 11858 12249
imp 12250 89
= 11896 3462
imp 12252 89
imp 11894 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 11889 12258
imp 12259 89
imp 11885 12260
imp 12261 89
imp 11883 12262
imp 12251 12263
imp 4044 12264
imp 7020 12265
all 12266
= 11915 2014
imp 12268 89
imp 7363 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 7359 12274
imp 12275 89
imp 11913 12276
imp 12277 89
= 11940 2014
imp 12279 89
imp 11938 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 11933 12285
imp 12286 89
imp 11928 12287
imp 12288 89
imp 2550 12289
imp 12278 12290
imp 571 12291
imp 7359 12292
all 12293
all 12294
= 147 4168
imp 12296 89
imp 1447 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 441 12302
imp 12303 89
imp 2528 12304
imp 12305 89
= 2562 4168
imp 12307 89
imp 2560 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 2556 12313
imp 12314 89
imp 2552 12315
imp 12316 89
imp 2550 12317
imp 12306 12318
imp 571 12319
imp 441 12320
all 12321
all 12322
all 12323
spec 2581 2070 4264
spec 12324 590 12325
spec 12295 1551 12326
spec 12267 446 12327
spec 12240 5 12328
mp 11811 12329 12054
mp 3856 12330 12050
mp 12225 12331 4264
mp 12212 12332 4264
subst 12198 11608 1076 11806 12333
mp 12103 12185 12334
mp 12089 12335 4264
subst 12075 5 1047 12336 4264
mp 6366 12064 12337
mp 6352 4264 12338
intro 12339
gen 12340
mp 6340 6341 12341
intro 12342
dne 12343
mp 6325 4264 12344
intro 12345
gen 12346
mp 6298 6314 12347
intro 12348
dne 12349
intro 12350
mp 1761 4264 4264
intro 12352
intro 12353
mp 2109 4264 12354
intro 12355
dne 12356
mp 1761 12351 12357
intro 12358
mp 2108 4264 4264
intro 12360
intro 12361
mp 2109 4264 12362
intro 12363
dne 12364
mp 2108 12359 12365
intro 12366
mp 2110 4264 4264
intro 12368
intro 12369
mp 2112 4264 12370
intro 12371
dne 12372
mp 2110 12367 12373
intro 12374
mp 2091 4264 4264
intro 12376
intro 12377
mp 2112 4264 12378
intro 12379
dne 12380
mp 2091 12375 12381
intro 12382
mp 2113 4264 4264
intro 12384
intro 12385
mp 2115 4264 12386
intro 12387
dne 12388
mp 2113 12383 12389
intro 12390
mp 2067 4264 4264
intro 12392
intro 12393
mp 2115 4264 12394
intro 12395
dne 12396
mp 2067 12391 12397
intro 12398
mp 2116 4264 4264
intro 12400
intro 12401
mp 2118 4264 12402
intro 12403
dne 12404
mp 2116 12399 12405
intro 12406
mp 2056 4264 4264
intro 12408
intro 12409
mp 2118 4264 12410
intro 12411
dne 12412
mp 2056 12407 12413
intro 12414
mp 2119 4264 4264
intro 12416
intro 12417
mp 5142 4264 12418
intro 12419
dne 12420
mp 2119 12415 12421
intro 12422
mp 5141 4264 4264
intro 12424
intro 12425
mp 5142 4264 12426
intro 12427
dne 12428
mp 5141 12423 12429
intro 12430
mp 5143 12431 4264
mp 6283 4264 12432
intro 12433
gen 12434
mp 5145 4264 12435
intro 12436
dne 12437
mp 6272 4264 12438
intro 12439
gen 12440
mp 5148 4264 12441
intro 12442
dne 12443
mp 6261 4264 12444
intro 12445
gen 12446
mp 5151 4264 12447
intro 12448
dne 12449
mp 6249 4264 12450
intro 12451
gen 12452
mp 5154 4264 12453
intro 12454
dne 12455
mp 6238 4264 12456
intro 12457
gen 12458
mp 5157 4264 12459
intro 12460
dne 12461
intro 12462
mp 2301 4264 4264
intro 12464
intro 12465
mp 5159 4264 12466
intro 12467
dne 12468
mp 2301 12463 12469
intro 12470
mp 5158 4264 4264
intro 12472
intro 12473
mp 5159 4264 12474
intro 12475
dne 12476
mp 5158 12471 12477
intro 12478
mp 5160 4264 4264
intro 12480
intro 12481
mp 5162 4264 12482
intro 12483
dne 12484
mp 5160 12479 12485
intro 12486
mp 5114 4264 4264
intro 12488
intro 12489
mp 5162 4264 12490
intro 12491
dne 12492
mp 5114 12487 12493
intro 12494
mp 5163 12495 4264
mp 6228 4264 12496
intro 12497
gen 12498
mp 5165 4264 12499
intro 12500
dne 12501
mp 6217 4264 12502
intro 12503
gen 12504
mp 5168 6207 12505
intro 12506
dne 12507
intro 12508
intro 12509
intro 12510
intro 12511
intro 12512
intro 12513
gen 12514
gen 12515
gen 12516
gen 12517
gen 12518
gen 12519
intro 12520
gen 12521
mp 3648 5044 12522
intro 12523
gen 12524
gen 12525
gen 12526
intro 12527
intro 12528
mp 1481 4264 4264
intro 12530
intro 12531
mp 1483 4264 12532
intro 12533
dne 12534
mp 571 12535 4264
= 169 127
imp 12537 89
all 12538
imp 12539 89
= 523 127
imp 12541 89
imp 12540 12542
imp 12543 89
* 127 1
+ 12545 17
= 12546 446
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12540 12551
imp 12552 89
imp 1437 12548
imp 12554 89
= 1606 590
imp 12556 89
imp 1604 12557
imp 12558 89
= 5 17
imp 12560 89
imp 3978 12561
+ 1438 5
= 12563 446
imp 12564 89
imp 589 12565
imp 12566 89
= 740 590
imp 12568 89
all 12569
imp 12570 89
+ 1605 17
= 12572 590
imp 12573 89
imp 12571 12574
imp 12575 89
+ 3138 1
= 12577 590
imp 12578 89
imp 1604 12579
imp 12580 89
= 127 5
imp 12582 1456
imp 12583 89
imp 12581 12584
imp 12576 12585
= 637 597
imp 12587 89
all 12588
imp 12589 89
+ 3255 112
= 12591 597
imp 12592 89
imp 12590 12593
imp 12594 89
* 590 5
+ 12596 1
= 12597 597
imp 12598 89
imp 2013 12599
imp 12600 89
= 446 5
imp 3978 89
imp 12602 12603
imp 12604 89
imp 12601 12605
imp 12595 12606
all 12607
= 740 765
imp 12609 89
all 12610
imp 12611 89
+ 6241 17
= 12613 765
imp 12614 89
imp 12612 12615
imp 12616 89
* 597 5
+ 12618 1
= 12619 765
imp 12620 89
imp 11815 12621
imp 12622 89
= 590 5
imp 12624 1456
imp 12625 89
imp 12623 12626
imp 12617 12627
all 12628
all 12629
= 740 798
imp 12631 89
all 12632
imp 12633 89
* 765 112
+ 12635 17
= 12636 798
imp 12637 89
imp 12634 12638
imp 12639 89
* 765 5
+ 12641 1
= 12642 798
imp 12643 89
imp 6931 12644
imp 12645 89
imp 12646 1458
imp 12640 12647
all 12648
all 12649
all 12650
= 1439 1036
imp 12652 89
imp 1437 12653
imp 12654 89
= 1449 1036
imp 12656 89
imp 1447 12657
imp 12658 89
imp 12659 1458
imp 12655 12660
all 12661
all 12662
all 12663
all 12664
spec 1465 446 4264
spec 12665 127 12666
spec 12651 112 12667
spec 12630 5 12668
spec 12608 1 12669
spec 12586 17 12670
mp 12567 12671 4264
mp 12555 12672 4264
mp 12560 4264 4264
intro 12674
intro 12675
mp 12562 12673 12676
intro 12677
dne 12678
subst 12559 5 17 12679 4264
intro 12680
mp 1437 4264 4264
mp 12547 12682 4264
intro 12683
mp 12555 12681 12684
mp 1443 4264 12685
intro 12686
gen 12687
mp 12549 4264 12688
intro 12689
dne 12690
intro 12691
mp 12550 4264 4264
intro 12693
intro 12694
mp 12552 4264 12695
intro 12696
dne 12697
mp 12550 12692 12698
intro 12699
mp 12540 4264 4264
intro 12701
intro 12702
mp 12552 4264 12703
intro 12704
dne 12705
mp 12540 12700 12706
intro 12707
= 5 127
imp 1595 12709
imp 441 12553
imp 12711 89
imp 12710 12712
mp 12711 4264 4264
intro 12714
intro 12715
mp 12713 4264 12716
intro 12717
dne 12718
mp 441 12719 4264
mp 12553 12708 12720
intro 12721
mp 1474 4264 4264
intro 12723
intro 12724
mp 1476 4264 12725
intro 12726
dne 12727
mp 1474 12722 12728
intro 12729
mp 1472 4264 4264
intro 12731
intro 12732
mp 1476 4264 12733
intro 12734
dne 12735
mp 1472 12730 12736
intro 12737
mp 1477 12738 4264
mp 12544 4264 12739
intro 12740
gen 12741
mp 1479 12536 12742
intro 12743
dne 12744
intro 12745
intro 12746
intro 12747
gen 12748
gen 12749
gen 12750
gen 12751
mp 3205 12529 12752
intro 12753
+ 1619 12596
* 590 1
+ 1438 12756
= 12755 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
+ 3269 12618
* 597 1
+ 1605 12766
= 12765 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
* 590 430
+ 1619 12775
= 12776 12757
imp 12777 89
all 12778
imp 12779 89
spec 12772 69 4264
* 446 69
+ 146 12782
* 446 70
+ 430 12784
= 12783 12785
spec 12778 70 4264
= 12776 1
* 3139 17
* 590 17
+ 446 12790
* 12791 112
= 12792 1
* 3141 17
+ 127 12596
* 12795 112
= 12796 1
* 17 446
* 1 12798
* 17 112
+ 12799 12800
* 590 148
+ 1438 12802
= 1 12803
= 12803 1
+ 12800 12799
* 112 127
+ 12807 1
+ 1 12807
= 12808 12809
spec 15 12800 4264
spec 12810 12799 12811
+ 12800 12784
+ 12807 12802
= 12814 12808
= 12802 1
* 1 17
* 446 12817
* 590 2508
= 12819 1
* 446 17
* 1 12821
* 590 112
* 5 12823
= 12824 59
* 1 590
= 12756 12826
spec 66 446 4264
spec 12827 17 12828
refl 12822
law 12830
subst 12825 12821 12798 12829 12831
* 1 446
* 12833 17
* 1504 1
* 5 12756
= 12835 12836
spec 86 1 4264
spec 85 446 12838
spec 12837 17 12839
* 3140 17
* 12596 112
= 12842 2399
spec 12827 1 12828
refl 12841
law 12845
subst 12843 3140 12833 12844 12846
= 1 12842
* 12596 1
* 590 59
= 12849 12850
* 12618 1
* 597 59
= 12852 12853
all 12854
spec 86 446 4264
spec 12855 1 12856
spec 12851 17 12857
subst 12848 12841 12818 12858 12846
subst 12820 12841 12834 12847 12859
subst 12820 12834 12822 12840 12860
subst 12820 12822 12799 12832 12861
= 12802 12756
= 335 2399
spec 66 17 4264
spec 12864 1 12865
refl 12784
law 12867
subst 12863 70 12817 12866 12868
subst 12816 12818 12799 12862 12869
refl 12813
law 12871
subst 12815 12784 12799 12870 12872
+ 1 12802
= 12803 12874
* 1 127
= 12545 12876
spec 66 112 4264
spec 12877 17 12878
refl 12785
law 12880
subst 12875 430 12800 12879 12881
subst 12805 12813 12806 12873 12882
subst 12805 12806 12801 12812 12883
subst 12804 12785 12801 12884 12881
+ 12833 112
* 12886 17
+ 1504 127
* 12888 112
= 12889 1
+ 12834 430
* 1504 112
+ 12892 1438
= 12893 1
+ 12799 430
* 112 590
* 5 12896
+ 12897 1438
+ 12897 1
= 12898 12899
refl 12895
law 12901
subst 12900 430 12800 12879 12902
+ 1 1438
= 12893 12904
= 12892 1
subst 12906 12822 12799 12832 12840
refl 12891
law 12908
subst 12905 12834 12799 12907 12909
subst 12894 12895 12801 12903 12910
* 12888 1
+ 12835 12545
= 12912 12913
* 17 597
+ 12915 5
* 12916 1
* 12915 1
+ 12918 59
= 12917 12919
all 12920
spec 80 12833 4264
spec 12921 112 12922
spec 12914 17 12923
subst 12890 12891 12801 12911 12924
= 12796 2399
= 12795 1
+ 112 12833
+ 1 127
= 128 12929
spec 15 112 4264
spec 12930 12833 12931
= 12795 128
refl 3141
law 12934
subst 12933 3140 12833 12844 12935
subst 12927 12928 12886 12932 12936
refl 12794
law 12938
subst 12926 3141 12886 12937 12939
subst 12797 12887 12801 12925 12940
subst 12797 12801 12785 12885 12941
= 12792 2399
refl 12789
law 12944
subst 12943 3139 3141 4264 12945
subst 12793 12794 12785 12942 12946
* 5 12798
* 17 127
+ 12948 12949
= 1 12792
+ 4741 127
* 12952 17
* 17 590
+ 12954 446
* 12955 112
= 12956 1
* 4741 17
+ 12958 146
* 12954 112
+ 12960 1619
= 12961 1
+ 12948 146
* 17 12896
+ 12964 1619
+ 12964 1
= 12965 12966
= 3140 12833
spec 66 127 4264
spec 12968 17 12969
refl 12963
law 12971
subst 12967 146 12949 12970 12972
+ 1 1619
= 12961 12974
= 12960 1
* 5 12821
* 17 12823
= 12978 70
refl 12977
law 12980
subst 12979 12821 12798 12829 12981
* 12954 1
* 17 12756
= 12983 12984
* 148 1
* 112 59
= 12986 12987
all 12988
spec 86 5 4264
spec 12989 446 12990
spec 12985 17 12991
subst 12976 12977 12948 12982 12992
refl 12959
law 12994
subst 12975 12958 12948 12993 12995
subst 12962 12963 12950 12973 12996
* 12955 1
+ 12983 3140
= 12998 12999
* 112 597
+ 13001 5
* 13002 1
* 13001 1
+ 13004 59
= 13003 13005
all 13006
spec 80 4741 4264
spec 13007 127 13008
spec 13000 17 13009
subst 12957 12959 12950 12997 13010
= 12791 1
+ 127 4741
+ 1 446
= 4828 13014
spec 15 127 4264
spec 13015 4741 13016
= 12791 4828
spec 12827 5 12828
refl 3139
law 13020
subst 13018 3138 4741 13019 13021
subst 13012 13013 12952 13017 13022
subst 12943 3139 12952 13023 12945
subst 12793 12953 12950 13011 13024
subst 12951 12789 12950 13025 12945
+ 12949 12948
+ 2442 1
+ 1 2442
= 13028 13029
spec 15 12949 4264
spec 13030 12948 13031
+ 12949 12782
+ 2442 12775
= 13034 13028
= 12775 1
* 446 11595
* 590 12800
= 13038 1
* 3138 17
* 12790 112
= 13041 2399
refl 13040
law 13043
subst 13042 3138 4741 13019 13044
= 1 13041
* 12790 1
* 590 70
= 13047 13048
spec 12855 5 12856
spec 13049 17 13050
subst 13046 13040 13037 13051 13044
subst 13039 13040 12958 13045 13052
subst 13039 12958 12977 12992 13053
subst 13039 12977 12948 12982 13054
= 12775 12756
spec 12864 5 12865
refl 12782
law 13058
subst 13056 69 11595 13057 13059
subst 13036 13037 12948 13055 13060
refl 13033
law 13062
subst 13035 12782 12948 13061 13063
+ 1 12775
= 12776 13065
refl 12783
law 13067
subst 13066 146 12949 12970 13068
subst 12788 13033 13027 13064 13069
subst 12788 13027 12950 13032 13070
subst 12788 12950 12789 13026 13071
subst 12788 12789 12785 12947 13072
mp 12786 12787 13073
intro 13074
mp 12780 12781 13075
intro 13076
mp 12774 4264 13077
intro 13078
gen 13079
mp 3144 4264 13080
intro 13081
dne 13082
mp 12764 4264 13083
intro 13084
gen 13085
mp 3147 4264 13086
intro 13087
dne 13088
intro 13089
gen 13090
gen 13091
gen 13092
gen 13093
mp 3184 12754 13094
intro 13095
+ 446 12596
+ 112 12756
= 13097 13098
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
+ 590 12618
+ 127 12766
= 13106 13107
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
+ 446 12618
= 13115 13107
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
+ 597 12641
* 765 1
+ 446 13123
= 13122 13124
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
+ 765 11052
+ 590 6494
= 13132 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
* 765 133
+ 597 13141
= 13142 13124
imp 13143 89
all 13144
imp 13145 89
spec 13138 135 4264
* 597 135
+ 590 13148
* 597 25
+ 127 13150
= 13149 13151
spec 13144 25 4264
= 13142 1
* 597 112
+ 590 13155
+ 13156 12618
* 765 127
+ 597 13158
* 765 17
+ 13159 13160
= 13161 1
* 597 17
+ 446 13163
+ 13164 12618
+ 590 12635
+ 13166 13160
= 13167 1
+ 13115 13163
+ 590 13160
+ 13170 12635
= 13171 1
+ 13107 13163
+ 446 12641
+ 13174 12635
= 13175 1
* 1 597
+ 12915 127
+ 13177 13178
* 765 135
+ 446 13180
= 1 13181
= 13181 1
+ 13177 12915
+ 127 13184
* 112 765
+ 2369 13186
+ 446 13187
= 13188 1
+ 127 12915
+ 13177 13190
+ 446 13186
+ 2369 13192
+ 2369 1
= 13193 13194
spec 13015 12915 13016
refl 13191
law 13197
subst 13195 13190 13178 13196 13198
+ 446 13194
+ 2369 4828
= 13200 13201
+ 590 8
+ 5 1030
= 13203 13204
all 13205
spec 34 127 4264
spec 13206 13177 13207
spec 13202 12915 13208
subst 13189 13191 13179 13199 13209
= 13181 4828
= 13180 1
* 597 42
+ 5 112
* 765 13214
= 13215 1
+ 12766 13163
+ 12641 12635
= 13218 1
+ 13177 13163
+ 2369 12635
= 13221 13194
* 1 765
= 13123 13223
spec 66 597 4264
spec 13224 17 13225
refl 13220
law 13227
subst 13222 13163 12915 13226 13228
+ 1 12635
= 13218 13230
spec 13224 1 13225
refl 13217
law 13233
subst 13231 12766 13177 13232 13234
subst 13219 13220 13184 13229 13235
* 765 8
+ 12641 13123
= 13237 13238
* 798 8
+ 11052 6494
= 13240 13241
all 13242
spec 74 597 4264
spec 13243 1 13244
spec 13239 17 13245
subst 13216 13217 13184 13236 13246
= 13180 13123
+ 1 112
= 113 13249
spec 15 17 4264
spec 13250 1 13251
refl 13150
law 13253
subst 13248 25 42 13252 13254
subst 13212 13213 13184 13247 13255
refl 13151
law 13257
subst 13211 13150 13184 13256 13258
subst 13183 13185 13179 13210 13259
subst 13182 13151 13179 13260 13258
+ 13177 127
+ 13262 12915
+ 2369 446
+ 13264 13186
= 13265 1
+ 13264 1
= 13267 13201
* 17 798
+ 13269 5
+ 13270 1
+ 13269 8
= 13271 13272
all 13273
spec 23 13177 4264
spec 13274 127 13275
spec 13268 12915 13276
subst 13266 13191 13179 13199 13277
+ 13262 13163
+ 13264 12635
= 13280 13267
refl 13279
law 13282
subst 13281 13163 12915 13226 13283
= 13175 13230
= 13174 1
+ 127 13177
spec 13015 13177 13016
= 13174 4828
refl 13107
law 13290
subst 13289 12766 13177 13232 13291
subst 13286 13287 13262 13288 13292
refl 13173
law 13294
subst 13285 13107 13262 13293 13295
subst 13176 13279 13263 13284 13296
subst 13176 13263 13179 13278 13297
subst 13176 13179 13151 13261 13298
= 13171 13230
refl 13169
law 13301
subst 13300 13115 13107 4264 13302
subst 13172 13173 13151 13299 13303
+ 12915 446
+ 2339 13305
= 1 13171
+ 2339 446
+ 13308 12915
* 17 765
+ 13310 590
+ 13311 13186
= 13312 1
+ 446 12915
+ 2339 13314
+ 590 13186
+ 13310 13316
+ 13310 1
= 13317 13318
+ 1 590
= 1030 13320
spec 15 446 4264
spec 13321 12915 13322
refl 13315
law 13324
subst 13319 13314 13305 13323 13325
+ 13311 1
+ 13310 1030
= 13327 13328
* 112 798
+ 13330 5
+ 13331 1
+ 13330 8
= 13332 13333
all 13334
spec 23 2339 4264
spec 13335 446 13336
spec 13329 12915 13337
subst 13313 13315 13306 13326 13338
+ 13308 13163
+ 13311 12635
= 13341 13327
refl 13340
law 13343
subst 13342 13163 12915 13226 13344
= 13170 1
+ 446 2339
spec 13321 2339 13322
= 13170 1030
spec 13224 5 13225
refl 13115
law 13351
subst 13349 12618 2339 13350 13352
subst 13346 13347 13308 13348 13353
subst 13300 13115 13308 13354 13302
subst 13172 13340 13309 13345 13355
subst 13172 13309 13306 13339 13356
subst 13307 13169 13306 13357 13302
+ 13305 2339
+ 13186 590
+ 13360 13310
= 13361 1
+ 12915 13308
+ 13186 13318
+ 13186 1
+ 13310 13365
= 13364 13366
* 127 798
+ 13368 8
+ 13368 1
+ 5 13370
= 13369 13371
all 13372
spec 34 12915 4264
spec 13373 2339 13374
spec 13367 446 13375
+ 12915 13347
+ 590 13310
+ 13186 13378
= 13379 13365
refl 13377
law 13381
subst 13380 13347 13308 13348 13382
+ 13360 1
+ 13186 1030
= 13384 13385
+ 13368 5
+ 13387 1
= 13388 13369
all 13389
spec 23 12915 4264
spec 13390 446 13391
spec 13386 2339 13392
subst 13362 13377 13363 13383 13393
subst 13362 13363 13306 13376 13394
+ 13305 12618
+ 13360 13160
= 13397 13384
refl 13396
law 13399
subst 13398 12618 2339 13350 13400
+ 1 13160
= 13167 13402
= 13166 1
= 13166 1030
refl 13164
law 13406
subst 13405 13163 12915 13226 13407
subst 13404 13314 13305 13323 13408
refl 13165
law 13410
subst 13403 13164 13305 13409 13411
subst 13168 13396 13359 13401 13412
subst 13168 13359 13306 13395 13413
subst 13168 13306 13169 13358 13414
subst 13168 13169 13151 13304 13415
= 13161 13402
refl 13157
law 13418
subst 13417 13156 13164 4264 13419
subst 13162 13165 13151 13416 13420
+ 13001 590
+ 2339 13422
= 1 13161
+ 13422 2339
* 127 765
+ 13426 597
+ 13427 13310
= 13428 1
+ 2339 590
+ 13001 13430
+ 13426 13318
+ 13426 1
+ 13310 13433
= 13432 13434
* 446 798
+ 13436 8
+ 13436 1
+ 5 13438
= 13437 13439
all 13440
spec 34 13001 4264
spec 13441 2339 13442
spec 13435 590 13443
+ 590 2339
+ 13001 13445
+ 597 13310
+ 13426 13447
= 13448 13433
+ 1 597
= 3719 13450
spec 15 590 4264
spec 13451 2339 13452
refl 13446
law 13454
subst 13449 13445 13430 13453 13455
+ 13427 1
+ 13426 3719
= 13457 13458
+ 13436 5
+ 13460 1
= 13461 13437
all 13462
spec 23 13001 4264
spec 13463 590 13464
spec 13459 2339 13465
subst 13429 13446 13431 13456 13466
subst 13429 13431 13423 13444 13467
+ 13422 12618
+ 13427 13160
= 13470 13457
refl 13469
law 13472
subst 13471 12618 2339 13350 13473
= 13159 1
+ 590 13001
spec 13451 13001 13452
= 13159 3719
spec 13224 112 13225
refl 13156
law 13480
subst 13478 13155 13001 13479 13481
subst 13475 13476 13422 13477 13482
subst 13417 13156 13422 13483 13419
subst 13162 13469 13425 13474 13484
subst 13162 13425 13423 13468 13485
subst 13424 13157 13423 13486 13419
+ 2339 13001
+ 590 13488
+ 13310 13426
+ 597 13490
= 13491 1
+ 2339 13476
+ 597 13426
+ 13310 13494
= 13495 13318
refl 13493
law 13497
subst 13496 13476 13422 13477 13498
+ 597 13318
+ 13310 3719
= 13500 13501
+ 765 8
+ 5 3288
= 13503 13504
all 13505
spec 34 590 4264
spec 13506 2339 13507
spec 13502 13001 13508
subst 13492 13493 13423 13499 13509
= 13142 3719
= 13141 1
* 597 13214
+ 17 127
* 765 13514
= 13515 1
+ 12618 13155
+ 13160 13158
= 13518 1
+ 2339 13155
+ 13310 13158
= 13521 13318
refl 13520
law 13523
subst 13522 13155 13001 13479 13524
+ 1 13158
= 13518 13526
refl 13517
law 13528
subst 13527 12618 2339 13350 13529
subst 13519 13520 13488 13525 13530
* 765 25
+ 13160 13123
= 13532 13533
spec 13243 5 13244
spec 13534 112 13535
subst 13516 13517 13488 13531 13536
= 13141 13123
spec 12930 5 12931
refl 13148
law 13540
subst 13538 135 13214 13539 13541
subst 13512 13513 13488 13537 13542
refl 13149
law 13544
subst 13511 13148 13488 13543 13545
subst 13154 13489 13423 13510 13546
subst 13154 13423 13157 13487 13547
subst 13154 13157 13151 13421 13548
mp 13152 13153 13549
intro 13550
mp 13146 13147 13551
intro 13552
mp 13140 4264 13553
intro 13554
gen 13555
mp 13118 4264 13556
intro 13557
dne 13558
mp 13131 4264 13559
intro 13560
gen 13561
mp 13121 4264 13562
intro 13563
dne 13564
mp 13114 4264 13565
intro 13566
gen 13567
mp 3144 4264 13568
intro 13569
dne 13570
mp 13105 4264 13571
intro 13572
gen 13573
mp 3147 4264 13574
intro 13575
dne 13576
intro 13577
intro 13578
gen 13579
gen 13580
gen 13581
gen 13582
mp 3170 13096 13583
intro 13584
+ 1793 1
= 13586 17
imp 13587 89
all 13588
imp 13589 89
imp 13590 191
= 25 380
imp 13592 89
all 13593
imp 13594 89
= 1177 848
= 1046 3018
imp 13597 89
all 13598
imp 13599 89
+ 3023 446
= 17 13601
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
imp 13600 13606
imp 13607 89
imp 13608 89
imp 3015 13609
imp 13610 89
imp 13611 89
imp 258 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 1275
imp 13621 89
imp 13622 89
imp 13596 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 13595 13637
imp 13638 89
imp 13591 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
all 13644
imp 3136 13645
all 13646
imp 322 191
= 25 0
imp 13649 89
all 13650
imp 13651 89
= 1177 0
= 1046 245
imp 13654 89
all 13655
imp 13656 89
+ 250 446
= 17 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13657 13663
imp 13664 89
imp 13665 89
imp 300 13666
imp 13667 89
imp 13668 89
imp 258 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13677 1275
imp 13678 89
imp 13679 89
imp 13653 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13652 13694
imp 13695 89
imp 13648 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
all 13701
ind 3136
imp 326 2602
imp 216 89
all 13705
imp 13706 89
= 1672 0
imp 13677 2612
imp 13709 89
imp 13710 89
imp 13708 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13707 13725
imp 13726 89
imp 13704 13727
imp 13728 89
spec 13699 0 4264
imp 326 13729
spec 2635 0 4264
spec 13731 1 13732
= 0 1
imp 13734 89
imp 13735 326
imp 97 13736
spec 210 0 4264
spec 13737 1 13738
spec 97 1 4264
mp 97 13739 13740
refl 0
law 13742
subst 191 0 1 4264 13743
mp 191 4264 13744
intro 13745
mp 13735 13741 13746
mp 326 13733 13747
mp 13729 13730 13748
intro 13749
mp 13701 4264 13750
intro 13751
imp 326 2649
imp 13677 2975
imp 13754 89
imp 13755 89
imp 13708 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 13707 13770
imp 13771 89
imp 13753 13772
imp 13773 89
spec 13699 51 4264
subst 2593 1 0 4264 4271
spec 2730 0 4264
subst 13774 0 1 13776 13777
mp 13774 13775 13778
intro 13779
mp 13701 4264 13780
intro 13781
mp 192 13752 13782
intro 13783
dne 13784
gen 13785
mp 13702 13703 13786
spec 198 1 4264
mp 192 13788 4264
= 3068 112
imp 13790 89
all 13791
imp 13792 89
imp 13793 191
= 113 636
imp 13795 89
all 13796
imp 13797 89
= 1312 1022
imp 3102 1406
imp 13800 89
imp 13801 89
imp 13799 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13798 13816
imp 13817 89
imp 13794 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
= 637 17
imp 13824 89
all 13825
imp 13826 89
imp 13827 191
= 25 127
imp 13829 89
all 13830
imp 13831 89
= 1177 597
imp 1348 1275
imp 13834 89
imp 13835 89
imp 13833 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13832 13850
imp 13851 89
imp 13828 13852
imp 13853 89
imp 13854 89
all 13855
= 1046 17
imp 13857 89
all 13858
imp 13859 89
imp 13860 191
= 25 446
imp 13862 89
all 13863
imp 13864 89
= 1177 765
imp 2771 1275
imp 13867 89
imp 13868 89
imp 13866 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 13865 13883
imp 13884 89
imp 13861 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
spec 13890 1 4264
= 2890 127
imp 13892 89
all 13893
imp 13894 89
imp 13895 191
= 128 638
imp 13897 89
all 13898
imp 13899 89
= 2743 1222
imp 2795 1272
imp 13902 89
imp 13903 89
imp 2931 13904
imp 13905 89
imp 13906 89
imp 13901 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13900 13921
imp 13922 89
imp 13896 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
= 1046 380
imp 13929 89
all 13930
imp 13931 89
imp 13932 191
= 3007 765
imp 2771 3046
imp 13935 89
imp 13936 89
imp 13934 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 1437 13951
imp 13952 89
imp 13933 13953
imp 13954 89
imp 13955 89
all 13956
= 9371 17
imp 13958 89
all 13959
imp 13960 89
imp 13961 191
= 25 590
imp 13963 89
all 13964
imp 13965 89
= 1177 798
imp 9537 1275
imp 13968 89
imp 13969 89
imp 13967 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13966 13984
imp 13985 89
imp 13962 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
spec 13991 6 4264
s 848
+ 13993 1
= 13994 446
imp 13995 89
all 13996
imp 13997 89
imp 13998 191
= 4828 848
imp 14000 89
all 14001
imp 14002 89
= 4833 1187
= 169 3333
imp 14005 89
all 14006
imp 14007 89
imp 14008 297
all 14009
all 14010
s 1085
* 14012 5
s 14013
= 1046 14014
imp 14015 89
all 14016
imp 14017 89
* 1 14014
+ 14019 446
= 17 14020
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 14018 14025
imp 14026 89
imp 14027 89
imp 14011 14028
imp 14029 89
imp 14030 89
imp 258 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
imp 14039 10493
imp 14040 89
imp 14041 89
imp 14004 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14003 14056
imp 14057 89
imp 13999 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 13895 216
imp 2795 2938
imp 14065 89
imp 14066 89
imp 2931 14067
imp 14068 89
imp 14069 89
imp 13901 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 13900 14084
imp 14085 89
imp 14064 14086
imp 14087 89
spec 14061 8 4264
= 13994 5
imp 14090 89
all 14091
imp 14092 89
= 18 0
imp 14093 14094
= 8 848
imp 14096 89
all 14097
imp 14098 89
= 1672 1187
+ 590 446
* 59 14101
= 14102 17
imp 14103 89
imp 1146 14104
imp 14105 89
imp 14106 89
imp 1731 14107
imp 14108 89
imp 14109 89
imp 14039 14110
imp 14111 89
imp 14112 89
imp 14100 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14099 14127
imp 14128 89
imp 14095 14129
imp 14130 89
= 1 127
refl 112
law 14133
subst 14132 112 168 4264 14134
= 1046 112
imp 14136 89
all 14137
imp 14138 89
imp 14139 1306
= 113 446
imp 14141 89
all 14142
imp 14143 89
= 1312 765
imp 2771 1381
imp 14146 89
imp 14147 89
imp 14145 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14144 14162
imp 14163 89
imp 14140 14164
imp 14165 89
imp 10656 1467
imp 2795 3366
imp 14168 89
imp 14169 89
imp 9537 14170
imp 14171 89
imp 14172 89
imp 10662 14173
imp 14174 89
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 10661 14187
imp 14188 89
imp 14167 14189
imp 14190 89
= 9371 636
imp 14192 89
all 14193
imp 14194 89
imp 14195 191
= 637 590
imp 14197 89
all 14198
imp 14199 89
= 2829 798
imp 9537 2868
imp 14202 89
imp 14203 89
imp 14201 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14200 14218
imp 14219 89
imp 14196 14220
imp 14221 89
= 13994 636
imp 14223 89
all 14224
imp 14225 89
imp 14226 13649
= 637 848
imp 14228 89
all 14229
imp 14230 89
= 2829 1187
+ 590 127
* 59 14233
= 14234 17
imp 14235 89
imp 1146 14236
imp 14237 89
imp 14238 89
imp 2865 14239
imp 14240 89
imp 14241 89
imp 14039 14242
imp 14243 89
imp 14244 89
imp 14232 14245
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 14231 14259
imp 14260 89
imp 14227 14261
imp 14262 89
imp 14222 14263
imp 14191 14264
imp 10858 1306
imp 4858 1378
imp 14267 89
imp 14268 89
imp 1075 14269
imp 14270 89
imp 14271 89
imp 10864 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 10863 14286
imp 14287 89
imp 14266 14288
imp 14289 89
= 1023 638
imp 14291 89
all 14292
imp 14293 89
imp 14294 191
= 1046 597
imp 14296 89
all 14297
imp 14298 89
+ 1222 112
= 14300 1036
= 637 2906
imp 14302 89
all 14303
imp 14304 89
+ 2911 127
= 17 14306
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 14305 14311
imp 14312 89
imp 14313 89
imp 2903 14314
imp 14315 89
imp 14316 89
imp 258 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 1272
imp 14326 89
imp 14327 89
imp 1075 14328
imp 14329 89
imp 14330 89
imp 14301 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14299 14345
imp 14346 89
imp 14295 14347
imp 14348 89
s 1022
+ 14350 1
= 14351 638
imp 14352 89
all 14353
imp 14354 89
imp 14355 216
= 1046 1022
imp 14357 89
all 14358
imp 14359 89
= 14300 1321
= 169 3298
imp 14362 89
all 14363
imp 14364 89
imp 14365 297
all 14366
all 14367
s 1048
* 14369 5
s 14370
= 1046 14371
imp 14372 89
all 14373
imp 14374 89
* 1 14371
+ 14376 446
= 17 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14375 14382
imp 14383 89
imp 14384 89
imp 14368 14385
imp 14386 89
imp 14387 89
imp 258 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14325 2938
imp 14397 89
imp 14398 89
imp 14396 14399
imp 14400 89
imp 14401 89
imp 14361 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
imp 14360 14416
imp 14417 89
imp 14356 14418
imp 14419 89
imp 14349 14420
imp 14290 14421
all 14422
= 3225 112
imp 14424 89
all 14425
imp 14426 89
imp 14427 1306
= 113 765
imp 14429 89
all 14430
imp 14431 89
= 1312 1179
imp 3749 1381
imp 14434 89
imp 14435 89
imp 14433 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14432 14450
imp 14451 89
imp 14428 14452
imp 14453 89
= 3225 380
imp 14455 89
all 14456
imp 14457 89
imp 14458 191
= 3007 1179
imp 3749 3046
imp 14461 89
imp 14462 89
imp 14460 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 12612 14477
imp 14478 89
imp 14459 14479
imp 14480 89
s 1222
+ 14482 1
= 14483 380
imp 14484 89
all 14485
imp 14486 89
imp 14487 216
= 740 1222
imp 14489 89
all 14490
imp 14491 89
= 3007 2186
= 169 4383
imp 14494 89
all 14495
imp 14496 89
imp 14497 297
all 14498
all 14499
s 3333
* 14501 5
s 14502
= 1046 14503
imp 14504 89
all 14505
imp 14506 89
* 1 14503
+ 14508 446
= 17 14509
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 14507 14514
imp 14515 89
imp 14516 89
imp 14500 14517
imp 14518 89
imp 14519 89
imp 258 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 3105
imp 14529 89
imp 14530 89
imp 14493 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 14492 14545
imp 14546 89
imp 14488 14547
imp 14548 89
imp 14481 14549
imp 14454 14550
all 14551
all 14552
spec 3131 127 4264
spec 14553 17 14554
spec 14423 5 14555
spec 14265 1 14556
mp 14166 14557 4264
mp 13955 14558 4264
subst 14131 168 112 14135 14559
mp 14088 14089 14560
intro 14561
mp 14063 4264 14562
intro 14563
gen 14564
mp 13957 13992 14565
intro 14566
dne 14567
mp 13928 4264 14568
intro 14569
gen 14570
mp 13856 13891 14571
intro 14572
dne 14573
mp 13823 4264 14574
intro 14575
gen 14576
mp 196 13789 14577
intro 14578
dne 14579
mp 13644 4264 14580
intro 14581
+ 281 1
= 14583 5
imp 14584 89
all 14585
imp 14586 89
imp 14587 2649
= 8 168
imp 14589 89
all 14590
imp 14591 89
= 1672 638
= 169 1321
imp 14594 89
all 14595
imp 14596 89
imp 14597 297
all 14598
all 14599
* 14482 5
s 14601
= 1046 14602
imp 14603 89
all 14604
imp 14605 89
* 1 14602
+ 14607 446
= 17 14608
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 14606 14613
imp 14614 89
imp 14615 89
imp 14600 14616
imp 14617 89
imp 14618 89
imp 258 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 2975
imp 14628 89
imp 14629 89
imp 14593 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14592 14644
imp 14645 89
imp 14588 14646
imp 14647 89
spec 13642 51 4264
= 13586 5
imp 14650 89
all 14651
imp 14652 89
imp 14653 2649
= 8 380
imp 14655 89
all 14656
imp 14657 89
= 1672 848
imp 13620 2975
imp 14660 89
imp 14661 89
imp 14659 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14658 14676
imp 14677 89
imp 14654 14678
imp 14679 89
spec 2730 6 4264
subst 14680 0 1 13776 14681
mp 14648 14649 14682
intro 14683
mp 13644 4264 14684
intro 14685
mp 192 14582 14686
intro 14687
dne 14688
gen 14689
intro 14690
gen 14691
mp 13647 13787 14692
mp 3137 13585 14693
intro 14694
imp 1305 89
= 112 17
imp 14697 89
= 17 112
imp 14699 89
= 637 5
imp 14701 89
all 14702
imp 14703 89
imp 12603 14704
imp 710 14705
spec 210 17 4264
spec 14706 112 14707
= 1046 5
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
= 8 446
imp 14714 89
all 14715
imp 14716 89
imp 14713 14717
spec 240 112 4264
spec 14718 17 14719
mp 14696 14720 4264
mp 1311 14708 14721
refl 17
law 14723
subst 3185 17 112 4264 14724
mp 14697 4264 14725
intro 14726
mp 14700 14722 14727
imp 2894 14094
imp 2865 14107
imp 14730 89
imp 14731 89
imp 2931 14732
imp 14733 89
imp 14734 89
imp 2896 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 642 14749
imp 14750 89
imp 14729 14751
imp 14752 89
imp 2823 1306
imp 2865 1378
imp 14755 89
imp 14756 89
imp 2771 14757
imp 14758 89
imp 14759 89
imp 2830 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 2828 14774
imp 14775 89
imp 14754 14776
imp 14777 89
imp 2737 1467
imp 2771 14170
imp 14780 89
imp 14781 89
imp 2744 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 2742 14796
imp 14797 89
imp 14779 14798
imp 14799 89
+ 636 5
= 14801 446
imp 9507 1595
imp 4858 4311
imp 14804 89
imp 14805 89
imp 9537 14806
imp 14807 89
imp 14808 89
imp 9513 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 9512 14823
imp 14824 89
imp 14803 14825
imp 14826 89
= 9371 638
imp 14828 89
all 14829
imp 14830 89
imp 14831 191
= 1046 590
imp 14833 89
all 14834
imp 14835 89
= 14300 798
imp 9537 14328
imp 14838 89
imp 14839 89
imp 14837 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14836 14854
imp 14855 89
imp 14832 14856
imp 14857 89
= 13994 638
imp 14859 89
all 14860
imp 14861 89
= 113 0
imp 14862 14863
= 1046 848
imp 14865 89
all 14866
imp 14867 89
= 14300 1187
+ 597 127
* 59 14870
= 14871 17
imp 14872 89
imp 1146 14873
imp 14874 89
imp 14875 89
imp 14325 14876
imp 14877 89
imp 14878 89
imp 14039 14879
imp 14880 89
imp 14881 89
imp 14869 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14868 14896
imp 14897 89
imp 14864 14898
imp 14899 89
imp 14858 14900
imp 14827 14901
imp 14802 14902
+ 638 17
= 14904 590
= 1023 848
imp 14906 89
all 14907
imp 14908 89
imp 14909 191
= 9371 597
imp 14911 89
all 14912
imp 14913 89
+ 1187 112
= 14915 1036
= 637 14014
imp 14917 89
all 14918
imp 14919 89
+ 14019 127
= 17 14921
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 14920 14926
imp 14927 89
imp 14928 89
imp 14011 14929
imp 14930 89
imp 14931 89
imp 258 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14940 1272
imp 14941 89
imp 14942 89
imp 1075 14943
imp 14944 89
imp 14945 89
imp 14916 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14914 14960
imp 14961 89
imp 14910 14962
imp 14963 89
= 14351 848
imp 14965 89
all 14966
imp 14967 89
imp 14968 216
= 9371 1022
imp 14970 89
all 14971
imp 14972 89
= 14915 1321
imp 14940 2938
imp 14975 89
imp 14976 89
imp 14396 14977
imp 14978 89
imp 14979 89
imp 14974 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14973 14994
imp 14995 89
imp 14969 14996
imp 14997 89
imp 14964 14998
imp 9822 14999
imp 14905 15000
all 15001
+ 848 17
= 15003 597
= 3225 1022
imp 15005 89
all 15006
imp 15007 89
imp 15008 191
= 1023 765
imp 15010 89
all 15011
imp 15012 89
+ 1321 112
= 15014 1179
= 637 14371
imp 15016 89
all 15017
imp 15018 89
+ 14376 127
= 17 15020
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 15019 15025
imp 15026 89
imp 15027 89
imp 14368 15028
imp 15029 89
imp 15030 89
imp 258 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 1272
imp 15040 89
imp 15041 89
imp 3749 15042
imp 15043 89
imp 15044 89
imp 15015 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15013 15059
imp 15060 89
imp 15009 15061
imp 15062 89
= 14483 1022
imp 15064 89
all 15065
imp 15066 89
imp 15067 216
= 1023 1222
imp 15069 89
all 15070
imp 15071 89
= 15014 2186
imp 15039 2938
imp 15074 89
imp 15075 89
imp 14528 15076
imp 15077 89
imp 15078 89
imp 15073 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15072 15093
imp 15094 89
imp 15068 15095
imp 15096 89
imp 15063 15097
imp 4304 15098
imp 15004 15099
all 15100
all 15101
= 2732 765
= 3282 636
imp 15104 89
all 15105
imp 15106 89
imp 15107 191
= 637 798
imp 15109 89
all 15110
imp 15111 89
= 2829 1084
imp 3325 2868
imp 15114 89
imp 15115 89
imp 15113 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15112 15130
imp 15131 89
imp 15108 15132
imp 15133 89
+ 3016 1
= 15135 636
imp 15136 89
all 15137
imp 15138 89
imp 15139 216
= 637 1187
imp 15141 89
all 15142
imp 15143 89
= 2829 1085
= 169 4501
imp 15146 89
all 15147
imp 15148 89
imp 15149 297
all 15150
all 15151
s 3298
* 15153 5
s 15154
= 1046 15155
imp 15156 89
all 15157
imp 15158 89
* 1 15155
+ 15160 446
= 17 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15159 15166
imp 15167 89
imp 15168 89
imp 15152 15169
imp 15170 89
imp 15171 89
imp 258 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 15180 2941
imp 15181 89
imp 15182 89
imp 15145 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15144 15197
imp 15198 89
imp 15140 15199
imp 15200 89
imp 15134 15201
imp 10290 15202
imp 15103 15203
all 15204
all 15205
all 15206
spec 2969 127 4264
spec 15207 112 15208
spec 15102 1 15209
spec 15002 17 15210
spec 14903 5 15211
mp 3003 15212 4264
mp 14800 15213 4264
mp 14778 15214 4264
mp 14753 4264 15215
intro 15216
gen 15217
mp 3005 14728 15218
intro 15219
dne 15220
mp 3126 4264 15221
intro 15222
imp 2894 191
imp 2931 2868
imp 15225 89
imp 15226 89
imp 2896 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 642 15241
imp 15242 89
imp 15224 15243
imp 15244 89
= 1 18
= 13 51
= 740 112
imp 15248 89
all 15249
imp 15250 89
imp 15251 2649
= 113 112
imp 15253 89
all 15254
imp 15255 89
= 1312 590
imp 1372 2706
imp 15258 89
imp 15259 89
imp 1214 15260
imp 15261 89
imp 15262 89
imp 15257 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 15256 15277
imp 15278 89
imp 15252 15279
imp 15280 89
imp 15251 1306
imp 1214 1381
imp 15283 89
imp 15284 89
imp 15257 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15256 15299
imp 15300 89
imp 15282 15301
imp 15302 89
= 637 127
imp 15304 89
all 15305
imp 15306 89
imp 15307 1467
= 128 127
imp 15309 89
all 15310
imp 15311 89
= 2743 597
imp 1348 14170
imp 15314 89
imp 15315 89
imp 15313 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15312 15330
imp 15331 89
imp 15308 15332
imp 15333 89
imp 15307 191
imp 1348 13904
imp 15336 89
imp 15337 89
imp 15313 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 15312 15352
imp 15353 89
imp 15335 15354
imp 15355 89
imp 15356 1455
imp 15334 15357
= 1046 446
imp 15359 89
all 15360
imp 15361 89
imp 15362 1306
= 4828 446
imp 15364 89
all 15365
imp 15366 89
= 4833 765
imp 2771 14269
imp 15369 89
imp 15370 89
imp 15368 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15367 15385
imp 15386 89
imp 15363 15387
imp 15388 89
imp 15362 191
imp 2771 10493
imp 15391 89
imp 15392 89
imp 15368 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 15367 15407
imp 15408 89
imp 15390 15409
imp 15410 89
imp 15411 104
imp 15389 15412
all 15413
= 9371 112
imp 15415 89
all 15416
imp 15417 89
imp 15418 1306
= 113 590
imp 15420 89
all 15421
imp 15422 89
= 1312 798
imp 9537 1381
imp 15425 89
imp 15426 89
imp 15424 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 15423 15441
imp 15442 89
imp 15419 15443
imp 15444 89
imp 15418 191
imp 9537 1406
imp 15447 89
imp 15448 89
imp 15424 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
imp 15423 15463
imp 15464 89
imp 15446 15465
imp 15466 89
imp 15467 104
imp 15445 15468
all 15469
all 15470
spec 1432 17 4264
spec 15471 17 15472
spec 15414 5 15473
spec 15358 51 15474
imp 1472 1467
= 2743 127
imp 2676 14170
imp 15478 89
imp 15479 89
imp 15477 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 710 15494
imp 15495 89
imp 15476 15496
imp 15497 89
subst 15498 112 17 4264 4264
mp 15303 15475 15499
spec 2996 17 4264
mp 15281 15500 15501
refl 5
law 15503
subst 1652 5 51 15502 15504
imp 2889 191
imp 2823 15506
imp 13988 191
imp 13961 15508
all 15509
spec 1300 112 4264
spec 15510 168 15511
spec 15507 1 15512
= 7 636
imp 15514 89
all 15515
imp 15516 89
subst 14132 112 17 4264 14134
spec 92 168 4264
subst 15517 17 112 15518 15519
mp 3001 15513 15520
mp 3067 15521 4264
subst 2593 1 0 15522 4271
add0 51
law 15524
subst 4617 0 1 15523 15525
subst 15247 51 5 15505 15526
refl 8
law 15528
subst 15246 8 51 15527 15529
imp 15517 2649
= 2829 127
imp 2865 2706
imp 15533 89
imp 15534 89
imp 2676 15535
imp 15536 89
imp 15537 89
imp 15532 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
imp 14704 15552
imp 15553 89
imp 15531 15554
imp 15555 89
= 380 193
refl 168
law 15558
subst 15557 17 112 15518 15559
spec 2996 168 4264
subst 15556 168 380 15560 15561
subst 15245 51 8 15530 15562
mp 3126 4264 15563
intro 15564
mp 14698 15223 15565
intro 15566
dne 15567
mp 3126 4264 15568
intro 15569
= 13 0
imp 2737 191
imp 2771 13904
imp 15573 89
imp 15574 89
imp 2744 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 2742 15589
imp 15590 89
imp 15572 15591
imp 15592 89
imp 15593 191
imp 2737 15594
spec 15510 17 15511
spec 15595 5 15596
mp 1305 15597 4264
mp 1402 15598 4264
subst 1652 5 0 15599 15504
= 2 0
= 113 380
imp 15602 89
all 15603
imp 15604 89
imp 710 14712
imp 2737 15606
= 9371 5
imp 15608 89
all 15609
imp 15610 89
imp 108 15611
imp 13961 15612
all 15613
spec 125 380 4264
spec 15614 17 15615
spec 15607 168 15616
mp 1305 15617 4264
spec 102 17 4264
mp 15605 15618 15619
mp 3001 15513 15620
mp 3067 15621 4264
subst 2593 1 0 15622 4271
add0 0
law 15624
subst 15601 0 1 15623 15625
subst 15571 0 5 15600 15626
subst 15246 8 0 15627 15529
= 2890 5
imp 15629 89
all 15630
imp 15631 89
imp 15632 2602
= 8 638
imp 15634 89
all 15635
imp 15636 89
= 1672 1222
imp 2931 2612
imp 15639 89
imp 15640 89
imp 15638 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 15637 15655
imp 15656 89
imp 15633 15657
imp 15658 89
imp 15632 15659
spec 2635 380 4264
spec 15660 168 15661
= 2890 6
imp 15663 89
all 15664
imp 15665 89
imp 14712 15666
spec 175 380 4264
spec 15667 17 15668
mp 1305 15669 4264
mp 3072 15662 15670
subst 15245 0 8 15628 15671
mp 3126 4264 15672
intro 15673
mp 14696 15570 15674
intro 15675
dne 15676
intro 15677
intro 15678
gen 15679
gen 15680
gen 15681
gen 15682
mp 3132 14695 15683
intro 15684
spec 892 1 4264
= 169 17
imp 15687 89
all 15688
imp 15689 89
imp 15690 2649
= 25 17
imp 15692 89
all 15693
imp 15694 89
= 1177 446
imp 1249 2706
imp 15697 89
imp 15698 89
imp 1697 15699
imp 15700 89
imp 15701 89
imp 15696 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15695 15716
imp 15717 89
imp 15691 15718
imp 15719 89
* 52 51
= 15721 1
+ 5 0
= 15723 5
+ 17 0
= 15725 17
= 2701 5
imp 15727 15281
imp 917 15728
imp 1016 15729
imp 1016 15730
imp 15726 15731
+ 112 0
= 15733 112
= 1046 1121
imp 15735 89
all 15736
imp 15737 89
+ 1126 446
= 17 15739
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
imp 15738 15744
imp 15745 89
imp 15746 89
imp 1119 15747
imp 15748 89
imp 15749 89
imp 258 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 2009 89
imp 1119 15759
imp 15760 89
imp 15761 89
imp 258 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15307 2649
imp 2795 2706
imp 15772 89
imp 15773 89
imp 1348 15774
imp 15775 89
imp 15776 89
imp 15313 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 15312 15791
imp 15792 89
imp 15771 15793
imp 15794 89
imp 2702 15795
imp 917 15796
imp 15770 15797
imp 15758 15798
imp 15734 15799
all 15800
+ 127 0
= 15802 127
imp 15362 2649
imp 4858 2706
imp 15805 89
imp 15806 89
imp 2771 15807
imp 15808 89
imp 15809 89
imp 15368 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
imp 15367 15824
imp 15825 89
imp 15804 15826
imp 15827 89
imp 2702 15828
imp 917 15829
imp 1731 15830
imp 2676 15831
imp 15803 15832
all 15833
all 15834
= 9371 590
imp 15836 89
all 15837
imp 15838 89
imp 15839 2649
= 1030 590
imp 15841 89
all 15842
imp 15843 89
= 1035 798
imp 1112 2706
imp 15846 89
imp 15847 89
imp 9537 15848
imp 15849 89
imp 15850 89
imp 15845 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15844 15865
imp 15866 89
imp 15840 15867
imp 15868 89
imp 2702 15869
imp 1146 15870
imp 1249 15871
imp 1697 15872
imp 15696 15873
all 15874
all 15875
all 15876
= 1023 597
imp 15878 89
all 15879
imp 15880 89
imp 15881 1028
= 3719 597
imp 15883 89
all 15884
imp 15885 89
= 3724 1036
imp 3773 1152
imp 15888 89
imp 15889 89
imp 1075 15890
imp 15891 89
imp 15892 89
imp 15887 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
imp 15886 15907
imp 15908 89
imp 15882 15909
imp 15910 89
imp 1251 15911
imp 1146 15912
imp 1372 15913
imp 1214 15914
imp 15257 15915
all 15916
all 15917
all 15918
all 15919
= 3225 590
imp 15921 89
all 15922
imp 15923 89
imp 15924 1028
= 1030 765
imp 15926 89
all 15927
imp 15928 89
= 1035 1179
imp 3749 1155
imp 15931 89
imp 15932 89
imp 15930 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15929 15947
imp 15948 89
imp 15925 15949
imp 15950 89
imp 1251 15951
imp 1146 15952
imp 1249 15953
imp 1348 15954
imp 13833 15955
all 15956
all 15957
all 15958
all 15959
all 15960
spec 2647 5 4264
spec 15961 5 15962
spec 15920 51 15963
spec 15877 0 15964
spec 15835 1 15965
spec 15801 1 15966
spec 15732 51 15967
add0 5
law 15969
mp 15724 15968 15970
mp 847 15971 4264
mp 847 15972 4264
mp 312 15973 4264
* 3979 51
= 15975 1
spec 53 1 4264
= 15975 52
refl 15721
law 15979
subst 15978 52 1 15977 15980
subst 15976 52 1 15977 15981
mp 15722 15974 15982
mp 15720 4264 15983
intro 15984
gen 15985
mp 891 15686 15986
intro 15987
dne 15988
gen 15989
mp 2997 15685 15990
intro 15991
= 740 1224
imp 15993 89
all 15994
imp 15995 89
+ 1229 112
= 17 15997
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 15996 16002
imp 16003 89
imp 16004 89
imp 1221 16005
imp 16006 89
imp 16007 89
imp 258 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
all 16017
spec 892 127 4264
imp 14862 14094
imp 14325 14107
imp 16021 89
imp 16022 89
imp 14039 16023
imp 16024 89
imp 16025 89
imp 14869 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 14868 16040
imp 16041 89
imp 16020 16042
imp 16043 89
+ 112 17
= 16045 0
imp 14968 16046
+ 597 590
* 59 16048
= 16049 17
imp 16050 89
imp 1146 16051
imp 16052 89
imp 16053 89
imp 14940 16054
imp 16055 89
imp 16056 89
imp 14396 16057
imp 16058 89
imp 16059 89
imp 14974 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 14973 16074
imp 16075 89
imp 16047 16076
imp 16077 89
imp 15067 13708
+ 765 597
* 59 16080
= 16081 17
imp 16082 89
imp 1146 16083
imp 16084 89
imp 16085 89
imp 15039 16086
imp 16087 89
imp 16088 89
imp 14528 16089
imp 16090 89
imp 16091 89
imp 15073 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 15072 16106
imp 16107 89
imp 16079 16108
imp 16109 89
* 638 1
* 1120 16111
* 16112 1672
* 1022 17
= 16113 16114
* 1222 112
s 16116
+ 16117 1
= 16118 14602
imp 16119 89
all 16120
imp 16121 89
+ 14607 16116
= 17 16123
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 16122 16128
imp 16129 89
imp 16130 89
imp 14600 16131
imp 16132 89
imp 16133 89
imp 258 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
* 1187 127
s 16143
+ 16144 1
= 16145 3018
imp 16146 89
all 16147
imp 16148 89
+ 3023 16143
= 17 16150
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 16149 16155
imp 16156 89
imp 16157 89
imp 3015 16158
imp 16159 89
imp 16160 89
imp 258 16161
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
* 1321 446
s 16170
+ 16171 1
= 16172 2840
imp 16173 89
all 16174
imp 16175 89
+ 2845 16170
= 17 16177
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 16176 16182
imp 16183 89
imp 16184 89
imp 2837 16185
imp 16186 89
imp 16187 89
imp 258 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
all 16194
imp 16195 89
+ 848 638
= 16197 1022
+ 1022 848
= 16199 1222
* 2186 590
s 16201
+ 16202 1
= 16203 2906
imp 16204 89
all 16205
imp 16206 89
+ 2911 16201
= 17 16208
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16207 16213
imp 16214 89
imp 16215 89
imp 2903 16216
imp 16217 89
imp 16218 89
imp 258 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 3616 89
imp 3015 16228
imp 16229 89
imp 16230 89
imp 258 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
* 16114 1
* 16240 2932
= 16241 16116
= 15135 1222
imp 16243 89
all 16244
imp 16245 89
= 2932 0
imp 16246 16247
= 3225 1187
imp 16249 89
all 16250
imp 16251 89
+ 2186 112
= 16253 1085
= 637 14503
imp 16255 89
all 16256
imp 16257 89
+ 14508 127
= 17 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 16258 16264
imp 16265 89
imp 16266 89
imp 14500 16267
imp 16268 89
imp 16269 89
imp 258 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
+ 798 765
* 59 16279
= 16280 17
imp 16281 89
imp 1146 16282
imp 16283 89
imp 16284 89
imp 16278 16285
imp 16286 89
imp 16287 89
imp 15180 16288
imp 16289 89
imp 16290 89
imp 16254 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16252 16305
imp 16306 89
imp 16248 16307
imp 16308 89
imp 16242 16309
imp 16239 16310
imp 16196 16311
imp 16227 16312
imp 16200 16313
+ 1222 1022
= 16315 1187
* 1085 597
s 16317
+ 16318 1
= 16319 14014
imp 16320 89
all 16321
imp 16322 89
+ 14019 16317
= 17 16324
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 16323 16329
imp 16330 89
imp 16331 89
imp 14011 16332
imp 16333 89
imp 16334 89
imp 258 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 5180 89
imp 2837 16344
imp 16345 89
imp 16346 89
imp 258 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
= 14102 16143
+ 2838 1
= 16357 1187
imp 16358 89
all 16359
imp 16360 89
= 14101 0
imp 16361 16362
= 3282 1321
imp 16364 89
all 16365
imp 16366 89
+ 1085 112
= 16368 1048
= 169 10044
imp 16370 89
all 16371
imp 16372 89
imp 16373 297
all 16374
all 16375
s 4383
* 16377 5
s 16378
= 1046 16379
imp 16380 89
all 16381
imp 16382 89
* 1 16379
+ 16384 446
= 17 16385
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 16383 16390
imp 16391 89
imp 16392 89
imp 16376 16393
imp 16394 89
imp 16395 89
imp 258 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
all 16402
imp 16403 89
= 637 15155
imp 16405 89
all 16406
imp 16407 89
+ 15160 127
= 17 16409
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 16408 16414
imp 16415 89
imp 16416 89
imp 15152 16417
imp 16418 89
imp 16419 89
imp 258 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
+ 1036 798
* 59 16429
= 16430 17
imp 16431 89
imp 1146 16432
imp 16433 89
imp 16434 89
imp 16428 16435
imp 16436 89
imp 16437 89
imp 16404 16438
imp 16439 89
imp 16440 89
imp 16369 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 16367 16455
imp 16456 89
imp 16363 16457
imp 16458 89
imp 16356 16459
imp 16355 16460
imp 14325 16461
imp 16343 16462
imp 16316 16463
all 16464
+ 1187 1222
= 16466 1321
= 740 2906
imp 16468 89
all 16469
imp 16470 89
+ 2911 112
= 17 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16471 16477
imp 16478 89
imp 16479 89
imp 2903 16480
imp 16481 89
imp 16482 89
imp 258 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
+ 2904 1
= 16492 1321
imp 16493 89
all 16494
imp 16495 89
= 16048 0
imp 16496 16497
= 4363 2186
imp 16499 89
all 16500
imp 16501 89
+ 1048 112
= 16503 3333
= 169 6651
imp 16505 89
all 16506
imp 16507 89
imp 16508 297
all 16509
all 16510
s 4501
* 16512 5
s 16513
= 1046 16514
imp 16515 89
all 16516
imp 16517 89
* 1 16514
+ 16519 446
= 17 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16518 16525
imp 16526 89
imp 16527 89
imp 16511 16528
imp 16529 89
imp 16530 89
imp 258 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
= 637 16379
imp 16540 89
all 16541
imp 16542 89
+ 16384 127
= 17 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16543 16549
imp 16550 89
imp 16551 89
imp 16376 16552
imp 16553 89
imp 16554 89
imp 258 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
+ 1179 1036
* 59 16564
= 16565 17
imp 16566 89
imp 1146 16567
imp 16568 89
imp 16569 89
imp 16563 16570
imp 16571 89
imp 16572 89
imp 16539 16573
imp 16574 89
imp 16575 89
imp 16504 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16502 16590
imp 16591 89
imp 16498 16592
imp 16593 89
imp 16050 16594
imp 16491 16595
imp 14940 16596
imp 14396 16597
imp 16467 16598
all 16599
all 16600
+ 14012 1
= 16602 2186
imp 16603 89
all 16604
imp 16605 89
= 16080 0
imp 16606 16607
= 4487 1085
imp 16609 89
all 16610
imp 16611 89
+ 3333 112
= 16613 3298
imp 11613 297
all 16615
all 16616
= 1046 11619
imp 16618 89
all 16619
imp 16620 89
+ 11624 446
= 17 16622
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16621 16627
imp 16628 89
imp 16629 89
imp 16617 16630
imp 16631 89
imp 16632 89
imp 258 16633
imp 16634 89
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
= 637 16514
imp 16642 89
all 16643
imp 16644 89
+ 16519 127
= 17 16646
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
imp 16645 16651
imp 16652 89
imp 16653 89
imp 16511 16654
imp 16655 89
imp 16656 89
imp 258 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
+ 1084 1179
* 59 16666
= 16667 17
imp 16668 89
imp 1146 16669
imp 16670 89
imp 16671 89
imp 16665 16672
imp 16673 89
imp 16674 89
imp 16641 16675
imp 16676 89
imp 16677 89
imp 16614 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16612 16692
imp 16693 89
imp 16608 16694
imp 16695 89
imp 16082 16696
imp 1146 16697
imp 15039 16698
imp 14528 16699
imp 15073 16700
all 16701
all 16702
all 16703
+ 14369 1
= 16705 1085
imp 16706 89
all 16707
imp 16708 89
imp 16709 1028
= 6650 1048
imp 16711 89
all 16712
imp 16713 89
+ 3298 112
= 16715 4383
imp 11678 297
all 16717
all 16718
= 1046 11684
imp 16720 89
all 16721
imp 16722 89
+ 11689 446
= 17 16724
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
imp 16723 16729
imp 16730 89
imp 16731 89
imp 16719 16732
imp 16733 89
imp 16734 89
imp 258 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
= 637 11619
imp 16744 89
all 16745
imp 16746 89
+ 11624 127
= 17 16748
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
imp 16747 16753
imp 16754 89
imp 16755 89
imp 16617 16756
imp 16757 89
imp 16758 89
imp 258 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16767 1152
imp 16768 89
imp 16769 89
imp 16743 16770
imp 16771 89
imp 16772 89
imp 16716 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16714 16787
imp 16788 89
imp 16710 16789
imp 16790 89
imp 1251 16791
imp 1146 16792
imp 16278 16793
imp 15180 16794
imp 16254 16795
all 16796
all 16797
all 16798
all 16799
= 1177 1048
+ 14501 1
= 16802 590
imp 16803 89
all 16804
imp 16805 89
imp 16806 1028
= 1030 3333
imp 16808 89
all 16809
imp 16810 89
= 1035 4501
imp 11728 297
all 16813
all 16814
= 1046 11734
imp 16816 89
all 16817
imp 16818 89
+ 11739 446
= 17 16820
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
imp 16819 16825
imp 16826 89
imp 16827 89
imp 16815 16828
imp 16829 89
imp 16830 89
imp 258 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 1155
imp 16840 89
imp 16841 89
imp 16812 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 16811 16856
imp 16857 89
imp 16807 16858
imp 16859 89
imp 1251 16860
imp 1146 16861
imp 1249 16862
imp 16404 16863
imp 16801 16864
all 16865
all 16866
all 16867
all 16868
all 16869
spec 2647 1022 4264
spec 16870 848 16871
spec 16800 1672 16872
spec 16704 638 16873
spec 16601 16114 16874
spec 16465 1120 16875
spec 16314 16111 16876
= 16199 1
+ 848 446
s 16879
+ 1022 590
s 16881
= 16882 193
refl 16880
law 16884
subst 16883 16879 597 4264 16885
+ 446 590
+ 51 16887
+ 51 16888
= 1 16882
= 16882 1
+ 16888 51
+ 590 597
+ 51 16893
+ 16894 51
= 16895 1
+ 16887 51
+ 51 16897
+ 16893 51
+ 51 16899
= 16900 313
= 16899 1
+ 51 590
+ 446 16903
+ 590 313
+ 51 1030
= 16905 16906
+ 597 8
+ 5 3719
= 16908 16909
all 16910
spec 34 446 4264
spec 16911 51 16912
spec 16907 590 16913
+ 590 51
+ 446 16915
+ 597 51
+ 590 16917
= 16918 1030
spec 13451 51 13452
refl 16916
law 16921
subst 16919 16915 16903 16920 16922
+ 16893 1
+ 590 3719
= 16924 16925
+ 597 5
+ 16927 1
= 16928 16908
all 16929
spec 23 446 4264
spec 16930 590 16931
spec 16926 51 16932
subst 16902 16916 16904 16923 16933
subst 16902 16904 16888 16914 16934
refl 16898
law 16936
subst 16901 16897 16888 16935 16937
+ 16894 1
+ 51 16924
= 16939 16940
+ 51 5
+ 16942 1
+ 51 8
= 16943 16944
all 16945
spec 23 51 4264
spec 16946 16887 16947
spec 16941 51 16948
subst 16896 16898 16889 16938 16949
s 16888
= 1 16895
+ 16888 0
s 16953
+ 16894 0
s 16955
= 16956 193
add0 16888
law 16958
refl 16954
law 16960
subst 16957 16953 16888 16959 16961
addS 16888 0
law 16963
subst 16896 16954 16951 16962 16964
refl 16892
law 16966
subst 16952 16892 16951 16965 16967
= 16881 1
+ 16903 446
+ 51 597
+ 16971 590
= 16972 1
+ 51 14101
+ 51 16048
= 16975 313
spec 13451 446 13452
refl 16974
law 16978
subst 16976 14101 16887 16977 16979
+ 16971 1
+ 51 3719
= 16981 16982
spec 16946 590 16947
spec 16983 446 16984
subst 16973 16974 16888 16980 16985
= 16881 13320
= 1022 1
= 1 16917
= 16917 1
s 4813
s 5004
= 16992 193
refl 16991
law 16994
subst 16993 4813 590 4815 16995
addS 590 0
law 16997
subst 16990 16991 848 16996 16998
refl 16915
law 17000
subst 16989 16915 848 16999 17001
subst 16988 16915 16903 16920 17002
refl 16879
law 17004
subst 16987 848 16903 17003 17005
subst 16969 16970 16888 16986 17006
subst 16883 16879 16888 17007 16885
subst 16891 16951 16892 16968 17008
subst 16891 16892 16889 16950 17009
subst 16890 16880 16889 17010 16885
+ 51 446
+ 16903 17012
+ 16971 16903
= 17014 1
+ 590 17012
+ 51 17016
+ 597 16903
+ 51 17018
= 17019 313
= 17018 1
+ 597 313
= 17022 16982
spec 13506 51 13507
spec 17023 446 17024
subst 17021 16974 16888 16980 17025
refl 17017
law 17027
subst 17020 17016 16888 17026 17028
spec 16983 17012 16984
subst 17015 17017 16889 17029 17030
+ 16903 638
+ 16971 848
= 17033 16981
= 848 1
+ 446 51
spec 13321 51 13322
= 1 16915
= 16915 1
+ 446 0
s 17040
= 16991 193
add0 446
law 17043
refl 17041
law 17045
subst 17042 17040 446 17044 17046
addS 446 0
law 17048
subst 17039 17041 638 17047 17049
refl 17036
law 17051
subst 17038 17036 638 17050 17052
subst 17035 17036 17012 17037 17053
refl 17032
law 17055
subst 17034 638 17012 17054 17056
+ 1 848
= 16199 17058
refl 16197
law 17060
subst 17059 848 16903 17003 17061
subst 16878 17032 17013 17057 17062
subst 16878 17013 16889 17031 17063
subst 16878 16889 16880 17011 17064
subst 16878 16880 1022 16886 17065
mp 16198 16877 17066
= 740 2188
imp 17068 89
all 17069
imp 17070 89
+ 2193 112
= 17 17072
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
imp 17071 17077
imp 17078 89
imp 17079 89
imp 2747 17080
imp 17081 89
imp 17082 89
imp 258 17083
imp 17084 89
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
all 17089
imp 17090 89
* 2186 112
s 17092
+ 17093 1
= 17094 2906
imp 17095 89
all 17096
imp 17097 89
+ 2911 17092
= 17 17099
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
imp 17098 17104
imp 17105 89
imp 17106 89
imp 2903 17107
imp 17108 89
imp 17109 89
imp 258 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17091 17118
spec 888 597 4264
spec 17119 17 17120
mp 1348 17121 4264
mp 16196 17067 17122
= 740 1323
imp 17124 89
all 17125
imp 17126 89
+ 1328 112
= 17 17128
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
imp 17127 17133
imp 17134 89
imp 17135 89
imp 1320 17136
imp 17137 89
imp 17138 89
imp 258 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
* 1321 112
s 17148
+ 17149 1
= 17150 2840
imp 17151 89
all 17152
imp 17153 89
+ 2845 17148
= 17 17155
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 17154 17160
imp 17161 89
imp 17162 89
imp 2837 17163
imp 17164 89
imp 17165 89
imp 258 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17147 17174
spec 888 590 4264
spec 17175 5 17176
mp 1372 17177 4264
mp 16169 17123 17178
imp 3402 89
imp 1186 17180
imp 17181 89
imp 17182 89
imp 258 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
* 1187 112
s 17192
+ 17193 1
= 17194 3018
imp 17195 89
all 17196
imp 17197 89
+ 3023 17192
= 17 17199
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 17198 17204
imp 17205 89
imp 17206 89
imp 3015 17207
imp 17208 89
imp 17209 89
imp 258 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
imp 17191 17218
spec 888 446 4264
spec 17219 1 17220
mp 16016 17221 4264
mp 16142 17179 17222
* 16114 1120
* 17224 2932
= 17225 1
* 5 16111
* 17227 127
* 848 17228
* 1120 1
* 17230 112
* 638 17231
+ 17229 17232
* 17 1120
* 17234 446
* 1022 17235
* 16114 5
* 17237 127
* 848 17238
+ 17236 17239
= 17240 1
* 848 17
* 638 17
+ 17242 17243
* 1022 112
* 848 112
+ 17245 17246
* 193 112
= 17247 17248
= 1 16881
subst 17250 16879 597 4264 17005
refl 597
law 17252
subst 11168 597 16879 17251 17253
= 17247 1
+ 12798 12954
+ 17 17256
+ 17 17257
* 16880 17
* 16882 112
= 1 17260
= 17260 1
* 16889 17
+ 51 16894
* 17264 112
= 17265 1
* 16888 17
+ 4683 17267
* 51 112
* 16894 112
+ 17269 17270
= 17271 1
+ 17 17267
+ 112 17270
= 17274 113
= 17270 1
* 16887 17
+ 4683 17277
* 16893 112
+ 17269 17279
= 17280 1
+ 17 17277
+ 112 17279
= 17283 113
= 17279 1
+ 12821 12790
+ 12823 13155
= 17287 1
+ 12798 12790
+ 12896 13155
+ 12896 1
= 17290 17291
= 12766 13177
spec 66 590 4264
spec 17293 17 17294
refl 17289
law 17296
subst 17292 12790 12954 17295 17297
+ 1 13155
= 17287 17299
refl 17286
law 17301
subst 17300 12821 12798 12829 17302
subst 17288 17289 17256 17298 17303
* 16893 1
+ 12756 12766
= 17305 17306
* 16927 1
+ 12766 59
= 17308 17309
all 17310
spec 80 446 4264
spec 17311 590 17312
spec 17307 17 17313
subst 17285 17286 17256 17304 17314
refl 17282
law 17316
subst 17284 17277 17256 17315 17317
+ 1 17279
= 17280 17319
spec 56 17 4264
refl 17278
law 17322
subst 17320 4683 17 17321 17323
subst 17281 17282 17257 17318 17324
* 16894 1
+ 55 17305
= 17326 17327
* 16942 1
+ 55 59
= 17329 17330
all 17331
spec 80 51 4264
spec 17332 16887 17333
spec 17328 17 17334
subst 17276 17278 17257 17325 17335
refl 17273
law 17337
subst 17275 17267 17257 17336 17338
+ 1 17270
= 17271 17340
refl 17268
law 17342
subst 17341 4683 17 17321 17343
subst 17272 17273 17258 17339 17344
* 17264 1
+ 55 17326
= 17346 17347
spec 17332 16888 17333
spec 17348 17 17349
subst 17266 17268 17258 17345 17350
= 17260 2399
refl 17259
law 17353
subst 17352 16880 16889 17010 17354
subst 17262 17263 17258 17351 17355
subst 17261 17259 17258 17356 17354
+ 17 12954
+ 17 12798
+ 17358 17359
+ 112 13001
+ 112 12896
+ 17361 17362
= 17363 1
+ 12954 17359
+ 17 17365
+ 13001 17362
+ 112 17367
= 17368 113
= 17367 1
+ 12954 12798
+ 17 17371
+ 13001 12896
+ 112 17373
= 17374 113
+ 13001 1
+ 1 13001
= 17376 17377
spec 15 12954 4264
spec 17378 12798 17379
refl 17372
law 17381
subst 17375 17371 17256 17380 17382
+ 13001 113
+ 112 17376
= 17384 17385
+ 13426 8
+ 5 13433
= 17387 17388
all 17389
spec 34 12954 4264
spec 17390 17 17391
spec 17386 12798 17392
subst 17370 17372 17257 17383 17393
refl 17366
law 17395
subst 17369 17365 17257 17394 17396
+ 17361 1
= 17398 17385
+ 127 5
+ 17400 1
+ 127 8
= 17401 17402
all 17403
spec 23 17 4264
spec 17404 12954 17405
spec 17399 17359 17406
subst 17364 17366 17258 17397 17407
+ 17358 17243
+ 17361 17246
= 17410 17398
= 17246 1
* 17012 17
* 16903 112
= 17414 1
+ 4683 12821
+ 17269 12823
= 17417 1
+ 17 12821
+ 112 12823
= 17420 113
refl 17419
law 17422
subst 17421 12821 12798 12829 17423
+ 1 12823
= 17417 17425
refl 17416
law 17427
subst 17426 4683 17 17321 17428
subst 17418 17419 17359 17424 17429
* 16903 1
+ 55 12756
= 17431 17432
spec 17332 446 17333
spec 17433 17 17434
subst 17415 17416 17359 17430 17435
= 17246 2399
refl 17243
law 17438
subst 17437 638 17012 17054 17439
subst 17412 17413 17359 17436 17440
refl 17409
law 17442
subst 17411 17243 17359 17441 17443
+ 1 17246
= 17247 17445
= 17245 1
* 16903 17
* 16971 112
= 17449 1
+ 4683 12790
+ 17269 13155
= 17452 1
+ 17 12790
+ 112 13155
= 17455 113
refl 17454
law 17457
subst 17456 12790 12954 17295 17458
= 17452 17299
refl 17451
law 17461
subst 17460 4683 17 17321 17462
subst 17453 17454 17358 17459 17463
* 16971 1
+ 55 12766
= 17465 17466
spec 17332 590 17333
spec 17467 17 17468
subst 17450 17451 17358 17464 17469
= 17245 2399
refl 17242
law 17472
subst 17471 848 16903 17003 17473
subst 17447 17448 17358 17470 17474
refl 17244
law 17476
subst 17446 17242 17358 17475 17477
subst 17255 17409 17360 17444 17478
subst 17255 17360 17258 17408 17479
subst 17255 17258 17259 17357 17480
subst 17249 16879 597 17254 17481
* 1022 1
+ 17483 17239
= 17484 17247
= 1 17235
+ 590 638
= 17487 597
imp 3717 1028
imp 3749 15890
imp 17490 89
imp 17491 89
imp 3725 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
imp 3723 17506
imp 17507 89
imp 17489 17508
imp 17509 89
imp 3286 1670
imp 3360 1737
imp 17512 89
imp 17513 89
imp 3325 17514
imp 17515 89
imp 17516 89
imp 3294 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
imp 3292 17531
imp 17532 89
imp 17511 17533
imp 17534 89
+ 597 848
= 17536 765
= 9371 2188
imp 17538 89
all 17539
imp 17540 89
+ 2193 590
= 17 17542
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 17541 17547
imp 17548 89
imp 17549 89
imp 2747 17550
imp 17551 89
imp 17552 89
imp 258 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
all 17559
imp 17560 89
* 70 446
= 17562 112
imp 16239 17563
imp 1348 17564
imp 17561 17565
imp 17537 17566
imp 17535 17567
imp 4367 4615
* 59 1036
= 17570 17
imp 17571 89
imp 1146 17572
imp 17573 89
imp 17574 89
imp 4434 17575
imp 17576 89
imp 17577 89
imp 4410 17578
imp 17579 89
imp 17580 89
imp 4375 17581
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
imp 4373 17595
imp 17596 89
imp 17569 17597
imp 17598 89
+ 765 1022
= 17600 798
= 1023 1087
imp 17602 89
all 17603
imp 17604 89
+ 1092 597
= 17 17606
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
imp 17605 17611
imp 17612 89
imp 17613 89
imp 1083 17614
imp 17615 89
imp 17616 89
imp 258 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
= 3361 127
imp 16355 17626
imp 4858 17627
imp 17625 17628
imp 17601 17629
imp 17599 17630
all 17631
= 4487 1036
imp 17633 89
all 17634
imp 17635 89
imp 17636 4780
+ 1036 1
= 17638 1179
imp 17639 89
all 17640
imp 17641 89
+ 1047 112
= 17643 1076
= 637 4385
imp 17645 89
all 17646
imp 17647 89
+ 4390 127
= 17 17649
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 17648 17654
imp 17655 89
imp 17656 89
imp 4382 17657
imp 17658 89
imp 17659 89
imp 258 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
* 59 1179
= 17669 17
imp 17670 89
imp 1146 17671
imp 17672 89
imp 17673 89
imp 17668 17674
imp 17675 89
imp 17676 89
imp 4528 17677
imp 17678 89
imp 17679 89
imp 17644 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 17642 17694
imp 17695 89
imp 17637 17696
imp 17697 89
+ 798 1222
= 17699 1036
imp 16491 4307
imp 1112 17701
imp 1075 17702
imp 17700 17703
imp 17698 17704
all 17705
all 17706
= 6650 1179
imp 17708 89
all 17709
imp 17710 89
imp 17711 4973
+ 1179 1
= 17713 1084
imp 17714 89
all 17715
imp 17716 89
+ 1076 112
= 17718 1038
imp 3470 297
all 17720
all 17721
= 1046 11649
imp 17723 89
all 17724
imp 17725 89
+ 11654 446
= 17 17727
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 17726 17732
imp 17733 89
imp 17734 89
imp 17722 17735
imp 17736 89
imp 17737 89
imp 258 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
= 637 4503
imp 17747 89
all 17748
imp 17749 89
+ 4508 127
= 17 17751
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 17750 17756
imp 17757 89
imp 17758 89
imp 4500 17759
imp 17760 89
imp 17761 89
imp 258 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 17770 9214
imp 17771 89
imp 17772 89
imp 17746 17773
imp 17774 89
imp 17775 89
imp 17719 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 17717 17790
imp 17791 89
imp 17712 17792
imp 17793 89
imp 1146 1148
imp 3773 17795
imp 3749 17796
imp 3725 17797
imp 17794 17798
all 17799
all 17800
all 17801
= 7695 1084
imp 17803 89
all 17804
imp 17805 89
imp 17806 1028
+ 1084 1
= 17808 1047
imp 17809 89
all 17810
imp 17811 89
+ 1038 112
= 17813 2045
imp 4048 297
all 17815
all 17816
= 1046 6653
imp 17818 89
all 17819
imp 17820 89
+ 6658 446
= 17 17822
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 17821 17827
imp 17828 89
imp 17829 89
imp 17817 17830
imp 17831 89
imp 17832 89
imp 258 17833
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
= 637 11649
imp 17842 89
all 17843
imp 17844 89
+ 11654 127
= 17 17846
imp 17847 89
all 17848
imp 17849 89
imp 17850 89
imp 17845 17851
imp 17852 89
imp 17853 89
imp 17722 17854
imp 17855 89
imp 17856 89
imp 258 17857
imp 17858 89
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
all 17863
imp 17864 89
imp 17865 1152
imp 17866 89
imp 17867 89
imp 17841 17868
imp 17869 89
imp 17870 89
imp 17814 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 17812 17885
imp 17886 89
imp 17807 17887
imp 17888 89
imp 3360 1252
imp 3325 17890
imp 3294 17891
imp 17889 17892
all 17893
all 17894
all 17895
all 17896
= 8026 590
imp 17898 89
all 17899
imp 17900 89
imp 17901 1028
= 1030 1076
imp 17903 89
all 17904
imp 17905 89
= 1035 2070
= 1046 6990
imp 17908 89
all 17909
imp 17910 89
+ 6995 446
= 17 17912
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 17911 17917
imp 17918 89
imp 17919 89
imp 9153 17920
imp 17921 89
imp 17922 89
imp 258 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 1155
imp 17932 89
imp 17933 89
imp 17907 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17906 17948
imp 17949 89
imp 17902 17950
imp 17951 89
= 1177 1047
imp 4410 1253
imp 17953 17954
imp 17952 17955
all 17956
all 17957
all 17958
all 17959
all 17960
spec 1262 597 4264
spec 17961 590 17962
spec 17897 127 17963
spec 17802 638 17964
spec 17707 17 17965
spec 17632 5 17966
spec 17568 16111 17967
mp 17510 17968 4264
= 17536 1
subst 17250 16879 16888 17007 17005
= 17536 3719
refl 17487
law 17973
subst 17972 638 17012 17054 17974
subst 17970 17016 16888 17026 17975
subst 17970 16888 16879 17971 17976
subst 17970 16879 597 4264 17977
mp 17488 17969 17978
mp 1348 17979 4264
mp 1372 17980 4264
mp 16142 17981 17222
refl 17228
law 17983
subst 17486 17228 17 17982 17984
* 848 1
+ 17245 17986
= 17987 17247
= 1 17238
= 16879 597
imp 15008 1595
imp 15039 4311
imp 17992 89
imp 17993 89
imp 3749 17994
imp 17995 89
imp 17996 89
imp 15015 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 15013 18011
imp 18012 89
imp 17991 18013
imp 18014 89
= 3282 1222
imp 18016 89
all 18017
imp 18018 89
imp 18019 1028
= 3225 798
imp 18021 89
all 18022
imp 18023 89
= 16253 1084
imp 16278 1152
imp 18026 89
imp 18027 89
imp 3325 18028
imp 18029 89
imp 18030 89
imp 18025 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18024 18045
imp 18046 89
imp 18020 18047
imp 18048 89
= 16881 765
* 16240 127
= 18051 112
imp 17191 18052
imp 16196 18053
imp 17561 18054
imp 18050 18055
imp 18049 18056
= 4363 1187
imp 18058 89
all 18059
imp 18060 89
imp 18061 1670
= 3282 1036
imp 18063 89
all 18064
imp 18065 89
= 16368 1047
imp 16428 1737
imp 18068 89
imp 18069 89
imp 4410 18070
imp 18071 89
imp 18072 89
imp 18067 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18066 18087
imp 18088 89
imp 18062 18089
imp 18090 89
+ 1222 597
= 18092 798
= 1373 127
imp 17147 18094
imp 14325 18095
imp 17625 18096
imp 18093 18097
imp 18091 18098
all 18099
= 4487 1321
imp 18101 89
all 18102
imp 18103 89
imp 18104 4615
= 4363 1179
imp 18106 89
all 18107
imp 18108 89
= 16503 1076
imp 16563 17575
imp 18111 89
imp 18112 89
imp 4528 18113
imp 18114 89
imp 18115 89
imp 18110 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18109 18130
imp 18131 89
imp 18105 18132
imp 18133 89
+ 1187 765
= 18135 1036
imp 17091 3362
imp 14940 18137
imp 1075 18138
imp 18136 18139
imp 18134 18140
all 18141
all 18142
= 6650 2186
imp 18144 89
all 18145
imp 18146 89
imp 18147 4780
= 4487 1084
imp 18149 89
all 18150
imp 18151 89
= 16613 1038
imp 16665 17674
imp 18154 89
imp 18155 89
imp 17746 18156
imp 18157 89
imp 18158 89
imp 18153 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
imp 18152 18173
imp 18174 89
imp 18148 18175
imp 18176 89
imp 1146 4307
imp 15039 18178
imp 3749 18179
imp 15015 18180
imp 18177 18181
all 18182
all 18183
all 18184
= 7695 1085
imp 18186 89
all 18187
imp 18188 89
imp 18189 1028
= 6650 1047
imp 18191 89
all 18192
imp 18193 89
= 16715 2045
imp 17841 16770
imp 18196 89
imp 18197 89
imp 18195 18198
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18194 18212
imp 18213 89
imp 18190 18214
imp 18215 89
imp 16278 1252
imp 3325 18217
imp 18025 18218
imp 18216 18219
all 18220
all 18221
all 18222
all 18223
spec 17961 848 17962
spec 18224 112 18225
spec 18185 446 18226
spec 18143 17 18227
spec 18100 1120 18228
spec 18057 1 18229
mp 18015 18230 4264
mp 17990 18231 4264
mp 1348 18232 4264
mp 16169 18233 17178
mp 16016 18234 4264
refl 17231
law 18236
subst 17989 17231 17 18235 18237
subst 17988 17 17231 18238 17477
subst 17485 17 17228 17985 18239
subst 17241 17244 16114 17482 18240
* 1 2508
* 5 2442
* 1 18243
* 446 590
* 112 18245
* 5 18246
* 1 18247
* 1 12897
* 5 127
* 1 18250
* 127 446
* 5 18252
* 1 18253
* 127 18245
* 5 18255
* 1 18256
* 127 590
* 5 18258
* 1 18259
+ 18257 18260
+ 18254 18261
+ 18251 18262
+ 18249 18263
+ 18248 18264
+ 18244 18265
+ 18242 18266
= 1 17240
+ 18248 18249
+ 18244 18269
+ 18242 18270
+ 18263 18271
* 17 18245
* 5 18273
* 590 597
* 446 18275
* 17 18276
* 5 18277
* 446 597
* 17 18279
* 5 18280
+ 18278 18281
+ 18274 18282
+ 12948 18283
* 5 12949
* 17 18258
* 5 18286
* 127 18275
* 17 18288
* 5 18289
* 127 597
* 17 18291
* 5 18292
+ 18290 18293
+ 18287 18294
+ 18285 18295
+ 18284 18296
= 18297 1
+ 18249 18262
+ 18248 18299
+ 18244 18300
+ 18242 18301
+ 18251 18302
+ 18293 18283
+ 18290 18304
+ 18287 18305
+ 18285 18306
+ 12948 18307
= 18308 1
+ 18251 18301
+ 18242 18310
+ 12948 18306
+ 18285 18312
+ 18285 1
= 18313 18314
= 18312 1
+ 18251 18300
+ 18244 18317
+ 12948 18305
+ 18287 18319
+ 18287 1
= 18320 18321
= 18319 1
+ 18251 18299
+ 18248 18324
+ 12948 18304
+ 18290 18326
+ 18290 1
= 18327 18328
+ 18293 1
+ 12948 18330
+ 12948 1
+ 18293 18332
= 18331 18333
+ 12964 8
+ 5 12966
= 18335 18336
all 18337
spec 34 18251 4264
spec 18338 18249 18339
spec 18334 18262 18340
refl 18325
law 18342
subst 18329 18324 18264 18341 18343
+ 12948 18328
+ 18290 18332
= 18345 18346
spec 18338 18248 18339
spec 18347 18299 18348
subst 18323 18325 18265 18344 18349
refl 18318
law 18351
subst 18322 18317 18265 18350 18352
+ 12948 18321
+ 18287 18332
= 18354 18355
spec 18338 18244 18339
spec 18356 18300 18357
subst 18316 18318 18266 18353 18358
refl 18311
law 18360
subst 18315 18310 18266 18359 18361
+ 12948 18314
+ 18285 18332
= 18363 18364
spec 18338 18242 18339
spec 18365 18301 18366
subst 18309 18311 18267 18362 18367
+ 18262 18271
+ 18251 18369
+ 18283 18296
+ 12948 18371
= 18372 18332
= 18371 1
+ 18249 18261
+ 18248 18375
+ 18244 18376
+ 18242 18377
+ 18254 18378
+ 18293 18282
+ 18290 18380
+ 18287 18381
+ 18285 18382
+ 18274 18383
= 18384 1
+ 18254 18377
+ 18242 18386
+ 18274 18382
+ 18285 18388
= 18389 18314
= 18388 1
+ 18254 18376
+ 18244 18392
+ 18274 18381
+ 18287 18394
= 18395 18321
= 18394 1
+ 18254 18375
+ 18248 18398
+ 18274 18380
+ 18290 18400
= 18401 18328
+ 18274 18330
+ 18274 1
+ 18293 18404
= 18403 18405
* 112 18275
* 17 18407
+ 18408 8
+ 18408 1
+ 5 18410
= 18409 18411
all 18412
spec 34 18254 4264
spec 18413 18249 18414
spec 18406 18261 18415
refl 18399
law 18417
subst 18402 18398 18299 18416 18418
+ 18274 18328
+ 18290 18404
= 18420 18421
spec 18413 18248 18414
spec 18422 18375 18423
subst 18397 18399 18300 18419 18424
refl 18393
law 18426
subst 18396 18392 18300 18425 18427
+ 18274 18321
+ 18287 18404
= 18429 18430
spec 18413 18244 18414
spec 18431 18376 18432
subst 18391 18393 18301 18428 18433
refl 18387
law 18435
subst 18390 18386 18301 18434 18436
+ 18274 18314
+ 18285 18404
= 18438 18439
spec 18413 18242 18414
spec 18440 18377 18441
subst 18385 18387 18302 18437 18442
+ 18261 18271
+ 18254 18444
+ 18282 18296
+ 18274 18446
= 18447 18404
= 18446 1
+ 18249 18260
+ 18248 18450
+ 18244 18451
+ 18242 18452
+ 18257 18453
+ 18293 18281
+ 18290 18455
+ 18287 18456
+ 18285 18457
+ 18278 18458
= 18459 1
+ 18257 18452
+ 18242 18461
+ 18278 18457
+ 18285 18463
= 18464 18314
= 18463 1
+ 18257 18451
+ 18244 18467
+ 18278 18456
+ 18287 18469
= 18470 18321
= 18469 1
+ 18257 18450
+ 18248 18473
+ 18278 18455
+ 18290 18475
= 18476 18328
+ 18278 18330
+ 18278 1
+ 18293 18479
= 18478 18480
* 597 765
* 590 18482
* 112 18483
* 17 18484
+ 18485 8
+ 18485 1
+ 5 18487
= 18486 18488
all 18489
spec 34 18257 4264
spec 18490 18249 18491
spec 18481 18260 18492
refl 18474
law 18494
subst 18477 18473 18375 18493 18495
+ 18278 18328
+ 18290 18479
= 18497 18498
spec 18490 18248 18491
spec 18499 18450 18500
subst 18472 18474 18376 18496 18501
refl 18468
law 18503
subst 18471 18467 18376 18502 18504
+ 18278 18321
+ 18287 18479
= 18506 18507
spec 18490 18244 18491
spec 18508 18451 18509
subst 18466 18468 18377 18505 18510
refl 18462
law 18512
subst 18465 18461 18377 18511 18513
+ 18278 18314
+ 18285 18479
= 18515 18516
spec 18490 18242 18491
spec 18517 18452 18518
subst 18460 18462 18378 18514 18519
+ 18260 18271
+ 18257 18521
+ 18281 18296
+ 18278 18523
= 18524 18479
= 18523 1
+ 18260 18270
+ 18242 18527
+ 18281 18295
+ 18285 18529
= 18530 18314
= 18529 1
+ 18260 18269
+ 18244 18533
+ 18281 18294
+ 18287 18535
= 18536 18321
= 18535 1
+ 18260 18249
+ 18248 18539
+ 18281 18293
+ 18290 18541
= 18542 18328
+ 18281 1
+ 1 18281
= 18544 18545
spec 15 18260 4264
spec 18546 18249 18547
refl 18540
law 18549
subst 18543 18539 18450 18548 18550
+ 18281 18328
+ 18290 18544
= 18552 18553
* 590 765
* 112 18555
* 17 18556
+ 18557 8
+ 18557 1
+ 5 18559
= 18558 18560
all 18561
spec 34 18260 4264
spec 18562 18248 18563
spec 18554 18249 18564
subst 18538 18540 18451 18551 18565
refl 18534
law 18567
subst 18537 18533 18451 18566 18568
+ 18281 18321
+ 18287 18544
= 18570 18571
spec 18562 18244 18563
spec 18572 18269 18573
subst 18532 18534 18452 18569 18574
refl 18528
law 18576
subst 18531 18527 18452 18575 18577
+ 18281 18314
+ 18285 18544
= 18579 18580
spec 18562 18242 18563
spec 18581 18270 18582
subst 18526 18528 18453 18578 18583
refl 18522
law 18585
subst 18525 18521 18453 18584 18586
+ 18282 1
+ 18278 18544
= 18588 18589
+ 18485 5
+ 18591 1
= 18592 18486
all 18593
spec 23 18257 4264
spec 18594 18260 18595
spec 18590 18271 18596
subst 18449 18522 18454 18587 18597
subst 18449 18454 18378 18520 18598
refl 18445
law 18600
subst 18448 18444 18378 18599 18601
+ 18283 1
+ 18274 18588
= 18603 18604
+ 18408 5
+ 18606 1
= 18607 18409
all 18608
spec 23 18254 4264
spec 18609 18261 18610
spec 18605 18271 18611
subst 18374 18445 18379 18602 18612
subst 18374 18379 18302 18443 18613
refl 18370
law 18615
subst 18373 18369 18302 18614 18616
+ 18284 1
+ 12948 18603
= 18618 18619
+ 12964 5
+ 18621 1
= 18622 18335
all 18623
spec 23 18251 4264
spec 18624 18262 18625
spec 18620 18271 18626
subst 18298 18370 18303 18617 18627
subst 18298 18303 18267 18368 18628
+ 18263 17232
+ 18284 17239
= 18631 18618
= 17239 1
+ 18242 18249
* 17012 18634
+ 18285 18293
* 16903 18636
= 18637 1
+ 18244 18248
+ 18634 18639
+ 18287 18290
+ 18636 18641
= 18642 1
+ 18249 18639
+ 18242 18644
+ 18293 18641
+ 18285 18646
= 18647 18314
= 18646 1
+ 18249 18248
+ 18244 18650
+ 18293 18290
+ 18287 18652
= 18653 18321
+ 1 18293
= 18330 18655
spec 15 18249 4264
spec 18656 18248 18657
refl 18651
law 18659
subst 18654 18650 18269 18658 18660
+ 18293 18321
+ 18287 18330
= 18662 18663
* 446 765
* 112 18665
* 17 18666
+ 18667 8
+ 18667 1
+ 5 18669
= 18668 18670
all 18671
spec 34 18249 4264
spec 18672 18244 18673
spec 18664 18248 18674
subst 18649 18651 18270 18661 18675
refl 18645
law 18677
subst 18648 18644 18270 18676 18678
+ 18636 1
+ 18285 18330
= 18680 18681
* 17 2442
+ 18683 5
+ 18684 1
+ 18683 8
= 18685 18686
all 18687
spec 23 18242 4264
spec 18688 18249 18689
spec 18682 18639 18690
subst 18643 18645 18271 18679 18691
* 51 18634
* 446 18634
+ 18693 18694
* 51 18636
* 590 18636
+ 18696 18697
= 18698 1
+ 18634 18694
+ 18636 18697
= 18701 18680
= 18697 1
* 446 18242
* 446 18249
+ 18704 18705
* 590 18285
* 590 18293
+ 18707 18708
= 18709 1
+ 18244 18705
+ 18287 18708
= 18712 18321
= 18708 1
* 446 12897
* 1 18715
* 590 18292
* 5 18717
= 18718 59
= 18717 1
* 446 12896
* 5 18721
* 590 18291
* 17 18723
= 18724 70
= 18723 1
* 2442 590
* 18258 1
* 127 12756
= 18728 18729
* 3138 1
* 446 59
= 18731 18732
all 18733
spec 86 112 4264
spec 18734 446 18735
spec 18730 590 18736
* 1619 590
* 3269 597
= 18739 13177
spec 12827 112 12828
refl 18738
law 18742
subst 18740 1619 2442 18741 18743
= 1 18739
* 3269 1
* 590 12545
= 18746 18747
spec 12855 112 12856
spec 18748 590 18749
subst 18745 18738 18721 18750 18743
subst 18726 18738 18727 18744 18751
subst 18726 18727 18246 18737 18752
refl 18722
law 18754
subst 18725 18721 18246 18753 18755
* 4741 12896
spec 12985 12896 12991
* 3138 12896
* 12790 18291
* 1 18291
= 18760 18761
refl 18759
law 18763
subst 18762 3138 4741 13019 18764
= 1 18760
spec 13049 12896 13050
subst 18766 18759 18715 18767 18764
subst 18720 18759 18757 18765 18768
subst 18720 18757 18722 18758 18769
subst 18720 18722 18247 18756 18770
refl 18716
law 18772
subst 18719 18715 18247 18771 18773
* 12833 12897
spec 12837 12897 12839
* 3140 12897
* 12596 18292
* 1 18292
= 18778 18779
refl 18777
law 18781
subst 18780 3140 12833 12844 18782
= 1 18778
spec 12851 12897 12857
subst 18784 18777 18705 18785 18782
subst 18714 18777 18775 18783 18786
subst 18714 18775 18716 18776 18787
subst 18714 18716 18248 18774 18788
refl 18711
law 18790
subst 18713 18705 18248 18789 18791
+ 1 18708
= 18709 18793
= 18707 1
* 446 2508
* 1 18796
* 590 12949
* 5 18798
= 18799 59
= 18798 1
* 5 1619
* 17 3269
= 18803 70
refl 18802
law 18805
subst 18804 1619 2442 18741 18806
* 4741 112
spec 12985 112 12991
* 3138 112
* 12790 127
= 18811 12876
refl 18810
law 18813
subst 18812 3138 4741 13019 18814
= 1 18811
spec 13049 112 13050
subst 18816 18810 18796 18817 18814
subst 18801 18810 18808 18815 18818
subst 18801 18808 18802 18809 18819
subst 18801 18802 18243 18807 18820
refl 18797
law 18822
subst 18800 18796 18243 18821 18823
* 12833 2508
spec 12837 2508 12839
* 3140 2508
* 12596 12949
* 1 12949
= 18828 18829
refl 18827
law 18831
subst 18830 3140 12833 12844 18832
= 1 18828
spec 12851 2508 12857
subst 18834 18827 18704 18835 18832
subst 18795 18827 18825 18833 18836
subst 18795 18825 18797 18826 18837
subst 18795 18797 18244 18824 18838
refl 18706
law 18840
subst 18794 18704 18244 18839 18841
subst 18710 18711 18639 18792 18842
* 590 18314
+ 18707 12756
= 18844 18845
* 597 8
+ 12618 12766
= 18847 18848
all 18849
spec 74 446 4264
spec 18850 18242 18851
spec 18846 18249 18852
subst 18703 18706 18639 18843 18853
refl 18700
law 18855
subst 18702 18694 18639 18854 18856
+ 1 18697
= 18698 18858
= 18696 1
* 51 18242
* 51 18249
+ 18861 18862
* 51 18285
* 51 18293
+ 18864 18865
= 18866 1
+ 18242 18862
+ 18285 18865
= 18869 18314
spec 56 18249 4264
refl 18868
law 18872
subst 18870 18862 18249 18871 18873
+ 1 18865
= 18866 18875
spec 56 18242 4264
refl 18863
law 18878
subst 18876 18861 18242 18877 18879
subst 18867 18868 18634 18874 18880
* 51 18314
+ 18864 55
= 18882 18883
* 51 8
+ 244 55
= 18885 18886
all 18887
spec 74 51 4264
spec 18888 18242 18889
spec 18884 18249 18890
subst 18860 18863 18634 18881 18891
refl 18695
law 18893
subst 18859 18693 18634 18892 18894
subst 18699 18700 18640 18857 18895
spec 17433 18634 17434
subst 18638 18695 18640 18896 18897
subst 18638 18640 18271 18692 18898
* 17012 17231
* 16903 17238
= 18901 17431
= 17238 1
* 1 1504
+ 64 18904
* 18905 112
* 5 12915
+ 11595 18907
* 18908 127
= 18909 1
* 64 112
* 18904 112
+ 18911 18912
* 11595 127
* 18907 127
+ 18914 18915
= 18916 1
+ 18242 18912
+ 18285 18915
= 18919 18314
= 18915 1
* 1 12892
* 12915 127
* 5 18923
= 18924 59
= 18923 1
* 597 127
* 17 18927
= 18928 70
spec 17293 112 17294
refl 12824
law 18931
subst 18929 12823 12896 18930 18932
* 17 12766
= 12918 18934
spec 12989 590 12990
spec 18935 112 18936
subst 18926 12824 12897 18933 18937
refl 18922
law 18939
subst 18925 12892 12897 18938 18940
* 18907 1
* 5 12918
= 18942 18943
spec 85 1504 12838
spec 18944 112 18945
subst 18921 18922 18249 18941 18946
refl 18918
law 18948
subst 18920 18912 18249 18947 18949
+ 1 18915
= 18916 18951
* 11595 1
* 5 70
= 18953 18954
spec 85 5 12838
spec 18955 112 18956
refl 18913
law 18958
subst 18952 18911 18242 18957 18959
subst 18917 18918 18634 18950 18960
* 18908 1
+ 18953 18942
= 18962 18963
+ 12800 5
* 18965 1
* 12800 1
+ 18967 59
= 18966 18968
all 18969
spec 80 64 4264
spec 18970 18904 18971
spec 18964 112 18972
subst 18910 18913 18634 18961 18973
= 17238 12876
= 17237 1
+ 5 1504
* 18977 1
+ 17 12915
* 18979 5
= 18980 1
+ 59 12835
* 12915 5
+ 69 18983
= 18984 1
+ 64 12835
+ 11595 18983
= 18987 11596
= 18983 1
* 5 12826
* 17 2339
= 18991 1
* 64 590
spec 18955 590 18956
* 69 597
= 18995 13177
= 70 12817
spec 66 5 4264
spec 18997 1 18998
refl 3361
law 19000
subst 18996 59 64 18999 19001
= 1 18995
spec 12989 1 12990
spec 84 590 19004
subst 19003 3361 18990 19005 19001
subst 18992 3361 18993 19002 19006
subst 18992 18993 18904 18994 19007
* 17 12618
= 19009 70
spec 17293 1 17294
refl 12836
law 19012
subst 19010 12756 12826 19011 19013
spec 18935 1 18936
subst 18989 12836 18990 19014 19015
subst 18989 18990 18904 19008 19016
refl 18986
law 19018
subst 18988 12835 18904 19017 19019
+ 1 18983
= 18984 19021
refl 18982
law 19023
subst 19022 59 64 18999 19024
subst 18985 18986 18905 19020 19025
* 18979 1
+ 70 12918
= 19027 19028
* 135 1
+ 335 59
= 19030 19031
all 19032
spec 80 5 4264
spec 19033 1504 19034
spec 19029 1 19035
subst 18981 18982 18905 19026 19036
= 17237 64
= 16114 1
* 16903 5
* 16971 17
= 19041 1
+ 244 12596
+ 4683 13163
= 19044 1
+ 5 12596
+ 17 13163
= 19047 25
spec 17293 5 17294
refl 19046
law 19050
subst 19048 12596 1504 19049 19051
+ 1 13163
= 19044 19053
spec 56 5 4264
refl 19043
law 19056
subst 19054 244 5 19055 19057
subst 19045 19046 18977 19052 19058
spec 17467 5 17468
subst 19042 19043 18977 19059 19060
= 16114 12817
refl 1120
law 19063
subst 19062 848 16903 17003 19064
subst 19039 19040 18977 19061 19065
refl 17230
law 19067
subst 19038 1120 18977 19066 19068
subst 18976 18978 18905 19037 19069
subst 18975 17230 18905 19070 18237
subst 18903 18906 18634 18974 19071
refl 18900
law 19073
subst 18902 17231 18634 19072 19074
* 1 17238
= 17239 19076
refl 17232
law 19078
subst 19077 638 17012 17054 19079
subst 18633 18900 18635 19075 19080
subst 18633 18635 18271 18899 19081
refl 18630
law 19083
subst 18632 17232 18271 19082 19084
+ 1 17239
= 17240 19086
= 17236 1
+ 18251 18254
* 16903 19089
+ 12948 18274
* 16971 19091
= 19092 1
+ 19089 18261
+ 19091 1
+ 12948 18404
= 19095 19096
spec 18624 18254 18625
spec 19097 18261 19098
* 51 19089
* 590 19089
+ 19100 19101
* 51 19091
* 597 19091
+ 19103 19104
= 19105 1
+ 19089 19101
+ 19091 19104
= 19108 19095
= 19104 1
+ 18260 18257
spec 18546 18257 18547
* 590 18251
* 590 18254
+ 19113 19114
* 597 12948
* 597 18274
+ 19116 19117
= 19118 1
+ 18260 19114
+ 18281 19117
= 19121 18544
= 19117 1
* 590 18253
* 1 19124
* 597 18273
* 5 19126
= 19127 59
= 19126 1
* 590 18252
* 5 19130
* 597 18245
* 17 19132
= 19133 70
= 19132 1
* 127 3255
* 446 6241
= 19137 3140
spec 17293 446 17294
refl 19136
law 19140
subst 19138 3255 18245 19139 19141
* 18258 446
* 18279 1
* 446 12766
= 19144 19145
all 12851
spec 86 127 4264
spec 19147 590 19148
spec 19146 446 19149
* 3269 446
* 11816 590
= 19152 12826
spec 17293 127 17294
refl 19151
law 19155
subst 19153 3269 18258 19154 19156
= 1 19152
* 11816 1
* 597 3140
= 19159 19160
* 12641 1
* 765 59
= 19162 19163
all 19164
spec 86 590 4264
spec 19165 127 19166
spec 19161 446 19167
subst 19158 19151 19130 19168 19156
subst 19135 19151 19143 19157 19169
subst 19135 19143 19136 19150 19170
subst 19135 19136 18255 19142 19171
refl 19131
law 19173
subst 19134 19130 18255 19172 19174
* 1504 18252
spec 18935 18252 18936
* 12596 18252
* 13163 18245
* 1 18245
= 19179 19180
refl 19178
law 19182
subst 19181 12596 1504 19049 19183
= 1 19179
* 13163 1
* 597 70
= 19186 19187
spec 19165 5 19166
spec 19188 18252 19189
subst 19185 19178 19124 19190 19183
subst 19129 19178 19176 19184 19191
subst 19129 19176 19131 19177 19192
subst 19129 19131 18256 19175 19193
refl 19125
law 19195
subst 19128 19124 18256 19194 19196
* 12826 18253
* 2339 1
* 5 12766
= 19199 19200
spec 85 590 12838
spec 19201 18253 19202
* 12756 18253
* 12618 18273
* 1 18273
= 19205 19206
refl 19204
law 19208
subst 19207 12756 12826 19011 19209
= 1 19205
spec 19165 1 19166
spec 12854 18253 19212
subst 19211 19204 19114 19213 19209
subst 19123 19204 19198 19210 19214
subst 19123 19198 19125 19203 19215
subst 19123 19125 18257 19197 19216
refl 19120
law 19218
subst 19122 19114 18257 19217 19219
+ 1 19117
= 19118 19221
= 19116 1
* 590 18250
* 1 19224
* 597 12798
* 5 19226
= 19227 59
= 19226 1
* 5 3269
* 17 11816
= 19231 70
refl 19230
law 19233
subst 19232 3269 18258 19154 19234
* 1504 127
spec 18935 127 18936
* 12596 127
* 13163 446
= 19239 12833
refl 19238
law 19241
subst 19240 12596 1504 19049 19242
= 1 19239
spec 19188 127 19189
subst 19244 19238 19224 19245 19242
subst 19229 19238 19236 19243 19246
subst 19229 19236 19230 19237 19247
subst 19229 19230 18259 19235 19248
refl 19225
law 19250
subst 19228 19224 18259 19249 19251
* 12826 18250
spec 19201 18250 19202
* 12756 18250
* 12618 12798
= 19256 12799
refl 19255
law 19258
subst 19257 12756 12826 19011 19259
= 1 19256
spec 12854 18250 19212
subst 19261 19255 19113 19262 19259
subst 19223 19255 19253 19260 19263
subst 19223 19253 19225 19254 19264
subst 19223 19225 18260 19252 19265
refl 19115
law 19267
subst 19222 19113 18260 19266 19268
subst 19119 19120 19111 19220 19269
* 597 18332
+ 19116 12766
= 19271 19272
all 13239
spec 74 590 4264
spec 19274 18251 19275
spec 19273 18254 19276
subst 19110 19115 19111 19270 19277
subst 19110 19111 18261 19112 19278
refl 19107
law 19280
subst 19109 19101 18261 19279 19281
+ 1 19104
= 19105 19283
= 19103 1
* 51 18251
* 51 18254
+ 19286 19287
* 51 12948
* 51 18274
+ 19289 19290
= 19291 1
+ 18251 19287
+ 12948 19290
= 19294 18332
spec 56 18254 4264
refl 19293
law 19297
subst 19295 19287 18254 19296 19298
+ 1 19290
= 19291 19300
spec 56 18251 4264
refl 19288
law 19303
subst 19301 19286 18251 19302 19304
subst 19292 19293 19089 19299 19305
* 51 18332
+ 19289 55
= 19307 19308
spec 18888 18251 18889
spec 19309 18254 19310
subst 19285 19288 19089 19306 19311
refl 19102
law 19313
subst 19284 19100 19089 19312 19314
subst 19106 19107 19094 19282 19315
spec 17467 19089 17468
subst 19093 19102 19094 19316 19317
subst 19093 19094 18263 19099 19318
* 16903 17228
* 16971 17235
= 19321 17465
= 17235 1
* 1 4741
+ 64 19324
* 19325 127
* 5 12954
+ 11595 19327
* 19328 446
= 19329 1
* 64 127
* 19324 127
+ 19331 19332
* 11595 446
* 19327 446
+ 19334 19335
= 19336 1
+ 18251 19332
+ 12948 19335
= 19339 18332
= 19335 1
* 4741 127
* 1 19342
* 12954 446
* 5 19344
= 19345 59
= 19344 1
* 5 1605
* 17 3255
= 19349 70
spec 12827 127 12828
refl 19348
law 19352
subst 19350 1605 18252 19351 19353
spec 12985 127 12991
subst 19347 19348 18253 19354 19355
refl 19343
law 19357
subst 19346 19342 18253 19356 19358
* 19327 1
* 5 12983
= 19360 19361
spec 85 4741 12838
spec 19362 127 19363
subst 19341 19343 18254 19359 19364
refl 19338
law 19366
subst 19340 19332 18254 19365 19367
+ 1 19335
= 19336 19369
spec 18955 127 18956
refl 19333
law 19372
subst 19370 19331 18251 19371 19373
subst 19337 19338 19089 19368 19374
* 19328 1
+ 18953 19360
= 19376 19377
spec 18970 19324 18971
spec 19378 127 19379
subst 19330 19333 19089 19375 19380
= 17235 12833
= 17234 1
+ 1 12833
* 5 19384
* 17 18977
= 19386 1
* 5 12833
+ 59 19388
* 17 1504
+ 69 19390
= 19391 1
+ 64 19388
+ 11595 19390
= 19394 11596
= 19390 1
* 64 446
spec 18955 446 18956
* 69 590
= 19399 12826
refl 1373
law 19401
subst 19400 59 64 18999 19402
= 1 19399
spec 84 446 19004
subst 19404 1373 19388 19405 19402
subst 19396 1373 19397 19403 19406
subst 19396 19397 19324 19398 19407
refl 19393
law 19409
subst 19395 19388 19324 19408 19410
+ 1 19390
= 19391 19412
refl 19389
law 19414
subst 19413 59 64 18999 19415
subst 19392 19393 19325 19411 19416
* 112 8
+ 148 335
= 19418 19419
all 19420
spec 74 5 4264
spec 19421 1 19422
spec 72 12833 19423
subst 19387 19389 19325 19417 19424
= 17234 70
= 1120 1
* 17012 1
= 19040 1
+ 55 3140
= 19043 1
+ 1 3140
= 19046 8
refl 19432
law 19434
subst 19433 3140 12833 12844 19435
+ 1 12596
= 19043 19437
spec 56 1 4264
refl 19430
law 19440
subst 19438 55 1 19439 19441
subst 19431 19432 19384 19436 19442
spec 17433 1 17434
subst 19429 19430 19384 19443 19444
= 1120 64
refl 16111
law 19447
subst 19446 638 17012 17054 19448
subst 19427 19428 19384 19445 19449
refl 17227
law 19451
subst 19426 16111 19384 19450 19452
subst 19383 19385 19325 19425 19453
subst 19382 17227 19325 19454 17984
subst 19323 19326 19089 19381 19455
refl 19320
law 19457
subst 19322 17228 19089 19456 19458
* 1 17235
= 17236 19460
refl 17229
law 19462
subst 19461 848 16903 17003 19463
subst 19088 19320 19090 19459 19464
subst 19088 19090 18263 19319 19465
refl 17233
law 19467
subst 19087 17229 18263 19466 19468
subst 17241 18630 18272 19085 19469
subst 17241 18272 18267 18629 19470
subst 18268 17233 18267 19471 19468
* 5 18245
* 1 19473
+ 19474 18904
+ 19324 19475
+ 64 19476
+ 112 127
* 19477 19478
* 17 18275
* 5 19480
+ 19481 18907
+ 19327 19482
+ 11595 19483
+ 127 446
* 19484 19485
= 19486 1
+ 18242 18251
+ 19488 18301
+ 18285 12948
+ 19490 18306
= 19491 1
+ 19490 1
= 19493 18364
spec 18688 18251 18689
spec 19494 18301 19495
subst 19492 18311 18267 18362 19496
* 64 19478
* 19476 19478
+ 19498 19499
* 11595 19485
* 19483 19485
+ 19501 19502
= 19503 1
+ 19488 19499
+ 19490 19502
= 19506 19493
= 19502 1
+ 18244 18254
+ 19509 18376
+ 18287 18274
+ 19511 18381
= 19512 1
+ 19511 1
= 19514 18430
* 112 18279
* 17 19516
+ 19517 5
+ 19518 1
+ 19517 8
= 19519 19520
all 19521
spec 23 18244 4264
spec 19522 18254 19523
spec 19515 18376 19524
subst 19513 18393 18301 18428 19525
* 19324 19478
* 19475 19478
+ 19527 19528
* 19327 19485
* 19482 19485
+ 19530 19531
= 19532 1
+ 19509 19528
+ 19511 19531
= 19535 19514
= 19531 1
+ 18248 18257
+ 19538 18450
+ 18290 18278
+ 19540 18455
= 19541 1
+ 19540 1
= 19543 18498
* 446 18482
* 112 19545
* 17 19546
+ 19547 5
+ 19548 1
+ 19547 8
= 19549 19550
all 19551
spec 23 18248 4264
spec 19552 18257 19553
spec 19544 18450 19554
subst 19542 18474 18376 18496 19555
* 19474 19478
* 18904 19478
+ 19557 19558
* 19481 19485
* 18907 19485
+ 19560 19561
= 19562 1
+ 19538 19558
+ 19540 19561
= 19565 19543
= 19561 1
* 18904 127
+ 18912 19568
* 18907 446
+ 18915 19570
= 19571 1
+ 18249 19568
+ 18293 19570
= 19574 18330
= 19570 1
* 1 19236
* 12915 446
* 5 19578
= 19579 59
= 19578 1
subst 19581 19230 18259 19235 19237
refl 19577
law 19583
subst 19580 19236 18259 19582 19584
spec 18944 127 18945
subst 19576 19577 18260 19585 19586
refl 19573
law 19588
subst 19575 19568 18260 19587 19589
+ 1 19570
= 19571 19591
refl 19569
law 19593
subst 19592 18912 18249 18947 19594
subst 19572 19573 18450 19590 19595
* 18907 128
+ 18915 18942
= 19597 19598
* 17 13186
* 19600 8
* 19600 5
* 19600 1
+ 19602 19603
= 19601 19604
all 19605
spec 74 18904 4264
spec 19606 112 19607
spec 19599 127 19608
subst 19567 19569 18450 19596 19609
refl 19564
law 19611
subst 19566 19558 18450 19610 19612
+ 1 19561
= 19562 19614
= 19560 1
* 19474 112
* 19474 127
+ 19617 19618
* 19481 127
* 19481 446
+ 19620 19621
= 19622 1
+ 18248 19618
+ 18290 19621
= 19625 18328
= 19621 1
* 19473 127
* 1 19628
* 19480 446
* 5 19630
= 19631 59
= 19630 1
* 18245 127
* 5 19634
* 18275 446
* 17 19636
= 19637 70
= 19636 1
* 446 18258
* 590 18279
= 19641 1
* 18252 590
* 18245 1
* 446 12756
= 19644 19645
spec 19147 446 19148
spec 19646 590 19647
* 1605 590
* 3255 597
= 19650 13177
refl 19649
law 19652
subst 19651 1605 18252 19351 19653
= 1 19650
* 3255 1
* 590 3140
= 19656 19657
spec 12855 127 12856
spec 19658 590 19659
subst 19655 19649 19640 19660 19653
subst 19642 19649 19643 19654 19661
subst 19642 19643 18255 19648 19662
* 446 3269
* 590 11816
= 19665 12756
refl 19664
law 19667
subst 19666 3269 18258 19154 19668
* 18275 1
* 590 12766
= 19670 19671
spec 12855 590 12856
spec 19672 127 19673
subst 19639 19664 19640 19669 19674
subst 19639 19640 18255 19663 19675
refl 19635
law 19677
subst 19638 19634 18255 19676 19678
* 19480 1
* 17 19670
= 19680 19681
spec 12989 18245 12990
spec 19682 127 19683
subst 19633 19635 18256 19679 19684
refl 19629
law 19686
subst 19632 19628 18256 19685 19687
* 19481 1
* 5 19680
= 19689 19690
spec 85 19473 12838
spec 19691 127 19692
subst 19627 19629 18257 19688 19693
refl 19624
law 19695
subst 19626 19618 18257 19694 19696
+ 1 19621
= 19622 19698
= 19620 1
* 19473 112
* 1 19701
* 19480 127
* 5 19703
= 19704 59
= 19703 1
* 18245 112
* 5 19707
* 18275 127
* 17 19709
= 19710 70
= 19709 1
* 446 12823
* 590 18927
= 19714 12756
refl 19713
law 19716
subst 19715 12823 12896 18930 19717
spec 19672 112 19673
subst 19712 19713 18721 19718 19719
subst 19712 18721 18246 18753 19720
refl 19708
law 19722
subst 19711 19707 18246 19721 19723
spec 19682 112 19683
subst 19706 19708 18247 19724 19725
refl 19702
law 19727
subst 19705 19701 18247 19726 19728
spec 19691 112 19692
subst 19700 19702 18248 19729 19730
refl 19619
law 19732
subst 19699 19617 18248 19731 19733
subst 19623 19624 19538 19697 19734
* 19481 128
+ 19620 19689
= 19736 19737
* 112 18482
* 17 19739
* 19740 8
* 19740 5
* 19740 1
+ 19742 19743
= 19741 19744
all 19745
spec 74 19474 4264
spec 19746 112 19747
spec 19738 127 19748
subst 19616 19619 19538 19735 19749
refl 19559
law 19751
subst 19615 19557 19538 19750 19752
subst 19563 19564 19539 19613 19753
* 19482 1
+ 19689 18942
= 19755 19756
+ 19740 5
* 19758 1
+ 19743 59
= 19759 19760
all 19761
spec 80 19474 4264
spec 19762 18904 19763
spec 19757 19478 19764
subst 19537 19559 19539 19754 19765
subst 19537 19539 18376 19556 19766
refl 19534
law 19768
subst 19536 19528 18376 19767 19769
+ 1 19531
= 19532 19771
= 19530 1
* 19324 112
+ 19774 19332
* 19327 127
+ 19776 19335
= 19777 1
+ 18244 19332
+ 18287 19335
= 19780 18321
refl 19779
law 19782
subst 19781 19332 18254 19365 19783
= 19777 19369
= 19776 1
* 1 18808
* 12954 127
* 5 19788
= 19789 59
= 19788 1
subst 19791 18802 18243 18807 18809
refl 19787
law 19793
subst 19790 18808 18243 19792 19794
spec 19362 112 19363
subst 19786 19787 18244 19795 19796
refl 19775
law 19798
subst 19785 19774 18244 19797 19799
subst 19778 19779 19509 19784 19800
* 19327 128
+ 19776 19360
= 19802 19803
* 17 13001
* 19805 8
* 19805 5
* 19805 1
+ 19807 19808
= 19806 19809
all 19810
spec 74 19324 4264
spec 19811 112 19812
spec 19804 127 19813
subst 19773 19775 19509 19801 19814
refl 19529
law 19816
subst 19772 19527 19509 19815 19817
subst 19533 19534 19510 19770 19818
* 19483 1
+ 19360 19755
= 19820 19821
+ 19805 5
* 19823 1
+ 19808 59
= 19824 19825
all 19826
spec 80 19324 4264
spec 19827 19475 19828
spec 19822 19478 19829
subst 19508 19529 19510 19819 19830
subst 19508 19510 18301 19526 19831
refl 19505
law 19833
subst 19507 19499 18301 19832 19834
+ 1 19502
= 19503 19836
= 19501 1
+ 18911 19331
+ 18914 19334
= 19840 1
+ 18242 19331
+ 18285 19334
= 19843 18314
refl 19842
law 19845
subst 19844 19331 18251 19371 19846
+ 1 19334
= 19840 19848
refl 19839
law 19850
subst 19849 18911 18242 18957 19851
subst 19841 19842 19488 19847 19852
* 11595 128
+ 18914 18953
= 19854 19855
* 12800 8
* 12800 5
+ 19858 18967
= 19857 19859
all 19860
spec 74 64 4264
spec 19861 112 19862
spec 19856 127 19863
subst 19838 19839 19488 19853 19864
refl 19500
law 19866
subst 19837 19498 19488 19865 19867
subst 19504 19505 19489 19835 19868
* 19484 1
+ 18953 19820
= 19870 19871
spec 18970 19476 18971
spec 19872 19478 19873
subst 19487 19500 19489 19869 19874
subst 19487 19489 18267 19497 19875
* 19477 1672
* 19484 2932
= 19878 19870
spec 13015 112 13016
refl 19877
law 19881
subst 19879 1672 19478 19880 19882
* 1 2932
= 17225 19884
= 17224 1
* 18977 19384
* 18979 18977
= 19888 1
+ 19325 19475
+ 19328 1
+ 19327 1
+ 11595 19892
= 19891 19893
+ 18965 1
+ 12800 8
= 19895 19896
all 19897
spec 23 64 4264
spec 19898 19324 19899
spec 19894 19475 19900
* 1504 19384
+ 19385 19902
* 12915 18977
+ 19386 19904
= 19905 1
+ 19325 19902
+ 19328 19904
= 19908 19891
= 19904 1
+ 18904 19474
+ 18907 1
+ 1 18907
= 19912 19913
spec 15 18904 4264
spec 19914 19474 19915
* 1504 12833
+ 12835 19917
* 12915 1504
+ 18983 19919
= 19920 1
+ 18904 19917
+ 18907 19919
= 19923 19912
= 19919 1
* 5 19180
* 5 18275
* 17 19927
= 19928 1
* 64 18245
spec 18955 18245 18956
* 59 18245
* 69 18275
* 1 18275
= 19933 19934
refl 19932
law 19936
subst 19935 59 64 18999 19937
= 1 19933
spec 84 18245 19004
subst 19939 19932 19926 19940 19937
subst 19929 19932 19930 19938 19941
subst 19929 19930 19474 19931 19942
* 590 12833
* 5 19944
* 597 1504
* 17 19946
= 19947 70
= 19946 1
* 1 3255
* 5 6241
= 19951 59
refl 19950
law 19953
subst 19952 3255 18245 19139 19954
* 12826 446
spec 19201 446 19202
* 12756 446
* 12618 590
= 19959 12826
refl 19958
law 19961
subst 19960 12756 12826 19011 19962
= 1 19959
spec 12854 446 19212
subst 19964 19958 19944 19965 19962
subst 19949 19958 19956 19963 19966
subst 19949 19956 19950 19957 19967
subst 19949 19950 19180 19955 19968
refl 19945
law 19970
subst 19948 19944 19180 19969 19971
spec 18935 12833 18936
subst 19925 19945 19926 19972 19973
subst 19925 19926 19474 19943 19974
refl 19922
law 19976
subst 19924 19917 19474 19975 19977
+ 1 19919
= 19920 19979
refl 19918
law 19981
subst 19980 12835 18904 19017 19982
subst 19921 19922 19911 19978 19983
* 12915 8
+ 18983 12918
= 19985 19986
* 13186 8
* 13186 5
* 13186 1
+ 19989 19990
= 19988 19991
all 19992
spec 74 1504 4264
spec 19993 1 19994
spec 19987 12833 19995
subst 19910 19918 19911 19984 19996
subst 19910 19911 19475 19916 19997
refl 19907
law 19999
subst 19909 19902 19475 19998 20000
+ 1 19904
= 19905 20002
refl 19903
law 20004
subst 20003 19385 19325 19425 20005
subst 19906 19907 19890 20001 20006
spec 19029 19384 19035
subst 19889 19903 19890 20007 20008
subst 19889 19890 19477 19901 20009
* 18977 16111
* 18979 1120
= 20012 19027
refl 20011
law 20014
subst 20013 16111 19384 19450 20015
* 1 1120
= 17224 20017
refl 16112
law 20019
subst 20018 1120 18977 19066 20020
subst 19886 20011 19887 20016 20021
subst 19886 19887 19477 20010 20022
refl 16113
law 20024
subst 19885 16112 19477 20023 20025
subst 17226 19877 19479 19883 20026
subst 17226 19479 18267 19876 20027
subst 17226 18267 17233 19472 20028
subst 17226 17233 16114 18241 20029
mp 16115 17223 20030
mp 16110 4264 20031
intro 20032
gen 20033
mp 16018 16019 20034
intro 20035
dne 20036
mp 16078 4264 20037
intro 20038
gen 20039
mp 16018 16019 20040
intro 20041
dne 20042
mp 16044 4264 20043
intro 20044
gen 20045
mp 16018 16019 20046
intro 20047
dne 20048
intro 20049
intro 20050
intro 20051
gen 20052
gen 20053
gen 20054
gen 20055
gen 20056
mp 2970 15992 20057
intro 20058
imp 262 2649
= 2 17
imp 20061 89
all 20062
imp 20063 89
= 2651 446
imp 1697 2709
imp 20066 89
imp 20067 89
imp 20065 20068
imp 20069 89
imp 20070 89
all 20071
imp 20072 89
imp 20073 89
all 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
imp 20064 20082
imp 20083 89
imp 20060 20084
imp 20085 89
* 55 51
= 20087 1
+ 0 5
= 20089 5
+ 0 17
= 20091 17
= 20087 5
= 740 0
imp 20094 89
all 20095
imp 20096 89
imp 20097 2649
= 2 112
imp 20099 89
all 20100
imp 20101 89
= 2651 590
imp 1214 2709
imp 20104 89
imp 20105 89
imp 20103 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 20102 20120
imp 20121 89
imp 20098 20122
imp 20123 89
imp 20093 20124
imp 978 20125
imp 312 20126
imp 1016 20127
imp 20092 20128
= 2651 112
= 637 0
imp 20131 89
all 20132
imp 20133 89
imp 20134 2649
= 2 127
imp 20136 89
all 20137
imp 20138 89
= 2651 597
imp 1348 2709
imp 20141 89
imp 20142 89
imp 20140 20143
imp 20144 89
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20139 20157
imp 20158 89
imp 20135 20159
imp 20160 89
imp 2702 20161
imp 1146 20162
imp 2700 20163
imp 15758 20164
imp 20130 20165
all 20166
+ 0 127
= 20168 127
= 740 1706
imp 20170 89
all 20171
imp 20172 89
+ 1711 112
= 17 20174
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
imp 20173 20179
imp 20180 89
imp 20181 89
imp 1704 20182
imp 20183 89
imp 20184 89
imp 258 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
= 1046 0
imp 20194 89
all 20195
imp 20196 89
imp 20197 2649
= 2 446
imp 20199 89
all 20200
imp 20201 89
= 2651 765
imp 2771 2709
imp 20204 89
imp 20205 89
imp 20203 20206
imp 20207 89
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 20202 20220
imp 20221 89
imp 20198 20222
imp 20223 89
imp 2702 20224
imp 20193 20225
imp 2700 20226
imp 2676 20227
imp 20169 20228
all 20229
all 20230
= 9371 0
imp 20232 89
all 20233
imp 20234 89
imp 20235 2649
= 2 590
imp 20237 89
all 20238
imp 20239 89
= 2651 798
imp 9537 2709
imp 20242 89
imp 20243 89
imp 20241 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 20240 20258
imp 20259 89
imp 20236 20260
imp 20261 89
imp 2702 20262
imp 1146 20263
imp 2700 20264
imp 1697 20265
imp 20065 20266
all 20267
all 20268
all 20269
= 1023 0
imp 20271 89
all 20272
imp 20273 89
imp 20274 1028
= 2 597
imp 20276 89
all 20277
imp 20278 89
= 2651 1036
imp 2700 1152
imp 20281 89
imp 20282 89
imp 1075 20283
imp 20284 89
imp 20285 89
imp 20280 20286
imp 20287 89
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
all 20298
imp 20299 89
imp 20279 20300
imp 20301 89
imp 20275 20302
imp 20303 89
imp 1251 20304
imp 1146 20305
imp 2700 20306
imp 1214 20307
imp 20103 20308
all 20309
all 20310
all 20311
all 20312
spec 15961 0 15962
spec 20313 51 20314
spec 20270 5 20315
spec 20231 1 20316
spec 20167 51 20317
spec 20129 1 20318
spec 3 5 4264
mp 20090 20319 20320
mp 847 20321 4264
mp 312 20322 4264
mp 847 20323 4264
* 244 51
= 20325 1
= 20325 52
refl 20087
law 20328
subst 20327 55 1 19439 20329
subst 20326 52 1 15977 20330
mp 20088 20324 20331
mp 20086 4264 20332
intro 20333
gen 20334
mp 891 15686 20335
intro 20336
dne 20337
gen 20338
mp 2731 20059 20339
intro 20340
spec 181 590 4264
= 3225 5
imp 20343 89
all 20344
imp 20345 89
imp 11409 20346
imp 3717 20347
= 3282 17
imp 20349 89
all 20350
imp 20351 89
imp 108 4584
imp 20352 20353
all 20354
spec 125 848 4264
spec 20355 446 20356
spec 20348 590 20357
mp 1027 20358 4264
spec 1032 112 4264
mp 1178 20360 4264
intro 20361
mp 1034 20359 20362
mp 15881 20342 20363
intro 20364
dne 20365
intro 20366
mp 1029 4264 20367
+ 765 590
= 20369 798
imp 17191 4308
imp 20371 89
imp 20372 89
imp 4858 20373
imp 20374 89
imp 20375 89
imp 9537 20376
imp 20377 89
imp 20378 89
imp 20370 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
spec 1170 112 4264
+ 597 446
= 20392 765
imp 2747 2202
imp 20394 89
imp 20395 89
imp 258 20396
imp 20397 89
imp 20398 89
all 20399
imp 20400 89
imp 20401 89
all 20402
imp 20403 89
imp 17626 89
imp 16016 20405
imp 20406 89
imp 20407 89
imp 2795 20408
imp 20409 89
imp 20410 89
imp 20404 20411
imp 20412 89
imp 20413 89
imp 20393 20414
imp 20415 89
imp 20416 89
all 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
spec 20388 17 4264
= 14233 597
= 9371 1323
imp 20425 89
all 20426
imp 20427 89
+ 1328 590
= 17 20429
imp 20430 89
all 20431
imp 20432 89
imp 20433 89
imp 20428 20434
imp 20435 89
imp 20436 89
imp 1320 20437
imp 20438 89
imp 20439 89
imp 258 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
all 20446
imp 20447 89
imp 17563 89
imp 20193 20449
imp 20450 89
imp 20451 89
imp 1214 20452
imp 20453 89
imp 20454 89
imp 20448 20455
imp 20456 89
imp 20457 89
imp 20424 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
spec 20420 5 4264
spec 20461 1 4264
mp 1178 4264 4264
mp 1214 4264 4264
mp 1249 4264 4264
mp 1146 4264 4264
mp 1251 20469 4264
intro 20470
mp 1271 20468 20471
intro 20472
mp 1274 20467 20473
intro 20474
mp 1277 20466 20475
intro 20476
mp 1280 20465 20477
intro 20478
mp 20463 20464 20479
intro 20480
mp 20422 20423 20481
intro 20482
mp 20390 20391 20483
intro 20484
intro 20485
mp 1173 20368 20486
intro 20487
intro 20488
intro 20489
intro 20490
intro 20491
intro 20492
gen 20493
gen 20494
gen 20495
gen 20496
gen 20497
gen 20498
gen 20499
mp 2648 20341 20500
intro 20501
intro 13743
mp 2603 4264 20503
spec 181 5 4264
= 740 5
imp 20506 89
all 20507
imp 20508 89
imp 108 20509
imp 1267 20510
imp 108 14704
imp 13827 20512
all 20513
spec 125 6 4264
spec 20514 1 20515
spec 20511 5 20516
mp 186 20517 4264
mp 204 20518 4264
mp 15690 20505 20519
intro 20520
dne 20521
intro 20522
mp 2630 20504 20523
intro 20524
intro 20525
gen 20526
gen 20527
mp 2636 20502 20528
intro 20529
= 313 242
imp 20531 89
all 20532
imp 20533 89
imp 2591 326
imp 20534 20535
imp 108 326
imp 322 20537
all 20538
spec 125 51 4264
spec 20539 242 20540
spec 20536 1 20541
spec 102 51 4264
mp 20534 20542 20543
mp 2591 4264 4264
intro 20545
intro 20546
mp 2598 4264 20547
intro 20548
dne 20549
mp 2591 20544 20550
intro 20551
gen 20552
mp 2601 20530 20553
intro 20554
imp 2368 326
all 20556
imp 2584 20557
all 20558
imp 1533 326
all 20560
ind 2584
imp 262 2354
all 20563
all 20564
imp 20565 906
imp 20566 89
imp 20567 89
imp 258 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
imp 20576 918
spec 1535 5 4264
spec 20577 1 20578
mp 1533 20579 4264
subst 2593 1 51 20580 4271
spec 92 51 4264
subst 326 51 1 20581 20582
intro 20583
gen 20584
mp 20561 20562 20585
* 5 798
s 20587
+ 20588 1
= 20589 283
imp 20590 89
all 20591
imp 20592 89
+ 288 20587
= 127 20594
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
imp 20593 20599
imp 20600 89
imp 277 20601
imp 1116 20602
all 20603
all 20604
imp 20605 1135
imp 20606 89
imp 20607 89
imp 258 20608
imp 20609 89
imp 20610 89
all 20611
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
= 5 12876
imp 20617 89
imp 20616 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 2507 20623
imp 852 20602
all 20625
all 20626
imp 20627 933
imp 20628 89
imp 20629 89
imp 258 20630
imp 20631 89
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
* 5 1036
s 20639
+ 20640 1
= 20641 283
imp 20642 89
all 20643
imp 20644 89
+ 288 20639
= 127 20646
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 20645 20651
imp 20652 89
imp 277 20653
imp 948 20654
all 20655
all 20656
imp 20657 967
imp 20658 89
imp 20659 89
imp 258 20660
imp 20661 89
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
= 5 12833
imp 20669 89
imp 20668 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20638 20675
all 20676
spec 2409 17 4264
spec 20677 5 20678
spec 20624 1 20679
mp 2368 20680 4264
mp 2400 4264 4264
intro 20682
intro 20683
mp 2402 4264 20684
intro 20685
dne 20686
subst 1652 5 2399 20687 15504
spec 333 1 4264
spec 332 112 20689
imp 20616 326
spec 20691 1 4264
mp 2398 4264 4264
intro 20693
intro 20694
mp 2402 4264 20695
intro 20696
dne 20697
mp 2398 20692 20698
mp 326 20690 20699
mp 441 20700 4264
subst 326 2399 5 20688 20701
mp 322 4264 20702
intro 20703
gen 20704
mp 2405 20681 20705
intro 20706
dne 20707
intro 20708
gen 20709
intro 20710
gen 20711
mp 20559 20586 20712
intro 20713
gen 20714
mp 2587 20555 20715
intro 20716
mp 2536 4264 4264
intro 20718
intro 20719
mp 2538 4264 20720
intro 20721
dne 20722
mp 441 20723 4264
= 1438 0
imp 20725 1306
= 313 1605
imp 20727 89
all 20728
imp 20729 89
= 7 3255
imp 20731 89
all 20732
imp 20733 89
* 1605 17
+ 20735 1
= 20736 590
imp 20737 89
imp 20734 20738
imp 20739 89
imp 20740 89
all 20741
imp 20742 89
imp 20730 20743
imp 20744 89
imp 20726 20745
imp 20746 89
= 147 112
imp 20748 89
imp 1447 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
imp 441 20754
imp 20755 89
imp 2528 20756
mp 20755 4264 4264
intro 20758
intro 20759
mp 20757 4264 20760
intro 20761
dne 20762
mp 441 20763 4264
= 1605 0
imp 20765 1467
= 313 3255
imp 20767 89
all 20768
imp 20769 89
= 7 6241
imp 20771 89
all 20772
imp 20773 89
* 3255 112
+ 20775 1
= 20776 597
imp 20777 89
imp 20774 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 20770 20783
imp 20784 89
imp 20766 20785
imp 20786 89
+ 12596 17
s 20788
+ 20789 1
= 20790 3255
imp 20791 89
all 20792
imp 20793 89
+ 3140 5
+ 20735 20795
= 20796 590
imp 20797 89
imp 20794 20798
imp 20799 89
= 3255 0
imp 20801 1595
= 313 6241
imp 20803 89
all 20804
imp 20805 89
= 7 6252
imp 20807 89
all 20808
imp 20809 89
* 6241 127
+ 20811 1
= 20812 765
imp 20813 89
imp 20810 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 20806 20819
imp 20820 89
imp 20802 20821
imp 20822 89
imp 20780 20823
* 6241 5
+ 20825 1
= 20826 765
imp 20827 89
imp 20810 20828
imp 20829 89
= 6241 0
imp 20831 1306
= 313 6252
imp 20833 89
all 20834
imp 20835 89
= 7 6264
imp 20837 89
all 20838
imp 20839 89
* 6252 17
+ 20841 1
= 20842 798
imp 20843 89
imp 20840 20844
imp 20845 89
imp 20846 89
all 20847
imp 20848 89
imp 20836 20849
imp 20850 89
imp 20832 20851
imp 20852 89
imp 20830 20853
all 20854
spec 4804 1605 4805
spec 20855 17 20856
spec 20824 20795 20857
* 590 6
+ 20859 1
= 20860 3255
imp 20861 89
all 20862
imp 20863 89
= 20790 20859
imp 20865 89
all 20866
imp 20867 89
+ 13163 112
s 20869
+ 20870 1
* 597 168
= 20871 20872
imp 20873 89
all 20874
imp 20875 89
+ 20872 1
= 20877 5
imp 20878 89
all 20879
imp 20880 89
= 20871 5
imp 20882 89
all 20883
imp 20884 89
imp 20881 20885
imp 20876 20886
+ 12635 127
s 20888
+ 20889 1
= 20890 17
imp 20891 89
all 20892
imp 20893 89
= 20890 5
imp 20895 89
all 20896
imp 20897 89
imp 108 20898
imp 20894 20899
all 20900
* 446 193
s 20795
spec 125 20903 4264
spec 20901 20902 20904
spec 20887 1605 20905
+ 17 12596
s 20907
+ 20908 1
= 20909 20859
imp 20910 89
all 20911
imp 20912 89
= 20790 20908
imp 20914 89
all 20915
imp 20916 89
+ 112 13163
s 20918
= 20871 20919
imp 20920 89
all 20921
imp 20922 89
+ 20919 1
= 20924 5
imp 20925 89
all 20926
imp 20927 89
imp 20928 20885
imp 20923 20929
+ 5 3140
s 20931
spec 20901 20932 20904
spec 20930 20902 20933
= 20903 20932
= 20789 1
imp 20936 20885
spec 110 20903 4264
spec 20937 20932 20938
+ 12833 5
+ 51 20940
= 1 20908
= 20908 1
+ 20940 51
+ 1504 17
+ 20945 51
= 20946 1
+ 12833 16942
+ 1504 313
+ 51 4955
= 20949 20950
+ 12915 8
+ 12915 1
+ 5 20953
= 20952 20954
all 20955
spec 34 12833 4264
spec 20956 51 20957
spec 20951 5 20958
+ 5 51
+ 12833 20960
+ 17 51
+ 1504 20962
= 20963 4955
= 25 42
spec 15 5 4264
spec 20965 51 20966
refl 20961
law 20968
subst 20964 20960 16942 20967 20969
+ 20945 1
+ 1504 25
= 20971 20972
+ 12916 1
= 20974 20952
all 20975
spec 23 12833 4264
spec 20976 5 20977
spec 20973 51 20978
subst 20947 20961 20948 20970 20979
subst 20947 20948 20941 20959 20980
s 20940
= 1 20946
+ 20940 0
s 20984
+ 20945 0
s 20986
= 20987 193
add0 20940
law 20989
refl 20985
law 20991
subst 20988 20984 20940 20990 20992
addS 20940 0
law 20994
subst 20947 20985 20982 20993 20995
refl 20944
law 20997
subst 20983 20944 20982 20996 20998
= 20908 193
= 20907 1
+ 5 12833
spec 20965 12833 20966
= 20907 25
refl 20931
law 21005
subst 21004 3140 12833 12844 21006
subst 21001 21002 20940 21003 21007
refl 20932
law 21009
subst 21000 20931 20940 21008 21010
subst 20943 20982 20944 20999 21011
subst 20943 20944 20941 20981 21012
subst 20942 20932 20941 21013 21010
= 20789 193
= 20788 42
refl 20795
law 21017
subst 21016 3140 12833 12844 21018
refl 20903
law 21020
subst 21015 20795 20940 21019 21021
subst 20936 20982 20944 20999 21022
subst 20936 20944 20941 20981 21023
subst 20936 20941 20932 21014 21024
mp 20935 20939 21025
mp 20917 20934 21026
+ 590 12596
+ 21028 1
= 21029 20859
imp 21030 89
all 21031
imp 21032 89
= 20909 21028
imp 21034 89
all 21035
imp 21036 89
+ 597 13163
= 20924 21038
imp 21039 89
all 21040
imp 21041 89
+ 21038 1
= 21043 5
imp 21044 89
all 21045
imp 21046 89
imp 21047 20928
imp 21042 21048
+ 127 12635
s 21050
+ 21051 1
= 21052 17
imp 21053 89
all 21054
imp 21055 89
= 21052 5
imp 21057 89
all 21058
imp 21059 89
imp 108 21060
imp 21056 21061
all 21062
+ 446 3140
spec 125 20932 4264
spec 21063 21064 21065
spec 21049 20902 21066
= 12597 12596
imp 21068 89
all 21069
imp 21070 89
= 740 597
imp 21072 89
all 21073
imp 21074 89
+ 13163 1
= 21076 5
imp 21077 89
all 21078
imp 21079 89
= 20924 16927
imp 21081 89
all 21082
imp 21083 89
imp 21080 21084
imp 21075 21085
+ 765 5
= 2517 21087
imp 21088 89
all 21089
imp 21090 89
imp 108 21091
imp 10930 21092
all 21093
+ 446 17
s 21095
+ 21096 1
= 21097 135
imp 21098 89
all 21099
imp 21100 89
imp 108 21101
imp 14139 21102
all 21103
all 21104
spec 2526 5 4264
spec 21105 446 21106
spec 21094 3140 21107
spec 21086 3140 21108
mp 758 21109 4264
spec 92 3140 4264
mp 21071 21110 21111
mp 21037 21067 21112
= 21064 20902
= 21028 1
imp 21115 21047
spec 110 21064 4264
spec 21116 20902 21117
+ 12833 446
= 1 20859
= 20859 1
* 446 313
* 590 16942
= 21123 1
+ 446 12833
spec 13321 12833 13322
* 446 51
+ 21127 3140
* 590 51
+ 21129 12596
= 21130 1
= 21028 1030
refl 21064
law 21133
subst 21132 3140 12833 12844 21134
= 21130 19437
spec 53 446 4264
refl 21128
law 21138
subst 21136 21127 446 21137 21139
subst 21131 21064 21125 21135 21140
* 590 313
+ 21129 12756
= 21142 21143
spec 18850 51 18851
spec 21144 1 21145
subst 21124 21128 21125 21141 21146
subst 21124 21125 21119 21126 21147
= 20859 12756
= 6 1
+ 1 51
spec 15 1 4264
spec 14 51 21152
= 1 20960
= 20960 1
s 4816
s 15723
= 21157 193
add0 1
law 21159
refl 21156
law 21161
subst 21158 4816 1 21160 21162
addS 1 0
law 21164
subst 21155 21156 193 21163 21165
refl 21151
law 21167
subst 21154 21151 193 21166 21168
subst 21150 21151 313 21153 21169
refl 20902
law 21171
subst 21149 193 313 21170 21172
subst 21121 21122 21119 21148 21173
subst 21120 20902 21119 21174 21172
subst 21115 21125 21119 21126 21135
subst 21115 21119 20902 21175 21176
mp 21114 21118 21177
mp 21033 21113 21178
mp 20913 21027 21179
mp 20868 20906 21180
= 20877 12618
imp 21182 89
all 21183
imp 21184 89
imp 186 21185
imp 15886 21186
= 3288 765
imp 21188 89
all 21189
imp 21190 89
+ 13160 1
= 21192 12641
imp 21193 89
all 21194
imp 21195 89
imp 108 21196
imp 21191 21197
all 21198
= 4369 112
imp 21200 89
all 21201
imp 21202 89
= 11860 148
imp 21204 89
all 21205
imp 21206 89
imp 108 21207
imp 21203 21208
all 21209
all 21210
spec 157 446 4264
spec 21211 446 21212
spec 21199 193 21213
spec 21187 127 21214
spec 92 446 4264
mp 15844 21215 21216
mp 1447 21217 4264
mp 20864 21181 21218
mp 20794 4264 21219
+ 20775 20788
= 21221 1
* 446 147
+ 21223 5
+ 1619 5
* 590 21225
+ 21226 17
= 21227 1
+ 12756 17
= 21227 21229
refl 21224
law 21231
subst 21230 147 112 4264 21232
subst 21228 21225 590 4264 21233
* 17 18252
+ 5 21235
+ 12833 21236
= 1 21227
+ 12833 21235
+ 21239 5
+ 1504 18246
+ 21241 17
= 21242 1
+ 21235 5
+ 12833 21244
+ 18246 17
+ 1504 21246
= 21247 4955
+ 18246 1
+ 1 18246
= 21249 21250
spec 15 21235 4264
spec 21251 5 21252
refl 21245
law 21254
subst 21248 21244 21236 21253 21255
+ 21241 1
+ 1504 21249
= 21257 21258
spec 20976 21235 20977
spec 21259 5 21260
subst 21243 21245 21237 21256 21261
= 21227 42
= 21226 1
+ 1 12949
* 446 21265
+ 5 2442
* 590 21267
= 21268 1
* 446 12949
+ 3140 21270
* 590 2442
+ 12596 21272
= 21273 1
+ 12833 21270
+ 1504 21272
= 21276 4955
= 21272 1
* 17 1605
* 112 3255
= 21280 335
refl 21279
law 21282
subst 21281 1605 18252 19351 21283
* 12798 127
* 12896 1
* 112 12756
= 21286 21287
* 1448 1
* 127 59
= 21289 21290
all 21291
spec 86 17 4264
spec 21292 446 21293
spec 21288 127 21294
* 12821 127
* 12823 446
= 21297 12833
refl 21296
law 21299
subst 21298 12821 12798 12829 21300
= 1 21297
* 12823 1
* 590 335
= 21303 21304
spec 12855 17 12856
spec 21305 127 21306
subst 21302 21296 21270 21307 21300
subst 21278 21296 21285 21301 21308
subst 21278 21285 21279 21295 21309
subst 21278 21279 21235 21284 21310
refl 21275
law 21312
subst 21277 21270 21235 21311 21313
+ 1 21272
= 21273 21315
refl 21271
law 21317
subst 21316 3140 12833 12844 21318
subst 21274 21275 21239 21314 21319
* 590 8
+ 12596 12756
= 21321 21322
spec 18850 1 18851
spec 21323 12949 21324
subst 21269 21271 21239 21320 21325
= 21226 12756
= 21225 1
+ 12949 1
spec 13030 1 13031
= 21225 13
refl 147
law 21332
subst 21331 146 12949 12970 21333
subst 21328 21329 21265 21330 21334
refl 21223
law 21336
subst 21327 147 21265 21335 21337
subst 21264 21266 21239 21326 21338
subst 21263 21223 21239 21339 21232
subst 21228 21240 21237 21262 21340
subst 21238 21224 21237 21341 21232
+ 21235 20940
+ 18246 20945
= 21344 1
+ 18246 4955
= 21346 21258
+ 18288 8
+ 18288 1
+ 5 21349
= 21348 21350
all 21351
spec 34 21235 4264
spec 21352 12833 21353
spec 21347 5 21354
subst 21345 21245 21237 21256 21355
+ 21235 20795
+ 18246 20788
= 21358 21249
refl 21357
law 21360
subst 21359 20795 20940 21019 21361
+ 1 20788
= 21221 21363
= 20775 1
* 18252 17
= 19707 1
* 127 12798
= 18721 1
* 12949 446
* 2442 1
* 112 3140
= 21371 21372
spec 21292 127 21293
spec 21373 446 21374
* 146 446
= 18738 12826
refl 21376
law 21378
subst 21377 146 12949 12970 21379
= 1 18738
* 1619 1
* 446 335
= 21382 21383
spec 19147 17 19148
spec 21384 446 21385
subst 21381 21376 21368 21386 21379
subst 21369 21376 21370 21380 21387
subst 21369 21370 21235 21375 21388
* 127 12821
= 19713 3140
refl 21390
law 21392
subst 21391 12821 12798 12829 21393
spec 19646 17 19647
subst 21367 21390 21368 21394 21395
subst 21367 21368 21235 21389 21396
= 20775 2399
refl 20735
law 21399
subst 21398 1605 18252 19351 21400
subst 21365 21366 21235 21397 21401
refl 20796
law 21403
subst 21364 20735 21235 21402 21404
subst 21222 21357 21343 21362 21405
subst 21222 21343 21237 21356 21406
subst 21222 21237 21224 21342 21407
subst 21222 21224 590 21234 21408
mp 20797 21220 21409
intro 21410
mp 20800 20858 21411
intro 21412
mp 20748 4264 4264
intro 21414
intro 21415
mp 20750 4264 21416
intro 21417
dne 21418
mp 20748 21413 21419
intro 21420
mp 1447 4264 4264
intro 21422
intro 21423
mp 20750 4264 21424
intro 21425
dne 21426
mp 1447 21421 21427
intro 21428
mp 20751 21429 4264
mp 20787 4264 21430
intro 21431
gen 21432
mp 20753 20764 21433
intro 21434
dne 21435
intro 21436
mp 2529 4264 4264
intro 21438
intro 21439
mp 2531 4264 21440
intro 21441
dne 21442
mp 2529 21437 21443
intro 21444
mp 2531 4264 21424
intro 21446
dne 21447
mp 1447 21445 21448
intro 21449
mp 2532 21450 4264
mp 20747 4264 21451
intro 21452
gen 21453
mp 2534 20724 21454
intro 21455
dne 21456
intro 21457
intro 21458
intro 21459
intro 21460
gen 21461
gen 21462
gen 21463
gen 21464
gen 21465
mp 2582 20717 21466
intro 21467
+ 636 17
+ 21469 1
= 21470 135
imp 21471 89
all 21472
imp 21473 89
= 2517 21469
imp 21475 89
all 21476
imp 21477 89
s 1177
+ 21479 1
+ 638 112
= 21480 21481
imp 21482 89
all 21483
imp 21484 89
+ 21481 1
= 21486 5
imp 21487 89
all 21488
imp 21489 89
= 21480 5
imp 21491 89
all 21492
imp 21493 89
imp 21490 21494
imp 21485 21495
s 14233
+ 21497 1
= 21498 17
imp 21499 89
all 21500
imp 21501 89
= 21498 5
imp 21503 89
all 21504
imp 21505 89
imp 108 21506
imp 21502 21507
all 21508
+ 380 5
s 135
spec 125 21511 4264
spec 21509 21510 21512
spec 21496 25 21513
= 21511 21510
= 2516 1
imp 21516 21494
spec 110 21511 4264
spec 21517 21510 21518
= 1 21469
s 128
= 637 21521
spec 11 112 4264
spec 21522 5 21523
refl 21510
law 21525
subst 21520 21510 21511 21524 21526
mp 21515 21519 21527
mp 21478 21514 21528
= 21486 17400
imp 21530 89
all 21531
imp 21532 89
imp 121 21533
imp 2737 21534
+ 15003 1
= 21536 553
imp 21537 89
all 21538
imp 21539 89
imp 108 21540
imp 9507 21541
all 21542
= 1023 112
imp 21544 89
all 21545
imp 21546 89
+ 1022 17
+ 21548 1
= 21549 135
imp 21550 89
all 21551
imp 21552 89
imp 108 21553
imp 21547 21554
all 21555
all 21556
spec 144 380 4264
spec 21557 17 21558
spec 21543 5 21559
spec 21535 1 21560
mp 1305 21561 4264
mp 108 21562 4264
mp 21474 21529 21563
intro 21564
intro 21565
gen 21566
gen 21567
gen 21568
gen 21569
mp 2527 21468 21570
intro 21571
s 18258
+ 21573 1
= 21574 2482
imp 21575 89
all 21576
imp 21577 89
+ 2487 18258
= 17 21579
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
imp 21578 21584
imp 21585 89
imp 21586 89
imp 2479 21587
imp 21588 89
imp 21589 89
imp 258 21590
imp 21591 89
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
all 21596
imp 21597 89
= 169 1222
imp 21599 89
all 21600
imp 21601 89
imp 21602 20602
all 21603
all 21604
* 13993 5
s 21606
= 637 21607
imp 21608 89
all 21609
imp 21610 89
* 1 21607
+ 21612 127
= 17 21613
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
imp 21611 21618
imp 21619 89
imp 21620 89
imp 21605 21621
imp 21622 89
imp 21623 89
imp 258 21624
imp 21625 89
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
= 740 21607
imp 21633 89
all 21634
imp 21635 89
+ 21612 112
= 17 21637
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
imp 21636 21642
imp 21643 89
imp 21644 89
imp 21605 21645
imp 21646 89
imp 21647 89
imp 258 21648
imp 21649 89
imp 21650 89
all 21651
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
imp 21656 104
imp 21632 21657
= 169 1187
imp 21659 89
all 21660
imp 21661 89
imp 21662 20654
all 21663
all 21664
* 14350 5
s 21666
= 637 21667
imp 21668 89
all 21669
imp 21670 89
* 1 21667
+ 21672 127
= 17 21673
imp 21674 89
all 21675
imp 21676 89
imp 21677 89
imp 21671 21678
imp 21679 89
imp 21680 89
imp 21665 21681
imp 21682 89
imp 21683 89
imp 258 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
= 740 21667
imp 21693 89
all 21694
imp 21695 89
+ 21672 112
= 17 21697
imp 21698 89
all 21699
imp 21700 89
imp 21701 89
imp 21696 21702
imp 21703 89
imp 21704 89
imp 21665 21705
imp 21706 89
imp 21707 89
imp 258 21708
imp 21709 89
imp 21710 89
all 21711
imp 21712 89
imp 21713 89
all 21714
imp 21715 89
imp 21716 104
imp 21692 21717
all 21718
* 5 1179
s 21720
+ 21721 1
= 21722 283
imp 21723 89
all 21724
imp 21725 89
+ 288 21720
= 127 21727
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
imp 21726 21732
imp 21733 89
imp 277 21734
imp 948 21735
all 21736
all 21737
imp 21738 1005
imp 21739 89
imp 21740 89
imp 258 21741
imp 21742 89
imp 21743 89
all 21744
imp 21745 89
imp 21746 89
all 21747
imp 21748 89
imp 21738 967
imp 21750 89
imp 21751 89
imp 258 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
all 21758
imp 21759 89
imp 21760 104
imp 21749 21761
all 21762
all 21763
spec 2426 112 4264
spec 21764 168 21765
spec 21719 1 21766
spec 21658 2508 21767
mp 2507 21768 4264
s 13001
+ 21770 1
= 21771 21607
imp 21772 89
all 21773
imp 21774 89
+ 21612 13001
= 17 21776
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 21775 21781
imp 21782 89
imp 21783 89
imp 21605 21784
imp 21785 89
imp 21786 89
imp 258 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 20616 21795
imp 758 20654
all 21797
all 21798
imp 21799 836
imp 21800 89
imp 21801 89
imp 258 21802
imp 21803 89
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
all 21808
imp 21809 89
imp 852 20654
all 21811
all 21812
s 13186
+ 21814 1
= 21815 861
imp 21816 89
all 21817
imp 21818 89
+ 866 13186
= 17 21820
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
imp 21819 21825
imp 21826 89
imp 21827 89
imp 21813 21828
imp 21829 89
imp 21830 89
imp 258 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
imp 21810 21839
all 21840
spec 2471 112 4264
spec 21841 17 21842
spec 21796 5 21843
mp 2421 21844 4264
mp 21598 21769 21845
intro 21846
intro 21847
gen 21848
gen 21849
gen 21850
gen 21851
mp 2515 21572 21852
intro 21853
s 18279
+ 21855 1
= 21856 21607
imp 21857 89
all 21858
imp 21859 89
+ 21612 18279
= 17 21861
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
imp 21860 21866
imp 21867 89
imp 21868 89
imp 21605 21869
imp 21870 89
imp 21871 89
imp 258 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
= 7 459
imp 21881 89
all 21882
imp 21883 89
* 1 459
+ 21885 5
= 590 21886
imp 21887 89
all 21888
imp 21889 89
imp 21890 89
imp 21884 21891
imp 21892 89
imp 21893 277
imp 21602 21894
all 21895
all 21896
imp 21897 89
imp 21868 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
imp 21903 89
all 21904
imp 606 277
imp 21662 21906
all 21907
all 21908
imp 21909 89
imp 21704 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
imp 21915 89
all 21916
imp 21917 89
= 798 767
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
imp 764 21923
imp 21924 89
imp 21925 277
imp 758 21926
all 21927
all 21928
imp 21929 89
imp 754 21930
imp 21931 89
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
all 21938
all 21939
spec 790 5 4264
spec 21940 1 21941
spec 788 380 21942
spec 21918 12949 21943
s 18555
+ 21945 1
= 21946 21667
imp 21947 89
all 21948
imp 21949 89
+ 21672 18555
= 17 21951
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
imp 21950 21956
imp 21957 89
imp 21958 89
imp 21665 21959
imp 21960 89
imp 21961 89
imp 258 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
imp 21967 89
all 21968
imp 21969 89
imp 14597 21735
all 21971
all 21972
* 597 798
s 21974
+ 21975 1
= 21976 14602
imp 21977 89
all 21978
imp 21979 89
+ 14607 21974
= 17 21981
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
imp 21980 21986
imp 21987 89
imp 21988 89
imp 21973 21989
imp 21990 89
imp 21991 89
imp 258 21992
imp 21993 89
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
= 112 251
imp 22001 89
all 22002
imp 22003 89
imp 22004 89
imp 249 22005
imp 22006 89
= 446 270
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
imp 268 22012
imp 22013 89
= 446 20646
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
imp 20645 22019
imp 22020 89
imp 22014 22021
imp 21662 22022
all 22023
all 22024
= 112 21951
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
imp 21950 22030
imp 22031 89
imp 22032 89
imp 22025 22033
imp 22034 89
imp 22035 89
imp 22007 22036
imp 22037 89
imp 22038 89
all 22039
imp 22040 89
spec 21998 5 4264
spec 22039 1 4264
s 17269
= 243 22044
imp 22045 89
all 22046
imp 22047 89
* 1 22044
+ 22049 51
= 127 22050
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
imp 22048 22055
imp 22056 89
= 313 848
imp 22058 89
all 22059
imp 22060 89
= 313 1022
imp 22062 89
all 22063
imp 22064 89
s 4639
= 7 22066
imp 22067 89
all 22068
imp 22069 89
* 1 22066
+ 22071 5
= 446 22072
imp 22073 89
all 22074
imp 22075 89
imp 22076 89
imp 22070 22077
imp 22078 89
s 4683
= 7 22080
imp 22081 89
all 22082
imp 22083 89
* 1 22080
+ 22085 5
= 112 22086
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
imp 22084 22091
imp 22092 89
imp 22079 22093
imp 22065 22094
spec 21896 0 4264
spec 22095 51 22096
spec 317 446 4264
mp 22061 22097 22098
mp 22057 22099 4264
mp 258 4264 22100
= 5 597
imp 22102 89
* 281 446
s 22104
= 20589 22105
imp 22106 89
all 22107
imp 22108 89
* 1 22105
+ 22110 20587
= 590 22111
imp 22112 89
all 22113
imp 22114 89
imp 22115 89
imp 22109 22116
imp 22117 89
= 14583 1222
imp 22119 89
all 22120
imp 22121 89
= 13586 1187
imp 22123 89
all 22124
imp 22125 89
* 1793 590
s 22127
= 7 22128
imp 22129 89
all 22130
imp 22131 89
* 1 22128
+ 22133 5
= 597 22134
imp 22135 89
all 22136
imp 22137 89
imp 22138 89
imp 22132 22139
imp 22140 89
= 7 1795
imp 22142 89
all 22143
imp 22144 89
+ 1800 5
= 446 22146
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
imp 22145 22151
imp 22152 89
imp 22141 22153
imp 22126 22154
imp 774 21893
imp 14597 22156
all 22157
spec 22158 6 4264
spec 22155 13223 22159
= 13586 6
imp 22161 89
all 22162
imp 22163 89
imp 20509 22164
spec 175 6 4264
spec 22165 597 22166
mp 1116 22167 4264
mp 22122 22160 22168
* 380 590
s 22170
= 7 22171
imp 22172 89
all 22173
imp 22174 89
* 1 22171
+ 22176 5
= 597 22177
imp 22178 89
all 22179
imp 22180 89
imp 22181 89
imp 22175 22182
imp 22183 89
= 20641 22128
imp 22185 89
all 22186
imp 22187 89
+ 22133 20639
= 597 22189
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
imp 22188 22194
imp 22195 89
imp 22184 22196
imp 12634 22197
* 281 597
s 22199
= 21722 22200
imp 22201 89
all 22202
imp 22203 89
* 1 22200
+ 22205 21720
= 765 22206
imp 22207 89
all 22208
imp 22209 89
imp 22210 89
imp 22204 22211
imp 22212 89
imp 774 22213
imp 1218 22214
all 22215
spec 22216 5 4264
spec 22198 1 22217
mp 1116 22218 4264
all 22158
imp 3012 808
all 22221
all 22222
= 740 1187
imp 22224 89
all 22225
imp 22226 89
imp 699 22184
imp 22227 22228
imp 22223 22229
* 168 798
s 22231
= 7 22232
imp 22233 89
all 22234
imp 22235 89
* 1 22232
+ 22237 5
= 1036 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 22236 22243
imp 22244 89
imp 22245 774
imp 2834 22246
all 22247
all 22248
imp 21893 774
imp 14597 22250
imp 22249 22251
all 22252
* 168 1036
s 22254
= 7 22255
imp 22256 89
all 22257
imp 22258 89
* 1 22255
+ 22260 5
= 1179 22261
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
imp 22259 22266
imp 22267 89
imp 22268 807
imp 589 22269
all 22270
all 22271
imp 606 807
imp 815 22273
imp 22272 22274
all 22275
all 22276
* 168 1179
s 22278
= 7 22279
imp 22280 89
all 22281
imp 22282 89
* 1 22279
+ 22284 5
= 1084 22285
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
imp 22283 22290
imp 22291 89
= 1036 599
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
imp 596 22297
imp 22298 89
imp 22292 22299
imp 589 22300
all 22301
all 22302
= 765 718
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
imp 716 22308
imp 22309 89
imp 22310 22245
imp 815 22311
imp 22303 22312
all 22313
all 22314
all 22315
* 168 1084
s 22317
= 7 22318
imp 22319 89
all 22320
imp 22321 89
* 1 22318
+ 22323 5
= 1047 22324
imp 22325 89
all 22326
imp 22327 89
imp 22328 89
imp 22322 22329
imp 22330 89
imp 22331 606
imp 589 22332
all 22333
all 22334
imp 822 22268
imp 815 22336
imp 22335 22337
all 22338
all 22339
all 22340
all 22341
= 1076 800
imp 22343 89
all 22344
imp 22345 89
imp 22346 89
imp 797 22347
imp 22348 89
imp 22349 606
imp 589 22350
all 22351
all 22352
= 1084 599
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
imp 596 22358
imp 22359 89
imp 822 22360
imp 815 22361
imp 22353 22362
all 22363
all 22364
all 22365
all 22366
all 22367
spec 831 446 4264
spec 22368 127 22369
spec 22342 112 22370
spec 22316 17 22371
spec 22277 1022 22372
spec 22253 5 22373
spec 22230 1 22374
mp 22220 22375 4264
mp 21602 22376 4264
mp 277 22377 4264
mp 21893 22219 22378
mp 22118 22169 22379
intro 22380
imp 1456 20509
imp 121 22382
spec 210 5 4264
spec 22383 597 22384
= 740 6
imp 22386 89
all 22387
imp 22388 89
imp 22389 121
spec 349 5 4264
spec 22390 597 22391
mp 21602 22392 4264
mp 6417 22385 22393
mp 22103 22394 4264
mp 1116 22381 22395
mp 20601 4264 22396
intro 22397
* 17 1036
s 22399
+ 22400 1
s 6
* 22402 127
s 22403
= 22401 22404
imp 22405 89
all 22406
imp 22407 89
* 1 22404
+ 22409 22399
= 446 22410
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
imp 22408 22415
imp 22416 89
subst 1652 5 597 4264 15504
* 3016 127
s 22419
= 20641 22420
imp 22421 89
all 22422
imp 22423 89
* 1 22420
+ 22425 20639
= 446 22426
imp 22427 89
all 22428
imp 22429 89
imp 22430 89
imp 22424 22431
imp 22432 89
= 7 16117
imp 22434 89
all 22435
imp 22436 89
* 1 16117
+ 22438 5
= 127 22439
imp 22440 89
all 22441
imp 22442 89
imp 22443 89
imp 22437 22444
imp 22445 89
= 1023 16117
imp 22447 89
all 22448
imp 22449 89
+ 22438 597
= 127 22451
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
imp 22450 22456
imp 22457 89
= 3225 16144
imp 22459 89
all 22460
imp 22461 89
* 1 16144
+ 22463 765
= 446 22464
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
imp 22462 22469
imp 22470 89
= 7 16144
imp 22472 89
all 22473
imp 22474 89
+ 22463 5
= 446 22476
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
imp 22475 22481
imp 22482 89
= 597 1
imp 22483 22484
imp 22471 22485
= 169 16171
imp 22487 89
all 22488
imp 22489 89
* 1 16171
+ 22491 17
= 590 22492
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
imp 22490 22497
imp 22498 89
= 7 16171
imp 22500 89
all 22501
imp 22502 89
+ 22491 5
= 590 22504
imp 22505 89
all 22506
imp 22507 89
imp 22508 89
imp 22503 22509
imp 22510 89
imp 22511 104
imp 22499 22512
all 22513
= 169 22171
imp 22515 89
all 22516
imp 22517 89
+ 22176 17
= 597 22519
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
imp 22518 22524
imp 22525 89
imp 22184 104
imp 22526 22527
all 22528
all 22529
= 765 540
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
imp 538 22535
imp 22536 89
= 765 692
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
imp 691 22542
imp 22543 89
imp 22544 104
imp 22537 22545
all 22546
all 22547
all 22548
spec 705 112 4264
spec 22549 17 22550
spec 22530 597 22551
spec 22514 590 22552
spec 22486 1 22553
* 1222 446
s 22555
= 1023 22556
imp 22557 89
all 22558
imp 22559 89
* 1 22556
+ 22561 597
= 590 22562
imp 22563 89
all 22564
imp 22565 89
imp 22566 89
imp 22560 22567
imp 22568 89
= 3225 1222
imp 22570 89
all 22571
imp 22572 89
= 3282 1187
imp 22574 89
all 22575
imp 22576 89
* 1187 590
s 22578
= 7 22579
imp 22580 89
all 22581
imp 22582 89
* 1 22579
+ 22584 5
= 597 22585
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
imp 22583 22590
imp 22591 89
imp 22592 22483
imp 22577 22593
spec 22158 597 4264
spec 22594 590 22595
spec 92 1022 4264
mp 22573 22596 22597
mp 22569 22598 4264
mp 22458 22554 22599
= 169 503
imp 22601 89
all 22602
imp 22603 89
* 1 503
+ 22605 17
= 446 22606
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
imp 22604 22611
imp 22612 89
subst 22613 5 597 4264 4264
mp 22446 22600 22614
subst 22433 590 1 22615 4264
subst 22417 597 5 22418 22616
mp 20601 4264 22617
intro 22618
mp 22103 22398 22619
intro 22620
dne 22621
intro 22622
intro 22623
gen 22624
gen 22625
mp 21605 4264 22626
mp 21868 22627 4264
intro 22628
mp 21871 22101 22629
intro 22630
mp 21874 22043 22631
intro 22632
mp 22041 22042 22633
intro 22634
intro 22635
mp 21897 4264 4264
intro 22637
intro 22638
mp 21899 4264 22639
intro 22640
dne 22641
mp 21897 22636 22642
intro 22643
mp 21868 4264 4264
intro 22645
intro 22646
mp 21899 4264 22647
intro 22648
dne 22649
mp 21868 22644 22650
intro 22651
mp 21900 22652 4264
mp 22000 4264 22653
intro 22654
gen 22655
mp 21902 4264 22656
intro 22657
dne 22658
mp 21970 4264 22659
intro 22660
gen 22661
mp 21905 21944 22662
intro 22663
dne 22664
intro 22665
mp 754 4264 4264
intro 22667
intro 22668
mp 2431 4264 22669
intro 22670
dne 22671
mp 754 22666 22672
intro 22673
mp 2430 4264 4264
intro 22675
intro 22676
mp 2431 4264 22677
intro 22678
dne 22679
mp 2430 22674 22680
intro 22681
mp 2432 4264 4264
intro 22683
intro 22684
mp 2434 4264 22685
intro 22686
dne 22687
mp 2432 22682 22688
intro 22689
mp 258 4264 4264
intro 22691
intro 22692
mp 2434 4264 22693
intro 22694
dne 22695
mp 258 22690 22696
intro 22697
mp 2435 22698 4264
mp 21880 4264 22699
intro 22700
gen 22701
mp 2437 4264 22702
intro 22703
dne 22704
mp 21598 4264 22705
intro 22706
gen 22707
mp 2440 4264 22708
intro 22709
dne 22710
intro 22711
gen 22712
gen 22713
gen 22714
mp 2472 21854 22715
intro 22716
= 637 2482
imp 22718 89
all 22719
imp 22720 89
+ 2487 127
= 17 22722
imp 22723 89
all 22724
imp 22725 89
imp 22726 89
imp 22721 22727
imp 22728 89
imp 22729 89
imp 2479 22730
imp 22731 89
imp 22732 89
imp 258 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
imp 22738 89
all 22739
imp 22740 89
imp 2507 104
imp 22741 22742
all 22743
all 22744
imp 2425 22745
all 22746
imp 20565 2689
imp 22748 89
imp 22749 89
imp 258 22750
imp 22751 89
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
all 22756
imp 22757 89
imp 20576 104
imp 22758 22759
all 22760
all 22761
ind 2425
imp 262 2384
all 22764
all 22765
imp 22766 906
imp 22767 89
imp 22768 89
imp 258 22769
imp 22770 89
imp 22771 89
all 22772
imp 22773 89
imp 22774 89
all 22775
imp 22776 89
imp 22777 918
spec 1535 17 4264
spec 22778 1 22779
mp 20576 22780 4264
subst 2593 1 51 22781 4271
spec 22778 5 22779
mp 22758 22783 4264
subst 1455 51 1 22782 22784
intro 22785
intro 22786
gen 22787
gen 22788
mp 22762 22763 22789
= 17 12876
imp 22791 89
imp 20616 22792
imp 22793 89
imp 22794 89
all 22795
imp 1701 20654
all 22797
all 22798
imp 22799 20182
imp 22800 89
imp 22801 89
imp 258 22802
imp 22803 89
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
imp 22810 20670
imp 22811 89
imp 22812 89
all 22813
imp 22814 89
imp 21656 22815
imp 21813 933
imp 22817 89
imp 22818 89
imp 258 22819
imp 22820 89
imp 22821 89
all 22822
imp 22823 89
imp 22824 89
all 22825
imp 22826 89
= 5 12826
imp 22828 89
imp 21760 22829
imp 22830 89
imp 22831 89
all 22832
imp 22833 89
imp 22827 22834
all 22835
spec 2409 112 4264
spec 22836 17 22837
spec 22816 5 22838
mp 22741 22839 4264
= 17 12833
imp 22841 89
imp 22810 22842
imp 22843 89
imp 22844 89
all 22845
imp 1218 21735
all 22847
all 22848
imp 22849 16005
imp 22850 89
imp 22851 89
imp 258 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
all 22858
imp 22859 89
imp 22860 22829
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
imp 21716 22865
imp 852 21735
all 22867
all 22868
imp 22869 933
imp 22870 89
imp 22871 89
imp 258 22872
imp 22873 89
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
* 5 1084
s 22881
+ 22882 1
= 22883 283
imp 22884 89
all 22885
imp 22886 89
+ 288 22881
= 127 22888
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 22887 22893
imp 22894 89
imp 277 22895
imp 948 22896
all 22897
all 22898
imp 22899 967
imp 22900 89
imp 22901 89
imp 258 22902
imp 22903 89
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
all 22908
imp 22909 89
= 5 13177
imp 22911 89
imp 22910 22912
imp 22913 89
imp 22914 89
all 22915
imp 22916 89
imp 22880 22917
all 22918
spec 2409 127 4264
spec 22919 112 22920
spec 22866 5 22921
mp 21632 22922 4264
= 12954 1
mp 22841 4264 4264
intro 22925
intro 22926
mp 22843 4264 22927
intro 22928
dne 22929
subst 3185 17 12833 22930 14724
= 12954 12826
imp 22799 1720
imp 22933 89
imp 22934 89
imp 258 22935
imp 22936 89
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
imp 22849 1686
imp 22944 89
imp 22945 89
imp 258 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
all 22952
imp 22953 89
imp 22860 1455
imp 22954 22955
imp 1183 22896
all 22957
all 22958
imp 22959 1361
imp 22960 89
imp 22961 89
imp 258 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
imp 22967 89
all 22968
imp 22969 89
imp 22959 17180
imp 22971 89
imp 22972 89
imp 258 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
imp 22981 104
imp 22970 22982
all 22983
spec 22984 5 4264
spec 22956 1 22985
= 112 4741
imp 22987 89
imp 22943 22988
mp 22943 4264 4264
intro 22990
intro 22991
mp 22989 4264 22992
intro 22993
dne 22994
mp 22943 22986 22995
mp 22810 4264 4264
intro 22997
intro 22998
mp 22843 4264 22999
intro 23000
dne 23001
mp 22810 22996 23002
refl 4741
law 23004
subst 22932 5 1 23003 23005
subst 22924 12833 17 22931 23006
mp 22987 4264 4264
intro 23008
intro 23009
mp 22989 4264 23010
intro 23011
dne 23012
subst 4679 4741 17 23007 23013
mp 14697 4264 23014
intro 23015
gen 23016
mp 22846 22923 23017
intro 23018
dne 23019
mp 37 4264 23020
intro 23021
gen 23022
mp 22796 22840 23023
intro 23024
dne 23025
intro 23026
intro 23027
gen 23028
gen 23029
intro 23030
gen 23031
mp 22747 22790 23032
gen 23033
mp 2427 22717 23034
intro 23035
imp 22796 89
= 112 12833
imp 23038 89
imp 22810 23039
imp 23040 89
imp 23041 89
all 23042
imp 23043 89
s 17243
= 7 23045
imp 23046 89
all 23047
imp 23048 89
* 1 23045
+ 23050 5
= 112 23051
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
imp 23049 23056
imp 23057 89
imp 23058 89
all 23059
imp 22014 89
all 23061
imp 23062 89
all 23063
spec 417 5 4264
spec 23064 1 23065
spec 415 112 23066
= 127 12826
imp 23068 89
imp 22860 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
spec 23072 1 4264
= 127 251
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
imp 249 23080
imp 23081 89
= 590 270
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
imp 268 23087
imp 23088 89
= 590 20594
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
imp 20593 23094
imp 23095 89
imp 23089 23096
imp 1116 23097
all 23098
all 23099
= 169 1121
imp 23101 89
all 23102
imp 23103 89
+ 1126 17
= 127 23105
imp 23106 89
all 23107
imp 23108 89
imp 23109 89
imp 23104 23110
imp 23111 89
imp 23112 89
imp 23100 23113
imp 23114 89
imp 23115 89
imp 23082 23116
imp 23117 89
imp 23118 89
all 23119
imp 23120 89
spec 22808 17 4264
= 243 22080
imp 23123 89
all 23124
imp 23125 89
+ 22085 51
= 112 23127
imp 23128 89
all 23129
imp 23130 89
imp 23131 89
imp 23126 23132
imp 23133 89
* 281 127
s 23135
= 2371 23136
imp 23137 89
all 23138
imp 23139 89
* 1 23136
+ 23141 2369
= 446 23142
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
imp 23140 23147
imp 23148 89
imp 822 23149
imp 948 23150
all 23151
all 23152
imp 23153 23059
imp 23154 89
imp 23155 89
imp 23134 23156
imp 23157 89
spec 23119 5 4264
mp 23134 4264 4264
= 7 462
imp 23161 89
all 23162
imp 23163 89
* 1 462
+ 23165 5
= 590 23166
imp 23167 89
all 23168
imp 23169 89
imp 23170 89
imp 23164 23171
imp 23172 89
* 1793 446
s 23174
= 20589 23175
imp 23176 89
all 23177
imp 23178 89
* 1 23175
+ 23180 20587
= 590 23181
imp 23182 89
all 23183
imp 23184 89
imp 23185 89
imp 23179 23186
imp 23187 89
imp 23173 23188
imp 14492 23189
* 281 590
s 23191
= 20641 23192
imp 23193 89
all 23194
imp 23195 89
* 1 23192
+ 23197 20639
= 597 23198
imp 23199 89
all 23200
imp 23201 89
imp 23202 89
imp 23196 23203
imp 23204 89
imp 606 23205
imp 21662 23206
all 23207
spec 23208 5 4264
spec 23190 1 23209
= 3719 1022
imp 23211 89
all 23212
imp 23213 89
= 3288 5
imp 23215 89
all 23216
imp 23217 89
imp 23218 20509
imp 12612 23219
spec 20514 590 20515
spec 23220 848 23221
mp 948 23222 4264
spec 102 590 4264
mp 23214 23223 23224
mp 2476 23210 23225
mp 822 23226 4264
intro 23227
intro 23228
gen 23229
gen 23230
mp 23153 4264 23231
mp 23058 23232 4264
intro 23233
mp 23155 23160 23234
intro 23235
mp 23158 23159 23236
intro 23237
mp 23121 23122 23238
intro 23239
mp 22810 4264 23240
* 2480 17
s 23242
= 1506 23243
imp 23244 89
all 23245
imp 23246 89
* 1 23243
+ 23248 1504
= 112 23249
imp 23250 89
all 23251
imp 23252 89
imp 23253 89
imp 23247 23254
imp 23255 89
= 637 23243
imp 23257 89
all 23258
imp 23259 89
+ 23248 127
= 112 23261
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
imp 23260 23266
imp 23267 89
* 13993 112
s 23269
= 1046 23270
imp 23271 89
all 23272
imp 23273 89
* 1 23270
+ 23275 446
= 127 23276
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
imp 23274 23281
imp 23282 89
= 7 23270
imp 23284 89
all 23285
imp 23286 89
+ 23275 5
= 127 23288
imp 23289 89
all 23290
imp 23291 89
imp 23292 89
imp 23287 23293
imp 23294 89
imp 23295 4679
imp 23283 23296
* 14350 127
s 23298
= 169 23299
imp 23300 89
all 23301
imp 23302 89
* 1 23299
+ 23304 17
= 446 23305
imp 23306 89
all 23307
imp 23308 89
imp 23309 89
imp 23303 23310
imp 23311 89
= 7 23299
imp 23313 89
all 23314
imp 23315 89
+ 23304 5
= 446 23317
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
imp 23316 23322
imp 23323 89
imp 23324 104
imp 23312 23325
all 23326
= 169 462
imp 23328 89
all 23329
imp 23330 89
+ 23165 17
= 590 23332
imp 23333 89
all 23334
imp 23335 89
imp 23336 89
imp 23331 23337
imp 23338 89
imp 23173 104
imp 23339 23340
all 23341
all 23342
= 597 540
imp 23344 89
all 23345
imp 23346 89
imp 23347 89
imp 538 23348
imp 23349 89
= 597 692
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
imp 691 23355
imp 23356 89
imp 23357 104
imp 23350 23358
all 23359
all 23360
all 23361
spec 705 17 4264
spec 23362 5 23363
spec 23343 636 23364
spec 23327 112 23365
spec 23297 12833 23366
mp 23268 23367 4264
= 1046 638
imp 23369 89
all 23370
imp 23371 89
= 9371 848
imp 23373 89
all 23374
imp 23375 89
s 17246
= 7 23377
imp 23378 89
all 23379
imp 23380 89
* 1 23377
+ 23382 5
= 127 23383
imp 23384 89
all 23385
imp 23386 89
imp 23387 89
imp 23381 23388
imp 23389 89
= 2341 23270
imp 23391 89
all 23392
imp 23393 89
+ 23275 2339
= 127 23395
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
imp 23394 23400
imp 23401 89
imp 23390 23402
imp 23376 23403
imp 2476 23150
all 23405
spec 23406 127 4264
spec 23404 1 23407
spec 92 636 4264
mp 23372 23408 23409
mp 23058 23410 4264
mp 23256 23368 23411
mp 23038 23241 23412
intro 23413
mp 23041 23075 23414
intro 23415
mp 23074 4264 23416
intro 23417
gen 23418
mp 23060 23067 23419
intro 23420
dne 23421
intro 23422
mp 932 4264 4264
intro 23424
intro 23425
mp 2358 4264 23426
intro 23427
dne 23428
mp 932 23423 23429
intro 23430
mp 2357 4264 4264
intro 23432
intro 23433
mp 2358 4264 23434
intro 23435
dne 23436
mp 2357 23431 23437
intro 23438
mp 2359 4264 4264
intro 23440
intro 23441
mp 2361 4264 23442
intro 23443
dne 23444
mp 2359 23439 23445
intro 23446
mp 2361 4264 22693
intro 23448
dne 23449
mp 258 23447 23450
intro 23451
mp 2362 23452 4264
mp 23044 4264 23453
intro 23454
gen 23455
mp 2364 4264 23456
intro 23457
dne 23458
mp 23037 4264 23459
intro 23460
gen 23461
mp 2367 4264 23462
intro 23463
dne 23464
intro 23465
gen 23466
gen 23467
gen 23468
mp 2410 23036 23469
intro 23470
= 1537 127
imp 23472 89
imp 501 23473
imp 23474 89
imp 23475 89
all 23476
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 326 23481
spec 2327 5 4264
spec 23482 1 23483
mp 326 23484 13747
imp 1497 89
all 23486
imp 23487 89
imp 1595 191
imp 1453 89
all 23490
imp 23491 89
imp 441 23492
imp 23493 89
imp 23489 23494
imp 23495 89
imp 23496 89
all 23497
imp 23498 89
spec 23497 5 4264
imp 1595 1467
+ 1438 1
= 23502 446
imp 23503 89
imp 1447 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 441 23509
imp 23510 89
imp 23501 23511
imp 23512 89
imp 1477 23513
imp 1028 1306
+ 12821 1
= 23516 590
imp 23517 89
imp 1604 23518
imp 23519 89
imp 23520 89
all 23521
imp 23522 89
imp 1600 23523
imp 23524 89
imp 23515 23525
imp 23526 89
imp 1453 23527
all 23528
= 1473 597
imp 23530 89
imp 1472 23531
imp 23532 89
imp 23533 89
all 23534
imp 23535 89
imp 571 23536
imp 23537 89
imp 1468 23538
imp 23539 89
imp 6302 23540
all 23541
all 23542
spec 1545 112 4264
spec 23543 17 23544
spec 23529 5 23545
spec 23514 1 23546
mp 1541 23547 4264
mp 1484 23500 23548
intro 23549
mp 23499 4264 23550
intro 23551
gen 23552
mp 2321 4264 23553
intro 23554
dne 23555
mp 23488 4264 23556
intro 23557
gen 23558
mp 2324 23485 23559
intro 23560
dne 23561
mp 2336 4264 23562
intro 23563
imp 191 2602
* 5 0
+ 23566 1
= 23567 17
imp 23568 89
imp 234 23569
imp 23570 89
imp 23571 89
all 23572
imp 23573 89
imp 326 23574
imp 23575 89
imp 23565 23576
imp 23577 89
spec 2334 0 4264
mp 23565 4264 20503
imp 326 13735
spec 189 0 4264
spec 23581 1 23582
mp 326 23583 4264
mp 13734 23584 13776
intro 23585
dne 23586
intro 23587
mp 23575 23580 23588
intro 23589
mp 23578 23579 23590
intro 23591
mp 2336 4264 23592
intro 23593
mp 192 23564 23594
intro 23595
dne 23596
gen 23597
gen 23598
mp 2338 23471 23599
intro 23600
spec 419 1 4264
mp 326 23602 4264
imp 1493 89
all 23604
imp 23605 89
= 1537 446
imp 23607 89
imp 501 23608
imp 23609 89
imp 23610 89
all 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
subst 1652 5 193 4264 15504
= 7 168
imp 23618 89
all 23619
imp 23620 89
+ 979 5
= 23622 127
imp 23623 89
all 23624
imp 23625 89
imp 23626 89
imp 23621 23627
imp 23628 89
imp 23629 89
all 23630
spec 397 1 4264
spec 396 17 23632
* 380 5
+ 23634 1
= 23635 446
imp 23636 89
imp 15517 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
+ 643 1
= 23646 590
imp 23647 89
imp 1854 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
spec 23654 1 4264
imp 661 23624
imp 23658 89
spec 23640 5 4264
mp 661 4264 4264
mp 23623 23661 4264
intro 23662
mp 23659 23660 23663
intro 23664
mp 23642 23657 23665
intro 23666
mp 23656 4264 23667
intro 23668
gen 23669
mp 23625 4264 23670
intro 23671
dne 23672
intro 23673
mp 23626 4264 4264
intro 23675
intro 23676
mp 23628 4264 23677
intro 23678
dne 23679
mp 23626 23674 23680
intro 23681
mp 23621 4264 4264
intro 23683
intro 23684
mp 23628 4264 23685
intro 23686
dne 23687
mp 23621 23682 23688
intro 23689
mp 23629 23690 4264
mp 23645 4264 23691
intro 23692
gen 23693
mp 23631 23633 23694
intro 23695
dne 23696
subst 23616 193 5 23617 23697
mp 23606 4264 23698
intro 23699
gen 23700
mp 196 23603 23701
intro 23702
dne 23703
intro 23704
gen 23705
gen 23706
mp 2328 23601 23707
intro 23708
imp 1317 5410
all 23710
all 23711
imp 23712 1583
imp 23713 89
imp 23714 89
imp 258 23715
imp 23716 89
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 23723 5507
imp 23724 89
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
all 23729
imp 23730 89
imp 23731 89
all 23732
imp 23733 89
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
all 23738
imp 23739 89
imp 23740 1809
imp 23741 89
imp 23742 89
imp 547 23743
imp 23744 89
imp 23745 89
all 23746
imp 23747 89
imp 23748 89
all 23749
imp 23750 89
imp 11815 23751
all 23752
imp 23753 89
imp 1719 23754
imp 23755 89
imp 23756 89
imp 258 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
imp 23762 89
all 23763
imp 23764 89
* 5 2070
s 23766
+ 23767 1
= 23768 283
imp 23769 89
all 23770
imp 23771 89
+ 288 23766
= 127 23773
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
imp 23772 23778
imp 23779 89
imp 277 23780
imp 1080 23781
all 23782
all 23783
imp 23784 17614
imp 23785 89
imp 23786 89
imp 258 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
= 1606 1084
imp 23796 89
imp 1604 23797
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 1600 23802
imp 23803 89
imp 1596 23804
imp 23805 89
= 1620 1179
imp 23807 89
imp 1604 23808
imp 23809 89
imp 23810 89
all 23811
imp 23812 89
imp 1600 23813
imp 23814 89
imp 1618 23815
imp 23816 89
imp 6367 1633
+ 6220 17
= 23819 127
imp 23820 89
all 23821
imp 23822 89
imp 23823 89
imp 2166 23824
imp 23825 89
imp 8415 23826
imp 23827 89
imp 23818 23828
imp 23829 89
imp 6367 1652
+ 6220 5
= 23832 112
imp 23833 89
all 23834
imp 23835 89
imp 23836 89
imp 5247 23837
imp 23838 89
imp 8415 23839
imp 23840 89
imp 23831 23841
imp 23842 89
imp 23843 1762
imp 23844 89
imp 23845 89
imp 23830 23846
imp 23847 89
imp 23848 89
imp 23817 23849
imp 23850 89
imp 23851 89
imp 23806 23852
imp 23853 89
imp 23854 89
imp 23795 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
all 23861
imp 23862 89
imp 23863 89
all 23864
imp 23865 89
imp 23866 89
all 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
= 112 59
imp 23873 89
imp 23872 23874
imp 23875 89
imp 23876 89
imp 23765 23877
imp 23878 89
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
imp 6931 3930
all 23886
imp 23887 89
imp 1237 23888
imp 23889 89
imp 23890 89
imp 258 23891
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
imp 23896 89
all 23897
imp 23898 89
imp 1042 1567
all 23900
all 23901
= 1023 1050
imp 23903 89
all 23904
imp 23905 89
+ 1055 597
= 17 23907
imp 23908 89
all 23909
imp 23910 89
imp 23911 89
imp 23906 23912
imp 23913 89
imp 23914 89
imp 23902 23915
imp 23916 89
imp 23917 89
imp 258 23918
imp 23919 89
imp 23920 89
all 23921
imp 23922 89
imp 23923 89
all 23924
imp 23925 89
imp 23926 1774
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
all 23941
imp 23942 89
= 127 59
imp 23944 89
imp 23943 23945
imp 23946 89
imp 23947 89
imp 23899 23948
imp 23949 89
imp 23950 89
all 23951
imp 23952 89
imp 23953 89
all 23954
imp 23955 89
= 169 23377
imp 23957 89
all 23958
imp 23959 89
+ 23382 17
= 127 23961
imp 23962 89
all 23963
imp 23964 89
imp 23965 89
imp 23960 23966
imp 23967 89
= 1792 23270
imp 23969 89
all 23970
imp 23971 89
+ 23275 69
= 127 23973
imp 23974 89
all 23975
imp 23976 89
imp 23977 89
imp 23972 23978
imp 23979 89
imp 23980 89
imp 23943 23981
imp 23982 89
imp 23983 89
imp 23968 23984
imp 23985 89
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
all 23990
= 637 636
imp 23992 89
all 23993
imp 23994 89
spec 1984 112 4264
spec 92 380 4264
mp 23995 23996 23997
imp 1360 3543
imp 23999 89
imp 24000 89
imp 258 24001
imp 24002 89
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
all 24007
imp 24008 89
imp 3329 1871
all 24010
all 24011
= 1023 3335
imp 24013 89
all 24014
imp 24015 89
+ 3340 597
= 17 24017
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 24016 24022
imp 24023 89
imp 24024 89
imp 24012 24025
imp 24026 89
imp 24027 89
imp 258 24028
imp 24029 89
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
imp 24036 1955
imp 24037 89
imp 24038 89
all 24039
imp 24040 89
imp 24041 89
all 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
all 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
= 446 59
imp 24054 89
imp 24053 24055
imp 24056 89
imp 24057 89
imp 24009 24058
imp 24059 89
imp 24060 89
all 24061
imp 24062 89
imp 24063 89
all 24064
imp 24065 89
imp 7363 5229
all 24067
imp 24068 89
imp 2783 24069
imp 24070 89
imp 24071 89
imp 258 24072
imp 24073 89
imp 24074 89
all 24075
imp 24076 89
imp 24077 89
all 24078
imp 24079 89
s 11760
+ 24081 1
= 24082 283
imp 24083 89
all 24084
imp 24085 89
+ 288 11760
= 127 24087
imp 24088 89
all 24089
imp 24090 89
imp 24091 89
imp 24086 24092
imp 24093 89
imp 277 24094
imp 2078 24095
all 24096
all 24097
= 1023 3300
imp 24099 89
all 24100
imp 24101 89
+ 3305 597
= 17 24103
imp 24104 89
all 24105
imp 24106 89
imp 24107 89
imp 24102 24108
imp 24109 89
imp 24110 89
imp 24098 24111
imp 24112 89
imp 24113 89
imp 258 24114
imp 24115 89
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
= 1606 1038
imp 24123 89
imp 1604 24124
imp 24125 89
imp 24126 89
all 24127
imp 24128 89
imp 1600 24129
imp 24130 89
imp 1596 24131
imp 24132 89
= 1620 1076
imp 24134 89
imp 1604 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 1600 24140
imp 24141 89
imp 1618 24142
imp 24143 89
imp 11124 1633
+ 6253 17
= 24146 127
imp 24147 89
all 24148
imp 24149 89
imp 24150 89
imp 3329 24151
imp 24152 89
imp 11505 24153
imp 24154 89
imp 24145 24155
imp 24156 89
imp 11124 1652
+ 6253 5
= 24159 112
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
imp 11474 24164
imp 24165 89
imp 11505 24166
imp 24167 89
imp 24158 24168
imp 24169 89
imp 24170 1762
imp 24171 89
imp 24172 89
imp 24157 24173
imp 24174 89
imp 24175 89
imp 24144 24176
imp 24177 89
imp 24178 89
imp 24133 24179
imp 24180 89
imp 24181 89
imp 24122 24182
imp 24183 89
imp 24184 89
all 24185
imp 24186 89
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
= 590 59
imp 24200 89
imp 24199 24201
imp 24202 89
imp 24203 89
imp 24080 24204
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 1202 3543
imp 24213 89
imp 24214 89
imp 258 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
all 24221
imp 24222 89
= 446 70
imp 24224 89
imp 24053 24225
imp 24226 89
imp 24227 89
imp 24223 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
spec 24210 5 4264
spec 24231 1 4264
= 446 251
imp 24236 89
all 24237
imp 24238 89
imp 24239 89
imp 249 24240
imp 24241 89
= 446 20174
imp 24243 89
all 24244
imp 24245 89
imp 24246 89
imp 20173 24247
imp 24248 89
= 765 1801
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
imp 1799 24254
imp 24255 89
imp 24256 89
imp 23740 24257
imp 24258 89
imp 24259 89
imp 22537 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
all 24266
imp 24267 89
imp 11815 24268
all 24269
imp 24270 89
imp 24249 24271
imp 24272 89
imp 24273 89
imp 24242 24274
imp 24275 89
imp 24276 89
all 24277
imp 24278 89
spec 23897 112 4264
= 1792 22128
imp 24281 89
all 24282
imp 24283 89
+ 22133 69
= 597 24285
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
imp 24284 24290
imp 24291 89
imp 24292 89
imp 2137 24293
imp 24294 89
imp 24295 89
imp 22526 24296
imp 24297 89
imp 24298 89
all 24299
imp 24300 89
imp 24301 89
all 24302
imp 24303 89
imp 2013 24304
all 24305
imp 24306 89
imp 23968 24307
imp 24308 89
imp 24309 89
imp 22057 24310
imp 24311 89
spec 24277 17 4264
mp 22057 4264 4264
mp 23968 4264 4264
= 7 1022
imp 24316 89
all 24317
imp 24318 89
= 7 1222
imp 24320 89
all 24321
imp 24322 89
* 380 597
s 24324
= 169 24325
imp 24326 89
all 24327
imp 24328 89
* 1 24325
+ 24330 17
= 765 24331
imp 24332 89
all 24333
imp 24334 89
imp 24335 89
imp 24329 24336
imp 24337 89
* 1793 597
s 24339
= 1792 24340
imp 24341 89
all 24342
imp 24343 89
* 1 24340
+ 24345 69
= 765 24346
imp 24347 89
all 24348
imp 24349 89
imp 24350 89
imp 24344 24351
imp 24352 89
imp 24353 89
imp 23740 24354
imp 24355 89
imp 24356 89
imp 24338 24357
imp 24358 89
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
all 24363
imp 24364 89
imp 24323 24365
spec 24366 1 4264
imp 23218 186
imp 1116 24368
all 20511
spec 125 193 4264
spec 24370 590 24371
spec 24369 848 24372
mp 2013 24373 4264
mp 23214 24374 23224
mp 24319 24367 24375
intro 24376
gen 24377
mp 24306 24315 24378
intro 24379
mp 24309 24314 24380
intro 24381
mp 24312 24313 24382
intro 24383
mp 24279 24280 24384
intro 24385
mp 23899 4264 24386
mp 23943 4264 4264
= 9371 23299
imp 24389 89
all 24390
imp 24391 89
+ 23304 590
= 446 24393
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
imp 24392 24398
imp 24399 89
imp 23324 4896
imp 24400 24401
* 14482 446
s 24403
= 169 24404
imp 24405 89
all 24406
imp 24407 89
* 1 24404
+ 24409 17
= 590 24410
imp 24411 89
all 24412
imp 24413 89
imp 24414 89
imp 24408 24415
imp 24416 89
= 7 24404
imp 24418 89
all 24419
imp 24420 89
+ 24409 5
= 590 24422
imp 24423 89
all 24424
imp 24425 89
imp 24426 89
imp 24421 24427
imp 24428 89
imp 24429 104
imp 24417 24430
all 24431
spec 22530 638 22551
spec 24432 127 24433
spec 24402 59 24434
mp 23283 24435 4264
mp 23980 24436 4264
mp 23944 24388 24437
intro 24438
mp 23947 24387 24439
intro 24440
mp 23950 24235 24441
intro 24442
mp 24233 24234 24443
intro 24444
intro 24445
mp 23980 4264 4264
intro 24447
intro 24448
mp 23982 4264 24449
intro 24450
dne 24451
mp 23980 24446 24452
intro 24453
intro 24388
intro 24455
mp 23982 4264 24456
intro 24457
dne 24458
mp 23943 24454 24459
intro 24460
mp 23983 4264 4264
intro 24462
intro 24463
mp 23985 4264 24464
intro 24465
dne 24466
mp 23983 24461 24467
intro 24468
intro 24315
intro 24470
mp 23985 4264 24471
intro 24472
dne 24473
mp 23968 24469 24474
intro 24475
mp 23986 24476 4264
mp 24212 4264 24477
intro 24478
gen 24479
mp 23988 4264 24480
intro 24481
dne 24482
mp 24066 4264 24483
intro 24484
gen 24485
mp 23991 23998 24486
intro 24487
dne 24488
intro 24489
mp 1985 4264 4264
intro 24491
intro 24492
mp 1987 4264 24493
intro 24494
dne 24495
mp 1985 24490 24496
intro 24497
mp 1987 4264 23426
intro 24499
dne 24500
mp 932 24498 24501
intro 24502
mp 1988 4264 4264
intro 24504
intro 24505
mp 1990 4264 24506
intro 24507
dne 24508
mp 1988 24503 24509
intro 24510
mp 1990 4264 22693
intro 24512
dne 24513
mp 258 24511 24514
intro 24515
mp 1991 24516 4264
mp 23956 4264 24517
intro 24518
gen 24519
mp 1993 4264 24520
intro 24521
dne 24522
mp 23885 4264 24523
intro 24524
gen 24525
mp 1996 4264 24526
intro 24527
dne 24528
intro 24529
gen 24530
gen 24531
gen 24532
gen 24533
gen 24534
mp 2319 23709 24535
intro 24536
* 17 0
+ 5 24538
+ 5 70
= 24539 24540
imp 24541 89
all 24542
imp 24543 89
spec 1846 0 4264
+ 1 23566
= 24546 24546
spec 24542 0 4264
refl 24546
law 24549
mp 24547 24548 24550
intro 24551
mp 24544 24545 24552
intro 24553
gen 24554
gen 24555
mp 1850 24537 24556
intro 24557
= 5 51
= 17 51
= 637 22080
imp 24561 89
all 24562
imp 24563 89
+ 22085 127
= 112 24565
imp 24566 89
all 24567
imp 24568 89
imp 24569 89
imp 24564 24570
imp 24571 89
imp 22093 3978
imp 24572 24573
= 169 22044
imp 24575 89
all 24576
imp 24577 89
+ 22049 17
= 127 24579
imp 24580 89
all 24581
imp 24582 89
imp 24583 89
imp 24578 24584
imp 24585 89
= 7 22044
imp 24587 89
all 24588
imp 24589 89
+ 22049 5
= 127 24591
imp 24592 89
all 24593
imp 24594 89
imp 24595 89
imp 24590 24596
imp 24597 89
imp 24598 104
imp 24586 24599
all 24600
= 590 540
imp 24602 89
all 24603
imp 24604 89
imp 24605 89
imp 538 24606
imp 24607 89
= 590 692
imp 24609 89
all 24610
imp 24611 89
imp 24612 89
imp 691 24613
imp 24614 89
imp 24615 104
imp 24608 24616
all 24617
all 24618
all 24619
spec 705 5 4264
spec 24620 1 24621
spec 703 0 24622
spec 24601 17 24623
spec 24574 51 24624
mp 905 24625 4264
mp 258 24626 4264
intro 24627
mp 1822 4264 4264
intro 24629
intro 24630
mp 1824 4264 24631
intro 24632
dne 24633
mp 1822 24628 24634
intro 24635
mp 905 4264 4264
intro 24637
intro 24638
mp 1824 4264 24639
intro 24640
dne 24641
mp 905 24636 24642
intro 24643
mp 1825 4264 4264
intro 24645
intro 24646
mp 1827 4264 24647
intro 24648
dne 24649
mp 1825 24644 24650
intro 24651
mp 1827 4264 22693
intro 24653
dne 24654
mp 258 24652 24655
intro 24656
mp 1828 24657 4264
mp 24560 4264 24658
intro 24659
gen 24660
mp 1830 4264 24661
intro 24662
dne 24663
mp 24559 4264 24664
intro 24665
gen 24666
mp 1833 4264 24667
intro 24668
dne 24669
intro 24670
gen 24671
gen 24672
gen 24673
gen 24674
mp 1839 24558 24675
intro 24676
= 0 17
spec 23581 17 23582
= 313 168
imp 24680 89
all 24681
imp 24682 89
imp 186 326
imp 24683 24684
spec 20539 193 20540
spec 24685 17 24686
imp 97 317
spec 175 0 4264
spec 24688 1 24689
mp 97 24690 13740
mp 317 24687 24691
mp 501 4264 4264
intro 24693
intro 24694
mp 1540 4264 24695
intro 24696
dne 24697
mp 501 24692 24698
mp 571 24679 24699
subst 3185 17 0 4264 14724
mp 24678 24700 24701
intro 24702
dne 24703
intro 24704
mp 1468 4264 24705
spec 1478 1 4264
mp 1541 24707 4264
intro 24708
intro 24709
mp 1481 24706 24710
intro 24711
intro 24712
gen 24713
gen 24714
gen 24715
gen 24716
mp 1546 24677 24717
intro 24718
mp 1523 4264 24639
intro 24720
dne 24721
mp 905 24628 24722
intro 24723
mp 1522 4264 4264
intro 24725
intro 24726
mp 1523 4264 24727
intro 24728
dne 24729
mp 1522 24724 24730
intro 24731
mp 1524 4264 4264
intro 24733
intro 24734
mp 1526 4264 24735
intro 24736
dne 24737
mp 1524 24732 24738
intro 24739
mp 1526 4264 22693
intro 24741
dne 24742
mp 258 24740 24743
intro 24744
mp 1527 24745 4264
mp 24560 4264 24746
intro 24747
gen 24748
mp 1529 4264 24749
intro 24750
dne 24751
mp 24559 4264 24752
intro 24753
gen 24754
mp 1532 4264 24755
intro 24756
dne 24757
intro 24758
gen 24759
gen 24760
mp 1536 24719 24761
intro 24762
imp 1467 89
imp 24678 89
spec 13737 17 13738
spec 97 17 4264
mp 20102 24766 24767
subst 191 0 17 4264 13743
mp 1467 4264 24769
intro 24770
mp 24765 24768 24771
mp 571 12535 24772
= 0 112
imp 24774 89
spec 13737 112 13738
spec 97 112 4264
mp 20139 24776 24777
subst 191 0 112 4264 13743
mp 1595 4264 24779
intro 24780
mp 24775 24778 24781
mp 441 20723 24782
imp 14697 187
= 1620 590
imp 24785 89
imp 1604 24786
imp 24787 89
= 127 112
imp 24789 1456
imp 24790 89
imp 24788 24791
imp 12576 24792
spec 12608 17 12669
spec 24793 1 24794
mp 12567 24795 4264
mp 2532 24796 4264
mp 14697 4264 4264
intro 24798
intro 24799
mp 24784 24797 24800
intro 24801
dne 24802
intro 24803
mp 2529 24804 21443
intro 24805
mp 1447 24806 21448
intro 24807
mp 2532 24808 4264
mp 14697 4264 24809
intro 24810
gen 24811
mp 2534 24783 24812
intro 24813
dne 24814
intro 24815
mp 1474 24816 12728
intro 24817
mp 1472 24818 12736
intro 24819
mp 1477 24820 4264
mp 37 4264 24821
intro 24822
gen 24823
mp 1479 24773 24824
intro 24825
dne 24826
mp 104 4264 24827
intro 24828
mp 1485 4264 4264
intro 24830
intro 24831
mp 1496 4264 24832
intro 24833
dne 24834
mp 1467 24835 4264
subst 2593 1 0 24836 4271
mp 1468 4264 4264
intro 24838
intro 24839
mp 1483 4264 24840
intro 24841
dne 24842
mp 1467 24843 4264
subst 1455 0 1 24837 24844
mp 104 4264 24845
intro 24846
mp 24764 24829 24847
intro 24848
dne 24849
intro 24850
intro 24851
gen 24852
gen 24853
gen 24854
gen 24855
mp 1503 24763 24856
intro 24857
= 446 193
imp 24859 89
all 24860
spec 419 127 4264
= 313 380
imp 24863 89
all 24864
imp 24865 89
= 313 636
imp 24867 89
all 24868
imp 24869 89
imp 14704 326
imp 24870 24871
spec 20539 168 20540
spec 24872 127 24873
spec 24688 17 24689
mp 20102 24875 24767
mp 24866 24874 24876
intro 12682
intro 24878
mp 1442 4264 24879
intro 24880
dne 24881
mp 1437 24877 24882
mp 1600 24862 24883
= 127 17
imp 1454 89
imp 24885 24886
imp 24887 89
= 637 6
imp 24889 89
all 24890
imp 24891 89
* 193 127
+ 24893 112
= 24894 590
imp 24895 89
imp 24892 24896
imp 24897 89
* 193 17
+ 24899 5
= 24900 590
imp 24901 89
imp 173 24902
imp 24903 89
= 4828 112
imp 24905 89
all 24906
imp 24907 89
= 1030 5
imp 24909 89
all 24910
imp 24911 89
= 8 590
imp 24913 89
all 24914
imp 24915 89
imp 24916 4896
imp 24912 24917
spec 214 127 4264
spec 24918 17 24919
= 740 168
imp 24921 89
all 24922
imp 24923 89
* 6 112
+ 24925 17
= 24926 597
+ 58 127
= 24928 597
imp 24929 445
imp 24927 24930
imp 24924 24931
+ 278 112
= 24933 765
+ 979 446
= 24935 765
imp 24936 204
imp 24934 24937
imp 3001 24938
all 24939
+ 23634 127
= 24941 798
= 662 798
imp 24943 204
imp 24942 24944
imp 2823 24945
all 24946
all 24947
= 644 1036
= 647 1036
imp 24950 204
imp 24949 24951
imp 642 24952
all 24953
all 24954
all 24955
= 644 1179
= 647 1179
imp 24958 204
imp 24957 24959
imp 642 24960
all 24961
all 24962
all 24963
all 24964
spec 656 590 4264
spec 24965 1 24966
spec 24956 5 24967
spec 24948 112 24968
spec 24940 17 24969
spec 24932 127 24970
mp 173 24971 4264
mp 24901 24972 4264
mp 24895 24973 4264
mp 24908 24920 24974
= 1046 168
imp 24976 89
all 24977
imp 24978 89
* 6 446
+ 24980 127
= 24981 597
+ 58 17
= 24983 597
imp 24984 24916
imp 24982 24985
imp 24979 24986
= 9371 380
imp 24988 89
all 24989
imp 24990 89
+ 278 446
= 24992 765
+ 979 112
= 24994 765
imp 24995 204
imp 24993 24996
imp 24991 24997
all 24998
= 1023 636
imp 25000 89
all 25001
imp 25002 89
+ 23634 590
= 25004 798
imp 25005 24944
imp 25003 25006
all 25007
all 25008
spec 24956 112 24967
spec 25009 5 25010
spec 24999 127 25011
spec 24987 17 25012
mp 24892 25013 4264
mp 24895 25014 4264
mp 24901 25015 4264
mp 14144 24975 25016
mp 24885 4264 25017
+ 24893 5
= 24894 25019
= 12929 42
imp 25021 24885
= 13014 13
imp 25023 12602
all 25024
spec 46 112 4264
spec 25025 5 25026
spec 25022 24893 25027
= 24981 1
= 24926 24983
= 1 446
refl 127
law 25032
subst 25031 127 17 25017 25033
refl 24900
law 25035
subst 25030 17 127 25034 25036
= 1 24926
subst 25038 24900 590 4264 25036
subst 22484 24900 25019 25037 25039
subst 25029 590 25019 25040 4264
mp 25020 25028 25041
mp 1454 25018 25042
intro 25043
intro 25044
mp 24901 4264 4264
intro 25046
intro 25047
mp 24903 4264 25048
intro 25049
dne 25050
mp 24901 25045 25051
intro 25052
mp 173 4264 4264
intro 25054
intro 25055
mp 24903 4264 25056
intro 25057
dne 25058
mp 173 25053 25059
intro 25060
+ 2399 17
= 25062 597
imp 25063 89
imp 20509 25064
imp 25065 89
subst 25066 446 193 4264 4264
mp 24904 25061 25067
intro 25068
mp 24895 4264 4264
intro 25070
intro 25071
mp 24897 4264 25072
intro 25073
dne 25074
mp 24895 25069 25075
intro 25076
mp 24892 4264 4264
intro 25078
intro 25079
mp 24897 4264 25080
intro 25081
dne 25082
mp 24892 25077 25083
intro 25084
+ 12833 127
= 25086 597
imp 25087 89
imp 14712 25088
imp 25089 89
subst 25090 446 193 4264 4264
mp 24898 25085 25091
mp 24888 4264 25092
intro 25093
gen 25094
mp 24861 24884 25095
intro 25096
dne 25097
intro 25098
intro 25099
gen 25100
gen 25101
gen 25102
gen 25103
gen 25104
gen 25105
mp 1466 24858 25106
intro 25107
imp 1146 89
all 25109
spec 892 17 4264
= 446 127
= 69 193
imp 25113 89
all 25114
= 59 0
imp 25116 89
spec 198 59 4264
= 0 59
spec 23581 59 23582
= 313 148
imp 25121 89
all 25122
imp 25123 89
imp 326 25124
imp 571 25125
spec 333 5 4264
spec 25126 1 25127
imp 17147 326
spec 991 590 4264
spec 25129 5 25130
mp 1372 25131 4264
mp 322 25128 25132
imp 20193 326
spec 991 112 4264
spec 25134 1 25135
mp 1146 25136 4264
mp 326 25133 25137
mp 330 25120 25138
= 1 69
refl 59
law 25141
subst 25140 59 0 4264 25142
mp 25119 25139 25143
intro 25144
mp 25117 25118 25145
= 590 446
* 590 193
= 25148 20902
* 597 193
= 25150 25148
= 597 590
imp 25151 25152
* 765 193
= 25154 221
= 765 5
imp 25155 25156
all 25157
spec 229 590 4264
spec 25158 446 25159
spec 25153 1 25160
= 12766 12756
* 597 430
= 25163 1
* 430 597
= 25165 1
* 69 446
* 430 590
= 25168 1
= 1 12775
subst 25170 12782 12948 13061 13059
* 17 335
= 18967 25172
spec 12989 17 12990
spec 25173 446 25174
= 25168 12826
refl 25167
law 25177
subst 25176 69 11595 13057 25178
subst 25169 19334 12948 25175 25179
subst 25169 12948 12782 25171 25180
= 1 25168
= 14870 765
+ 765 446
= 25184 798
* 335 590
= 25186 127
imp 16016 25187
imp 17561 25188
imp 17625 25189
imp 25185 25190
imp 17599 25191
+ 798 590
= 25193 1036
= 3225 1050
imp 25195 89
all 25196
imp 25197 89
+ 1055 765
= 17 25199
imp 25200 89
all 25201
imp 25202 89
imp 25203 89
imp 25198 25204
imp 25205 89
imp 25206 89
imp 1045 25207
imp 25208 89
imp 25209 89
imp 258 25210
imp 25211 89
imp 25212 89
all 25213
imp 25214 89
imp 25215 89
all 25216
imp 25217 89
= 4306 446
imp 17191 25219
imp 1112 25220
imp 25218 25221
imp 25194 25222
imp 17698 25223
all 25224
+ 1036 597
= 25226 1179
imp 17147 1148
imp 3773 25228
imp 3749 25229
imp 25227 25230
imp 17794 25231
all 25232
all 25233
imp 17806 7354
imp 17865 9543
imp 25236 89
imp 25237 89
imp 17841 25238
imp 25239 89
imp 25240 89
imp 17814 25241
imp 25242 89
imp 25243 89
all 25244
imp 25245 89
imp 25246 89
all 25247
imp 25248 89
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
all 25253
imp 25254 89
imp 17812 25255
imp 25256 89
imp 25235 25257
imp 25258 89
imp 1146 1733
imp 3360 25260
imp 3325 25261
imp 3294 25262
imp 25259 25263
all 25264
all 25265
all 25266
= 8026 1047
imp 25268 89
all 25269
imp 25270 89
imp 25271 1028
+ 1047 1
= 25273 1076
imp 25274 89
all 25275
imp 25276 89
+ 2045 112
= 25278 2070
= 637 6653
imp 25280 89
all 25281
imp 25282 89
+ 6658 127
= 17 25284
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
imp 25283 25289
imp 25290 89
imp 25291 89
imp 17817 25292
imp 25293 89
imp 25294 89
imp 258 25295
imp 25296 89
imp 25297 89
all 25298
imp 25299 89
imp 25300 89
all 25301
imp 25302 89
imp 25303 1152
imp 25304 89
imp 25305 89
imp 17931 25306
imp 25307 89
imp 25308 89
imp 25279 25309
imp 25310 89
imp 25311 89
all 25312
imp 25313 89
imp 25314 89
all 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
all 25321
imp 25322 89
imp 25277 25323
imp 25324 89
imp 25272 25325
imp 25326 89
imp 4434 1252
imp 4410 25328
imp 4375 25329
imp 25327 25330
all 25331
all 25332
all 25333
all 25334
= 8386 590
imp 25336 89
all 25337
imp 25338 89
imp 25339 1028
= 1030 1038
imp 25341 89
all 25342
imp 25343 89
= 1035 1551
imp 9150 1155
imp 25346 89
imp 25347 89
imp 25345 25348
imp 25349 89
imp 25350 89
all 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
all 25357
imp 25358 89
imp 25359 89
all 25360
imp 25361 89
imp 25344 25362
imp 25363 89
imp 25340 25364
imp 25365 89
= 1177 1076
imp 4528 1253
imp 25367 25368
imp 25366 25369
all 25370
all 25371
all 25372
all 25373
all 25374
spec 1262 765 4264
spec 25375 597 25376
spec 25335 446 25377
spec 25267 127 25378
spec 25234 112 25379
spec 25225 17 25380
spec 25192 5 25381
mp 17535 25382 4264
mp 25183 25383 4264
mp 17561 25384 4264
mp 1348 25385 4264
mp 1731 25386 4264
subst 25182 25167 112 25387 25178
subst 4679 25167 12782 25181 25388
imp 3286 4615
imp 3360 17575
imp 25391 89
imp 25392 89
imp 3325 25393
imp 25394 89
imp 25395 89
imp 3294 25396
imp 25397 89
imp 25398 89
all 25399
imp 25400 89
imp 25401 89
all 25402
imp 25403 89
imp 25404 89
all 25405
imp 25406 89
imp 25407 89
all 25408
imp 25409 89
imp 3292 25410
imp 25411 89
imp 25390 25412
imp 25413 89
imp 4367 4780
imp 4434 17674
imp 25416 89
imp 25417 89
imp 4410 25418
imp 25419 89
imp 25420 89
imp 4375 25421
imp 25422 89
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
all 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
imp 4373 25435
imp 25436 89
imp 25415 25437
imp 25438 89
* 335 597
= 25440 127
imp 16016 25441
imp 17561 25442
imp 17625 25443
imp 25185 25444
imp 25439 25445
imp 17636 4973
imp 17668 9214
imp 25448 89
imp 25449 89
imp 4528 25450
imp 25451 89
imp 25452 89
imp 17644 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
all 25459
imp 25460 89
imp 25461 89
all 25462
imp 25463 89
imp 25464 89
all 25465
imp 25466 89
imp 17642 25467
imp 25468 89
imp 25447 25469
imp 25470 89
= 1147 446
imp 17191 25472
imp 1112 25473
imp 25218 25474
imp 25194 25475
imp 25471 25476
all 25477
imp 17711 7354
imp 17770 9543
imp 25480 89
imp 25481 89
imp 17746 25482
imp 25483 89
imp 25484 89
imp 17719 25485
imp 25486 89
imp 25487 89
all 25488
imp 25489 89
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
all 25494
imp 25495 89
imp 25496 89
all 25497
imp 25498 89
imp 17717 25499
imp 25500 89
imp 25479 25501
imp 25502 89
imp 17147 1733
imp 3773 25504
imp 3749 25505
imp 25227 25506
imp 25503 25507
all 25508
all 25509
imp 17806 7724
* 59 1076
= 25512 17
imp 25513 89
imp 1146 25514
imp 25515 89
imp 25516 89
imp 17865 25517
imp 25518 89
imp 25519 89
imp 17841 25520
imp 25521 89
imp 25522 89
imp 17814 25523
imp 25524 89
imp 25525 89
all 25526
imp 25527 89
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
all 25532
imp 25533 89
imp 25534 89
all 25535
imp 25536 89
imp 17812 25537
imp 25538 89
imp 25511 25539
imp 25540 89
imp 1146 17571
imp 3360 25542
imp 3325 25543
imp 3294 25544
imp 25541 25545
all 25546
all 25547
all 25548
spec 25335 590 25377
spec 25549 127 25550
spec 25510 112 25551
spec 25478 17 25552
spec 25446 5 25553
mp 25414 25554 4264
mp 25183 25555 4264
mp 17561 25556 4264
mp 1348 25557 4264
mp 1731 25558 4264
subst 25166 112 12782 25389 25559
= 1 25165
* 11595 590
spec 25173 590 25174
= 25165 13177
refl 19399
law 25565
subst 25564 69 11595 13057 25566
subst 25166 25562 19327 25563 25567
subst 25561 19399 19327 25568 25566
* 590 11595
* 597 12800
= 25571 1
* 5 12790
* 17 13155
= 25574 70
refl 25573
law 25576
subst 25575 12790 12954 17295 25577
* 1504 17
spec 18935 17 18936
* 12596 17
* 13163 112
= 25582 2399
refl 25581
law 25584
subst 25583 12596 1504 19049 25585
= 1 25582
spec 19188 17 19189
subst 25587 25581 25570 25588 25585
subst 25572 25581 25579 25586 25589
subst 25572 25579 25573 25580 25590
subst 25572 25573 19327 25578 25591
= 25163 12766
* 590 69
refl 25594
law 25595
subst 25593 69 11595 13057 25596
subst 25164 25570 19327 25592 25597
subst 25164 19327 19399 25569 25598
subst 25164 19399 12782 25560 25599
subst 25162 69 193 4264 25600
mp 25149 25161 25601
mp 25147 4264 25602
intro 25603
gen 25604
mp 25115 25146 25605
intro 25606
dne 25607
mp 25112 4264 25608
intro 25609
gen 25610
mp 25110 25111 25611
intro 25612
dne 25613
mp 24789 4264 25614
intro 25615
gen 25616
mp 16018 16019 25617
intro 25618
dne 25619
mp 14697 4264 25620
intro 25621
gen 25622
mp 16018 16019 25623
intro 25624
dne 25625
mp 37 4264 25626
intro 25627
gen 25628
mp 1310 14721 25629
intro 25630
dne 25631
mp 104 4264 25632
intro 25633
spec 15595 1 15596
mp 1305 25635 4264
mp 1427 25636 4264
subst 2593 1 0 25637 4271
subst 1455 0 1 25638 15599
mp 104 4264 25639
intro 25640
mp 14696 25634 25641
intro 25642
dne 25643
intro 25644
intro 25645
gen 25646
gen 25647
gen 25648
gen 25649
mp 1433 25108 25650
intro 25651
mp 1268 4264 4264
intro 25653
intro 25654
mp 1295 4264 25655
intro 25656
dne 25657
mp 1267 25658 4264
intro 25659
intro 25660
gen 25661
gen 25662
gen 25663
mp 1301 25652 25664
intro 25665
mp 1173 4264 4264
intro 25667
intro 25668
mp 1175 4264 25669
intro 25670
dne 25671
mp 1034 25672 20362
= 25167 112
= 25168 127
* 1438 597
= 25676 446
* 1605 765
= 25678 590
* 3255 798
= 25680 1
= 3282 1050
imp 25682 89
all 25683
imp 25684 89
+ 1055 798
= 17 25686
imp 25687 89
all 25688
imp 25689 89
imp 25690 89
imp 25685 25691
imp 25692 89
imp 25693 89
imp 1045 25694
imp 25695 89
imp 25696 89
imp 258 25697
imp 25698 89
imp 25699 89
all 25700
imp 25701 89
imp 25702 89
all 25703
imp 25704 89
= 4363 3335
imp 25706 89
all 25707
imp 25708 89
+ 3340 1036
= 17 25710
imp 25711 89
all 25712
imp 25713 89
imp 25714 89
imp 25709 25715
imp 25716 89
imp 25717 89
imp 3332 25718
imp 25719 89
imp 25720 89
imp 258 25721
imp 25722 89
imp 25723 89
all 25724
imp 25725 89
imp 25726 89
all 25727
imp 25728 89
= 740 3335
imp 25730 89
all 25731
imp 25732 89
+ 3340 112
= 17 25734
imp 25735 89
all 25736
imp 25737 89
imp 25738 89
imp 25733 25739
imp 25740 89
imp 25741 89
imp 3332 25742
imp 25743 89
imp 25744 89
imp 258 25745
imp 25746 89
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
all 25751
imp 25752 89
imp 25753 22484
imp 25729 25754
= 740 3300
imp 25756 89
all 25757
imp 25758 89
+ 3305 112
= 17 25760
imp 25761 89
all 25762
imp 25763 89
imp 25764 89
imp 25759 25765
imp 25766 89
imp 25767 89
imp 3297 25768
imp 25769 89
imp 25770 89
imp 258 25771
imp 25772 89
imp 25773 89
all 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
imp 25779 104
imp 4434 25780
all 25781
spec 1020 1036 4264
spec 25782 590 25783
spec 25755 17 25784
mp 25705 25785 4264
mp 1075 25786 4264
refl 590
law 25788
subst 11138 590 17 25787 25789
* 12833 798
= 25791 112
= 3225 1087
imp 25793 89
all 25794
imp 25795 89
+ 1092 765
= 17 25797
imp 25798 89
all 25799
imp 25800 89
imp 25801 89
imp 25796 25802
imp 25803 89
imp 25804 89
imp 1083 25805
imp 25806 89
imp 25807 89
imp 258 25808
imp 25809 89
imp 25810 89
all 25811
imp 25812 89
imp 25813 89
all 25814
imp 25815 89
= 740 1050
imp 25817 89
all 25818
imp 25819 89
+ 1055 112
= 17 25821
imp 25822 89
all 25823
imp 25824 89
imp 25825 89
imp 25820 25826
imp 25827 89
imp 25828 89
imp 1045 25829
imp 25830 89
imp 25831 89
imp 258 25832
imp 25833 89
imp 25834 89
all 25835
imp 25836 89
imp 25837 89
all 25838
imp 25839 89
= 590 1
imp 25840 25841
imp 25705 25842
imp 25753 104
imp 3360 25844
all 25845
spec 1020 798 4264
spec 25846 446 25847
spec 25843 5 25848
mp 25816 25849 4264
mp 1112 25850 4264
refl 446
law 25852
subst 11268 446 5 25851 25853
* 70 798
= 25855 112
imp 1320 1583
imp 25857 89
imp 25858 89
imp 258 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
all 25865
imp 25866 89
= 3225 2188
imp 25868 89
all 25869
imp 25870 89
+ 2193 765
= 17 25872
imp 25873 89
all 25874
imp 25875 89
imp 25876 89
imp 25871 25877
imp 25878 89
imp 25879 89
imp 2747 25880
imp 25881 89
imp 25882 89
imp 258 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
all 25889
imp 25890 89
imp 17091 4896
imp 25891 25892
= 740 1087
imp 25894 89
all 25895
imp 25896 89
+ 1092 112
= 17 25898
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
imp 25897 25903
imp 25904 89
imp 25905 89
imp 1083 25906
imp 25907 89
imp 25908 89
imp 258 25909
imp 25910 89
imp 25911 89
all 25912
imp 25913 89
imp 25914 89
all 25915
imp 25916 89
imp 25917 104
imp 1112 25918
all 25919
spec 1020 597 4264
spec 25920 127 25921
spec 25893 1 25922
mp 25867 25923 4264
imp 589 297
all 25925
all 25926
s 23634
= 637 25928
imp 25929 89
all 25930
imp 25931 89
* 1 25928
+ 25933 127
= 17 25934
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
imp 25932 25939
imp 25940 89
imp 25941 89
imp 25927 25942
imp 25943 89
imp 25944 89
imp 258 25945
imp 25946 89
imp 25947 89
all 25948
imp 25949 89
imp 25950 89
all 25951
imp 25952 89
+ 798 597
= 1035 25954
+ 1 765
= 12929 25956
= 127 765
imp 25957 25958
spec 25025 597 25026
spec 25959 798 25960
+ 1036 127
= 25962 1
+ 1036 765
= 1 25964
refl 25954
law 25966
subst 25965 25954 1036 4264 25967
subst 25963 1036 25954 25968 4264
mp 25955 25961 25969
subst 25953 112 597 25970 4264
mp 17147 25924 25971
subst 25031 127 1 25972 25033
subst 25856 1 127 25973 4264
subst 25792 5 446 25854 25974
subst 25681 17 590 25790 25975
intro 25976
mp 1148 4264 4264
intro 25978
intro 25979
mp 1150 4264 25980
intro 25981
dne 25982
mp 1148 25977 25983
intro 25984
intro 20469
intro 25986
mp 1150 4264 25987
intro 25988
dne 25989
mp 1146 25985 25990
intro 25991
mp 1151 4264 4264
intro 25993
intro 25994
mp 1153 4264 25995
intro 25996
dne 25997
mp 1151 25992 25998
intro 25999
mp 1112 4264 4264
intro 26001
intro 26002
mp 1153 4264 26003
intro 26004
dne 26005
mp 1112 26000 26006
intro 26007
mp 1154 4264 4264
intro 26009
intro 26010
mp 1156 4264 26011
intro 26012
dne 26013
mp 1154 26008 26014
intro 26015
mp 1075 4264 4264
intro 26017
intro 26018
mp 1156 4264 26019
intro 26020
dne 26021
mp 1075 26016 26022
intro 26023
mp 1157 4264 4264
intro 26025
intro 26026
mp 1159 4264 26027
intro 26028
dne 26029
mp 1157 26024 26030
intro 26031
mp 1037 4264 4264
intro 26033
intro 26034
mp 1159 4264 26035
intro 26036
dne 26037
mp 1037 26032 26038
intro 26039
mp 1160 26040 4264
mp 25679 4264 26041
intro 26042
gen 26043
mp 1162 4264 26044
intro 26045
dne 26046
mp 25677 4264 26047
intro 26048
gen 26049
mp 1165 4264 26050
intro 26051
dne 26052
mp 25675 4264 26053
intro 26054
gen 26055
mp 1168 4264 26056
intro 26057
dne 26058
mp 25674 4264 26059
intro 26060
gen 26061
mp 1171 25673 26062
intro 26063
dne 26064
intro 26065
intro 26066
intro 26067
intro 26068
intro 26069
gen 26070
gen 26071
gen 26072
gen 26073
gen 26074
gen 26075
gen 26076
mp 1263 25666 26077
intro 26078
imp 2476 297
all 26080
all 26081
imp 26082 22730
imp 26083 89
imp 26084 89
imp 258 26085
imp 26086 89
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
all 26091
imp 26092 89
imp 26082 2496
imp 26094 89
imp 26095 89
imp 258 26096
imp 26097 89
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
all 26102
imp 26103 89
imp 26104 104
imp 26093 26105
all 26106
all 26107
imp 1020 26108
all 26109
imp 917 104
imp 2700 26111
all 26112
all 26113
ind 1020
spec 919 1 4264
mp 917 26116 4264
subst 2593 1 51 26117 4271
spec 919 5 4264
mp 2700 26119 4264
subst 1455 51 1 26118 26120
intro 26121
intro 26122
gen 26123
gen 26124
mp 26114 26115 26125
= 17 385
imp 26127 89
imp 1146 26128
imp 26129 89
imp 26130 89
all 26131
imp 21602 297
all 26133
all 26134
imp 26135 21645
imp 26136 89
imp 26137 89
imp 258 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
imp 26143 89
all 26144
imp 26145 89
= 5 646
imp 26147 89
imp 20193 26148
imp 26149 89
imp 26150 89
all 26151
imp 26152 89
imp 26146 26153
spec 988 17 4264
spec 26154 5 26155
mp 26093 26156 4264
= 17 646
imp 26158 89
imp 20193 26159
imp 26160 89
imp 26161 89
all 26162
imp 26135 21621
imp 26164 89
imp 26165 89
imp 258 26166
imp 26167 89
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
all 26172
imp 26173 89
imp 21662 297
all 26175
all 26176
imp 26177 21705
imp 26178 89
imp 26179 89
imp 258 26180
imp 26181 89
imp 26182 89
all 26183
imp 26184 89
imp 26185 89
all 26186
imp 26187 89
= 5 16111
imp 26189 89
imp 16016 26190
imp 26191 89
imp 26192 89
all 26193
imp 26194 89
imp 26188 26195
spec 988 112 4264
spec 26196 5 26197
mp 26174 26198 4264
= 17243 1
mp 26158 4264 4264
intro 26201
intro 26202
mp 26160 4264 26203
intro 26204
dne 26205
subst 3185 17 646 26206 14724
= 17243 16111
imp 16016 1455
imp 1697 26209
imp 17191 104
imp 1372 26211
all 26212
spec 26213 5 4264
spec 26210 1 26214
= 112 643
imp 26216 89
imp 1731 26217
mp 1731 4264 4264
intro 26219
intro 26220
mp 26218 4264 26221
intro 26222
dne 26223
mp 1731 26215 26224
mp 20193 4264 4264
intro 26226
intro 26227
mp 26160 4264 26228
intro 26229
dne 26230
mp 20193 26225 26231
refl 643
law 26233
subst 26208 5 1 26232 26234
subst 26200 646 17 26207 26235
mp 26216 4264 4264
intro 26237
intro 26238
mp 26218 4264 26239
intro 26240
dne 26241
subst 4679 643 17 26236 26242
mp 14697 4264 26243
intro 26244
gen 26245
mp 26163 26199 26246
intro 26247
dne 26248
mp 37 4264 26249
intro 26250
gen 26251
mp 26132 26157 26252
intro 26253
dne 26254
intro 26255
intro 26256
gen 26257
gen 26258
intro 26259
gen 26260
mp 26110 26126 26261
mp 1021 26079 26262
intro 26263
imp 944 326
all 26265
imp 991 26266
all 26267
imp 917 326
all 26269
ind 991
subst 326 51 1 26118 4809
intro 26272
gen 26273
mp 26270 26271 26274
= 5 385
imp 26276 89
imp 1146 26277
imp 26278 89
imp 26279 89
all 26280
imp 26281 89
imp 26104 26282
spec 988 5 4264
spec 26283 1 26284
mp 944 26285 4264
subst 1652 5 979 4264 15504
= 313 643
imp 26288 89
all 26289
imp 26290 89
imp 326 26291
imp 24870 26292
spec 333 168 4264
spec 26293 1 26294
spec 317 17 4264
mp 24866 26295 26296
imp 1146 326
spec 26298 1 4264
mp 978 26299 4264
mp 326 26297 26300
subst 326 979 5 26287 26301
intro 26302
mp 980 4264 4264
intro 26304
intro 26305
mp 982 4264 26306
intro 26307
dne 26308
mp 980 26303 26309
intro 26310
mp 978 4264 4264
intro 26312
intro 26313
mp 982 4264 26314
intro 26315
dne 26316
mp 978 26311 26317
intro 26318
mp 983 26319 4264
mp 322 4264 26320
intro 26321
gen 26322
mp 985 26286 26323
intro 26324
dne 26325
intro 26326
gen 26327
intro 26328
gen 26329
mp 26268 26275 26330
mp 992 26264 26331
intro 26332
imp 26132 89
= 112 646
imp 26335 89
imp 20193 26336
imp 26337 89
imp 26338 89
all 26339
imp 26340 89
= 127 16111
imp 26342 89
imp 16016 26343
imp 26344 89
imp 26345 89
all 26346
imp 26347 89
spec 26346 1 4264
= 590 289
imp 26350 89
all 26351
imp 26352 89
imp 26353 89
imp 287 26354
imp 26355 89
imp 23089 26356
imp 1116 26357
all 26358
all 26359
imp 26360 23113
imp 26361 89
imp 26362 89
imp 23082 26363
imp 26364 89
imp 26365 89
all 26366
imp 26367 89
spec 20191 17 4264
= 280 23136
imp 26370 89
all 26371
imp 26372 89
+ 23141 278
= 446 26374
imp 26375 89
all 26376
imp 26377 89
imp 26378 89
imp 26373 26379
imp 26380 89
imp 822 26381
imp 948 26382
all 26383
all 26384
imp 26385 23059
imp 26386 89
imp 26387 89
imp 23134 26388
imp 26389 89
spec 26366 5 4264
+ 25928 1
= 26392 23175
imp 26393 89
all 26394
imp 26395 89
+ 23180 23634
= 590 26397
imp 26398 89
all 26399
imp 26400 89
imp 26401 89
imp 26396 26402
imp 26403 89
imp 23173 26404
imp 14492 26405
= 280 23192
imp 26407 89
all 26408
imp 26409 89
+ 23197 278
= 597 26411
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
imp 26410 26416
imp 26417 89
imp 606 26418
imp 21662 26419
all 26420
spec 26421 5 4264
spec 26406 1 26422
mp 2476 26423 23225
mp 822 26424 4264
intro 26425
intro 26426
gen 26427
gen 26428
mp 26385 4264 26429
mp 23058 26430 4264
intro 26431
mp 26387 23160 26432
intro 26433
mp 26390 26391 26434
intro 26435
mp 26368 26369 26436
intro 26437
mp 20193 4264 26438
+ 953 1
= 26440 23243
imp 26441 89
all 26442
imp 26443 89
+ 23248 952
= 112 26445
imp 26446 89
all 26447
imp 26448 89
imp 26449 89
imp 26444 26450
imp 26451 89
spec 23297 646 23366
mp 23268 26453 4264
+ 1121 1
= 26455 23270
imp 26456 89
all 26457
imp 26458 89
+ 23275 1120
= 127 26460
imp 26461 89
all 26462
imp 26463 89
imp 26464 89
imp 26459 26465
imp 26466 89
imp 23390 26467
imp 23376 26468
imp 2476 26382
all 26470
spec 26471 127 4264
spec 26469 1 26472
mp 23372 26473 23409
mp 23058 26474 4264
mp 26452 26454 26475
mp 26335 26439 26476
intro 26477
mp 26338 26349 26478
intro 26479
mp 26348 4264 26480
intro 26481
gen 26482
mp 23060 23067 26483
intro 26484
dne 26485
intro 26486
mp 934 4264 23426
intro 26488
dne 26489
mp 932 26487 26490
intro 26491
mp 855 4264 4264
intro 26493
intro 26494
mp 934 4264 26495
intro 26496
dne 26497
mp 855 26492 26498
intro 26499
mp 935 4264 4264
intro 26501
intro 26502
mp 937 4264 26503
intro 26504
dne 26505
mp 935 26500 26506
intro 26507
mp 937 4264 22693
intro 26509
dne 26510
mp 258 26508 26511
intro 26512
mp 938 26513 4264
mp 26341 4264 26514
intro 26515
gen 26516
mp 940 4264 26517
intro 26518
dne 26519
mp 26334 4264 26520
intro 26521
gen 26522
mp 943 4264 26523
intro 26524
dne 26525
intro 26526
gen 26527
gen 26528
mp 989 26333 26529
intro 26530
mp 907 4264 24639
intro 26532
dne 26533
mp 905 24628 26534
intro 26535
mp 300 4264 4264
intro 26537
intro 26538
mp 907 4264 26539
intro 26540
dne 26541
mp 300 26536 26542
intro 26543
mp 908 4264 4264
intro 26545
intro 26546
mp 910 4264 26547
intro 26548
dne 26549
mp 908 26544 26550
intro 26551
mp 910 4264 22693
intro 26553
dne 26554
mp 258 26552 26555
intro 26556
mp 911 26557 4264
mp 24560 4264 26558
intro 26559
gen 26560
mp 913 4264 26561
intro 26562
dne 26563
mp 24559 4264 26564
intro 26565
gen 26566
mp 916 4264 26567
intro 26568
dne 26569
intro 26570
gen 26571
mp 920 26531 26572
intro 26573
imp 944 89
all 26575
imp 26576 89
imp 892 26577
all 26578
imp 917 89
all 26580
imp 26581 89
ind 892
spec 26580 51 4264
mp 312 26584 4264
intro 26585
mp 26582 26583 26586
imp 26104 89
all 26588
imp 26589 89
spec 26588 58 4264
* 638 112
s 26592
+ 26593 1
= 26594 2482
imp 26595 89
all 26596
imp 26597 89
+ 2487 26592
= 17 26599
imp 26600 89
all 26601
imp 26602 89
imp 26603 89
imp 26598 26604
imp 26605 89
imp 26606 89
imp 26082 26607
imp 26608 89
imp 26609 89
imp 258 26610
imp 26611 89
imp 26612 89
all 26613
imp 26614 89
imp 26615 89
all 26616
imp 26617 89
imp 978 26618
spec 888 5 4264
spec 26619 1 26620
mp 847 26621 4264
mp 886 26591 26622
intro 26623
mp 26590 4264 26624
intro 26625
gen 26626
mp 891 4264 26627
intro 26628
dne 26629
intro 26630
gen 26631
mp 26579 26587 26632
mp 893 26574 26633
intro 26634
* 638 127
s 26636
+ 26637 1
= 26638 2482
imp 26639 89
all 26640
imp 26641 89
+ 2487 26636
= 17 26643
imp 26644 89
all 26645
imp 26646 89
imp 26647 89
imp 26642 26648
imp 26649 89
imp 26650 89
imp 26082 26651
imp 26652 89
imp 26653 89
imp 258 26654
imp 26655 89
imp 26656 89
all 26657
imp 26658 89
imp 26659 89
all 26660
imp 26661 89
* 848 446
s 26663
+ 26664 1
= 26665 21607
imp 26666 89
all 26667
imp 26668 89
+ 21612 26663
= 17 26670
imp 26671 89
all 26672
imp 26673 89
imp 26674 89
imp 26669 26675
imp 26676 89
imp 26677 89
imp 26135 26678
imp 26679 89
imp 26680 89
imp 258 26681
imp 26682 89
imp 26683 89
all 26684
imp 26685 89
imp 26686 89
all 26687
imp 26688 89
imp 26677 21898
imp 26690 89
imp 26691 89
all 26692
imp 26693 89
imp 26694 89
all 26695
* 380 17
spec 21918 26697 21943
* 1022 590
s 26699
+ 26700 1
= 26701 21667
imp 26702 89
all 26703
imp 26704 89
+ 21672 26699
= 17 26706
imp 26707 89
all 26708
imp 26709 89
imp 26710 89
imp 26705 26711
imp 26712 89
imp 26713 89
imp 26177 26714
imp 26715 89
imp 26716 89
imp 258 26717
imp 26718 89
imp 26719 89
all 26720
imp 26721 89
imp 26722 89
all 26723
imp 26724 89
* 1222 597
s 26726
+ 26727 1
= 26728 14602
imp 26729 89
all 26730
imp 26731 89
+ 14607 26726
= 17 26733
imp 26734 89
all 26735
imp 26736 89
imp 26737 89
imp 26732 26738
imp 26739 89
imp 26740 89
imp 14600 26741
imp 26742 89
imp 26743 89
imp 258 26744
imp 26745 89
imp 26746 89
all 26747
imp 26748 89
imp 26749 89
all 26750
imp 26751 89
= 446 289
imp 26753 89
all 26754
imp 26755 89
imp 26756 89
imp 287 26757
imp 26758 89
imp 22014 26759
imp 21662 26760
all 26761
all 26762
= 112 26706
imp 26764 89
all 26765
imp 26766 89
imp 26767 89
imp 26705 26768
imp 26769 89
imp 26770 89
imp 26763 26771
imp 26772 89
imp 26773 89
imp 22007 26774
imp 26775 89
imp 26776 89
all 26777
imp 26778 89
spec 26750 5 4264
spec 26777 1 4264
= 280 22105
imp 26782 89
all 26783
imp 26784 89
+ 22110 278
= 590 26786
imp 26787 89
all 26788
imp 26789 89
imp 26790 89
imp 26785 26791
imp 26792 89
spec 22155 58 22159
mp 22122 26794 22168
= 26392 22128
imp 26796 89
all 26797
imp 26798 89
+ 22133 23634
= 597 26800
imp 26801 89
all 26802
imp 26803 89
imp 26804 89
imp 26799 26805
imp 26806 89
imp 22184 26807
imp 12634 26808
= 280 22200
imp 26810 89
all 26811
imp 26812 89
+ 22205 278
= 765 26814
imp 26815 89
all 26816
imp 26817 89
imp 26818 89
imp 26813 26819
imp 26820 89
imp 774 26821
imp 1218 26822
all 26823
spec 26824 5 4264
spec 26809 1 26825
mp 1116 26826 4264
mp 21893 26827 22378
mp 26793 26795 26828
intro 26829
mp 1116 26830 22395
mp 296 4264 26831
intro 26832
* 6 17
s 26834
+ 26835 1
= 26836 22404
imp 26837 89
all 26838
imp 26839 89
+ 22409 26834
= 446 26841
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
imp 26840 26846
imp 26847 89
+ 1189 1
= 26849 22420
imp 26850 89
all 26851
imp 26852 89
+ 22425 1188
= 446 26854
imp 26855 89
all 26856
imp 26857 89
imp 26858 89
imp 26853 26859
imp 26860 89
subst 26861 590 1 22615 4264
subst 26848 597 5 22418 26862
mp 296 4264 26863
intro 26864
mp 22103 26833 26865
intro 26866
dne 26867
intro 26868
intro 26869
gen 26870
gen 26871
mp 26135 4264 26872
mp 26677 26873 4264
intro 26874
mp 26680 22101 26875
intro 26876
mp 26683 26781 26877
intro 26878
mp 26779 26780 26879
intro 26880
intro 26881
mp 26690 4264 22639
intro 26883
dne 26884
mp 21897 26882 26885
intro 26886
mp 26677 4264 4264
intro 26888
intro 26889
mp 26690 4264 26890
intro 26891
dne 26892
mp 26677 26887 26893
intro 26894
mp 26691 26895 4264
mp 26752 4264 26896
intro 26897
gen 26898
mp 26693 4264 26899
intro 26900
dne 26901
mp 26725 4264 26902
intro 26903
gen 26904
mp 26696 26698 26905
intro 26906
dne 26907
intro 26908
mp 837 4264 22669
intro 26910
dne 26911
mp 754 26909 26912
intro 26913
mp 835 4264 4264
intro 26915
intro 26916
mp 837 4264 26917
intro 26918
dne 26919
mp 835 26914 26920
intro 26921
mp 838 4264 4264
intro 26923
intro 26924
mp 840 4264 26925
intro 26926
dne 26927
mp 838 26922 26928
intro 26929
mp 840 4264 22693
intro 26931
dne 26932
mp 258 26930 26933
intro 26934
mp 841 26935 4264
mp 26689 4264 26936
intro 26937
gen 26938
mp 843 4264 26939
intro 26940
dne 26941
mp 26662 4264 26942
intro 26943
gen 26944
mp 846 4264 26945
intro 26946
dne 26947
intro 26948
gen 26949
gen 26950
mp 889 26635 26951
intro 26952
= 7 24325
imp 26954 89
all 26955
imp 26956 89
+ 24330 5
= 765 26958
imp 26959 89
all 26960
imp 26961 89
imp 26962 89
imp 26957 26963
imp 26964 89
imp 26965 89
all 26966
imp 807 89
all 26968
imp 26969 89
= 1036 270
imp 26971 89
all 26972
imp 26973 89
imp 26974 89
imp 268 26975
imp 26976 89
imp 26977 89
all 26978
imp 26979 89
all 26980
spec 417 590 4264
spec 26981 446 26982
spec 26970 5 26983
* 636 765
s 26985
= 7 26986
imp 26987 89
all 26988
imp 26989 89
* 1 26986
+ 26991 5
= 798 26992
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
imp 26990 26997
imp 26998 89
* 636 590
s 27000
= 169 27001
imp 27002 89
all 27003
imp 27004 89
* 1 27001
+ 27006 17
= 597 27007
imp 27008 89
all 27009
imp 27010 89
imp 27011 89
imp 27005 27012
imp 27013 89
= 7 27001
imp 27015 89
all 27016
imp 27017 89
+ 27006 5
= 597 27019
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
imp 27018 27024
imp 27025 89
imp 27026 104
imp 27014 27027
* 638 597
s 27029
= 169 27030
imp 27031 89
all 27032
imp 27033 89
* 1 27030
+ 27035 17
= 765 27036
imp 27037 89
all 27038
imp 27039 89
imp 27040 89
imp 27034 27041
imp 27042 89
= 7 27030
imp 27044 89
all 27045
imp 27046 89
+ 27035 5
= 765 27048
imp 27049 89
all 27050
imp 27051 89
imp 27052 89
imp 27047 27053
imp 27054 89
imp 27055 104
imp 27043 27056
all 27057
* 380 765
s 27059
= 169 27060
imp 27061 89
all 27062
imp 27063 89
* 1 27060
+ 27065 17
= 798 27066
imp 27067 89
all 27068
imp 27069 89
imp 27070 89
imp 27064 27071
imp 27072 89
= 7 27060
imp 27074 89
all 27075
imp 27076 89
+ 27065 5
= 798 27078
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
imp 27077 27083
imp 27084 89
imp 27085 104
imp 27073 27086
all 27087
all 27088
= 1036 540
imp 27090 89
all 27091
imp 27092 89
imp 27093 89
imp 538 27094
imp 27095 89
= 1036 692
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
imp 691 27101
imp 27102 89
imp 27103 104
imp 27096 27104
all 27105
all 27106
all 27107
spec 705 446 4264
spec 27108 127 27109
spec 27089 17 27110
spec 27058 1 27111
spec 27028 5 27112
imp 26999 27026
imp 2828 27114
imp 758 22246
all 27116
spec 27117 17 4264
spec 27115 1 27118
mp 3006 27119 4264
mp 26965 27120 4264
mp 23173 27113 27121
mp 23339 27122 4264
subst 26999 1 5 27123 4264
mp 24338 4264 27124
intro 27125
gen 27126
mp 26967 26984 27127
intro 27128
dne 27129
intro 27130
intro 27131
intro 27132
gen 27133
gen 27134
gen 27135
gen 27136
gen 27137
gen 27138
gen 27139
mp 832 26953 27140
intro 27141
imp 445 365
imp 326 27143
all 27144
+ 21095 1
= 27146 5
imp 27147 89
all 27148
imp 27149 89
imp 27150 89
imp 27145 27151
imp 27152 89
imp 27153 89
imp 326 27154
imp 27155 89
imp 27156 89
all 27157
+ 1312 1
= 27159 5
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 368 27164
imp 27165 89
imp 27166 89
imp 326 27167
imp 27168 89
imp 27169 89
all 27170
imp 27171 89
spec 378 113 4264
spec 27172 5 27173
imp 807 277
imp 948 27175
all 27176
all 27177
imp 27178 89
imp 1004 27179
imp 27180 89
imp 27181 89
all 27182
imp 27183 89
imp 27184 89
all 27185
imp 27186 89
imp 774 725
imp 758 27188
all 27189
all 27190
imp 27191 89
all 27192
imp 14717 365
imp 326 27194
all 27195
imp 807 725
imp 948 27197
all 27198
all 27199
imp 27200 89
all 27201
imp 27202 89
imp 24912 27203
imp 27196 27204
imp 326 27205
imp 22245 725
imp 589 27207
all 27208
all 27209
imp 27210 89
all 27211
imp 27212 89
imp 11409 27213
imp 368 27214
imp 326 27215
all 27216
= 1179 599
imp 27218 89
all 27219
imp 27220 89
imp 27221 89
imp 596 27222
imp 27223 89
imp 27224 725
imp 589 27225
all 27226
all 27227
imp 27228 89
all 27229
imp 27230 89
imp 23218 27231
imp 368 27232
imp 326 27233
all 27234
all 27235
spec 738 127 4264
spec 27236 112 27237
spec 27217 17 27238
spec 27206 1 27239
mp 326 27240 4264
mp 27145 27241 4264
= 4828 21095
imp 27243 89
all 27244
imp 27245 89
= 1030 1312
imp 27247 89
all 27248
imp 27249 89
imp 27163 24912
imp 27250 27251
= 3719 17
imp 27253 89
all 27254
imp 27255 89
imp 108 11409
imp 27256 27257
all 27258
spec 125 127 4264
spec 27259 17400 27260
spec 27252 1 27261
= 17400 17400
spec 27244 5 4264
refl 17400
law 27265
mp 27263 27264 27266
intro 27267
mp 27246 27262 27268
mp 27150 27269 4264
mp 4832 27242 27270
imp 22245 277
imp 1116 27272
all 27273
all 27274
imp 27275 89
imp 15746 27276
imp 27277 89
imp 27278 89
all 27279
imp 27280 89
imp 27281 89
all 27282
imp 27283 89
= 637 26593
imp 27285 89
all 27286
imp 27287 89
* 1 26593
+ 27289 127
= 5 27290
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
imp 27288 27295
imp 27296 89
= 127 21886
imp 27298 89
all 27299
imp 27300 89
imp 27301 89
imp 21884 27302
imp 27303 89
= 112 21886
imp 27305 89
all 27306
imp 27307 89
imp 27308 89
imp 21884 27309
imp 27310 89
imp 27304 27311
imp 948 27312
all 27313
all 27314
imp 27315 89
imp 27297 27316
imp 27317 89
imp 27318 89
all 27319
imp 14717 494
imp 326 27321
all 27322
imp 24916 575
imp 326 27324
all 27325
* 848 127
s 27327
= 169 27328
imp 27329 89
all 27330
imp 27331 89
* 1 27328
+ 27333 17
= 5 27334
imp 27335 89
all 27336
imp 27337 89
imp 27338 89
imp 27332 27339
imp 27340 89
= 446 599
imp 27342 89
all 27343
imp 27344 89
imp 27345 89
imp 596 27346
imp 27347 89
imp 27348 613
imp 1116 27349
all 27350
all 27351
imp 27352 89
imp 27341 27353
imp 27354 89
imp 27355 89
all 27356
imp 27357 89
imp 361 27358
imp 27326 27359
imp 571 27360
imp 361 450
imp 326 27362
all 27363
= 5 23332
imp 27365 89
all 27366
imp 27367 89
imp 27368 89
imp 23331 27369
imp 27370 89
= 590 767
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
imp 764 27376
imp 27377 89
= 112 767
imp 27379 89
all 27380
imp 27381 89
imp 27382 89
imp 764 27383
imp 27384 89
imp 27378 27385
imp 589 27386
all 27387
all 27388
imp 27389 89
imp 27371 27390
imp 27391 89
imp 27392 89
all 27393
imp 27394 89
imp 445 27395
imp 27364 27396
imp 441 27397
all 27398
spec 629 1 4264
spec 628 5 27400
spec 27399 112 27401
spec 27361 17 27402
mp 322 27403 4264
mp 27323 27404 4264
= 27159 17
imp 27406 89
all 27407
imp 27408 89
= 113 1312
imp 27410 89
all 27411
imp 27412 89
= 128 14870
imp 27414 89
all 27415
imp 27416 89
+ 14870 1
= 27418 5
imp 27419 89
all 27420
imp 27421 89
imp 27422 710
imp 27417 27423
= 4828 17
imp 27425 89
all 27426
imp 27427 89
imp 108 4832
imp 27428 27429
all 27430
spec 125 17 4264
spec 27431 21095 27432
spec 27424 5 27433
+ 17 446
= 27435 21095
spec 27411 446 4264
spec 13250 446 13251
mp 27436 27437 27438
intro 27439
mp 27413 27434 27440
mp 27409 27441 4264
mp 117 27405 27442
= 9371 1706
imp 27444 89
all 27445
imp 27446 89
+ 1711 590
= 17 27448
imp 27449 89
all 27450
imp 27451 89
imp 27452 89
imp 27447 27453
imp 27454 89
imp 22268 277
imp 1701 27456
all 27457
all 27458
imp 27459 89
imp 27455 27460
imp 27461 89
imp 27462 89
all 27463
imp 27464 89
imp 27465 89
all 27466
imp 27467 89
spec 27466 1 4264
imp 807 27311
imp 948 27470
all 27471
all 27472
imp 27473 89
imp 27297 27474
imp 27475 89
spec 27279 17 4264
mp 27297 4264 4264
= 446 22177
imp 27479 89
all 27480
imp 27481 89
imp 27482 89
imp 22175 27483
imp 27484 89
= 127 22177
imp 27486 89
all 27487
imp 27488 89
imp 27489 89
imp 22175 27490
imp 27491 89
imp 27485 27492
imp 12612 27493
= 446 767
imp 27495 89
all 27496
imp 27497 89
imp 27498 89
imp 764 27499
imp 27500 89
imp 27378 27501
imp 1701 27502
all 27503
spec 27504 5 4264
spec 27494 1 27505
mp 948 27506 4264
* 380 798
s 27508
= 7 27509
imp 27510 89
all 27511
imp 27512 89
* 1 27509
+ 27514 5
= 1036 27515
imp 27516 89
all 27517
imp 27518 89
imp 27519 89
imp 27513 27520
imp 27521 89
imp 27522 27485
imp 12612 27523
imp 22268 27378
imp 1701 27525
all 27526
spec 27527 5 4264
spec 27524 1 27528
mp 948 27529 4264
mp 807 27530 4264
mp 27304 27507 27531
intro 27532
intro 27533
gen 27534
gen 27535
mp 27473 27478 27536
intro 27537
mp 27476 27477 27538
intro 27539
mp 27281 27469 27540
intro 27541
intro 27542
mp 27315 4264 4264
intro 27544
intro 27545
mp 27317 4264 27546
intro 27547
dne 27548
mp 27315 27543 27549
intro 27550
intro 27478
intro 27552
mp 27317 4264 27553
intro 27554
dne 27555
mp 27297 27551 27556
intro 27557
mp 27318 27558 4264
mp 27468 4264 27559
intro 27560
gen 27561
mp 27320 27443 27562
intro 27563
dne 27564
mp 27284 4264 27565
intro 27566
gen 27567
mp 27193 27271 27568
intro 27569
dne 27570
intro 27571
mp 27150 4264 4264
intro 27573
intro 27574
mp 27152 4264 27575
intro 27576
dne 27577
mp 27150 27572 27578
intro 27579
mp 27145 4264 4264
intro 27581
intro 27582
mp 27152 4264 27583
intro 27584
dne 27585
mp 27145 27580 27586
intro 27587
mp 27153 4264 4264
intro 27589
intro 27590
mp 27155 4264 27591
intro 27592
dne 27593
mp 27153 27588 27594
intro 27595
mp 326 4264 4264
intro 27597
intro 27598
mp 27155 4264 27599
intro 27600
dne 27601
mp 326 27596 27602
intro 27603
mp 27156 27604 4264
mp 27187 4264 27605
intro 27606
gen 27607
mp 27158 27174 27608
intro 27609
dne 27610
gen 27611
gen 27612
gen 27613
gen 27614
mp 791 27142 27615
intro 27616
imp 774 27311
imp 12540 27618
all 27619
all 27620
imp 27621 89
all 27622
imp 27623 89
imp 361 27624
all 27625
spec 27625 5 4264
spec 92 5 4264
mp 15695 27627 27628
intro 27629
= 169 636
imp 27631 89
all 27632
imp 27633 89
imp 27634 27618
all 27635
all 27636
imp 27637 89
all 27638
imp 27639 89
imp 501 27640
imp 27625 27641
all 27642
imp 262 726
all 27644
all 27645
imp 27646 89
all 27647
imp 27648 89
imp 20064 27649
ind 27625
= 0 270
imp 27652 89
all 27653
imp 27654 89
imp 27655 89
imp 268 27656
imp 27657 89
imp 21893 27658
imp 262 27659
all 27660
all 27661
spec 27647 0 4264
imp 97 20509
imp 20097 27664
spec 20514 0 20515
spec 27665 5 27666
mp 262 27667 4264
spec 97 5 4264
mp 20064 27668 27669
mp 15690 20505 27670
intro 27671
dne 27672
intro 27673
intro 27674
gen 27675
gen 27676
mp 27662 27663 27677
intro 27678
intro 27679
mp 27650 27651 27680
mp 361 4264 4264
= 169 638
imp 27683 89
all 27684
imp 27685 89
imp 807 613
imp 27686 27687
all 27688
all 27689
imp 27690 89
all 27691
imp 27692 89
imp 22184 89
all 27694
imp 774 89
all 27696
imp 27697 89
= 798 270
imp 27699 89
all 27700
imp 27701 89
imp 27702 89
imp 268 27703
imp 27704 89
imp 27705 89
all 27706
imp 27707 89
all 27708
spec 417 446 4264
spec 27709 127 27710
spec 27698 5 27711
imp 22245 27385
imp 852 27713
all 27714
all 27715
imp 27716 89
all 27717
imp 27718 89
* 636 446
s 27720
= 169 27721
imp 27722 89
all 27723
imp 27724 89
* 1 27721
+ 27726 17
= 5 27727
imp 27728 89
all 27729
imp 27730 89
imp 27731 89
imp 27725 27732
imp 27733 89
imp 27501 27385
imp 758 27735
all 27736
all 27737
imp 27738 89
imp 27734 27739
imp 27740 89
imp 27741 89
all 27742
= 59 590
imp 27744 89
all 27745
imp 27746 89
imp 14717 27747
imp 326 27748
all 27749
* 638 590
s 27751
= 169 27752
imp 27753 89
all 27754
imp 27755 89
* 1 27752
+ 27757 17
= 5 27758
imp 27759 89
all 27760
imp 27761 89
imp 27762 89
imp 27756 27763
imp 27764 89
= 590 800
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
imp 797 27770
imp 27771 89
= 112 800
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
imp 797 27777
imp 27778 89
imp 27772 27779
imp 948 27780
all 27781
all 27782
imp 27783 89
imp 27765 27784
imp 27785 89
imp 27786 89
all 27787
imp 27788 89
imp 14717 27789
imp 27750 27790
imp 1600 27791
= 59 597
imp 27793 89
all 27794
imp 27795 89
imp 361 27796
imp 326 27797
all 27798
= 5 24331
imp 27800 89
all 27801
imp 27802 89
imp 27803 89
imp 24329 27804
imp 27805 89
= 597 22238
imp 27807 89
all 27808
imp 27809 89
imp 27810 89
imp 22236 27811
imp 27812 89
= 112 22238
imp 27814 89
all 27815
imp 27816 89
imp 27817 89
imp 22236 27818
imp 27819 89
imp 27813 27820
imp 589 27821
all 27822
all 27823
imp 27824 89
imp 27806 27825
imp 27826 89
imp 27827 89
all 27828
imp 27829 89
imp 24916 27830
imp 27799 27831
imp 3254 27832
all 27833
= 765 599
imp 27835 89
all 27836
imp 27837 89
imp 27838 89
imp 596 27839
imp 27840 89
imp 27841 613
imp 589 27842
all 27843
all 27844
imp 27845 89
imp 585 27846
imp 27847 89
imp 27848 89
all 27849
imp 27850 89
imp 361 27851
imp 578 27852
imp 571 27853
all 27854
all 27855
spec 629 5 4264
spec 27856 112 27857
spec 27834 17 27858
spec 27792 1 27859
mp 441 27860 4264
= 8 597
imp 27862 89
all 27863
imp 27864 89
imp 27865 27747
imp 326 27866
spec 27867 1 4264
mp 326 27868 4264
imp 4832 108
imp 13865 27870
spec 125 1 4264
spec 124 112 27872
spec 27871 446 27873
mp 445 27874 4264
mp 10661 27875 4264
mp 24916 27869 27876
intro 27877
intro 27878
gen 27879
mp 453 27861 27880
= 3719 127
imp 27882 89
all 27883
imp 27884 89
imp 23218 108
imp 6417 27886
spec 124 590 27872
spec 27887 112 27888
* 636 597
s 27890
= 7 27891
imp 27892 89
all 27893
imp 27894 89
* 1 27891
+ 27896 5
= 765 27897
imp 27898 89
all 27899
imp 27900 89
imp 27901 89
imp 27895 27902
imp 27903 89
= 8 765
imp 27905 89
all 27906
imp 27907 89
imp 27904 27908
imp 807 4589
all 27910
= 8 1036
imp 27912 89
all 27913
imp 27914 89
imp 26977 27915
all 27916
all 27917
spec 634 590 4264
spec 27918 446 27919
spec 27911 17 27920
spec 27909 1 27921
mp 22184 27922 4264
mp 27865 27889 27923
mp 27885 27924 4264
mp 445 27881 27925
imp 22268 27779
imp 2476 27927
all 27928
all 27929
imp 27930 89
all 27931
imp 27932 89
spec 27931 1 4264
= 5 446
imp 27935 89
= 590 27078
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
imp 27077 27941
imp 27942 89
= 127 27078
imp 27944 89
all 27945
imp 27946 89
imp 27947 89
imp 27077 27948
imp 27949 89
imp 27943 27950
imp 21075 27951
= 446 22238
imp 27953 89
all 27954
imp 27955 89
imp 27956 89
imp 22236 27957
imp 27958 89
imp 27813 27959
imp 1116 27960
all 27961
spec 27962 5 4264
spec 27952 1 27963
mp 758 27964 4264
* 380 1036
s 27966
= 7 27967
imp 27968 89
all 27969
imp 27970 89
* 1 27967
+ 27972 5
= 1179 27973
imp 27974 89
all 27975
imp 27976 89
imp 27977 89
imp 27971 27978
imp 27979 89
imp 27980 27943
imp 21075 27981
imp 22292 27813
imp 1116 27983
all 27984
spec 27985 5 4264
spec 27982 1 27986
mp 758 27987 4264
mp 22245 27988 4264
mp 27501 27965 27989
intro 27990
spec 22383 446 22384
spec 22390 446 22391
mp 852 27993 4264
mp 13966 27992 27994
mp 27936 27995 4264
mp 758 27991 27996
mp 27385 4264 27997
intro 27998
* 6 765
s 28000
= 169 28001
imp 28002 89
all 28003
imp 28004 89
* 1 28001
+ 28006 17
= 127 28007
imp 28008 89
all 28009
imp 28010 89
imp 28011 89
imp 28005 28012
imp 28013 89
subst 1652 5 446 4264 15504
* 848 798
s 28016
= 7 28017
imp 28018 89
all 28019
imp 28020 89
* 1 28017
+ 28022 5
= 1036 28023
imp 28024 89
all 28025
imp 28026 89
imp 28027 89
imp 28021 28028
imp 28029 89
* 1022 765
s 28031
= 7 28032
imp 28033 89
all 28034
imp 28035 89
* 1 28032
+ 28037 5
= 127 28038
imp 28039 89
all 28040
imp 28041 89
imp 28042 89
imp 28036 28043
imp 28044 89
= 637 28017
imp 28046 89
all 28047
imp 28048 89
+ 28022 127
= 1036 28050
imp 28051 89
all 28052
imp 28053 89
imp 28054 89
imp 28049 28055
imp 28056 89
* 1022 1036
s 28058
= 1046 28059
imp 28060 89
all 28061
imp 28062 89
* 1 28059
+ 28064 446
= 1179 28065
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
imp 28063 28070
imp 28071 89
= 7 28059
imp 28073 89
all 28074
imp 28075 89
+ 28064 5
= 1179 28077
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
imp 28076 28082
imp 28083 89
imp 28084 4679
imp 28072 28085
* 1222 1179
s 28087
= 169 28088
imp 28089 89
all 28090
imp 28091 89
* 1 28088
+ 28093 17
= 1084 28094
imp 28095 89
all 28096
imp 28097 89
imp 28098 89
imp 28092 28099
imp 28100 89
= 7 28088
imp 28102 89
all 28103
imp 28104 89
+ 28093 5
= 1084 28106
imp 28107 89
all 28108
imp 28109 89
imp 28110 89
imp 28105 28111
imp 28112 89
imp 28113 104
imp 28101 28114
all 28115
* 380 1084
s 28117
= 169 28118
imp 28119 89
all 28120
imp 28121 89
* 1 28118
+ 28123 17
= 1047 28124
imp 28125 89
all 28126
imp 28127 89
imp 28128 89
imp 28122 28129
imp 28130 89
= 7 28118
imp 28132 89
all 28133
imp 28134 89
+ 28123 5
= 1047 28136
imp 28137 89
all 28138
imp 28139 89
imp 28140 89
imp 28135 28141
imp 28142 89
imp 28143 104
imp 28131 28144
all 28145
all 28146
= 1076 540
imp 28148 89
all 28149
imp 28150 89
imp 28151 89
imp 538 28152
imp 28153 89
= 1076 692
imp 28155 89
all 28156
imp 28157 89
imp 28158 89
imp 691 28159
imp 28160 89
imp 28161 104
imp 28154 28162
all 28163
all 28164
all 28165
spec 705 798 4264
spec 28166 765 28167
spec 28147 446 28168
spec 28116 112 28169
spec 28086 1 28170
mp 28057 28171 4264
mp 28030 28172 4264
subst 28045 112 1 28173 4264
intro 28174
* 6 1036
s 28176
= 169 28177
imp 28178 89
all 28179
imp 28180 89
* 1 28177
+ 28182 17
= 1179 28183
imp 28184 89
all 28185
imp 28186 89
imp 28187 89
imp 28181 28188
imp 28189 89
subst 11268 446 5 28015 25853
subst 28190 5 446 28191 4264
mp 28030 28175 28192
subst 28014 446 5 28015 28193
mp 27385 4264 28194
intro 28195
mp 27936 27999 28196
intro 28197
dne 28198
intro 28199
intro 28200
gen 28201
gen 28202
mp 27716 27934 28203
intro 28204
intro 28205
mp 27738 4264 4264
intro 28207
intro 28208
mp 27740 4264 28209
intro 28210
dne 28211
mp 27738 28206 28212
intro 28213
mp 27734 4264 4264
intro 28215
intro 28216
mp 27740 4264 28217
intro 28218
dne 28219
mp 27734 28214 28220
intro 28221
mp 27741 28222 4264
mp 27933 4264 28223
intro 28224
gen 28225
mp 27743 27926 28226
intro 28227
dne 28228
mp 27719 4264 28229
intro 28230
gen 28231
mp 27695 27712 28232
intro 28233
dne 28234
mp 27693 4264 28235
intro 28236
gen 28237
mp 27623 27682 28238
intro 28239
dne 28240
intro 28241
= 25 168
imp 28243 89
all 28244
imp 28245 89
imp 186 108
imp 28246 28247
spec 124 193 27872
spec 28248 17 28249
spec 102 1 4264
mp 102 28250 28251
mp 501 28252 4264
mp 361 28242 28253
intro 28254
intro 28255
gen 28256
mp 27643 27681 28257
mp 27626 27630 28258
intro 28259
intro 28260
intro 28261
gen 28262
gen 28263
gen 28264
gen 28265
mp 739 27617 28266
intro 28267
+ 548 5
= 28269 446
imp 28270 89
all 28271
imp 28272 89
imp 28273 89
imp 691 28274
imp 28275 89
+ 548 17
= 28277 446
imp 28278 89
all 28279
imp 28280 89
imp 28281 89
imp 538 28282
imp 28283 89
= 740 27721
imp 28285 89
all 28286
imp 28287 89
* 27721 1
+ 28289 112
= 28290 590
imp 28291 89
all 28292
imp 28293 89
imp 28294 89
imp 28288 28295
imp 28296 89
= 7 27721
imp 28298 89
all 28299
imp 28300 89
+ 28289 5
= 28302 590
imp 28303 89
all 28304
imp 28305 89
imp 28306 89
imp 28301 28307
imp 28308 89
imp 28309 1455
imp 28297 28310
* 27752 1
+ 28312 17
= 28313 597
imp 28314 89
all 28315
imp 28316 89
imp 28317 89
imp 27756 28318
imp 28319 89
= 7 27752
imp 28321 89
all 28322
imp 28323 89
+ 28312 5
= 28325 597
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
imp 28324 28330
imp 28331 89
imp 28332 104
imp 28320 28333
all 28334
= 662 765
imp 28336 89
all 28337
imp 28338 89
imp 28339 89
imp 661 28340
imp 28341 89
= 386 765
imp 28343 89
all 28344
imp 28345 89
imp 28346 89
imp 384 28347
imp 28348 89
imp 28349 104
imp 28342 28350
all 28351
all 28352
spec 681 127 4264
spec 28353 263 28354
spec 28335 5 28355
spec 28311 1 28356
+ 27726 5
= 590 28358
imp 28359 89
all 28360
imp 28361 89
imp 28362 89
imp 28301 28363
imp 28364 89
imp 28365 28309
* 592 1
+ 28367 5
= 28368 597
imp 28369 89
all 28370
imp 28371 89
imp 28372 89
imp 596 28373
imp 28374 89
imp 606 28375
all 28376
= 765 270
imp 28378 89
all 28379
imp 28380 89
imp 28381 89
imp 268 28382
imp 28383 89
= 400 765
imp 28385 89
all 28386
imp 28387 89
imp 28388 89
imp 268 28389
imp 28390 89
imp 28384 28391
all 28392
all 28393
spec 686 127 4264
spec 28394 112 28395
spec 28377 17 28396
spec 28366 5 28397
mp 547 28398 4264
mp 28284 28357 28399
spec 28366 1 28397
mp 699 28401 4264
mp 28276 28400 28402
intro 28403
intro 28404
gen 28405
gen 28406
gen 28407
gen 28408
gen 28409
mp 706 28268 28410
intro 28411
mp 268 4264 4264
intro 28413
intro 28414
mp 276 4264 28415
intro 28416
dne 28417
mp 268 4264 28418
mp 274 4264 4264
intro 28420
intro 28421
mp 276 4264 28422
intro 28423
dne 28424
spec 28279 1 4264
* 506 5
+ 28427 17
= 28428 1
subst 25031 127 270 4264 25033
= 28428 42
= 548 539
spec 66 264 4264
spec 28432 1 28433
refl 400
law 28435
subst 28431 399 269 28434 28436
subst 28429 270 127 28430 28437
mp 401 28426 28438
intro 28439
mp 28281 4264 28440
intro 28441
gen 28442
mp 273 28425 28443
intro 28444
dne 28445
mp 404 28419 28446
intro 28447
intro 28448
gen 28449
gen 28450
gen 28451
gen 28452
mp 687 28412 28453
intro 28454
imp 648 89
all 28456
+ 643 17
= 644 28458
= 12929 13249
imp 28460 24789
spec 25025 17 25026
spec 28461 643 28462
+ 17243 127
= 28464 1
+ 16111 112
+ 17243 112
= 28466 28467
imp 361 1455
imp 121 28469
spec 214 5 4264
spec 28470 1 28471
= 740 638
imp 28473 89
all 28474
imp 28475 89
+ 952 112
= 28477 590
+ 16111 127
= 28479 590
imp 28480 204
imp 28478 28481
imp 14231 28482
+ 1120 127
= 28484 597
+ 17986 446
= 28486 597
imp 28487 204
imp 28485 28488
imp 14360 28489
all 28490
= 9371 1222
imp 28492 89
all 28493
imp 28494 89
+ 1705 446
= 28496 765
+ 17483 17
= 28498 765
imp 28499 204
imp 28497 28500
imp 28495 28501
all 28502
all 28503
+ 1223 112
= 28505 798
* 1222 1
+ 28507 17
= 28508 798
imp 28509 204
imp 28506 28510
imp 15144 28511
all 28512
all 28513
all 28514
all 24956
spec 656 446 4264
spec 28516 127 28517
spec 28515 17 28518
spec 28504 112 28519
spec 28491 1 28520
spec 28483 5 28521
mp 28476 28522 4264
mp 648 28523 4264
mp 645 28524 4264
mp 108 28472 28525
= 28464 590
= 28466 590
imp 28528 361
imp 28527 28529
imp 14868 28530
+ 1120 446
= 28532 597
+ 17986 127
= 28534 597
imp 28535 204
imp 28533 28536
imp 14973 28537
all 28538
+ 1705 590
= 28540 765
imp 28541 28500
imp 15072 28542
all 28543
all 28544
spec 28515 112 28518
spec 28545 17 28546
spec 28539 5 28547
spec 28531 1 28548
mp 642 28549 4264
mp 645 28550 4264
mp 648 28551 4264
mp 204 28526 28552
subst 1652 5 1 28553 15504
subst 2593 1 5 28554 4271
refl 28458
law 28556
subst 28468 5 1 28555 28557
= 1 28477
refl 647
law 28560
subst 28559 647 446 4264 28561
subst 25841 647 28458 28558 28562
subst 28465 446 28458 28563 4264
mp 28459 28463 28564
mp 14697 4264 28565
intro 28566
gen 28567
mp 28457 4264 28568
intro 28569
dne 28570
mp 37 4264 28571
intro 28572
gen 28573
mp 665 4264 28574
intro 28575
dne 28576
intro 28577
mp 673 4264 4264
intro 28579
intro 28580
mp 675 4264 28581
intro 28582
dne 28583
mp 673 28578 28584
intro 28585
mp 384 4264 4264
intro 28587
intro 28588
mp 675 4264 28589
intro 28590
dne 28591
mp 384 28586 28592
intro 28593
mp 676 28594 4264
intro 28595
mp 666 4264 4264
intro 28597
intro 28598
mp 668 4264 28599
intro 28600
dne 28601
mp 666 28596 28602
intro 28603
intro 23661
intro 28605
mp 668 4264 28606
intro 28607
dne 28608
mp 661 28604 28609
intro 28610
mp 669 28611 4264
intro 28612
intro 28613
gen 28614
gen 28615
gen 28616
gen 28617
mp 682 28455 28618
intro 28619
s 28464
+ 28621 1
= 28622 28464
imp 28623 89
all 28624
imp 28625 89
spec 181 644 4264
+ 28477 1
= 28628 28464
imp 28629 89
all 28630
imp 28631 89
= 28622 28477
imp 28633 89
all 28634
imp 28635 89
+ 17246 446
s 28637
+ 28638 1
+ 17242 127
= 28639 28640
imp 28641 89
all 28642
imp 28643 89
+ 28640 1
= 28645 5
imp 28646 89
all 28647
imp 28648 89
= 28639 5
imp 28650 89
all 28651
imp 28652 89
imp 28649 28653
imp 28644 28654
* 1022 127
+ 28656 590
s 28657
+ 28658 1
= 28659 17
imp 28660 89
all 28661
imp 28662 89
= 28659 5
imp 28664 89
all 28665
imp 28666 89
imp 108 28667
imp 28663 28668
all 28669
s 644
spec 125 28671 4264
spec 28670 647 28672
spec 28655 644 28673
+ 17243 638
+ 28675 1
= 28676 28477
imp 28677 89
all 28678
imp 28679 89
= 28622 28675
imp 28681 89
all 28682
imp 28683 89
+ 17246 848
= 28639 28685
imp 28686 89
all 28687
imp 28688 89
+ 28685 1
= 28690 5
imp 28691 89
all 28692
imp 28693 89
imp 28694 28653
imp 28689 28695
+ 643 636
spec 28670 28697 28672
spec 28696 647 28698
+ 17243 636
+ 28700 1
= 28701 28675
imp 28702 89
all 28703
imp 28704 89
= 28622 28700
imp 28706 89
all 28707
imp 28708 89
+ 17246 638
= 28639 28710
imp 28711 89
all 28712
imp 28713 89
+ 28710 1
= 28715 5
imp 28716 89
all 28717
imp 28718 89
imp 28719 28653
imp 28714 28720
+ 643 380
spec 28670 28722 28672
spec 28721 28697 28723
= 28671 28722
= 28621 1
imp 28726 28653
spec 110 28671 4264
spec 28727 28722 28728
= 1 28700
addS 643 112
law 28731
refl 28722
law 28733
subst 28730 28722 28671 28732 28734
mp 28725 28729 28735
mp 28709 28724 28736
+ 17243 1
= 28738 17243
imp 28739 89
all 28740
imp 28741 89
+ 17246 1
= 28743 17246
imp 28744 89
all 28745
imp 28746 89
+ 17246 5
= 28715 28748
imp 28749 89
all 28750
imp 28751 89
imp 14712 28752
imp 28747 28753
+ 28656 1
= 28755 28656
imp 28756 89
all 28757
imp 28758 89
+ 28656 17
+ 28760 1
+ 28656 5
= 28761 28762
imp 28763 89
all 28764
imp 28765 89
imp 108 28766
imp 28759 28767
all 28768
+ 22555 1
= 28770 112
imp 28771 89
all 28772
imp 28773 89
+ 22555 17
+ 28775 1
= 28776 135
imp 28777 89
all 28778
imp 28779 89
imp 108 28780
imp 28774 28781
all 28782
all 28783
spec 144 643 4264
spec 28784 643 28785
spec 28769 380 28786
spec 28754 636 28787
spec 92 643 4264
mp 28742 28788 28789
mp 642 28790 4264
mp 28705 28737 28791
mp 28684 28699 28792
+ 952 1
= 28794 28477
imp 28795 89
all 28796
imp 28797 89
= 28676 952
imp 28799 89
all 28800
imp 28801 89
= 28690 17242
imp 28803 89
all 28804
imp 28805 89
+ 17242 1
= 28807 5
imp 28808 89
all 28809
imp 28810 89
imp 28811 28694
imp 28806 28812
+ 28656 1022
+ 28814 1
= 28815 17
imp 28816 89
all 28817
imp 28818 89
= 28815 5
imp 28820 89
all 28821
imp 28822 89
imp 108 28823
imp 28819 28824
all 28825
spec 125 28697 4264
spec 28826 646 28827
spec 28813 647 28828
* 638 168
+ 28830 1
= 28831 952
imp 28832 89
all 28833
imp 28834 89
= 28676 28830
imp 28836 89
all 28837
imp 28838 89
* 848 380
= 28690 28840
imp 28841 89
all 28842
imp 28843 89
+ 28840 1
= 28845 5
imp 28846 89
all 28847
imp 28848 89
imp 28849 28694
imp 28844 28850
* 636 6
spec 28826 28852 28827
spec 28851 646 28853
= 28697 28852
= 28675 1
imp 28856 28694
spec 110 28697 4264
spec 28857 28852 28858
= 1 28830
mulS 636 5
law 28861
refl 28852
law 28863
subst 28860 28852 28697 28862 28864
mp 28855 28859 28865
mp 28839 28854 28866
= 28845 1120
imp 28868 89
all 28869
imp 28870 89
imp 20509 28871
imp 23376 28872
= 1023 1022
imp 28874 89
all 28875
imp 28876 89
+ 16114 1
= 28878 1705
imp 28879 89
all 28880
imp 28881 89
imp 108 28882
imp 28877 28883
all 28884
* 1222 17
+ 28886 1
= 28887 148
imp 28888 89
all 28889
imp 28890 89
imp 108 28891
imp 14427 28892
all 28893
all 28894
spec 157 636 4264
spec 28895 636 28896
spec 28885 6 28897
spec 28873 1 28898
mp 23372 28899 23409
mp 186 28900 4264
mp 28835 28867 28901
mp 28802 28829 28902
= 647 647
spec 28796 17 4264
mp 28904 28905 28561
intro 28906
mp 28798 28903 28907
mp 28680 28793 28908
mp 28636 28674 28909
= 647 644
= 28477 1
imp 28912 28649
spec 110 647 4264
spec 28913 644 28914
= 1 28464
refl 644
law 28917
subst 28916 644 446 4264 28918
subst 28912 446 644 28919 4264
mp 28911 28915 28920
mp 28632 28910 28921
mp 28626 28627 28922
intro 28923
imp 204 89
spec 236 1 4264
spec 235 5 28926
mp 28925 28927 4264
mp 186 28924 28928
intro 28929
dne 28930
intro 28931
intro 28932
intro 28933
gen 28934
gen 28935
gen 28936
gen 28937
gen 28938
gen 28939
mp 657 28620 28940
intro 28941
+ 5 269
= 28943 127
spec 13863 269 4264
* 5 506
+ 17 28946
= 28947 1
spec 20965 269 20966
subst 28948 270 127 28430 28949
mp 28944 28945 28950
intro 28951
mp 13865 4264 28952
intro 28953
gen 28954
mp 273 28425 28955
intro 28956
dne 28957
intro 28958
gen 28959
gen 28960
gen 28961
gen 28962
mp 635 28942 28963
intro 28964
s 24980
* 28966 1
* 27721 17
s 28968
= 28967 28969
imp 28970 89
all 28971
imp 28972 89
imp 1472 28973
all 28974
imp 28975 89
all 28976
imp 204 450
imp 326 28978
all 28979
* 6 590
s 28981
* 28982 1
* 22171 17
s 28984
= 28983 28985
imp 28986 89
all 28987
imp 28988 89
imp 501 28989
all 28990
imp 28991 89
all 28992
imp 28993 89
imp 28980 28994
imp 441 28995
spec 520 17 4264
spec 28996 5 28997
mp 571 28998 4264
mp 578 28999 4264
+ 27726 112
= 5 29001
imp 29002 89
all 29003
imp 29004 89
imp 29005 89
imp 28288 29006
imp 29007 89
imp 774 27385
imp 758 29009
all 29010
all 29011
imp 29012 89
imp 29008 29013
imp 29014 89
imp 29015 89
all 29016
imp 29017 89
s 28427
* 505 446
+ 29020 17
* 29019 29021
+ 446 29022
= 29023 540
imp 29024 89
all 29025
imp 29026 89
imp 29027 89
imp 538 29028
imp 29029 89
* 27752 112
s 29031
* 27751 597
+ 29033 127
* 29032 29034
+ 597 29035
= 29036 599
imp 29037 89
all 29038
imp 29039 89
imp 29040 89
imp 596 29041
imp 29042 89
imp 606 29043
imp 589 29044
all 29045
all 29046
imp 29047 89
imp 29030 29048
imp 29049 89
s 399
* 263 127
+ 29052 5
* 29051 29053
+ 127 29054
spec 29016 29055 4264
= 25 505
imp 29057 89
all 29058
imp 29059 89
imp 121 22389
spec 175 5 4264
spec 29061 263 29062
= 128 505
imp 29064 89
all 29065
imp 29066 89
imp 4832 121
imp 14144 29068
= 128 17
imp 29070 89
all 29071
imp 29072 89
imp 108 710
imp 29073 29074
all 29075
spec 125 5 4264
spec 29076 112 29077
spec 29069 263 29078
mp 13832 29079 4264
= 4640 505
imp 29081 89
all 29082
imp 29083 89
= 128 4639
imp 29085 89
all 29086
imp 29087 89
= 4828 4653
imp 29089 89
all 29090
imp 29091 89
= 4654 5
imp 29093 89
all 29094
imp 29095 89
imp 29096 4832
imp 29092 29097
= 1030 17
imp 29099 89
all 29100
imp 29101 89
imp 108 24912
imp 29102 29103
all 29104
spec 125 112 4264
spec 29105 17269 29106
spec 29098 263 29107
= 112 17269
imp 4679 4832
spec 110 112 4264
spec 29110 17269 29111
= 1 4639
spec 56 112 4264
refl 17269
law 29115
subst 29113 17269 112 29114 29116
mp 29109 29112 29117
mp 29088 29108 29118
= 4654 643
imp 29120 89
all 29121
imp 29122 89
imp 4832 29123
imp 24870 29124
= 313 638
imp 29126 89
all 29127
imp 29128 89
= 4684 952
imp 29130 89
all 29131
imp 29132 89
imp 108 29133
imp 29129 29134
all 29135
= 4684 148
imp 29137 89
all 29138
imp 29139 89
imp 108 29140
imp 571 29141
all 29142
all 29143
spec 157 51 4264
spec 29144 168 29145
spec 29136 112 29146
spec 29125 112 29147
mp 24866 29148 26296
spec 92 112 4264
mp 15312 29149 29150
mp 29084 29119 29151
mp 29067 29080 29152
mp 29060 29063 29153
mp 538 4264 29154
* 1 29053
+ 29156 127
* 29157 264
+ 29158 5
= 29055 29159
spec 29025 29157 4264
s 548
* 29162 29021
+ 446 29163
* 1 29021
+ 29165 446
* 29166 506
+ 29167 17
= 29164 29168
s 28289
* 27720 590
+ 29171 5
* 29170 29172
+ 590 29173
* 1 29172
+ 29175 590
* 29176 27721
+ 29177 5
= 29174 29178
all 29179
s 28312
* 27751 17
+ 29182 5
* 29181 29183
+ 17 29184
* 1 29183
+ 29186 17
* 29187 27752
+ 29188 5
= 29185 29189
all 29190
all 29191
spec 533 263 4264
spec 29192 127 29193
spec 29180 5 29194
spec 29169 1 29195
mp 29160 29161 29196
intro 29197
mp 29027 29155 29198
intro 29199
mp 29030 4264 29200
= 28367 29035
imp 29202 89
all 29203
imp 29204 89
* 24325 1
= 29206 5
imp 29207 89
all 29208
imp 29209 89
= 21087 24331
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
imp 24329 29215
imp 29216 89
imp 29210 29217
imp 24338 29218
+ 29171 112
* 28969 29220
= 169 26986
imp 29222 89
all 29223
imp 29224 89
+ 26991 17
= 798 29226
imp 29227 89
all 29228
imp 29229 89
imp 29230 89
imp 29225 29231
imp 29232 89
* 26986 1
= 29234 5
imp 29235 89
all 29236
imp 29237 89
+ 798 5
= 29239 29226
imp 29240 89
all 29241
imp 29242 89
imp 29243 89
imp 29225 29244
imp 29245 89
imp 29238 29246
imp 29233 29247
all 29248
= 169 27509
imp 29250 89
all 29251
imp 29252 89
+ 27514 17
= 1036 29254
imp 29255 89
all 29256
imp 29257 89
imp 29258 89
imp 29253 29259
imp 29260 89
* 27509 1
= 29262 5
imp 29263 89
all 29264
imp 29265 89
+ 1036 5
= 29267 29254
imp 29268 89
all 29269
imp 29270 89
imp 29271 89
imp 29253 29272
imp 29273 89
imp 29266 29274
imp 29261 29275
all 29276
all 29277
= 1179 540
imp 29279 89
all 29280
imp 29281 89
imp 29282 89
imp 538 29283
imp 29284 89
+ 1179 5
= 29286 540
imp 29287 89
all 29288
imp 29289 89
imp 29290 89
imp 538 29291
imp 29292 89
imp 552 29293
imp 29285 29294
all 29295
all 29296
all 29297
spec 566 590 4264
spec 29298 446 29299
spec 29278 5 29300
spec 29249 1 29301
spec 29219 29221 29302
mp 606 29303 4264
= 28367 29032
imp 29305 89
all 29306
imp 29307 89
* 848 597
s 29309
* 29310 127
s 29311
= 29206 29312
imp 29313 89
all 29314
imp 29315 89
* 29312 5
= 29206 29317
imp 29318 89
all 29319
imp 29320 89
imp 29316 29321
= 29234 17
imp 29323 89
all 29324
imp 29325 89
= 29234 69
imp 29327 89
all 29328
imp 29329 89
imp 29326 29330
all 29331
spec 346 28966 4264
spec 29332 28969 29333
spec 29322 29220 29334
* 6 597
s 29336
* 29337 1
= 29338 29312
imp 29339 89
all 29340
imp 29341 89
imp 1604 29342
spec 29343 5 4264
mp 589 29344 4264
mp 29308 29335 29345
mp 29205 29304 29346
intro 29347
intro 29348
gen 29349
gen 29350
mp 29047 29201 29351
intro 29352
mp 29050 29056 29353
intro 29354
mp 29018 4264 29355
intro 29356
gen 29357
mp 28977 29000 29358
intro 29359
dne 29360
intro 29361
intro 29362
intro 29363
gen 29364
gen 29365
gen 29366
gen 29367
mp 630 28965 29368
intro 29369
mp 538 4264 4264
intro 29371
intro 29372
mp 546 4264 29373
intro 29374
dne 29375
mp 538 4264 29376
mp 544 4264 4264
intro 29378
intro 29379
mp 546 4264 29380
intro 29381
dne 29382
+ 590 17
= 29384 29001
imp 29385 89
all 29386
imp 29387 89
= 28289 17
imp 29389 89
all 29390
+ 27757 127
= 2743 29392
imp 29393 89
all 29394
imp 29395 89
* 8 27721
+ 29397 112
= 29384 29398
spec 29394 8 4264
* 18 27752
+ 29401 127
= 13249 29402
* 5 27721
+ 29404 112
subst 11138 590 29405 4264 25789
* 17 27752
+ 29407 127
+ 29408 1
= 29409 29402
* 27752 5
= 1 29411
refl 28289
law 29413
subst 29412 28289 17 4264 29414
subst 3185 17 28289 29415 14724
+ 29408 29411
= 29417 1
* 1 18252
+ 4741 112
+ 18253 29420
+ 5 29421
+ 12833 29422
+ 29419 29423
+ 1 29424
= 1 29402
= 29402 1
+ 18253 4741
+ 5 29428
+ 12833 29429
+ 29419 29430
+ 1 29431
+ 29432 112
+ 18273 12954
+ 17 29434
+ 1504 29435
+ 19473 29436
+ 5 29437
+ 29438 127
= 29439 1
+ 29431 112
+ 1 29441
+ 29437 127
+ 5 29443
= 29444 8
= 29443 1
+ 29430 112
+ 29419 29447
+ 29436 127
+ 19473 29449
+ 19473 1
= 29450 29451
= 29449 1
+ 29429 112
+ 12833 29454
+ 29435 127
+ 1504 29456
= 29457 4955
= 29456 1
+ 29428 112
+ 5 29460
+ 29434 127
+ 17 29462
= 29463 25
+ 29434 1
+ 12954 1
+ 18273 29466
= 29465 29467
+ 18407 5
+ 29469 1
+ 18407 8
= 29470 29471
all 29472
spec 23 18253 4264
spec 29473 4741 29474
spec 29468 112 29475
refl 29461
law 29477
subst 29464 29460 29421 29476 29478
+ 29435 1
+ 17 29465
= 29480 29481
+ 112 8
= 159 29483
all 29484
spec 23 5 4264
spec 29485 29428 29486
spec 29482 112 29487
subst 29459 29461 29422 29479 29488
refl 29455
law 29490
subst 29458 29454 29422 29489 29491
+ 29436 1
+ 1504 29480
= 29493 29494
spec 20976 29429 20977
spec 29495 112 29496
subst 29453 29455 29423 29492 29497
refl 29448
law 29499
subst 29452 29447 29423 29498 29500
+ 29437 1
+ 19473 29493
= 29502 29503
+ 19480 5
+ 29505 1
+ 19480 8
= 29506 29507
all 29508
spec 23 29419 4264
spec 29509 29430 29510
spec 29504 112 29511
subst 29446 29448 29424 29501 29512
refl 29442
law 29514
subst 29445 29441 29424 29513 29515
+ 29438 1
+ 5 29502
= 29517 29518
spec 23 1 4264
spec 22 29431 29520
spec 29519 112 29521
subst 29440 29442 29425 29516 29522
= 29402 12929
= 29401 1
+ 18252 446
+ 51 29526
* 13 29527
+ 5 17
+ 18245 590
+ 51 29530
* 29529 29531
= 29532 1
+ 29419 12833
+ 1 29534
+ 29535 29429
+ 19473 1504
+ 5 29537
+ 29538 29435
= 29539 1
+ 29534 29429
+ 1 29541
+ 29537 29435
+ 5 29543
= 29544 8
+ 29537 1
+ 19473 4955
= 29546 29547
spec 29509 12833 29510
spec 29548 29429 29549
refl 29542
law 29551
subst 29545 29541 29431 29550 29552
+ 29538 1
+ 5 29546
= 29554 29555
spec 22 29534 29520
spec 29556 29429 29557
subst 29540 29542 29432 29553 29558
* 1 29527
* 5 29527
+ 29560 29561
* 5 29531
* 17 29531
+ 29563 29564
= 29565 1
+ 29535 29561
+ 29538 29564
= 29568 29554
= 29564 1
* 5 29526
+ 3979 29571
* 17 29530
+ 3980 29573
= 29574 1
+ 5 29571
+ 17 29573
= 29577 25
+ 18245 1
* 17 29579
+ 18273 70
= 29580 29581
spec 19421 18252 19422
spec 29582 446 29583
refl 29576
law 29585
subst 29578 29571 29428 29584 29586
+ 1 29573
= 29574 29588
refl 29572
law 29590
subst 29589 3979 5 4277 29591
subst 29575 29576 29429 29587 29592
* 17 313
+ 3980 70
= 29594 29595
spec 19421 51 19422
spec 29596 29526 29597
subst 29570 29572 29429 29593 29598
refl 29567
law 29600
subst 29569 29561 29429 29599 29601
+ 1 29564
= 29565 29603
= 29563 1
* 1 29526
+ 52 29606
* 5 29530
+ 3979 29608
= 29609 1
+ 1 29606
+ 5 29608
= 29612 8
* 5 29579
+ 19473 59
= 29614 29615
spec 74 1 4264
spec 73 18252 29617
spec 29616 446 29618
refl 29611
law 29620
subst 29613 29606 29534 29619 29621
+ 1 29608
= 29609 29623
refl 29607
law 29625
subst 29624 52 1 15977 29626
subst 29610 29611 29535 29622 29627
* 5 313
+ 3979 59
= 29629 29630
spec 73 51 29617
spec 29631 29526 29632
subst 29605 29607 29535 29628 29633
refl 29562
law 29635
subst 29604 29560 29535 29634 29636
subst 29566 29567 29536 29602 29637
* 29529 1
+ 59 70
= 29639 29640
spec 80 1 4264
spec 79 5 29642
spec 29641 29527 29643
subst 29533 29562 29536 29638 29644
subst 29533 29536 29432 29559 29645
* 13 27721
* 29529 27752
= 29648 29639
= 27752 1
+ 29526 51
+ 29530 51
= 29652 1
+ 18252 17012
+ 18245 313
+ 51 29579
= 29655 29656
+ 18275 8
+ 18275 1
+ 5 29659
= 29658 29660
all 29661
spec 34 18252 4264
spec 29662 51 29663
spec 29657 446 29664
+ 18252 17036
+ 18245 16915
= 29667 29579
refl 29666
law 29669
subst 29668 17036 17012 17037 29670
+ 29530 1
+ 18245 1030
= 29672 29673
+ 18275 5
+ 29675 1
= 29676 29658
all 29677
spec 23 18252 4264
spec 29678 446 29679
spec 29674 51 29680
subst 29653 29666 29654 29671 29681
subst 29653 29654 29527 29665 29682
s 29526
= 1 29652
+ 29526 0
s 29686
+ 29530 0
s 29688
= 29689 193
add0 29526
law 29691
refl 29687
law 29693
subst 29690 29686 29526 29692 29694
addS 29526 0
law 29696
subst 29653 29687 29684 29695 29697
refl 29651
law 29699
subst 29685 29651 29684 29698 29700
= 27752 193
= 27751 1
+ 51 127
* 29704 446
* 17012 590
= 29706 1
+ 446 18252
spec 13321 18252 13322
+ 4653 18252
+ 4774 18245
+ 1 18245
= 29711 29712
spec 56 446 4264
refl 29710
law 29715
subst 29713 4653 446 29714 29716
= 19428 19430
spec 17332 127 17333
spec 29718 446 29719
subst 29707 29710 29708 29717 29720
subst 29707 29708 29526 29709 29721
= 27751 12826
= 638 1
+ 127 51
spec 13015 51 13016
= 1 17036
= 17036 1
s 15802
= 17041 193
add0 127
law 29731
refl 29729
law 29733
subst 29730 15802 127 29732 29734
addS 127 0
law 29736
subst 29728 29729 636 29735 29737
refl 29725
law 29739
subst 29727 29725 636 29738 29740
subst 29724 29725 29704 29726 29741
refl 27720
law 29743
subst 29723 636 29704 29742 29744
subst 29703 29705 29526 29722 29745
refl 27721
law 29747
subst 29702 27720 29526 29746 29748
subst 29650 29684 29651 29701 29749
subst 29650 29651 29527 29683 29750
refl 29647
law 29752
subst 29649 27721 29527 29751 29753
= 29401 27757
spec 20965 1 20966
refl 29397
law 29757
subst 29755 8 13 29756 29758
subst 29525 29647 29528 29754 29759
subst 29525 29528 29432 29646 29760
refl 29398
law 29762
subst 29524 29397 29432 29761 29763
subst 29427 29433 29425 29523 29764
subst 29426 29398 29425 29765 29763
+ 29422 29535
+ 12954 127
+ 18273 29768
+ 17 29769
+ 29770 29538
= 29771 1
+ 12833 29421
+ 29419 29773
+ 1 29774
+ 5 29775
+ 1504 29769
+ 19473 29777
+ 5 29778
+ 17 29779
= 29780 1
+ 5 29774
+ 1 29782
+ 17 29778
+ 5 29784
= 29785 8
= 29784 1
+ 5 29773
+ 29419 29788
+ 17 29777
+ 19473 29790
= 29791 29451
+ 17 4955
= 29793 20972
+ 5 113
= 29483 29795
all 29796
spec 34 5 4264
spec 29797 12833 29798
spec 29794 29421 29799
refl 29789
law 29801
subst 29792 29788 29423 29800 29802
+ 17 29451
+ 19473 25
= 29804 29805
spec 29797 29419 29798
spec 29806 29773 29807
subst 29787 29789 29424 29803 29808
refl 29783
law 29810
subst 29786 29782 29424 29809 29811
spec 29797 1 29798
spec 32 29774 29813
subst 29781 29783 29425 29812 29814
+ 29421 29535
+ 5 29816
+ 29769 29538
+ 17 29818
= 29819 25
= 29818 1
+ 12833 29420
+ 29419 29822
+ 1 29823
+ 18253 29824
+ 1504 29768
+ 19473 29826
+ 5 29827
+ 18273 29828
= 29829 1
+ 18253 29823
+ 1 29831
+ 18273 29827
+ 5 29833
= 29834 8
= 29833 1
+ 18253 29822
+ 29419 29837
+ 18273 29826
+ 19473 29839
= 29840 29451
+ 18273 4955
+ 18273 1
+ 1504 29843
= 29842 29844
+ 18407 1
+ 5 29846
= 29471 29847
all 29848
spec 34 18253 4264
spec 29849 12833 29850
spec 29845 29420 29851
refl 29838
law 29853
subst 29841 29837 29773 29852 29854
+ 18273 29451
+ 19473 29843
= 29856 29857
spec 29849 29419 29850
spec 29858 29822 29859
subst 29836 29838 29774 29855 29860
refl 29832
law 29862
subst 29835 29831 29774 29861 29863
+ 18273 8
+ 5 29843
= 29865 29866
spec 29849 1 29850
spec 29867 29823 29868
subst 29830 29832 29775 29864 29869
+ 29420 29535
+ 18253 29871
+ 29768 29538
+ 18273 29873
= 29874 29843
= 29873 1
+ 29419 12886
+ 1 29877
+ 4741 29878
+ 19473 12888
+ 5 29880
+ 12954 29881
= 29882 1
+ 4741 29877
+ 1 29884
+ 12954 29880
+ 5 29886
= 29887 8
= 29886 1
+ 4741 12886
+ 29419 29890
+ 12954 12888
+ 19473 29892
= 29893 29451
+ 12954 4955
+ 1504 29466
= 29895 29896
+ 13001 8
+ 5 17376
= 29898 29899
all 29900
spec 34 4741 4264
spec 29901 12833 29902
spec 29897 112 29903
refl 29891
law 29905
subst 29894 29890 29822 29904 29906
+ 12954 29451
+ 19473 29466
= 29908 29909
spec 29901 29419 29902
spec 29910 12886 29911
subst 29889 29891 29823 29907 29912
refl 29885
law 29914
subst 29888 29884 29823 29913 29915
+ 12954 8
+ 5 29466
= 29917 29918
spec 29901 1 29902
spec 29919 29877 29920
subst 29883 29885 29824 29916 29921
+ 112 29535
+ 4741 29923
+ 127 29538
+ 12954 29925
= 29926 29466
= 29925 1
+ 112 29534
+ 1 29929
+ 127 29537
+ 5 29931
= 29932 8
= 29931 1
+ 29419 12928
+ 127 1504
+ 19473 29936
= 29937 29451
refl 29935
law 29939
subst 29938 12928 12886 12932 29940
+ 127 29451
+ 19473 128
= 29942 29943
+ 446 8
+ 5 4828
= 29945 29946
all 29947
spec 34 112 4264
spec 29948 29419 29949
spec 29944 12833 29950
subst 29934 29935 29877 29941 29951
refl 29930
law 29953
subst 29933 29929 29877 29952 29954
+ 5 128
= 17402 29956
spec 29948 1 29949
spec 29957 29534 29958
subst 29928 29930 29878 29955 29959
refl 29924
law 29961
subst 29927 29923 29878 29960 29962
+ 29768 1
+ 12954 128
= 29964 29965
+ 13002 1
= 29967 29898
all 29968
spec 23 4741 4264
spec 29969 112 29970
spec 29966 29535 29971
subst 29876 29924 29879 29963 29972
subst 29876 29879 29824 29922 29973
refl 29872
law 29975
subst 29875 29871 29824 29974 29976
+ 29769 1
+ 18273 29964
= 29978 29979
spec 29473 29420 29474
spec 29980 29535 29981
subst 29821 29872 29825 29977 29982
subst 29821 29825 29775 29870 29983
refl 29817
law 29985
subst 29820 29816 29775 29984 29986
+ 29770 1
+ 17 29978
= 29988 29989
spec 29485 29421 29486
spec 29990 29535 29991
subst 29772 29817 29776 29987 29992
subst 29772 29776 29425 29815 29993
+ 29422 28289
+ 29770 29411
= 29996 29988
= 29411 1
* 29527 1
* 29531 5
= 30000 1
* 29526 1
+ 55 30002
* 29530 5
+ 244 30004
= 30005 1
+ 1 30002
+ 5 30004
= 30008 8
= 30004 1
* 18252 1
+ 30011 3140
* 18245 5
+ 30013 12596
= 30014 1
+ 29419 3140
+ 19473 12596
= 30017 29451
refl 30016
law 30019
subst 30018 3140 12833 12844 30020
= 30014 19437
= 30013 1
* 127 12833
* 446 1504
= 30025 1
* 12876 446
* 4741 1
* 5 3140
= 30028 30029
spec 85 127 12838
spec 30030 446 30031
* 12545 446
* 3138 590
= 30034 12826
spec 12968 1 12969
refl 30033
law 30037
subst 30035 12545 12876 30036 30038
= 1 30034
spec 19147 1 19148
spec 18733 446 30041
subst 30040 30033 30024 30042 30038
subst 30026 30033 30027 30039 30043
subst 30026 30027 29419 30032 30044
* 127 3140
* 446 12596
= 30047 3140
refl 30046
law 30049
subst 30048 3140 12833 12844 30050
spec 19646 1 19647
subst 30023 30046 30024 30051 30052
subst 30023 30024 29419 30045 30053
refl 30012
law 30055
subst 30022 30011 29419 30054 30056
subst 30015 30016 29534 30021 30057
* 29530 1
+ 19644 12756
= 30059 30060
* 29675 1
+ 19670 59
= 30062 30063
all 30064
spec 80 18252 4264
spec 30065 446 30066
spec 30061 1 30067
subst 30010 30012 29534 30058 30068
refl 30007
law 30070
subst 30009 30002 29534 30069 30071
+ 1 30004
= 30005 30073
refl 30003
law 30075
subst 30074 55 1 19439 30076
subst 30006 30007 29535 30072 30077
* 29531 1
+ 55 30059
= 30079 30080
spec 17332 29526 17333
spec 30081 1 30082
subst 30001 30003 29535 30078 30083
= 29411 64
subst 30085 27721 29527 29751 29414
subst 29998 29999 29535 30084 30086
refl 29995
law 30088
subst 29997 28289 29535 30087 30089
+ 1 29411
= 29417 30091
= 29408 1
= 29408 12929
= 29407 1
= 29407 70
refl 29404
law 30097
subst 30096 27721 29527 29751 30098
subst 30095 29561 29429 29599 30099
refl 29405
law 30101
subst 30094 29404 29429 30100 30102
subst 30093 29454 29422 29489 30103
+ 29405 28289
refl 30105
law 30106
subst 30092 29405 29422 30104 30107
subst 29418 29995 29767 30090 30108
subst 29418 29767 29425 29994 30109
subst 29418 29425 29398 29766 30110
subst 29410 28289 17 29416 30111
subst 29403 29405 590 29406 30112
mp 29399 29400 30113
intro 30114
mp 29396 4264 30115
intro 30116
gen 30117
mp 29391 4264 30118
intro 30119
dne 30120
mp 29388 4264 30121
intro 30122
gen 30123
mp 543 29383 30124
intro 30125
dne 30126
mp 557 29377 30127
intro 30128
intro 30129
intro 30130
gen 30131
gen 30132
gen 30133
gen 30134
gen 30135
mp 567 29370 30136
intro 30137
* 741 1439
+ 112 30139
= 30140 1
* 1 12800
* 112 112
* 17 30143
* 1 30144
+ 17 12800
+ 5 30146
+ 30145 30147
+ 30142 30148
+ 18242 30149
+ 64 30150
* 5 1439
+ 30152 112
* 30153 636
+ 30154 17
= 1 30155
= 30155 1
+ 30145 30146
+ 30142 30158
+ 18242 30159
+ 64 30160
+ 30161 5
* 5 12807
* 127 127
* 112 30164
* 5 30165
+ 112 12807
+ 30166 30167
+ 30163 30168
+ 18285 30169
+ 11595 30170
+ 30171 17
= 30172 1
+ 30160 5
+ 64 30174
+ 30170 17
+ 11595 30176
= 30177 11596
= 30176 1
+ 30159 5
+ 18242 30180
+ 30169 17
+ 18285 30182
= 30183 18314
= 30182 1
+ 30158 5
+ 30142 30186
+ 30168 17
+ 30163 30188
+ 30163 1
= 30189 30190
= 30188 1
+ 30146 5
+ 30145 30193
+ 30167 17
+ 30166 30195
+ 30166 1
= 30196 30197
= 30195 1
+ 5 12800
+ 17 30200
+ 112 25
+ 17 113
= 30202 30203
all 29957
spec 34 17 4264
spec 30205 5 30206
spec 30204 12800 30207
+ 17 18965
+ 12807 17
+ 112 30210
= 30211 113
spec 12810 5 12811
refl 30209
law 30214
subst 30212 18965 30200 30213 30215
+ 30167 1
+ 112 12808
= 30217 30218
spec 17404 12800 17405
spec 30219 5 30220
subst 30199 30209 30201 30216 30221
subst 30199 30201 30147 30208 30222
refl 30194
law 30224
subst 30198 30193 30147 30223 30225
+ 30168 1
+ 30166 30217
= 30227 30228
* 446 446
* 127 30230
* 17 30231
+ 30232 5
+ 30233 1
+ 30232 8
= 30234 30235
all 30236
spec 23 30145 4264
spec 30237 30146 30238
spec 30229 5 30239
subst 30192 30194 30148 30226 30240
refl 30187
law 30242
subst 30191 30186 30148 30241 30243
+ 30169 1
+ 30163 30227
= 30245 30246
+ 21244 1
+ 21235 8
= 30248 30249
all 30250
spec 23 30142 4264
spec 30251 30158 30252
spec 30247 5 30253
subst 30185 30187 30149 30244 30254
refl 30181
law 30256
subst 30184 30180 30149 30255 30257
+ 30170 1
+ 18285 30245
= 30259 30260
spec 18688 30159 18689
spec 30261 5 30262
subst 30179 30181 30150 30258 30263
refl 30175
law 30265
subst 30178 30174 30150 30264 30266
+ 30171 1
+ 11595 30259
= 30268 30269
spec 19898 30160 19899
spec 30270 5 30271
subst 30173 30175 30151 30267 30272
= 30155 42
= 30154 1
+ 30142 17
+ 64 30276
+ 51 112
* 30277 30278
+ 30163 112
+ 11595 30280
* 30281 29704
= 30282 1
+ 64 18242
+ 30284 30159
+ 11595 18285
+ 30286 1
+ 11595 18314
= 30287 30288
spec 19898 18242 19899
spec 30289 30159 30290
* 64 30278
* 30276 30278
+ 30292 30293
* 11595 29704
* 30280 29704
+ 30295 30296
= 30297 1
+ 30284 30293
+ 30286 30296
= 30300 30287
= 30296 1
+ 30142 30145
+ 30303 30146
+ 30163 30166
+ 30305 1
+ 30163 30197
= 30306 30307
spec 30251 30145 30252
spec 30308 30146 30309
* 30142 30278
* 17 30278
+ 30311 30312
* 30163 29704
* 112 29704
+ 30314 30315
= 30316 1
+ 30303 30312
+ 30305 30315
= 30319 30306
= 30315 1
+ 3980 12800
* 112 51
+ 30323 12807
= 30324 12809
spec 53 17 4264
refl 30322
law 30327
subst 30325 3980 17 30326 30328
* 112 313
+ 30323 335
= 30330 30331
* 127 8
+ 1448 12545
= 30333 30334
all 30335
spec 74 17 4264
spec 30336 51 30337
spec 30332 112 30338
subst 30321 30322 30146 30329 30339
refl 30318
law 30341
subst 30320 30312 30146 30340 30342
+ 1 30315
= 30316 30344
= 30314 1
* 30142 51
* 30142 112
+ 30347 30348
* 30163 51
* 30163 127
+ 30350 30351
= 30352 1
+ 30142 30348
+ 30163 30351
= 30355 30190
= 30351 1
* 12800 112
* 1 30358
* 12807 127
* 5 30360
= 30361 59
* 12807 1
* 112 12545
= 30363 30364
spec 21292 112 21293
spec 30365 112 30366
refl 30359
law 30368
subst 30362 30358 30144 30367 30369
* 30163 1
* 5 30363
= 30371 30372
spec 85 12800 12838
spec 30373 112 30374
subst 30357 30359 30145 30370 30375
refl 30354
law 30377
subst 30356 30348 30145 30376 30378
+ 1 30351
= 30352 30380
spec 53 30142 4264
refl 30349
law 30383
subst 30381 30347 30142 30382 30384
subst 30353 30354 30303 30379 30385
* 30163 313
+ 30350 30371
= 30387 30388
* 21235 8
* 21235 5
* 21235 1
+ 30391 30392
= 30390 30393
all 30394
spec 74 30142 4264
spec 30395 51 30396
spec 30389 112 30397
subst 30346 30349 30303 30386 30398
refl 30313
law 30400
subst 30345 30311 30303 30399 30401
subst 30317 30318 30304 30343 30402
* 30280 1
+ 30371 335
= 30404 30405
* 21244 1
+ 30392 59
= 30407 30408
all 30409
spec 80 30142 4264
spec 30410 17 30411
spec 30406 30278 30412
subst 30302 30313 30304 30403 30413
subst 30302 30304 30159 30310 30414
refl 30299
law 30416
subst 30301 30293 30159 30415 30417
+ 1 30296
= 30297 30419
= 30295 1
* 64 51
+ 30422 18911
* 11595 51
+ 30424 18914
= 30425 1
+ 64 18911
+ 11595 18914
= 30428 11596
refl 30427
law 30430
subst 30429 18911 18242 18957 30431
+ 1 18914
= 30425 30433
spec 53 64 4264
refl 30423
law 30436
subst 30434 30422 64 30435 30437
subst 30426 30427 30284 30432 30438
* 11595 313
+ 30424 18953
= 30440 30441
spec 19861 51 19862
spec 30442 112 30443
subst 30421 30423 30284 30439 30444
refl 30294
law 30446
subst 30420 30292 30284 30445 30447
subst 30298 30299 30285 30418 30448
* 30281 1
+ 18953 30404
= 30450 30451
spec 18970 30276 18971
spec 30452 30278 30453
subst 30283 30294 30285 30449 30454
subst 30283 30285 30161 30291 30455
* 30277 380
* 30281 636
= 30458 30450
= 636 1
+ 112 51
spec 12930 51 12931
= 1 29725
= 29725 1
s 15733
= 29729 193
add0 112
law 30467
refl 30465
law 30469
subst 30466 15733 112 30468 30470
addS 112 0
law 30472
subst 30464 30465 380 30471 30473
refl 30461
law 30475
subst 30463 30461 380 30474 30476
subst 30460 30461 30278 30462 30477
refl 30457
law 30479
subst 30459 380 30278 30478 30480
* 1 636
= 30154 30482
= 30153 1
+ 64 30142
+ 30485 17
+ 11595 30163
+ 30487 1
+ 11595 30190
= 30488 30489
spec 19898 30142 19899
spec 30490 17 30491
= 30153 13249
= 30152 1
* 1 30200
* 5 25
+ 11595 59
= 30496 30497
spec 73 5 29617
spec 30498 12800 30499
= 30152 59
= 1439 1
= 1439 42
refl 523
law 30504
subst 30503 430 12800 12879 30505
subst 30502 18965 30200 30213 30506
refl 526
law 30508
subst 30501 523 30200 30507 30509
subst 30494 30495 30485 30500 30510
refl 527
law 30512
subst 30493 526 30485 30511 30513
subst 30484 30486 30277 30492 30514
refl 528
law 30516
subst 30483 527 30277 30515 30517
subst 30275 30457 30279 30481 30518
subst 30275 30279 30161 30456 30519
refl 529
law 30521
subst 30274 528 30161 30520 30522
subst 30157 30162 30151 30273 30523
subst 30156 529 30151 30524 30522
+ 30145 30200
+ 30142 30526
+ 18242 30527
+ 64 30528
+ 17 30529
+ 17 12807
+ 30166 30531
+ 30163 30532
+ 18285 30533
+ 11595 30534
+ 112 30535
= 30536 1
+ 17 30528
+ 64 30538
+ 112 30534
+ 11595 30540
= 30541 11596
= 30540 1
+ 17 30527
+ 18242 30544
+ 112 30533
+ 18285 30546
= 30547 18314
= 30546 1
+ 17 30526
+ 30142 30550
+ 112 30532
+ 30163 30552
= 30553 30190
= 30552 1
+ 30145 30201
+ 112 30531
+ 30166 30557
= 30558 30197
refl 30556
law 30560
subst 30559 30201 30147 30208 30561
+ 112 30197
+ 30166 113
= 30563 30564
spec 30205 30145 30206
spec 30565 30200 30566
subst 30555 30556 30148 30562 30567
refl 30551
law 30569
subst 30554 30550 30148 30568 30570
+ 112 30190
+ 30163 113
= 30572 30573
spec 30205 30142 30206
spec 30574 30526 30575
subst 30549 30551 30149 30571 30576
refl 30545
law 30578
subst 30548 30544 30149 30577 30579
+ 112 18314
+ 18285 113
= 30581 30582
spec 30205 18242 30206
spec 30583 30527 30584
subst 30543 30545 30150 30580 30585
refl 30539
law 30587
subst 30542 30538 30150 30586 30588
+ 112 11596
+ 11595 113
= 30590 30591
spec 30205 64 30206
spec 30592 30528 30593
subst 30537 30539 30151 30589 30594
= 30140 113
= 30139 1
+ 1 2399
+ 51 30598
* 30599 30200
+ 5 18250
+ 51 30601
* 30602 30531
= 30603 1
+ 18242 30303
+ 64 30605
+ 30200 30606
+ 18285 30305
+ 11595 30608
+ 30531 30609
= 30610 1
+ 30145 12800
+ 30142 30612
+ 18242 30613
+ 64 30614
+ 5 30615
+ 30166 12807
+ 30163 30617
+ 18285 30618
+ 11595 30619
+ 17 30620
= 30621 1
+ 5 30614
+ 64 30623
+ 17 30619
+ 11595 30625
= 30626 11596
= 30625 1
+ 5 30613
+ 18242 30629
+ 17 30618
+ 18285 30631
= 30632 18314
= 30631 1
+ 5 30612
+ 30142 30635
+ 17 30617
+ 30163 30637
= 30638 30190
+ 17 30197
+ 30166 25
= 30640 30641
spec 29797 30145 29798
spec 30642 12800 30643
refl 30636
law 30645
subst 30639 30635 30526 30644 30646
+ 17 30190
+ 30163 25
= 30648 30649
spec 29797 30142 29798
spec 30650 30612 30651
subst 30634 30636 30527 30647 30652
refl 30630
law 30654
subst 30633 30629 30527 30653 30655
+ 17 18314
+ 18285 25
= 30657 30658
spec 29797 18242 29798
spec 30659 30613 30660
subst 30628 30630 30528 30656 30661
refl 30624
law 30663
subst 30627 30623 30528 30662 30664
+ 17 11596
+ 11595 25
= 30666 30667
spec 29797 64 29798
spec 30668 30614 30669
subst 30622 30624 30529 30665 30670
+ 12800 30606
+ 5 30672
+ 12807 30609
+ 17 30674
= 30675 25
= 30674 1
+ 12800 30605
+ 64 30678
+ 12807 30608
+ 11595 30680
= 30681 11596
= 30680 1
+ 12800 30303
+ 18242 30684
+ 12807 30305
+ 18285 30686
= 30687 18314
= 30686 1
+ 12800 30145
+ 30142 30690
+ 12807 30166
+ 30163 30692
= 30693 30190
spec 12810 30145 12811
refl 30691
law 30696
subst 30694 30690 30612 30695 30697
+ 12807 30190
+ 30163 12808
= 30699 30700
+ 18252 8
+ 18252 1
+ 5 30703
= 30702 30704
all 30705
spec 34 12800 4264
spec 30706 30142 30707
spec 30701 30145 30708
subst 30689 30691 30613 30698 30709
refl 30685
law 30711
subst 30688 30684 30613 30710 30712
+ 12807 18314
+ 18285 12808
= 30714 30715
spec 30706 18242 30707
spec 30716 30303 30717
subst 30683 30685 30614 30713 30718
refl 30679
law 30720
subst 30682 30678 30614 30719 30721
+ 12807 11596
+ 11595 12808
= 30723 30724
spec 30706 64 30707
spec 30725 30605 30726
subst 30677 30679 30615 30722 30727
refl 30673
law 30729
subst 30676 30672 30615 30728 30730
+ 30531 1
+ 17 12808
= 30732 30733
spec 29485 12800 29486
spec 30734 30606 30735
subst 30611 30673 30616 30731 30736
subst 30611 30616 30529 30671 30737
* 51 30200
* 30598 30200
+ 30739 30740
* 51 30531
* 30601 30531
+ 30742 30743
= 30744 1
+ 30200 30740
+ 30531 30743
= 30747 30732
= 30743 1
+ 18242 30145
+ 30485 30750
+ 18285 30166
+ 30487 30752
= 30753 1
+ 30142 30750
+ 64 30755
+ 30163 30752
+ 11595 30757
= 30758 11596
+ 30163 18314
+ 18285 30190
= 30760 30761
+ 21235 1
+ 5 30763
= 30249 30764
all 30765
spec 34 30142 4264
spec 30766 18242 30767
spec 30762 30145 30768
refl 30756
law 30770
subst 30759 30755 30605 30769 30771
spec 30490 30750 30491
subst 30754 30756 30606 30772 30773
* 2399 30200
+ 30495 30775
* 5 30531
* 18250 30531
+ 30777 30778
= 30779 1
+ 30485 30775
+ 30487 30778
= 30782 30488
= 30778 1
* 2399 5
* 2399 12800
+ 30785 30786
* 18250 17
* 18250 12807
+ 30788 30789
= 30790 1
+ 18242 30786
+ 18285 30789
= 30793 18314
= 30789 1
* 112 12800
* 1 30796
* 127 12807
* 5 30798
= 30799 59
= 30798 1
* 430 112
* 1438 127
= 30803 12876
refl 30802
law 30805
subst 30804 430 12800 12879 30806
= 1 30803
* 1438 1
* 127 335
= 30809 30810
spec 18734 17 18735
spec 30811 112 30812
subst 30808 30802 30796 30813 30806
subst 30801 30802 30358 30807 30814
subst 30801 30358 30144 30367 30815
refl 30797
law 30817
subst 30800 30796 30144 30816 30818
* 18250 1
* 5 12545
= 30820 30821
spec 85 112 12838
spec 30822 12800 30823
subst 30795 30797 30145 30819 30824
refl 30792
law 30826
subst 30794 30786 30145 30825 30827
+ 1 30789
= 30790 30829
= 30788 1
* 1 148
* 5 146
= 30833 59
spec 12877 5 12878
refl 30832
law 30836
subst 30834 148 2508 30835 30837
spec 30822 5 30823
subst 30831 30832 18242 30838 30839
refl 30787
law 30841
subst 30830 30785 18242 30840 30842
subst 30791 30792 30750 30828 30843
* 18250 25
+ 30788 30820
= 30845 30846
* 12798 8
* 12798 5
* 12798 1
+ 30849 30850
= 30848 30851
all 30852
spec 74 2399 4264
spec 30853 5 30854
spec 30847 12800 30855
subst 30784 30787 30750 30844 30856
refl 30781
law 30858
subst 30783 30775 30750 30857 30859
+ 1 30778
= 30779 30861
refl 30776
law 30863
subst 30862 30495 30485 30500 30864
subst 30780 30781 30751 30860 30865
* 30601 1
+ 59 30820
= 30867 30868
spec 79 2399 29642
spec 30869 30200 30870
subst 30749 30776 30751 30866 30871
subst 30749 30751 30606 30774 30872
refl 30746
law 30874
subst 30748 30740 30606 30873 30875
+ 1 30743
= 30744 30877
= 30742 1
* 51 12800
+ 244 30880
* 51 12807
+ 4683 30882
= 30883 1
+ 5 30880
+ 17 30882
= 30886 25
spec 56 12800 4264
refl 30885
law 30889
subst 30887 30880 12800 30888 30890
+ 1 30882
= 30883 30892
refl 30881
law 30894
subst 30893 244 5 19055 30895
subst 30884 30885 30200 30891 30896
* 51 25
+ 4683 55
= 30898 30899
spec 18888 5 18889
spec 30900 12800 30901
subst 30879 30881 30200 30897 30902
refl 30741
law 30904
subst 30878 30739 30200 30903 30905
subst 30745 30746 30607 30876 30906
* 30602 1
+ 55 30867
= 30908 30909
spec 17332 30598 17333
spec 30910 30200 30911
subst 30604 30741 30607 30907 30912
subst 30604 30607 30529 30738 30913
* 30599 523
* 30602 1439
= 30916 30908
refl 30915
law 30918
subst 30917 523 30200 30507 30919
* 1 1439
= 30139 30921
= 741 1
+ 30598 51
+ 30601 51
= 30925 1
+ 51 2399
+ 1 30927
+ 5 313
= 30929 16944
spec 34 1 4264
spec 33 51 30931
spec 30930 2399 30932
+ 2399 51
+ 1 30934
+ 18250 51
+ 5 30936
= 30937 8
+ 18250 1
+ 1 18250
= 30939 30940
spec 15 2399 4264
spec 30941 51 30942
refl 30935
law 30944
subst 30938 30934 30927 30943 30945
+ 30601 1
+ 5 30939
= 30947 30948
spec 22 2399 29520
spec 30949 51 30950
subst 30926 30935 30928 30946 30951
subst 30926 30928 30599 30933 30952
s 30598
= 1 30925
+ 30598 0
s 30956
+ 30601 0
s 30958
= 30959 193
add0 30598
law 30961
refl 30957
law 30963
subst 30960 30956 30598 30962 30964
addS 30598 0
law 30966
subst 30926 30957 30954 30965 30967
refl 30924
law 30969
subst 30955 30924 30954 30968 30970
= 741 193
= 643 1
* 30278 1
* 29704 5
= 30975 1
+ 55 335
+ 244 1448
= 30978 1
+ 1 335
+ 5 1448
= 30981 8
spec 12877 1 12878
refl 30980
law 30984
subst 30982 335 2399 30983 30985
+ 1 1448
= 30978 30987
refl 30977
law 30989
subst 30988 55 1 19439 30990
subst 30979 30980 30598 30986 30991
* 29704 1
+ 55 12545
= 30993 30994
spec 17332 112 17333
spec 30995 1 30996
subst 30976 30977 30598 30992 30997
= 643 64
refl 385
law 31000
subst 30999 380 30278 30478 31001
subst 30973 30974 30598 30998 31002
refl 522
law 31004
subst 30972 385 30598 31003 31005
subst 30923 30954 30924 30971 31006
subst 30923 30924 30599 30953 31007
refl 524
law 31009
subst 30922 522 30599 31008 31010
subst 30597 30915 30600 30920 31011
subst 30597 30600 30529 30914 31012
refl 525
law 31014
subst 30596 524 30529 31013 31015
subst 30141 30530 30151 30595 31016
subst 30141 30151 529 30525 31017
gen 31018
gen 31019
gen 31020
gen 31021
mp 534 30138 31022
intro 31023
imp 501 28973
all 31025
imp 31026 89
all 31027
imp 31028 89
imp 204 31029
all 31030
spec 31030 1 4264
spec 92 1 4264
mp 92 31032 31033
intro 31034
imp 384 28973
all 31036
imp 31037 89
all 31038
imp 31039 89
imp 234 31040
imp 31030 31041
all 31042
imp 1550 512
all 31044
imp 31045 89
all 31046
imp 31047 89
imp 97 31048
ind 31030
s 24925
* 31051 1
* 264 0
s 31053
= 31052 31054
imp 31055 89
all 31056
imp 31057 89
imp 1550 31058
all 31059
spec 31046 0 4264
spec 181 1 4264
imp 97 186
imp 262 31063
spec 24370 0 24371
spec 31064 1 31065
mp 1550 31066 4264
mp 97 31067 13740
mp 180 31062 31068
intro 31069
dne 31070
intro 31071
gen 31072
mp 31060 31061 31073
intro 31074
intro 31075
mp 31049 31050 31076
spec 28248 5 28249
mp 102 31078 28251
mp 234 31079 4264
mp 204 4264 31080
* 27752 17
s 31082
= 28983 31083
imp 31084 89
all 31085
imp 31086 89
imp 15517 31087
all 31088
imp 31089 89
all 31090
imp 31091 89
* 462 5
= 31093 29170
imp 31094 89
all 31095
imp 31096 89
imp 31097 89
all 31098
* 592 5
= 31100 29181
imp 31101 89
all 31102
imp 31103 89
imp 31104 89
all 31105
imp 31106 89
imp 1472 31107
imp 15312 31108
imp 27750 31109
imp 1600 31110
imp 24916 27796
imp 326 31112
all 31113
* 760 5
s 29206
= 31115 31116
imp 31117 89
all 31118
imp 31119 89
imp 31120 89
all 31121
imp 31122 89
imp 234 31123
imp 13865 31124
imp 31114 31125
imp 3254 31126
all 31127
= 59 765
imp 31129 89
all 31130
imp 31131 89
imp 445 31132
imp 326 31133
all 31134
* 793 5
* 27060 1
s 31137
= 31136 31138
imp 31139 89
all 31140
imp 31141 89
imp 31142 89
all 31143
imp 31144 89
imp 234 31145
imp 457 31146
imp 31135 31147
imp 11811 31148
all 31149
all 31150
spec 478 112 4264
spec 31151 17 31152
spec 31128 17 31153
spec 31111 5 31154
mp 441 31155 4264
mp 453 31156 4264
spec 92 17 4264
mp 15256 31157 31158
mp 815 31159 4264
* 29310 17
s 31161
= 29338 31162
imp 31163 89
all 31164
imp 31165 89
imp 1854 31166
all 31167
imp 31168 89
all 31169
imp 31170 89
= 7 848
imp 31172 89
all 31173
imp 31174 89
* 28001 1
* 28032 17
s 31177
= 31176 31178
imp 31179 89
all 31180
imp 31181 89
imp 31175 31182
all 31183
imp 31184 89
all 31185
imp 31186 89
* 127 31162
+ 31188 17
* 29310 31189
s 31190
= 29338 31191
imp 31192 89
all 31193
imp 31194 89
imp 1854 31195
all 31196
* 17 29170
+ 31198 1
spec 31185 31199 4264
* 793 1
= 31201 5
imp 31202 89
all 31203
imp 31204 89
s 29411
* 29032 31206
* 112 31206
+ 31208 5
* 27752 31209
s 31210
= 1 31191
* 29310 1
s 31213
* 127 31214
+ 31215 1
* 29310 31216
s 31217
* 29312 31214
= 31218 31219
* 28032 1
s 31221
* 5 31222
+ 31223 1
* 28032 31224
s 31225
* 28032 5
s 31227
* 31228 31222
= 31226 31229
all 31230
spec 489 27752 4264
spec 31231 112 31232
spec 31220 5 31233
refl 31211
law 31235
subst 31212 31211 31207 31234 31236
imp 14132 89
* 29312 31162
= 29338 31239
imp 31240 89
all 31241
imp 31242 89
* 28032 446
s 31244
= 31201 31245
imp 31246 89
all 31247
imp 31248 89
* 31245 5
= 31201 31250
imp 31251 89
all 31252
imp 31253 89
imp 31249 31254
= 29262 17
imp 31256 89
all 31257
imp 31258 89
= 29262 69
imp 31260 89
all 31261
imp 31262 89
imp 31259 31263
all 31264
* 193 590
s 31266
spec 346 31267 4264
spec 31265 29032 31268
spec 31255 31206 31269
= 31176 31245
imp 31271 89
all 31272
imp 31273 89
imp 1604 31274
spec 31275 1 4264
spec 210 1 4264
spec 209 127 31277
spec 349 1 4264
spec 348 127 31279
mp 1854 31280 4264
mp 14717 31278 31281
mp 31238 31282 4264
mp 1447 31276 31283
mp 29342 31270 31284
mp 31243 4264 31285
intro 31286
* 28032 112
s 31288
* 31245 31289
= 31176 31290
imp 31291 89
all 31292
imp 31293 89
subst 2593 1 127 4264 4271
* 848 765
s 31296
* 31297 1
= 31298 5
imp 31299 89
all 31300
imp 31301 89
* 31206 29032
= 1 31239
* 29312 1
* 1 29312
= 31305 31306
spec 66 29032 4264
spec 31307 31206 31308
refl 31207
law 31310
subst 31304 31207 31303 31309 31311
* 27030 1
= 31313 31162
imp 31314 89
all 31315
imp 31316 89
= 31298 31289
imp 31318 89
all 31319
imp 31320 89
* 31289 5
= 31298 31322
imp 31323 89
all 31324
imp 31325 89
imp 31321 31326
* 1022 798
s 31328
* 31329 1
= 31330 17
imp 31331 89
all 31332
imp 31333 89
= 31330 69
imp 31335 89
all 31336
imp 31337 89
imp 31334 31338
all 31339
spec 346 27001 4264
spec 31340 31206 31341
spec 31327 29032 31342
* 27001 17
= 31344 31206
spec 31315 17 4264
mp 31345 31346 4264
intro 31347
mp 31317 31343 31348
subst 31302 31303 31207 31312 31349
subst 31294 127 1 31295 31350
mp 31243 4264 31351
intro 31352
mp 31238 31287 31353
intro 31354
dne 31355
subst 31205 31207 31211 31237 31356
intro 31357
gen 31358
mp 31197 31200 31359
intro 31360
mp 31187 4264 31361
intro 31362
gen 31363
mp 31096 4264 31364
intro 31365
dne 31366
mp 31171 4264 31367
intro 31368
gen 31369
mp 31099 31160 31370
intro 31371
dne 31372
mp 31092 4264 31373
intro 31374
gen 31375
mp 31028 31081 31376
intro 31377
dne 31378
intro 31379
intro 31380
gen 31381
mp 31043 31077 31382
mp 31031 31035 31383
intro 31384
intro 31385
gen 31386
gen 31387
mp 521 31024 31388
intro 31389
s 148
* 17 31391
+ 31392 5
* 112 31393
s 31394
= 31395 1
* 17 17
* 5 31397
* 1 31398
+ 12817 11595
+ 31399 31400
+ 51 31401
s 430
* 31403 31391
= 1 31404
= 31404 1
+ 51 11595
+ 51 12817
* 31407 31408
+ 51 12800
+ 51 2508
* 31410 31411
= 31412 1
+ 31399 11595
+ 31408 31414
* 5 30144
+ 31416 12800
+ 31411 31417
= 31418 1
+ 12817 31414
+ 51 31420
+ 2508 31417
+ 51 31422
= 31423 313
+ 31416 1
+ 2508 31425
+ 31416 12187
= 31426 31427
+ 12949 8
+ 5 21329
= 31429 31430
all 31431
spec 34 12817 4264
spec 31432 31399 31433
spec 31428 11595 31434
refl 31421
law 31436
subst 31424 31420 31401 31435 31437
+ 31411 1
+ 51 12187
= 31439 31440
spec 16946 12817 16947
spec 31441 31414 31442
subst 31419 31421 31402 31438 31443
* 51 31408
* 11595 31408
+ 31445 31446
* 51 31411
* 12800 31411
+ 31448 31449
= 31450 1
+ 31408 31446
+ 31411 31449
= 31453 31439
= 31449 1
+ 11595 31399
+ 12800 1
+ 1 12800
= 31457 31458
spec 15 11595 4264
spec 31459 31399 31460
* 11595 12817
+ 30424 31462
* 12800 51
* 12800 2508
+ 31464 31465
= 31466 1
+ 11595 31462
+ 12800 31465
= 31469 31457
= 31465 1
* 1 31397
* 5 31472
* 5 30143
* 17 31474
= 31475 1
* 64 31397
spec 18955 31397 18956
* 59 31397
* 69 30143
* 1 30143
= 31480 31481
refl 31479
law 31483
subst 31482 59 64 18999 31484
= 1 31480
spec 84 31397 19004
subst 31486 31479 31473 31487 31484
subst 31476 31479 31477 31485 31488
subst 31476 31477 31399 31478 31489
* 17 12817
* 5 31491
* 112 2508
* 17 31493
= 31494 70
= 31493 1
* 12817 17
* 2508 1
* 5 335
= 31498 31499
spec 85 17 12838
spec 31500 17 31501
* 70 17
* 148 112
= 31504 2399
refl 31503
law 31506
subst 31505 70 12817 12866 31507
= 1 31504
spec 21292 1 21293
spec 12988 17 31510
subst 31509 31503 31491 31511 31507
subst 31496 31503 31497 31508 31512
subst 31496 31497 31472 31502 31513
refl 31492
law 31515
subst 31495 31491 31472 31514 31516
spec 25173 12817 25174
subst 31471 31492 31473 31517 31518
subst 31471 31473 31399 31490 31519
refl 31468
law 31521
subst 31470 31462 31399 31520 31522
+ 1 31465
= 31466 31524
spec 53 11595 4264
refl 31463
law 31527
subst 31525 30424 11595 31526 31528
subst 31467 31468 31456 31523 31529
* 12800 313
+ 31464 18967
= 31531 31532
* 12807 8
* 12807 5
+ 31535 30363
= 31534 31536
all 31537
spec 74 11595 4264
spec 31538 51 31539
spec 31533 12817 31540
subst 31455 31463 31456 31530 31541
subst 31455 31456 31414 31461 31542
refl 31452
law 31544
subst 31454 31446 31414 31543 31545
+ 1 31449
= 31450 31547
= 31448 1
* 51 51
* 51 12817
+ 31550 31551
* 51 2508
+ 31550 31553
= 31554 1
+ 51 31551
+ 51 31553
= 31557 313
spec 56 12817 4264
refl 31556
law 31560
subst 31558 31551 12817 31559 31561
+ 1 31553
= 31554 31563
spec 56 51 4264
refl 31552
law 31566
subst 31564 31550 51 31565 31567
subst 31555 31556 31408 31562 31568
* 51 313
+ 31550 55
= 31570 31571
spec 18888 51 18889
spec 31572 12817 31573
subst 31549 31552 31408 31569 31574
refl 31447
law 31576
subst 31548 31445 31408 31575 31577
subst 31451 31452 31415 31546 31578
* 31410 1
+ 55 18967
= 31580 31581
spec 17332 11595 17333
spec 31582 31408 31583
subst 31413 31447 31415 31579 31584
subst 31413 31415 31402 31444 31585
* 31407 480
* 31410 31391
= 31588 31580
= 31391 1
+ 12817 51
+ 1 2508
= 12187 31592
spec 15 12817 4264
spec 31593 51 31594
s 12817
+ 2508 51
= 1 31597
= 31597 1
+ 12817 0
s 31600
+ 2508 0
s 31602
= 31603 193
add0 12817
law 31605
refl 31601
law 31607
subst 31604 31600 12817 31606 31608
addS 12817 0
law 31610
subst 31599 31601 31596 31609 31611
refl 31591
law 31613
subst 31598 31591 31596 31612 31614
= 31391 193
refl 480
law 31617
subst 31616 70 12817 12866 31618
subst 31590 31596 31591 31615 31619
subst 31590 31591 31408 31595 31620
refl 31587
law 31622
subst 31589 480 31408 31621 31623
* 1 31391
= 31404 31625
= 31403 1
+ 11595 51
spec 31459 51 31460
s 11595
+ 12800 51
= 1 31631
= 31631 1
+ 11595 0
s 31634
+ 12800 0
s 31636
= 31637 193
add0 11595
law 31639
refl 31635
law 31641
subst 31638 31634 11595 31640 31642
addS 11595 0
law 31644
subst 31633 31635 31630 31643 31645
refl 31628
law 31647
subst 31632 31628 31630 31646 31648
= 31403 193
refl 485
law 31651
subst 31650 69 11595 13057 31652
subst 31627 31630 31628 31649 31653
subst 31627 31628 31407 31629 31654
refl 486
law 31656
subst 31626 485 31407 31655 31657
subst 31406 31587 31409 31624 31658
subst 31406 31409 31402 31586 31659
subst 31405 486 31402 31660 31657
+ 31401 51
+ 2508 12800
+ 31416 31663
+ 31664 51
= 31665 1
+ 51 31400
+ 31399 31667
+ 31416 313
+ 51 31425
= 31669 31670
* 17 30165
+ 31672 8
+ 31672 1
+ 5 31674
= 31673 31675
all 31676
spec 34 31399 4264
spec 31677 51 31678
spec 31671 31400 31679
+ 31400 51
+ 31399 31681
+ 31663 51
+ 31416 31683
= 31684 31425
= 31683 1
+ 12817 31407
+ 2508 313
= 31688 31440
spec 31432 51 31433
spec 31689 11595 31690
+ 12817 31628
+ 2508 31631
= 31693 12187
refl 31692
law 31695
subst 31694 31628 31407 31629 31696
+ 31663 1
+ 2508 31457
= 31698 31699
+ 12949 5
+ 31701 1
= 31702 31429
all 31703
spec 23 12817 4264
spec 31704 11595 31705
spec 31700 51 31706
subst 31686 31692 31687 31697 31707
subst 31686 31687 31667 31691 31708
refl 31682
law 31710
subst 31685 31681 31667 31709 31711
+ 31664 1
+ 31416 31698
= 31713 31714
+ 31672 5
+ 31716 1
= 31717 31673
all 31718
spec 23 31399 4264
spec 31719 31400 31720
spec 31715 51 31721
subst 31666 31682 31668 31712 31722
subst 31666 31668 31402 31680 31723
s 31401
= 1 31665
+ 31401 0
s 31727
+ 31664 0
s 31729
= 31730 193
add0 31401
law 31732
refl 31728
law 31734
subst 31731 31727 31401 31733 31735
addS 31401 0
law 31737
subst 31666 31728 31725 31736 31738
refl 31662
law 31740
subst 31726 31662 31725 31739 31741
= 31395 193
= 31394 1
* 1 11595
+ 31745 5
+ 1 31746
* 17 31747
* 5 12800
+ 31749 17
+ 5 31750
* 112 31751
= 31752 1
* 17 31746
+ 70 31754
* 112 31750
+ 148 31756
= 31757 1
+ 12817 31754
+ 2508 31756
= 31760 12187
= 31756 1
* 17 31745
+ 31763 69
* 112 31749
+ 31765 430
= 31766 1
+ 31399 69
+ 31416 430
= 31769 31425
refl 31768
law 31771
subst 31770 69 11595 13057 31772
+ 1 430
= 31766 31774
= 31765 1
* 17 11595
* 1 31777
* 5 30796
= 31779 59
= 30796 1
* 11595 17
spec 25173 17 25174
* 69 17
= 30802 2399
refl 31784
law 31786
subst 31785 69 11595 13057 31787
= 1 30802
* 430 1
* 112 70
= 31790 31791
spec 21292 5 21293
spec 31792 17 31793
subst 31789 31784 31777 31794 31787
subst 31781 31784 31782 31788 31795
subst 31781 31782 31398 31783 31796
refl 31778
law 31798
subst 31780 31777 31398 31797 31799
* 12817 11595
spec 31500 11595 31501
* 70 11595
* 148 12800
= 31804 30142
refl 31803
law 31806
subst 31805 70 12817 12866 31807
= 1 31804
spec 12988 11595 31510
subst 31809 31803 31763 31810 31807
subst 31776 31803 31801 31808 31811
subst 31776 31801 31778 31802 31812
subst 31776 31778 31399 31800 31813
refl 31764
law 31815
subst 31775 31763 31399 31814 31816
subst 31767 31768 31414 31773 31817
+ 31749 1
* 112 31819
+ 31765 335
= 31820 31821
spec 30336 31745 30337
spec 31822 5 31823
subst 31762 31764 31414 31818 31824
refl 31759
law 31826
subst 31761 31754 31414 31825 31827
+ 1 31756
= 31757 31829
refl 31755
law 31831
subst 31830 70 12817 12866 31832
subst 31758 31759 31420 31828 31833
spec 30336 1 30337
spec 19420 31746 31835
subst 31753 31755 31420 31834 31836
subst 31753 31420 31401 31435 31837
= 31394 335
= 31393 1
+ 31746 1
+ 31750 5
= 31842 1
+ 31745 13
+ 31749 8
+ 5 31819
= 31845 31846
* 17 12807
+ 31848 8
+ 31848 1
+ 5 31850
= 31849 31851
all 31852
spec 34 31745 4264
spec 31853 1 31854
spec 31847 5 31855
+ 31745 8
+ 31749 18
= 31858 31819
refl 31857
law 31860
subst 31859 8 13 29756 31861
+ 31750 1
+ 31749 25
= 31863 31864
+ 31848 5
+ 31866 1
= 31867 31849
all 31868
spec 23 31745 4264
spec 31869 5 31870
spec 31865 1 31871
subst 31843 31857 31844 31862 31872
subst 31843 31844 31747 31856 31873
= 31393 13
= 31392 1
* 5 31408
* 17 31411
= 31878 1
+ 5 31745
spec 20965 31745 20966
* 5 12817
+ 3979 31882
* 17 2508
+ 3980 31884
= 31885 1
+ 5 31882
+ 17 31884
= 31888 25
= 31884 1
* 64 17
spec 18955 17 18956
* 59 17
* 69 112
= 31894 2399
refl 31893
law 31896
subst 31895 59 64 18999 31897
= 1 31894
spec 84 17 19004
subst 31899 31893 31882 31900 31897
subst 31890 31893 31891 31898 31901
subst 31890 31891 31745 31892 31902
refl 31887
law 31904
subst 31889 31882 31745 31903 31905
+ 1 31884
= 31885 31907
refl 31883
law 31909
subst 31908 3979 5 4277 31910
subst 31886 31887 31880 31906 31911
spec 29596 12817 29597
subst 31879 31883 31880 31912 31913
subst 31879 31880 31746 31881 31914
= 31392 70
refl 481
law 31917
subst 31916 480 31408 31621 31918
subst 31876 31877 31746 31915 31919
refl 482
law 31921
subst 31875 481 31746 31920 31922
subst 31840 31841 31747 31874 31923
refl 483
law 31925
subst 31839 482 31747 31924 31926
subst 31744 31748 31401 31838 31927
refl 484
law 31929
subst 31743 483 31401 31928 31930
subst 31396 31725 31662 31742 31931
subst 31396 31662 31402 31724 31932
subst 31396 31402 486 31661 31933
gen 31934
gen 31935
gen 31936
mp 490 31390 31937
intro 31938
* 22171 5
* 27001 1
s 31941
= 31940 31942
imp 31943 89
all 31944
imp 31945 89
imp 31946 89
all 31947
imp 31948 89
= 58 446
imp 31950 89
all 31951
spec 27749 193 4264
spec 317 1 4264
mp 317 31953 31954
imp 710 186
imp 12540 31956
spec 24370 17 24371
spec 31957 112 31958
+ 193 5
= 31960 17
spec 499 5 4264
+ 6 17
= 31963 1
+ 51 13
+ 168 5
= 1 31966
= 31966 1
+ 51 17
+ 31969 5
= 31970 1
+ 51 18
= 31972 313
refl 16944
law 31974
subst 31973 8 13 29756 31975
+ 31969 1
+ 51 25
= 31977 31978
spec 16946 5 16947
spec 31979 1 31980
subst 31971 16944 31965 31976 31981
= 31966 13
= 168 1
= 1 20962
= 20962 1
s 15725
= 31987 193
refl 21157
law 31989
subst 31988 15723 5 15970 31990
addS 5 0
law 31992
subst 31986 21157 6 31991 31993
refl 20960
law 31995
subst 31985 20960 6 31994 31996
subst 31984 20960 16942 20967 31997
refl 7
law 31999
subst 31983 6 16942 31998 32000
subst 31968 16943 31965 31982 32001
subst 31967 7 31965 32002 32000
+ 313 5
spec 16946 1 16947
spec 16945 5 32005
= 31963 42
refl 31960
law 32008
subst 32007 193 313 21170 32009
subst 31964 32004 31965 32006 32010
subst 31964 31965 7 32003 32011
subst 31964 7 17 4264 32012
mp 31961 31962 32013
intro 32014
mp 501 31959 32015
mp 1311 32016 4264
mp 1472 31955 32017
* 27891 5
s 31313
= 32019 32020
imp 32021 89
all 32022
imp 32023 89
imp 32024 89
all 32025
imp 32026 89
* 22171 1
* 22170 22170
* 22170 32029
s 32030
= 32028 32031
imp 32032 89
all 32033
= 313 22170
imp 32035 89
all 32036
imp 32037 89
spec 428 458 4264
spec 26293 446 26294
mp 24866 32040 26296
mp 3254 32041 4264
mp 32038 32039 32042
* 638 765
s 32044
* 32045 5
s 31298
= 32046 32047
imp 32048 89
all 32049
imp 32050 89
imp 32051 89
all 32052
imp 32053 89
* 636 17
* 636 27890
* 32055 32056
+ 32057 5
* 27891 32058
= 32059 32020
imp 32060 89
all 32061
imp 32062 89
* 380 22170
* 23634 32064
+ 32065 1
spec 32052 32066 4264
* 22171 32066
* 27001 32065
s 32069
= 32068 32070
spec 32061 32065 4264
= 32059 1
* 22171 32065
+ 32074 32028
* 27891 32057
+ 32076 32019
= 32077 1
+ 32074 32031
* 27890 27890
* 27890 32080
s 32081
+ 32076 32082
= 32083 1
* 591 32065
s 32085
+ 32074 32086
* 24324 32057
s 32088
+ 32076 32089
= 32090 1
+ 22171 591
* 32092 32065
s 32093
+ 27891 24324
* 32095 32057
s 32096
* 1 32057
s 32098
= 32097 32099
= 1 27030
= 27030 1
+ 380 168
* 32103 590
s 32104
+ 636 380
* 32106 597
s 32107
= 32108 1
+ 22170 591
s 32110
= 1 32095
+ 27891 1
+ 27890 1
s 32114
= 32113 32115
spec 11 22170 4264
spec 32116 591 32117
refl 32092
law 32119
subst 32112 32092 32111 32118 32120
= 32108 193
* 32106 1
+ 646 385
= 32123 32124
+ 638 5
* 32126 1
+ 16111 59
= 32127 32128
all 32129
spec 80 380 4264
spec 32130 168 32131
spec 32125 590 32132
refl 32105
law 32134
subst 32122 32104 32110 32133 32135
subst 32109 32111 32092 32121 32136
s 13177
= 27030 32138
s 2732
= 1 32106
addS 380 17
law 32142
refl 32103
law 32144
subst 32141 32103 32140 32143 32145
= 638 193
+ 636 112
= 1 32148
refl 2732
law 32150
subst 32149 2732 127 4264 32151
refl 636
law 32153
subst 32147 127 2732 32152 32154
subst 29724 32140 32103 32146 32155
refl 27001
law 32157
subst 32139 636 32103 32156 32158
subst 32102 32105 32092 32137 32159
subst 32101 27001 32092 32160 32158
refl 32094
law 32162
subst 32100 32092 27001 32161 32163
+ 32074 32085
s 32165
+ 32076 32088
s 32167
= 32168 193
= 1 32096
* 32095 1
* 27891 1
* 24324 1
+ 32172 32173
= 32171 32174
+ 32045 5
* 32176 1
* 32045 1
+ 32178 59
= 32177 32179
all 32180
spec 80 22171 4264
spec 32181 591 32182
spec 32175 32065 32183
refl 32093
law 32185
subst 32170 32093 32165 32184 32186
refl 32166
law 32188
subst 32169 32165 32093 32187 32189
addS 32074 32085
law 32191
subst 32091 32166 32094 32190 32192
subst 32091 32094 32070 32164 32193
+ 32076 193
= 32083 32195
= 1 32088
= 32088 1
* 168 23634
* 590 32064
* 32199 32200
* 597 32056
* 1 32202
= 32203 32081
* 380 32055
= 1 32205
= 32205 1
* 380 278
* 636 26697
= 32209 646
refl 32208
law 32211
subst 32210 278 590 4264 32212
+ 31749 2508
+ 11595 32214
+ 5 32215
= 1 32209
= 32209 1
+ 5 11595
* 30278 32219
* 29704 30146
= 32221 1
+ 32219 32214
+ 30146 1
+ 17 31457
= 32224 32225
spec 29485 11595 29486
spec 32226 32214 32227
* 51 32219
* 112 32219
+ 32229 32230
* 51 30146
* 127 30146
+ 32232 32233
= 32234 1
+ 32219 32230
+ 30146 32233
= 32237 32224
= 32233 1
+ 2508 31749
= 21329 21265
spec 15 2508 4264
spec 32241 31749 32242
* 112 11595
+ 148 32244
* 127 12800
+ 146 32246
= 32247 1
+ 2508 32244
+ 12949 32246
= 32250 21329
= 32246 1
* 5 430
* 17 1438
= 32254 70
refl 32253
law 32256
subst 32255 430 12800 12879 32257
* 2508 17
* 12949 1
* 17 12545
= 32260 32261
spec 12989 112 12990
spec 32262 17 32263
* 148 17
* 146 112
= 32266 2399
refl 32265
law 32268
subst 32267 148 2508 30835 32269
= 1 32266
* 146 1
* 127 70
= 32272 32273
spec 18734 5 18735
spec 32274 17 32275
subst 32271 32265 32244 32276 32269
subst 32252 32265 32259 32270 32277
subst 32252 32259 32253 32264 32278
subst 32252 32253 31749 32258 32279
refl 32249
law 32281
subst 32251 32244 31749 32280 32282
+ 1 32246
= 32247 32284
refl 32245
law 32286
subst 32285 148 2508 30835 32287
subst 32248 32249 32240 32283 32288
* 127 25
+ 146 12545
= 32290 32291
* 446 8
+ 3138 3140
= 32293 32294
all 32295
spec 74 112 4264
spec 32296 5 32297
spec 32292 11595 32298
subst 32239 32245 32240 32289 32299
subst 32239 32240 32214 32243 32300
refl 32236
law 32302
subst 32238 32230 32214 32301 32303
+ 1 32233
= 32234 32305
= 32232 1
* 51 11595
+ 244 32308
+ 4683 30880
= 32310 1
+ 5 32308
+ 17 30880
= 32313 25
spec 56 11595 4264
refl 32312
law 32316
subst 32314 32308 11595 32315 32317
+ 1 30880
= 32310 32319
refl 32309
law 32321
subst 32320 244 5 19055 32322
subst 32311 32312 32219 32318 32323
spec 30900 11595 30901
subst 32307 32309 32219 32324 32325
refl 32231
law 32327
subst 32306 32229 32219 32326 32328
subst 32235 32236 32223 32304 32329
spec 30995 32219 30996
subst 32222 32231 32223 32330 32331
subst 32222 32223 32216 32228 32332
* 30278 278
* 29704 26697
= 32335 30993
= 26697 1
* 31969 5
* 30278 17
= 32339 1
+ 244 69
+ 4683 430
= 32342 1
+ 5 69
+ 17 430
= 32345 25
refl 32344
law 32347
subst 32346 69 11595 13057 32348
= 32342 31774
refl 32341
law 32351
subst 32350 244 5 19055 32352
subst 32343 32344 32219 32349 32353
= 30974 30977
spec 17332 17 17333
spec 32355 5 32356
subst 32340 32341 32219 32354 32357
= 26697 12817
= 380 1
spec 13250 51 13251
= 1 30461
= 30461 1
= 30465 193
add0 17
law 32365
refl 31987
law 32367
subst 32364 15725 17 32366 32368
addS 17 0
law 32370
subst 32363 31987 168 32369 32371
refl 20962
law 32373
subst 32362 20962 168 32372 32374
subst 32360 20962 31969 32361 32375
refl 278
law 32377
subst 32359 168 31969 32376 32378
subst 32337 32338 32219 32358 32379
refl 32334
law 32381
subst 32336 278 32219 32380 32382
* 1 26697
= 32209 32384
subst 32385 380 30278 30478 32212
subst 32218 32334 32220 32383 32386
subst 32218 32220 32216 32333 32387
subst 32217 32208 32216 32388 32212
+ 5 2508
* 31969 32390
+ 17 12949
* 30278 32392
= 32393 1
+ 11595 31749
+ 32390 32395
+ 12800 31848
+ 32392 32397
= 32398 1
+ 2508 32395
+ 5 32400
+ 12949 32397
+ 17 32402
= 32403 25
= 32402 1
+ 11595 32240
+ 12949 31848
+ 12800 32407
= 32408 31457
refl 32406
law 32410
subst 32409 32240 32214 32243 32411
+ 12949 31457
+ 12800 21329
= 32413 32414
+ 2442 8
+ 5 13028
= 32416 32417
all 32418
spec 34 2508 4264
spec 32419 11595 32420
spec 32415 31749 32421
subst 32405 32406 32215 32412 32422
refl 32401
law 32424
subst 32404 32400 32215 32423 32425
+ 32392 1
+ 17 21329
= 32427 32428
spec 29485 2508 29486
spec 32429 32395 32430
subst 32399 32401 32216 32426 32431
* 51 32390
* 17 32390
+ 32433 32434
* 51 32392
* 112 32392
+ 32436 32437
= 32438 1
+ 32390 32434
+ 32392 32437
= 32441 32427
= 32437 1
+ 69 31884
* 112 12949
+ 430 32445
= 32446 1
+ 11595 31884
+ 12800 32445
= 32449 31457
= 32445 1
* 11595 112
spec 25173 112 25174
* 430 127
= 32454 12876
refl 31894
law 32456
subst 32455 69 11595 13057 32457
= 1 32454
spec 31792 112 31793
subst 32459 31894 31884 32460 32457
subst 32451 31894 32452 32458 32461
subst 32451 32452 31749 32453 32462
refl 32448
law 32464
subst 32450 31884 31749 32463 32465
+ 1 32445
= 32446 32467
refl 32444
law 32469
subst 32468 69 11595 13057 32470
subst 32447 32448 32395 32466 32471
* 112 25
+ 430 335
= 32473 32474
spec 30336 5 30337
spec 32475 2508 32476
subst 32443 32444 32395 32472 32477
refl 32440
law 32479
subst 32442 32434 32395 32478 32480
+ 1 32437
= 32438 32482
= 32436 1
+ 244 31553
* 51 12949
+ 4683 32486
= 32487 1
+ 5 31553
+ 17 32486
= 32490 25
spec 56 2508 4264
refl 32489
law 32493
subst 32491 31553 2508 32492 32494
+ 1 32486
= 32487 32496
refl 32485
law 32498
subst 32497 244 5 19055 32499
subst 32488 32489 32390 32495 32500
spec 30900 2508 30901
subst 32484 32485 32390 32501 32502
refl 32435
law 32504
subst 32483 32433 32390 32503 32505
subst 32439 32440 32396 32481 32506
spec 32355 32390 32356
subst 32394 32435 32396 32507 32508
subst 32394 32396 32216 32432 32509
* 31969 23634
* 30278 32055
= 32512 30974
= 32055 1
* 30278 5
* 29704 17
= 32516 1
+ 244 148
+ 4683 146
= 32519 1
+ 5 148
+ 17 146
= 32522 25
refl 32521
law 32524
subst 32523 148 2508 30835 32525
+ 1 146
= 32519 32527
refl 32518
law 32529
subst 32528 244 5 19055 32530
subst 32520 32521 32390 32526 32531
spec 30995 5 30996
subst 32517 32518 32390 32532 32533
= 32055 12817
refl 23634
law 32536
subst 32535 380 30278 30478 32537
subst 32514 32515 32390 32534 32538
refl 32511
law 32540
subst 32513 23634 32390 32539 32541
* 1 32055
= 32205 32543
refl 32199
law 32545
subst 32544 168 31969 32376 32546
subst 32207 32511 32391 32542 32547
subst 32207 32391 32216 32510 32548
subst 32207 32216 32208 32389 32549
subst 32207 32208 22170 32213 32550
subst 32206 32199 22170 32551 32546
* 27890 1
= 32553 32081
= 1 32202
= 32202 1
* 590 380
* 32557 22170
* 597 636
* 32559 27890
* 1 27890
= 32560 32561
spec 17293 380 17294
refl 32558
law 32564
subst 32562 32557 22170 32563 32565
= 1 32560
* 32559 1
* 597 646
= 32568 32569
spec 19165 380 19166
spec 32570 22170 32571
subst 32567 32558 32200 32572 32565
subst 32556 32558 32029 32566 32573
refl 32200
law 32575
subst 32555 32200 32029 32574 32576
refl 32030
law 32578
subst 32554 32029 32200 32577 32579
subst 32204 22170 32199 32552 32580
* 32055 1
* 24324 32582
* 32205 12766
= 32583 32584
* 26985 59
* 643 13123
= 32586 32587
all 32588
* 17243 59
* 952 70
= 32590 32591
all 32592
all 32593
spec 436 168 4264
spec 32594 590 32595
spec 32589 23634 32596
spec 32585 32064 32597
subst 32198 32201 32030 32581 32598
refl 32085
law 32600
subst 32197 32085 32030 32599 32601
refl 32079
law 32603
subst 32196 32030 32085 32602 32604
subst 32084 32087 32070 32194 32605
+ 32076 1
= 32077 32607
refl 32075
law 32609
subst 32608 32028 32031 4264 32610
subst 32078 32079 32070 32606 32611
+ 32057 1
* 27891 32613
+ 32076 32172
= 32614 32615
* 32045 8
+ 32046 32178
= 32617 32618
all 32619
spec 74 22171 4264
spec 32620 32065 32621
spec 32616 1 32622
subst 32073 32075 32070 32612 32623
mp 32071 32072 32624
intro 32625
mp 32063 32067 32626
intro 32627
mp 32054 4264 32628
intro 32629
gen 32630
mp 32034 32043 32631
intro 32632
dne 32633
mp 32027 4264 32634
intro 32635
gen 32636
mp 31952 32018 32637
intro 32638
dne 32639
mp 31949 4264 32640
intro 32641
gen 32642
mp 233 4264 32643
intro 32644
dne 32645
intro 32646
intro 32647
intro 32648
intro 32649
gen 32650
gen 32651
gen 32652
gen 32653
mp 479 31939 32654
intro 32655
* 1438 69
= 32657 1
* 112 83
* 112 69
* 127 32660
= 32661 1
* 112 18954
* 146 148
= 1 32664
spec 32274 70 32275
refl 432
law 32667
subst 32665 432 32663 32666 32668
= 32661 12545
= 32660 1
* 17 148
= 1 32672
= 32672 1
= 32672 70
refl 18954
law 32676
subst 32675 70 12817 12866 32677
subst 32674 31882 31745 31903 32678
subst 32673 18954 31745 32679 32677
* 17 64
= 32244 1
* 1 69
= 32253 59
refl 32683
law 32685
subst 32684 69 11595 13057 32686
* 12817 5
spec 31500 5 31501
* 70 5
= 32265 12817
refl 32690
law 32692
subst 32691 70 12817 12866 32693
= 1 32265
spec 12988 5 31510
subst 32695 32690 32681 32696 32693
subst 32682 32690 32688 32694 32697
subst 32682 32688 32683 32689 32698
subst 32682 32683 31745 32687 32699
= 32660 335
refl 83
law 32702
subst 32701 59 64 18999 32703
subst 32671 32681 31745 32700 32704
subst 32671 31745 18954 32680 32705
refl 32659
law 32707
subst 32670 83 18954 32706 32708
subst 32662 32663 432 32669 32709
spec 30811 59 30812
subst 32658 32659 432 32710 32711
gen 32712
gen 32713
gen 32714
gen 32715
mp 437 32656 32716
intro 32717
* 17 31397
s 32719
= 979 32720
imp 32721 89
all 32722
imp 32723 89
s 59
* 6 32725
= 32726 423
spec 32722 32725 4264
s 64
* 193 32729
* 1 1
* 1 32731
s 32732
= 32730 32733
* 6 5
s 32735
* 22402 32736
= 32737 1
+ 32731 32732
+ 32731 32739
+ 32731 32740
+ 1 32741
+ 1 32742
+ 1 32743
+ 51 32744
+ 51 32745
* 193 193
* 193 32747
s 32748
* 6 6
* 6 32750
s 32751
= 1 32752
= 32752 1
+ 32745 51
+ 421 422
+ 421 32756
+ 421 32757
+ 5 32758
+ 5 32759
+ 5 32760
+ 51 32761
+ 32762 51
= 32763 1
+ 32744 51
+ 51 32765
+ 32761 51
+ 51 32767
= 32768 313
= 32767 1
+ 51 32743
+ 1 32771
spec 30930 32743 30932
+ 32743 51
+ 1 32774
+ 32760 51
+ 5 32776
= 32777 8
= 32776 1
+ 51 32742
+ 1 32780
spec 30930 32742 30932
+ 32742 51
+ 1 32783
+ 32759 51
+ 5 32785
= 32786 8
= 32785 1
+ 51 32741
+ 1 32789
spec 30930 32741 30932
+ 32741 51
+ 1 32792
+ 32758 51
+ 5 32794
= 32795 8
= 32794 1
+ 51 32740
+ 32731 32798
+ 421 313
+ 421 1
+ 51 32801
= 32800 32802
+ 31397 8
+ 31397 1
+ 5 32805
= 32804 32806
all 32807
spec 34 32731 4264
spec 32808 51 32809
spec 32803 32740 32810
+ 32740 51
+ 32731 32812
+ 32757 51
+ 421 32814
= 32815 32801
= 32814 1
+ 51 32739
+ 32731 32818
spec 32803 32739 32810
+ 32739 51
+ 32731 32821
+ 32756 51
+ 421 32823
= 32824 32801
= 32823 1
+ 51 32732
+ 32731 32827
spec 32803 32732 32810
+ 32732 51
+ 32731 32830
+ 422 51
+ 421 32832
= 32833 32801
+ 422 1
+ 1 422
= 32835 32836
spec 15 32732 4264
spec 32837 51 32838
refl 32831
law 32840
subst 32834 32830 32827 32839 32841
+ 32756 1
+ 421 32835
= 32843 32844
+ 31397 5
+ 32846 1
= 32847 32804
all 32848
spec 23 32731 4264
spec 32849 32732 32850
spec 32845 51 32851
subst 32826 32831 32828 32842 32852
subst 32826 32828 32818 32829 32853
refl 32822
law 32855
subst 32825 32821 32818 32854 32856
+ 32757 1
+ 421 32843
= 32858 32859
spec 32849 32739 32850
spec 32860 51 32861
subst 32817 32822 32819 32857 32862
subst 32817 32819 32798 32820 32863
refl 32813
law 32865
subst 32816 32812 32798 32864 32866
+ 32758 1
+ 421 32858
= 32868 32869
spec 32849 32740 32850
spec 32870 51 32871
subst 32797 32813 32799 32867 32872
subst 32797 32799 32789 32811 32873
refl 32793
law 32875
subst 32796 32792 32789 32874 32876
+ 32759 1
+ 5 32868
= 32878 32879
spec 22 32741 29520
spec 32880 51 32881
subst 32788 32793 32790 32877 32882
subst 32788 32790 32780 32791 32883
refl 32784
law 32885
subst 32787 32783 32780 32884 32886
+ 32760 1
+ 5 32878
= 32888 32889
spec 22 32742 29520
spec 32890 51 32891
subst 32779 32784 32781 32887 32892
subst 32779 32781 32771 32782 32893
refl 32775
law 32895
subst 32778 32774 32771 32894 32896
+ 32761 1
+ 5 32888
= 32898 32899
spec 22 32743 29520
spec 32900 51 32901
subst 32770 32775 32772 32897 32902
subst 32770 32772 32745 32773 32903
refl 32766
law 32905
subst 32769 32765 32745 32904 32906
+ 32762 1
+ 51 32898
= 32908 32909
spec 16946 32744 16947
spec 32910 51 32911
subst 32764 32766 32746 32907 32912
s 32745
= 1 32763
+ 32745 0
s 32916
+ 32762 0
s 32918
= 32919 193
add0 32745
law 32921
refl 32917
law 32923
subst 32920 32916 32745 32922 32924
addS 32745 0
law 32926
subst 32764 32917 32914 32925 32927
refl 32755
law 32929
subst 32915 32755 32914 32928 32930
= 32752 193
= 32751 1
+ 1 32731
+ 1 32934
+ 51 32935
* 313 32936
+ 5 421
+ 5 32938
+ 51 32939
* 16942 32940
= 32941 1
+ 1 32740
+ 32936 32943
+ 5 32757
+ 32940 32945
= 32946 1
+ 32935 32943
+ 51 32948
+ 32939 32945
+ 51 32950
= 32951 313
= 32950 1
+ 32934 32943
+ 1 32954
+ 32938 32945
+ 5 32956
= 32957 8
= 32956 1
+ 32731 32943
+ 1 32960
+ 421 32945
+ 5 32962
= 32963 8
+ 421 8
+ 5 32801
= 32965 32966
spec 32808 1 32809
spec 32967 32740 32968
refl 32961
law 32970
subst 32964 32960 32742 32969 32971
+ 32938 1
= 32973 32966
spec 22 32731 29520
spec 32974 32943 32975
subst 32959 32961 32743 32972 32976
refl 32955
law 32978
subst 32958 32954 32743 32977 32979
+ 32939 1
+ 5 32973
= 32981 32982
spec 22 32934 29520
spec 32983 32943 32984
subst 32953 32955 32744 32980 32985
refl 32949
law 32987
subst 32952 32948 32744 32986 32988
+ 32940 1
+ 51 32981
= 32990 32991
spec 16946 32935 16947
spec 32992 32943 32993
subst 32947 32949 32745 32989 32994
* 51 32936
* 1 32936
+ 32996 32997
* 51 32940
* 5 32940
+ 32999 33000
= 33001 1
+ 32936 32997
+ 32940 33000
= 33004 32990
= 33000 1
* 1 32935
+ 52 33007
* 5 32939
+ 3979 33009
= 33010 1
+ 1 33007
+ 5 33009
= 33013 8
= 33009 1
* 1 32934
+ 32731 33016
* 5 32938
+ 421 33018
= 33019 32801
* 5 8
+ 421 59
= 33021 33022
spec 73 1 29617
spec 33023 32731 33024
refl 33017
law 33026
subst 33020 33016 32739 33025 33027
spec 33023 32934 33024
subst 33015 33017 32740 33028 33029
refl 33012
law 33031
subst 33014 33007 32740 33030 33032
+ 1 33009
= 33010 33034
refl 33008
law 33036
subst 33035 52 1 15977 33037
subst 33011 33012 32943 33033 33038
spec 29631 32935 29632
subst 33006 33008 32943 33039 33040
refl 33003
law 33042
subst 33005 32997 32943 33041 33043
+ 1 33000
= 33001 33045
= 32999 1
* 51 32935
+ 31550 33048
* 51 32939
+ 31550 33050
= 33051 1
+ 51 33048
+ 51 33050
= 33054 313
= 33050 1
* 51 32934
+ 55 33057
* 51 32938
+ 244 33059
= 33060 1
+ 1 33057
+ 5 33059
= 33063 8
= 33059 1
* 51 32731
+ 55 33066
* 51 421
+ 244 33068
= 33069 1
+ 1 33066
+ 5 33068
= 33072 8
spec 56 32731 4264
refl 33071
law 33075
subst 33073 33066 32731 33074 33076
+ 1 33068
= 33069 33078
refl 33067
law 33080
subst 33079 55 1 19439 33081
subst 33070 33071 32934 33077 33082
spec 18888 1 18889
spec 18887 32731 33084
subst 33065 33067 32934 33083 33085
refl 33062
law 33087
subst 33064 33057 32934 33086 33088
+ 1 33059
= 33060 33090
refl 33058
law 33092
subst 33091 55 1 19439 33093
subst 33061 33062 32935 33089 33094
spec 18887 32934 33084
subst 33056 33058 32935 33095 33096
refl 33053
law 33098
subst 33055 33048 32935 33097 33099
+ 1 33050
= 33051 33101
refl 33049
law 33103
subst 33102 31550 51 31565 33104
subst 33052 33053 32936 33100 33105
spec 31572 32935 31573
subst 33047 33049 32936 33106 33107
refl 32998
law 33109
subst 33046 32996 32936 33108 33110
subst 33002 33003 32944 33044 33111
spec 17332 1 17333
spec 17331 32936 33113
subst 32942 32998 32944 33112 33114
subst 32942 32944 32745 32995 33115
* 313 32747
* 16942 32750
= 33118 17329
= 32750 1
* 313 313
* 16942 16942
= 33122 1
+ 313 32934
spec 16945 32934 32005
* 1 313
+ 31570 33126
* 51 16942
* 5 16942
+ 33128 33129
= 33130 1
+ 313 33126
+ 16942 33129
= 33133 16943
= 33129 1
+ 52 32731
+ 3979 421
+ 1 421
= 33137 33138
refl 33136
law 33140
subst 33139 52 1 15977 33141
spec 29631 1 29632
subst 33135 33136 32934 33142 33143
refl 33132
law 33145
subst 33134 33126 32934 33144 33146
+ 1 33129
= 33130 33148
= 33128 1
+ 31550 244
= 33151 1
+ 51 55
+ 51 244
= 33154 313
refl 33153
law 33156
subst 33155 55 1 19439 33157
+ 1 244
= 33151 33159
refl 31571
law 33161
subst 33160 31550 51 31565 33162
subst 33152 33153 313 33158 33163
spec 31572 1 31573
subst 33150 31571 313 33164 33165
refl 33127
law 33167
subst 33149 31570 313 33166 33168
subst 33131 33132 33124 33147 33169
spec 17331 313 33113
subst 33123 33127 33124 33170 33171
subst 33123 33124 32936 33125 33172
* 313 193
* 16942 6
= 33175 17329
refl 33174
law 33177
subst 33176 193 313 21170 33178
* 1 6
= 32750 33180
refl 32747
law 33182
subst 33181 193 313 21170 33183
subst 33120 33174 33121 33179 33184
subst 33120 33121 32936 33173 33185
refl 33117
law 33187
subst 33119 32747 32936 33186 33188
* 1 32750
= 32751 33190
refl 32748
law 33192
subst 33191 193 313 21170 33193
subst 32933 33117 32937 33189 33194
subst 32933 32937 32745 33116 33195
refl 32749
law 33197
subst 32932 32748 32745 33196 33198
subst 32754 32914 32755 32931 33199
subst 32754 32755 32746 32913 33200
subst 32753 32749 32746 33201 33198
+ 51 313
+ 51 32934
* 33203 33204
+ 51 16942
+ 51 32938
* 33206 33207
= 33208 1
+ 1 32943
+ 51 33210
+ 33204 33211
+ 5 32945
+ 51 33213
+ 33207 33214
= 33215 1
+ 32934 33211
+ 51 33217
+ 32938 33214
+ 51 33219
= 33220 313
= 33219 1
+ 32731 33211
+ 1 33223
+ 421 33214
+ 5 33225
= 33226 8
= 33225 1
+ 32731 33210
+ 51 33229
+ 421 33213
+ 51 33231
= 33232 313
= 33231 1
spec 32967 32943 32968
subst 33234 32961 32743 32972 33235
refl 33230
law 33237
subst 33233 33229 32743 33236 33238
spec 32803 33210 32810
subst 33228 33230 32771 33239 33240
refl 33224
law 33242
subst 33227 33223 32771 33241 33243
spec 32974 33211 32975
subst 33222 33224 32772 33244 33245
subst 33222 32772 32745 32773 33246
refl 33218
law 33248
subst 33221 33217 32745 33247 33249
+ 33207 1
+ 51 32973
= 33251 33252
spec 16946 32934 16947
spec 33253 33211 33254
subst 33216 33218 32746 33250 33255
* 51 33204
* 313 33204
+ 33257 33258
* 51 33207
* 16942 33207
+ 33260 33261
= 33262 1
+ 33204 33258
+ 33207 33261
= 33265 33251
= 33261 1
+ 1 32739
+ 33204 33268
+ 5 32756
+ 33207 33270
= 33271 1
+ 32934 33268
+ 51 33273
+ 32938 33270
+ 51 33275
= 33276 313
= 33275 1
+ 32731 33268
+ 1 33279
+ 421 33270
+ 5 33281
= 33282 8
spec 32967 32739 32968
refl 33280
law 33285
subst 33283 33279 32943 33284 33286
spec 32974 33268 32975
subst 33278 33280 33210 33287 33288
refl 33274
law 33290
subst 33277 33273 33210 33289 33291
spec 33253 33268 33254
subst 33272 33274 33211 33292 33293
* 1 33204
+ 33257 33295
* 5 33207
+ 33260 33297
= 33298 1
+ 33204 33295
+ 33207 33297
= 33301 33251
= 33297 1
+ 52 33016
+ 3979 33018
= 33305 1
+ 1 33016
+ 5 33018
= 33308 8
refl 33307
law 33310
subst 33309 33016 32739 33025 33311
+ 1 33018
= 33305 33313
refl 33304
law 33315
subst 33314 52 1 15977 33316
subst 33306 33307 33268 33312 33317
spec 29631 32934 29632
subst 33303 33304 33268 33318 33319
refl 33300
law 33321
subst 33302 33295 33268 33320 33322
+ 1 33297
= 33298 33324
= 33260 1
+ 31550 33057
+ 31550 33059
= 33328 1
+ 51 33057
+ 51 33059
= 33331 313
refl 33330
law 33333
subst 33332 33057 32934 33086 33334
= 33328 33090
refl 33327
law 33337
subst 33336 31550 51 31565 33338
subst 33329 33330 33204 33335 33339
spec 31572 32934 31573
subst 33326 33327 33204 33340 33341
refl 33296
law 33343
subst 33325 33257 33204 33342 33344
subst 33299 33300 33269 33323 33345
spec 17331 33204 33113
subst 33267 33296 33269 33346 33347
subst 33267 33269 33211 33294 33348
refl 33264
law 33350
subst 33266 33258 33211 33349 33351
+ 1 33261
= 33262 33353
refl 33259
law 33355
subst 33354 33257 33204 33342 33356
subst 33263 33264 33212 33352 33357
* 33206 1
+ 55 17329
= 33359 33360
spec 17332 313 17333
spec 33361 33204 33362
subst 33209 33259 33212 33358 33363
subst 33209 33212 32746 33256 33364
* 193 1
s 33366
* 33203 33367
* 33206 32736
= 33369 33359
= 32736 1
+ 32934 51
+ 32938 51
= 33373 1
+ 51 32731
+ 1 33375
spec 30930 32731 30932
+ 32731 51
+ 1 33378
+ 421 51
+ 5 33380
= 33381 8
= 32801 33138
spec 15 32731 4264
spec 33383 51 33384
refl 33379
law 33386
subst 33382 33378 33375 33385 33387
spec 32974 51 32975
subst 33374 33379 33376 33388 33389
subst 33374 33376 33204 33377 33390
s 32934
= 1 33373
+ 32934 0
s 33394
+ 32938 0
s 33396
= 33397 193
add0 32934
law 33399
refl 33395
law 33401
subst 33398 33394 32934 33400 33402
addS 32934 0
law 33404
subst 33374 33395 33392 33403 33405
refl 33372
law 33407
subst 33393 33372 33392 33406 33408
= 32736 193
= 32735 1
* 313 1
* 16942 5
= 33413 1
+ 55 32731
+ 244 421
= 33416 33138
refl 33415
law 33418
subst 33417 55 1 19439 33419
spec 17331 1 33113
subst 33414 33415 32934 33420 33421
= 32735 64
refl 33366
law 33424
subst 33423 193 313 21170 33425
subst 33411 33412 32934 33422 33426
refl 33367
law 33428
subst 33410 33366 32934 33427 33429
subst 33371 33392 33372 33409 33430
subst 33371 33372 33204 33391 33431
refl 33368
law 33433
subst 33370 33367 33204 33432 33434
* 1 32736
= 32737 33436
s 193
= 22402 1
+ 313 51
+ 16942 51
= 33441 1
+ 51 21151
+ 51 20960
= 33444 313
refl 33443
law 33446
subst 33445 21151 313 21153 33447
spec 16945 51 32005
subst 33442 33443 33203 33448 33449
s 313
= 1 33441
+ 313 0
s 33453
+ 16942 0
s 33455
= 33456 193
add0 313
law 33458
refl 33454
law 33460
subst 33457 33453 313 33459 33461
addS 313 0
law 33463
subst 33442 33454 33451 33462 33464
refl 33440
law 33466
subst 33452 33440 33451 33465 33467
= 22402 193
refl 33438
law 33470
subst 33469 193 313 21170 33471
subst 33439 33451 33440 33468 33472
subst 33439 33440 33203 33450 33473
* 33438 33367
refl 33475
law 33476
subst 33437 33438 33203 33474 33477
subst 32738 33368 33205 33435 33478
subst 32738 33205 32746 33365 33479
subst 32738 32746 32749 33202 33480
subst 32734 193 5 23617 33481
mp 32727 32728 33482
intro 33483
mp 32724 4264 33484
intro 33485
gen 33486
mp 196 23603 33487
intro 33488
dne 33489
intro 33490
gen 33491
mp 429 32718 33492
intro 33493
mp 192 13788 23586
intro 33495
gen 33496
mp 420 33494 33497
intro 33498
imp 407 89
all 33500
= 28269 17
imp 33502 89
all 33503
imp 33504 89
imp 33505 89
imp 691 33506
imp 33507 89
imp 33508 89
all 33509
imp 33510 89
* 193 5
spec 397 33512 4264
spec 33511 17 33513
imp 699 89
all 33515
imp 33516 89
spec 33515 1 4264
imp 28276 699
* 459 1
+ 33520 5
= 33521 590
imp 33522 89
all 33523
imp 33524 89
imp 33525 89
imp 21884 33526
imp 33527 89
imp 33528 21893
all 33529
= 400 597
imp 33531 89
all 33532
imp 33533 89
imp 33534 89
imp 268 33535
imp 33536 89
= 597 270
imp 33538 89
all 33539
imp 33540 89
imp 33541 89
imp 268 33542
imp 33543 89
imp 33537 33544
all 33545
all 33546
spec 411 112 4264
spec 33547 17 33548
spec 33530 5 33549
spec 33519 1 33550
mp 407 33551 4264
mp 277 33518 33552
intro 33553
mp 33517 4264 33554
intro 33555
gen 33556
mp 33501 33514 33557
intro 33558
dne 33559
gen 33560
gen 33561
gen 33562
mp 418 33499 33563
intro 33564
mp 406 4264 28415
intro 33566
dne 33567
mp 268 4264 33568
mp 404 4264 4264
intro 33570
intro 33571
mp 406 4264 33572
intro 33573
dne 33574
spec 542 1 4264
= 1 28428
subst 33577 400 127 4264 28436
subst 4896 400 270 28437 33578
mp 271 33576 33579
intro 33580
mp 544 4264 33581
intro 33582
gen 33583
mp 403 33575 33584
intro 33585
dne 33586
mp 274 33569 33587
intro 33588
intro 33589
gen 33590
gen 33591
gen 33592
gen 33593
mp 412 33565 33594
intro 33595
= 386 168
imp 33597 89
all 33598
imp 33599 89
imp 33600 89
imp 384 33601
imp 33602 89
imp 33603 89
all 33604
imp 33605 89
imp 396 33606
all 33607
= 23622 0
imp 33609 89
all 33610
imp 33611 89
imp 33612 89
imp 23621 33613
imp 33614 89
imp 33615 89
all 33616
imp 33617 89
ind 396
+ 58 0
= 33620 0
imp 33621 89
all 33622
imp 33623 89
imp 33624 89
imp 317 33625
imp 33626 89
spec 33616 0 4264
mp 317 4264 31954
* 193 0
+ 33630 0
= 33631 0
spec 33622 0 4264
* 6 0
+ 33634 0
= 33635 1
mul0 193
law 33637
add0 33630
law 33639
subst 33636 33630 0 33638 33640
mp 33632 33633 33641
intro 33642
mp 33624 33629 33643
intro 33644
mp 33627 33628 33645
intro 33646
mp 33618 33619 33647
+ 646 5
= 33649 380
imp 33650 89
all 33651
imp 33652 89
imp 33653 89
imp 15517 33654
imp 33655 89
imp 33656 89
all 33657
imp 33658 89
mp 390 4264 4264
intro 33660
intro 33661
mp 392 4264 33662
intro 33663
dne 33664
+ 16111 5
= 33666 636
imp 33667 89
all 33668
imp 33669 89
imp 33670 89
imp 1854 33671
imp 33672 89
imp 33673 89
all 33674
imp 33675 89
= 6 380
imp 33677 89
= 14583 636
imp 33679 89
all 33680
imp 33681 89
+ 646 168
= 33683 380
imp 33684 89
all 33685
imp 33686 89
imp 33687 89
imp 33682 33688
imp 33689 89
spec 33674 6 4264
imp 31984 89
imp 33692 14653
imp 20509 33693
spec 210 6 4264
spec 33694 380 33695
mp 27634 33696 4264
mp 33678 33697 4264
mp 33682 4264 33698
+ 385 6
= 33700 168
spec 33685 1 4264
+ 643 168
= 33703 1
s 386
s 28458
= 33706 193
refl 33705
law 33708
subst 33707 386 17 4264 33709
addS 385 5
law 33711
subst 33704 33705 168 33710 33712
mp 33701 33702 33713
intro 33714
mp 33687 33699 33715
intro 33716
mp 33690 33691 33717
intro 33718
mp 33676 4264 33719
intro 33720
+ 646 0
= 33722 380
imp 33723 89
all 33724
imp 33725 89
imp 33726 89
imp 24870 33727
imp 33728 89
spec 33674 0 4264
spec 317 112 4264
mp 24870 4264 33731
* 380 193
+ 33733 0
= 33734 168
spec 33724 193 4264
+ 28852 0
= 33737 1
+ 385 380
= 28697 1
+ 64 1
+ 64 168
= 33741 33742
= 1 636
= 1 168
refl 6
law 33746
subst 33745 6 380 4264 33747
refl 380
law 33749
subst 33744 380 6 33748 33750
+ 58 6
refl 33752
law 33753
subst 33743 6 380 33751 33754
subst 33740 33700 168 33713 33755
mulS 380 1
law 33757
add0 33733
law 33759
subst 33738 33733 33739 33758 33760
subst 33738 33739 168 33756 33761
mp 33735 33736 33762
intro 33763
mp 33726 33732 33764
intro 33765
mp 33729 33730 33766
intro 33767
mp 33676 4264 33768
intro 33769
mp 33678 33721 33770
intro 33771
dne 33772
mp 33676 4264 33773
intro 33774
gen 33775
mp 389 33665 33776
intro 33777
dne 33778
intro 33779
mp 392 4264 28589
intro 33781
dne 33782
mp 384 33780 33783
mp 33659 4264 33784
intro 33785
gen 33786
mp 395 4264 33787
intro 33788
dne 33789
intro 33790
gen 33791
mp 33608 33648 33792
gen 33793
mp 398 33596 33794
intro 33795
imp 14658 365
imp 326 33797
all 33798
imp 33799 369
imp 33800 89
imp 33801 89
imp 326 33802
imp 33803 89
imp 33804 89
all 33805
imp 33806 89
imp 377 33807
all 33808
imp 13707 365
imp 326 33810
all 33811
imp 33812 200
imp 33813 89
imp 33814 89
imp 326 33815
imp 33816 89
imp 33817 89
all 33818
imp 33819 89
ind 377
= 59 168
imp 33822 89
all 33823
imp 33824 89
imp 13707 33825
imp 326 33826
all 33827
imp 102 89
imp 33828 33829
imp 33830 89
imp 33831 89
imp 317 33832
imp 33833 89
spec 33818 193 4264
= 313 0
imp 33836 89
all 33837
imp 33838 89
spec 181 0 4264
spec 20539 1 20540
spec 20538 0 33841
mp 326 33842 4264
mp 13707 33843 4264
mp 33839 33840 33844
intro 33845
dne 33846
intro 33847
intro 33848
gen 33849
mp 33828 4264 33850
mp 102 33851 28251
intro 33852
mp 33831 33629 33853
intro 33854
mp 33834 33835 33855
intro 33856
mp 33820 33821 33857
= 8 636
imp 33859 89
all 33860
imp 33861 89
imp 33862 365
imp 326 33863
all 33864
imp 710 89
imp 33865 33866
imp 33867 89
imp 33868 89
imp 326 33869
imp 33870 89
imp 33871 89
all 33872
imp 33873 89
* 5 168
= 313 33875
imp 33876 89
all 33877
imp 33878 89
* 17 380
= 59 33880
imp 33881 89
all 33882
imp 33883 89
imp 14658 33884
imp 326 33885
all 33886
= 113 33875
imp 33888 89
all 33889
imp 33890 89
imp 33891 89
imp 33887 33892
imp 33893 89
imp 33894 89
imp 33879 33895
imp 33896 89
spec 33872 33180 4264
spec 332 6 20689
mp 326 33899 4264
spec 317 5 4264
mp 24683 33900 33901
mp 33879 4264 33902
imp 33745 89
= 70 112
imp 33905 89
all 33906
imp 33907 89
= 70 148
imp 33909 89
all 33910
imp 33911 89
imp 33908 33912
spec 346 1 4264
spec 345 5 33914
spec 33913 168 33915
imp 445 494
imp 326 33917
spec 33918 1 4264
mp 326 33919 4264
spec 348 17 31279
spec 209 168 31277
mp 14658 33922 4264
mp 33904 33923 4264
mp 384 33921 33924
mp 361 33920 33925
mp 365 33916 33926
mp 33884 4264 33927
intro 33928
= 64 33875
spec 33882 5 4264
= 12817 33880
subst 2593 1 168 4264 4271
* 1 380
= 385 33934
spec 66 168 4264
spec 33935 5 33936
subst 33932 168 1 33933 33937
mp 33930 33931 33938
intro 33939
mp 33884 4264 33940
intro 33941
mp 33904 33929 33942
intro 33943
dne 33944
intro 33945
intro 33946
gen 33947
mp 33887 4264 33948
= 8 33875
imp 33950 89
all 33951
imp 33952 89
spec 27431 1 27432
spec 29075 33180 33954
mp 121 33955 4264
spec 356 1 4264
spec 355 6 33957
mp 24683 33958 33901
mp 33953 33956 33959
mp 33891 33949 33960
intro 33961
mp 33894 33903 33962
intro 33963
mp 33897 33898 33964
intro 33965
intro 33966
mp 121 4264 4264
intro 33968
intro 33969
mp 370 4264 33970
intro 33971
dne 33972
mp 121 33967 33973
intro 33974
mp 368 4264 4264
intro 33976
intro 33977
mp 370 4264 33978
intro 33979
dne 33980
mp 368 33975 33981
intro 33982
mp 371 4264 4264
intro 33984
intro 33985
mp 373 4264 33986
intro 33987
dne 33988
mp 371 33983 33989
intro 33990
mp 373 4264 27599
intro 33992
dne 33993
mp 326 33991 33994
intro 33995
mp 374 33996 4264
mp 33874 4264 33997
intro 33998
gen 33999
mp 376 4264 34000
intro 34001
dne 34002
intro 34003
gen 34004
mp 33809 33858 34005
gen 34006
mp 379 33796 34007
intro 34008
+ 3980 1
= 34010 69
imp 34011 89
all 34012
imp 34013 89
= 25 3980
imp 34015 89
all 34016
imp 34017 89
= 113 30323
imp 34019 89
all 34020
imp 34021 89
+ 30323 1
= 34023 5
imp 34024 89
all 34025
imp 34026 89
imp 34027 121
imp 34022 34028
spec 29076 3979 29077
spec 34029 59 34030
= 5 3979
imp 1455 121
spec 110 5 4264
spec 34033 3979 34034
mp 34032 34035 4278
mp 34018 34031 34036
= 34023 148
imp 34038 89
all 34039
imp 34040 89
imp 326 34041
imp 15256 34042
= 147 1448
imp 34044 89
all 34045
imp 34046 89
imp 108 34047
imp 15312 34048
all 34049
= 23516 148
imp 34051 89
all 34052
imp 34053 89
imp 108 34054
imp 24908 34055
all 34056
all 34057
spec 157 5 4264
spec 34058 5 34059
spec 34050 51 34060
spec 34043 1 34061
mp 15695 34062 27628
mp 326 34063 4264
mp 34014 34037 34064
intro 34065
gen 34066
gen 34067
mp 357 34009 34068
intro 34069
+ 20962 1
= 34071 20960
imp 34072 89
all 34073
imp 34074 89
= 17401 18
imp 34076 89
all 34077
imp 34078 89
imp 34079 29073
all 34080
spec 166 5 4264
spec 34081 1 34082
spec 164 51 34083
= 169 20960
imp 34085 89
all 34086
imp 34087 89
= 34071 168
imp 34089 89
all 34090
imp 34091 89
+ 30461 1
= 34093 380
imp 34094 89
all 34095
imp 34096 89
= 34093 5
imp 34098 89
all 34099
imp 34100 89
imp 20509 34101
imp 34097 34102
+ 29725 1
= 34104 17
imp 34105 89
all 34106
imp 34107 89
= 34104 5
imp 34109 89
all 34110
imp 34111 89
imp 108 34112
imp 34108 34113
all 34114
spec 125 20960 4264
spec 34115 6 34116
spec 34103 21151 34117
= 20960 6
imp 31986 34101
spec 110 20960 4264
spec 34120 6 34121
subst 33745 6 16942 31998 33747
subst 31986 16942 6 34123 20967
mp 34119 34122 34124
mp 34092 34118 34125
= 7 20960
imp 34127 89
all 34128
imp 34129 89
imp 186 20509
imp 24924 34131
spec 20514 193 20515
spec 34132 21151 34133
mp 173 34134 4264
= 193 21151
imp 21150 186
spec 110 193 4264
spec 34137 21151 34138
subst 21154 21151 313 21153 21168
subst 21150 313 21151 34140 21170
mp 34136 34139 34141
mp 34130 34135 34142
mp 34088 34126 34143
mp 34075 34084 34144
intro 34145
gen 34146
gen 34147
mp 350 34070 34148
intro 34149
= 12545 430
imp 34151 89
all 34152
imp 34153 89
* 112 64
= 34155 69
spec 34152 64 4264
* 127 11595
= 34158 1
* 335 5
* 1448 17
= 34161 12817
refl 34160
law 34163
subst 34162 335 17 4264 34164
= 1 34161
spec 18734 1 18735
spec 21291 5 34167
subst 34166 34160 34155 34168 34164
subst 34159 34160 69 34165 34169
mp 34156 34157 34170
intro 34171
mp 34154 4264 34172
intro 34173
gen 34174
mp 338 4264 34175
intro 34176
dne 34177
intro 34178
gen 34179
gen 34180
gen 34181
mp 347 34150 34182
intro 34183
+ 31550 1
= 34185 69
imp 34186 89
all 34187
imp 34188 89
= 313 31550
imp 34190 89
all 34191
imp 34192 89
= 34185 5
imp 34194 89
all 34195
imp 34196 89
imp 34197 326
imp 34193 34198
spec 20539 31550 20540
spec 34199 59 34200
= 51 31550
= 51 1
imp 34203 326
spec 110 51 4264
spec 34204 31550 34205
= 1 31550
refl 31550
law 34208
subst 34207 31550 51 31565 34209
mp 34202 34206 34210
mp 34193 34201 34211
= 34185 148
imp 34213 89
all 34214
imp 34215 89
imp 326 34216
imp 571 34217
= 4684 1448
imp 34219 89
all 34220
imp 34221 89
imp 108 34222
imp 441 34223
all 34224
spec 29144 5 29145
spec 34225 51 34226
spec 34218 1 34227
mp 322 34228 4264
mp 326 34229 4264
mp 34189 34212 34230
intro 34231
intro 34232
gen 34233
gen 34234
mp 334 34184 34235
intro 34236
gen 24691
mp 318 34237 34238
intro 34239
= 51 251
imp 34241 89
all 34242
imp 34243 89
imp 34244 89
imp 249 34245
imp 34246 89
= 51 270
imp 34248 89
all 34249
imp 34250 89
imp 34251 89
imp 268 34252
imp 34253 89
= 51 289
imp 34255 89
all 34256
imp 34257 89
imp 34258 89
imp 287 34259
imp 34260 89
imp 34254 34261
imp 262 34262
all 34263
all 34264
imp 34247 89
imp 34265 34266
imp 34267 89
imp 34268 89
imp 34247 34269
imp 34270 89
imp 34271 89
all 34272
imp 34273 89
spec 310 51 4264
s 31550
= 243 34276
imp 34277 89
all 34278
imp 34279 89
* 1 34276
+ 34281 51
= 51 34282
imp 34283 89
all 34284
imp 34285 89
imp 34286 89
imp 34280 34287
imp 34288 89
* 168 51
s 34290
= 7 34291
imp 34292 89
all 34293
imp 34294 89
* 1 34291
+ 34296 5
= 51 34297
imp 34298 89
all 34299
imp 34300 89
imp 34301 89
imp 34295 34302
imp 34303 89
* 281 51
s 34305
= 280 34306
imp 34307 89
all 34308
imp 34309 89
* 1 34306
+ 34311 278
= 51 34312
imp 34313 89
all 34314
imp 34315 89
imp 34316 89
imp 34310 34317
imp 34318 89
imp 34304 34319
imp 262 34320
all 34321
all 34322
imp 34289 89
imp 34323 34324
imp 34325 89
imp 34326 89
imp 34289 34327
imp 34328 89
spec 34272 51 4264
+ 242 0
= 34331 34276
spec 34278 0 4264
= 34331 1
+ 51 51
= 1 34276
= 34276 1
= 1 34335
= 34335 1
+ 51 0
s 34340
= 34341 193
refl 34341
law 34343
subst 34342 34340 51 15525 34344
addS 51 0
law 34346
subst 34339 34341 242 34345 34347
refl 34335
law 34349
subst 34338 34335 242 34348 34350
= 34276 193
refl 34276
law 34353
subst 34352 31550 51 31565 34354
subst 34337 242 34335 34351 34355
subst 34336 34276 34335 34356 34354
+ 34335 0
add0 34335
law 34359
= 34331 4816
refl 34331
law 34362
subst 34361 242 34335 34351 34363
subst 34334 34358 34335 34360 34364
subst 34334 34335 34276 34357 34365
mp 34332 34333 34366
intro 34367
mp 34280 4264 34368
* 0 34276
+ 34370 51
= 51 34371
spec 34284 0 4264
= 1 34371
= 34371 1
+ 0 51
spec 3 51 4264
= 34371 21151
= 34370 1
* 0 34335
spec 49 34335 4264
= 34370 48
refl 34370
law 34383
subst 34382 34276 34335 34356 34384
subst 34379 34380 0 34381 34385
refl 34371
law 34387
subst 34378 34370 0 34386 34388
subst 34375 34376 51 34377 34389
subst 34374 34371 51 34390 34388
mp 34372 34373 34391
intro 34392
mp 34286 34369 34393
intro 34394
mp 34289 4264 34395
mp 34323 4264 27677
mp 34289 34397 34395
intro 34398
mp 34326 34396 34399
intro 34400
mp 34329 34330 34401
intro 34402
mp 34274 34275 34403
intro 34404
mp 312 34240 34405
intro 34406
mp 186 4264 28928
intro 34408
dne 34409
intro 34410
gen 34411
gen 34412
mp 241 34407 34413
intro 34414
imp 2593 89
spec 209 5 31277
imp 369 361
spec 206 5 4264
spec 34418 1 34419
mp 200 34420 4264
mp 204 34417 34421
spec 34033 1 34034
subst 2593 1 5 4264 4271
mp 104 34423 34424
mp 108 4264 34425
intro 34426
mp 34416 34422 34427
intro 34428
gen 34429
gen 34430
mp 237 34415 34431
intro 34432
imp 117 89
= 221 220
* 112 193
= 220 34436
imp 34437 14699
imp 1311 34438
= 34436 221
imp 34440 1454
imp 29073 34441
all 34442
spec 226 5 4264
spec 34443 17 34444
spec 34439 1 34445
imp 33866 445
spec 206 17 4264
spec 34447 5 34448
mp 34434 34449 4264
mp 457 34446 34450
* 112 6
= 1 34452
refl 220
law 34454
subst 34453 220 221 4264 34455
mp 34435 34451 34456
subst 1652 5 17 34457 15504
mp 37 4264 34458
intro 34459
= 34436 220
imp 34461 14697
imp 132 34462
* 127 193
= 34464 221
imp 34465 12582
imp 27428 34466
all 34467
spec 226 17 4264
spec 34468 5 34469
spec 34463 1 34470
mp 117 34471 4264
mp 222 34472 4264
mp 37 4264 34473
intro 34474
mp 34434 34460 34475
intro 34476
dne 34477
intro 34478
gen 34479
gen 34480
gen 34481
mp 230 34433 34482
intro 34483
= 33180 0
= 127 128
= 1 15802
refl 15733
law 34488
subst 34487 15733 112 30468 34489
subst 34486 0 1 13776 34490
subst 4679 113 17 4264 34491
intro 34492
= 33741 0
= 11596 0
imp 34495 191
spec 218 64 4264
spec 34496 1 34497
+ 11595 5
= 34499 1
= 1 33875
mulS 1 5
law 34502
refl 33180
law 34504
subst 34501 33180 33741 34503 34505
subst 34500 33180 0 4264 34506
mp 34494 34498 34507
mp 191 34493 34508
intro 34509
+ 34452 33180
+ 34452 0
= 34511 34512
+ 1 33875
= 34514 4816
= 33875 0
imp 34515 34516
+ 1 33880
= 34518 13
= 33880 5
imp 34519 34520
all 34521
spec 46 33180 4264
spec 34522 0 34523
spec 34517 34452 34524
* 127 168
+ 34526 33875
= 34527 1
* 113 6
* 17400 168
= 34530 1
* 17 6
* 112 168
= 34533 1
+ 34526 0
= 1 34535
add0 34452
law 34537
refl 34512
law 34539
subst 34536 34512 34452 34538 34540
= 1 34526
refl 34452
law 34543
subst 34542 34452 34532 4264 34544
subst 34534 34452 34512 34541 34545
* 1 168
= 34530 34547
refl 34529
law 34549
subst 34548 113 17 4264 34550
subst 34531 34532 34512 34546 34551
+ 2508 112
+ 64 34553
+ 1 34554
= 1 34530
* 13249 16942
+ 5 127
* 34558 31969
= 34559 1
+ 1 64
+ 34561 34553
+ 32219 1
+ 5 11596
= 34563 34564
spec 22 64 29520
spec 34565 34553 34566
* 1 16942
* 112 16942
+ 34568 34569
* 5 31969
* 127 31969
+ 34571 34572
= 34573 1
+ 34561 34569
+ 32219 34572
= 34576 34563
= 34572 1
+ 112 2508
spec 12930 2508 12931
+ 30323 148
* 127 51
+ 34582 146
= 34583 1
+ 112 148
+ 127 146
= 34586 128
refl 34585
law 34588
subst 34587 148 2508 30835 34589
= 34583 32527
spec 53 112 4264
refl 34581
law 34593
subst 34591 30323 112 34592 34594
subst 34584 34585 34579 34590 34595
* 127 313
+ 34582 12545
= 34597 34598
spec 32296 51 32297
spec 34599 5 34600
subst 34578 34581 34579 34596 34601
subst 34578 34579 34553 34580 34602
refl 34575
law 34604
subst 34577 34569 34553 34603 34605
+ 1 34572
= 34573 34607
= 34571 1
+ 52 64
+ 3979 11595
+ 1 11595
= 34611 34612
refl 34610
law 34614
subst 34613 52 1 15977 34615
spec 29631 5 29632
subst 34609 34610 34561 34616 34617
refl 34570
law 34619
subst 34608 34568 34561 34618 34620
subst 34574 34575 34562 34606 34621
* 34558 1
+ 59 12545
= 34623 34624
spec 79 112 29642
spec 34625 16942 34626
subst 34560 34570 34562 34622 34627
subst 34560 34562 34555 34567 34628
* 13249 6
* 34558 168
= 34631 34623
refl 34630
law 34633
subst 34632 6 16942 31998 34634
spec 12930 1 12931
subst 34548 113 13249 34636 34550
subst 34531 34630 34557 34635 34637
subst 34531 34557 34555 34629 34638
subst 34556 34529 34555 34639 34550
+ 34553 34561
+ 12949 127
+ 34642 32219
= 34643 1
+ 64 112
+ 1 34645
+ 2508 34646
+ 11595 127
+ 5 34648
+ 12949 34649
= 34650 1
+ 2508 34645
+ 1 34652
+ 12949 34648
+ 5 34654
= 34655 8
+ 12949 11596
+ 11595 21329
= 34657 34658
spec 32419 64 32420
spec 34659 112 34660
refl 34653
law 34662
subst 34656 34652 34554 34661 34663
spec 32419 1 32420
spec 31431 34645 34665
subst 34651 34653 34555 34664 34666
+ 112 34561
+ 2508 34668
+ 127 32219
+ 12949 34670
= 34671 21329
= 34670 1
+ 112 64
+ 1 34674
+ 127 11595
+ 5 34676
= 34677 8
spec 12930 64 12931
refl 34675
law 34680
subst 34678 34674 34645 34679 34681
spec 29957 64 29958
subst 34673 34675 34646 34682 34683
refl 34669
law 34685
subst 34672 34668 34646 34684 34686
+ 34642 1
+ 12949 128
= 34688 34689
+ 2442 5
+ 34691 1
= 34692 32416
all 34693
spec 23 2508 4264
spec 34694 112 34695
spec 34690 34561 34696
subst 34644 34669 34647 34687 34697
subst 34644 34647 34555 34667 34698
+ 34553 33180
+ 34642 33875
= 34701 34688
= 33875 1
= 33875 59
subst 34704 6 16942 31998 34505
subst 34703 34568 34561 34618 34705
refl 34700
law 34707
subst 34702 33180 34561 34706 34708
= 34527 34514
= 34526 1
= 34526 12545
subst 34712 6 16942 31998 34544
subst 34711 34569 34553 34603 34713
refl 34511
law 34715
subst 34710 34452 34553 34714 34716
subst 34528 34700 34641 34709 34717
subst 34528 34641 34555 34699 34718
subst 34528 34555 34529 34640 34719
subst 34528 34529 34512 34552 34720
mp 34513 34525 34721
mp 34485 34510 34722
mp 14697 4264 34723
intro 34724
gen 34725
mp 116 4264 34726
intro 34727
dne 34728
intro 34729
intro 34730
gen 34731
gen 34732
gen 34733
mp 227 34484 34734
intro 34735
+ 5 193
= 34737 0
= 193 0
imp 34738 34739
imp 217 34740
all 34741
= 4816 0
imp 34743 2602
ind 217
mp 34744 34745 20503
= 9 0
nz 8
law 34748
s 18
= 34750 1
+ 17 6
= 1 34752
addS 5 1
law 34754
refl 34737
law 34756
subst 34753 34737 9 34755 34757
subst 34751 34737 0 4264 34758
mp 34747 34749 34759
intro 34760
dne 34761
intro 34762
intro 34763
gen 34764
mp 34742 34746 34765
gen 34766
mp 219 34736 34767
intro 34768
spec 22383 1 22384
mp 108 34770 4264
mp 187 34771 4264
mp 186 20517 34772
mp 204 34773 4264
mp 15690 20505 34774
intro 34775
dne 34776
intro 34777
intro 34778
gen 34779
gen 34780
mp 215 34769 34781
intro 34782
spec 1303 1 4264
= 14801 1
= 1 133
refl 135
law 34787
subst 34786 135 17 4264 34788
subst 3185 17 135 34789 14724
= 14801 128
+ 51 13249
+ 112 193
+ 127 6
= 1 34794
= 34794 1
+ 112 313
+ 127 16942
= 34798 1
+ 51 113
+ 51 17400
= 34801 313
refl 34800
law 34803
subst 34802 113 13249 34636 34804
+ 127 313
+ 51 128
= 34806 34807
spec 29948 51 29949
spec 34808 1 34809
subst 34799 34800 34792 34805 34810
= 34794 128
refl 34793
law 34813
subst 34812 193 313 21170 34814
subst 34796 34797 34792 34811 34815
subst 34795 34793 34792 34816 34814
+ 30278 1
+ 29704 5
= 34819 1
+ 29704 1
= 34821 34807
spec 16946 112 16947
spec 34822 1 34823
subst 34820 34800 34792 34805 34824
= 14801 13
refl 740
law 34827
subst 34826 380 30278 30478 34828
subst 34785 34818 34792 34825 34829
subst 34785 34792 34793 34817 34830
subst 34791 193 5 23617 34831
subst 34785 135 17 34790 34832
mp 1264 34784 34833
intro 34834
mp 1305 4264 34835
intro 34836
gen 34837
mp 196 13789 34838
intro 34839
dne 34840
mp 1267 4264 34841
intro 34842
= 112 113
= 1 15733
refl 15725
law 34846
subst 34845 15725 17 32366 34847
subst 34844 0 1 13776 34848
subst 3978 25 5 4264 34849
mp 37 4264 34850
intro 34851
dne 34852
mp 1267 4264 34853
intro 34854
mp 192 34843 34855
intro 34856
dne 34857
mp 1267 4264 34858
intro 34859
gen 34860
mp 107 4264 34861
intro 34862
dne 34863
intro 34864
intro 34865
gen 34866
gen 34867
mp 211 34783 34868
intro 34869
imp 238 14592
all 34871
imp 206 34872
all 34873
imp 97 89
imp 34875 13707
all 34876
ind 206
mp 97 4264 13740
intro 34879
dne 34880
intro 34881
gen 34882
mp 34877 34878 34883
spec 175 1 4264
spec 174 17 34885
spec 34447 1 4264
imp 710 24892
spec 175 17 4264
spec 34888 1 34889
mp 121 34890 4264
subst 14704 193 5 23617 34891
mp 1267 4264 34892
intro 34893
mp 369 34887 34894
mp 361 34886 34895
subst 33862 193 5 23617 34896
mp 13595 4264 34897
intro 34898
gen 34899
mp 196 13789 34900
intro 34901
dne 34902
mp 14592 4264 34903
intro 34904
spec 97 6 4264
subst 14658 0 1 13776 34906
mp 14592 4264 34907
intro 34908
mp 192 34905 34909
intro 34910
dne 34911
intro 34912
gen 34913
intro 34914
gen 34915
mp 34874 34884 34916
mp 207 34870 34917
intro 34918
imp 34739 89
= 6 193
imp 34921 89
all 34922
imp 34923 89
imp 34920 34924
imp 198 34925
all 34926
imp 2602 89
= 0 193
imp 34929 89
all 34930
imp 34931 89
imp 34928 34932
ind 198
mp 2602 4264 13743
intro 34935
dne 34936
intro 34937
mp 34933 34934 34938
= 193 193
spec 34922 1 4264
refl 193
law 34942
mp 34940 34941 34943
intro 34944
intro 34945
intro 34946
gen 34947
mp 34927 34939 34948
mp 199 34919 34949
intro 34950
spec 110 1 4264
spec 109 5 34952
subst 1652 5 1 4264 15504
mp 2593 34953 34954
mp 204 20518 34955
mp 15690 20505 34956
intro 34957
intro 34958
gen 34959
gen 34960
mp 190 34951 34961
intro 34962
nz 1
law 34964
= 34737 15723
+ 1 6
= 34967 4816
= 6 0
imp 34968 34969
+ 1 168
= 34971 13
= 168 5
imp 34972 34973
all 34974
spec 46 193 4264
spec 34975 0 34976
spec 34970 5 34977
= 34752 1
= 1 15725
refl 15723
law 34981
subst 34980 15723 5 15970 34982
subst 31968 5 15723 34983 4264
+ 17 16942
= 34985 1
+ 17 313
= 34987 31978
spec 29797 51 29798
spec 34988 1 34989
subst 34986 16944 31965 31976 34990
= 34752 25
subst 34992 193 313 21170 34757
subst 34979 30929 31965 34991 34993
subst 34979 31965 7 32003 34994
subst 34979 7 15723 34984 34995
mp 34966 34978 34996
mp 34739 34965 34997
mp 89 4264 34998
intro 34999
gen 35000
mp 179 4264 35001
intro 35002
dne 35003
intro 35004
gen 35005
mp 182 34963 35006
intro 35007
spec 24922 1 4264
= 21510 193
= 1 135
refl 25
law 35012
subst 35011 25 5 4264 35013
subst 1652 5 25 35014 15504
= 21510 1
+ 51 42
s 25
= 1 21511
= 21511 1
+ 42 51
+ 13214 51
= 35022 1
+ 1 31969
spec 30930 17 30932
+ 1 20962
+ 5 30461
= 35027 8
refl 35026
law 35029
subst 35028 20962 31969 32361 35030
+ 13214 1
= 35032 29795
spec 22 17 29520
spec 35033 51 35034
subst 35023 35026 35024 35031 35035
subst 35023 35024 35017 35025 35036
s 42
= 1 35022
+ 42 0
s 35040
+ 13214 0
s 35042
= 35043 193
add0 42
law 35045
refl 35041
law 35047
subst 35044 35040 42 35046 35048
addS 42 0
law 35050
subst 35023 35041 35038 35049 35051
refl 35021
law 35053
subst 35039 35021 35038 35052 35054
= 21511 193
refl 35018
law 35057
subst 35056 25 42 13252 35058
subst 35020 35038 35021 35055 35059
subst 35020 35021 35017 35037 35060
subst 35019 35018 35017 35061 35058
+ 30278 5
= 35063 1
+ 51 135
= 35065 313
refl 31978
law 35067
subst 35066 25 42 13252 35068
= 34818 34800
spec 16946 17 16947
spec 35070 1 35071
subst 35064 31978 35017 35069 35072
= 21510 13
refl 169
law 35075
subst 35074 168 31969 32376 35076
subst 35016 31977 35017 35073 35077
subst 35016 35017 35018 35062 35078
subst 35010 25 5 35015 35079
mp 170 35009 35080
intro 35081
mp 24924 4264 35082
intro 35083
gen 35084
mp 107 4264 35085
intro 35086
dne 35087
intro 35088
gen 35089
gen 35090
mp 176 35008 35091
intro 35092
spec 130 1 4264
+ 113 5
= 35095 18
= 17401 113
= 17400 112
imp 35097 35098
= 27146 8
= 21095 5
imp 35100 35101
all 35102
spec 40 113 4264
spec 35103 17 35104
spec 35099 5 35105
+ 17400 17
= 35107 1
+ 1 13214
+ 133 5
= 1 35110
= 35110 1
+ 13514 5
= 35113 1
+ 5 13249
spec 32 112 29813
+ 17 17400
= 35117 25
refl 29795
law 35119
subst 35118 113 13249 34636 35120
+ 13514 1
+ 17 128
= 35122 35123
spec 29485 112 29486
spec 35124 1 35125
subst 35114 29795 35115 35121 35126
subst 35114 35115 35109 35116 35127
= 35110 13
refl 159
law 35130
subst 35129 135 13214 13539 35131
subst 35112 35032 35109 35128 35132
subst 35111 159 35109 35133 35131
+ 13249 5
+ 34558 17
= 35136 1
+ 1 135
+ 5 133
= 35139 8
refl 35138
law 35141
subst 35140 135 13214 13539 35142
+ 34558 1
= 35144 29956
spec 22 112 29520
spec 35145 5 35146
subst 35137 35138 35109 35143 35147
= 35107 42
refl 35095
law 35150
subst 35149 113 13249 34636 35151
subst 35108 35135 35109 35148 35152
subst 35108 35109 159 35134 35153
subst 35108 159 18 4264 35154
mp 35096 35106 35155
mp 114 35094 35156
intro 35157
mp 132 4264 35158
intro 35159
gen 35160
mp 162 4264 35161
intro 35162
dne 35163
intro 35164
gen 35165
gen 35166
gen 35167
mp 167 35093 35168
intro 35169
= 1620 146
imp 35171 89
all 35172
imp 35173 89
= 3270 1619
imp 35175 89
all 35176
imp 35177 89
+ 2508 12545
+ 1619 35179
= 35180 146
spec 35176 35179 4264
+ 12949 64
+ 3269 35183
= 35184 2399
= 1 29384
refl 553
law 35187
subst 35186 553 127 4264 35188
subst 25031 127 553 35189 25033
* 29384 5
+ 12949 35191
+ 3269 35192
* 29384 1
= 35193 35194
= 1 17400
refl 113
law 35197
subst 35196 113 17 4264 35198
subst 3185 17 113 35199 14724
= 35193 1
+ 2508 2442
+ 12833 35202
+ 64 35203
* 553 113
* 29384 17400
= 1 35206
= 35206 1
+ 5 446
* 35209 13249
+ 17 590
* 35211 34558
= 35212 1
+ 64 2508
+ 12833 2442
+ 35214 35215
+ 11595 12949
+ 1504 18258
+ 35217 35218
= 35219 1
+ 2508 35215
+ 64 35221
+ 12949 35218
+ 11595 35223
= 35224 11596
+ 12949 4955
+ 1504 21329
= 35226 35227
spec 32419 12833 32420
spec 35228 2442 35229
refl 35222
law 35231
subst 35225 35221 35203 35230 35232
+ 35217 1
= 35234 34658
spec 19898 2508 19899
spec 35235 35215 35236
subst 35220 35222 35204 35233 35237
* 5 13249
* 446 13249
+ 35239 35240
* 17 34558
* 590 34558
+ 35242 35243
= 35244 1
+ 35214 35240
+ 35217 35243
= 35247 35234
= 35243 1
+ 3140 1619
+ 12596 3269
= 35251 1
+ 12833 1619
+ 1504 3269
= 35254 4955
refl 35253
law 35256
subst 35255 1619 2442 18741 35257
+ 1 3269
= 35251 35259
refl 35250
law 35261
subst 35260 3140 12833 12844 35262
subst 35252 35253 35215 35258 35263
spec 21323 112 21324
subst 35249 35250 35215 35264 35265
refl 35246
law 35267
subst 35248 35240 35215 35266 35268
+ 1 35243
= 35244 35270
= 35242 1
+ 59 2508
+ 69 12949
= 35274 21265
refl 35273
law 35276
subst 35275 59 64 18999 35277
spec 72 112 19423
subst 35272 35273 35214 35278 35279
refl 35241
law 35281
subst 35271 35239 35214 35280 35282
subst 35245 35246 35216 35269 35283
* 35211 1
+ 70 12756
= 35285 35286
spec 19033 446 19034
spec 35287 13249 35288
subst 35213 35241 35216 35284 35289
subst 35213 35216 35204 35238 35290
* 35209 113
* 35211 17400
= 35293 35285
refl 35292
law 35295
subst 35294 113 13249 34636 35296
* 1 17400
= 35206 35298
spec 13321 5 13322
refl 35205
law 35301
subst 35299 553 35209 35300 35302
subst 35208 35292 35210 35297 35303
subst 35208 35210 35204 35291 35304
subst 35207 35205 35204 35305 35302
+ 12833 2508
+ 64 35307
+ 2442 35308
+ 1504 12949
+ 11595 35310
+ 18258 35311
= 35312 1
+ 2442 35307
+ 64 35314
+ 18258 35310
+ 11595 35316
= 35317 11596
= 35316 1
+ 2442 2508
+ 12833 35320
+ 18258 12949
+ 1504 35322
= 35323 4955
+ 18258 1
+ 1 18258
= 35325 35326
spec 15 2442 4264
spec 35327 2508 35328
refl 35321
law 35330
subst 35324 35320 35202 35329 35331
+ 18258 4955
+ 1504 35325
= 35333 35334
+ 18279 8
+ 18279 1
+ 5 35337
= 35336 35338
all 35339
spec 34 2442 4264
spec 35340 12833 35341
spec 35335 2508 35342
subst 35319 35321 35203 35332 35343
refl 35315
law 35345
subst 35318 35314 35203 35344 35346
+ 18258 11596
+ 11595 35325
= 35348 35349
spec 35340 64 35341
spec 35350 35307 35351
subst 35313 35315 35204 35347 35352
* 553 1
+ 2508 35354
+ 2442 35355
+ 18258 35192
= 35357 35325
= 35192 1
+ 64 12833
+ 2508 35360
+ 11595 1504
+ 12949 35362
= 35363 1
+ 2508 12833
+ 64 35365
+ 12949 1504
+ 11595 35367
= 35368 11596
spec 32241 12833 32242
refl 35366
law 35371
subst 35369 35365 35307 35370 35372
spec 34659 12833 34660
subst 35364 35366 35308 35373 35374
= 35192 21329
= 35191 1
* 35209 1
* 35211 5
= 35379 1
+ 59 3140
+ 69 12596
= 35382 1
+ 64 3140
+ 11595 12596
= 35385 11596
refl 35384
law 35387
subst 35386 3140 12833 12844 35388
= 35382 19437
refl 35381
law 35391
subst 35390 59 64 18999 35392
subst 35383 35384 35360 35389 35393
spec 35287 1 35288
subst 35380 35381 35360 35394 35395
= 35191 64
refl 35354
law 35398
subst 35397 553 35209 35300 35399
subst 35377 35378 35360 35396 35400
refl 35355
law 35402
subst 35376 35354 35360 35401 35403
subst 35359 35361 35308 35375 35404
refl 35356
law 35406
subst 35358 35355 35308 35405 35407
+ 1 35192
= 35193 35409
+ 1619 35355
refl 35411
law 35412
subst 35410 1619 2442 18741 35413
subst 35201 35356 35309 35408 35414
subst 35201 35309 35204 35353 35415
subst 35201 35204 35205 35306 35416
subst 35195 113 17 35200 35417
subst 35185 553 127 35190 35418
mp 35181 35182 35419
intro 35420
mp 35178 4264 35421
intro 35422
gen 35423
mp 116 4264 35424
intro 35425
dne 35426
mp 35174 4264 35427
intro 35428
gen 35429
mp 131 4264 35430
intro 35431
dne 35432
intro 35433
intro 35434
gen 35435
gen 35436
gen 35437
gen 35438
mp 158 35170 35439
intro 35440
+ 1177 1
= 35442 133
imp 35443 89
all 35444
imp 35445 89
+ 14233 1
= 35447 1177
imp 35448 89
all 35449
imp 35450 89
+ 1177 8
= 35452 133
spec 35449 8 4264
+ 14233 18
= 35455 13249
+ 29384 1
= 35455 35457
= 35455 1
+ 112 446
+ 5 35460
+ 1 35461
+ 553 113
+ 29384 17400
= 1 35464
= 35464 1
+ 35209 13249
+ 35211 34558
= 35468 1
+ 1 35460
+ 5 35470
spec 32 35460 29813
+ 446 13249
+ 5 35473
+ 590 34558
+ 17 35475
= 35476 25
= 35475 1
+ 1 1177
+ 5 14233
= 35480 8
spec 13321 112 13322
refl 35479
law 35483
subst 35481 1177 35460 35482 35484
spec 16911 1 16912
spec 13205 112 35486
subst 35478 35479 35470 35485 35487
refl 35474
law 35489
subst 35477 35473 35470 35488 35490
+ 35211 1
+ 17 1030
= 35492 35493
spec 29485 446 29486
spec 35494 13249 35495
subst 35469 35474 35471 35491 35496
subst 35469 35471 35462 35472 35497
+ 35209 113
+ 35211 17400
= 35500 35492
refl 35499
law 35502
subst 35501 113 13249 34636 35503
+ 1 17400
= 35464 35505
refl 35463
law 35507
subst 35506 553 35209 35300 35508
subst 35466 35499 35467 35504 35509
subst 35466 35467 35462 35498 35510
subst 35465 35463 35462 35511 35508
+ 35460 13
+ 127 590
+ 35514 29529
= 35515 1
+ 1 35209
+ 112 35517
+ 5 35211
+ 127 35519
= 35520 1
+ 112 35209
+ 1 35522
+ 127 35211
+ 5 35524
= 35525 8
+ 127 25
= 35527 35123
spec 29948 5 29949
spec 35528 446 35529
refl 35523
law 35531
subst 35526 35522 35461 35530 35532
spec 29957 35209 29958
subst 35521 35523 35462 35533 35534
+ 446 13
+ 112 35536
+ 590 29529
+ 127 35538
= 35539 128
= 35538 1
+ 1 553
+ 5 29384
= 35543 8
refl 35542
law 35545
subst 35544 553 35209 35300 35546
spec 13205 5 35486
subst 35541 35542 35517 35547 35548
refl 35537
law 35550
subst 35540 35536 35517 35549 35551
+ 35514 1
+ 127 1030
= 35553 35554
+ 553 1
= 35556 29945
all 35557
spec 23 112 4264
spec 35558 446 35559
spec 35555 13 35560
subst 35516 35537 35518 35552 35561
subst 35516 35518 35462 35535 35562
+ 35460 8
+ 35514 18
= 35565 35553
refl 35564
law 35567
subst 35566 8 13 29756 35568
+ 1 18
= 35455 35570
refl 35452
law 35572
subst 35571 1177 35460 35482 35573
subst 35459 35564 35513 35569 35574
subst 35459 35513 35462 35563 35575
subst 35459 35462 35463 35512 35576
subst 35458 113 17 35200 35577
subst 35456 553 127 35190 35578
mp 35453 35454 35579
intro 35580
mp 35451 4264 35581
intro 35582
gen 35583
mp 116 4264 35584
intro 35585
dne 35586
mp 35446 4264 35587
intro 35588
gen 35589
mp 131 4264 35590
intro 35591
dne 35592
intro 35593
intro 35594
gen 35595
gen 35596
gen 35597
gen 35598
mp 145 35441 35599
intro 35600
= 17402 17
spec 24906 8 4264
+ 446 18
= 35604 1
= 35604 13
= 1 21095
subst 35607 17400 112 4264 27266
subst 14132 112 17400 35608 14134
+ 1 34558
+ 21095 5
= 1 35611
= 35611 1
+ 27435 5
= 35614 1
+ 5 12929
spec 32 127 29813
+ 17 553
= 35618 25
spec 13015 1 13016
refl 29956
law 35621
subst 35619 128 12929 35620 35622
+ 27435 1
+ 17 4828
= 35624 35625
spec 29485 127 29486
spec 35626 1 35627
subst 35615 29956 35616 35623 35628
subst 35615 35616 35610 35617 35629
= 35611 13
spec 13015 5 13016
refl 17401
law 35633
subst 35631 17400 34558 35632 35634
subst 35613 35144 35610 35630 35635
subst 35612 17401 35610 35636 35634
+ 127 13
+ 446 29529
= 35639 1
+ 5 21095
= 35641 8
refl 35505
law 35643
subst 35642 17400 34558 35632 35644
spec 13206 1 13207
spec 29947 5 35646
subst 35640 35505 35610 35645 35647
= 35604 4828
refl 17402
law 35650
subst 35649 8 13 29756 35651
subst 35605 35638 35610 35648 35652
subst 35605 35610 17401 35637 35653
subst 35606 17400 112 35609 35654
subst 35605 113 17 35200 35655
mp 35602 35603 35656
intro 35657
mp 24908 4264 35658
intro 35659
gen 35660
mp 116 4264 35661
intro 35662
dne 35663
mp 29073 4264 35664
intro 35665
gen 35666
mp 116 4264 35667
intro 35668
dne 35669
intro 35670
intro 35671
gen 35672
gen 35673
gen 35674
mp 126 35601 35675
intro 35676
= 15723 1
spec 106 0 4264
= 15725 1
subst 35680 5 1 4264 15970
mp 35678 35679 35681
intro 35682
intro 35683
gen 35684
gen 35685
mp 111 35677 35686
intro 35687
= 21151 193
spec 100 51 4264
= 1 6
subst 35691 193 313 21170 34943
subst 21155 313 193 35692 21153
mp 35689 35690 35693
intro 35694
gen 35695
mp 103 35688 35696
intro 35697
spec 95 1 4264
spec 3 1 4264
mp 3 35699 35700
intro 35701
gen 35702
mp 98 35698 35703
intro 35704
= 4816 1
spec 90 0 4264
mp 35706 35707 21160
intro 35708
gen 35709
mp 93 35705 35710
intro 35711
* 69 193
* 17 221
= 35713 35714
imp 84 35715
all 35716
* 1 0
* 5 35718
= 2604 35719
ind 84
* 69 0
= 35722 1
= 24538 70
= 1 23566
mul0 1
law 35726
refl 35718
law 35728
subst 35725 35718 0 35727 35729
refl 23566
law 35731
subst 35724 0 35718 35730 35732
= 1 24538
mul0 5
law 35735
subst 35734 23566 0 35736 35732
subst 13734 23566 35719 35733 35737
mul0 59
law 35739
subst 35723 0 35719 35738 35740
mp 35720 35721 35741
* 430 6
= 35743 1
+ 82 69
* 430 5
+ 35746 430
= 35747 1
+ 83 69
+ 32660 430
= 35750 1
+ 59 5
* 17 35752
+ 69 17
* 112 35754
= 35755 335
= 1 34532
mulS 5 1
law 35758
refl 221
law 35760
subst 35757 221 35752 35759 35761
refl 35753
law 35763
subst 35756 35752 221 35762 35764
= 1 35755
* 112 1537
+ 32660 335
= 35767 35768
spec 30336 59 30337
spec 35769 5 35770
subst 35766 35753 35749 35771 35764
subst 35751 35753 35714 35765 35772
= 35747 31774
refl 35745
law 35775
subst 35774 82 83 4264 35776
subst 35748 35749 35714 35773 35777
mulS 69 1
law 35779
subst 35744 35745 35714 35778 35780
intro 35781
gen 35782
mp 35717 35742 35783
gen 35784
gen 35785
mp 87 35712 35786
intro 35787
* 16045 5
= 35789 1
* 1 18
* 5 16045
= 35792 1
+ 12817 64
+ 2508 11595
= 35795 1
+ 70 64
+ 148 11595
= 35798 1486
spec 66 1 4264
spec 65 5 35800
refl 35797
law 35802
subst 35799 64 59 35801 35803
= 35795 34612
spec 65 17 35800
refl 35794
law 35807
subst 35805 12817 70 35806 35808
subst 35796 35797 77 35804 35809
* 5 113
+ 2508 59
= 35811 35812
spec 73 17 29617
spec 35813 5 35814
subst 35793 35794 77 35810 35815
* 16045 1
* 1 16045
= 35817 35818
spec 66 18 4264
spec 35819 1 35820
subst 35790 35791 77 35816 35821
gen 35822
gen 35823
gen 35824
mp 81 35788 35825
intro 35826
* 17 34737
+ 69 220
= 35828 35829
imp 72 35830
all 35831
* 5 4816
+ 59 23566
= 35833 35834
ind 72
* 17 15723
= 35837 1
= 69 1
+ 59 0
+ 69 0
= 35841 1537
refl 35840
law 35843
subst 35842 0 23566 35737 35844
= 1 35841
add0 59
law 35847
subst 35846 35840 59 35848 35844
subst 35839 35840 35834 35845 35849
= 35837 70
refl 35833
law 35852
subst 35851 4816 1 21160 35853
subst 35838 59 35834 35850 35854
mp 35835 35836 35855
* 112 34752
= 35857 1
* 17 9
* 112 34750
= 35860 1
+ 68 17
* 112 18
+ 35863 112
= 35864 1
+ 71 17
+ 430 148
+ 35867 112
= 35868 1
+ 70 17
+ 69 35870
+ 148 112
+ 430 35872
= 35873 1473
mulS 17 1
law 35875
subst 34453 220 35870 35876 34455
refl 35871
law 35878
subst 35874 35870 220 35877 35879
+ 35867 1
+ 430 1486
= 35881 35882
+ 12563 1
+ 1438 8
= 35884 35885
all 35886
spec 23 69 4264
spec 35887 70 35888
spec 35883 17 35889
subst 35869 35871 35829 35880 35890
= 35864 13249
refl 35862
law 35893
subst 35892 68 71 4264 35894
subst 35865 35866 35829 35891 35895
mulS 17 8
law 35897
subst 35861 35862 35829 35896 35898
= 35857 335
refl 35828
law 35901
subst 35900 34737 9 34755 35902
subst 35858 35859 35829 35899 35903
intro 35904
gen 35905
mp 35832 35856 35906
gen 35907
gen 35908
mp 75 35827 35909
intro 35910
= 221 33512
imp 65 35912
all 35913
= 35718 48
ind 65
= 23566 1
* 0 5
= 1 35918
spec 49 1 4264
refl 48
law 35921
subst 35919 48 0 35920 35922
subst 35917 0 48 35923 35727
mp 35915 35916 35924
= 34532 1
= 35754 1
+ 64 5
= 1 26834
spec 62 1 4264
spec 61 5 35930
refl 33512
law 35932
subst 35929 33512 35928 35931 35933
= 35754 42
refl 35752
law 35936
subst 35935 59 64 4264 35937
subst 35927 35928 33512 35934 35938
subst 35926 35752 33512 35939 35759
intro 35940
gen 35941
mp 35914 35925 35942
gen 35943
mp 67 35911 35944
intro 35945
* 6 193
+ 221 193
= 35947 35948
imp 61 35949
all 35950
+ 35718 0
= 33630 35952
ind 61
= 33634 1
+ 23566 0
= 1 35956
add0 35718
law 35958
refl 35952
law 35960
subst 35957 35952 35718 35959 35961
subst 13734 35718 35952 35962 35730
subst 35955 0 35952 35963 33638
mp 35953 35954 35964
* 168 6
= 35966 1
+ 278 168
= 35968 1
+ 60 6
+ 69 5
+ 35971 168
= 35972 1
+ 60 5
s 35974
+ 35971 17
s 35976
= 35977 1
+ 35752 1
s 35979
+ 35754 5
s 35981
= 35982 1
+ 35752 193
+ 35754 6
= 35985 34967
refl 35984
law 35987
subst 35986 35752 221 35762 35988
= 1 35985
addS 35752 1
law 35991
subst 35990 35984 35980 35992 35988
subst 35983 35984 35948 35989 35993
= 35977 193
+ 35971 1
+ 1537 5
= 35996 35997
+ 523 1
+ 1473 5
= 35999 36000
all 36001
spec 29 59 4264
spec 36002 1 36003
spec 35998 5 36004
refl 35975
law 36006
subst 35995 35974 35979 36005 36007
subst 35978 35980 35948 35994 36008
addS 60 5
law 36010
subst 35973 35975 35948 36009 36011
= 35968 34971
subst 36013 58 60 4264 33754
subst 35969 35970 35948 36012 36014
mulS 6 1
law 36016
subst 35967 33752 35948 36015 36017
intro 36018
gen 36019
mp 35951 35965 36020
gen 36021
mp 63 35946 36022
intro 36023
* 51 193
= 36025 193
imp 56 36026
all 36027
* 51 0
= 36029 0
ind 56
mul0 51
law 36032
mp 36030 36031 36033
* 51 6
= 36035 1
+ 55 51
+ 244 51
= 36038 1
+ 55 0
s 36040
+ 244 0
s 36042
= 36043 1
s 55
= 245 193
refl 36045
law 36047
subst 36046 55 1 4264 36048
= 36043 193
add0 55
law 36051
refl 36041
law 36053
subst 36050 36040 55 36052 36054
subst 36044 36045 193 36049 36055
addS 55 0
law 36057
subst 36039 36041 193 36056 36058
mulS 51 1
law 36060
subst 36036 36037 193 36059 36061
intro 36062
gen 36063
mp 36028 36034 36064
mp 57 36024 36065
intro 36066
= 3979 1
+ 35718 1
+ 23566 5
= 36070 1
= 36070 13
refl 36069
law 36073
subst 36072 35718 0 35727 36074
subst 36071 2 1 35700 36075
mulS 1 0
law 36077
subst 36068 36069 1 36076 36078
gen 36079
mp 54 36067 36080
intro 36081
* 0 193
= 36083 0
imp 49 36084
all 36085
* 0 0
= 36087 0
ind 49
mul0 0
law 36090
mp 36088 36089 36091
* 0 6
= 36093 1
+ 48 0
+ 35918 0
= 36096 1
add0 48
law 36098
subst 36097 48 0 4264 36099
mulS 0 1
law 36101
subst 36094 36095 0 36100 36102
intro 36103
gen 36104
mp 36086 36092 36105
mp 50 36082 36106
intro 36107
= 113 25
imp 36109 14697
= 128 8
imp 36111 12582
all 36112
spec 40 17 4264
spec 36113 5 36114
spec 36110 1 36115
= 135 1
= 13214 1
spec 14 5 21152
subst 36118 13 8 36119 4264
subst 36117 42 8 36120 13252
mp 36 36116 36121
intro 36122
gen 36123
gen 36124
gen 36125
mp 47 36108 36126
intro 36127
+ 17 193
= 36129 34737
imp 36130 37
imp 38 36131
all 36132
= 15723 4816
imp 36134 104
ind 38
subst 35680 4816 1 21160 4264
subst 1455 15723 1 36137 34983
intro 36138
mp 36135 36136 36139
= 35018 9
inj 25 8
law 36142
+ 112 6
= 36144 1
subst 36145 34737 9 34755 4264
= 1 36144
addS 17 1
law 36148
refl 36129
law 36150
subst 36147 36129 35018 36149 36151
subst 35020 36129 9 36146 36152
mp 36141 36143 36153
mp 36 4264 36154
intro 36155
intro 36156
gen 36157
mp 36133 36140 36158
gen 36159
gen 36160
mp 41 36128 36161
intro 36162
+ 112 18
= 36164 1
+ 16045 5
= 36166 1
+ 29529 1
+ 17 112
+ 36169 1
= 36170 30203
spec 29485 17 29486
spec 36171 1 36172
= 36166 13
spec 13250 5 13251
refl 19
law 36176
subst 36174 18 29529 36175 36177
subst 36167 36168 31 36173 36178
= 1 36166
+ 16045 1
= 36181 30202
spec 17404 5 17405
spec 36182 1 36183
subst 36180 19 20 36184 36177
subst 36165 19 31 36179 36185
gen 36186
gen 36187
gen 36188
mp 35 36163 36189
intro 36190
+ 17 13
+ 135 17
= 1 36193
spec 17404 1 17405
spec 29484 5 36195
refl 26
law 36197
subst 36194 26 36192 36196 36198
= 36164 113
refl 20
law 36201
subst 36200 8 13 29756 36202
subst 36165 36192 26 36199 36203
subst 36167 20 26 36204 36184
gen 36205
gen 36206
gen 36207
mp 30 36191 36208
intro 36209
+ 18 193
+ 17 34737
= 36211 36212
imp 21 36213
all 36214
+ 8 0
+ 5 4816
= 36216 36217
ind 21
+ 18 0
= 36220 1
= 18 25
= 1 15723
refl 4816
law 36224
subst 36223 4816 1 21160 36225
subst 36222 1 4816 36226 15529
add0 8
law 36228
subst 36221 8 36217 36227 36229
mp 36218 36219 36230
+ 16045 6
= 36232 1
s 19
s 36166
= 36235 1
s 20
s 36164
= 36238 1
+ 17 9
+ 112 34750
= 36241 113
refl 36240
law 36243
subst 36242 9 34737 34758 36244
= 1 36241
addS 17 8
law 36247
subst 36246 36240 36237 36248 36244
subst 36239 36240 36212 36245 36249
= 36235 193
refl 36234
law 36252
subst 36251 19 20 4264 36253
subst 36236 36237 36212 36250 36254
addS 18 1
law 36256
subst 36233 36234 36212 36255 36257
intro 36258
gen 36259
mp 36215 36231 36260
gen 36261
gen 36262
mp 24 36210 36263
intro 36264
= 34737 31960
imp 14 36266
all 36267
= 4816 2
ind 14
= 1 20089
refl 2
law 36272
subst 36271 2 1 35700 36273
subst 35678 1 2 36274 21160
mp 36269 36270 36275
s 13
= 1 31963
spec 11 1 4264
spec 10 5 36279
subst 36278 31960 36277 36280 32009
= 34750 193
refl 9
law 36283
subst 36282 8 13 4264 36284
subst 34751 36277 31960 36281 36285
subst 34979 9 31960 36286 34755
intro 36287
gen 36288
mp 36268 36276 36289
gen 36290
mp 16 36265 36291
intro 36292
+ 6 193
s 34737
= 36294 36295
imp 10 36296
all 36297
+ 193 0
= 36299 21156
ind 10
+ 6 0
= 36302 1
subst 34921 1 4816 36226 34943
add0 193
law 36305
subst 36303 193 21156 36304 36306
mp 36300 36301 36307
+ 168 6
= 36309 1
s 7
s 31966
= 36312 1
s 9
s 34750
= 36315 193
refl 36314
law 36317
subst 36316 9 34737 34758 36318
= 36312 193
refl 36311
law 36321
subst 36320 7 9 4264 36322
subst 36313 36314 36295 36319 36323
addS 6 1
law 36325
subst 36310 36311 36295 36324 36326
intro 36327
gen 36328
mp 36298 36308 36329
gen 36330
mp 12 36293 36331
intro 36332
+ 0 193
= 36334 193
imp 3 36335
all 36336
+ 0 0
= 36338 0
ind 3
mp 36339 36340 15625
+ 0 6
= 36342 1
s 2
s 20089
= 36345 193
refl 36344
law 36347
subst 36346 2 1 4264 36348
addS 0 1
law 36350
subst 36343 36344 193 36349 36351
intro 36352
gen 36353
mp 36337 36341 36354
mp 4 36333 36355"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 1 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n0) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ ((n0 * n1) + n2)) + n8) = ((n0 * n3) + n4)) → False)) → False) → (n5 = 0)) → ((((∀ n8 : Nat, (((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = ((n0 * n1) + n2)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = ((n0 * n3) + n4)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n5) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n4) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n4 + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n4 + n8) = n2) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n3 + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n3 + n8) = n1) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n5 + (n0 * n8)) = ((n6 * n7) + (n0 * n9))) → False)) → False) → False)) → False))))))))))))))) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((((n4 * n5) + n10) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n4 = 0) → (n6 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((((n4 * n6) + n10) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n1) + n10) = n2) → False)) → False) → (n7 = 0)) → ((((∀ n10 : Nat, (((n2 + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n2 + n10) = n1) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n7) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n6) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n6 + n10) = n5) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n6 + n10) = n5) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n5) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n3) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n12) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n0)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n15) + n22) = (Nat.succ ((Nat.succ n12) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n12) * n21))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n15 = 0) → (n16 = 0)) → ((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n15) → False)) → False) → ((∀ n20 : Nat, (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = n15) → False)) → False) → ((((n15 * n16) + n20) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((((n15 = 0) → (n17 = 0)) → ((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n15) → False)) → False) → ((∀ n20 : Nat, (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = n15) → False)) → False) → ((((n15 * n17) + n20) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((((n0 = 0) → (n18 = n16)) → ((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n0) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n0) → False)) → False) → (((∀ n20 : Nat, ((((n0 * n20) + n18) = n16) → False)) → False) → False)) → False)) → False)) → False) → (((((((n0 = 0) → (n19 = n17)) → ((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n0) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n0) → False)) → False) → (((∀ n20 : Nat, ((((n0 * n20) + n19) = n17) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n19) → False)) → False) → (n14 = 0)) → ((((∀ n20 : Nat, (((n19 + n20) = n18) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n19 + n20) = n18) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n18) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n18) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n18) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n19) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n19) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n19) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n14) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n7 + (n0 * n10)) = ((n8 * n9) + (n0 * n11))) → False)) → False) → False)) → False))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n2) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n0)) → ((((∃ n8 : Nat, (((Nat.succ ((n0 * n1) + n2)) + n8) = ((n0 * n3) + n4))) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = ((n0 * n1) + n2))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = ((n0 * n3) + n4))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n5) = n9))))))))))) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n4)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n4 + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n4 + n8) = n2) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) → ((((∃ n8 : Nat, (((Nat.succ n1) + n8) = n3)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n3 + n8) = n1)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n3 + n8) = n1) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n5 + (n0 * n8)) = ((n6 * n7) + (n0 * n9)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) ∧ (((n4 * n5) + n10) = n1))))) → ((((n4 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) ∧ (((n4 * n6) + n10) = n2))))) → ((((∃ n10 : Nat, (((Nat.succ n1) + n10) = n2)) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((n2 + n10) = n1)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n2 + n10) = n1) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n7) = n11))))))))))) → ((((∃ n10 : Nat, (((Nat.succ n5) + n10) = n6)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n6 + n10) = n5)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n6 + n10) = n5) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n5)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n3)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n12)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n0)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n0))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n15) + n22) = (Nat.succ ((Nat.succ n12) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n12) * n21))) + n15)))))))) ∧ ((((n15 = 0) → (n16 = 0)) ∧ ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n15)) → (∃ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n20) + n21) = n15)) ∧ (((n15 * n16) + n20) = n1))))) ∧ ((((n15 = 0) → (n17 = 0)) ∧ ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n15)) → (∃ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n20) + n21) = n15)) ∧ (((n15 * n17) + n20) = n2))))) ∧ ((((n0 = 0) → (n18 = n16)) ∧ ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n0)) → ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n0)) ∧ (∃ n20 : Nat, (((n0 * n20) + n18) = n16))))) ∧ ((((n0 = 0) → (n19 = n17)) ∧ ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n0)) → ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n0)) ∧ (∃ n20 : Nat, (((n0 * n20) + n19) = n17))))) ∧ (((∃ n20 : Nat, (((Nat.succ n18) + n20) = n19)) → (n14 = 0)) ∧ ((∃ n20 : Nat, ((n19 + n20) = n18)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n19 + n20) = n18) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n18)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n18) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n18) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n19)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n19) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n19) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n14) = n21))))))))))))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n7 + (n0 * n10)) = ((n8 * n9) + (n0 * n11))))))))))))))))))))))) :=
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
