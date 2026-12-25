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
  peanis_table% "v n6
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n4
* 11 11
+ 12 4
= 10 13
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
* 4 4
+ 21 4
+ 22 11
= 10 23
imp 20 24
imp 25 6
imp 15 26
imp 27 6
s 11
+ 29 2
v n3
= 30 31
imp 32 6
all 33
imp 34 6
v n2
* 36 36
+ 37 31
= 2 38
imp 35 39
+ 31 2
= 41 11
imp 42 6
all 43
imp 44 6
* 31 31
+ 46 31
+ 47 36
= 2 48
imp 45 49
imp 50 6
imp 40 51
imp 52 6
= 10 2
= 4 31
= 11 36
imp 56 6
imp 55 57
imp 58 6
imp 54 59
imp 59 54
imp 61 6
imp 60 62
imp 63 6
imp 53 64
imp 28 65
all 66
all 67
all 68
all 69
all 70
all 71"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 1 0
imp 168 83
s 1
= 5 170
imp 171 83
all 172
imp 173 83
imp 169 174
all 175
imp 102 83
= 8 17
imp 178 83
all 179
imp 180 83
imp 177 181
all 182
all 183
imp 98 83
= 154 5
imp 186 83
all 187
imp 188 83
imp 185 189
imp 102 190
all 191
all 192
imp 181 98
imp 102 194
all 195
all 196
= 7 17
imp 198 83
all 199
imp 200 83
imp 177 201
all 202
all 203
imp 189 83
imp 205 181
all 206
all 207
* 17 17
+ 209 1
= 210 106
imp 211 83
all 212
imp 213 83
* 5 5
+ 215 1
= 216 106
imp 217 83
all 218
imp 219 83
s 106
+ 221 1
* 6 6
= 222 223
imp 224 83
all 225
imp 226 83
imp 227 83
imp 220 228
imp 229 83
imp 230 102
imp 214 231
all 232
all 233
all 234
* 153 153
= 222 236
imp 237 83
all 238
imp 239 83
imp 240 83
imp 214 241
imp 242 83
imp 230 98
imp 243 244
all 245
all 246
all 247
= 222 17
imp 249 83
all 250
imp 251 83
+ 215 17
= 1 253
imp 252 254
= 25 106
imp 256 83
all 257
imp 258 83
+ 209 17
+ 260 5
= 1 261
imp 259 262
imp 263 83
imp 255 264
imp 265 83
* 106 106
+ 267 1
= 268 5
imp 269 83
all 270
imp 271 83
* 221 221
= 7 273
imp 274 83
all 275
imp 276 83
imp 277 83
imp 272 278
imp 279 83
imp 259 280
imp 266 281
all 282
all 283
all 284
= 210 5
imp 286 83
all 287
imp 288 83
= 7 236
imp 290 83
all 291
imp 292 83
imp 293 83
imp 289 294
imp 295 83
imp 252 296
imp 266 297
all 298
all 299
all 300
v n5
s 302
+ 303 1
= 304 121
imp 305 83
all 306
imp 307 83
+ 267 121
= 1 309
imp 308 310
= 122 302
imp 312 83
all 313
imp 314 83
* 121 121
+ 316 121
+ 317 106
= 1 318
imp 315 319
imp 320 83
imp 311 321
imp 322 83
= 121 17
= 106 5
imp 325 83
imp 324 326
imp 327 83
imp 266 328
imp 323 329
all 330
all 331
all 332
all 333
all 334
s 121
+ 336 1
= 337 106
imp 338 83
all 339
imp 340 83
+ 209 106
= 5 342
imp 341 343
= 107 121
imp 345 83
all 346
imp 347 83
+ 267 106
+ 349 17
= 5 350
imp 348 351
imp 352 83
imp 344 353
imp 354 83
= 1 342
imp 341 356
= 1 350
imp 348 358
imp 359 83
imp 357 360
imp 361 83
imp 362 98
imp 355 363
all 364
all 365
all 366
all 367
= 302 106
imp 324 83
imp 369 370
imp 371 83
imp 372 98
imp 98 372
hyp
v n6
s 376
+ 377 1
= 378 302
imp 379 83
all 380
imp 381 83
+ 316 302
= 5 383
imp 382 384
+ 302 1
= 386 376
imp 387 83
all 388
imp 389 83
* 302 302
+ 391 302
+ 392 121
= 5 393
imp 390 394
imp 395 83
imp 385 396
imp 397 83
v n7
s 399
+ 400 1
= 401 376
imp 402 83
all 403
imp 404 83
+ 391 376
= 1 406
imp 405 407
+ 376 1
= 409 399
imp 410 83
all 411
imp 412 83
* 376 376
+ 414 376
+ 415 302
= 1 416
imp 413 417
imp 418 83
imp 408 419
imp 420 83
= 376 121
imp 369 83
imp 422 423
imp 424 83
imp 323 425
imp 421 426
v n8
s 428
+ 429 1
= 430 399
imp 431 83
all 432
imp 433 83
+ 414 399
= 1 435
imp 434 436
+ 399 1
= 438 428
imp 439 83
all 440
imp 441 83
* 399 399
+ 443 399
+ 444 376
= 1 445
imp 442 446
imp 447 83
imp 437 448
imp 449 83
= 378 17
imp 451 83
all 452
imp 453 83
+ 215 302
= 1 455
imp 454 456
= 25 376
imp 458 83
all 459
imp 460 83
+ 392 5
= 1 462
imp 461 463
imp 464 83
imp 457 465
imp 466 83
= 399 302
= 376 5
imp 469 83
imp 468 470
imp 471 83
imp 467 472
imp 450 473
all 474
v n9
s 476
+ 477 1
= 478 428
imp 479 83
all 480
imp 481 83
+ 443 428
= 1 483
imp 482 484
+ 428 1
= 486 476
imp 487 83
all 488
imp 489 83
* 428 428
+ 491 428
+ 492 399
= 1 493
imp 490 494
imp 495 83
imp 485 496
imp 497 83
= 428 17
= 399 5
imp 500 83
imp 499 501
imp 502 83
imp 266 503
imp 498 504
all 505
all 506
v n10
s 508
+ 509 1
= 510 121
imp 511 83
all 512
imp 513 83
+ 267 476
= 1 515
imp 514 516
= 122 508
imp 518 83
all 519
imp 520 83
* 476 476
+ 522 476
+ 523 106
= 1 524
imp 521 525
imp 526 83
imp 517 527
imp 528 83
= 476 17
imp 530 326
imp 531 83
imp 266 532
imp 529 533
all 534
all 535
all 536
spec 334 302 375
spec 537 121 538
spec 507 106 539
spec 475 17 540
spec 427 5 541
mp 398 542 375
= 1 17
refl 5
law 545
subst 544 5 1 375 546
subst 323 1 5 547 375
mp 355 543 548
intro 549
mp 374 375 550
= 1 383
imp 382 552
= 1 393
imp 390 554
imp 555 83
imp 553 556
imp 557 83
= 17 406
imp 405 559
= 17 416
imp 413 561
imp 562 83
imp 560 563
imp 564 83
= 17 1
imp 421 566
imp 565 567
= 5 435
imp 434 569
= 5 445
imp 442 571
imp 572 83
imp 570 573
imp 574 83
imp 450 98
imp 575 576
all 577
= 478 106
imp 579 83
all 580
imp 581 83
+ 209 428
= 5 583
imp 582 584
= 107 476
imp 586 83
all 587
imp 588 83
+ 492 17
= 5 590
imp 589 591
imp 592 83
imp 585 593
imp 594 83
= 1 583
imp 582 596
= 1 590
imp 589 598
imp 599 83
imp 597 600
imp 601 83
imp 602 98
imp 595 603
all 604
all 605
spec 367 302 375
spec 606 121 607
spec 578 5 608
spec 568 1 609
mp 398 610 375
= 401 5
imp 612 83
all 613
imp 614 83
* 1 1
+ 616 376
= 5 617
imp 615 618
= 8 399
imp 620 83
all 621
imp 622 83
+ 415 1
= 5 624
imp 623 625
imp 626 83
imp 619 627
imp 628 83
= 1 302
refl 121
law 631
subst 630 121 17 375 632
= 7 121
imp 634 83
all 635
imp 636 83
= 5 268
imp 637 638
= 122 5
imp 640 83
all 641
imp 642 83
+ 616 1
+ 644 106
= 5 645
imp 643 646
imp 647 83
imp 639 648
imp 649 83
= 1 376
refl 302
law 652
subst 651 302 106 375 653
subst 650 106 302 654 375
subst 629 17 121 633 655
mp 558 611 656
intro 657
mp 324 375 375
intro 659
intro 660
mp 371 375 661
intro 662
dne 663
mp 324 658 664
intro 665
mp 369 375 375
intro 667
intro 668
mp 371 375 669
intro 670
dne 671
mp 369 666 672
intro 673
mp 372 674 375
intro 675
mp 373 551 676
intro 677
intro 678
intro 679
gen 680
gen 681
gen 682
gen 683
gen 684
gen 685
intro 686
imp 341 83
= 1 5
mp 359 375 375
intro 690
intro 691
mp 361 375 692
intro 693
dne 694
mp 348 695 375
refl 1
law 697
subst 689 1 350 696 698
mp 352 375 375
intro 700
intro 701
mp 354 375 702
intro 703
dne 704
mp 348 705 375
subst 566 350 1 699 706
intro 707
= 304 5
imp 709 83
all 710
imp 711 83
imp 712 83
= 8 302
imp 714 83
all 715
imp 716 83
imp 713 717
spec 207 106 375
spec 718 17 719
mp 688 720 375
mp 348 708 721
mp 98 375 722
intro 723
mp 357 375 375
intro 725
intro 726
mp 361 375 727
intro 728
dne 729
mp 341 730 375
subst 689 1 342 731 698
mp 344 375 375
intro 733
intro 734
mp 354 375 735
intro 736
dne 737
mp 341 738 375
subst 566 342 1 732 739
mp 98 375 740
intro 741
mp 688 724 742
intro 743
dne 744
intro 745
intro 746
gen 747
gen 748
gen 749
gen 750
mp 368 687 751
intro 752
imp 308 83
imp 252 83
+ 317 5
= 318 756
+ 1 121
= 758 42
imp 759 324
+ 1 302
= 761 13
= 302 5
imp 762 763
all 764
spec 46 106 375
spec 765 5 766
spec 760 317 767
= 393 1
+ 644 17
+ 392 17
= 770 771
= 1 106
refl 17
law 774
subst 773 17 121 633 775
refl 756
law 777
subst 772 121 17 776 778
mp 263 375 375
intro 780
intro 781
mp 265 375 782
intro 783
dne 784
mp 259 785 375
subst 98 261 756 779 786
mp 320 375 375
intro 788
intro 789
mp 322 375 790
intro 791
dne 792
mp 315 793 375
subst 689 1 318 794 698
subst 769 1 756 787 795
mp 757 768 796
mp 325 659 797
intro 798
intro 799
+ 391 1
= 801 5
imp 802 83
all 803
imp 804 83
* 303 303
= 7 806
imp 807 83
all 808
imp 809 83
imp 810 83
imp 805 811
imp 812 83
+ 414 1
= 814 17
imp 815 83
all 816
imp 817 83
* 377 377
= 154 819
imp 820 83
all 821
imp 822 83
imp 823 83
imp 818 824
imp 825 83
= 216 17
imp 827 83
all 828
imp 829 83
= 154 223
imp 831 83
all 832
imp 833 83
imp 834 83
imp 830 835
imp 836 83
= 302 1
imp 837 838
imp 826 839
spec 247 1 375
spec 246 121 841
spec 840 17 842
= 814 5
imp 844 83
all 845
imp 846 83
= 7 819
imp 848 83
all 849
imp 850 83
imp 851 83
imp 847 852
imp 853 83
imp 390 854
imp 558 855
= 401 17
imp 857 83
all 858
imp 859 83
+ 215 376
= 1 861
imp 860 862
= 25 399
imp 864 83
all 865
imp 866 83
+ 415 5
= 1 868
imp 867 869
imp 870 83
imp 863 871
imp 872 83
+ 443 1
= 874 5
imp 875 83
all 876
imp 877 83
* 400 400
= 7 879
imp 880 83
all 881
imp 882 83
imp 883 83
imp 878 884
imp 885 83
imp 867 886
imp 873 887
all 888
spec 284 121 375
spec 889 106 890
spec 856 1 891
mp 323 892 375
mp 315 893 375
mp 813 843 894
+ 316 1
= 896 5
imp 897 83
all 898
imp 899 83
* 336 336
= 7 901
imp 902 83
all 903
imp 904 83
imp 905 83
imp 900 906
imp 907 83
imp 348 908
imp 362 909
= 304 17
imp 911 83
all 912
imp 913 83
+ 215 121
= 1 915
imp 914 916
= 25 302
imp 918 83
all 919
imp 920 83
= 1 756
imp 921 922
imp 923 83
imp 917 924
imp 925 83
imp 921 813
imp 926 927
all 928
spec 284 17 375
spec 929 5 930
spec 910 1 931
mp 266 932 375
mp 259 933 375
mp 280 895 934
mp 324 800 935
intro 936
= 337 5
imp 938 83
all 939
imp 940 83
imp 941 83
= 8 121
imp 943 83
all 944
imp 945 83
imp 942 946
spec 207 17 375
spec 947 5 948
mp 755 949 375
mp 259 937 950
mp 328 375 951
intro 952
= 121 5
+ 121 106
= 17 955
= 222 106
imp 957 83
all 958
imp 959 83
spec 166 17 375
imp 115 941
imp 341 962
imp 102 712
imp 914 964
all 965
spec 119 153 375
spec 966 5 967
spec 963 17 968
mp 252 969 375
= 409 5
imp 971 83
all 972
imp 973 83
subst 773 17 955 375 775
= 955 955
+ 302 121
= 386 977
imp 978 83
spec 979 106 375
refl 955
law 981
mp 976 980 982
intro 983
subst 974 955 17 975 984
subst 946 121 5 375 985
mp 259 970 986
mp 960 961 987
intro 988
dne 989
intro 990
+ 316 17
+ 316 955
= 992 993
+ 1 106
+ 1 977
= 995 996
= 106 977
imp 997 998
= 758 13
imp 1000 954
all 1001
spec 46 17 375
spec 1002 955 1003
spec 999 316 1004
+ 391 106
= 1006 1
= 342 1
+ 121 316
+ 106 1009
+ 391 977
= 1 1011
= 1011 1
+ 106 121
+ 316 1014
+ 121 302
+ 391 1016
= 1017 1
+ 106 317
+ 121 392
= 1020 122
+ 1 391
= 801 1022
spec 15 316 375
spec 1023 121 1024
refl 1019
law 1026
subst 1021 317 1009 1025 1027
+ 391 122
+ 121 801
= 1029 1030
+ 414 8
+ 5 814
= 1032 1033
all 1034
spec 34 316 375
spec 1035 106 1036
spec 1031 121 1037
subst 1018 1019 1010 1028 1038
= 1011 801
= 386 761
spec 15 121 375
spec 1041 106 1042
refl 993
law 1044
subst 1040 955 1014 1043 1045
subst 1013 1015 1010 1039 1046
subst 1012 993 1010 1047 1045
+ 1009 106
+ 302 391
+ 1050 121
= 1051 1
+ 106 316
+ 121 1053
+ 302 122
+ 121 386
= 1055 1056
+ 376 8
+ 5 409
= 1058 1059
all 1060
spec 34 121 375
spec 1061 106 1062
spec 1057 316 1063
+ 316 106
+ 121 1065
+ 391 121
+ 302 1067
= 1068 386
spec 1023 106 1024
refl 1066
law 1071
subst 1069 1065 1053 1070 1072
+ 1050 1
+ 302 801
= 1074 1075
+ 376 5
+ 1077 1
= 1078 1058
all 1079
spec 23 121 375
spec 1080 316 1081
spec 1076 106 1082
subst 1052 1066 1054 1073 1083
subst 1052 1054 1010 1064 1084
= 393 758
refl 318
law 1087
subst 1086 317 1009 1025 1088
subst 769 1049 1010 1085 1089
subst 769 1010 993 1048 1090
subst 98 318 993 1091 794
mp 255 375 375
intro 1093
intro 1094
mp 265 375 1095
intro 1096
dne 1097
mp 252 1098 375
subst 689 1 253 1099 698
subst 1008 1 993 1092 1100
+ 616 106
= 1102 342
subst 630 121 5 375 632
refl 253
law 1105
subst 1103 5 121 1104 1106
subst 1007 253 993 1101 1107
mp 994 1005 1108
mp 956 991 1109
intro 1110
spec 840 5 842
mp 813 1112 894
imp 341 280
imp 362 1114
imp 914 296
imp 926 1116
all 1117
spec 300 17 375
spec 1118 5 1119
spec 1115 1 1120
mp 266 1121 375
mp 252 1122 375
mp 296 1113 1123
mp 954 1111 1124
mp 328 375 1125
intro 1126
mp 755 953 1127
intro 1128
dne 1129
intro 1130
= 378 5
imp 1132 83
all 1133
imp 1134 83
imp 1135 83
= 8 376
imp 1137 83
all 1138
imp 1139 83
imp 1136 1140
spec 207 121 375
spec 1141 106 1142
mp 754 1143 375
mp 315 1131 1144
mp 328 375 1145
intro 1146
= 106 17
= 121 129
= 304 302
imp 1150 83
all 1151
imp 1152 83
spec 166 121 375
= 386 5
imp 1155 83
all 1156
imp 1157 83
imp 1158 1135
imp 382 1159
imp 102 615
imp 860 1161
all 1162
spec 119 336 375
spec 1163 106 1164
spec 1160 121 1165
mp 308 1166 375
subst 630 121 129 375 632
= 129 129
= 122 127
imp 1170 83
spec 1171 5 375
refl 129
law 1173
mp 1169 1172 1174
intro 1175
subst 1158 129 121 1168 1176
mp 315 1167 1177
mp 1153 1154 1178
intro 1179
dne 1180
intro 1181
+ 267 129
= 309 1183
+ 1 127
= 761 1185
= 302 127
imp 1186 1187
+ 1 376
= 1189 13
imp 1190 469
all 1191
spec 46 121 375
spec 1192 129 1193
spec 1188 267 1194
= 383 1
+ 316 127
= 770 1197
= 1 121
refl 106
law 1200
subst 1199 106 17 375 1201
subst 773 17 106 1202 775
+ 317 17
= 1204 1
+ 106 267
+ 5 1206
= 1 1197
= 1197 1
+ 5 106
+ 267 1210
+ 17 121
+ 316 1212
= 1213 1
+ 5 349
+ 17 317
= 1216 25
+ 1 316
= 896 1218
spec 15 267 375
spec 1219 106 1220
refl 1215
law 1222
subst 1217 349 1206 1221 1223
+ 316 25
+ 17 896
= 1225 1226
+ 391 8
+ 5 801
= 1228 1229
all 1230
spec 34 267 375
spec 1231 5 1232
spec 1227 106 1233
subst 1214 1215 1207 1224 1234
= 1197 896
= 122 758
spec 15 106 375
spec 1237 5 1238
refl 1183
law 1240
subst 1236 129 1210 1239 1241
subst 1209 1211 1207 1235 1242
subst 1208 1183 1207 1243 1241
+ 1206 5
+ 1009 17
= 1246 1
+ 5 267
+ 106 1248
+ 121 25
+ 17 122
= 1250 1251
+ 302 8
+ 5 386
= 1253 1254
all 1255
spec 34 106 375
spec 1256 5 1257
spec 1252 267 1258
+ 267 5
+ 106 1260
+ 121 992
= 1262 122
spec 1219 5 1220
refl 1261
law 1265
subst 1263 1260 1248 1264 1266
+ 1009 1
+ 121 896
= 1268 1269
+ 302 5
+ 1271 1
= 1272 1253
all 1273
spec 23 106 375
spec 1274 267 1275
spec 1270 5 1276
subst 1247 1261 1249 1267 1277
subst 1247 1249 1207 1259 1278
= 1204 42
+ 349 5
refl 1281
law 1282
subst 1280 349 1206 1221 1283
subst 1205 1245 1207 1279 1284
subst 1205 1207 1183 1244 1285
subst 1198 106 17 1203 1286
subst 98 261 1183 1287 786
mp 311 375 375
intro 1289
intro 1290
mp 322 375 1291
intro 1292
dne 1293
mp 308 1294 375
subst 689 1 309 1295 698
subst 1196 1 1183 1288 1296
mp 1184 1195 1297
mp 1149 1182 1298
intro 1299
= 801 17
imp 1301 83
all 1302
imp 1303 83
= 154 806
imp 1305 83
all 1306
imp 1307 83
imp 1308 83
imp 1304 1309
imp 1310 83
= 121 1
imp 837 1312
imp 1311 1313
spec 246 106 841
spec 1314 17 1315
imp 382 813
imp 558 1317
imp 860 296
imp 873 1319
all 1320
spec 300 121 375
spec 1321 106 1322
spec 1318 1 1323
mp 323 1324 375
mp 308 1325 375
mp 908 1316 1326
mp 280 1327 934
mp 1148 1300 1328
intro 1329
mp 259 1330 950
mp 328 375 1331
intro 1332
+ 267 17
= 309 1334
= 761 995
imp 1336 369
spec 1192 17 1193
spec 1337 267 1338
= 1102 1065
subst 1199 106 5 375 1201
subst 544 5 106 1341 546
refl 1334
law 1343
subst 1340 106 5 1342 1344
subst 98 253 1334 1345 1099
subst 1196 1 1334 1346 1296
mp 1335 1339 1347
mp 324 375 1348
mp 325 1349 375
intro 1350
intro 1351
spec 1314 5 1315
mp 908 1353 1326
mp 296 1354 1123
mp 325 1352 1355
mp 328 375 1356
intro 1357
mp 755 1333 1358
intro 1359
dne 1360
mp 328 375 1361
intro 1362
mp 754 1147 1363
intro 1364
dne 1365
intro 1366
intro 1367
gen 1368
gen 1369
gen 1370
gen 1371
gen 1372
mp 335 753 1373
intro 1374
= 253 253
= 210 342
imp 1377 83
spec 1378 17 375
mp 1376 1379 1106
intro 1380
subst 272 253 1 1100 1381
mp 289 375 1382
+ 17 17
+ 209 1384
s 1385
+ 1386 1
= 1387 236
imp 1388 83
all 1389
imp 1390 83
s 342
+ 1392 1
= 1393 1386
imp 1394 83
all 1395
imp 1396 83
s 309
+ 1398 1
+ 106 106
+ 267 1400
s 1401
= 1399 1402
imp 1403 83
all 1404
imp 1405 83
+ 1402 1
= 1407 5
imp 1408 83
all 1409
imp 1410 83
= 1399 5
imp 1412 83
all 1413
imp 1414 83
imp 1411 1415
imp 1406 1416
s 383
+ 1418 1
= 1419 17
imp 1420 83
all 1421
imp 1422 83
= 1419 5
imp 1424 83
all 1425
imp 1426 83
imp 102 1427
imp 1423 1428
all 1429
+ 5 5
+ 215 1431
s 1432
s 253
spec 119 1434 375
spec 1430 1433 1435
spec 1417 223 1436
+ 342 1
= 1438 1385
imp 1439 83
all 1440
imp 1441 83
+ 309 1
= 1443 5
imp 1444 83
all 1445
imp 1446 83
= 1399 6
imp 1448 83
all 1449
imp 1450 83
imp 1447 1451
spec 160 253 375
spec 1452 1432 1453
= 107 1384
imp 1455 83
all 1456
imp 1457 83
= 210 209
imp 1459 83
all 1460
imp 1461 83
= 268 267
imp 1463 83
all 1464
imp 1465 83
= 1443 1260
imp 1467 83
all 1468
imp 1469 83
imp 643 1470
imp 1466 1471
= 896 316
imp 1473 83
all 1474
imp 1475 83
+ 992 1
+ 316 5
= 1477 1478
imp 1479 83
all 1480
imp 1481 83
imp 102 1482
imp 1476 1483
all 1484
= 801 106
imp 1486 83
all 1487
imp 1488 83
+ 391 17
+ 1490 1
= 1491 129
imp 1492 83
all 1493
imp 1494 83
imp 102 1495
imp 1489 1496
all 1497
all 1498
spec 138 215 375
spec 1499 215 1500
spec 1485 17 1501
spec 1472 1431 1502
spec 86 215 375
mp 1462 1503 1504
= 25 1384
imp 1506 83
all 1507
imp 1508 83
imp 115 643
imp 126 1510
= 386 17
imp 1512 83
all 1513
imp 1514 83
imp 102 1158
imp 1515 1516
all 1517
spec 119 17 375
spec 1518 5 1519
spec 1511 1431 1520
= 107 221
imp 1522 83
all 1523
imp 1524 83
= 122 336
imp 1526 83
all 1527
imp 1528 83
imp 941 643
imp 1529 1530
spec 1518 153 1519
spec 1531 5 1532
spec 96 17 375
mp 1525 1533 1534
mp 252 1535 375
mp 111 1521 1536
= 1431 1431
spec 1507 5 375
refl 1431
law 1540
mp 1538 1539 1541
intro 1542
mp 1509 1537 1543
mp 1458 1505 1544
mp 1442 1454 1545
mp 1397 1437 1546
+ 236 1
= 1548 236
imp 1549 83
all 1550
imp 1551 83
= 1407 273
imp 1553 83
all 1554
imp 1555 83
+ 273 1
= 1557 5
imp 1558 83
all 1559
imp 1560 83
imp 1561 1411
imp 1556 1562
+ 121 121
+ 316 1564
s 1565
+ 1566 1
= 1567 17
imp 1568 83
all 1569
imp 1570 83
= 1567 5
imp 1572 83
all 1573
imp 1574 83
imp 102 1575
imp 1571 1576
all 1577
spec 119 1433 375
spec 1578 223 1579
spec 1563 223 1580
= 1433 223
= 1386 1
imp 1583 1411
spec 104 1433 375
spec 1584 223 1585
+ 5 215
+ 5 1587
+ 51 1588
= 1 236
= 236 1
+ 51 5
* 1592 1592
+ 51 17
* 1594 1594
= 1595 1
+ 1592 1587
+ 1594 1
+ 51 25
= 1598 1599
+ 1592 1
+ 51 8
= 1601 1602
all 1603
spec 23 51 375
spec 1604 5 1605
spec 1600 1587 1606
* 51 1592
* 5 1592
+ 1608 1609
* 51 1594
* 17 1594
+ 1611 1612
= 1613 1
+ 1592 1609
+ 1594 1612
= 1616 1598
= 1612 1
* 5 51
+ 1619 215
* 17 51
+ 1621 209
+ 1 209
= 1622 1623
spec 53 5 375
refl 1620
law 1626
subst 1624 1619 5 1625 1627
+ 51 1
* 17 1629
+ 1621 70
= 1630 1631
* 106 8
* 106 1
+ 142 1634
= 1633 1635
all 1636
spec 74 5 375
spec 1637 51 1638
spec 1632 5 1639
subst 1618 1620 1587 1628 1640
refl 1615
law 1642
subst 1617 1609 1587 1641 1643
+ 1 1612
= 1613 1645
= 1611 1
* 51 51
* 51 5
+ 1648 1649
* 51 17
+ 1648 1651
= 1652 1
+ 51 1649
+ 51 1651
= 1655 1629
spec 56 5 375
refl 1654
law 1658
subst 1656 1649 5 1657 1659
+ 1 1651
= 1652 1661
spec 56 51 375
refl 1650
law 1664
subst 1662 1648 51 1663 1665
subst 1653 1654 1592 1660 1666
* 51 1629
+ 1648 55
= 1668 1669
* 51 8
+ 1649 55
= 1671 1672
all 1673
spec 74 51 375
spec 1674 51 1675
spec 1670 5 1676
subst 1647 1650 1592 1667 1677
refl 1610
law 1679
subst 1646 1608 1592 1678 1680
subst 1614 1615 1597 1644 1681
* 1594 1
+ 55 70
= 1683 1684
* 1592 1
+ 55 59
= 1686 1687
all 1688
spec 80 51 375
spec 1689 5 1690
spec 1685 1592 1691
subst 1596 1610 1597 1682 1692
subst 1596 1597 1589 1607 1693
* 1592 6
* 1594 153
= 1696 1683
= 153 1
+ 5 51
= 25 42
spec 15 5 375
spec 1700 51 1701
+ 17 51
= 1 1703
= 1703 1
+ 5 0
s 1706
+ 17 0
s 1708
= 1709 170
add0 5
law 1711
refl 1707
law 1713
subst 1710 1706 5 1712 1714
addS 5 0
law 1716
subst 1705 1707 6 1715 1717
refl 1699
law 1719
subst 1704 1699 6 1718 1720
subst 1698 1699 1592 1702 1721
refl 1695
law 1723
subst 1697 6 1592 1722 1724
* 1 153
= 236 1726
refl 223
law 1728
subst 1727 6 1592 1722 1729
subst 1591 1695 1593 1725 1730
subst 1591 1593 1589 1694 1731
subst 1590 223 1589 1732 1729
+ 1588 51
+ 17 209
+ 17 1735
+ 1736 51
= 1737 1
+ 51 1587
+ 5 1739
+ 17 1629
= 1741 1599
+ 106 8
+ 5 107
= 1743 1744
all 1745
spec 34 5 375
spec 1746 51 1747
spec 1742 1587 1748
+ 1587 51
+ 5 1750
+ 1735 51
+ 17 1752
= 1753 25
= 1752 1
+ 51 215
+ 5 1756
spec 1742 215 1748
+ 215 51
+ 5 1759
+ 209 51
+ 17 1761
= 1762 25
= 210 1623
spec 15 215 375
spec 1764 51 1765
refl 1760
law 1767
subst 1763 1759 1756 1766 1768
+ 1735 1
+ 17 210
= 1770 1771
+ 129 1
= 1773 1743
all 1774
spec 23 5 375
spec 1775 215 1776
spec 1772 51 1777
subst 1755 1760 1757 1769 1778
subst 1755 1757 1739 1758 1779
refl 1751
law 1781
subst 1754 1750 1739 1780 1782
+ 1736 1
+ 17 1770
= 1784 1785
spec 1775 1587 1776
spec 1786 51 1787
subst 1738 1751 1740 1783 1788
subst 1738 1740 1589 1749 1789
s 1588
= 1 1737
+ 1588 0
s 1793
+ 1736 0
s 1795
= 1796 170
add0 1588
law 1798
refl 1794
law 1800
subst 1797 1793 1588 1799 1801
addS 1588 0
law 1803
subst 1738 1794 1791 1802 1804
refl 1734
law 1806
subst 1792 1734 1791 1805 1807
= 1386 170
= 1385 1
+ 215 5
+ 5 1811
+ 17 260
= 1813 25
spec 1764 5 1765
refl 1812
law 1816
subst 1814 1811 1587 1815 1817
+ 209 25
= 1819 1771
+ 267 8
+ 5 268
= 1821 1822
all 1823
spec 34 215 375
spec 1824 5 1825
spec 1820 5 1826
subst 1810 1812 1588 1818 1827
refl 1433
law 1829
subst 1809 1432 1588 1828 1830
subst 1583 1791 1734 1808 1831
subst 1583 1734 1589 1790 1832
subst 1583 1589 223 1733 1833
mp 1582 1586 1834
mp 1391 1581 1835
= 1557 273
imp 1837 83
all 1838
imp 1839 83
imp 1561 1561
imp 1840 1841
+ 901 1
= 1843 17
imp 1844 83
all 1845
imp 1846 83
= 1843 5
imp 1848 83
all 1849
imp 1850 83
imp 102 1851
imp 1847 1852
all 1853
spec 119 223 375
spec 1854 223 1855
spec 1842 223 1856
spec 86 223 375
mp 1552 1857 1858
= 223 223
imp 1591 1561
spec 104 223 375
spec 1861 223 1862
mp 1860 1863 1729
mp 1552 1859 1864
mp 1552 1836 1865
mp 1391 1547 1866
subst 277 253 1 1100 1867
mp 293 1383 1868
intro 1869
intro 1870
intro 1871
gen 1872
gen 1873
gen 1874
mp 301 1375 1875
intro 1876
subst 689 1 261 786 698
+ 349 1
= 1879 350
imp 1880 83
all 1881
imp 1882 83
= 268 349
imp 1884 83
all 1885
imp 1886 83
= 896 317
imp 1888 83
all 1889
imp 1890 83
+ 317 1
= 1892 5
imp 1893 83
all 1894
imp 1895 83
imp 1896 900
imp 1891 1897
imp 102 805
imp 1304 1899
all 1900
spec 119 209 375
spec 1901 260 1902
spec 1898 261 1903
= 260 260
spec 1885 17 375
refl 260
law 1907
mp 1905 1906 1908
intro 1909
mp 1887 1904 1910
= 261 261
spec 1881 5 375
refl 261
law 1914
mp 1912 1913 1915
intro 1916
mp 1883 1911 1917
subst 900 261 1 1878 1918
mp 272 375 1919
s 350
+ 1921 1
= 1922 1402
imp 1923 83
all 1924
imp 1925 83
s 318
+ 1927 1
= 1928 1566
imp 1929 83
all 1930
imp 1931 83
= 1928 5
imp 1933 83
all 1934
imp 1935 83
imp 1575 1936
imp 1932 1937
s 393
+ 1939 1
= 1940 17
imp 1941 83
all 1942
imp 1943 83
= 1940 5
imp 1945 83
all 1946
imp 1947 83
imp 102 1948
imp 1944 1949
all 1950
s 261
spec 119 1952 375
spec 1951 1386 1953
spec 1938 236 1954
+ 350 1
= 1956 1401
imp 1957 83
all 1958
imp 1959 83
+ 318 1
= 1961 5
imp 1962 83
all 1963
imp 1964 83
= 1928 6
imp 1966 83
all 1967
imp 1968 83
imp 1965 1969
spec 160 261 375
spec 1970 1385 1971
= 1956 350
imp 1973 83
all 1974
imp 1975 83
= 1961 318
imp 1977 83
all 1978
imp 1979 83
imp 1965 1965
imp 1980 1981
+ 393 1
= 1983 17
imp 1984 83
all 1985
imp 1986 83
= 1983 5
imp 1988 83
all 1989
imp 1990 83
imp 102 1991
imp 1987 1992
all 1993
spec 119 261 375
spec 1994 261 1995
spec 1982 1385 1996
= 350 1
imp 1998 1965
spec 104 261 375
spec 1999 261 2000
mp 1912 2001 1915
mp 1976 1997 2002
+ 349 106
+ 2004 1
= 2005 1401
imp 2006 83
all 2007
imp 2008 83
= 1956 2004
imp 2010 83
all 2011
imp 2012 83
+ 317 121
= 1961 2014
imp 2015 83
all 2016
imp 2017 83
+ 2014 1
= 2019 5
imp 2020 83
all 2021
imp 2022 83
imp 2023 1965
imp 2018 2024
+ 260 17
spec 1994 2026 1995
spec 2025 1385 2027
= 1879 349
imp 2029 83
all 2030
imp 2031 83
= 1892 317
imp 2033 83
all 2034
imp 2035 83
= 1961 756
imp 2037 83
all 2038
imp 2039 83
imp 115 2040
imp 2036 2041
+ 392 1
= 2043 392
imp 2044 83
all 2045
imp 2046 83
+ 771 1
= 2048 462
imp 2049 83
all 2050
imp 2051 83
imp 102 2052
imp 2047 2053
all 2054
= 624 106
imp 2056 83
all 2057
imp 2058 83
+ 415 17
+ 2060 1
= 2061 129
imp 2062 83
all 2063
imp 2064 83
imp 102 2065
imp 2059 2066
all 2067
all 2068
spec 138 260 375
spec 2069 260 2070
spec 2055 5 2071
spec 2042 17 2072
spec 86 260 375
mp 2032 2073 2074
mp 259 2075 375
mp 2013 2028 2076
= 2026 1385
= 2004 1
imp 2079 2023
spec 104 2026 375
spec 2080 1385 2081
= 1 1401
= 1401 1
+ 106 349
= 2085 107
+ 1 267
= 268 2087
spec 15 209 375
spec 2088 17 2089
refl 1813
law 2091
subst 2086 260 1735 2090 2092
+ 267 107
+ 106 268
= 2094 2095
+ 316 8
+ 5 896
= 2097 2098
all 2099
spec 34 209 375
spec 2100 17 2101
spec 2096 17 2102
subst 2084 1813 1736 2093 2103
refl 1385
law 2105
subst 2083 1385 1736 2104 2106
+ 1735 17
+ 1206 106
= 2109 1
+ 1206 1
= 2111 2095
+ 121 5
+ 2113 1
+ 121 8
= 2114 2115
all 2116
spec 23 17 375
spec 2117 209 2118
spec 2112 17 2119
subst 2110 1813 1736 2093 2120
= 2004 995
refl 2026
law 2123
subst 2122 260 1735 2090 2124
subst 2079 2108 1736 2121 2125
subst 2079 1736 1385 2107 2126
mp 2078 2082 2127
mp 2009 2077 2128
mp 1960 2003 2129
mp 1960 1972 2130
mp 1926 1955 2131
= 1567 901
imp 2133 83
all 2134
imp 2135 83
imp 1851 1575
imp 2136 2137
+ 302 302
+ 391 2139
s 2140
+ 2141 1
= 2142 17
imp 2143 83
all 2144
imp 2145 83
= 2142 5
imp 2147 83
all 2148
imp 2149 83
imp 102 2150
imp 2146 2151
all 2152
spec 119 1386 375
spec 2153 236 2154
spec 2138 236 2155
= 1386 236
= 1402 1
imp 2158 1575
spec 104 1386 375
spec 2159 236 2160
+ 51 1736
= 1 273
= 273 1
+ 51 106
* 2165 2165
= 2166 1
+ 1594 1735
+ 2165 1
+ 51 107
= 2169 2170
spec 1604 17 1605
spec 2171 1735 2172
* 51 2165
* 106 2165
+ 2174 2175
= 2176 1
+ 2165 2175
= 2178 2169
= 2175 1
* 106 51
+ 2181 267
= 2182 2087
spec 53 17 375
refl 1622
law 2185
subst 2183 1621 17 2184 2186
* 106 1629
+ 2181 1634
= 2188 2189
* 121 8
* 121 5
* 121 1
+ 2192 2193
= 2191 2194
all 2195
spec 74 17 375
spec 2196 51 2197
spec 2190 17 2198
subst 2180 1622 1735 2187 2199
refl 1616
law 2201
subst 2179 1612 1735 2200 2202
+ 1 2175
= 2176 2204
= 2174 1
* 51 106
+ 1648 2207
= 2208 1
+ 51 2207
= 2210 1629
spec 56 17 375
refl 1655
law 2213
subst 2211 1651 17 2212 2214
+ 1 2207
= 2208 2216
refl 1652
law 2218
subst 2217 1648 51 1663 2219
subst 2209 1655 1594 2215 2220
spec 1670 17 1676
subst 2206 1652 1594 2221 2222
refl 1613
law 2224
subst 2205 1611 1594 2223 2225
subst 2177 1616 2168 2203 2226
* 2165 1
+ 55 1634
= 2228 2229
spec 1689 17 1690
spec 2230 1594 2231
subst 2167 1613 2168 2227 2232
subst 2167 2168 2162 2173 2233
* 2165 221
= 2235 2228
= 221 1
= 107 995
spec 15 17 375
spec 2238 51 2239
+ 106 51
= 1 2241
= 2241 1
+ 106 0
s 2244
= 2245 170
add0 17
law 2247
refl 1709
law 2249
subst 2246 1708 17 2248 2250
addS 17 0
law 2252
subst 2243 1709 153 2251 2253
refl 1703
law 2255
subst 2242 1703 153 2254 2256
subst 2237 1703 1594 2240 2257
refl 1696
law 2259
subst 2236 153 1594 2258 2260
* 1 221
= 273 2262
refl 236
law 2264
subst 2263 153 1594 2258 2265
subst 2164 1696 1595 2261 2266
subst 2164 1595 2162 2234 2267
subst 2163 236 2162 2268 2265
+ 106 1206
+ 2270 51
= 2271 1
+ 51 1735
+ 17 2273
+ 106 1629
= 2275 2170
+ 5 122
= 2115 2277
all 2278
spec 34 17 375
spec 2279 51 2280
spec 2276 1735 2281
+ 1206 51
+ 106 2283
= 2284 107
= 2283 1
+ 51 209
+ 17 2287
spec 2276 209 2281
+ 267 51
+ 106 2290
= 2291 107
spec 2088 51 2089
refl 1762
law 2294
subst 2292 1761 2287 2293 2295
spec 2112 51 2119
subst 2286 1762 2288 2296 2297
subst 2286 2288 2273 2289 2298
refl 1753
law 2300
subst 2285 1752 2273 2299 2301
+ 2270 1
+ 106 2111
= 2303 2304
spec 2117 1735 2118
spec 2305 51 2306
subst 2272 1753 2274 2302 2307
subst 2272 2274 2162 2282 2308
s 1736
= 1 2271
+ 2270 0
s 2312
= 2313 170
add0 1736
law 2315
refl 1796
law 2317
subst 2314 1795 1736 2316 2318
addS 1736 0
law 2320
subst 2272 1796 2310 2319 2321
refl 1737
law 2323
subst 2311 1737 2310 2322 2324
= 1402 170
refl 1386
law 2327
subst 2326 1385 1736 2104 2328
subst 2158 2310 1737 2325 2329
subst 2158 1737 2162 2309 2330
subst 2158 2162 236 2269 2331
mp 2157 2161 2332
mp 1556 2156 2333
= 1843 901
imp 2335 83
all 2336
imp 2337 83
imp 1851 1851
imp 2338 2339
+ 806 1
= 2341 17
imp 2342 83
all 2343
imp 2344 83
= 2341 5
imp 2346 83
all 2347
imp 2348 83
imp 102 2349
imp 2345 2350
all 2351
spec 119 236 375
spec 2352 236 2353
spec 2340 236 2354
spec 86 236 375
mp 1840 2355 2356
= 236 236
imp 2164 1851
spec 104 236 375
spec 2359 236 2360
mp 2358 2361 2265
mp 1840 2357 2362
mp 1840 2334 2363
mp 1556 2132 2364
subst 905 261 1 1878 2365
mp 277 1920 2366
intro 2367
intro 2368
intro 2369
gen 2370
gen 2371
gen 2372
mp 285 1877 2373
intro 2374
= 8 106
imp 2376 83
all 2377
imp 2378 83
imp 2379 566
imp 115 2380
spec 196 5 375
spec 2381 1 2382
= 268 121
imp 2384 83
all 2385
imp 2386 83
= 216 121
imp 2388 83
all 2389
imp 2390 83
= 337 223
imp 2392 83
all 2393
imp 2394 83
imp 2395 83
imp 2391 2396
imp 2397 83
imp 2398 115
imp 2387 2399
= 210 302
imp 2401 83
all 2402
imp 2403 83
= 216 302
imp 2405 83
all 2406
imp 2407 83
= 304 223
imp 2409 83
all 2410
imp 2411 83
imp 2412 83
imp 2408 2413
imp 2414 83
imp 2415 102
imp 2404 2416
all 2417
spec 234 17 375
spec 2418 5 2419
spec 2400 1 2420
mp 214 375 375
intro 2422
intro 2423
mp 242 375 2424
intro 2425
dne 2426
mp 214 2421 2427
mp 230 2428 375
mp 102 2383 2429
= 210 121
imp 2431 83
all 2432
imp 2433 83
imp 2398 102
imp 2434 2435
spec 2418 1 2419
spec 2436 5 2437
mp 220 375 375
intro 2439
intro 2440
mp 229 375 2441
intro 2442
dne 2443
mp 220 2438 2444
mp 243 2445 375
mp 181 2430 2446
intro 2447
intro 2448
gen 2449
gen 2450
gen 2451
mp 248 2375 2452
intro 2453
imp 201 83
spec 207 1 375
spec 206 5 2456
+ 223 1
= 2458 106
imp 2459 83
all 2460
imp 2461 83
= 337 236
imp 2463 83
all 2464
imp 2465 83
= 1548 5
imp 2467 83
all 2468
imp 2469 83
imp 2470 941
imp 2466 2471
* 170 170
spec 966 2473 967
spec 2472 17 2474
mp 227 375 375
intro 2476
intro 2477
mp 229 375 2478
intro 2479
dne 2480
mp 227 2475 2481
= 2458 209
imp 2483 83
all 2484
imp 2485 83
= 1548 267
imp 2487 83
all 2488
imp 2489 83
imp 272 2470
imp 2490 2491
= 1557 17
imp 2493 83
all 2494
imp 2495 83
imp 102 1561
imp 2496 2497
all 2498
spec 119 2473 375
spec 2499 215 2500
spec 2492 17 2501
= 154 106
imp 2503 83
all 2504
imp 2505 83
= 1548 142
imp 2507 83
all 2508
imp 2509 83
imp 189 2510
imp 2506 2511
= 222 121
imp 2513 83
all 2514
imp 2515 83
* 221 17
+ 2517 1
= 2518 2192
imp 2519 83
all 2520
imp 2521 83
imp 102 2522
imp 2516 2523
all 2524
* 336 17
+ 2526 1
= 2527 142
imp 2528 83
all 2529
imp 2530 83
imp 102 2531
imp 341 2532
all 2533
all 2534
spec 151 170 375
spec 2535 5 2536
spec 2525 170 2537
spec 2512 5 2538
mp 201 2539 375
mp 201 2540 375
mp 2486 2502 2541
mp 214 2542 375
mp 2462 2482 2543
mp 960 961 2544
intro 2545
mp 2455 2457 2546
intro 2547
intro 2548
gen 2549
gen 2550
gen 2551
mp 235 2454 2552
intro 2553
imp 181 83
spec 203 1 375
spec 202 5 2556
mp 2555 2557 375
mp 189 375 2558
intro 2559
dne 2560
intro 2561
gen 2562
gen 2563
mp 208 2554 2564
intro 2565
imp 689 83
spec 192 1 375
spec 191 5 2568
imp 115 83
imp 2570 2379
spec 183 5 375
spec 2571 1 2572
mp 177 2573 375
mp 181 2569 2574
imp 566 115
spec 104 5 375
spec 2576 1 2577
subst 689 1 5 375 698
mp 98 2578 2579
mp 102 375 2580
intro 2581
mp 2567 2575 2582
intro 2583
gen 2584
gen 2585
mp 204 2566 2586
intro 2587
= 154 17
imp 2589 83
all 2590
imp 2591 83
spec 166 5 375
= 222 5
imp 2594 83
all 2595
imp 2596 83
imp 102 2597
imp 252 2598
= 337 17
imp 2600 83
all 2601
imp 2602 83
imp 102 941
imp 2603 2604
all 2605
spec 119 6 375
spec 2606 1 2607
spec 2599 5 2608
imp 566 83
imp 2610 2597
imp 115 2611
spec 192 5 375
spec 2612 1 2613
mp 102 2614 375
mp 185 2615 375
mp 189 2609 2616
mp 181 2617 375
mp 2592 2593 2618
intro 2619
dne 2620
intro 2621
intro 2622
gen 2623
gen 2624
mp 197 2588 2625
intro 2626
spec 175 1 375
mp 169 2628 375
spec 339 1 375
+ 336 5
= 2631 1
= 1 127
subst 2633 129 17 375 1174
subst 773 17 129 2634 775
= 2631 122
subst 544 5 170 375 546
+ 51 995
+ 106 170
+ 121 6
= 1 2640
= 2640 1
+ 121 1592
= 2643 1
+ 51 2113
= 2645 1629
spec 1237 1 1238
refl 2170
law 2648
subst 2646 107 995 2647 2649
+ 121 1629
+ 51 122
= 2651 2652
spec 1256 51 1257
spec 2653 1 2654
subst 2644 2170 2638 2650 2655
= 2640 122
= 6 1
+ 1 51
spec 15 1 375
spec 14 51 2660
= 1 1699
= 1699 1
+ 1 0
s 2664
= 1707 170
add0 1
law 2667
refl 2665
law 2669
subst 2666 2664 1 2668 2670
addS 1 0
law 2672
subst 2663 2665 170 2671 2673
refl 2659
law 2675
subst 2662 2659 170 2674 2676
subst 2658 2659 1629 2661 2677
refl 2639
law 2679
subst 2657 170 1629 2678 2680
subst 2642 2275 2638 2656 2681
subst 2641 2639 2638 2682 2680
+ 51 121
+ 2684 5
= 2685 1
+ 2684 1
= 2687 2652
spec 1604 106 1605
spec 2688 1 2689
subst 2686 2170 2638 2650 2690
= 2631 13
= 336 1
spec 1237 51 1238
+ 121 51
= 1 2695
= 2695 1
+ 121 0
s 2698
= 2699 170
add0 106
law 2701
refl 2245
law 2703
subst 2700 2244 106 2702 2704
addS 106 0
law 2706
subst 2697 2245 221 2705 2707
refl 2241
law 2709
subst 2696 2241 221 2708 2710
subst 2693 2241 2165 2694 2711
refl 222
law 2713
subst 2692 221 2165 2712 2714
subst 2632 2169 2638 2691 2715
subst 2632 2638 2639 2683 2716
subst 2636 170 5 2637 2717
subst 2632 129 17 2635 2718
mp 249 2630 2719
intro 2720
mp 341 375 2721
intro 2722
gen 2723
mp 173 2629 2724
intro 2725
dne 2726
mp 252 375 2727
intro 2728
= 106 1
= 106 107
subst 689 1 0 375 698
= 1 2244
refl 1708
law 2734
subst 2733 1708 17 2248 2735
subst 2731 0 1 2732 2736
subst 2730 25 5 375 2737
mp 37 375 2738
intro 2739
dne 2740
mp 252 375 2741
intro 2742
mp 169 2729 2743
intro 2744
dne 2745
mp 252 375 2746
intro 2747
gen 2748
mp 101 375 2749
intro 2750
dne 2751
intro 2752
intro 2753
gen 2754
gen 2755
mp 193 2627 2756
intro 2757
= 8 153
imp 2759 83
all 2760
imp 2761 83
imp 205 2762
all 2763
imp 183 2764
all 2765
imp 91 83
= 8 0
imp 2768 83
all 2769
imp 2770 83
imp 2767 2771
all 2772
ind 183
spec 91 1 375
mp 91 375 2775
intro 2776
dne 2777
intro 2778
gen 2779
mp 2773 2774 2780
= 25 221
imp 2782 83
all 2783
imp 2784 83
= 8 336
imp 2786 83
all 2787
imp 2788 83
spec 160 1 375
spec 159 17 2790
imp 643 83
imp 2792 946
spec 2793 1 375
= 337 6
imp 2795 83
all 2796
imp 2797 83
imp 643 2798
spec 160 17 375
spec 2799 1 2800
mp 115 2801 375
subst 941 170 5 2637 2802
mp 252 375 2803
intro 2804
mp 2570 2794 2805
mp 2379 2791 2806
subst 2789 170 5 2637 2807
mp 2785 375 2808
intro 2809
gen 2810
mp 173 2629 2811
intro 2812
dne 2813
mp 2762 375 2814
intro 2815
= 8 221
imp 2817 83
all 2818
imp 2819 83
spec 91 6 375
subst 2820 0 1 2732 2821
mp 2762 375 2822
intro 2823
mp 169 2816 2824
intro 2825
dne 2826
intro 2827
gen 2828
intro 2829
gen 2830
mp 2766 2781 2831
mp 184 2758 2832
intro 2833
= 170 0
imp 2835 83
= 6 170
imp 2837 83
all 2838
imp 2839 83
imp 2836 2840
imp 175 2841
all 2842
= 0 0
imp 2844 83
= 0 170
imp 2846 83
all 2847
imp 2848 83
imp 2845 2849
ind 175
refl 0
law 2852
mp 2844 375 2853
intro 2854
dne 2855
intro 2856
mp 2850 2851 2857
= 170 170
spec 2838 1 375
refl 170
law 2861
mp 2859 2860 2862
intro 2863
intro 2864
intro 2865
gen 2866
mp 2843 2858 2867
mp 176 2834 2868
intro 2869
nz 1
law 2871
+ 5 170
= 2873 1706
+ 1 6
= 2875 2664
= 6 0
imp 2876 2877
+ 1 153
= 2879 13
= 153 5
imp 2880 2881
all 2882
spec 46 170 375
spec 2883 0 2884
spec 2878 5 2885
+ 17 6
= 2887 1
+ 153 5
= 2889 1
= 1 1708
refl 1706
law 2892
subst 2891 1706 5 1712 2893
subst 2890 5 1706 2894 375
+ 51 13
= 1 2889
+ 1594 5
= 2898 1
+ 51 18
= 2900 1629
spec 1700 1 1701
refl 1602
law 2903
subst 2901 8 13 2902 2904
spec 1600 1 1606
subst 2899 1602 2896 2905 2906
= 2889 13
refl 7
law 2909
subst 2908 6 1592 1722 2910
subst 2890 1601 2896 2907 2911
subst 2897 7 2896 2912 2910
+ 5 1629
+ 17 1592
= 2915 1
spec 1742 1 1748
subst 2916 1602 2896 2905 2917
= 2887 25
refl 2873
law 2920
subst 2919 170 1629 2678 2921
subst 2888 2914 2896 2918 2922
subst 2888 2896 7 2913 2923
subst 2888 7 1706 2895 2924
mp 2874 2886 2925
mp 2835 2872 2926
mp 83 375 2927
intro 2928
gen 2929
mp 164 375 2930
intro 2931
dne 2932
intro 2933
gen 2934
mp 167 2870 2935
intro 2936
= 222 153
imp 2938 83
all 2939
imp 2940 83
spec 2939 1 375
+ 221 5
= 2943 170
= 1 129
refl 25
law 2946
subst 2945 25 5 375 2947
subst 544 5 25 2948 546
= 2943 1
+ 51 42
s 25
s 129
= 1 2953
= 2953 1
+ 42 51
+ 1210 51
= 2957 1
+ 1 1594
= 2914 1602
spec 34 1 375
spec 33 51 2961
spec 2960 17 2962
+ 1 1703
+ 5 2241
= 2965 8
refl 2964
law 2967
subst 2966 1703 1594 2240 2968
+ 1210 1
= 2970 1744
spec 23 1 375
spec 22 17 2972
spec 2971 51 2973
subst 2958 2964 2959 2969 2974
subst 2958 2959 2951 2963 2975
s 42
= 1 2957
+ 42 0
s 2979
+ 1210 0
s 2981
= 2982 170
add0 42
law 2984
refl 2980
law 2986
subst 2983 2979 42 2985 2987
addS 42 0
law 2989
subst 2958 2980 2977 2988 2990
refl 2956
law 2992
subst 2978 2956 2977 2991 2993
= 2953 170
spec 2238 1 2239
refl 2952
law 2997
subst 2995 25 42 2996 2998
subst 2955 2977 2956 2994 2999
subst 2955 2956 2951 2976 3000
subst 2954 2952 2951 3001 2998
+ 2165 5
= 3003 1
+ 51 129
= 3005 1629
refl 1599
law 3007
subst 3006 25 42 2996 3008
spec 2171 1 2172
subst 3004 1599 2951 3009 3010
= 2943 13
refl 154
law 3013
subst 3012 153 1594 2258 3014
subst 2950 1598 2951 3011 3015
subst 2950 2951 2952 3002 3016
subst 2944 25 5 2949 3017
mp 155 2942 3018
intro 3019
mp 2941 375 3020
intro 3021
gen 3022
mp 101 375 3023
intro 3024
dne 3025
intro 3026
gen 3027
gen 3028
mp 161 2937 3029
intro 3030
* 302 106
+ 3032 1
= 3033 140
imp 3034 83
all 3035
imp 3036 83
* 376 121
+ 3038 1
= 3039 3032
imp 3040 83
all 3041
imp 3042 83
* 5 106
+ 3044 2193
+ 3032 3045
= 3046 140
spec 3041 3045 375
* 17 121
+ 3049 64
+ 3038 3050
* 1 106
= 3051 3052
+ 376 17
= 1 3054
refl 1271
law 3056
subst 3055 1271 121 375 3057
subst 630 121 1271 3058 632
* 3054 5
+ 3049 3060
+ 3038 3061
* 3054 1
= 3062 3063
= 1 2113
refl 107
law 3066
subst 3065 107 17 375 3067
subst 773 17 107 3068 775
= 3062 1
* 1 302
* 106 302
+ 3044 3072
+ 3071 3073
+ 64 3074
* 1271 107
* 3054 2113
= 1 3077
= 3077 1
+ 5 302
* 3080 995
+ 17 376
+ 5 121
* 3082 3083
= 3084 1
+ 64 3044
+ 3071 3072
+ 3086 3087
* 5 17
+ 3089 3049
* 5 376
* 121 376
+ 3091 3092
+ 3090 3093
= 3094 1
+ 3044 3087
+ 64 3096
+ 3049 3093
+ 3089 3098
+ 3089 1
= 3099 3100
+ 3091 1
+ 3049 3102
+ 3049 1
+ 3091 3104
= 3103 3105
+ 3072 8
+ 3072 1
+ 5 3108
= 3107 3109
all 3110
spec 34 3044 375
spec 3111 3071 3112
spec 3106 3072 3113
refl 3097
law 3115
subst 3101 3096 3074 3114 3116
+ 3090 1
+ 3089 3104
= 3118 3119
* 17 106
+ 3121 5
+ 3122 1
+ 3121 8
= 3123 3124
all 3125
spec 23 64 375
spec 3126 3044 3127
spec 3120 3087 3128
subst 3095 3097 3075 3117 3129
* 5 995
* 302 995
+ 3131 3132
* 17 3083
* 376 3083
+ 3134 3135
= 3136 1
+ 3086 3132
+ 3090 3135
= 3139 3118
= 3135 1
* 302 1
+ 3142 3032
* 376 5
+ 3144 3038
= 3145 1
+ 3071 3032
+ 3091 3038
= 3148 3102
* 376 1
* 1 376
= 3150 3151
spec 66 302 375
spec 3152 106 3153
refl 3147
law 3155
subst 3149 3032 3072 3154 3156
+ 1 3038
= 3145 3158
spec 3152 1 3153
refl 3143
law 3161
subst 3159 3142 3071 3160 3162
subst 3146 3147 3087 3157 3163
* 376 8
+ 3144 3150
= 3165 3166
* 399 8
* 399 5
* 399 1
+ 3169 3170
= 3168 3171
all 3172
spec 74 302 375
spec 3173 1 3174
spec 3167 106 3175
subst 3141 3143 3087 3164 3176
refl 3138
law 3178
subst 3140 3132 3087 3177 3179
+ 1 3135
= 3136 3181
= 3134 1
+ 59 3044
+ 69 3049
+ 1 3049
= 3185 3186
* 1 17
= 70 3188
spec 66 5 375
spec 3189 1 3190
refl 3184
law 3192
subst 3187 59 64 3191 3193
spec 1637 1 1638
spec 72 106 3195
subst 3183 3184 3086 3194 3196
refl 3133
law 3198
subst 3182 3131 3086 3197 3199
subst 3137 3138 3088 3180 3200
* 3082 1
+ 70 3150
= 3202 3203
* 129 1
+ 1634 59
= 3205 3206
all 3207
spec 80 5 375
spec 3208 302 3209
spec 3204 995 3210
subst 3085 3133 3088 3201 3211
subst 3085 3088 3075 3130 3212
* 3080 107
* 3082 2113
= 3215 3202
refl 3214
law 3217
subst 3216 107 995 2647 3218
* 1 2113
= 3077 3220
= 409 1189
spec 15 302 375
spec 3222 5 3223
refl 3076
law 3225
subst 3221 1271 3080 3224 3226
subst 3079 3214 3081 3219 3227
subst 3079 3081 3075 3213 3228
subst 3078 3076 3075 3229 3226
+ 3071 3044
+ 64 3231
+ 3072 3232
+ 3091 3049
+ 3089 3234
+ 3092 3235
= 3236 1
+ 3072 3231
+ 64 3238
+ 3092 3234
+ 3089 3240
= 3241 3100
= 3240 1
+ 3072 3044
+ 3071 3244
+ 3092 3049
+ 3091 3246
= 3247 3102
+ 3092 1
+ 1 3092
= 3249 3250
spec 15 3072 375
spec 3251 3044 3252
refl 3245
law 3254
subst 3248 3244 3073 3253 3255
+ 3092 3102
+ 3091 3249
= 3257 3258
* 302 399
+ 3260 8
+ 3260 1
+ 5 3262
= 3261 3263
all 3264
spec 34 3072 375
spec 3265 3071 3266
spec 3259 3044 3267
subst 3243 3245 3074 3256 3268
refl 3239
law 3270
subst 3242 3238 3074 3269 3271
+ 3092 3100
+ 3089 3249
= 3273 3274
spec 3265 64 3266
spec 3275 3231 3276
subst 3237 3239 3075 3272 3277
* 1271 1
+ 3044 3279
+ 3072 3280
+ 3092 3061
= 3282 3249
= 3061 1
+ 64 3071
+ 3044 3285
+ 3089 3091
+ 3049 3287
= 3288 1
+ 3044 3071
+ 64 3290
+ 3049 3091
+ 3089 3292
= 3293 3100
= 3104 3186
spec 15 3044 375
spec 3295 3071 3296
refl 3291
law 3298
subst 3294 3290 3231 3297 3299
+ 3049 3100
= 3301 3119
spec 3111 64 3112
spec 3302 3071 3303
subst 3289 3291 3232 3300 3304
= 3061 3104
= 3060 1
* 3080 1
* 3082 5
= 3309 1
+ 59 3142
+ 69 3144
= 3312 1
+ 64 3142
+ 3089 3144
= 3315 3100
refl 3314
law 3317
subst 3316 3142 3071 3160 3318
+ 1 3144
= 3312 3320
refl 3311
law 3322
subst 3321 59 64 3191 3323
subst 3313 3314 3285 3319 3324
spec 3204 1 3210
subst 3310 3311 3285 3325 3326
= 3060 64
refl 3279
law 3329
subst 3328 1271 3080 3224 3330
subst 3307 3308 3285 3327 3331
refl 3280
law 3333
subst 3306 3279 3285 3332 3334
subst 3284 3286 3232 3305 3335
refl 3281
law 3337
subst 3283 3280 3232 3336 3338
+ 1 3061
= 3062 3340
+ 3032 3280
refl 3342
law 3343
subst 3341 3032 3072 3154 3344
subst 3070 3281 3233 3339 3345
subst 3070 3233 3075 3278 3346
subst 3070 3075 3076 3230 3347
subst 3064 107 17 3069 3348
subst 3053 1271 121 3059 3349
mp 3047 3048 3350
intro 3351
mp 3043 375 3352
intro 3353
gen 3354
mp 110 375 3355
intro 3356
dne 3357
mp 3037 375 3358
intro 3359
gen 3360
mp 125 375 3361
intro 3362
dne 3363
intro 3364
intro 3365
gen 3366
gen 3367
gen 3368
gen 3369
mp 152 3031 3370
intro 3371
+ 302 106
+ 3373 1
= 3374 127
imp 3375 83
all 3376
imp 3377 83
+ 376 121
+ 3379 1
= 3380 3373
imp 3381 83
all 3382
imp 3383 83
+ 3373 8
= 3385 127
spec 3382 8 375
+ 3379 18
= 3388 995
+ 3054 1
= 3388 3390
= 3388 1
+ 106 302
+ 5 3393
+ 1 3394
+ 1271 107
+ 3054 2113
= 1 3397
= 3397 1
+ 3080 995
+ 3082 3083
= 3401 1
+ 1 3393
+ 5 3403
spec 1746 1 1747
spec 32 3393 3405
+ 302 995
+ 5 3407
+ 376 3083
+ 17 3409
= 3410 25
= 3409 1
+ 1 3373
+ 5 3379
= 3414 8
spec 3222 106 3223
refl 3413
law 3417
subst 3415 3373 3393 3416 3418
+ 399 8
+ 5 438
= 3420 3421
all 3422
spec 34 302 375
spec 3423 1 3424
spec 1060 106 3425
subst 3412 3413 3403 3419 3426
refl 3408
law 3428
subst 3411 3407 3403 3427 3429
+ 3082 1
+ 17 409
= 3431 3432
spec 1775 302 1776
spec 3433 995 3434
subst 3402 3408 3404 3430 3435
subst 3402 3404 3395 3406 3436
+ 3080 107
+ 3082 2113
= 3439 3431
refl 3438
law 3441
subst 3440 107 995 2647 3442
+ 1 2113
= 3397 3444
refl 3396
law 3446
subst 3445 1271 3080 3224 3447
subst 3399 3438 3400 3443 3448
subst 3399 3400 3395 3437 3449
subst 3398 3396 3395 3450 3447
+ 3393 13
+ 121 376
+ 5 17
+ 3453 3454
= 3455 1
+ 1 3080
+ 106 3457
+ 5 3082
+ 121 3459
= 3460 1
+ 106 3080
+ 1 3462
+ 121 3082
+ 5 3464
= 3465 8
spec 1252 302 1258
refl 3463
law 3468
subst 3466 3462 3394 3467 3469
spec 1256 1 1257
spec 2278 3080 3471
subst 3461 3463 3395 3470 3472
+ 302 13
+ 106 3474
+ 376 3454
+ 121 3476
= 3477 122
= 3476 1
+ 1 1271
+ 5 3054
= 3481 8
refl 3480
law 3483
subst 3482 1271 3080 3224 3484
spec 1060 5 3425
subst 3479 3480 3457 3485 3486
refl 3475
law 3488
subst 3478 3474 3457 3487 3489
+ 3453 1
+ 121 409
= 3491 3492
spec 1274 302 1275
spec 3493 13 3494
subst 3456 3475 3458 3490 3495
subst 3456 3458 3395 3473 3496
+ 3393 8
+ 3453 18
= 3499 3491
refl 3498
law 3501
subst 3500 8 13 2902 3502
+ 1 18
= 3388 3504
refl 3385
law 3506
subst 3505 3373 3393 3416 3507
subst 3392 3498 3452 3503 3508
subst 3392 3452 3395 3497 3509
subst 3392 3395 3396 3451 3510
subst 3391 107 17 3069 3511
subst 3389 1271 121 3059 3512
mp 3386 3387 3513
intro 3514
mp 3384 375 3515
intro 3516
gen 3517
mp 110 375 3518
intro 3519
dne 3520
mp 3378 375 3521
intro 3522
gen 3523
mp 125 375 3524
intro 3525
dne 3526
intro 3527
intro 3528
gen 3529
gen 3530
gen 3531
gen 3532
mp 139 3372 3533
intro 3534
= 122 17
imp 3536 83
all 3537
imp 3538 83
= 386 106
imp 3540 83
all 3541
imp 3542 83
= 2115 17
spec 3541 8 375
+ 302 18
= 3546 1
= 3546 13
+ 302 17
= 1 3549
refl 2113
law 3551
subst 3550 2113 106 375 3552
subst 1199 106 2113 3553 1201
+ 1 3083
+ 3549 5
= 1 3556
= 3556 1
+ 3083 1
+ 17 302
+ 3560 5
= 3561 1
+ 5 758
spec 32 121 3405
+ 17 1271
= 3565 25
spec 1041 1 1042
refl 2277
law 3568
subst 3566 122 758 3567 3569
+ 3560 1
+ 17 386
= 3571 3572
spec 1775 121 1776
spec 3573 1 3574
subst 3562 2277 3563 3570 3575
subst 3562 3563 3555 3564 3576
= 3556 13
spec 1041 5 1042
refl 2114
law 3580
subst 3578 2113 3083 3579 3581
subst 3558 3559 3555 3577 3582
subst 3557 2114 3555 3583 3581
+ 121 13
+ 302 3454
= 3586 1
+ 5 3549
= 3588 8
refl 3444
law 3590
subst 3589 2113 3083 3579 3591
spec 1061 1 1062
spec 1255 5 3593
subst 3587 3444 3555 3592 3594
= 3546 386
refl 2115
law 3597
subst 3596 8 13 2902 3598
subst 3547 3585 3555 3595 3599
subst 3547 3555 2114 3584 3600
subst 3548 2113 106 3554 3601
subst 3547 107 17 3069 3602
mp 3544 3545 3603
intro 3604
mp 3543 375 3605
intro 3606
gen 3607
mp 110 375 3608
intro 3609
dne 3610
mp 3539 375 3611
intro 3612
gen 3613
mp 110 375 3614
intro 3615
dne 3616
intro 3617
intro 3618
gen 3619
gen 3620
gen 3621
mp 120 3535 3622
intro 3623
= 1706 1
spec 100 0 375
= 1708 1
subst 3627 5 1 375 1712
mp 3625 3626 3628
intro 3629
intro 3630
gen 3631
gen 3632
mp 105 3624 3633
intro 3634
= 2659 170
spec 94 51 375
= 1 6
subst 3638 170 1629 2678 2862
subst 2663 1629 170 3639 2661
mp 3636 3637 3640
intro 3641
gen 3642
mp 97 3635 3643
intro 3644
spec 89 1 375
spec 3 1 375
mp 3 3646 3647
intro 3648
gen 3649
mp 92 3645 3650
intro 3651
= 2664 1
spec 84 0 375
mp 3653 3654 2668
intro 3655
gen 3656
mp 87 3652 3657
intro 3658
+ 106 17
* 3660 5
= 3661 1
* 1 18
* 5 3660
= 3664 1
+ 3188 64
+ 3044 3089
= 3667 1
+ 70 64
+ 142 3089
+ 142 1
= 3670 3671
spec 66 1 375
spec 65 5 3673
refl 3669
law 3675
subst 3672 64 59 3674 3676
+ 1 3089
= 3667 3678
spec 65 17 3673
refl 3666
law 3681
subst 3679 3188 70 3680 3682
subst 3668 3669 77 3677 3683
* 5 107
+ 3044 59
= 3685 3686
spec 74 1 375
spec 73 17 3688
spec 3687 5 3689
subst 3665 3666 77 3684 3690
* 3660 1
* 1 3660
= 3692 3693
spec 66 18 375
spec 3694 1 3695
subst 3662 3663 77 3691 3696
gen 3697
gen 3698
gen 3699
mp 81 3659 3700
intro 3701
* 17 2873
* 17 170
+ 69 3704
= 3703 3705
imp 72 3706
all 3707
* 5 2664
* 5 0
+ 59 3710
= 3709 3711
ind 72
* 17 1706
= 3714 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3718 3719
* 17 0
= 1 3721
mul0 5
law 3723
refl 3710
law 3725
subst 3722 3710 0 3724 3726
refl 3717
law 3728
subst 3720 0 3710 3727 3729
= 1 3718
add0 59
law 3732
subst 3731 3717 59 3733 3729
subst 3716 3717 3711 3730 3734
= 3714 70
refl 3709
law 3737
subst 3736 2664 1 2668 3738
subst 3715 59 3711 3735 3739
mp 3712 3713 3740
* 106 2887
= 3742 1
* 17 9
s 18
* 106 3745
= 3746 1
+ 68 17
* 106 18
+ 3749 106
= 3750 1
+ 71 17
* 106 17
+ 3753 142
+ 3754 106
= 3755 1
+ 70 17
+ 69 3757
+ 142 106
+ 3753 3759
+ 3753 1
= 3760 3761
* 106 6
= 1 3763
mulS 17 1
law 3765
refl 3704
law 3767
subst 3764 3704 3757 3766 3768
refl 3758
law 3770
subst 3762 3757 3704 3769 3771
+ 3754 1
+ 3753 3671
= 3773 3774
* 121 106
+ 3776 5
+ 3777 1
+ 3776 8
= 3778 3779
all 3780
spec 23 69 375
spec 3781 70 3782
spec 3775 17 3783
subst 3756 3758 3705 3772 3784
= 3750 995
refl 3748
law 3787
subst 3786 68 71 375 3788
subst 3751 3752 3705 3785 3789
mulS 17 8
law 3791
subst 3747 3748 3705 3790 3792
= 3742 1634
addS 5 1
law 3795
refl 3703
law 3797
subst 3794 2873 9 3796 3798
subst 3743 3744 3705 3793 3799
intro 3800
gen 3801
mp 3708 3741 3802
gen 3803
gen 3804
mp 75 3702 3805
intro 3806
* 5 170
* 170 5
= 3808 3809
imp 65 3810
all 3811
* 1 0
= 3813 48
ind 65
= 3710 1
* 0 5
= 1 3817
spec 49 1 375
refl 48
law 3820
subst 3818 48 0 3819 3821
mul0 1
law 3823
subst 3816 0 48 3822 3824
mp 3814 3815 3825
* 17 6
= 3827 1
+ 59 5
+ 69 17
= 3830 1
+ 64 5
* 6 17
= 1 3833
spec 62 1 375
spec 61 5 3835
refl 3809
law 3837
subst 3834 3809 3832 3836 3838
= 3830 42
refl 3829
law 3841
subst 3840 59 64 375 3842
subst 3831 3832 3809 3839 3843
mulS 5 1
law 3845
subst 3828 3829 3809 3844 3846
intro 3847
gen 3848
mp 3812 3826 3849
gen 3850
mp 67 3807 3851
intro 3852
* 6 170
+ 3808 170
= 3854 3855
imp 61 3856
all 3857
* 170 0
+ 3813 0
= 3859 3860
ind 61
* 6 0
= 3863 1
= 0 1
+ 3710 0
= 1 3866
add0 3813
law 3868
refl 3860
law 3870
subst 3867 3860 3813 3869 3871
= 1 3710
refl 3813
law 3874
subst 3873 3813 0 3824 3875
subst 3865 3813 3860 3872 3876
mul0 170
law 3878
subst 3864 0 3860 3877 3879
mp 3861 3862 3880
* 153 6
= 3882 1
+ 58 6
* 153 5
+ 3885 153
= 3886 1
+ 60 6
+ 69 5
+ 3889 153
= 3890 1
+ 60 5
s 3892
+ 3889 17
s 3894
= 3895 1
+ 3829 1
s 3897
+ 3830 5
s 3899
= 3900 1
+ 3829 170
+ 3830 6
= 3903 2875
= 1 3827
refl 3808
law 3906
subst 3905 3808 3829 3846 3907
refl 3902
law 3909
subst 3904 3829 3808 3908 3910
= 1 3903
addS 3829 1
law 3913
subst 3912 3902 3898 3914 3910
subst 3901 3902 3855 3911 3915
= 3895 170
+ 3889 1
+ 3719 5
= 3918 3919
+ 3753 5
+ 3921 1
+ 3761 5
= 3922 3923
all 3924
spec 29 59 375
spec 3925 1 3926
spec 3920 5 3927
refl 3893
law 3929
subst 3917 3892 3897 3928 3930
subst 3896 3898 3855 3916 3931
addS 60 5
law 3933
subst 3891 3893 3855 3932 3934
= 3886 2879
refl 3884
law 3937
subst 3936 58 60 375 3938
subst 3887 3888 3855 3935 3939
mulS 6 1
law 3941
subst 3883 3884 3855 3940 3942
intro 3943
gen 3944
mp 3858 3881 3945
gen 3946
mp 63 3853 3947
intro 3948
* 51 170
= 3950 170
imp 56 3951
all 3952
* 51 0
= 3954 0
ind 56
mul0 51
law 3957
mp 3955 3956 3958
* 51 6
= 3960 1
+ 55 51
+ 1649 51
= 3963 1
+ 55 0
s 3965
+ 1649 0
s 3967
= 3968 1
s 55
s 1649
= 3971 170
refl 3970
law 3973
subst 3972 55 1 375 3974
= 3968 170
add0 55
law 3977
refl 3966
law 3979
subst 3976 3965 55 3978 3980
subst 3969 3970 170 3975 3981
addS 55 0
law 3983
subst 3964 3966 170 3982 3984
mulS 51 1
law 3986
subst 3961 3962 170 3985 3987
intro 3988
gen 3989
mp 3953 3959 3990
mp 57 3949 3991
intro 3992
= 1619 1
+ 3813 1
+ 3710 5
= 3996 1
= 3996 13
refl 3995
law 3999
subst 3998 3813 0 3824 4000
subst 3997 2 1 3647 4001
mulS 1 0
law 4003
subst 3994 3995 1 4002 4004
gen 4005
mp 54 3993 4006
intro 4007
* 0 170
= 4009 0
imp 49 4010
all 4011
* 0 0
= 4013 0
ind 49
mul0 0
law 4016
mp 4014 4015 4017
* 0 6
= 4019 1
+ 48 0
+ 3817 0
= 4022 1
add0 48
law 4024
subst 4023 48 0 375 4025
mulS 0 1
law 4027
subst 4020 4021 0 4026 4028
intro 4029
gen 4030
mp 4012 4018 4031
mp 50 4008 4032
intro 4033
= 107 25
imp 4035 1148
= 122 8
imp 4037 954
all 4038
spec 40 17 375
spec 4039 5 4040
spec 4036 1 4041
= 129 1
= 1210 1
spec 14 5 2660
subst 4044 13 8 4045 375
subst 4043 42 8 4046 2996
mp 36 4042 4047
intro 4048
gen 4049
gen 4050
gen 4051
mp 47 4034 4052
intro 4053
+ 17 170
= 4055 2873
imp 4056 37
imp 38 4057
all 4058
= 1706 2664
imp 4060 98
ind 38
subst 3627 2664 1 2668 375
subst 566 1706 1 4063 2894
intro 4064
mp 4061 4062 4065
= 2952 9
inj 25 8
law 4068
+ 106 6
= 4070 1
subst 4071 2873 9 3796 375
= 1 4070
addS 17 1
law 4074
refl 4055
law 4076
subst 4073 4055 2952 4075 4077
subst 2955 4055 9 4072 4078
mp 4067 4069 4079
mp 36 375 4080
intro 4081
intro 4082
gen 4083
mp 4059 4066 4084
gen 4085
gen 4086
mp 41 4054 4087
intro 4088
+ 106 18
= 4090 1
+ 3660 5
= 4092 1
+ 3454 1
+ 17 106
+ 4095 1
+ 17 107
= 4096 4097
spec 1775 17 1776
spec 4098 1 4099
= 4092 13
spec 2238 5 2239
refl 19
law 4103
subst 4101 18 3454 4102 4104
subst 4093 4094 31 4100 4105
= 1 4092
+ 3660 1
+ 106 25
= 4108 4109
spec 2117 5 2118
spec 4110 1 4111
subst 4107 19 20 4112 4104
subst 4091 19 31 4106 4113
gen 4114
gen 4115
gen 4116
mp 35 4089 4117
intro 4118
+ 17 13
+ 129 17
= 1 4121
spec 2117 1 2118
spec 1774 5 4123
refl 26
law 4125
subst 4122 26 4120 4124 4126
= 4090 107
refl 20
law 4129
subst 4128 8 13 2902 4130
subst 4091 4120 26 4127 4131
subst 4093 20 26 4132 4112
gen 4133
gen 4134
gen 4135
mp 30 4119 4136
intro 4137
+ 18 170
+ 17 2873
= 4139 4140
imp 21 4141
all 4142
+ 8 0
+ 5 2664
= 4144 4145
ind 21
+ 18 0
= 4148 1
= 18 25
= 1 1706
refl 2664
law 4152
subst 4151 2664 1 2668 4153
refl 8
law 4155
subst 4150 1 2664 4154 4156
add0 8
law 4158
subst 4149 8 4145 4157 4159
mp 4146 4147 4160
+ 3660 6
= 4162 1
s 19
s 4092
= 4165 1
s 20
s 4090
= 4168 1
+ 17 9
+ 106 3745
= 4171 107
= 1 2887
subst 4173 2873 9 3796 2921
refl 4170
law 4175
subst 4172 9 2873 4174 4176
= 1 4171
addS 17 8
law 4179
subst 4178 4170 4167 4180 4176
subst 4169 4170 4140 4177 4181
= 4165 170
refl 4164
law 4184
subst 4183 19 20 375 4185
subst 4166 4167 4140 4182 4186
addS 18 1
law 4188
subst 4163 4164 4140 4187 4189
intro 4190
gen 4191
mp 4143 4161 4192
gen 4193
gen 4194
mp 24 4138 4195
intro 4196
+ 170 5
= 2873 4198
imp 14 4199
all 4200
= 2664 2
ind 14
+ 0 5
= 1 4204
refl 2
law 4206
subst 4205 2 1 3647 4207
subst 3625 1 2 4208 2668
mp 4202 4203 4209
= 3745 1
s 13
+ 6 17
= 1 4213
spec 11 1 375
spec 10 5 4215
refl 4198
law 4217
subst 4214 4198 4212 4216 4218
= 3745 170
refl 9
law 4221
subst 4220 8 13 375 4222
subst 4211 4212 4198 4219 4223
subst 2888 9 4198 4224 3796
intro 4225
gen 4226
mp 4201 4210 4227
gen 4228
mp 16 4197 4229
intro 4230
+ 6 170
s 2873
= 4232 4233
imp 10 4234
all 4235
+ 170 0
= 4237 2665
ind 10
+ 6 0
= 4240 1
subst 2837 1 2664 4154 2862
add0 170
law 4243
subst 4241 170 2665 4242 4244
mp 4238 4239 4245
+ 153 6
= 4247 1
s 7
s 2889
= 4250 1
s 9
s 3745
= 4253 170
refl 4252
law 4255
subst 4254 9 2873 4174 4256
= 4250 170
refl 4249
law 4259
subst 4258 7 9 375 4260
subst 4251 4252 4233 4257 4261
addS 6 1
law 4263
subst 4248 4249 4233 4262 4264
intro 4265
gen 4266
mp 4236 4246 4267
gen 4268
mp 12 4231 4269
intro 4270
+ 0 170
= 4272 170
imp 3 4273
all 4274
+ 0 0
= 4276 0
ind 3
add0 0
law 4279
mp 4277 4278 4280
+ 0 6
= 4282 1
s 2
s 4204
= 4285 170
refl 4284
law 4287
subst 4286 2 1 375 4288
addS 0 1
law 4290
subst 4283 4284 170 4289 4291
intro 4292
gen 4293
mp 4275 4281 4294
mp 4 4271 4295"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n4 = ((n1 * n1) + n0))) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n4 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n3) → False)) → False) → (n5 = ((n3 * n3) + n2))) → ((((∀ n6 : Nat, (((n3 + n6) = n2) → False)) → False) → (n5 = (((n2 * n2) + n2) + n3))) → False)) → False) → ((((n4 = n5) → (((n0 = n2) → ((n1 = n3) → False)) → False)) → (((((n0 = n2) → ((n1 = n3) → False)) → False) → (n4 = n5)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n4 = ((n1 * n1) + n0))) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n4 = (((n0 * n0) + n0) + n1)))) → ((((∃ n6 : Nat, (((Nat.succ n2) + n6) = n3)) → (n5 = ((n3 * n3) + n2))) ∧ ((∃ n6 : Nat, ((n3 + n6) = n2)) → (n5 = (((n2 * n2) + n2) + n3)))) → (((n4 = n5) → ((n0 = n2) ∧ (n1 = n3))) ∧ (((n0 = n2) ∧ (n1 = n3)) → (n4 = n5))))))))))) :=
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
