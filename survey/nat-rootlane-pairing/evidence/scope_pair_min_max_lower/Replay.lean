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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
v n3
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
+ 0 2
= 29 4
imp 30 6
all 31
imp 32 6
v n1
= 34 11
imp 33 35
= 34 4
imp 20 37
imp 38 6
imp 36 39
imp 40 6
= 2 4
imp 33 42
= 2 11
imp 20 44
imp 45 6
imp 43 46
imp 47 6
* 10 10
+ 49 34
+ 50 2
= 51 11
imp 52 6
all 53
imp 54 6
imp 48 55
imp 41 56
imp 28 57
all 58
all 59
all 60
all 61
all 62"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 2 5
bot
imp 31 32
all 33
imp 34 32
all 35
= 8 6
imp 37 32
all 38
imp 39 32
all 40
= 5 1
= 25 5
imp 43 32
all 44
imp 45 32
imp 42 46
all 47
all 48
v n3
+ 50 1
= 51 17
imp 52 32
all 53
imp 54 32
= 51 5
imp 56 32
all 57
imp 58 32
imp 46 59
imp 55 60
all 61
all 62
all 63
s 17
+ 65 1
= 66 6
imp 67 32
all 68
imp 69 32
imp 46 70
all 71
all 72
= 1 0
imp 74 32
s 1
= 5 76
imp 77 32
all 78
imp 79 32
imp 75 80
all 81
imp 46 32
= 8 17
imp 84 32
all 85
imp 86 32
imp 83 87
all 88
all 89
imp 42 32
= 66 5
imp 92 32
all 93
imp 94 32
imp 91 95
imp 46 96
all 97
all 98
= 7 17
imp 100 32
all 101
imp 102 32
imp 83 103
all 104
all 105
imp 95 32
imp 107 87
all 108
all 109
v n5
s 111
+ 112 1
v n4
= 113 114
imp 115 32
all 116
imp 117 32
imp 118 32
* 17 17
+ 120 5
+ 121 1
= 122 50
imp 123 32
all 124
imp 125 32
hyp
+ 114 1
= 128 111
imp 129 32
all 130
imp 131 32
= 8 114
imp 133 32
all 134
imp 135 32
* 114 114
+ 137 50
* 5 5
+ 139 1
* 111 111
+ 141 114
= 142 1
+ 137 1
* 1 1
+ 145 5
= 146 121
= 1 111
= 1 17
+ 111 1
= 150 114
imp 151 32
all 152
imp 153 32
= 5 50
imp 154 155
= 5 114
imp 132 157
imp 158 32
imp 156 159
mp 158 127 127
intro 161
intro 162
mp 160 127 163
intro 164
dne 165
mp 132 166 127
refl 5
law 168
subst 149 5 114 167 169
refl 114
law 171
subst 148 114 5 170 172
refl 140
law 174
subst 147 5 114 173 175
+ 141 1
+ 141 5
= 177 178
= 1 114
= 1 5
imp 154 180
= 1 50
imp 132 183
imp 184 32
imp 182 185
mp 184 127 127
intro 187
intro 188
mp 186 127 189
intro 190
dne 191
mp 132 192 127
refl 1
law 194
subst 181 1 50 193 195
refl 50
law 197
subst 180 50 1 196 198
refl 144
law 200
subst 179 1 50 199 201
subst 143 144 140 176 202
v n6
* 204 204
+ 205 111
+ 206 1
= 207 5
imp 208 32
all 209
imp 210 32
+ 137 114
+ 212 50
* 50 50
+ 214 114
= 17 215
imp 118 216
= 17 213
imp 132 218
imp 219 32
imp 217 220
mp 219 127 127
intro 222
intro 223
mp 221 127 224
intro 225
dne 226
mp 132 227 127
refl 17
law 229
subst 183 17 213 228 230
+ 142 1
+ 141 111
+ 233 114
= 232 234
imp 235 32
all 236
imp 237 32
= 232 142
imp 239 32
all 240
imp 241 32
= 207 206
imp 243 32
all 244
imp 245 32
imp 211 211
imp 246 247
v n7
* 249 249
+ 250 204
+ 251 1
= 252 17
imp 253 32
all 254
imp 255 32
= 252 5
imp 257 32
all 258
imp 259 32
imp 46 260
imp 256 261
all 262
spec 63 138 127
spec 263 138 264
spec 248 213 265
= 138 138
imp 143 211
spec 48 138 127
spec 268 138 269
refl 138
law 271
mp 267 270 272
mp 242 266 273
+ 111 142
+ 275 1
= 276 234
imp 277 32
all 278
imp 279 32
= 232 275
imp 281 32
all 282
imp 283 32
+ 204 206
= 207 285
imp 286 32
all 287
imp 288 32
+ 285 1
= 290 5
imp 291 32
all 292
imp 293 32
imp 294 211
imp 289 295
+ 114 138
spec 263 297 264
spec 296 213 298
+ 138 114
= 300 297
spec 282 114 127
+ 142 111
= 303 1
+ 114 137
+ 50 305
= 1 275
= 275 1
+ 50 137
+ 114 309
+ 111 128
+ 114 150
= 311 312
+ 204 8
+ 204 1
+ 5 315
= 314 316
all 317
spec 29 114 127
spec 318 50 319
spec 313 137 320
= 275 150
+ 1 141
= 177 323
spec 15 137 127
spec 324 50 325
refl 297
law 327
subst 322 138 309 326 328
subst 308 310 306 321 329
subst 307 297 306 330 328
+ 309 114
+ 114 141
+ 333 111
= 334 1
+ 50 212
+ 114 233
= 337 128
spec 324 114 325
refl 336
law 340
subst 338 212 305 339 341
+ 333 1
+ 114 177
= 343 344
+ 111 5
+ 346 1
+ 111 8
= 347 348
all 349
spec 23 50 127
spec 350 137 351
spec 345 114 352
subst 335 336 306 342 353
+ 1 111
= 303 355
refl 300
law 357
subst 356 138 309 326 358
subst 304 332 306 354 359
subst 304 306 297 331 360
mp 301 302 361
intro 362
mp 284 299 363
= 297 213
imp 308 294
spec 48 297 127
spec 366 213 367
= 1 234
= 234 1
+ 305 50
+ 111 141
+ 372 114
= 373 1
+ 372 1
+ 111 177
= 375 376
+ 204 5
+ 378 1
= 379 314
all 380
spec 23 114 127
spec 381 137 382
spec 377 50 383
subst 374 297 310 329 384
subst 374 310 306 321 385
+ 1 114
= 234 387
refl 213
law 389
subst 388 212 305 339 390
subst 370 371 306 386 391
subst 369 213 306 392 390
subst 308 306 213 393 330
mp 365 368 394
mp 280 364 395
mp 238 274 396
subst 211 213 17 231 397
subst 136 138 140 203 398
intro 399
s 204
+ 401 1
= 402 5
imp 403 32
all 404
imp 405 32
imp 406 32
= 8 204
imp 408 32
all 409
imp 410 32
imp 407 411
spec 109 114 127
spec 412 50 413
mp 119 414 127
mp 132 400 415
mp 126 127 416
intro 417
+ 137 111
= 419 1
+ 214 1
mp 156 127 127
intro 422
intro 423
mp 160 127 424
intro 425
dne 426
mp 154 427 127
subst 149 5 50 428 169
subst 180 50 5 429 198
subst 147 5 50 430 175
+ 137 5
= 144 432
mp 182 127 127
intro 434
intro 435
mp 186 127 436
intro 437
dne 438
mp 154 439 127
subst 181 1 114 440 195
subst 148 114 1 441 172
refl 421
law 443
subst 433 1 114 442 444
subst 420 421 140 431 445
= 215 17
+ 141 204
+ 448 1
= 449 5
imp 450 32
all 451
imp 452 32
imp 420 453
spec 48 215 127
spec 454 17 455
mp 217 127 127
intro 457
intro 458
mp 221 127 459
intro 460
dne 461
mp 118 462 127
subst 183 17 215 463 230
mp 447 456 464
subst 136 215 140 446 465
intro 466
= 150 112
imp 468 32
all 469
imp 470 32
= 315 401
imp 472 32
all 473
imp 474 32
= 315 5
imp 476 32
all 477
imp 478 32
imp 406 479
imp 475 480
+ 249 1
= 482 17
imp 483 32
all 484
imp 485 32
= 482 5
imp 487 32
all 488
imp 489 32
imp 46 490
imp 486 491
all 492
s 114
spec 63 114 127
spec 493 494 495
spec 481 50 496
spec 40 114 127
mp 471 497 498
mp 118 499 127
mp 154 467 500
mp 126 127 501
intro 502
mp 119 418 503
intro 504
dne 505
intro 506
intro 507
intro 508
gen 509
gen 510
gen 511
gen 512
gen 513
intro 514
imp 87 32
spec 105 1 127
spec 104 5 517
mp 516 518 127
mp 95 127 519
intro 520
dne 521
intro 522
gen 523
gen 524
mp 110 515 525
intro 526
imp 181 32
spec 98 1 127
spec 97 5 529
imp 59 32
= 8 50
imp 532 32
all 533
imp 534 32
imp 531 535
spec 89 5 127
spec 536 1 537
mp 83 538 127
mp 87 530 539
= 17 1
imp 541 59
spec 48 5 127
spec 542 1 543
subst 181 1 5 127 195
mp 42 544 545
mp 46 127 546
intro 547
mp 528 540 548
intro 549
gen 550
gen 551
mp 106 527 552
intro 553
s 50
+ 555 1
= 556 17
imp 557 32
all 558
imp 559 32
spec 81 1 127
mp 75 561 127
+ 494 1
= 563 50
imp 564 32
all 565
imp 566 32
spec 565 1 127
+ 494 5
= 569 1
+ 50 5
+ 114 17
= 1 572
refl 571
law 574
subst 573 571 17 127 575
subst 183 17 571 576 230
= 569 128
subst 149 5 76 127 169
s 0
+ 1 50
+ 580 581
+ 50 76
+ 114 6
= 1 584
= 584 1
+ 580 1
+ 50 587
+ 580 5
+ 114 589
= 590 1
+ 580 51
+ 114 5
+ 580 593
= 594 587
= 128 387
spec 15 50 127
spec 596 1 597
refl 592
law 599
subst 595 51 581 598 600
+ 114 587
+ 580 128
= 602 603
+ 5 150
= 348 605
all 606
spec 29 50 127
spec 607 580 608
spec 604 1 609
subst 591 592 582 601 610
= 584 128
= 6 1
+ 1 580
spec 15 1 127
spec 14 580 615
+ 5 580
= 1 617
= 617 1
+ 1 0
s 620
+ 5 0
s 622
= 623 76
add0 1
law 625
refl 621
law 627
subst 624 620 1 626 628
addS 1 0
law 630
subst 619 621 76 629 631
refl 614
law 633
subst 618 614 76 632 634
subst 613 614 587 616 635
refl 583
law 637
subst 612 76 587 636 638
subst 586 588 582 611 639
subst 585 583 582 640 638
+ 580 50
+ 642 1
+ 580 114
+ 644 5
= 645 1
+ 644 1
= 647 603
+ 589 1
+ 580 8
= 649 650
all 651
spec 23 580 127
spec 652 50 653
spec 648 1 654
subst 646 592 582 601 655
= 569 13
= 494 1
+ 50 580
spec 596 580 597
+ 114 580
= 1 661
= 661 1
+ 50 0
s 664
+ 114 0
s 666
= 667 76
add0 50
law 669
refl 665
law 671
subst 668 664 50 670 672
addS 50 0
law 674
subst 663 665 555 673 675
refl 659
law 677
subst 662 659 555 676 678
subst 658 659 642 660 679
refl 556
law 681
subst 657 555 642 680 682
subst 570 643 582 656 683
subst 570 582 583 641 684
subst 578 76 5 579 685
subst 570 571 17 577 686
mp 557 568 687
intro 688
mp 567 127 689
intro 690
gen 691
mp 79 562 692
intro 693
dne 694
mp 560 127 695
intro 696
= 17 5
= 50 1
= 50 51
subst 181 1 0 127 195
= 1 664
+ 17 0
add0 17
law 704
refl 703
law 706
subst 702 703 17 705 707
subst 700 0 1 701 708
subst 699 25 5 127 709
mp 698 127 710
intro 711
dne 712
mp 560 127 713
intro 714
mp 75 697 715
intro 716
dne 717
mp 560 127 718
intro 719
gen 720
mp 45 127 721
intro 722
dne 723
intro 724
intro 725
gen 726
gen 727
mp 99 554 728
intro 729
= 8 65
imp 731 32
all 732
imp 733 32
imp 107 734
all 735
imp 89 736
all 737
imp 35 32
= 8 0
imp 740 32
all 741
imp 742 32
imp 739 743
all 744
ind 89
spec 35 1 127
mp 35 127 747
intro 748
dne 749
intro 750
gen 751
mp 745 746 752
= 25 555
imp 754 32
all 755
imp 756 32
= 8 494
imp 758 32
all 759
imp 760 32
spec 72 1 127
spec 71 17 762
= 128 5
imp 764 32
all 765
imp 766 32
imp 767 32
imp 768 136
spec 769 1 127
= 563 5
imp 771 32
all 772
imp 773 32
= 563 6
imp 775 32
all 776
imp 777 32
imp 767 778
spec 72 17 127
spec 779 1 780
mp 59 781 127
subst 774 76 5 579 782
mp 560 127 783
intro 784
mp 531 770 785
mp 535 763 786
subst 761 76 5 579 787
mp 757 127 788
intro 789
gen 790
mp 79 562 791
intro 792
dne 793
mp 734 127 794
intro 795
= 8 555
imp 797 32
all 798
imp 799 32
spec 35 6 127
subst 800 0 1 701 801
mp 734 127 802
intro 803
mp 75 796 804
intro 805
dne 806
intro 807
gen 808
intro 809
gen 810
mp 738 753 811
mp 90 730 812
intro 813
= 76 0
imp 815 32
= 6 76
imp 817 32
all 818
imp 819 32
imp 816 820
imp 81 821
all 822
= 0 0
imp 824 32
= 0 76
imp 826 32
all 827
imp 828 32
imp 825 829
ind 81
refl 0
law 832
mp 824 127 833
intro 834
dne 835
intro 836
mp 830 831 837
= 76 76
spec 818 1 127
refl 76
law 841
mp 839 840 842
intro 843
intro 844
intro 845
gen 846
mp 823 838 847
mp 82 814 848
intro 849
= 556 65
imp 851 32
all 852
imp 853 32
spec 852 1 127
+ 555 5
= 856 76
= 1 571
refl 25
law 859
subst 858 25 5 127 860
subst 149 5 25 861 169
= 856 1
+ 1 17
+ 580 864
s 25
s 571
= 1 867
= 867 1
+ 864 580
+ 5 50
+ 871 580
= 872 1
+ 580 17
+ 1 874
+ 5 587
= 876 650
spec 29 1 127
spec 28 580 878
spec 877 17 879
+ 17 580
+ 1 881
+ 5 659
= 883 8
= 51 581
spec 15 17 127
spec 885 580 886
refl 882
law 888
subst 884 881 874 887 889
+ 871 1
+ 5 51
= 891 892
spec 23 1 127
spec 22 17 894
spec 893 580 895
subst 873 882 875 890 896
subst 873 875 865 880 897
s 864
= 1 872
+ 864 0
s 901
+ 871 0
s 903
= 904 76
add0 864
law 906
refl 902
law 908
subst 905 901 864 907 909
addS 864 0
law 911
subst 873 902 899 910 912
refl 870
law 914
subst 900 870 899 913 915
= 867 76
spec 885 1 886
refl 866
law 919
subst 917 25 864 918 920
subst 869 899 870 916 921
subst 869 870 865 898 922
subst 868 866 865 923 920
+ 874 1
+ 642 5
= 926 1
+ 580 25
+ 580 571
= 929 587
refl 928
law 931
subst 930 25 864 918 932
= 643 592
spec 652 17 653
spec 934 1 935
subst 927 928 865 933 936
= 856 13
= 555 1
= 1 659
= 659 1
s 703
= 665 76
refl 942
law 944
subst 943 703 17 705 945
addS 17 0
law 947
subst 941 942 65 946 948
refl 881
law 950
subst 940 881 65 949 951
subst 939 881 874 887 952
refl 66
law 954
subst 938 65 874 953 955
subst 863 925 865 937 956
subst 863 865 866 924 957
subst 857 25 5 862 958
mp 67 855 959
intro 960
mp 854 127 961
intro 962
gen 963
mp 45 127 964
intro 965
dne 966
intro 967
gen 968
gen 969
mp 73 850 970
intro 971
= 128 17
imp 973 32
all 974
imp 975 32
= 150 50
imp 977 32
all 978
imp 979 32
+ 114 8
= 981 17
spec 978 8 127
+ 111 18
= 984 1
= 1 593
refl 51
law 987
subst 986 51 17 127 988
subst 183 17 51 989 230
= 984 13
+ 111 17
= 1 992
refl 593
law 994
subst 993 593 50 127 995
subst 180 50 593 996 198
+ 5 114
+ 1 998
+ 593 1
+ 992 5
= 1 1001
= 1001 1
+ 998 1
+ 17 111
+ 1005 5
= 1006 1
+ 5 387
+ 50 8
= 1009 892
all 1010
spec 29 5 127
spec 1011 1 1012
spec 27 114 1013
+ 5 128
+ 17 346
= 1016 25
= 150 355
spec 15 114 127
spec 1018 1 1019
refl 1015
law 1021
subst 1017 128 387 1020 1022
+ 1005 1
+ 17 150
= 1024 1025
+ 571 1
= 1027 1009
all 1028
spec 23 5 127
spec 1029 114 1030
spec 1026 1 1031
subst 1007 1015 1008 1023 1032
subst 1007 1008 999 1014 1033
= 1001 13
spec 1018 5 1019
refl 1000
law 1037
subst 1035 593 998 1036 1038
subst 1003 1004 999 1034 1039
subst 1002 1000 999 1040 1038
+ 114 13
+ 5 17
+ 111 1043
= 1044 1
+ 1 593
+ 5 992
= 1047 8
refl 1046
law 1049
subst 1048 593 998 1036 1050
spec 318 1 319
spec 606 5 1052
subst 1045 1046 999 1051 1053
= 984 150
= 25 864
spec 15 5 127
spec 1056 1 1057
refl 981
law 1059
subst 1055 8 13 1058 1060
subst 985 1042 999 1054 1061
subst 985 999 1000 1041 1062
subst 991 593 50 997 1063
subst 985 51 17 990 1064
mp 982 983 1065
intro 1066
mp 980 127 1067
intro 1068
gen 1069
mp 54 127 1070
intro 1071
dne 1072
mp 976 127 1073
intro 1074
gen 1075
mp 54 127 1076
intro 1077
dne 1078
intro 1079
intro 1080
gen 1081
gen 1082
gen 1083
mp 64 972 1084
intro 1085
= 622 1
spec 44 0 127
= 703 1
add0 5
law 1090
subst 1089 5 1 127 1091
mp 1087 1088 1092
intro 1093
intro 1094
gen 1095
gen 1096
mp 49 1086 1097
intro 1098
= 614 76
spec 38 580 127
= 1 6
subst 1102 76 587 636 842
subst 619 587 76 1103 616
mp 1100 1101 1104
intro 1105
gen 1106
mp 41 1099 1107
intro 1108
spec 33 1 127
spec 3 1 127
mp 3 1110 1111
intro 1112
gen 1113
mp 36 1109 1114
intro 1115
+ 50 18
= 1117 1
+ 50 17
+ 1119 5
= 1120 1
+ 1043 1
+ 17 50
+ 1123 1
+ 17 51
= 1124 1125
spec 1029 17 1030
spec 1126 1 1127
= 1120 13
spec 885 5 886
refl 19
law 1131
subst 1129 18 1043 1130 1132
subst 1121 1122 26 1128 1133
= 1 1120
+ 1119 1
+ 50 25
= 1136 1137
= 1000 981
all 1139
spec 23 17 127
spec 1140 5 1141
spec 1138 1 1142
subst 1135 19 20 1143 1132
subst 1118 19 26 1134 1144
gen 1145
gen 1146
gen 1147
mp 30 1116 1148
intro 1149
+ 18 76
+ 5 76
+ 17 1152
= 1151 1153
imp 21 1154
all 1155
+ 8 0
+ 5 620
= 1157 1158
ind 21
+ 18 0
= 1161 1
= 18 25
= 1 622
refl 620
law 1165
subst 1164 620 1 626 1166
refl 8
law 1168
subst 1163 1 620 1167 1169
add0 8
law 1171
subst 1162 8 1158 1170 1172
mp 1159 1160 1173
+ 1119 6
= 1175 1
s 19
s 1120
= 1178 1
s 20
s 1117
= 1181 1
+ 17 9
s 18
+ 50 1184
= 1185 51
+ 17 6
= 1 1187
addS 5 1
law 1189
refl 1152
law 1191
subst 1188 1152 9 1190 1192
refl 1183
law 1194
subst 1186 9 1152 1193 1195
= 1 1185
addS 17 8
law 1198
subst 1197 1183 1180 1199 1195
subst 1182 1183 1153 1196 1200
= 1178 76
refl 1177
law 1203
subst 1202 19 20 127 1204
subst 1179 1180 1153 1201 1205
addS 18 1
law 1207
subst 1176 1177 1153 1206 1208
intro 1209
gen 1210
mp 1156 1174 1211
gen 1212
gen 1213
mp 24 1150 1214
intro 1215
+ 76 5
= 1152 1217
imp 14 1218
all 1219
= 620 2
ind 14
+ 0 5
= 1 1223
refl 2
law 1225
subst 1224 2 1 1111 1226
subst 1087 1 2 1227 626
mp 1221 1222 1228
= 1187 1
= 1184 1
s 13
+ 6 17
= 1 1233
spec 11 1 127
spec 10 5 1235
refl 1217
law 1237
subst 1234 1217 1232 1236 1238
= 1184 76
refl 9
law 1241
subst 1240 8 13 127 1242
subst 1231 1232 1217 1239 1243
subst 1230 9 1217 1244 1190
intro 1245
gen 1246
mp 1220 1229 1247
gen 1248
mp 16 1216 1249
intro 1250
+ 6 76
s 1152
= 1252 1253
imp 10 1254
all 1255
+ 76 0
= 1257 621
ind 10
+ 6 0
= 1260 1
subst 817 1 620 1167 842
add0 76
law 1263
subst 1261 76 621 1262 1264
mp 1258 1259 1265
+ 65 6
= 1267 1
s 7
+ 65 5
s 1270
= 1271 1
s 9
s 1184
= 1274 76
refl 1273
law 1276
subst 1275 9 1152 1193 1277
= 1271 76
refl 1269
law 1280
subst 1279 7 9 127 1281
subst 1272 1273 1253 1278 1282
addS 6 1
law 1284
subst 1268 1269 1253 1283 1285
intro 1286
gen 1287
mp 1256 1266 1288
gen 1289
mp 12 1251 1290
intro 1291
+ 0 76
= 1293 76
imp 3 1294
all 1295
+ 0 0
= 1297 0
ind 3
add0 0
law 1300
mp 1298 1299 1301
+ 0 6
= 1303 1
s 2
s 1223
= 1306 76
refl 1305
law 1308
subst 1307 2 1 127 1309
addS 0 1
law 1311
subst 1304 1305 76 1310 1312
intro 1313
gen 1314
mp 1296 1302 1315
mp 4 1292 1316"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n3 = n0)) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n4 = n0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n4 = n1)) → False)) → False) → ((∀ n5 : Nat, (((((n3 * n3) + n4) + n5) = n2) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n3 = n0))) → ((((∃ n5 : Nat, ((n0 + n5) = n1)) → (n4 = n0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n4 = n1))) → (∃ n5 : Nat, ((((n3 * n3) + n4) + n5) = n2)))))))))) :=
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
