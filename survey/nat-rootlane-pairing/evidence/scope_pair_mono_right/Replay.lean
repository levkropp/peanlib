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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n5
s 10
+ 11 2
= 12 0
imp 13 6
all 14
imp 15 6
v n1
* 4 4
+ 18 0
= 17 19
imp 16 20
+ 0 2
= 22 10
imp 23 6
all 24
imp 25 6
* 0 0
+ 27 0
+ 28 4
= 17 29
imp 26 30
imp 31 6
imp 21 32
imp 33 6
= 12 4
imp 35 6
all 36
imp 37 6
v n2
* 39 39
+ 40 0
= 2 41
imp 38 42
+ 4 2
= 44 10
imp 45 6
all 46
imp 47 6
+ 28 39
= 2 49
imp 48 50
imp 51 6
imp 43 52
imp 53 6
s 39
+ 55 2
= 56 17
imp 57 6
all 58
imp 59 6
imp 54 60
imp 34 61
imp 9 62
all 63
all 64
all 65
all 66
all 67"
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
= 8 5
bot
imp 70 71
all 72
imp 73 71
all 74
= 2 5
imp 76 71
all 77
imp 78 71
all 79
= 8 6
imp 81 71
all 82
imp 83 71
all 84
= 5 1
= 25 5
imp 87 71
all 88
imp 89 71
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 71
all 97
imp 98 71
= 95 5
imp 100 71
all 101
imp 102 71
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 71
all 112
imp 113 71
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 71
all 119
imp 120 71
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 71
all 132
imp 133 71
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 71
all 144
imp 145 71
imp 90 146
all 147
all 148
= 1 0
imp 150 71
s 1
= 5 152
imp 153 71
all 154
imp 155 71
imp 151 156
all 157
imp 90 71
= 8 17
imp 160 71
all 161
imp 162 71
imp 159 163
all 164
all 165
imp 86 71
= 142 5
imp 168 71
all 169
imp 170 71
imp 167 171
imp 90 172
all 173
all 174
= 7 17
imp 176 71
all 177
imp 178 71
imp 159 179
all 180
all 181
imp 171 71
imp 183 163
all 184
all 185
s 109
+ 187 1
= 188 94
imp 189 71
all 190
imp 191 71
s 115
+ 193 1
= 194 117
imp 195 71
all 196
imp 197 71
imp 90 198
imp 192 199
all 200
all 201
all 202
all 203
* 5 5
s 205
+ 206 1
* 6 6
= 207 208
imp 209 71
all 210
imp 211 71
all 212
v n5
s 214
+ 215 1
= 216 109
imp 217 71
all 218
imp 219 71
imp 220 71
hyp
= 110 214
imp 223 71
all 224
imp 225 71
= 216 94
imp 227 71
all 228
imp 229 71
imp 230 71
= 95 214
imp 232 71
all 233
imp 234 71
* 109 109
+ 236 109
+ 237 94
= 1 17
* 94 94
+ 240 109
= 5 241
imp 220 242
= 5 238
imp 226 244
imp 245 71
imp 243 246
mp 245 222 222
intro 248
intro 249
mp 247 222 250
intro 251
dne 252
mp 226 253 222
refl 5
law 255
subst 239 5 238 254 256
v n6
* 258 258
+ 259 258
+ 260 214
s 261
+ 262 1
= 263 5
imp 264 71
all 265
imp 266 71
+ 237 17
= 1 5
* 17 17
+ 270 109
= 1 271
imp 230 272
= 1 268
imp 235 274
imp 275 71
imp 273 276
mp 275 222 222
intro 278
intro 279
mp 277 222 280
intro 281
dne 282
mp 235 283 222
refl 1
law 285
subst 269 1 268 284 286
* 214 214
+ 288 214
+ 109 289
s 290
+ 291 1
+ 289 94
= 292 293
imp 294 71
all 295
imp 296 71
+ 289 109
s 298
+ 299 1
= 300 291
imp 301 71
all 302
imp 303 71
+ 214 260
s 305
= 263 306
imp 307 71
all 308
imp 309 71
+ 306 1
= 311 5
imp 312 71
all 313
imp 314 71
imp 315 267
imp 310 316
v n7
* 318 318
+ 319 318
+ 320 258
s 321
+ 322 1
= 323 17
imp 324 71
all 325
imp 326 71
= 323 5
imp 328 71
all 329
imp 330 71
imp 90 331
imp 327 332
all 333
+ 94 237
s 335
s 238
spec 107 337 222
spec 334 336 338
spec 317 268 339
= 337 336
= 299 1
imp 342 267
spec 92 337 222
spec 343 336 344
+ 109 236
+ 94 346
+ 39 347
= 1 291
= 291 1
+ 347 39
+ 214 288
+ 109 352
+ 353 39
= 354 1
+ 39 346
+ 94 356
+ 39 1
+ 109 358
+ 39 110
= 359 360
+ 214 8
+ 214 1
+ 5 363
= 362 364
all 365
spec 34 94 222
spec 366 39 367
spec 361 346 368
+ 346 39
+ 94 370
+ 352 39
+ 109 372
= 373 110
= 372 1
+ 39 236
+ 109 376
+ 214 358
+ 39 363
= 378 379
+ 258 8
+ 258 1
+ 5 382
= 381 383
all 384
spec 34 109 222
spec 385 39 386
spec 380 236 387
+ 236 39
+ 109 389
+ 288 39
+ 214 391
= 392 363
+ 288 1
+ 1 288
= 394 395
spec 15 236 222
spec 396 39 397
refl 390
law 399
subst 393 389 376 398 400
+ 352 1
+ 214 394
= 402 403
+ 258 5
+ 405 1
= 406 381
all 407
spec 23 109 222
spec 408 236 409
spec 404 39 410
subst 375 390 377 401 411
subst 375 377 356 388 412
refl 371
law 414
subst 374 370 356 413 415
+ 353 1
+ 109 402
= 417 418
+ 214 5
+ 420 1
= 421 362
all 422
spec 23 94 222
spec 423 346 424
spec 419 39 425
subst 355 371 357 416 426
subst 355 357 348 369 427
s 347
= 1 354
+ 347 0
s 431
+ 353 0
s 433
= 434 152
add0 347
law 436
refl 432
law 438
subst 435 431 347 437 439
addS 347 0
law 441
subst 355 432 429 440 442
refl 351
law 444
subst 430 351 429 443 445
= 291 152
= 290 110
spec 396 109 397
refl 335
law 450
subst 448 237 346 449 451
refl 336
law 453
subst 447 335 347 452 454
subst 350 429 351 446 455
subst 350 351 348 428 456
subst 349 336 348 457 454
= 299 152
= 298 1
+ 346 94
+ 352 109
= 462 1
+ 94 236
+ 109 464
+ 214 110
+ 109 363
= 466 467
spec 385 94 386
spec 468 236 469
+ 236 94
+ 109 471
+ 288 109
+ 214 473
= 474 363
spec 396 94 397
refl 472
law 477
subst 475 471 464 476 478
spec 404 94 410
subst 463 472 465 479 480
subst 463 465 347 470 481
+ 1 109
= 298 483
refl 238
law 485
subst 484 237 346 449 486
subst 460 461 347 482 487
refl 337
law 489
subst 459 238 347 488 490
subst 342 429 351 446 491
subst 342 351 348 428 492
subst 342 348 336 458 493
mp 341 345 494
mp 304 340 495
+ 94 289
+ 497 1
= 498 293
imp 499 71
all 500
imp 501 71
= 292 497
imp 503 71
all 504
imp 505 71
+ 109 260
= 311 507
imp 508 71
all 509
imp 510 71
+ 507 1
= 512 5
imp 513 71
all 514
imp 515 71
imp 516 315
imp 511 517
+ 258 320
s 519
+ 520 1
= 521 17
imp 522 71
all 523
imp 524 71
= 521 5
imp 526 71
all 527
imp 528 71
imp 90 529
imp 525 530
all 531
+ 17 237
spec 107 336 222
spec 532 533 534
spec 518 268 535
+ 289 1
= 537 289
imp 538 71
all 539
imp 540 71
+ 260 1
= 542 5
imp 543 71
all 544
imp 545 71
+ 109 5
= 311 547
imp 548 71
all 549
imp 550 71
imp 546 551
imp 220 552
s 258
+ 554 1
= 555 214
imp 556 71
all 557
imp 558 71
+ 258 17
s 560
+ 561 1
= 562 420
imp 563 71
all 564
imp 565 71
imp 90 566
imp 559 567
all 568
s 318
+ 570 1
= 571 94
imp 572 71
all 573
imp 574 71
+ 318 17
s 576
+ 577 1
= 578 117
imp 579 71
all 580
imp 581 71
imp 90 582
imp 575 583
all 584
all 585
spec 203 94 222
spec 586 17 587
spec 569 237 588
spec 553 237 589
mp 192 590 222
spec 74 237 222
mp 541 591 592
mp 506 536 593
= 533 268
= 497 1
imp 596 516
spec 92 533 222
spec 597 268 598
+ 17 346
= 1 293
= 293 1
+ 346 17
+ 352 94
= 604 1
+ 17 236
+ 109 606
+ 214 95
+ 94 363
= 608 609
spec 385 17 386
spec 610 236 611
+ 236 17
+ 109 613
+ 288 94
+ 214 615
= 616 363
spec 396 17 397
refl 614
law 619
subst 617 613 606 618 620
spec 404 17 410
subst 605 614 607 621 622
subst 605 607 600 612 623
+ 1 94
= 293 625
refl 268
law 627
subst 626 237 346 449 628
subst 602 603 600 624 629
subst 601 268 600 630 628
= 497 95
refl 533
law 633
subst 632 237 346 449 634
subst 596 600 268 631 635
mp 595 599 636
mp 502 594 637
mp 297 496 638
subst 267 268 1 287 639
subst 179 238 5 257 640
intro 641
= 555 5
imp 643 71
all 644
imp 645 71
imp 646 71
= 8 258
imp 648 71
all 649
imp 650 71
imp 647 651
spec 185 109 222
spec 652 17 653
mp 231 654 222
mp 235 642 655
mp 171 222 656
intro 657
mp 273 222 222
intro 659
intro 660
mp 277 222 661
intro 662
dne 663
mp 230 664 222
subst 269 1 271 665 286
* 215 215
+ 667 1
+ 240 214
= 668 669
imp 670 71
all 671
imp 672 71
= 300 667
imp 674 71
all 675
imp 676 71
* 554 554
= 263 678
imp 679 71
all 680
imp 681 71
+ 678 1
= 683 5
imp 684 71
all 685
imp 686 71
imp 687 267
imp 682 688
* 187 187
spec 334 690 338
spec 689 271 691
+ 214 214
+ 288 693
s 694
+ 695 1
= 696 667
imp 697 71
all 698
imp 699 71
= 300 695
imp 701 71
all 702
imp 703 71
+ 258 258
+ 259 705
s 706
= 263 707
imp 708 71
all 709
imp 710 71
+ 707 1
= 712 5
imp 713 71
all 714
imp 715 71
imp 716 267
imp 711 717
+ 109 109
+ 236 719
s 720
spec 334 721 338
spec 718 690 722
+ 298 1
= 724 694
imp 725 71
all 726
imp 727 71
+ 261 1
= 729 5
imp 730 71
all 731
imp 732 71
= 263 6
imp 734 71
all 735
imp 736 71
imp 733 737
spec 148 238 222
spec 738 720 739
= 724 298
imp 741 71
all 742
imp 743 71
= 729 261
imp 745 71
all 746
imp 747 71
imp 733 733
imp 748 749
+ 321 1
= 751 17
imp 752 71
all 753
imp 754 71
= 751 5
imp 756 71
all 757
imp 758 71
imp 90 759
imp 755 760
all 761
spec 107 238 222
spec 762 238 763
spec 750 720 764
= 238 238
imp 460 733
spec 92 238 222
spec 767 238 768
mp 766 769 486
mp 744 765 770
+ 289 214
+ 772 1
= 773 694
imp 774 71
all 775
imp 776 71
= 724 772
imp 778 71
all 779
imp 780 71
+ 260 258
= 729 782
imp 783 71
all 784
imp 785 71
+ 782 1
= 787 5
imp 788 71
all 789
imp 790 71
imp 791 733
imp 786 792
+ 237 109
spec 762 794 763
spec 793 720 795
= 542 260
imp 797 71
all 798
imp 799 71
= 363 5
imp 801 71
all 802
imp 803 71
+ 260 5
= 729 805
imp 806 71
all 807
imp 808 71
imp 804 809
imp 800 810
+ 320 1
= 812 320
imp 813 71
all 814
imp 815 71
+ 320 17
+ 817 1
+ 320 5
= 818 819
imp 820 71
all 821
imp 822 71
imp 90 823
imp 816 824
all 825
v n8
* 827 827
+ 828 827
+ 829 1
= 830 94
imp 831 71
all 832
imp 833 71
+ 829 17
+ 835 1
= 836 117
imp 837 71
all 838
imp 839 71
imp 90 840
imp 834 841
all 842
all 843
spec 126 237 222
spec 844 237 845
spec 826 94 846
spec 811 109 847
mp 541 848 592
mp 226 849 222
mp 781 796 850
= 794 720
= 772 1
imp 853 791
spec 92 794 222
spec 854 720 855
+ 109 346
= 1 694
= 694 1
+ 109 237
+ 214 289
= 861 363
refl 860
law 863
subst 862 237 346 449 864
+ 288 363
= 866 403
+ 259 8
+ 259 1
+ 5 869
= 868 870
all 871
spec 34 236 222
spec 872 109 873
spec 867 109 874
subst 859 860 857 865 875
refl 720
law 877
subst 858 720 857 876 878
+ 346 109
+ 352 214
= 881 1
spec 404 109 410
subst 882 860 857 865 883
+ 1 214
= 772 885
refl 794
law 887
subst 886 237 346 449 888
subst 853 880 857 884 889
subst 853 857 720 879 890
mp 852 856 891
mp 777 851 892
mp 728 771 893
mp 728 740 894
mp 704 723 895
= 668 667
imp 897 71
all 898
imp 899 71
= 712 678
imp 901 71
all 902
imp 903 71
imp 687 716
imp 904 905
+ 318 318
+ 319 907
s 908
+ 909 1
= 910 17
imp 911 71
all 912
imp 913 71
= 910 5
imp 915 71
all 916
imp 917 71
imp 90 918
imp 914 919
all 920
spec 107 721 222
spec 921 690 922
spec 906 690 923
= 721 690
= 695 1
imp 926 716
spec 92 721 222
spec 927 690 928
+ 39 857
= 1 667
= 667 1
+ 39 109
* 933 933
+ 39 214
* 935 935
= 936 1
+ 933 346
+ 935 1
= 939 379
+ 39 5
+ 941 1
+ 39 8
= 942 943
all 944
spec 23 39 222
spec 945 109 946
spec 940 346 947
* 39 933
* 109 933
+ 949 950
* 39 935
* 214 935
+ 952 953
= 954 1
+ 933 950
+ 935 953
= 957 939
= 953 1
* 109 39
+ 960 236
* 214 39
+ 962 288
= 963 395
spec 41 109 222
refl 961
law 966
subst 964 960 109 965 967
* 214 358
* 214 1
+ 962 970
= 969 971
* 258 8
* 258 5
* 258 1
+ 974 975
= 973 976
all 977
spec 62 109 222
spec 978 39 979
spec 972 109 980
subst 959 961 346 968 981
refl 956
law 983
subst 958 950 346 982 984
+ 1 953
= 954 986
= 952 1
* 39 39
* 39 109
+ 989 990
* 39 214
+ 989 992
= 993 1
+ 39 990
+ 39 992
= 996 358
spec 44 109 222
refl 995
law 999
subst 997 990 109 998 1000
+ 1 992
= 993 1002
spec 44 39 222
refl 991
law 1005
subst 1003 989 39 1004 1006
subst 994 995 933 1001 1007
* 39 358
+ 989 43
= 1009 1010
* 39 8
* 39 5
+ 1013 43
= 1012 1014
all 1015
spec 62 39 222
spec 1016 39 1017
spec 1011 109 1018
subst 988 991 933 1008 1019
refl 951
law 1021
subst 987 949 933 1020 1022
subst 955 956 938 985 1023
* 935 1
+ 43 970
= 1025 1026
* 941 1
+ 43 47
= 1028 1029
all 1030
spec 68 39 222
spec 1031 109 1032
spec 1027 933 1033
subst 937 951 938 1024 1034
subst 937 938 930 948 1035
* 933 187
* 935 215
= 1038 1025
= 215 1
+ 109 39
= 363 885
spec 15 109 222
spec 1042 39 1043
+ 214 39
= 1 1045
= 1045 1
+ 109 0
s 1048
+ 214 0
s 1050
= 1051 152
add0 109
law 1053
refl 1049
law 1055
subst 1052 1048 109 1054 1056
addS 109 0
law 1058
subst 1047 1049 187 1057 1059
refl 1041
law 1061
subst 1046 1041 187 1060 1062
subst 1040 1041 933 1044 1063
refl 1037
law 1065
subst 1039 187 933 1064 1066
* 1 215
= 667 1068
refl 690
law 1070
subst 1069 187 933 1064 1071
subst 932 1037 934 1067 1072
subst 932 934 930 1036 1073
subst 931 690 930 1074 1071
+ 857 39
+ 214 352
+ 1077 39
= 1078 1
+ 109 356
spec 380 346 387
+ 109 370
+ 214 372
= 1083 363
refl 1082
law 1085
subst 1084 370 356 413 1086
+ 1077 1
+ 214 402
= 1088 1089
spec 408 346 409
spec 1090 39 1091
subst 1079 1082 1080 1087 1092
subst 1079 1080 930 1081 1093
s 857
= 1 1078
+ 857 0
s 1097
+ 1077 0
s 1099
= 1100 152
add0 857
law 1102
refl 1098
law 1104
subst 1101 1097 857 1103 1105
addS 857 0
law 1107
subst 1079 1098 1095 1106 1108
refl 1076
law 1110
subst 1096 1076 1095 1109 1111
= 695 152
refl 721
law 1114
subst 1113 720 857 876 1115
subst 926 1095 1076 1112 1116
subst 926 1076 930 1094 1117
subst 926 930 690 1075 1118
mp 925 929 1119
mp 700 924 1120
= 683 678
imp 1122 71
all 1123
imp 1124 71
imp 687 687
imp 1125 1126
* 570 570
+ 1128 1
= 1129 17
imp 1130 71
all 1131
imp 1132 71
= 1129 5
imp 1134 71
all 1135
imp 1136 71
imp 90 1137
imp 1133 1138
all 1139
spec 107 690 222
spec 1140 690 1141
spec 1127 690 1142
spec 74 690 222
mp 900 1143 1144
= 690 690
imp 932 687
spec 92 690 222
spec 1147 690 1148
mp 1146 1149 1071
mp 900 1145 1150
mp 900 1121 1151
mp 700 896 1152
mp 677 692 1153
+ 240 1
= 1155 669
imp 1156 71
all 1157
imp 1158 71
= 668 240
imp 1160 71
all 1161
imp 1162 71
= 683 236
imp 1164 71
all 1165
imp 1166 71
+ 236 1
= 1168 5
imp 1169 71
all 1170
imp 1171 71
imp 1172 687
imp 1167 1173
spec 1140 270 1141
spec 1174 271 1175
= 555 109
imp 1177 71
all 1178
imp 1179 71
* 109 5
= 683 1181
imp 1182 71
all 1183
imp 1184 71
imp 646 1185
imp 1180 1186
= 571 214
imp 1188 71
all 1189
imp 1190 71
* 570 17
+ 1192 1
* 214 5
= 1193 1194
imp 1195 71
all 1196
imp 1197 71
imp 90 1198
imp 1191 1199
all 1200
s 827
+ 1202 1
= 1203 94
imp 1204 71
all 1205
imp 1206 71
* 1202 17
+ 1208 1
= 1209 130
imp 1210 71
all 1211
imp 1212 71
imp 90 1213
imp 1207 1214
all 1215
all 1216
spec 139 187 222
spec 1217 17 1218
spec 1201 187 1219
spec 1187 17 1220
mp 230 1221 222
mp 230 1222 222
mp 1163 1176 1223
= 271 271
spec 1157 109 222
refl 271
law 1227
mp 1225 1226 1228
intro 1229
mp 1159 1224 1230
mp 673 1154 1231
subst 267 271 1 666 1232
subst 179 238 5 257 1233
mp 171 222 1234
intro 1235
mp 231 658 1236
intro 1237
dne 1238
intro 1239
spec 652 94 653
mp 221 1241 222
mp 226 1240 1242
mp 171 222 1243
intro 1244
mp 243 222 222
intro 1246
intro 1247
mp 247 222 1248
intro 1249
dne 1250
mp 220 1251 222
subst 239 5 241 1252 256
+ 288 258
s 1254
+ 1255 1
= 1256 5
imp 1257 71
all 1258
imp 1259 71
= 363 214
imp 1261 71
all 1262
imp 1263 71
s 236
+ 1265 1
= 1266 240
imp 1267 71
all 1268
imp 1269 71
s 288
+ 1271 1
= 1272 236
imp 1273 71
all 1274
imp 1275 71
= 382 5
imp 1277 71
all 1278
imp 1279 71
+ 236 5
= 1256 1281
imp 1282 71
all 1283
imp 1284 71
imp 1280 1285
imp 1276 1286
s 259
+ 1288 1
= 1289 288
imp 1290 71
all 1291
imp 1292 71
+ 259 17
s 1294
+ 1295 1
+ 288 5
= 1296 1297
imp 1298 71
all 1299
imp 1300 71
imp 90 1301
imp 1293 1302
all 1303
s 319
+ 1305 1
= 1306 94
imp 1307 71
all 1308
imp 1309 71
+ 319 17
s 1311
+ 1312 1
= 1313 117
imp 1314 71
all 1315
imp 1316 71
imp 90 1317
imp 1310 1318
all 1319
all 1320
spec 203 240 222
spec 1321 270 1322
spec 1304 109 1323
spec 1287 109 1324
+ 690 1
= 1326 240
imp 1327 71
all 1328
imp 1329 71
= 1266 690
imp 1331 71
all 1332
imp 1333 71
= 1272 667
imp 1335 71
all 1336
imp 1337 71
= 668 5
imp 1339 71
all 1340
imp 1341 71
= 1272 5
imp 1343 71
all 1344
imp 1345 71
imp 1342 1346
imp 1338 1347
= 1289 17
imp 1349 71
all 1350
imp 1351 71
= 1289 5
imp 1353 71
all 1354
imp 1355 71
imp 90 1356
imp 1352 1357
all 1358
s 94
* 1360 1360
s 240
spec 107 1362 222
spec 1359 1361 1363
spec 1348 270 1364
spec 212 94 222
mp 1334 1365 1366
= 216 5
imp 1368 71
all 1369
imp 1370 71
= 668 1181
imp 1372 71
all 1373
imp 1374 71
imp 1371 1375
imp 220 1376
* 554 17
+ 1378 1
= 1379 1194
imp 1380 71
all 1381
imp 1382 71
imp 90 1383
imp 559 1384
all 1385
= 1193 130
imp 1387 71
all 1388
imp 1389 71
imp 90 1390
imp 575 1391
all 1392
all 1393
spec 139 1360 222
spec 1394 17 1395
spec 1386 1360 1396
spec 1377 17 1397
mp 192 1398 222
mp 192 1399 222
mp 1330 1367 1400
mp 1270 1325 1401
spec 74 109 222
mp 1264 1402 1403
subst 1260 271 1 666 1404
subst 179 241 5 1253 1405
intro 1406
imp 804 646
imp 559 1408
= 571 17
imp 1410 71
all 1411
imp 1412 71
= 571 5
imp 1414 71
all 1415
imp 1416 71
imp 90 1417
imp 1413 1418
all 1419
spec 107 187 222
spec 1420 94 1421
spec 1409 17 1422
mp 220 1423 222
= 110 187
imp 1425 71
all 1426
imp 1427 71
= 363 215
imp 1429 71
all 1430
imp 1431 71
imp 1371 804
imp 1432 1433
= 382 17
imp 1435 71
all 1436
imp 1437 71
imp 90 1280
imp 1438 1439
all 1440
spec 107 94 222
spec 1441 1360 1442
spec 1434 17 1443
spec 84 94 222
mp 1428 1444 1445
mp 192 1446 222
mp 114 1424 1447
mp 230 1407 1448
mp 171 222 1449
intro 1450
mp 221 1245 1451
intro 1452
dne 1453
intro 1454
intro 1455
intro 1456
gen 1457
gen 1458
gen 1459
gen 1460
gen 1461
intro 1462
* 1 1
s 1464
+ 1 1
+ 1465 1466
* 152 152
= 1467 1468
spec 210 1466 222
+ 5 5
+ 206 1471
= 1472 1
+ 1 1464
+ 1 1474
+ 39 1475
= 1 208
= 208 1
* 358 358
* 941 941
= 1480 1
+ 358 1474
spec 945 1 946
spec 944 1474 1483
* 1 358
+ 1009 1485
* 39 941
* 5 941
+ 1487 1488
= 1489 1
+ 358 1485
+ 941 1488
= 1492 942
= 1488 1
+ 40 1464
* 5 39
+ 1496 205
+ 1 205
= 1497 1498
spec 41 1 222
refl 1495
law 1501
subst 1499 40 1 1500 1502
* 5 358
+ 1496 47
= 1504 1505
spec 62 1 222
spec 61 39 1507
spec 1506 1 1508
subst 1494 1495 1474 1503 1509
refl 1491
law 1511
subst 1493 1485 1474 1510 1512
+ 1 1488
= 1489 1514
= 1487 1
+ 989 1013
= 1517 1
+ 39 43
+ 39 1013
= 1520 358
spec 44 1 222
refl 1519
law 1523
subst 1521 43 1 1522 1524
+ 1 1013
= 1517 1526
refl 1010
law 1528
subst 1527 989 39 1004 1529
subst 1518 1519 358 1525 1530
spec 1011 1 1018
subst 1516 1010 358 1531 1532
refl 1486
law 1534
subst 1515 1009 358 1533 1535
subst 1490 1491 1482 1513 1536
spec 1031 1 1032
spec 1030 358 1538
subst 1481 1486 1482 1537 1539
subst 1481 1482 1476 1484 1540
* 358 152
* 941 6
= 1543 1028
= 6 1
+ 1 39
spec 15 1 222
spec 14 39 1547
+ 5 39
= 1 1549
= 1549 1
+ 1 0
s 1552
+ 5 0
s 1554
= 1555 152
add0 1
law 1557
refl 1553
law 1559
subst 1556 1552 1 1558 1560
addS 1 0
law 1562
subst 1551 1553 152 1561 1563
refl 1546
law 1565
subst 1550 1546 152 1564 1566
subst 1545 1546 358 1548 1567
refl 1542
law 1569
subst 1544 152 358 1568 1570
* 1 6
= 208 1572
refl 1468
law 1574
subst 1573 152 358 1568 1575
subst 1478 1542 1479 1571 1576
subst 1478 1479 1476 1541 1577
subst 1477 1468 1476 1578 1575
+ 39 1464
+ 1580 1466
+ 39 205
+ 1582 1471
= 1583 1
+ 1464 1466
+ 39 1585
+ 205 1471
+ 39 1587
= 1588 358
= 1587 1
+ 1464 1
+ 1 1591
+ 205 5
+ 5 1593
= 1594 8
+ 205 1
= 1596 1498
spec 15 1464 222
spec 1597 1 1598
refl 1592
law 1600
subst 1595 1591 1474 1599 1601
+ 205 8
+ 5 1596
= 1603 1604
+ 270 8
+ 270 1
+ 5 1607
= 1606 1608
all 1609
spec 34 1464 222
spec 1610 1 1611
spec 1605 1 1612
subst 1590 1592 1475 1602 1613
refl 1586
law 1615
subst 1589 1585 1475 1614 1616
+ 1582 1
+ 39 1596
= 1618 1619
spec 945 1464 946
spec 1620 1466 1621
subst 1584 1586 1476 1617 1622
+ 1 1471
= 1472 1624
= 206 1
+ 1464 39
spec 1597 39 1598
+ 205 39
= 1 1629
= 1629 1
+ 1464 0
s 1632
+ 205 0
s 1634
= 1635 152
add0 1464
law 1637
refl 1633
law 1639
subst 1636 1632 1464 1638 1640
addS 1464 0
law 1642
subst 1631 1633 1465 1641 1643
refl 1627
law 1645
subst 1630 1627 1465 1644 1646
subst 1626 1627 1580 1628 1647
refl 1467
law 1649
subst 1625 1465 1580 1648 1650
subst 1473 1581 1476 1623 1651
subst 1473 1476 1468 1579 1652
mp 1469 1470 1653
intro 1654
gen 1655
mp 213 1463 1656
intro 1657
+ 187 17
+ 1659 1
= 1660 117
imp 1661 71
all 1662
imp 1663 71
= 194 1659
imp 1665 71
all 1666
imp 1667 71
+ 214 94
s 1669
+ 1670 1
+ 215 94
= 1671 1672
imp 1673 71
all 1674
imp 1675 71
+ 1672 1
= 1677 5
imp 1678 71
all 1679
imp 1680 71
= 1671 5
imp 1682 71
all 1683
imp 1684 71
imp 1681 1685
imp 1676 1686
+ 258 109
s 1688
+ 1689 1
= 1690 17
imp 1691 71
all 1692
imp 1693 71
= 1690 5
imp 1695 71
all 1696
imp 1697 71
imp 90 1698
imp 1694 1699
all 1700
+ 1360 5
s 117
spec 107 1703 222
spec 1701 1702 1704
spec 1687 25 1705
= 1703 1702
= 193 1
imp 1708 1685
spec 92 1703 222
spec 1709 1702 1710
= 1 1659
s 110
= 188 1713
spec 11 94 222
spec 1714 5 1715
refl 1702
law 1717
subst 1712 1702 1703 1716 1718
mp 1707 1711 1719
mp 1668 1706 1720
= 1677 547
imp 1722 71
all 1723
imp 1724 71
imp 103 1725
imp 220 1726
+ 554 17
+ 1728 1
= 1729 420
imp 1730 71
all 1731
imp 1732 71
imp 90 1733
imp 559 1734
all 1735
+ 570 17
+ 1737 1
= 1738 117
imp 1739 71
all 1740
imp 1741 71
imp 90 1742
imp 575 1743
all 1744
all 1745
spec 126 1360 222
spec 1746 17 1747
spec 1736 5 1748
spec 1727 1 1749
mp 192 1750 222
mp 90 1751 222
mp 1664 1721 1752
intro 1753
intro 1754
gen 1755
gen 1756
gen 1757
gen 1758
mp 204 1658 1759
intro 1760
imp 163 71
spec 181 1 222
spec 180 5 1763
mp 1762 1764 222
mp 171 222 1765
intro 1766
dne 1767
intro 1768
gen 1769
gen 1770
mp 186 1761 1771
intro 1772
imp 269 71
spec 174 1 222
spec 173 5 1775
imp 103 71
= 8 94
imp 1778 71
all 1779
imp 1780 71
imp 1777 1781
spec 165 5 222
spec 1782 1 1783
mp 159 1784 222
mp 163 1776 1785
= 17 1
imp 1787 103
spec 92 5 222
spec 1788 1 1789
subst 269 1 5 222 286
mp 86 1790 1791
mp 90 222 1792
intro 1793
mp 1774 1786 1794
intro 1795
gen 1796
gen 1797
mp 182 1773 1798
intro 1799
+ 1360 1
= 1801 17
imp 1802 71
all 1803
imp 1804 71
spec 157 1 222
mp 151 1806 222
spec 190 1 222
+ 187 5
= 1809 1
= 1 94
= 1 115
refl 117
law 1813
subst 1812 117 17 222 1814
refl 17
law 1816
subst 1811 17 117 1815 1817
= 1809 110
subst 239 5 152 222 256
+ 39 625
+ 94 152
+ 109 6
= 1 1823
= 1823 1
+ 94 358
+ 109 941
= 1827 1
+ 39 95
+ 39 547
= 1830 358
= 110 483
spec 15 94 222
spec 1832 1 1833
refl 1829
law 1835
subst 1831 95 625 1834 1836
spec 361 1 368
subst 1828 1829 1821 1837 1838
= 1823 110
refl 1822
law 1841
subst 1840 152 358 1568 1842
subst 1825 1826 1821 1839 1843
subst 1824 1822 1821 1844 1842
+ 39 94
+ 1846 1
+ 933 5
= 1848 1
+ 933 1
= 1850 360
spec 945 94 946
spec 1851 1 1852
subst 1849 1829 1821 1837 1853
= 1809 13
= 187 1
+ 94 39
spec 1832 39 1833
= 1 1041
= 1041 1
+ 94 0
s 1861
= 1049 152
add0 94
law 1864
refl 1862
law 1866
subst 1863 1861 94 1865 1867
addS 94 0
law 1869
subst 1860 1862 1360 1868 1870
refl 1857
law 1872
subst 1859 1857 1360 1871 1873
subst 1856 1857 1846 1858 1874
refl 1801
law 1876
subst 1855 1360 1846 1875 1877
subst 1810 1847 1821 1854 1878
subst 1810 1821 1822 1845 1879
subst 1819 152 5 1820 1880
subst 1810 117 17 1818 1881
mp 1802 1808 1882
intro 1883
mp 192 222 1884
intro 1885
gen 1886
mp 155 1807 1887
intro 1888
dne 1889
mp 1805 222 1890
intro 1891
= 17 5
= 94 1
= 94 95
subst 269 1 0 222 286
= 1 1861
+ 17 0
add0 17
law 1899
refl 1898
law 1901
subst 1897 1898 17 1900 1902
subst 1895 0 1 1896 1903
subst 1894 25 5 222 1904
mp 1893 222 1905
intro 1906
dne 1907
mp 1805 222 1908
intro 1909
mp 151 1892 1910
intro 1911
dne 1912
mp 1805 222 1913
intro 1914
gen 1915
mp 89 222 1916
intro 1917
dne 1918
intro 1919
intro 1920
gen 1921
gen 1922
mp 175 1800 1923
intro 1924
= 8 141
imp 1926 71
all 1927
imp 1928 71
imp 183 1929
all 1930
imp 165 1931
all 1932
imp 79 71
= 8 0
imp 1935 71
all 1936
imp 1937 71
imp 1934 1938
all 1939
ind 165
spec 79 1 222
mp 79 222 1942
intro 1943
dne 1944
intro 1945
gen 1946
mp 1940 1941 1947
= 25 1360
imp 1949 71
all 1950
imp 1951 71
= 8 187
imp 1953 71
all 1954
imp 1955 71
spec 148 1 222
spec 147 17 1957
= 110 5
imp 1959 71
all 1960
imp 1961 71
imp 1962 71
= 8 109
imp 1964 71
all 1965
imp 1966 71
imp 1963 1967
spec 1968 1 222
= 188 5
imp 1970 71
all 1971
imp 1972 71
= 188 6
imp 1974 71
all 1975
imp 1976 71
imp 1962 1977
spec 148 17 222
spec 1978 1 1979
mp 103 1980 222
subst 1973 152 5 1820 1981
mp 1805 222 1982
intro 1983
mp 1777 1969 1984
mp 1781 1958 1985
subst 1956 152 5 1820 1986
mp 1952 222 1987
intro 1988
gen 1989
mp 155 1807 1990
intro 1991
dne 1992
mp 1929 222 1993
intro 1994
= 8 1360
imp 1996 71
all 1997
imp 1998 71
spec 79 6 222
subst 1999 0 1 1896 2000
mp 1929 222 2001
intro 2002
mp 151 1995 2003
intro 2004
dne 2005
intro 2006
gen 2007
intro 2008
gen 2009
mp 1933 1948 2010
mp 166 1925 2011
intro 2012
= 152 0
imp 2014 71
= 6 152
imp 2016 71
all 2017
imp 2018 71
imp 2015 2019
imp 157 2020
all 2021
= 0 0
imp 2023 71
= 0 152
imp 2025 71
all 2026
imp 2027 71
imp 2024 2028
ind 157
refl 0
law 2031
mp 2023 222 2032
intro 2033
dne 2034
intro 2035
mp 2029 2030 2036
= 152 152
spec 2017 1 222
refl 152
law 2040
mp 2038 2039 2041
intro 2042
intro 2043
intro 2044
gen 2045
mp 2022 2037 2046
mp 158 2013 2047
intro 2048
= 1801 141
imp 2050 71
all 2051
imp 2052 71
spec 2051 1 222
= 1702 152
= 1 117
refl 25
law 2057
subst 2056 25 5 222 2058
subst 239 5 25 2059 256
= 1702 1
+ 1 17
+ 39 2062
s 25
= 1 1703
= 1703 1
+ 2062 39
+ 5 94
+ 2068 39
= 2069 1
+ 39 17
+ 1 2071
+ 5 358
= 2073 943
spec 34 1 222
spec 33 39 2075
spec 2074 17 2076
+ 17 39
+ 1 2078
+ 5 1857
= 2080 8
= 95 625
spec 15 17 222
spec 2082 39 2083
refl 2079
law 2085
subst 2081 2078 2071 2084 2086
+ 2068 1
+ 5 95
= 2088 2089
spec 23 1 222
spec 22 17 2091
spec 2090 39 2092
subst 2070 2079 2072 2087 2093
subst 2070 2072 2063 2077 2094
s 2062
= 1 2069
+ 2062 0
s 2098
+ 2068 0
s 2100
= 2101 152
add0 2062
law 2103
refl 2099
law 2105
subst 2102 2098 2062 2104 2106
addS 2062 0
law 2108
subst 2070 2099 2096 2107 2109
refl 2067
law 2111
subst 2097 2067 2096 2110 2112
= 1703 152
spec 2082 1 2083
refl 2064
law 2116
subst 2114 25 2062 2115 2117
subst 2066 2096 2067 2113 2118
subst 2066 2067 2063 2095 2119
subst 2065 2064 2063 2120 2117
+ 2071 1
+ 1846 5
= 2123 1
+ 39 25
+ 39 117
= 2126 358
refl 2125
law 2128
subst 2127 25 2062 2115 2129
= 1847 1829
spec 945 17 946
spec 2131 1 2132
subst 2124 2125 2063 2130 2133
= 1702 13
= 1360 1
= 1 1857
= 1857 1
s 1898
= 1862 152
refl 2139
law 2141
subst 2140 1898 17 1900 2142
addS 17 0
law 2144
subst 2138 2139 141 2143 2145
refl 2078
law 2147
subst 2137 2078 141 2146 2148
subst 2136 2078 2071 2084 2149
refl 142
law 2151
subst 2135 141 2071 2150 2152
subst 2061 2122 2063 2134 2153
subst 2061 2063 2064 2121 2154
subst 2055 25 5 2060 2155
mp 143 2054 2156
intro 2157
mp 2053 222 2158
intro 2159
gen 2160
mp 89 222 2161
intro 2162
dne 2163
intro 2164
gen 2165
gen 2166
mp 149 2049 2167
intro 2168
* 214 94
+ 2170 1
= 2171 128
imp 2172 71
all 2173
imp 2174 71
* 258 109
+ 2176 1
= 2177 2170
imp 2178 71
all 2179
imp 2180 71
* 5 94
* 109 1
+ 2182 2183
+ 2170 2184
= 2185 128
spec 2179 2184 222
* 17 109
+ 2188 52
+ 2176 2189
* 1 94
= 2190 2191
= 1 214
= 1 560
refl 420
law 2195
subst 2194 420 109 222 2196
refl 109
law 2198
subst 2193 109 420 2197 2199
* 560 5
+ 2188 2201
+ 2176 2202
* 560 1
= 2203 2204
= 1 547
refl 95
law 2207
subst 2206 95 17 222 2208
subst 1811 17 95 2209 1817
= 2203 1
* 1 214
* 94 214
+ 2182 2213
+ 2212 2214
+ 52 2215
* 420 95
* 560 547
= 1 2218
= 2218 1
+ 5 214
* 2221 625
+ 17 258
+ 5 109
* 2223 2224
= 2225 1
+ 52 2182
+ 2212 2213
+ 2227 2228
* 5 17
+ 2230 2188
* 5 258
* 109 258
+ 2232 2233
+ 2231 2234
= 2235 1
+ 2182 2228
+ 52 2237
+ 2188 2234
+ 2230 2239
+ 2230 1
= 2240 2241
+ 2232 1
+ 2188 2243
+ 2188 1
+ 2232 2245
= 2244 2246
+ 2213 8
+ 2213 1
+ 5 2249
= 2248 2250
all 2251
spec 34 2182 222
spec 2252 2212 2253
spec 2247 2213 2254
refl 2238
law 2256
subst 2242 2237 2215 2255 2257
+ 2231 1
+ 2230 2245
= 2259 2260
* 17 94
+ 2262 5
+ 2263 1
+ 2262 8
= 2264 2265
all 2266
spec 23 52 222
spec 2267 2182 2268
spec 2261 2228 2269
subst 2236 2238 2216 2258 2270
* 5 625
* 214 625
+ 2272 2273
* 17 2224
* 258 2224
+ 2275 2276
= 2277 1
+ 2227 2273
+ 2231 2276
= 2280 2259
= 2276 1
+ 970 2170
+ 974 2176
= 2284 1
+ 2212 2170
+ 2232 2176
= 2287 2243
* 1 258
= 975 2289
spec 54 214 222
spec 2290 94 2291
refl 2286
law 2293
subst 2288 2170 2213 2292 2294
+ 1 2176
= 2284 2296
spec 2290 1 2291
refl 2283
law 2299
subst 2297 970 2212 2298 2300
subst 2285 2286 2228 2295 2301
* 318 8
* 318 5
* 318 1
+ 2304 2305
= 2303 2306
all 2307
spec 62 214 222
spec 2308 1 2309
spec 977 94 2310
subst 2282 2283 2228 2302 2311
refl 2279
law 2313
subst 2281 2273 2228 2312 2314
+ 1 2276
= 2277 2316
= 2275 1
+ 47 2182
+ 57 2188
+ 1 2188
= 2320 2321
* 1 17
= 58 2323
spec 54 5 222
spec 2324 1 2325
refl 2319
law 2327
subst 2322 47 52 2326 2328
* 94 8
* 94 1
+ 130 2331
= 2330 2332
all 2333
spec 62 5 222
spec 2334 1 2335
spec 60 94 2336
subst 2318 2319 2227 2329 2337
refl 2274
law 2339
subst 2317 2272 2227 2338 2340
subst 2278 2279 2229 2315 2341
* 2223 1
+ 58 975
= 2343 2344
* 117 1
+ 2331 47
= 2346 2347
all 2348
spec 68 5 222
spec 2349 214 2350
spec 2345 625 2351
subst 2226 2274 2229 2342 2352
subst 2226 2229 2216 2271 2353
* 2221 95
* 2223 547
= 2356 2343
refl 2355
law 2358
subst 2357 95 625 1834 2359
* 1 547
= 2218 2361
+ 1 258
= 382 2363
spec 15 214 222
spec 2364 5 2365
refl 2217
law 2367
subst 2362 420 2221 2366 2368
subst 2220 2355 2222 2360 2369
subst 2220 2222 2216 2354 2370
subst 2219 2217 2216 2371 2368
+ 2212 2182
+ 52 2373
+ 2213 2374
+ 2232 2188
+ 2230 2376
+ 2233 2377
= 2378 1
+ 2213 2373
+ 52 2380
+ 2233 2376
+ 2230 2382
= 2383 2241
= 2382 1
+ 2213 2182
+ 2212 2386
+ 2233 2188
+ 2232 2388
= 2389 2243
+ 2233 1
+ 1 2233
= 2391 2392
spec 15 2213 222
spec 2393 2182 2394
refl 2387
law 2396
subst 2390 2386 2214 2395 2397
+ 2233 2243
+ 2232 2391
= 2399 2400
* 214 318
+ 2402 8
+ 2402 1
+ 5 2404
= 2403 2405
all 2406
spec 34 2213 222
spec 2407 2212 2408
spec 2401 2182 2409
subst 2385 2387 2215 2398 2410
refl 2381
law 2412
subst 2384 2380 2215 2411 2413
+ 2233 2241
+ 2230 2391
= 2415 2416
spec 2407 52 2408
spec 2417 2373 2418
subst 2379 2381 2216 2414 2419
* 420 1
+ 2182 2421
+ 2213 2422
+ 2233 2202
= 2424 2391
= 2202 1
+ 52 2212
+ 2182 2427
+ 2230 2232
+ 2188 2429
= 2430 1
+ 2182 2212
+ 52 2432
+ 2188 2232
+ 2230 2434
= 2435 2241
= 2245 2321
spec 15 2182 222
spec 2437 2212 2438
refl 2433
law 2440
subst 2436 2432 2373 2439 2441
+ 2188 2241
= 2443 2260
spec 2252 52 2253
spec 2444 2212 2445
subst 2431 2433 2374 2442 2446
= 2202 2245
= 2201 1
* 2221 1
* 2223 5
= 2451 1
+ 47 970
+ 57 974
= 2454 1
+ 52 970
+ 2230 974
= 2457 2241
refl 2456
law 2459
subst 2458 970 2212 2298 2460
+ 1 974
= 2454 2462
refl 2453
law 2464
subst 2463 47 52 2326 2465
subst 2455 2456 2427 2461 2466
spec 2345 1 2351
subst 2452 2453 2427 2467 2468
= 2201 52
refl 2421
law 2471
subst 2470 420 2221 2366 2472
subst 2449 2450 2427 2469 2473
refl 2422
law 2475
subst 2448 2421 2427 2474 2476
subst 2426 2428 2374 2447 2477
refl 2423
law 2479
subst 2425 2422 2374 2478 2480
+ 1 2202
= 2203 2482
+ 2170 2422
refl 2484
law 2485
subst 2483 2170 2213 2292 2486
subst 2211 2423 2375 2481 2487
subst 2211 2375 2216 2420 2488
subst 2211 2216 2217 2372 2489
subst 2205 95 17 2210 2490
subst 2192 420 109 2200 2491
mp 2186 2187 2492
intro 2493
mp 2181 222 2494
intro 2495
gen 2496
mp 98 222 2497
intro 2498
dne 2499
mp 2175 222 2500
intro 2501
gen 2502
mp 113 222 2503
intro 2504
dne 2505
intro 2506
intro 2507
gen 2508
gen 2509
gen 2510
gen 2511
mp 140 2169 2512
intro 2513
+ 1669 1
= 2515 115
imp 2516 71
all 2517
imp 2518 71
+ 1688 1
= 2520 1669
imp 2521 71
all 2522
imp 2523 71
+ 1669 8
= 2525 115
spec 2522 8 222
+ 1688 18
= 2528 625
+ 560 1
= 2528 2530
= 2528 1
+ 94 214
+ 5 2533
+ 1 2534
+ 420 95
+ 560 547
= 1 2537
= 2537 1
+ 2221 625
+ 2223 2224
= 2541 1
+ 1 2533
+ 5 2543
+ 94 8
= 2545 2089
all 2546
spec 34 5 222
spec 2547 1 2548
spec 32 2533 2549
+ 214 625
+ 5 2551
+ 258 2224
+ 17 2553
= 2554 25
= 2553 1
+ 1 1669
+ 5 1688
= 2558 8
spec 2364 94 2365
refl 2557
law 2561
subst 2559 1669 2533 2560 2562
+ 318 8
+ 318 1
+ 5 2565
= 2564 2566
all 2567
spec 34 214 222
spec 2568 1 2569
spec 384 94 2570
subst 2556 2557 2543 2563 2571
refl 2552
law 2573
subst 2555 2551 2543 2572 2574
+ 2223 1
+ 17 382
= 2576 2577
+ 117 1
= 2579 2545
all 2580
spec 23 5 222
spec 2581 214 2582
spec 2578 625 2583
subst 2542 2552 2544 2575 2584
subst 2542 2544 2535 2550 2585
+ 2221 95
+ 2223 547
= 2588 2576
refl 2587
law 2590
subst 2589 95 625 1834 2591
+ 1 547
= 2537 2593
refl 2536
law 2595
subst 2594 420 2221 2366 2596
subst 2539 2587 2540 2592 2597
subst 2539 2540 2535 2586 2598
subst 2538 2536 2535 2599 2596
+ 2533 13
+ 109 258
+ 5 17
+ 2602 2603
= 2604 1
+ 1 2221
+ 94 2606
+ 5 2223
+ 109 2608
= 2609 1
+ 94 2221
+ 1 2611
+ 109 2223
+ 5 2613
= 2614 8
+ 109 25
+ 17 110
= 2616 2617
spec 366 5 367
spec 2618 214 2619
refl 2612
law 2621
subst 2615 2611 2534 2620 2622
+ 109 8
+ 5 110
= 2624 2625
spec 366 1 367
spec 2626 2221 2627
subst 2610 2612 2535 2623 2628
+ 214 13
+ 94 2630
+ 258 2603
+ 109 2632
= 2633 110
= 2632 1
+ 1 420
+ 5 560
= 2637 8
refl 2636
law 2639
subst 2638 420 2221 2366 2640
spec 384 5 2570
subst 2635 2636 2606 2641 2642
refl 2631
law 2644
subst 2634 2630 2606 2643 2645
+ 2602 1
+ 109 382
= 2647 2648
spec 423 214 424
spec 2649 13 2650
subst 2605 2631 2607 2646 2651
subst 2605 2607 2535 2629 2652
+ 2533 8
+ 2602 18
= 2655 2647
= 25 2062
spec 15 5 222
spec 2657 1 2658
refl 2654
law 2660
subst 2656 8 13 2659 2661
+ 1 18
= 2528 2663
refl 2525
law 2665
subst 2664 1669 2533 2560 2666
subst 2532 2654 2601 2662 2667
subst 2532 2601 2535 2653 2668
subst 2532 2535 2536 2600 2669
subst 2531 95 17 2210 2670
subst 2529 420 109 2200 2671
mp 2526 2527 2672
intro 2673
mp 2524 222 2674
intro 2675
gen 2676
mp 98 222 2677
intro 2678
dne 2679
mp 2519 222 2680
intro 2681
gen 2682
mp 113 222 2683
intro 2684
dne 2685
intro 2686
intro 2687
gen 2688
gen 2689
gen 2690
gen 2691
mp 127 2514 2692
intro 2693
= 110 17
imp 2695 71
all 2696
imp 2697 71
= 363 94
imp 2699 71
all 2700
imp 2701 71
= 2624 17
spec 2700 8 222
+ 214 18
= 2705 1
= 2705 13
= 1 109
+ 214 17
= 1 2709
refl 547
law 2711
subst 2710 547 94 222 2712
refl 94
law 2714
subst 2708 94 547 2713 2715
+ 1 2224
+ 547 1
+ 2709 5
= 1 2719
= 2719 1
+ 2224 1
+ 17 214
+ 2723 5
= 2724 1
+ 5 483
spec 32 109 2549
+ 17 420
= 2728 25
spec 1042 1 1043
refl 2625
law 2731
subst 2729 110 483 2730 2732
+ 2723 1
+ 17 363
= 2734 2735
spec 2581 109 2582
spec 2736 1 2737
subst 2725 2625 2726 2733 2738
subst 2725 2726 2717 2727 2739
= 2719 13
spec 1042 5 1043
refl 2718
law 2743
subst 2741 547 2224 2742 2744
subst 2721 2722 2717 2740 2745
subst 2720 2718 2717 2746 2744
+ 109 13
+ 214 2603
= 2749 1
+ 5 2709
= 2751 8
refl 2593
law 2753
subst 2752 547 2224 2742 2754
spec 385 1 386
spec 365 5 2756
subst 2750 2593 2717 2755 2757
= 2705 363
refl 2624
law 2760
subst 2759 8 13 2659 2761
subst 2706 2748 2717 2758 2762
subst 2706 2717 2718 2747 2763
subst 2707 547 94 2716 2764
subst 2706 95 17 2210 2765
mp 2703 2704 2766
intro 2767
mp 2702 222 2768
intro 2769
gen 2770
mp 98 222 2771
intro 2772
dne 2773
mp 2698 222 2774
intro 2775
gen 2776
mp 98 222 2777
intro 2778
dne 2779
intro 2780
intro 2781
gen 2782
gen 2783
gen 2784
mp 108 2694 2785
intro 2786
= 1554 1
spec 88 0 222
= 1898 1
add0 5
law 2791
subst 2790 5 1 222 2792
mp 2788 2789 2793
intro 2794
intro 2795
gen 2796
gen 2797
mp 93 2787 2798
intro 2799
= 1546 152
spec 82 39 222
= 1 6
subst 2803 152 358 1568 2041
subst 1551 358 152 2804 1548
mp 2801 2802 2805
intro 2806
gen 2807
mp 85 2800 2808
intro 2809
spec 77 1 222
spec 3 1 222
mp 3 2811 2812
intro 2813
gen 2814
mp 80 2810 2815
intro 2816
= 1552 1
spec 72 0 222
mp 2818 2819 1558
intro 2820
gen 2821
mp 75 2817 2822
intro 2823
+ 94 17
* 2825 5
= 2826 1
* 1 18
* 5 2825
= 2829 1
+ 2323 52
+ 2182 2230
= 2832 1
+ 58 52
+ 130 2230
+ 130 1
= 2835 2836
spec 54 1 222
spec 53 5 2838
refl 2834
law 2840
subst 2837 52 47 2839 2841
+ 1 2230
= 2832 2843
spec 53 17 2838
refl 2831
law 2846
subst 2844 2323 58 2845 2847
subst 2833 2834 65 2842 2848
* 5 95
+ 2182 47
= 2850 2851
spec 61 17 1507
spec 2852 5 2853
subst 2830 2831 65 2849 2854
* 2825 1
* 1 2825
= 2856 2857
spec 54 18 222
spec 2858 1 2859
subst 2827 2828 65 2855 2860
gen 2861
gen 2862
gen 2863
mp 69 2824 2864
intro 2865
+ 5 152
* 17 2867
* 17 152
+ 57 2869
= 2868 2870
imp 60 2871
all 2872
* 5 1552
* 5 0
+ 47 2875
= 2874 2876
ind 60
* 17 1554
= 2879 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 2883 2884
* 17 0
= 1 2886
mul0 5
law 2888
refl 2875
law 2890
subst 2887 2875 0 2889 2891
refl 2882
law 2893
subst 2885 0 2875 2892 2894
= 1 2883
add0 47
law 2897
subst 2896 2882 47 2898 2894
subst 2881 2882 2876 2895 2899
= 2879 58
refl 2874
law 2902
subst 2901 1552 1 1558 2903
subst 2880 47 2876 2900 2904
mp 2877 2878 2905
+ 17 6
* 94 2907
= 2908 1
* 17 9
s 18
* 94 2911
= 2912 1
+ 56 17
* 94 18
+ 2915 94
= 2916 1
+ 59 17
* 94 17
+ 2919 130
+ 2920 94
= 2921 1
+ 58 17
+ 57 2923
+ 130 94
+ 2919 2925
+ 2919 1
= 2926 2927
* 94 6
= 1 2929
mulS 17 1
law 2931
refl 2869
law 2933
subst 2930 2869 2923 2932 2934
refl 2924
law 2936
subst 2928 2923 2869 2935 2937
+ 2920 1
+ 2919 2836
= 2939 2940
* 109 94
+ 2942 5
+ 2943 1
+ 2942 8
= 2944 2945
all 2946
spec 23 57 222
spec 2947 58 2948
spec 2941 17 2949
subst 2922 2924 2870 2938 2950
= 2916 625
refl 2914
law 2953
subst 2952 56 59 222 2954
subst 2917 2918 2870 2951 2955
mulS 17 8
law 2957
subst 2913 2914 2870 2956 2958
= 2908 2331
addS 5 1
law 2961
refl 2868
law 2963
subst 2960 2867 9 2962 2964
subst 2909 2910 2870 2959 2965
intro 2966
gen 2967
mp 2873 2906 2968
gen 2969
gen 2970
mp 63 2866 2971
intro 2972
* 5 152
* 152 5
= 2974 2975
imp 53 2976
all 2977
* 1 0
= 2979 36
ind 53
= 2875 1
* 0 5
= 1 2983
spec 37 1 222
refl 36
law 2986
subst 2984 36 0 2985 2987
mul0 1
law 2989
subst 2982 0 36 2988 2990
mp 2980 2981 2991
* 17 6
= 2993 1
+ 47 5
+ 57 17
= 2996 1
+ 52 5
* 6 17
= 1 2999
spec 50 1 222
spec 49 5 3001
refl 2975
law 3003
subst 3000 2975 2998 3002 3004
= 2996 2062
refl 2995
law 3007
subst 3006 47 52 222 3008
subst 2997 2998 2975 3005 3009
mulS 5 1
law 3011
subst 2994 2995 2975 3010 3012
intro 3013
gen 3014
mp 2978 2992 3015
gen 3016
mp 55 2973 3017
intro 3018
* 6 152
+ 2974 152
= 3020 3021
imp 49 3022
all 3023
* 152 0
+ 2979 0
= 3025 3026
ind 49
* 6 0
= 3029 1
= 0 1
+ 2875 0
= 1 3032
add0 2979
law 3034
refl 3026
law 3036
subst 3033 3026 2979 3035 3037
= 1 2875
refl 2979
law 3040
subst 3039 2979 0 2990 3041
subst 3031 2979 3026 3038 3042
mul0 152
law 3044
subst 3030 0 3026 3043 3045
mp 3027 3028 3046
* 141 6
= 3048 1
+ 46 6
* 141 5
+ 3051 141
= 3052 1
+ 48 6
+ 57 5
+ 3055 141
= 3056 1
+ 48 5
s 3058
+ 3055 17
s 3060
= 3061 1
+ 2995 1
s 3063
+ 2996 5
s 3065
= 3066 1
+ 2995 152
+ 2996 6
+ 1 6
= 3069 3070
= 1 2993
refl 2974
law 3073
subst 3072 2974 2995 3012 3074
refl 3068
law 3076
subst 3071 2995 2974 3075 3077
= 1 3069
addS 2995 1
law 3080
subst 3079 3068 3064 3081 3077
subst 3067 3068 3021 3078 3082
= 3061 152
+ 3055 1
+ 2884 5
= 3085 3086
+ 2919 5
+ 3088 1
+ 2927 5
= 3089 3090
all 3091
spec 29 47 222
spec 3092 1 3093
spec 3087 5 3094
refl 3059
law 3096
subst 3084 3058 3063 3095 3097
subst 3062 3064 3021 3083 3098
addS 48 5
law 3100
subst 3057 3059 3021 3099 3101
+ 1 141
= 3052 3103
refl 3050
law 3105
subst 3104 46 48 222 3106
subst 3053 3054 3021 3102 3107
mulS 6 1
law 3109
subst 3049 3050 3021 3108 3110
intro 3111
gen 3112
mp 3024 3047 3113
gen 3114
mp 51 3019 3115
intro 3116
* 39 152
= 3118 152
imp 44 3119
all 3120
* 39 0
= 3122 0
ind 44
mul0 39
law 3125
mp 3123 3124 3126
* 39 6
= 3128 1
+ 43 39
+ 1013 39
= 3131 1
+ 43 0
s 3133
+ 1013 0
s 3135
= 3136 1
s 43
s 1013
= 3139 152
refl 3138
law 3141
subst 3140 43 1 222 3142
= 3136 152
add0 43
law 3145
refl 3134
law 3147
subst 3144 3133 43 3146 3148
subst 3137 3138 152 3143 3149
addS 43 0
law 3151
subst 3132 3134 152 3150 3152
mulS 39 1
law 3154
subst 3129 3130 152 3153 3155
intro 3156
gen 3157
mp 3121 3127 3158
mp 45 3117 3159
intro 3160
= 1496 1
+ 2979 1
+ 2875 5
= 3164 1
= 3164 13
refl 3163
law 3167
subst 3166 2979 0 2990 3168
subst 3165 2 1 2812 3169
mulS 1 0
law 3171
subst 3162 3163 1 3170 3172
gen 3173
mp 42 3161 3174
intro 3175
* 0 152
= 3177 0
imp 37 3178
all 3179
* 0 0
= 3181 0
ind 37
mul0 0
law 3184
mp 3182 3183 3185
* 0 6
= 3187 1
+ 36 0
+ 2983 0
= 3190 1
add0 36
law 3192
subst 3191 36 0 222 3193
mulS 0 1
law 3195
subst 3188 3189 0 3194 3196
intro 3197
gen 3198
mp 3180 3186 3199
mp 38 3176 3200
intro 3201
+ 94 18
= 3203 1
+ 2825 5
= 3205 1
+ 2603 1
+ 17 94
+ 3208 1
+ 17 95
= 3209 3210
spec 2581 17 2582
spec 3211 1 3212
= 3205 13
spec 2082 5 2083
refl 19
law 3216
subst 3214 18 2603 3215 3217
subst 3206 3207 31 3213 3218
= 1 3205
+ 2825 1
+ 94 25
= 3221 3222
= 2718 2624
all 3224
spec 23 17 222
spec 3225 5 3226
spec 3223 1 3227
subst 3220 19 20 3228 3217
subst 3204 19 31 3219 3229
gen 3230
gen 3231
gen 3232
mp 35 3202 3233
intro 3234
+ 17 13
+ 117 17
= 1 3237
spec 3225 1 3226
spec 2580 5 3239
refl 26
law 3241
subst 3238 26 3236 3240 3242
= 3203 95
refl 20
law 3245
subst 3244 8 13 2659 3246
subst 3204 3236 26 3243 3247
subst 3206 20 26 3248 3228
gen 3249
gen 3250
gen 3251
mp 30 3235 3252
intro 3253
+ 18 152
+ 17 2867
= 3255 3256
imp 21 3257
all 3258
+ 8 0
+ 5 1552
= 3260 3261
ind 21
+ 18 0
= 3264 1
= 18 25
= 1 1554
refl 1552
law 3268
subst 3267 1552 1 1558 3269
refl 8
law 3271
subst 3266 1 1552 3270 3272
add0 8
law 3274
subst 3265 8 3261 3273 3275
mp 3262 3263 3276
+ 2825 6
= 3278 1
s 19
s 3205
= 3281 1
s 20
s 3203
= 3284 1
+ 17 9
+ 94 2911
= 3287 95
= 1 2907
refl 2867
law 3290
subst 3289 2867 9 2962 3291
refl 3286
law 3293
subst 3288 9 2867 3292 3294
= 1 3287
addS 17 8
law 3297
subst 3296 3286 3283 3298 3294
subst 3285 3286 3256 3295 3299
= 3281 152
refl 3280
law 3302
subst 3301 19 20 222 3303
subst 3282 3283 3256 3300 3304
addS 18 1
law 3306
subst 3279 3280 3256 3305 3307
intro 3308
gen 3309
mp 3259 3277 3310
gen 3311
gen 3312
mp 24 3254 3313
intro 3314
+ 152 5
= 2867 3316
imp 14 3317
all 3318
= 1552 2
ind 14
+ 0 5
= 1 3322
refl 2
law 3324
subst 3323 2 1 2812 3325
subst 2788 1 2 3326 1558
mp 3320 3321 3327
= 2907 1
= 2911 1
s 13
+ 6 17
= 1 3332
spec 11 1 222
spec 10 5 3334
refl 3316
law 3336
subst 3333 3316 3331 3335 3337
= 2911 152
refl 9
law 3340
subst 3339 8 13 222 3341
subst 3330 3331 3316 3338 3342
subst 3329 9 3316 3343 2962
intro 3344
gen 3345
mp 3319 3328 3346
gen 3347
mp 16 3315 3348
intro 3349
+ 6 152
s 2867
= 3351 3352
imp 10 3353
all 3354
+ 152 0
= 3356 1553
ind 10
+ 6 0
= 3359 1
subst 2016 1 1552 3270 2041
add0 152
law 3362
subst 3360 152 1553 3361 3363
mp 3357 3358 3364
+ 141 6
= 3366 1
s 7
+ 141 5
s 3369
= 3370 1
s 9
s 2911
= 3373 152
refl 3372
law 3375
subst 3374 9 2867 3292 3376
= 3370 152
refl 3368
law 3379
subst 3378 7 9 222 3380
subst 3371 3372 3352 3377 3381
addS 6 1
law 3383
subst 3367 3368 3352 3382 3384
intro 3385
gen 3386
mp 3355 3365 3387
gen 3388
mp 12 3350 3389
intro 3390
+ 0 152
= 3392 152
imp 3 3393
all 3394
+ 0 0
= 3396 0
ind 3
add0 0
law 3399
mp 3397 3398 3400
+ 0 6
= 3402 1
s 2
s 3322
= 3405 152
refl 3404
law 3407
subst 3406 2 1 222 3408
addS 0 1
law 3410
subst 3403 3404 152 3409 3411
intro 3412
gen 3413
mp 3395 3401 3414
mp 4 3391 3415"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = ((n1 * n1) + n0))) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n3 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (n4 = ((n2 * n2) + n0))) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (n4 = (((n0 * n0) + n0) + n2))) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = ((n1 * n1) + n0))) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n3 = (((n0 * n0) + n0) + n1)))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → (n4 = ((n2 * n2) + n0))) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (n4 = (((n0 * n0) + n0) + n2)))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))) :=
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
