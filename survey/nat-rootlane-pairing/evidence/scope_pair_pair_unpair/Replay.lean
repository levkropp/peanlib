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
* 0 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
v n2
* 21 21
v n1
+ 22 23
v n5
= 24 25
s 21
+ 27 2
= 28 0
imp 29 6
all 30
imp 31 6
v n4
= 33 23
= 0 21
imp 35 6
imp 34 36
imp 37 6
imp 32 38
+ 0 2
= 40 21
imp 41 6
all 42
imp 43 6
= 33 21
+ 21 0
= 46 23
imp 47 6
imp 45 48
imp 49 6
imp 44 50
imp 51 6
imp 39 52
imp 53 6
imp 54 6
imp 26 55
imp 56 6
imp 57 6
imp 20 58
imp 59 6
s 25
+ 61 2
= 62 33
imp 63 6
all 64
imp 65 6
+ 1 33
= 2 67
imp 66 68
+ 33 2
= 70 25
imp 71 6
all 72
imp 73 6
* 33 33
+ 75 33
+ 76 0
= 2 77
imp 74 78
imp 79 6
imp 69 80
imp 81 6
= 2 25
imp 82 83
imp 60 84
all 85
all 86
all 87
all 88
all 89
all 90"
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
= 2 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
+ 96 5
+ 111 1
= 112 18
imp 113 83
all 114
imp 115 83
imp 116 101
all 117
all 118
all 119
s 17
+ 121 1
= 122 6
imp 123 83
all 124
imp 125 83
imp 92 126
all 127
all 128
= 7 5
imp 130 83
all 131
imp 132 83
imp 133 83
all 134
= 1 0
imp 136 83
s 1
= 5 138
imp 139 83
all 140
imp 141 83
imp 137 142
all 143
imp 92 83
= 8 17
imp 146 83
all 147
imp 148 83
imp 145 149
all 150
all 151
imp 88 83
= 122 5
imp 154 83
all 155
imp 156 83
imp 153 157
imp 92 158
all 159
all 160
= 7 17
imp 162 83
all 163
imp 164 83
imp 145 165
all 166
all 167
imp 157 83
imp 169 149
all 170
all 171
v n4
s 173
+ 174 1
= 175 96
imp 176 83
all 177
imp 178 83
* 17 17
+ 180 96
= 5 181
imp 179 182
= 97 173
imp 184 83
all 185
imp 186 83
* 96 96
+ 188 96
+ 189 17
= 5 190
imp 187 191
imp 192 83
imp 183 193
imp 194 83
= 1 181
imp 179 196
= 1 190
imp 187 198
imp 199 83
imp 197 200
imp 201 83
imp 202 88
imp 195 203
all 204
all 205
all 206
all 207
imp 126 92
all 209
all 210
+ 180 1
v n5
= 212 213
imp 214 83
all 215
imp 216 83
s 213
+ 218 1
* 121 121
= 219 220
imp 221 83
all 222
imp 223 83
imp 224 83
imp 217 225
imp 226 83
* 5 5
+ 228 1
= 229 173
= 96 1
imp 37 83
imp 231 232
imp 233 83
imp 165 234
= 96 5
+ 5 17
= 237 1
imp 238 83
imp 236 239
imp 240 83
imp 92 241
imp 242 83
imp 235 243
imp 244 83
imp 245 83
imp 230 246
imp 247 83
imp 248 83
imp 227 249
imp 250 83
= 173 181
imp 179 252
= 173 190
imp 187 254
imp 255 83
imp 253 256
imp 257 83
imp 251 258
all 259
all 260
all 261
all 262
all 263
= 219 173
imp 265 83
all 266
imp 267 83
+ 188 173
= 213 269
imp 268 270
+ 173 1
= 272 213
imp 273 83
all 274
imp 275 83
* 173 173
+ 277 173
+ 278 96
= 213 279
imp 276 280
imp 281 83
imp 271 282
imp 283 83
= 1 269
imp 268 285
= 1 279
imp 276 287
imp 288 83
imp 286 289
imp 290 83
v n6
s 292
+ 293 1
= 294 213
imp 295 83
all 296
imp 297 83
+ 277 213
= 5 299
imp 298 300
+ 213 1
= 302 292
imp 303 83
all 304
imp 305 83
* 213 213
+ 307 213
+ 308 173
= 5 309
imp 306 310
imp 311 83
imp 301 312
imp 313 83
= 1 299
imp 298 315
= 1 309
imp 306 317
imp 318 83
imp 316 319
imp 320 83
imp 321 88
imp 314 322
v n7
s 324
+ 325 1
= 326 292
imp 327 83
all 328
imp 329 83
+ 307 292
= 5 331
imp 330 332
+ 292 1
= 334 324
imp 335 83
all 336
imp 337 83
* 292 292
+ 339 292
+ 340 213
= 5 341
imp 338 342
imp 343 83
imp 333 344
imp 345 83
= 1 331
imp 330 347
= 1 341
imp 338 349
imp 350 83
imp 348 351
imp 352 83
imp 353 88
imp 346 354
all 355
v n8
s 357
+ 358 1
= 359 96
imp 360 83
all 361
imp 362 83
+ 180 324
= 5 364
imp 363 365
= 97 357
imp 367 83
all 368
imp 369 83
* 324 324
+ 371 324
+ 372 17
= 5 373
imp 370 374
imp 375 83
imp 366 376
imp 377 83
= 1 364
imp 363 379
= 1 373
imp 370 381
imp 382 83
imp 380 383
imp 384 83
imp 385 88
imp 378 386
all 387
all 388
hyp
spec 207 173 390
spec 389 96 391
spec 356 1 392
spec 323 213 393
mp 291 394 390
+ 188 1
= 396 292
imp 397 83
all 398
imp 399 83
s 96
* 401 401
= 294 402
imp 403 83
all 404
imp 405 83
imp 406 83
imp 400 407
imp 408 83
+ 180 5
= 410 213
= 122 96
imp 412 83
all 413
imp 414 83
= 173 5
= 96 17
imp 417 83
imp 416 418
imp 419 83
imp 415 420
= 173 17
+ 17 96
= 423 5
imp 424 83
imp 422 425
imp 426 83
imp 101 427
imp 428 83
imp 421 429
imp 430 83
imp 431 83
imp 411 432
imp 433 83
imp 434 83
imp 409 435
imp 436 83
+ 277 1
= 438 324
imp 439 83
all 440
imp 441 83
* 174 174
= 326 443
imp 444 83
all 445
imp 446 83
imp 447 83
imp 442 448
imp 449 83
= 7 173
imp 451 83
all 452
imp 453 83
= 213 1
= 173 96
imp 456 83
imp 455 457
imp 458 83
imp 454 459
= 272 5
imp 461 83
all 462
imp 463 83
= 213 96
+ 96 173
= 466 1
imp 467 83
imp 465 468
imp 469 83
imp 464 470
imp 471 83
imp 460 472
imp 473 83
imp 474 83
imp 397 475
imp 476 83
imp 477 83
imp 450 478
imp 479 83
= 292 299
imp 298 481
= 292 309
imp 306 483
imp 484 83
imp 482 485
imp 486 83
imp 480 487
= 212 357
imp 489 83
all 490
imp 491 83
= 359 220
imp 493 83
all 494
imp 495 83
imp 496 83
imp 492 497
imp 498 83
= 229 324
= 292 1
= 213 5
imp 502 83
imp 501 503
imp 504 83
imp 165 505
= 292 5
+ 5 213
= 508 1
imp 509 83
imp 507 510
imp 511 83
imp 92 512
imp 513 83
imp 506 514
imp 515 83
imp 516 83
imp 500 517
imp 518 83
imp 519 83
imp 499 520
imp 521 83
= 324 331
imp 330 523
= 324 341
imp 338 525
imp 526 83
imp 524 527
imp 528 83
imp 522 529
all 530
v n9
= 212 532
imp 533 83
all 534
imp 535 83
s 532
+ 537 1
= 538 220
imp 539 83
all 540
imp 541 83
imp 542 83
imp 536 543
imp 544 83
= 229 357
= 324 1
imp 547 232
imp 548 83
imp 165 549
= 324 5
imp 551 239
imp 552 83
imp 92 553
imp 554 83
imp 550 555
imp 556 83
imp 557 83
imp 546 558
imp 559 83
imp 560 83
imp 545 561
imp 562 83
= 357 364
imp 363 564
= 357 373
imp 370 566
imp 567 83
imp 565 568
imp 569 83
imp 563 570
all 571
all 572
v n10
= 212 574
imp 575 83
all 576
imp 577 83
s 574
+ 579 1
= 580 220
imp 581 83
all 582
imp 583 83
imp 584 83
imp 578 585
imp 586 83
= 229 532
imp 588 246
imp 589 83
imp 590 83
imp 587 591
imp 592 83
= 532 181
imp 179 594
= 532 190
imp 187 596
imp 597 83
imp 595 598
imp 599 83
imp 593 600
all 601
all 602
all 603
spec 263 213 390
spec 604 173 605
spec 573 96 606
spec 531 17 607
spec 488 5 608
mp 437 609 390
mp 284 395 610
intro 611
intro 612
gen 613
gen 614
gen 615
gen 616
gen 617
gen 618
intro 619
imp 165 83
= 175 173
imp 622 83
all 623
imp 624 83
spec 134 96 390
= 219 5
imp 627 83
all 628
imp 629 83
imp 464 630
imp 268 631
= 294 17
imp 633 83
all 634
imp 635 83
= 294 5
imp 637 83
all 638
imp 639 83
imp 92 640
imp 636 641
all 642
spec 109 401 390
spec 643 17 644
spec 632 96 645
mp 179 646 390
mp 187 647 390
mp 625 626 648
intro 649
dne 650
intro 651
mp 253 390 652
= 410 1
+ 228 237
* 1 1
+ 1 96
+ 656 657
= 658 279
= 1 17
= 1 173
refl 96
law 662
subst 661 96 5 390 663
refl 5
law 665
subst 660 5 96 664 666
+ 173 96
+ 277 668
= 669 1
+ 96 188
+ 17 671
= 279 1
+ 671 17
+ 173 277
+ 675 96
= 676 1
+ 17 188
+ 96 678
+ 173 97
+ 96 272
= 680 681
+ 213 8
+ 5 302
= 683 684
all 685
spec 34 96 390
spec 686 17 687
spec 682 188 688
+ 188 17
+ 96 690
+ 277 96
+ 173 692
= 693 272
+ 1 277
= 438 695
spec 15 188 390
spec 696 17 697
refl 691
law 699
subst 694 690 678 698 700
+ 675 1
+ 173 438
= 702 703
+ 213 5
+ 705 1
= 706 683
all 707
spec 23 96 390
spec 708 188 709
spec 704 17 710
subst 677 691 679 701 711
subst 677 679 672 689 712
= 279 657
spec 696 96 697
refl 190
law 716
subst 714 189 671 715 717
subst 673 674 672 713 718
subst 287 190 672 719 717
+ 188 423
+ 277 466
= 722 1
+ 17 189
+ 96 278
= 725 97
refl 724
law 727
subst 726 189 671 715 728
+ 277 97
+ 96 438
= 730 731
+ 307 8
+ 307 1
+ 5 734
= 733 735
all 736
spec 34 188 390
spec 737 17 738
spec 732 96 739
subst 723 724 672 729 740
= 669 438
+ 96 17
+ 1 173
= 272 744
spec 15 96 390
spec 745 17 746
+ 188 743
refl 748
law 749
subst 742 743 423 747 750
subst 670 721 672 741 751
subst 670 672 190 720 752
subst 659 96 5 667 753
= 410 212
= 1 423
refl 237
law 757
subst 756 237 1 390 758
refl 229
law 760
subst 755 1 237 759 761
subst 654 655 190 754 762
= 1 410
subst 764 229 173 390 761
subst 455 229 190 763 765
intro 766
mp 255 653 767
intro 768
intro 769
+ 743 1
+ 17 17
= 771 772
imp 773 83
all 774
imp 775 83
+ 173 5
+ 777 1
= 778 111
imp 779 83
all 780
imp 781 83
= 272 96
imp 783 83
all 784
imp 785 83
imp 782 786
= 706 18
imp 788 83
all 789
imp 790 83
= 302 17
imp 792 83
all 793
imp 794 83
imp 791 795
all 796
spec 119 17 390
spec 797 5 798
spec 787 5 799
= 8 772
imp 801 83
all 802
imp 803 83
= 771 5
imp 805 83
all 806
imp 807 83
+ 668 1
= 809 17
imp 810 83
all 811
imp 812 83
= 809 5
imp 814 83
all 815
imp 816 83
imp 92 817
imp 813 818
+ 5 5
+ 213 173
+ 821 1
= 822 17
imp 823 83
all 824
imp 825 83
= 822 5
imp 827 83
all 828
imp 829 83
imp 92 830
imp 826 831
all 832
spec 109 18 390
spec 833 1 834
spec 819 820 835
= 18 1
= 743 1
imp 838 817
spec 94 18 390
spec 839 1 840
= 97 657
spec 15 17 390
spec 842 5 843
subst 838 237 1 390 844
mp 837 841 845
mp 808 836 846
+ 772 1
= 848 772
imp 849 83
all 850
imp 851 83
+ 96 96
= 25 853
imp 854 83
all 855
imp 856 83
+ 853 1
= 858 5
imp 859 83
all 860
imp 861 83
imp 862 92
imp 857 863
spec 109 1 390
spec 108 820 865
spec 864 820 866
+ 5 180
+ 868 1
+ 772 180
= 869 870
imp 871 83
all 872
imp 873 83
+ 853 5
= 19 875
imp 876 83
all 877
imp 878 83
imp 879 857
spec 119 1 390
spec 118 820 881
spec 880 228 882
= 302 870
imp 884 83
all 885
imp 886 83
= 869 213
imp 888 83
all 889
imp 890 83
+ 678 1
= 892 292
imp 893 83
all 894
imp 895 83
= 334 5
imp 897 83
all 898
imp 899 83
= 892 5
imp 901 83
all 902
imp 903 83
imp 900 904
imp 896 905
+ 820 228
+ 96 277
+ 908 1
= 909 17
imp 910 83
all 911
imp 912 83
= 909 5
imp 914 83
all 915
imp 916 83
imp 92 917
imp 913 918
all 919
+ 1 228
spec 109 921 390
spec 920 173 922
spec 906 907 923
= 921 173
= 868 1
imp 926 904
spec 94 921 390
spec 927 173 928
+ 1 180
= 212 930
spec 15 228 390
spec 931 1 932
subst 764 229 921 933 761
subst 926 229 173 390 934
mp 925 929 935
mp 891 924 936
+ 870 1
= 938 870
imp 939 83
all 940
imp 941 83
+ 853 188
= 334 943
imp 944 83
all 945
imp 946 83
+ 943 1
= 948 5
imp 949 83
all 950
imp 951 83
imp 952 900
imp 947 953
+ 324 1
= 955 17
imp 956 83
all 957
imp 958 83
= 955 5
imp 960 83
all 961
imp 962 83
imp 92 963
imp 959 964
all 965
spec 109 173 390
spec 966 907 967
spec 954 907 968
s 870
= 219 970
imp 971 83
all 972
imp 973 83
= 294 6
imp 975 83
all 976
imp 977 83
imp 978 900
spec 210 173 390
spec 979 907 980
= 219 218
imp 982 83
all 983
imp 984 83
= 294 293
imp 986 83
all 987
imp 988 83
imp 640 640
imp 989 990
s 907
= 326 17
imp 993 83
all 994
imp 995 83
= 326 5
imp 997 83
all 998
imp 999 83
imp 92 1000
imp 996 1001
all 1002
spec 109 174 390
spec 1003 174 1004
spec 991 992 1005
= 174 174
= 218 1
imp 1008 640
spec 94 174 390
spec 1009 174 1010
refl 174
law 1012
mp 1007 1011 1013
mp 985 1006 1014
+ 220 1
= 1016 970
imp 1017 83
all 1018
imp 1019 83
+ 402 1
= 1021 5
imp 1022 83
all 1023
imp 1024 83
imp 1025 640
imp 406 1026
* 6 6
spec 1003 1028 1004
spec 1027 992 1029
mp 224 390 390
intro 1031
intro 1032
mp 226 390 1033
intro 1034
dne 1035
mp 224 1030 1036
= 1028 992
= 220 1
imp 1039 1025
spec 94 1028 390
spec 1040 992 1041
+ 5 228
+ 5 1043
+ 51 1044
= 1 970
= 970 1
+ 1044 51
+ 17 180
+ 17 1049
+ 1050 51
= 1051 1
+ 51 1043
+ 5 1053
+ 51 1
+ 17 1055
+ 51 25
= 1056 1057
+ 96 8
+ 5 97
= 1059 1060
all 1061
spec 34 5 390
spec 1062 51 1063
spec 1058 1043 1064
+ 1043 51
+ 5 1066
+ 1049 51
+ 17 1068
= 1069 25
= 1068 1
+ 51 228
+ 5 1072
spec 1058 228 1064
+ 228 51
+ 5 1075
+ 180 51
+ 17 1077
= 1078 25
spec 931 51 932
refl 1076
law 1081
subst 1079 1075 1072 1080 1082
+ 1049 1
+ 17 212
= 1084 1085
= 112 1059
all 1087
spec 23 5 390
spec 1088 228 1089
spec 1086 51 1090
subst 1071 1076 1073 1083 1091
subst 1071 1073 1053 1074 1092
refl 1067
law 1094
subst 1070 1066 1053 1093 1095
+ 1050 1
+ 17 1084
= 1097 1098
spec 1088 1043 1089
spec 1099 51 1100
subst 1052 1067 1054 1096 1101
subst 1052 1054 1045 1065 1102
s 1044
= 1 1051
+ 1044 0
s 1106
+ 1050 0
s 1108
= 1109 138
add0 1044
law 1111
refl 1107
law 1113
subst 1110 1106 1044 1112 1114
addS 1044 0
law 1116
subst 1052 1107 1104 1115 1117
refl 1048
law 1119
subst 1105 1048 1104 1118 1120
= 970 138
+ 17 25
= 848 1123
spec 1088 5 1089
spec 1124 228 1125
refl 992
law 1127
subst 1122 907 1044 1126 1128
subst 1047 1104 1048 1121 1129
subst 1047 1048 1045 1103 1130
subst 1046 992 1045 1131 1128
+ 51 5
* 1133 1133
+ 51 17
* 1135 1135
= 1136 1
+ 1133 1043
+ 1135 1
= 1139 1057
+ 1133 1
+ 51 8
= 1141 1142
all 1143
spec 23 51 390
spec 1144 5 1145
spec 1140 1043 1146
* 51 1133
* 5 1133
+ 1148 1149
* 51 1135
* 17 1135
+ 1151 1152
= 1153 1
+ 1133 1149
+ 1135 1152
= 1156 1139
= 1152 1
* 5 51
+ 1159 228
* 17 51
+ 1161 180
= 1162 930
spec 53 5 390
refl 1160
law 1165
subst 1163 1159 5 1164 1166
* 17 1055
+ 1161 70
= 1168 1169
* 96 8
* 96 5
* 96 1
+ 1172 1173
= 1171 1174
all 1175
spec 74 5 390
spec 1176 51 1177
spec 1170 5 1178
subst 1158 1160 1043 1167 1179
refl 1155
law 1181
subst 1157 1149 1043 1180 1182
+ 1 1152
= 1153 1184
= 1151 1
* 51 51
* 51 5
+ 1187 1188
* 51 17
+ 1187 1190
= 1191 1
+ 51 1188
+ 51 1190
= 1194 1055
spec 56 5 390
refl 1193
law 1197
subst 1195 1188 5 1196 1198
+ 1 1190
= 1191 1200
spec 56 51 390
refl 1189
law 1203
subst 1201 1187 51 1202 1204
subst 1192 1193 1133 1199 1205
* 51 1055
+ 1187 55
= 1207 1208
* 51 8
+ 1188 55
= 1210 1211
all 1212
spec 74 51 390
spec 1213 51 1214
spec 1209 5 1215
subst 1186 1189 1133 1206 1216
refl 1150
law 1218
subst 1185 1148 1133 1217 1219
subst 1154 1155 1138 1183 1220
* 1135 1
+ 55 70
= 1222 1223
* 1133 1
+ 55 59
= 1225 1226
all 1227
spec 80 51 390
spec 1228 5 1229
spec 1224 1133 1230
subst 1137 1150 1138 1221 1231
subst 1137 1138 1045 1147 1232
* 1133 6
* 1135 121
= 1235 1222
= 121 1
+ 5 51
= 25 42
spec 15 5 390
spec 1239 51 1240
+ 17 51
= 1 1242
= 1242 1
+ 5 0
s 1245
+ 17 0
s 1247
= 1248 138
add0 5
law 1250
refl 1246
law 1252
subst 1249 1245 5 1251 1253
addS 5 0
law 1255
subst 1244 1246 6 1254 1256
refl 1238
law 1258
subst 1243 1238 6 1257 1259
subst 1237 1238 1133 1241 1260
refl 1234
law 1262
subst 1236 6 1133 1261 1263
* 1 121
= 220 1265
refl 1028
law 1267
subst 1266 6 1133 1261 1268
subst 1039 1234 1134 1264 1269
subst 1039 1134 1045 1233 1270
subst 1039 1045 992 1132 1271
mp 1038 1042 1272
mp 1020 1037 1273
mp 974 1015 1274
mp 974 981 1275
mp 887 969 1276
= 907 907
= 870 1
imp 1279 952
spec 94 907 390
spec 1280 907 1281
refl 907
law 1283
mp 1278 1282 1284
mp 942 1277 1285
mp 887 937 1286
mp 874 883 1287
mp 804 867 1288
= 820 820
= 772 1
imp 1291 862
spec 94 820 390
spec 1292 820 1293
refl 820
law 1295
mp 1290 1294 1296
mp 852 1289 1297
mp 804 847 1298
mp 776 800 1299
subst 464 5 96 664 1300
mp 187 770 1301
intro 1302
mp 238 390 390
intro 1304
intro 1305
mp 240 390 1306
intro 1307
dne 1308
mp 238 1303 1309
intro 1310
mp 236 390 390
intro 1312
intro 1313
mp 240 390 1314
intro 1315
dne 1316
mp 236 1311 1317
intro 1318
mp 92 390 390
mp 241 1319 1320
intro 1321
spec 171 1 390
spec 170 5 1323
mp 621 1324 390
mp 92 1322 1325
mp 258 390 1326
intro 1327
+ 656 5
= 1329 269
= 1 96
refl 17
law 1332
subst 1331 17 5 390 1333
subst 660 5 17 1334 666
= 396 269
= 1 5
subst 661 96 1 390 663
refl 1
law 1339
subst 1337 1 96 1338 1340
refl 181
law 1342
subst 1336 96 1 1341 1343
subst 1330 17 5 1335 1344
subst 455 229 181 1345 765
intro 1346
mp 253 390 1347
mp 255 1348 652
intro 1349
intro 1350
= 7 96
imp 1352 83
all 1353
imp 1354 83
subst 1355 1 96 1338 390
subst 630 5 17 1334 1356
mp 179 1351 1357
intro 1358
mp 37 390 390
intro 1360
intro 1361
mp 233 390 1362
intro 1363
dne 1364
mp 37 1359 1365
intro 1366
mp 231 390 390
intro 1368
intro 1369
mp 233 390 1370
intro 1371
dne 1372
mp 231 1367 1373
intro 1374
mp 165 390 390
mp 234 1375 1376
mp 258 390 1377
intro 1378
mp 621 1328 1379
intro 1380
dne 1381
intro 1382
mp 242 390 390
intro 1384
intro 1385
mp 244 390 1386
intro 1387
dne 1388
mp 242 1383 1389
intro 1390
mp 235 390 390
intro 1392
intro 1393
mp 244 390 1394
intro 1395
dne 1396
mp 235 1391 1397
intro 1398
mp 245 390 390
intro 1400
intro 1401
mp 247 390 1402
intro 1403
dne 1404
mp 245 1399 1405
intro 1406
mp 230 390 390
intro 1408
intro 1409
mp 247 390 1410
intro 1411
dne 1412
mp 230 1407 1413
intro 1414
mp 248 390 390
intro 1416
intro 1417
mp 250 390 1418
intro 1419
dne 1420
mp 248 1415 1421
intro 1422
mp 227 390 390
intro 1424
intro 1425
mp 250 390 1426
intro 1427
dne 1428
mp 227 1423 1429
intro 1430
mp 251 1431 390
intro 1432
gen 1433
gen 1434
gen 1435
gen 1436
gen 1437
mp 264 620 1438
intro 1439
+ 1242 1
= 1441 1238
imp 1442 83
all 1443
imp 1444 83
= 778 18
imp 1446 83
all 1447
imp 1448 83
= 272 17
imp 1450 83
all 1451
imp 1452 83
imp 1449 1453
all 1454
spec 119 5 390
spec 1455 1 1456
spec 117 51 1457
= 122 1238
imp 1459 83
all 1460
imp 1461 83
= 1441 121
imp 1463 83
all 1464
imp 1465 83
+ 96 51
+ 1467 1
= 1468 401
imp 1469 83
all 1470
imp 1471 83
+ 401 1
= 1473 5
imp 1474 83
all 1475
imp 1476 83
= 1468 5
imp 1478 83
all 1479
imp 1480 83
imp 1477 1481
imp 1472 1482
+ 1 51
+ 173 51
+ 1485 1
= 1486 17
imp 1487 83
all 1488
imp 1489 83
= 1486 5
imp 1491 83
all 1492
imp 1493 83
imp 92 1494
imp 1490 1495
all 1496
spec 109 1238 390
spec 1497 6 1498
spec 1483 1484 1499
= 1238 6
imp 1244 1481
spec 94 1238 390
spec 1502 6 1503
= 1 121
refl 6
law 1506
subst 1505 6 1133 1261 1507
subst 1244 1133 6 1508 1241
mp 1501 1504 1509
mp 1466 1500 1510
= 7 1238
imp 1512 83
all 1513
imp 1514 83
= 1473 121
imp 1516 83
all 1517
imp 1518 83
imp 157 1477
imp 1519 1520
= 175 17
imp 1522 83
all 1523
imp 1524 83
= 175 5
imp 1526 83
all 1527
imp 1528 83
imp 92 1529
imp 1525 1530
all 1531
spec 109 6 390
spec 1532 138 1533
spec 1521 1484 1534
mp 126 1535 390
= 138 1484
= 6 1
imp 1538 157
spec 94 138 390
spec 1539 1484 1540
= 1 1238
spec 15 1 390
spec 14 51 1543
refl 1484
law 1545
subst 1542 1484 1055 1544 1546
= 1238 1
+ 1 0
s 1549
= 1246 138
add0 1
law 1552
refl 1550
law 1554
subst 1551 1549 1 1553 1555
addS 1 0
law 1557
subst 1548 1550 138 1556 1558
subst 1542 1484 138 1559 1546
subst 1538 1484 1055 1544 1560
subst 1538 1055 1484 1547 1561
mp 1537 1541 1562
mp 1515 1536 1563
mp 1462 1511 1564
mp 1445 1458 1565
intro 1566
gen 1567
gen 1568
mp 211 1440 1569
intro 1570
imp 179 83
= 17 1
mp 199 390 390
intro 1574
intro 1575
mp 201 390 1576
intro 1577
dne 1578
mp 187 1579 390
subst 1337 1 190 1580 1340
mp 192 390 390
intro 1582
intro 1583
mp 194 390 1584
intro 1585
dne 1586
mp 187 1587 390
subst 1573 190 1 1581 1588
intro 1589
imp 630 83
= 8 213
imp 1592 83
all 1593
imp 1594 83
imp 1591 1595
spec 171 96 390
spec 1596 17 1597
mp 1572 1598 390
mp 187 1590 1599
mp 88 390 1600
intro 1601
mp 197 390 390
intro 1603
intro 1604
mp 201 390 1605
intro 1606
dne 1607
mp 179 1608 390
subst 1337 1 181 1609 1340
mp 183 390 390
intro 1611
intro 1612
mp 194 390 1613
intro 1614
dne 1615
mp 179 1616 390
subst 1573 181 1 1610 1617
mp 88 390 1618
intro 1619
mp 1572 1602 1620
intro 1621
dne 1622
intro 1623
intro 1624
gen 1625
gen 1626
gen 1627
gen 1628
mp 208 1571 1629
intro 1630
imp 149 83
spec 167 1 390
spec 166 5 1633
mp 1632 1634 390
mp 157 390 1635
intro 1636
dne 1637
intro 1638
gen 1639
gen 1640
mp 172 1631 1641
intro 1642
imp 1337 83
spec 160 1 390
spec 159 5 1645
imp 105 83
= 8 96
imp 1648 83
all 1649
imp 1650 83
imp 1647 1651
spec 151 5 390
spec 1652 1 1653
mp 145 1654 390
mp 149 1646 1655
imp 1573 105
spec 94 5 390
spec 1657 1 1658
subst 1337 1 5 390 1340
mp 88 1659 1660
mp 92 390 1661
intro 1662
mp 1644 1656 1663
intro 1664
gen 1665
gen 1666
mp 168 1643 1667
intro 1668
= 1473 17
imp 1670 83
all 1671
imp 1672 83
spec 143 1 390
mp 137 1674 390
spec 177 1 390
+ 174 5
= 1677 1
+ 173 17
= 1 1679
refl 111
law 1681
subst 1680 111 17 390 1682
subst 1331 17 111 1683 1333
= 1677 272
subst 660 5 138 390 666
+ 51 657
+ 96 138
+ 173 6
= 1 1689
= 1689 1
+ 96 1055
+ 173 1133
= 1693 1
+ 51 97
+ 51 777
= 1696 1055
spec 745 1 746
refl 1695
law 1699
subst 1697 97 657 1698 1700
+ 173 1055
+ 51 272
= 1702 1703
spec 686 51 687
spec 1704 1 1705
subst 1694 1695 1687 1701 1706
= 1689 272
refl 1688
law 1709
subst 1708 138 1055 1561 1710
subst 1691 1692 1687 1707 1711
subst 1690 1688 1687 1712 1710
+ 51 96
+ 1714 1
+ 51 173
+ 1716 5
= 1717 1
+ 1716 1
= 1719 1703
spec 1144 96 1145
spec 1720 1 1721
subst 1718 1695 1687 1701 1722
= 1677 13
= 174 1
spec 745 51 746
= 1 1485
= 1485 1
+ 96 0
s 1729
+ 173 0
s 1731
= 1732 138
add0 96
law 1734
refl 1730
law 1736
subst 1733 1729 96 1735 1737
addS 96 0
law 1739
subst 1728 1730 401 1738 1740
refl 1467
law 1742
subst 1727 1467 401 1741 1743
subst 1725 1467 1714 1726 1744
refl 1473
law 1746
subst 1724 401 1714 1745 1747
subst 1678 1715 1687 1723 1748
subst 1678 1687 1688 1713 1749
subst 1685 138 5 1686 1750
subst 1678 111 17 1684 1751
mp 1670 1676 1752
intro 1753
mp 179 390 1754
intro 1755
gen 1756
mp 141 1675 1757
intro 1758
dne 1759
mp 1673 390 1760
intro 1761
= 96 97
subst 1337 1 0 390 1340
= 1 1729
add0 17
law 1766
refl 1247
law 1768
subst 1765 1247 17 1767 1769
subst 1763 0 1 1764 1770
subst 231 25 5 390 1771
mp 37 390 1772
intro 1773
dne 1774
mp 1673 390 1775
intro 1776
mp 137 1762 1777
intro 1778
dne 1779
mp 1673 390 1780
intro 1781
gen 1782
mp 91 390 1783
intro 1784
dne 1785
intro 1786
intro 1787
gen 1788
gen 1789
mp 161 1669 1790
intro 1791
= 8 121
imp 1793 83
all 1794
imp 1795 83
imp 169 1796
all 1797
imp 151 1798
all 1799
imp 86 83
= 8 0
imp 1802 83
all 1803
imp 1804 83
imp 1801 1805
all 1806
ind 151
spec 86 1 390
mp 86 390 1809
intro 1810
dne 1811
intro 1812
gen 1813
mp 1807 1808 1814
= 25 401
imp 1816 83
all 1817
imp 1818 83
= 8 174
imp 1820 83
all 1821
imp 1822 83
spec 128 1 390
spec 127 17 1824
imp 464 83
= 8 173
imp 1827 83
all 1828
imp 1829 83
imp 1826 1830
spec 1831 1 390
= 175 6
imp 1833 83
all 1834
imp 1835 83
imp 464 1836
spec 128 17 390
spec 1837 1 1838
mp 105 1839 390
subst 1529 138 5 1686 1840
mp 1673 390 1841
intro 1842
mp 1647 1832 1843
mp 1651 1825 1844
subst 1823 138 5 1686 1845
mp 1819 390 1846
intro 1847
gen 1848
mp 141 1675 1849
intro 1850
dne 1851
mp 1796 390 1852
intro 1853
= 8 401
imp 1855 83
all 1856
imp 1857 83
spec 86 6 390
subst 1858 0 1 1764 1859
mp 1796 390 1860
intro 1861
mp 137 1854 1862
intro 1863
dne 1864
intro 1865
gen 1866
intro 1867
gen 1868
mp 1800 1815 1869
mp 152 1792 1870
intro 1871
= 138 0
imp 1873 83
= 6 138
imp 1875 83
all 1876
imp 1877 83
imp 1874 1878
imp 143 1879
all 1880
= 0 0
imp 1882 83
= 0 138
imp 1884 83
all 1885
imp 1886 83
imp 1883 1887
ind 143
refl 0
law 1890
mp 1882 390 1891
intro 1892
dne 1893
intro 1894
mp 1888 1889 1895
= 138 138
spec 1876 1 390
refl 138
law 1899
mp 1897 1898 1900
intro 1901
intro 1902
intro 1903
gen 1904
mp 1881 1896 1905
mp 144 1872 1906
intro 1907
nz 1
law 1909
+ 5 138
= 1911 1245
+ 1 6
= 1913 1549
= 6 0
imp 1914 1915
+ 1 121
= 1917 13
= 121 5
imp 1918 1919
all 1920
spec 46 138 390
spec 1921 0 1922
spec 1916 5 1923
+ 17 6
= 1925 1
+ 121 5
= 1927 1
= 1 1247
refl 1245
law 1930
subst 1929 1245 5 1251 1931
subst 1928 5 1245 1932 390
+ 51 13
= 1 1927
+ 1135 5
= 1936 1
+ 51 18
= 1938 1055
spec 1239 1 1240
refl 1142
law 1941
subst 1939 8 13 1940 1942
spec 1140 1 1146
subst 1937 1142 1934 1943 1944
= 1927 13
refl 7
law 1947
subst 1946 6 1133 1261 1948
subst 1928 1141 1934 1945 1949
subst 1935 7 1934 1950 1948
+ 5 1055
+ 17 1133
= 1953 1
spec 1058 1 1064
subst 1954 1142 1934 1943 1955
= 1925 25
refl 1911
law 1958
subst 1957 138 1055 1561 1959
subst 1926 1952 1934 1956 1960
subst 1926 1934 7 1951 1961
subst 1926 7 1245 1933 1962
mp 1912 1924 1963
mp 1873 1910 1964
mp 83 390 1965
intro 1966
gen 1967
mp 132 390 1968
intro 1969
dne 1970
intro 1971
gen 1972
mp 135 1908 1973
intro 1974
spec 1517 1 390
+ 401 5
= 1977 138
= 1 111
refl 25
law 1980
subst 1979 25 5 390 1981
subst 660 5 25 1982 666
= 1977 1
+ 51 42
s 25
s 111
= 1 1987
= 1987 1
+ 42 51
+ 5 96
+ 1991 51
= 1992 1
+ 1 1135
= 1952 1142
spec 34 1 390
spec 33 51 1996
spec 1995 17 1997
+ 1 1242
+ 5 1467
= 2000 8
spec 842 51 843
refl 1999
law 2003
subst 2001 1242 1135 2002 2004
+ 1991 1
= 2006 1060
spec 23 1 390
spec 22 17 2008
spec 2007 51 2009
subst 1993 1999 1994 2005 2010
subst 1993 1994 1985 1998 2011
s 42
= 1 1992
+ 42 0
s 2015
+ 1991 0
s 2017
= 2018 138
add0 42
law 2020
refl 2016
law 2022
subst 2019 2015 42 2021 2023
addS 42 0
law 2025
subst 1993 2016 2013 2024 2026
refl 1990
law 2028
subst 2014 1990 2013 2027 2029
= 1987 138
spec 842 1 843
refl 1986
law 2033
subst 2031 25 42 2032 2034
subst 1989 2013 1990 2030 2035
subst 1989 1990 1985 2012 2036
subst 1988 1986 1985 2037 2034
+ 1714 5
= 2039 1
+ 51 111
= 2041 1055
refl 1057
law 2043
subst 2042 25 42 2032 2044
= 1715 1695
spec 1144 17 1145
spec 2046 1 2047
subst 2040 1057 1985 2045 2048
= 1977 13
= 401 1
= 1 1467
= 1467 1
= 1730 138
refl 1248
law 2055
subst 2054 1247 17 1767 2056
addS 17 0
law 2058
subst 2053 1248 121 2057 2059
refl 1242
law 2061
subst 2052 1242 121 2060 2062
subst 2051 1242 1135 2002 2063
refl 122
law 2065
subst 2050 121 1135 2064 2066
subst 1984 1139 1985 2049 2067
subst 1984 1985 1986 2038 2068
subst 1978 25 5 1983 2069
mp 123 1976 2070
intro 2071
mp 1519 390 2072
intro 2073
gen 2074
mp 91 390 2075
intro 2076
dne 2077
intro 2078
gen 2079
gen 2080
mp 129 1975 2081
intro 2082
spec 784 1 390
+ 97 5
= 2085 18
= 778 97
= 777 96
imp 2087 2088
+ 213 17
+ 2090 1
= 2091 8
= 2090 5
imp 2092 2093
all 2094
spec 40 97 390
spec 2095 17 2096
spec 2089 5 2097
+ 777 17
= 2099 1
+ 1 1991
+ 1679 5
= 1 2102
= 2102 1
+ 17 173
+ 2105 5
= 2106 1
+ 5 657
spec 1062 1 1063
spec 32 96 2109
+ 17 777
= 2111 25
refl 1060
law 2113
subst 2112 97 657 1698 2114
+ 2105 1
+ 17 272
= 2116 2117
spec 1088 96 1089
spec 2118 1 2119
subst 2107 1060 2108 2115 2120
subst 2107 2108 2101 2110 2121
= 2102 13
spec 745 5 746
refl 112
law 2125
subst 2123 111 1991 2124 2126
subst 2104 2006 2101 2122 2127
subst 2103 112 2101 2128 2126
+ 657 5
+ 5 173
+ 2131 17
= 2132 1
+ 1 111
+ 5 1679
= 2135 8
refl 2134
law 2137
subst 2136 111 1991 2124 2138
+ 2131 1
+ 5 272
= 2140 2141
spec 22 96 2008
spec 2142 5 2143
subst 2133 2134 2101 2139 2144
= 2099 42
refl 2085
law 2147
subst 2146 97 657 1698 2148
subst 2100 2130 2101 2145 2149
subst 2100 2101 112 2129 2150
subst 2100 112 18 390 2151
mp 2086 2098 2152
mp 98 2084 2153
intro 2154
mp 786 390 2155
intro 2156
gen 2157
mp 115 390 2158
intro 2159
dne 2160
intro 2161
gen 2162
gen 2163
gen 2164
mp 120 2083 2165
intro 2166
= 302 96
imp 2168 83
all 2169
imp 2170 83
+ 173 8
= 2172 17
spec 2169 8 390
+ 213 18
= 2175 1
= 1 777
refl 97
law 2178
subst 2177 97 17 390 2179
subst 1331 17 97 2180 1333
= 2175 13
= 1 2090
refl 777
law 2184
subst 2183 777 96 390 2185
subst 661 96 777 2186 663
+ 1 2131
+ 2090 5
= 1 2189
= 2189 1
+ 17 213
+ 2192 5
= 2193 1
+ 5 744
spec 32 173 2109
+ 17 705
= 2197 25
+ 1 213
= 302 2199
spec 15 173 390
spec 2200 1 2201
refl 2141
law 2203
subst 2198 272 744 2202 2204
+ 2192 1
+ 17 302
= 2206 2207
spec 1088 173 1089
spec 2208 1 2209
subst 2194 2141 2195 2205 2210
subst 2194 2195 2188 2196 2211
= 2189 13
spec 2200 5 2201
refl 778
law 2215
subst 2213 777 2131 2214 2216
subst 2191 2140 2188 2212 2217
subst 2190 778 2188 2218 2216
+ 173 13
+ 213 237
= 2221 1
+ 1 777
+ 5 2090
= 2224 8
refl 2223
law 2226
subst 2225 777 2131 2214 2227
+ 292 8
+ 5 334
= 2229 2230
all 2231
spec 34 173 390
spec 2232 1 2233
spec 685 5 2234
subst 2222 2223 2188 2228 2235
= 2175 302
refl 2172
law 2238
subst 2237 8 13 1940 2239
subst 2176 2220 2188 2236 2240
subst 2176 2188 778 2219 2241
subst 2182 777 96 2187 2242
subst 2176 97 17 2181 2243
mp 2173 2174 2244
intro 2245
mp 2171 390 2246
intro 2247
gen 2248
mp 100 390 2249
intro 2250
dne 2251
mp 1453 390 2252
intro 2253
gen 2254
mp 100 390 2255
intro 2256
dne 2257
intro 2258
intro 2259
gen 2260
gen 2261
gen 2262
mp 110 2167 2263
intro 2264
= 1245 1
spec 90 0 390
= 1247 1
subst 2268 5 1 390 1251
mp 2266 2267 2269
intro 2270
intro 2271
gen 2272
gen 2273
mp 95 2265 2274
intro 2275
spec 84 1 390
spec 3 1 390
mp 3 2277 2278
intro 2279
gen 2280
mp 87 2276 2281
intro 2282
* 743 5
= 2284 1
* 1 18
* 5 743
= 2287 1
* 1 17
+ 2289 64
* 5 96
* 5 17
+ 2291 2292
= 2293 1
+ 70 64
+ 1172 2292
+ 1172 1
= 2296 2297
spec 66 1 390
spec 65 5 2299
refl 2295
law 2301
subst 2298 64 59 2300 2302
+ 1 2292
= 2293 2304
spec 65 17 2299
refl 2290
law 2307
subst 2305 2289 70 2306 2308
subst 2294 2295 77 2303 2309
* 5 97
+ 2291 59
= 2311 2312
spec 74 1 390
spec 73 17 2314
spec 2313 5 2315
subst 2288 2290 77 2310 2316
* 743 1
* 1 743
= 2318 2319
spec 66 18 390
spec 2320 1 2321
subst 2285 2286 77 2317 2322
gen 2323
gen 2324
gen 2325
mp 81 2283 2326
intro 2327
* 17 1911
* 17 138
+ 69 2330
= 2329 2331
imp 72 2332
all 2333
* 5 1549
* 5 0
+ 59 2336
= 2335 2337
ind 72
* 17 1245
= 2340 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2344 2345
* 17 0
= 1 2347
mul0 5
law 2349
refl 2336
law 2351
subst 2348 2336 0 2350 2352
refl 2343
law 2354
subst 2346 0 2336 2353 2355
= 1 2344
add0 59
law 2358
subst 2357 2343 59 2359 2355
subst 2342 2343 2337 2356 2360
= 2340 70
refl 2335
law 2363
subst 2362 1549 1 1553 2364
subst 2341 59 2337 2361 2365
mp 2338 2339 2366
* 96 1925
= 2368 1
* 17 9
s 18
* 96 2371
= 2372 1
+ 68 17
* 96 18
+ 2375 96
= 2376 1
+ 71 17
* 96 17
+ 2379 1172
+ 2380 96
= 2381 1
+ 70 17
+ 69 2383
+ 1172 96
+ 2379 2385
+ 2379 1
= 2386 2387
* 96 6
= 1 2389
mulS 17 1
law 2391
refl 2330
law 2393
subst 2390 2330 2383 2392 2394
refl 2384
law 2396
subst 2388 2383 2330 2395 2397
+ 2380 1
+ 2379 2297
= 2399 2400
* 173 96
+ 2402 5
+ 2403 1
+ 2402 8
= 2404 2405
all 2406
spec 23 69 390
spec 2407 70 2408
spec 2401 17 2409
subst 2382 2384 2331 2398 2410
= 2376 657
refl 2374
law 2413
subst 2412 68 71 390 2414
subst 2377 2378 2331 2411 2415
mulS 17 8
law 2417
subst 2373 2374 2331 2416 2418
= 2368 1173
addS 5 1
law 2421
refl 2329
law 2423
subst 2420 1911 9 2422 2424
subst 2369 2370 2331 2419 2425
intro 2426
gen 2427
mp 2334 2367 2428
gen 2429
gen 2430
mp 75 2328 2431
intro 2432
* 5 138
* 138 5
= 2434 2435
imp 65 2436
all 2437
* 1 0
= 2439 48
ind 65
= 2336 1
* 0 5
= 1 2443
spec 49 1 390
refl 48
law 2446
subst 2444 48 0 2445 2447
mul0 1
law 2449
subst 2442 0 48 2448 2450
mp 2440 2441 2451
* 17 6
= 2453 1
+ 59 5
+ 69 17
= 2456 1
+ 64 5
* 6 17
= 1 2459
spec 62 1 390
spec 61 5 2461
refl 2435
law 2463
subst 2460 2435 2458 2462 2464
= 2456 42
refl 2455
law 2467
subst 2466 59 64 390 2468
subst 2457 2458 2435 2465 2469
mulS 5 1
law 2471
subst 2454 2455 2435 2470 2472
intro 2473
gen 2474
mp 2438 2452 2475
gen 2476
mp 67 2433 2477
intro 2478
* 6 138
+ 2434 138
= 2480 2481
imp 61 2482
all 2483
* 138 0
+ 2439 0
= 2485 2486
ind 61
* 6 0
= 2489 1
= 0 1
+ 2336 0
= 1 2492
add0 2439
law 2494
refl 2486
law 2496
subst 2493 2486 2439 2495 2497
= 1 2336
refl 2439
law 2500
subst 2499 2439 0 2450 2501
subst 2491 2439 2486 2498 2502
mul0 138
law 2504
subst 2490 0 2486 2503 2505
mp 2487 2488 2506
* 121 6
= 2508 1
+ 58 6
* 121 5
+ 2511 121
= 2512 1
+ 60 6
+ 69 5
+ 2515 121
= 2516 1
+ 60 5
s 2518
+ 2515 17
s 2520
= 2521 1
+ 2455 1
s 2523
+ 2456 5
s 2525
= 2526 1
+ 2455 138
+ 2456 6
= 2529 1913
= 1 2453
refl 2434
law 2532
subst 2531 2434 2455 2472 2533
refl 2528
law 2535
subst 2530 2455 2434 2534 2536
= 1 2529
addS 2455 1
law 2539
subst 2538 2528 2524 2540 2536
subst 2527 2528 2481 2537 2541
= 2521 138
+ 2515 1
+ 2345 5
= 2544 2545
+ 2379 5
+ 2547 1
+ 2387 5
= 2548 2549
all 2550
spec 29 59 390
spec 2551 1 2552
spec 2546 5 2553
refl 2519
law 2555
subst 2543 2518 2523 2554 2556
subst 2522 2524 2481 2542 2557
addS 60 5
law 2559
subst 2517 2519 2481 2558 2560
= 2512 1917
refl 2510
law 2563
subst 2562 58 60 390 2564
subst 2513 2514 2481 2561 2565
mulS 6 1
law 2567
subst 2509 2510 2481 2566 2568
intro 2569
gen 2570
mp 2484 2507 2571
gen 2572
mp 63 2479 2573
intro 2574
* 51 138
= 2576 138
imp 56 2577
all 2578
* 51 0
= 2580 0
ind 56
mul0 51
law 2583
mp 2581 2582 2584
* 51 6
= 2586 1
+ 55 51
+ 1188 51
= 2589 1
+ 55 0
s 2591
+ 1188 0
s 2593
= 2594 1
s 55
s 1188
= 2597 138
refl 2596
law 2599
subst 2598 55 1 390 2600
= 2594 138
add0 55
law 2603
refl 2592
law 2605
subst 2602 2591 55 2604 2606
subst 2595 2596 138 2601 2607
addS 55 0
law 2609
subst 2590 2592 138 2608 2610
mulS 51 1
law 2612
subst 2587 2588 138 2611 2613
intro 2614
gen 2615
mp 2579 2585 2616
mp 57 2575 2617
intro 2618
= 1159 1
+ 2439 1
+ 2336 5
= 2622 1
= 2622 13
refl 2621
law 2625
subst 2624 2439 0 2450 2626
subst 2623 2 1 2278 2627
mulS 1 0
law 2629
subst 2620 2621 1 2628 2630
gen 2631
mp 54 2619 2632
intro 2633
* 0 138
= 2635 0
imp 49 2636
all 2637
* 0 0
= 2639 0
ind 49
mul0 0
law 2642
mp 2640 2641 2643
* 0 6
= 2645 1
+ 48 0
+ 2443 0
= 2648 1
add0 48
law 2650
subst 2649 48 0 390 2651
mulS 0 1
law 2653
subst 2646 2647 0 2652 2654
intro 2655
gen 2656
mp 2638 2644 2657
mp 50 2634 2658
intro 2659
= 97 25
imp 2661 417
= 272 8
imp 2663 416
all 2664
spec 40 17 390
spec 2665 5 2666
spec 2662 1 2667
= 111 1
= 1991 1
spec 14 5 1543
subst 2670 13 8 2671 390
subst 2669 42 8 2672 2032
mp 36 2668 2673
intro 2674
gen 2675
gen 2676
gen 2677
mp 47 2660 2678
intro 2679
+ 17 138
= 2681 1911
imp 2682 37
imp 38 2683
all 2684
= 1245 1549
imp 2686 88
ind 38
subst 2268 1549 1 1553 390
subst 1573 1245 1 2689 1932
intro 2690
mp 2687 2688 2691
= 1986 9
inj 25 8
law 2694
+ 96 6
= 2696 1
subst 2697 1911 9 2422 390
= 1 2696
addS 17 1
law 2700
refl 2681
law 2702
subst 2699 2681 1986 2701 2703
subst 1989 2681 9 2698 2704
mp 2693 2695 2705
mp 36 390 2706
intro 2707
intro 2708
gen 2709
mp 2685 2692 2710
gen 2711
gen 2712
mp 41 2680 2713
intro 2714
+ 96 18
= 2716 1
+ 743 5
= 2718 1
+ 237 1
+ 423 1
+ 17 97
= 2721 2722
spec 1088 17 1089
spec 2723 1 2724
= 2718 13
refl 19
law 2727
subst 2726 18 237 844 2728
subst 2719 2720 31 2725 2729
= 1 2718
+ 96 25
= 771 2732
= 778 2172
all 2734
spec 23 17 390
spec 2735 5 2736
spec 2733 1 2737
subst 2731 19 20 2738 2728
subst 2717 19 31 2730 2739
gen 2740
gen 2741
gen 2742
mp 35 2715 2743
intro 2744
+ 17 13
+ 111 17
= 1 2747
spec 2735 1 2736
spec 1087 5 2749
refl 26
law 2751
subst 2748 26 2746 2750 2752
= 2716 97
refl 20
law 2755
subst 2754 8 13 1940 2756
subst 2717 2746 26 2753 2757
subst 2719 20 26 2758 2738
gen 2759
gen 2760
gen 2761
mp 30 2745 2762
intro 2763
+ 18 138
+ 17 1911
= 2765 2766
imp 21 2767
all 2768
+ 8 0
+ 5 1549
= 2770 2771
ind 21
+ 18 0
= 2774 1
= 18 25
= 1 1245
refl 1549
law 2778
subst 2777 1549 1 1553 2779
refl 8
law 2781
subst 2776 1 1549 2780 2782
add0 8
law 2784
subst 2775 8 2771 2783 2785
mp 2772 2773 2786
+ 743 6
= 2788 1
s 19
s 2718
= 2791 1
s 20
s 2716
= 2794 1
+ 17 9
+ 96 2371
= 2797 97
= 1 1925
subst 2799 1911 9 2422 1959
refl 2796
law 2801
subst 2798 9 1911 2800 2802
= 1 2797
addS 17 8
law 2805
subst 2804 2796 2793 2806 2802
subst 2795 2796 2766 2803 2807
= 2791 138
refl 2790
law 2810
subst 2809 19 20 390 2811
subst 2792 2793 2766 2808 2812
addS 18 1
law 2814
subst 2789 2790 2766 2813 2815
intro 2816
gen 2817
mp 2769 2787 2818
gen 2819
gen 2820
mp 24 2764 2821
intro 2822
+ 138 5
= 1911 2824
imp 14 2825
all 2826
= 1549 2
ind 14
+ 0 5
= 1 2830
refl 2
law 2832
subst 2831 2 1 2278 2833
subst 2266 1 2 2834 1553
mp 2828 2829 2835
= 2371 1
s 13
+ 6 17
= 1 2839
spec 11 1 390
spec 10 5 2841
refl 2824
law 2843
subst 2840 2824 2838 2842 2844
= 2371 138
refl 9
law 2847
subst 2846 8 13 390 2848
subst 2837 2838 2824 2845 2849
subst 1926 9 2824 2850 2422
intro 2851
gen 2852
mp 2827 2836 2853
gen 2854
mp 16 2823 2855
intro 2856
+ 6 138
s 1911
= 2858 2859
imp 10 2860
all 2861
+ 138 0
= 2863 1550
ind 10
+ 6 0
= 2866 1
subst 1875 1 1549 2780 1900
add0 138
law 2869
subst 2867 138 1550 2868 2870
mp 2864 2865 2871
+ 121 6
= 2873 1
s 7
s 1927
= 2876 1
s 9
s 2371
= 2879 138
refl 2878
law 2881
subst 2880 9 1911 2800 2882
= 2876 138
refl 2875
law 2885
subst 2884 7 9 390 2886
subst 2877 2878 2859 2883 2887
addS 6 1
law 2889
subst 2874 2875 2859 2888 2890
intro 2891
gen 2892
mp 2862 2872 2893
gen 2894
mp 12 2857 2895
intro 2896
+ 0 138
= 2898 138
imp 3 2899
all 2900
+ 0 0
= 2902 0
ind 3
add0 0
law 2905
mp 2903 2904 2906
+ 0 6
= 2908 1
s 2
s 2830
= 2911 138
refl 2910
law 2913
subst 2912 2 1 390 2914
addS 0 1
law 2916
subst 2909 2910 138 2915 2917
intro 2918
gen 2919
mp 2901 2907 2920
mp 4 2897 2921"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((∀ n6 : Nat, ((((n3 * n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → ((((((n3 * n3) + n4) = n0) → ((((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → (((n1 = n4) → ((n2 = n3) → False)) → False)) → ((((∀ n6 : Nat, (((n3 + n6) = n4) → False)) → False) → (((n1 = n3) → (((n3 + n2) = n4) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False) → (n5 = ((n2 * n2) + n1))) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n5 = (((n1 * n1) + n1) + n2))) → False)) → False) → (n5 = n0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((n3 * n3) + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n0) + n6) = ((Nat.succ n3) * (Nat.succ n3))))) ∧ ((((n3 * n3) + n4) = n0) ∧ (((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → ((n1 = n4) ∧ (n2 = n3))) ∧ ((∃ n6 : Nat, ((n3 + n6) = n4)) → ((n1 = n3) ∧ ((n3 + n2) = n4)))))) → ((((∃ n6 : Nat, (((Nat.succ n1) + n6) = n2)) → (n5 = ((n2 * n2) + n1))) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n5 = (((n1 * n1) + n1) + n2)))) → (n5 = n0))))))))) :=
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
