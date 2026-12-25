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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
v n5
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
v n2
* 29 29
+ 30 2
= 31 11
imp 32 6
all 33
imp 34 6
s 11
+ 36 2
s 29
* 38 38
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 35 44
imp 45 6
v n1
* 47 47
+ 48 2
= 49 10
s 47
+ 51 2
= 52 29
imp 53 6
all 54
imp 55 6
v n3
= 57 2
= 29 47
imp 59 6
imp 58 60
imp 61 6
imp 56 62
+ 29 2
= 64 47
imp 65 6
all 66
imp 67 6
= 57 47
+ 47 29
= 70 2
imp 71 6
imp 69 72
imp 73 6
imp 68 74
imp 75 6
imp 63 76
imp 77 6
imp 78 6
imp 50 79
imp 80 6
imp 81 6
imp 46 82
imp 83 6
= 57 4
= 29 11
imp 86 6
imp 85 87
imp 88 6
imp 84 89
imp 28 90
all 91
all 92
all 93
all 94
all 95
all 96
all 97"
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
+ 129 1
= 153 18
imp 154 83
all 155
imp 156 83
imp 157 111
all 158
all 159
all 160
s 17
+ 162 1
= 163 6
imp 164 83
all 165
imp 166 83
imp 102 167
all 168
all 169
= 7 5
imp 171 83
all 172
imp 173 83
imp 174 83
all 175
= 1 0
imp 177 83
s 1
= 5 179
imp 180 83
all 181
imp 182 83
imp 178 183
all 184
imp 102 83
= 8 17
imp 187 83
all 188
imp 189 83
imp 186 190
all 191
all 192
imp 98 83
= 163 5
imp 195 83
all 196
imp 197 83
imp 194 198
imp 102 199
all 200
all 201
imp 190 98
imp 102 203
all 204
all 205
= 7 17
imp 207 83
all 208
imp 209 83
imp 186 210
all 211
all 212
imp 198 83
imp 214 190
all 215
all 216
* 17 17
+ 218 1
= 219 106
imp 220 83
all 221
imp 222 83
* 5 5
+ 224 1
= 225 106
imp 226 83
all 227
imp 228 83
s 106
+ 230 1
* 6 6
= 231 232
imp 233 83
all 234
imp 235 83
imp 236 83
imp 229 237
imp 238 83
imp 239 102
imp 223 240
all 241
all 242
all 243
* 162 162
= 231 245
imp 246 83
all 247
imp 248 83
imp 249 83
imp 223 250
imp 251 83
imp 239 98
imp 252 253
all 254
all 255
all 256
= 231 17
imp 258 83
all 259
imp 260 83
+ 224 17
= 1 262
imp 261 263
= 25 106
imp 265 83
all 266
imp 267 83
+ 218 17
+ 269 5
= 1 270
imp 268 271
imp 272 83
imp 264 273
imp 274 83
* 106 106
+ 276 1
= 277 5
imp 278 83
all 279
imp 280 83
* 230 230
= 7 282
imp 283 83
all 284
imp 285 83
imp 286 83
imp 281 287
imp 288 83
imp 268 289
imp 275 290
all 291
all 292
all 293
= 219 5
imp 295 83
all 296
imp 297 83
= 7 245
imp 299 83
all 300
imp 301 83
imp 302 83
imp 298 303
imp 304 83
imp 261 305
imp 275 306
all 307
all 308
all 309
v n5
s 311
+ 312 1
= 313 121
imp 314 83
all 315
imp 316 83
+ 276 121
= 1 318
imp 317 319
= 122 311
imp 321 83
all 322
imp 323 83
* 121 121
+ 325 121
+ 326 106
= 1 327
imp 324 328
imp 329 83
imp 320 330
imp 331 83
= 121 17
= 106 5
imp 334 83
imp 333 335
imp 336 83
imp 275 337
imp 332 338
all 339
all 340
all 341
all 342
all 343
imp 167 102
all 345
all 346
= 219 311
imp 348 83
all 349
imp 350 83
= 313 245
imp 352 83
all 353
imp 354 83
imp 355 83
imp 351 356
imp 357 83
= 225 121
= 106 1
imp 37 83
imp 360 361
imp 362 83
imp 210 363
+ 5 17
= 365 1
imp 366 83
imp 334 367
imp 368 83
imp 102 369
imp 370 83
imp 364 371
imp 372 83
imp 373 83
imp 359 374
imp 375 83
imp 376 83
imp 358 377
imp 378 83
s 121
+ 380 1
= 381 106
imp 382 83
all 383
imp 384 83
+ 218 106
= 121 386
imp 385 387
= 107 121
imp 389 83
all 390
imp 391 83
+ 276 106
+ 393 17
= 121 394
imp 392 395
imp 396 83
imp 388 397
imp 398 83
imp 379 399
all 400
all 401
all 402
all 403
all 404
v n7
s 406
+ 407 1
v n6
= 408 409
imp 410 83
all 411
imp 412 83
* 311 311
+ 414 409
= 121 415
imp 413 416
+ 409 1
= 418 406
imp 419 83
all 420
imp 421 83
* 409 409
+ 423 409
+ 424 311
= 121 425
imp 422 426
imp 427 83
imp 417 428
imp 429 83
v n8
s 431
+ 432 1
= 433 406
imp 434 83
all 435
imp 436 83
+ 423 406
= 1 438
imp 437 439
+ 406 1
= 441 431
imp 442 83
all 443
imp 444 83
* 406 406
+ 446 406
+ 447 409
= 1 448
imp 445 449
imp 450 83
imp 440 451
imp 452 83
= 121 406
= 106 409
imp 455 83
imp 454 456
imp 457 83
imp 453 458
imp 332 459
s 409
+ 461 1
= 462 311
imp 463 83
all 464
imp 465 83
+ 325 311
= 1 467
imp 466 468
+ 311 1
= 470 409
imp 471 83
all 472
imp 473 83
+ 414 311
+ 475 121
= 1 476
imp 474 477
imp 478 83
imp 469 479
imp 480 83
v n9
s 482
+ 483 1
= 484 17
imp 485 83
all 486
imp 487 83
+ 224 431
= 1 489
imp 488 490
= 25 482
imp 492 83
all 493
imp 494 83
* 431 431
+ 496 431
+ 497 5
= 1 498
imp 495 499
imp 500 83
imp 491 501
imp 502 83
= 311 431
= 121 5
imp 505 83
imp 504 506
imp 507 83
imp 503 508
imp 481 509
all 510
= 1 415
imp 413 512
= 1 425
imp 422 514
imp 515 83
imp 513 516
imp 517 83
= 409 17
= 311 5
imp 520 83
imp 519 521
imp 522 83
imp 275 523
imp 518 524
all 525
all 526
= 433 121
imp 528 83
all 529
imp 530 83
+ 276 406
= 1 532
imp 531 533
= 122 431
imp 535 83
all 536
imp 537 83
+ 447 106
= 1 539
imp 538 540
imp 541 83
imp 534 542
imp 543 83
= 406 17
imp 545 335
imp 546 83
imp 275 547
imp 544 548
all 549
all 550
all 551
hyp
spec 343 106 553
spec 552 17 554
spec 527 409 555
spec 511 311 556
spec 460 121 557
= 277 409
imp 559 83
all 560
imp 561 83
= 462 282
imp 563 83
all 564
imp 565 83
imp 566 83
imp 562 567
imp 568 83
= 7 106
imp 570 83
all 571
imp 572 83
= 121 1
= 106 17
imp 575 83
imp 574 576
imp 577 83
imp 573 578
+ 17 106
= 580 1
imp 581 83
imp 333 582
imp 583 83
imp 115 584
imp 585 83
imp 579 586
imp 587 83
imp 588 83
imp 348 589
imp 590 83
imp 591 83
imp 569 592
imp 593 83
= 311 318
imp 317 595
= 311 327
imp 324 597
imp 598 83
imp 596 599
imp 600 83
imp 594 601
= 219 406
imp 603 83
all 604
imp 605 83
= 408 245
imp 607 83
all 608
imp 609 83
imp 610 83
imp 606 611
imp 612 83
= 225 409
= 311 1
imp 615 506
imp 616 83
imp 210 617
+ 5 121
= 619 1
imp 620 83
imp 520 621
imp 622 83
imp 102 623
imp 624 83
imp 618 625
imp 626 83
imp 627 83
imp 614 628
imp 629 83
imp 630 83
imp 613 631
imp 632 83
= 409 467
imp 466 634
= 409 476
imp 474 636
imp 637 83
imp 635 638
imp 639 83
imp 633 640
all 641
= 219 431
imp 643 83
all 644
imp 645 83
= 433 245
imp 647 83
all 648
imp 649 83
imp 650 83
imp 646 651
imp 652 83
= 225 406
= 409 1
imp 655 361
imp 656 83
imp 210 657
= 409 5
imp 659 367
imp 660 83
imp 102 661
imp 662 83
imp 658 663
imp 664 83
imp 665 83
imp 654 666
imp 667 83
imp 668 83
imp 653 669
imp 670 83
= 408 106
imp 672 83
all 673
imp 674 83
+ 218 409
= 406 676
imp 675 677
= 107 406
imp 679 83
all 680
imp 681 83
+ 424 17
= 406 683
imp 682 684
imp 685 83
imp 678 686
imp 687 83
imp 671 688
all 689
all 690
= 219 482
imp 692 83
all 693
imp 694 83
= 484 245
imp 696 83
all 697
imp 698 83
imp 699 83
imp 695 700
imp 701 83
= 225 431
imp 703 374
imp 704 83
imp 705 83
imp 702 706
imp 707 83
= 431 386
imp 385 709
= 431 394
imp 392 711
imp 712 83
imp 710 713
imp 714 83
imp 708 715
all 716
all 717
all 718
spec 404 121 553
spec 719 106 720
spec 691 17 721
spec 642 5 722
spec 602 1 723
mp 379 724 553
mp 399 558 725
mp 430 726 553
intro 727
intro 728
gen 729
gen 730
gen 731
gen 732
gen 733
gen 734
gen 735
intro 736
imp 210 83
= 381 121
imp 739 83
all 740
imp 741 83
spec 175 106 553
= 122 5
imp 744 83
all 745
imp 746 83
= 313 5
imp 748 83
all 749
imp 750 83
imp 747 751
imp 317 752
= 462 17
imp 754 83
all 755
imp 756 83
= 462 5
imp 758 83
all 759
imp 760 83
imp 102 761
imp 757 762
all 763
spec 119 230 553
spec 764 17 765
spec 753 106 766
mp 385 767 553
mp 392 768 553
mp 742 743 769
intro 770
dne 771
intro 772
mp 388 553 773
+ 218 5
= 775 1
+ 224 365
* 1 1
+ 1 106
+ 778 779
= 780 327
= 1 17
= 1 121
refl 106
law 784
subst 783 106 5 553 785
refl 5
law 787
subst 782 5 106 786 788
+ 121 106
+ 325 790
= 791 1
+ 106 276
+ 17 793
= 327 1
+ 793 17
+ 121 325
+ 797 106
= 798 1
+ 17 276
+ 106 800
+ 121 107
+ 106 122
= 802 803
+ 311 8
+ 5 470
= 805 806
all 807
spec 34 106 553
spec 808 17 809
spec 804 276 810
+ 276 17
+ 106 812
+ 325 106
+ 121 814
= 815 122
+ 325 1
+ 1 325
= 817 818
spec 15 276 553
spec 819 17 820
refl 813
law 822
subst 816 812 800 821 823
+ 797 1
+ 121 817
= 825 826
+ 311 5
+ 828 1
= 829 805
all 830
spec 23 106 553
spec 831 276 832
spec 827 17 833
subst 799 813 801 824 834
subst 799 801 794 811 835
= 327 779
spec 819 106 820
refl 394
law 839
subst 837 393 793 838 840
subst 795 796 794 836 841
subst 328 394 794 842 840
+ 276 580
+ 106 121
+ 325 845
= 846 1
+ 17 393
+ 106 326
= 849 107
refl 848
law 851
subst 850 393 793 838 852
+ 325 107
+ 106 817
= 854 855
+ 414 8
+ 414 1
+ 5 858
= 857 859
all 860
spec 34 276 553
spec 861 17 862
spec 856 106 863
subst 847 848 794 853 864
= 791 817
+ 106 17
+ 1 121
= 122 868
spec 15 106 553
spec 869 17 870
+ 276 867
refl 872
law 873
subst 866 867 580 871 874
subst 792 844 794 865 875
subst 792 794 394 843 876
subst 781 106 5 789 877
= 775 219
= 1 580
refl 365
law 881
subst 880 365 1 553 882
refl 225
law 884
subst 879 1 365 883 885
subst 776 777 394 878 886
= 1 775
subst 888 225 121 553 885
subst 615 225 394 887 889
intro 890
mp 396 774 891
intro 892
intro 893
+ 867 1
+ 17 17
= 895 896
imp 897 83
all 898
imp 899 83
+ 121 5
+ 901 1
= 902 129
imp 903 83
all 904
imp 905 83
imp 906 126
= 829 18
imp 908 83
all 909
imp 910 83
= 470 17
imp 912 83
all 913
imp 914 83
imp 911 915
all 916
spec 160 17 553
spec 917 5 918
spec 907 5 919
= 8 896
imp 921 83
all 922
imp 923 83
= 895 5
imp 925 83
all 926
imp 927 83
+ 790 1
= 929 17
imp 930 83
all 931
imp 932 83
= 929 5
imp 934 83
all 935
imp 936 83
imp 102 937
imp 933 938
+ 5 5
+ 311 121
+ 941 1
= 942 17
imp 943 83
all 944
imp 945 83
= 942 5
imp 947 83
all 948
imp 949 83
imp 102 950
imp 946 951
all 952
spec 119 18 553
spec 953 1 954
spec 939 940 955
= 18 1
= 867 1
imp 958 937
spec 104 18 553
spec 959 1 960
= 107 779
spec 15 17 553
spec 962 5 963
subst 958 365 1 553 964
mp 957 961 965
mp 928 956 966
+ 896 1
= 968 896
imp 969 83
all 970
imp 971 83
+ 106 106
= 25 973
imp 974 83
all 975
imp 976 83
+ 973 1
= 978 5
imp 979 83
all 980
imp 981 83
imp 982 102
imp 977 983
spec 119 1 553
spec 118 940 985
spec 984 940 986
+ 5 218
+ 988 1
+ 896 218
= 989 990
imp 991 83
all 992
imp 993 83
+ 973 5
= 19 995
imp 996 83
all 997
imp 998 83
imp 999 977
spec 160 1 553
spec 159 940 1001
spec 1000 224 1002
= 470 990
imp 1004 83
all 1005
imp 1006 83
= 989 311
imp 1008 83
all 1009
imp 1010 83
+ 800 1
= 1012 409
imp 1013 83
all 1014
imp 1015 83
= 418 5
imp 1017 83
all 1018
imp 1019 83
= 1012 5
imp 1021 83
all 1022
imp 1023 83
imp 1020 1024
imp 1016 1025
+ 940 224
+ 106 325
+ 1028 1
= 1029 17
imp 1030 83
all 1031
imp 1032 83
= 1029 5
imp 1034 83
all 1035
imp 1036 83
imp 102 1037
imp 1033 1038
all 1039
+ 1 224
spec 119 1041 553
spec 1040 121 1042
spec 1026 1027 1043
= 1041 121
= 988 1
imp 1046 1024
spec 104 1041 553
spec 1047 121 1048
+ 1 218
= 219 1050
spec 15 224 553
spec 1051 1 1052
subst 888 225 1041 1053 885
subst 1046 225 121 553 1054
mp 1045 1049 1055
mp 1011 1044 1056
+ 990 1
= 1058 990
imp 1059 83
all 1060
imp 1061 83
+ 973 276
= 418 1063
imp 1064 83
all 1065
imp 1066 83
+ 1063 1
= 1068 5
imp 1069 83
all 1070
imp 1071 83
imp 1072 1020
imp 1067 1073
= 441 17
imp 1075 83
all 1076
imp 1077 83
= 441 5
imp 1079 83
all 1080
imp 1081 83
imp 102 1082
imp 1078 1083
all 1084
spec 119 121 553
spec 1085 1027 1086
spec 1074 1027 1087
s 990
= 313 1089
imp 1090 83
all 1091
imp 1092 83
= 462 6
imp 1094 83
all 1095
imp 1096 83
imp 1097 1020
spec 346 121 553
spec 1098 1027 1099
= 313 312
imp 1101 83
all 1102
imp 1103 83
= 462 461
imp 1105 83
all 1106
imp 1107 83
imp 761 761
imp 1108 1109
s 1027
= 408 17
imp 1112 83
all 1113
imp 1114 83
= 408 5
imp 1116 83
all 1117
imp 1118 83
imp 102 1119
imp 1115 1120
all 1121
spec 119 380 553
spec 1122 380 1123
spec 1110 1111 1124
= 380 380
= 312 1
imp 1127 761
spec 104 380 553
spec 1128 380 1129
refl 380
law 1131
mp 1126 1130 1132
mp 1104 1125 1133
+ 245 1
= 1135 1089
imp 1136 83
all 1137
imp 1138 83
+ 282 1
= 1140 5
imp 1141 83
all 1142
imp 1143 83
imp 1144 761
imp 566 1145
spec 1122 232 1123
spec 1146 1111 1147
mp 355 553 553
intro 1149
intro 1150
mp 357 553 1151
intro 1152
dne 1153
mp 355 1148 1154
= 232 1111
= 245 1
imp 1157 1144
spec 104 232 553
spec 1158 1111 1159
+ 5 224
+ 5 1161
+ 51 1162
= 1 1089
= 1089 1
+ 1162 51
+ 17 218
+ 17 1167
+ 1168 51
= 1169 1
+ 51 1161
+ 5 1171
+ 51 1
+ 17 1173
+ 51 25
= 1174 1175
+ 106 8
+ 5 107
= 1177 1178
all 1179
spec 34 5 553
spec 1180 51 1181
spec 1176 1161 1182
+ 1161 51
+ 5 1184
+ 1167 51
+ 17 1186
= 1187 25
= 1186 1
+ 51 224
+ 5 1190
spec 1176 224 1182
+ 224 51
+ 5 1193
+ 218 51
+ 17 1195
= 1196 25
spec 1051 51 1052
refl 1194
law 1199
subst 1197 1193 1190 1198 1200
+ 1167 1
+ 17 219
= 1202 1203
= 153 1177
all 1205
spec 23 5 553
spec 1206 224 1207
spec 1204 51 1208
subst 1189 1194 1191 1201 1209
subst 1189 1191 1171 1192 1210
refl 1185
law 1212
subst 1188 1184 1171 1211 1213
+ 1168 1
+ 17 1202
= 1215 1216
spec 1206 1161 1207
spec 1217 51 1218
subst 1170 1185 1172 1214 1219
subst 1170 1172 1163 1183 1220
s 1162
= 1 1169
+ 1162 0
s 1224
+ 1168 0
s 1226
= 1227 179
add0 1162
law 1229
refl 1225
law 1231
subst 1228 1224 1162 1230 1232
addS 1162 0
law 1234
subst 1170 1225 1222 1233 1235
refl 1166
law 1237
subst 1223 1166 1222 1236 1238
= 1089 179
+ 17 25
= 968 1241
spec 1206 5 1207
spec 1242 224 1243
refl 1111
law 1245
subst 1240 1027 1162 1244 1246
subst 1165 1222 1166 1239 1247
subst 1165 1166 1163 1221 1248
subst 1164 1111 1163 1249 1246
+ 51 5
* 1251 1251
+ 51 17
* 1253 1253
= 1254 1
+ 1251 1161
+ 1253 1
= 1257 1175
+ 1251 1
+ 51 8
= 1259 1260
all 1261
spec 23 51 553
spec 1262 5 1263
spec 1258 1161 1264
* 51 1251
* 5 1251
+ 1266 1267
* 51 1253
* 17 1253
+ 1269 1270
= 1271 1
+ 1251 1267
+ 1253 1270
= 1274 1257
= 1270 1
* 5 51
+ 1277 224
* 17 51
+ 1279 218
= 1280 1050
spec 53 5 553
refl 1278
law 1283
subst 1281 1277 5 1282 1284
* 17 1173
+ 1279 70
= 1286 1287
* 106 8
* 106 1
+ 142 1290
= 1289 1291
all 1292
spec 74 5 553
spec 1293 51 1294
spec 1288 5 1295
subst 1276 1278 1161 1285 1296
refl 1273
law 1298
subst 1275 1267 1161 1297 1299
+ 1 1270
= 1271 1301
= 1269 1
* 51 51
* 51 5
+ 1304 1305
* 51 17
+ 1304 1307
= 1308 1
+ 51 1305
+ 51 1307
= 1311 1173
spec 56 5 553
refl 1310
law 1314
subst 1312 1305 5 1313 1315
+ 1 1307
= 1308 1317
spec 56 51 553
refl 1306
law 1320
subst 1318 1304 51 1319 1321
subst 1309 1310 1251 1316 1322
* 51 1173
+ 1304 55
= 1324 1325
* 51 8
+ 1305 55
= 1327 1328
all 1329
spec 74 51 553
spec 1330 51 1331
spec 1326 5 1332
subst 1303 1306 1251 1323 1333
refl 1268
law 1335
subst 1302 1266 1251 1334 1336
subst 1272 1273 1256 1300 1337
* 1253 1
+ 55 70
= 1339 1340
* 1251 1
+ 55 59
= 1342 1343
all 1344
spec 80 51 553
spec 1345 5 1346
spec 1341 1251 1347
subst 1255 1268 1256 1338 1348
subst 1255 1256 1163 1265 1349
* 1251 6
* 1253 162
= 1352 1339
= 162 1
+ 5 51
= 25 42
spec 15 5 553
spec 1356 51 1357
+ 17 51
= 1 1359
= 1359 1
+ 5 0
s 1362
+ 17 0
s 1364
= 1365 179
add0 5
law 1367
refl 1363
law 1369
subst 1366 1362 5 1368 1370
addS 5 0
law 1372
subst 1361 1363 6 1371 1373
refl 1355
law 1375
subst 1360 1355 6 1374 1376
subst 1354 1355 1251 1358 1377
refl 1351
law 1379
subst 1353 6 1251 1378 1380
* 1 162
= 245 1382
refl 232
law 1384
subst 1383 6 1251 1378 1385
subst 1157 1351 1252 1381 1386
subst 1157 1252 1163 1350 1387
subst 1157 1163 1111 1250 1388
mp 1156 1160 1389
mp 1139 1155 1390
mp 1093 1134 1391
mp 1093 1100 1392
mp 1007 1088 1393
= 1027 1027
= 990 1
imp 1396 1072
spec 104 1027 553
spec 1397 1027 1398
refl 1027
law 1400
mp 1395 1399 1401
mp 1062 1394 1402
mp 1007 1057 1403
mp 994 1003 1404
mp 924 987 1405
= 940 940
= 896 1
imp 1408 982
spec 104 940 553
spec 1409 940 1410
refl 940
law 1412
mp 1407 1411 1413
mp 972 1406 1414
mp 924 967 1415
mp 900 920 1416
subst 747 5 106 786 1417
mp 392 894 1418
intro 1419
mp 366 553 553
intro 1421
intro 1422
mp 368 553 1423
intro 1424
dne 1425
mp 366 1420 1426
intro 1427
mp 334 553 553
intro 1429
intro 1430
mp 368 553 1431
intro 1432
dne 1433
mp 334 1428 1434
intro 1435
mp 102 553 553
mp 369 1436 1437
intro 1438
spec 216 1 553
spec 215 5 1440
mp 738 1441 553
mp 102 1439 1442
mp 399 553 1443
intro 1444
+ 778 5
= 1446 318
= 1 106
refl 17
law 1449
subst 1448 17 5 553 1450
subst 782 5 17 1451 788
= 277 318
= 1 5
subst 783 106 1 553 785
refl 1
law 1456
subst 1454 1 106 1455 1457
refl 386
law 1459
subst 1453 106 1 1458 1460
subst 1447 17 5 1452 1461
subst 615 225 386 1462 889
intro 1463
mp 388 553 1464
mp 396 1465 773
intro 1466
intro 1467
subst 573 1 106 1455 553
subst 751 5 17 1451 1469
mp 385 1468 1470
intro 1471
mp 37 553 553
intro 1473
intro 1474
mp 362 553 1475
intro 1476
dne 1477
mp 37 1472 1478
intro 1479
mp 360 553 553
intro 1481
intro 1482
mp 362 553 1483
intro 1484
dne 1485
mp 360 1480 1486
intro 1487
mp 210 553 553
mp 363 1488 1489
mp 399 553 1490
intro 1491
mp 738 1445 1492
intro 1493
dne 1494
intro 1495
mp 370 553 553
intro 1497
intro 1498
mp 372 553 1499
intro 1500
dne 1501
mp 370 1496 1502
intro 1503
mp 364 553 553
intro 1505
intro 1506
mp 372 553 1507
intro 1508
dne 1509
mp 364 1504 1510
intro 1511
mp 373 553 553
intro 1513
intro 1514
mp 375 553 1515
intro 1516
dne 1517
mp 373 1512 1518
intro 1519
mp 359 553 553
intro 1521
intro 1522
mp 375 553 1523
intro 1524
dne 1525
mp 359 1520 1526
intro 1527
mp 376 553 553
intro 1529
intro 1530
mp 378 553 1531
intro 1532
dne 1533
mp 376 1528 1534
intro 1535
mp 358 553 553
intro 1537
intro 1538
mp 378 553 1539
intro 1540
dne 1541
mp 358 1536 1542
intro 1543
mp 379 1544 553
intro 1545
gen 1546
gen 1547
gen 1548
gen 1549
gen 1550
mp 405 737 1551
intro 1552
+ 1359 1
= 1554 1355
imp 1555 83
all 1556
imp 1557 83
= 902 18
imp 1559 83
all 1560
imp 1561 83
= 122 17
imp 1563 83
all 1564
imp 1565 83
imp 1562 1566
all 1567
spec 160 5 553
spec 1568 1 1569
spec 158 51 1570
= 163 1355
imp 1572 83
all 1573
imp 1574 83
= 1554 162
imp 1576 83
all 1577
imp 1578 83
+ 106 51
+ 1580 1
= 1581 230
imp 1582 83
all 1583
imp 1584 83
= 231 5
imp 1586 83
all 1587
imp 1588 83
= 1581 5
imp 1590 83
all 1591
imp 1592 83
imp 1589 1593
imp 1585 1594
+ 1 51
+ 121 51
+ 1597 1
= 1598 17
imp 1599 83
all 1600
imp 1601 83
= 1598 5
imp 1603 83
all 1604
imp 1605 83
imp 102 1606
imp 1602 1607
all 1608
spec 119 1355 553
spec 1609 6 1610
spec 1595 1596 1611
= 1355 6
imp 1361 1593
spec 104 1355 553
spec 1614 6 1615
= 1 162
refl 6
law 1618
subst 1617 6 1251 1378 1619
subst 1361 1251 6 1620 1358
mp 1613 1616 1621
mp 1579 1612 1622
= 7 1355
imp 1624 83
all 1625
imp 1626 83
= 231 162
imp 1628 83
all 1629
imp 1630 83
imp 198 1589
imp 1631 1632
= 381 17
imp 1634 83
all 1635
imp 1636 83
= 381 5
imp 1638 83
all 1639
imp 1640 83
imp 102 1641
imp 1637 1642
all 1643
spec 119 6 553
spec 1644 179 1645
spec 1633 1596 1646
mp 167 1647 553
= 179 1596
= 6 1
imp 1650 198
spec 104 179 553
spec 1651 1596 1652
= 1 1355
spec 15 1 553
spec 14 51 1655
refl 1596
law 1657
subst 1654 1596 1173 1656 1658
= 1355 1
+ 1 0
s 1661
= 1363 179
add0 1
law 1664
refl 1662
law 1666
subst 1663 1661 1 1665 1667
addS 1 0
law 1669
subst 1660 1662 179 1668 1670
subst 1654 1596 179 1671 1658
subst 1650 1596 1173 1656 1672
subst 1650 1173 1596 1659 1673
mp 1649 1653 1674
mp 1627 1648 1675
mp 1575 1623 1676
mp 1558 1571 1677
intro 1678
gen 1679
gen 1680
mp 347 1553 1681
intro 1682
imp 317 83
imp 261 83
mp 333 553 553
+ 326 5
= 327 1687
= 868 42
imp 1689 333
+ 1 311
= 1691 13
imp 1692 520
all 1693
spec 46 106 553
spec 1694 5 1695
spec 1690 326 1696
= 476 1
+ 778 1
+ 1699 17
+ 475 17
= 1700 1701
= 1 311
refl 121
law 1704
subst 1703 121 17 553 1705
subst 1448 17 121 1706 1450
refl 1687
law 1708
subst 1702 121 17 1707 1709
mp 272 553 553
intro 1711
intro 1712
mp 274 553 1713
intro 1714
dne 1715
mp 268 1716 553
subst 98 270 1687 1710 1717
mp 329 553 553
intro 1719
intro 1720
mp 331 553 1721
intro 1722
dne 1723
mp 324 1724 553
subst 1454 1 327 1725 1457
subst 1698 1 1687 1718 1726
mp 1688 1697 1727
mp 334 1686 1728
intro 1729
intro 1730
= 858 5
imp 1732 83
all 1733
imp 1734 83
* 312 312
= 7 1736
imp 1737 83
all 1738
imp 1739 83
imp 1740 83
imp 1735 1741
imp 1742 83
+ 423 1
= 1744 17
imp 1745 83
all 1746
imp 1747 83
* 461 461
= 163 1749
imp 1750 83
all 1751
imp 1752 83
imp 1753 83
imp 1748 1754
imp 1755 83
= 225 17
imp 1757 83
all 1758
imp 1759 83
= 163 232
imp 1761 83
all 1762
imp 1763 83
imp 1764 83
imp 1760 1765
imp 1766 83
imp 1767 615
imp 1756 1768
spec 256 1 553
spec 255 121 1770
spec 1769 17 1771
= 1744 5
imp 1773 83
all 1774
imp 1775 83
= 7 1749
imp 1777 83
all 1778
imp 1779 83
imp 1780 83
imp 1776 1781
imp 1782 83
imp 474 1783
imp 481 1784
+ 224 409
= 1 1786
imp 1115 1787
= 25 406
imp 1789 83
all 1790
imp 1791 83
+ 424 5
= 1 1793
imp 1792 1794
imp 1795 83
imp 1788 1796
imp 1797 83
+ 446 1
= 1799 5
imp 1800 83
all 1801
imp 1802 83
* 407 407
= 7 1804
imp 1805 83
all 1806
imp 1807 83
imp 1808 83
imp 1803 1809
imp 1810 83
imp 1792 1811
imp 1798 1812
all 1813
spec 293 121 553
spec 1814 106 1815
spec 1785 1 1816
mp 332 1817 553
mp 324 1818 553
mp 1743 1772 1819
= 1 386
imp 385 1821
= 1 394
imp 392 1823
imp 1824 83
imp 1822 1825
imp 1826 83
= 817 5
imp 1828 83
all 1829
imp 1830 83
* 380 380
= 7 1832
imp 1833 83
all 1834
imp 1835 83
imp 1836 83
imp 1831 1837
imp 1838 83
imp 392 1839
imp 1827 1840
= 313 17
imp 1842 83
all 1843
imp 1844 83
+ 224 121
= 1 1846
imp 1845 1847
= 25 311
imp 1849 83
all 1850
imp 1851 83
= 1 1687
imp 1852 1853
imp 1854 83
imp 1848 1855
imp 1856 83
imp 1852 1743
imp 1857 1858
all 1859
spec 293 17 553
spec 1860 5 1861
spec 1841 1 1862
mp 275 1863 553
mp 268 1864 553
mp 289 1820 1865
mp 333 1731 1866
intro 1867
imp 1641 83
= 8 121
imp 1870 83
all 1871
imp 1872 83
imp 1869 1873
spec 216 17 553
spec 1874 5 1875
mp 1685 1876 553
mp 268 1868 1877
mp 337 553 1878
intro 1879
= 17 790
= 231 106
imp 1882 83
all 1883
imp 1884 83
spec 175 17 553
imp 115 1641
imp 385 1887
imp 102 751
imp 1845 1889
all 1890
spec 119 162 553
spec 1891 5 1892
spec 1888 17 1893
mp 261 1894 553
subst 1448 17 790 553 1450
= 790 790
= 470 941
imp 1898 83
spec 1899 106 553
refl 790
law 1901
mp 1897 1900 1902
intro 1903
subst 1020 790 17 1896 1904
subst 1873 121 5 553 1905
mp 268 1895 1906
mp 1885 1886 1907
intro 1908
dne 1909
intro 1910
+ 325 17
= 1912 791
+ 1 941
= 779 1914
= 106 941
imp 1915 1916
= 868 13
imp 1918 505
all 1919
spec 46 17 553
spec 1920 790 1921
spec 1917 325 1922
+ 414 106
= 1924 1
= 386 1
+ 106 797
+ 414 941
= 1 1928
= 1928 1
+ 121 311
+ 414 1931
= 1932 1
+ 121 475
= 1934 122
+ 1 414
= 858 1936
spec 15 325 553
spec 1937 121 1938
refl 849
law 1940
subst 1935 326 797 1939 1941
+ 414 122
+ 121 858
= 1943 1944
+ 423 8
+ 5 1744
= 1946 1947
all 1948
spec 34 325 553
spec 1949 106 1950
spec 1945 121 1951
subst 1933 849 1927 1942 1952
= 1928 858
= 470 1691
spec 15 121 553
spec 1955 106 1956
refl 791
law 1958
subst 1954 790 845 1957 1959
subst 1930 846 1927 1953 1960
subst 1929 791 1927 1961 1959
+ 311 414
+ 1963 121
= 1964 1
+ 121 1028
+ 311 122
+ 121 470
= 1967 1968
+ 409 8
+ 5 418
= 1970 1971
all 1972
spec 34 121 553
spec 1973 106 1974
spec 1969 325 1975
+ 414 121
+ 311 1977
= 1978 470
spec 1937 106 1938
refl 815
law 1981
subst 1979 814 1028 1980 1982
+ 1963 1
+ 311 858
= 1984 1985
+ 409 5
+ 1987 1
= 1988 1970
all 1989
spec 23 121 553
spec 1990 325 1991
spec 1986 106 1992
subst 1965 815 1966 1983 1993
subst 1965 1966 1927 1976 1994
= 476 868
refl 327
law 1997
subst 1996 326 797 1939 1998
subst 1698 798 1927 1995 1999
subst 1698 1927 791 1962 2000
subst 98 327 791 2001 1725
mp 264 553 553
intro 2003
intro 2004
mp 274 553 2005
intro 2006
dne 2007
mp 261 2008 553
subst 1454 1 262 2009 1457
subst 1926 1 791 2002 2010
+ 778 106
= 2012 386
subst 1703 121 5 553 1705
refl 262
law 2015
subst 2013 5 121 2014 2016
subst 1925 262 791 2011 2017
mp 1913 1923 2018
mp 1881 1911 2019
intro 2020
spec 1769 5 1771
mp 1743 2022 1819
imp 385 289
imp 1827 2024
imp 1845 305
imp 1857 2026
all 2027
spec 309 17 553
spec 2028 5 2029
spec 2025 1 2030
mp 275 2031 553
mp 261 2032 553
mp 305 2023 2033
mp 505 2021 2034
mp 337 553 2035
intro 2036
mp 1685 1880 2037
intro 2038
dne 2039
intro 2040
imp 761 83
= 8 409
imp 2043 83
all 2044
imp 2045 83
imp 2042 2046
spec 216 121 553
spec 2047 106 2048
mp 1684 2049 553
mp 324 2041 2050
mp 337 553 2051
intro 2052
= 121 129
= 313 311
imp 2055 83
all 2056
imp 2057 83
spec 175 121 553
= 470 5
imp 2060 83
all 2061
imp 2062 83
imp 2063 761
imp 466 2064
spec 1122 106 1123
spec 2065 121 2066
mp 317 2067 553
subst 1703 121 129 553 1705
= 129 129
= 122 127
imp 2071 83
spec 2072 5 553
refl 129
law 2074
mp 2070 2073 2075
intro 2076
subst 2063 129 121 2069 2077
mp 324 2068 2078
mp 2058 2059 2079
intro 2080
dne 2081
intro 2082
+ 276 129
= 318 2084
+ 1 127
= 1691 2086
= 311 127
imp 2087 2088
+ 1 409
= 2090 13
imp 2091 659
all 2092
spec 46 121 553
spec 2093 129 2094
spec 2089 276 2095
= 467 1
+ 325 127
= 1700 2098
subst 783 106 17 553 785
subst 1448 17 106 2100 1450
+ 326 17
= 2102 1
+ 5 793
= 1 2098
= 2098 1
+ 5 106
+ 276 2107
+ 17 121
+ 325 2109
= 2110 1
+ 5 393
+ 17 326
= 2113 25
refl 2112
law 2115
subst 2114 393 793 838 2116
+ 325 25
+ 17 817
= 2118 2119
spec 861 5 862
spec 2120 106 2121
subst 2111 2112 2104 2117 2122
= 2098 817
spec 869 5 870
refl 2084
law 2126
subst 2124 129 2107 2125 2127
subst 2106 2108 2104 2123 2128
subst 2105 2084 2104 2129 2127
+ 793 5
+ 797 17
= 2132 1
+ 5 276
+ 106 2134
+ 121 25
+ 17 122
= 2136 2137
spec 808 5 809
spec 2138 276 2139
+ 276 5
+ 106 2141
+ 121 1912
= 2143 122
spec 819 5 820
refl 2142
law 2146
subst 2144 2141 2134 2145 2147
spec 827 5 833
subst 2133 2142 2135 2148 2149
subst 2133 2135 2104 2140 2150
= 2102 42
+ 393 5
refl 2153
law 2154
subst 2152 393 793 838 2155
subst 2103 2131 2104 2151 2156
subst 2103 2104 2084 2130 2157
subst 2099 106 17 2101 2158
subst 98 270 2084 2159 1717
mp 320 553 553
intro 2161
intro 2162
mp 331 553 2163
intro 2164
dne 2165
mp 317 2166 553
subst 1454 1 318 2167 1457
subst 2097 1 2084 2160 2168
mp 2085 2096 2169
mp 2054 2083 2170
intro 2171
= 858 17
imp 2173 83
all 2174
imp 2175 83
= 163 1736
imp 2177 83
all 2178
imp 2179 83
imp 2180 83
imp 2176 2181
imp 2182 83
imp 1767 574
imp 2183 2184
spec 255 106 1770
spec 2185 17 2186
imp 466 1743
imp 481 2188
imp 1115 305
imp 1798 2190
all 2191
spec 309 121 553
spec 2192 106 2193
spec 2189 1 2194
mp 332 2195 553
mp 317 2196 553
mp 1839 2187 2197
mp 289 2198 1865
mp 575 2172 2199
intro 2200
mp 268 2201 1877
mp 337 553 2202
intro 2203
= 318 812
= 1691 779
= 311 106
imp 2206 2207
spec 2093 17 2094
spec 2208 276 2209
= 2012 814
refl 812
law 2212
subst 2211 106 5 789 2213
subst 98 262 812 2214 2009
subst 2097 1 812 2215 2168
mp 2205 2210 2216
mp 333 553 2217
mp 334 2218 553
intro 2219
intro 2220
spec 2185 5 2186
mp 1839 2222 2197
mp 305 2223 2033
mp 334 2221 2224
mp 337 553 2225
intro 2226
mp 1685 2204 2227
intro 2228
dne 2229
mp 337 553 2230
intro 2231
mp 1684 2053 2232
intro 2233
dne 2234
intro 2235
intro 2236
gen 2237
gen 2238
gen 2239
gen 2240
gen 2241
mp 344 1683 2242
intro 2243
= 262 262
= 219 386
imp 2246 83
spec 2247 17 553
mp 2245 2248 2016
intro 2249
subst 281 262 1 2010 2250
mp 298 553 2251
+ 218 896
s 2253
+ 2254 1
= 2255 245
imp 2256 83
all 2257
imp 2258 83
s 386
+ 2260 1
= 2261 2254
imp 2262 83
all 2263
imp 2264 83
s 318
+ 2266 1
+ 276 973
s 2268
= 2267 2269
imp 2270 83
all 2271
imp 2272 83
+ 2269 1
= 2274 5
imp 2275 83
all 2276
imp 2277 83
= 2267 5
imp 2279 83
all 2280
imp 2281 83
imp 2278 2282
imp 2273 2283
s 467
+ 2285 1
= 2286 17
imp 2287 83
all 2288
imp 2289 83
= 2286 5
imp 2291 83
all 2292
imp 2293 83
imp 102 2294
imp 2290 2295
all 2296
+ 224 940
s 2298
s 262
spec 119 2300 553
spec 2297 2299 2301
spec 2284 232 2302
+ 386 1
= 2304 2253
imp 2305 83
all 2306
imp 2307 83
+ 318 1
= 2309 5
imp 2310 83
all 2311
imp 2312 83
= 2267 6
imp 2314 83
all 2315
imp 2316 83
imp 2313 2317
spec 169 262 553
spec 2318 2298 2319
= 107 896
imp 2321 83
all 2322
imp 2323 83
= 219 218
imp 2325 83
all 2326
imp 2327 83
= 277 276
imp 2329 83
all 2330
imp 2331 83
= 2309 2141
imp 2333 83
all 2334
imp 2335 83
imp 747 2336
imp 2332 2337
= 817 325
imp 2339 83
all 2340
imp 2341 83
+ 1912 1
+ 325 5
= 2343 2344
imp 2345 83
all 2346
imp 2347 83
imp 102 2348
imp 2342 2349
all 2350
= 858 106
imp 2352 83
all 2353
imp 2354 83
+ 414 17
+ 2356 1
= 2357 129
imp 2358 83
all 2359
imp 2360 83
imp 102 2361
imp 2355 2362
all 2363
all 2364
spec 138 224 553
spec 2365 224 2366
spec 2351 17 2367
spec 2338 940 2368
spec 86 224 553
mp 2328 2369 2370
= 25 896
imp 2372 83
all 2373
imp 2374 83
imp 115 747
imp 126 2376
imp 102 2063
imp 915 2378
all 2379
spec 119 17 553
spec 2380 5 2381
spec 2377 940 2382
= 107 230
imp 2384 83
all 2385
imp 2386 83
= 122 380
imp 2388 83
all 2389
imp 2390 83
imp 1641 747
imp 2391 2392
spec 2380 162 2381
spec 2393 5 2394
spec 96 17 553
mp 2387 2395 2396
mp 261 2397 553
mp 111 2383 2398
spec 2373 5 553
mp 1407 2400 1413
intro 2401
mp 2375 2399 2402
mp 2324 2371 2403
mp 2308 2320 2404
mp 2265 2303 2405
= 1135 245
imp 2407 83
all 2408
imp 2409 83
= 2274 282
imp 2411 83
all 2412
imp 2413 83
imp 1144 2278
imp 2414 2415
+ 121 121
+ 325 2417
s 2418
+ 2419 1
= 2420 17
imp 2421 83
all 2422
imp 2423 83
= 2420 5
imp 2425 83
all 2426
imp 2427 83
imp 102 2428
imp 2424 2429
all 2430
spec 119 2299 553
spec 2431 232 2432
spec 2416 232 2433
= 2299 232
= 2254 1
imp 2436 2278
spec 104 2299 553
spec 2437 232 2438
= 1 245
subst 2440 232 1163 1388 1385
= 2254 179
= 2253 1
+ 224 5
+ 5 2444
+ 17 269
= 2446 25
spec 1051 5 1052
refl 2445
law 2449
subst 2447 2444 1161 2448 2450
+ 218 25
= 2452 1203
+ 276 8
+ 5 277
= 2454 2455
all 2456
spec 34 224 553
spec 2457 5 2458
spec 2453 5 2459
subst 2443 2445 1162 2451 2460
refl 2299
law 2462
subst 2442 2298 1162 2461 2463
subst 2436 1222 1166 1239 2464
subst 2436 1166 1163 1221 2465
subst 2436 1163 232 2441 2466
mp 2435 2439 2467
mp 2259 2434 2468
= 1140 282
imp 2470 83
all 2471
imp 2472 83
imp 1144 1144
imp 2473 2474
+ 1832 1
= 2476 17
imp 2477 83
all 2478
imp 2479 83
= 2476 5
imp 2481 83
all 2482
imp 2483 83
imp 102 2484
imp 2480 2485
all 2486
spec 119 232 553
spec 2487 232 2488
spec 2475 232 2489
spec 86 232 553
mp 2410 2490 2491
= 232 232
spec 1158 232 1159
mp 2493 2494 1385
mp 2410 2492 2495
mp 2410 2469 2496
mp 2259 2406 2497
subst 286 262 1 2010 2498
mp 302 2252 2499
intro 2500
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
mp 310 2244 2506
intro 2507
subst 1454 1 270 1717 1457
+ 393 1
= 2510 394
imp 2511 83
all 2512
imp 2513 83
= 277 393
imp 2515 83
all 2516
imp 2517 83
= 817 326
imp 2519 83
all 2520
imp 2521 83
+ 326 1
= 2523 5
imp 2524 83
all 2525
imp 2526 83
imp 2527 1831
imp 2522 2528
imp 102 1735
imp 2176 2530
all 2531
spec 119 218 553
spec 2532 269 2533
spec 2529 270 2534
= 269 269
spec 2516 17 553
refl 269
law 2538
mp 2536 2537 2539
intro 2540
mp 2518 2535 2541
= 270 270
spec 2512 5 553
refl 270
law 2545
mp 2543 2544 2546
intro 2547
mp 2514 2542 2548
subst 1831 270 1 2509 2549
mp 281 553 2550
s 394
+ 2552 1
= 2553 2269
imp 2554 83
all 2555
imp 2556 83
s 327
+ 2558 1
= 2559 2419
imp 2560 83
all 2561
imp 2562 83
= 2559 5
imp 2564 83
all 2565
imp 2566 83
imp 2428 2567
imp 2563 2568
s 476
+ 2570 1
= 2571 17
imp 2572 83
all 2573
imp 2574 83
= 2571 5
imp 2576 83
all 2577
imp 2578 83
imp 102 2579
imp 2575 2580
all 2581
s 270
spec 119 2583 553
spec 2582 2254 2584
spec 2569 245 2585
+ 394 1
= 2587 2268
imp 2588 83
all 2589
imp 2590 83
+ 327 1
= 2592 5
imp 2593 83
all 2594
imp 2595 83
= 2559 6
imp 2597 83
all 2598
imp 2599 83
imp 2596 2600
spec 169 270 553
spec 2601 2253 2602
= 2587 394
imp 2604 83
all 2605
imp 2606 83
= 2592 327
imp 2608 83
all 2609
imp 2610 83
imp 2596 2596
imp 2611 2612
+ 476 1
= 2614 17
imp 2615 83
all 2616
imp 2617 83
= 2614 5
imp 2619 83
all 2620
imp 2621 83
imp 102 2622
imp 2618 2623
all 2624
spec 119 270 553
spec 2625 270 2626
spec 2613 2253 2627
= 394 1
imp 2629 2596
spec 104 270 553
spec 2630 270 2631
mp 2543 2632 2546
mp 2607 2628 2633
+ 393 106
+ 2635 1
= 2636 2268
imp 2637 83
all 2638
imp 2639 83
= 2587 2635
imp 2641 83
all 2642
imp 2643 83
+ 326 121
= 2592 2645
imp 2646 83
all 2647
imp 2648 83
+ 2645 1
= 2650 5
imp 2651 83
all 2652
imp 2653 83
imp 2654 2596
imp 2649 2655
+ 269 17
spec 2625 2657 2626
spec 2656 2253 2658
= 2510 393
imp 2660 83
all 2661
imp 2662 83
= 2523 326
imp 2664 83
all 2665
imp 2666 83
= 2592 1687
imp 2668 83
all 2669
imp 2670 83
imp 115 2671
imp 2667 2672
+ 475 1
= 2674 475
imp 2675 83
all 2676
imp 2677 83
+ 1701 1
+ 475 5
= 2679 2680
imp 2681 83
all 2682
imp 2683 83
imp 102 2684
imp 2678 2685
all 2686
+ 424 1
= 2688 106
imp 2689 83
all 2690
imp 2691 83
+ 683 1
= 2693 129
imp 2694 83
all 2695
imp 2696 83
imp 102 2697
imp 2692 2698
all 2699
all 2700
spec 138 269 553
spec 2701 269 2702
spec 2687 5 2703
spec 2673 17 2704
spec 86 269 553
mp 2663 2705 2706
mp 268 2707 553
mp 2644 2659 2708
= 2657 2253
= 2635 1
imp 2711 2654
spec 104 2657 553
spec 2712 2253 2713
= 1 2268
= 2268 1
+ 106 393
= 2717 107
+ 1 276
= 277 2719
spec 15 218 553
spec 2720 17 2721
refl 2446
law 2723
subst 2718 269 1167 2722 2724
+ 276 107
+ 106 277
= 2726 2727
+ 325 8
+ 5 817
= 2729 2730
all 2731
spec 34 218 553
spec 2732 17 2733
spec 2728 17 2734
subst 2716 2446 1168 2725 2735
refl 2253
law 2737
subst 2715 2253 1168 2736 2738
+ 1167 17
+ 793 106
= 2741 1
+ 793 1
= 2743 2727
+ 121 8
= 902 2745
all 2746
spec 23 17 553
spec 2747 218 2748
spec 2744 17 2749
subst 2742 2446 1168 2725 2750
= 2635 779
refl 2657
law 2753
subst 2752 269 1167 2722 2754
subst 2711 2740 1168 2751 2755
subst 2711 1168 2253 2739 2756
mp 2710 2714 2757
mp 2640 2709 2758
mp 2591 2634 2759
mp 2591 2603 2760
mp 2557 2586 2761
= 2420 1832
imp 2763 83
all 2764
imp 2765 83
imp 2484 2428
imp 2766 2767
+ 311 311
+ 414 2769
s 2770
+ 2771 1
= 2772 17
imp 2773 83
all 2774
imp 2775 83
= 2772 5
imp 2777 83
all 2778
imp 2779 83
imp 102 2780
imp 2776 2781
all 2782
spec 119 2254 553
spec 2783 245 2784
spec 2768 245 2785
= 2254 245
= 2269 1
imp 2788 2428
spec 104 2254 553
spec 2789 245 2790
+ 51 1168
= 1 282
= 282 1
+ 51 106
* 2795 2795
= 2796 1
+ 1253 1167
+ 2795 1
+ 51 107
= 2799 2800
spec 1262 17 1263
spec 2801 1167 2802
* 51 2795
* 106 2795
+ 2804 2805
= 2806 1
+ 2795 2805
= 2808 2799
= 2805 1
* 106 51
+ 2811 276
= 2812 2719
spec 53 17 553
refl 1280
law 2815
subst 2813 1279 17 2814 2816
* 106 1173
+ 2811 1290
= 2818 2819
* 121 8
* 121 5
* 121 1
+ 2822 2823
= 2821 2824
all 2825
spec 74 17 553
spec 2826 51 2827
spec 2820 17 2828
subst 2810 1280 1167 2817 2829
refl 1274
law 2831
subst 2809 1270 1167 2830 2832
+ 1 2805
= 2806 2834
= 2804 1
* 51 106
+ 1304 2837
= 2838 1
+ 51 2837
= 2840 1173
spec 56 17 553
refl 1311
law 2843
subst 2841 1307 17 2842 2844
+ 1 2837
= 2838 2846
refl 1308
law 2848
subst 2847 1304 51 1319 2849
subst 2839 1311 1253 2845 2850
spec 1326 17 1332
subst 2836 1308 1253 2851 2852
refl 1271
law 2854
subst 2835 1269 1253 2853 2855
subst 2807 1274 2798 2833 2856
* 2795 1
+ 55 1290
= 2858 2859
spec 1345 17 1346
spec 2860 1253 2861
subst 2797 1271 2798 2857 2862
subst 2797 2798 2792 2803 2863
* 2795 230
= 2865 2858
= 230 1
spec 962 51 963
= 1 1580
= 1580 1
+ 106 0
s 2871
= 2872 179
add0 17
law 2874
refl 1365
law 2876
subst 2873 1364 17 2875 2877
addS 17 0
law 2879
subst 2870 1365 162 2878 2880
refl 1359
law 2882
subst 2869 1359 162 2881 2883
subst 2867 1359 1253 2868 2884
refl 1352
law 2886
subst 2866 162 1253 2885 2887
* 1 230
= 282 2889
refl 245
law 2891
subst 2890 162 1253 2885 2892
subst 2794 1352 1254 2888 2893
subst 2794 1254 2792 2864 2894
subst 2793 245 2792 2895 2892
+ 106 793
+ 2897 51
= 2898 1
+ 51 1167
+ 17 2900
+ 106 1173
= 2902 2800
+ 5 122
= 2745 2904
all 2905
spec 34 17 553
spec 2906 51 2907
spec 2903 1167 2908
+ 793 51
+ 106 2910
= 2911 107
= 2910 1
+ 51 218
+ 17 2914
spec 2903 218 2908
+ 276 51
+ 106 2917
= 2918 107
spec 2720 51 2721
refl 1196
law 2921
subst 2919 1195 2914 2920 2922
spec 2744 51 2749
subst 2913 1196 2915 2923 2924
subst 2913 2915 2900 2916 2925
refl 1187
law 2927
subst 2912 1186 2900 2926 2928
+ 2897 1
+ 106 2743
= 2930 2931
spec 2747 1167 2748
spec 2932 51 2933
subst 2899 1187 2901 2929 2934
subst 2899 2901 2792 2909 2935
s 1168
= 1 2898
+ 2897 0
s 2939
= 2940 179
add0 1168
law 2942
refl 1227
law 2944
subst 2941 1226 1168 2943 2945
addS 1168 0
law 2947
subst 2899 1227 2937 2946 2948
refl 1169
law 2950
subst 2938 1169 2937 2949 2951
= 2269 179
refl 2254
law 2954
subst 2953 2253 1168 2736 2955
subst 2788 2937 1169 2952 2956
subst 2788 1169 2792 2936 2957
subst 2788 2792 245 2896 2958
mp 2787 2791 2959
mp 2414 2786 2960
= 2476 1832
imp 2962 83
all 2963
imp 2964 83
imp 2484 2484
imp 2965 2966
+ 1736 1
= 2968 17
imp 2969 83
all 2970
imp 2971 83
= 2968 5
imp 2973 83
all 2974
imp 2975 83
imp 102 2976
imp 2972 2977
all 2978
spec 119 245 553
spec 2979 245 2980
spec 2967 245 2981
spec 86 245 553
mp 2473 2982 2983
= 245 245
imp 2794 2484
spec 104 245 553
spec 2986 245 2987
mp 2985 2988 2892
mp 2473 2984 2989
mp 2473 2961 2990
mp 2414 2762 2991
subst 1836 270 1 2509 2992
mp 286 2551 2993
intro 2994
intro 2995
intro 2996
gen 2997
gen 2998
gen 2999
mp 294 2508 3000
intro 3001
= 8 106
imp 3003 83
all 3004
imp 3005 83
= 17 1
imp 3006 3007
imp 115 3008
spec 205 5 553
spec 3009 1 3010
= 277 121
imp 3012 83
all 3013
imp 3014 83
imp 359 83
all 3016
imp 3017 83
= 381 232
imp 3019 83
all 3020
imp 3021 83
imp 3022 83
imp 3018 3023
imp 3024 83
imp 3025 115
imp 3015 3026
= 225 311
imp 3028 83
all 3029
imp 3030 83
= 313 232
imp 3032 83
all 3033
imp 3034 83
imp 3035 83
imp 3031 3036
imp 3037 83
imp 3038 102
imp 351 3039
all 3040
spec 243 17 553
spec 3041 5 3042
spec 3027 1 3043
mp 223 553 553
intro 3045
intro 3046
mp 251 553 3047
intro 3048
dne 3049
mp 223 3044 3050
mp 239 3051 553
mp 102 3011 3052
= 219 121
imp 3054 83
all 3055
imp 3056 83
imp 3025 102
imp 3057 3058
spec 3041 1 3042
spec 3059 5 3060
mp 229 553 553
intro 3062
intro 3063
mp 238 553 3064
intro 3065
dne 3066
mp 229 3061 3067
mp 252 3068 553
mp 190 3053 3069
intro 3070
intro 3071
gen 3072
gen 3073
gen 3074
mp 257 3002 3075
intro 3076
+ 232 1
= 3078 106
imp 3079 83
all 3080
imp 3081 83
= 381 245
imp 3083 83
all 3084
imp 3085 83
= 1135 5
imp 3087 83
all 3088
imp 3089 83
imp 3090 1641
imp 3086 3091
* 179 179
spec 1891 3093 1892
spec 3092 17 3094
mp 236 553 553
intro 3096
intro 3097
mp 238 553 3098
intro 3099
dne 3100
mp 236 3095 3101
= 3078 218
imp 3103 83
all 3104
imp 3105 83
= 1135 276
imp 3107 83
all 3108
imp 3109 83
imp 281 3090
imp 3110 3111
= 1140 17
imp 3113 83
all 3114
imp 3115 83
imp 102 1144
imp 3116 3117
all 3118
spec 119 3093 553
spec 3119 224 3120
spec 3112 17 3121
= 163 106
imp 3123 83
all 3124
imp 3125 83
= 1135 142
imp 3127 83
all 3128
imp 3129 83
imp 198 3130
imp 3126 3131
= 231 121
imp 3133 83
all 3134
imp 3135 83
* 230 17
+ 3137 1
= 3138 2822
imp 3139 83
all 3140
imp 3141 83
imp 102 3142
imp 3136 3143
all 3144
* 380 17
+ 3146 1
= 3147 142
imp 3148 83
all 3149
imp 3150 83
imp 102 3151
imp 385 3152
all 3153
all 3154
spec 151 179 553
spec 3155 5 3156
spec 3145 179 3157
spec 3132 5 3158
mp 210 3159 553
mp 210 3160 553
mp 3106 3122 3161
mp 223 3162 553
mp 3082 3102 3163
mp 1885 1886 3164
intro 3165
mp 738 1441 3166
intro 3167
intro 3168
gen 3169
gen 3170
gen 3171
mp 244 3077 3172
intro 3173
imp 190 83
spec 212 1 553
spec 211 5 3176
mp 3175 3177 553
mp 198 553 3178
intro 3179
dne 3180
intro 3181
gen 3182
gen 3183
mp 217 3174 3184
intro 3185
imp 1454 83
spec 201 1 553
spec 200 5 3188
imp 115 83
imp 3190 3006
spec 192 5 553
spec 3191 1 3192
mp 186 3193 553
mp 190 3189 3194
imp 3007 115
spec 104 5 553
spec 3196 1 3197
subst 1454 1 5 553 1457
mp 98 3198 3199
mp 102 553 3200
intro 3201
mp 3187 3195 3202
intro 3203
gen 3204
gen 3205
mp 213 3186 3206
intro 3207
= 163 17
imp 3209 83
all 3210
imp 3211 83
spec 175 5 553
imp 102 1589
imp 261 3214
spec 1644 1 1645
spec 3215 5 3216
imp 3007 83
imp 3218 1589
imp 115 3219
spec 201 5 553
spec 3220 1 3221
mp 102 3222 553
mp 194 3223 553
mp 198 3217 3224
mp 190 3225 553
mp 3212 3213 3226
intro 3227
dne 3228
intro 3229
intro 3230
gen 3231
gen 3232
mp 206 3208 3233
intro 3234
spec 184 1 553
mp 178 3236 553
spec 383 1 553
+ 380 5
= 3239 1
= 1 127
subst 3241 129 17 553 2075
subst 1448 17 129 3242 1450
= 3239 122
subst 782 5 179 553 788
+ 51 779
+ 106 179
+ 121 6
= 1 3248
= 3248 1
+ 121 1251
= 3251 1
+ 51 901
= 3253 1173
spec 869 1 870
refl 2800
law 3256
subst 3254 107 779 3255 3257
+ 121 1173
+ 51 122
= 3259 3260
spec 808 51 809
spec 3261 1 3262
subst 3252 2800 3246 3258 3263
= 3248 122
refl 3247
law 3266
subst 3265 179 1173 1673 3267
subst 3250 2902 3246 3264 3268
subst 3249 3247 3246 3269 3267
+ 51 121
+ 3271 5
= 3272 1
+ 3271 1
= 3274 3260
spec 1262 106 1263
spec 3275 1 3276
subst 3273 2800 3246 3258 3277
= 3239 13
= 380 1
spec 869 51 870
= 1 1597
= 1597 1
+ 121 0
s 3284
= 3285 179
add0 106
law 3287
refl 2872
law 3289
subst 3286 2871 106 3288 3290
addS 106 0
law 3292
subst 3283 2872 230 3291 3293
refl 1580
law 3295
subst 3282 1580 230 3294 3296
subst 3280 1580 2795 3281 3297
refl 231
law 3299
subst 3279 230 2795 3298 3300
subst 3240 2799 3246 3278 3301
subst 3240 3246 3247 3270 3302
subst 3244 179 5 3245 3303
subst 3240 129 17 3243 3304
mp 258 3238 3305
intro 3306
mp 385 553 3307
intro 3308
gen 3309
mp 182 3237 3310
intro 3311
dne 3312
mp 261 553 3313
intro 3314
= 106 107
subst 1454 1 0 553 1457
= 1 2871
refl 1364
law 3319
subst 3318 1364 17 2875 3320
subst 3316 0 1 3317 3321
subst 360 25 5 553 3322
mp 37 553 3323
intro 3324
dne 3325
mp 261 553 3326
intro 3327
mp 178 3315 3328
intro 3329
dne 3330
mp 261 553 3331
intro 3332
gen 3333
mp 101 553 3334
intro 3335
dne 3336
intro 3337
intro 3338
gen 3339
gen 3340
mp 202 3235 3341
intro 3342
= 8 162
imp 3344 83
all 3345
imp 3346 83
imp 214 3347
all 3348
imp 192 3349
all 3350
imp 91 83
= 8 0
imp 3353 83
all 3354
imp 3355 83
imp 3352 3356
all 3357
ind 192
spec 91 1 553
mp 91 553 3360
intro 3361
dne 3362
intro 3363
gen 3364
mp 3358 3359 3365
= 25 230
imp 3367 83
all 3368
imp 3369 83
= 8 380
imp 3371 83
all 3372
imp 3373 83
spec 169 1 553
spec 168 17 3375
imp 747 83
imp 3377 1873
spec 3378 1 553
= 381 6
imp 3380 83
all 3381
imp 3382 83
imp 747 3383
spec 169 17 553
spec 3384 1 3385
mp 115 3386 553
subst 1641 179 5 3245 3387
mp 261 553 3388
intro 3389
mp 3190 3379 3390
mp 3006 3376 3391
subst 3374 179 5 3245 3392
mp 3370 553 3393
intro 3394
gen 3395
mp 182 3237 3396
intro 3397
dne 3398
mp 3347 553 3399
intro 3400
= 8 230
imp 3402 83
all 3403
imp 3404 83
spec 91 6 553
subst 3405 0 1 3317 3406
mp 3347 553 3407
intro 3408
mp 178 3401 3409
intro 3410
dne 3411
intro 3412
gen 3413
intro 3414
gen 3415
mp 3351 3366 3416
mp 193 3343 3417
intro 3418
= 179 0
imp 3420 83
= 6 179
imp 3422 83
all 3423
imp 3424 83
imp 3421 3425
imp 184 3426
all 3427
= 0 0
imp 3429 83
= 0 179
imp 3431 83
all 3432
imp 3433 83
imp 3430 3434
ind 184
refl 0
law 3437
mp 3429 553 3438
intro 3439
dne 3440
intro 3441
mp 3435 3436 3442
= 179 179
spec 3423 1 553
refl 179
law 3446
mp 3444 3445 3447
intro 3448
intro 3449
intro 3450
gen 3451
mp 3428 3443 3452
mp 185 3419 3453
intro 3454
nz 1
law 3456
+ 5 179
= 3458 1362
+ 1 6
= 3460 1661
= 6 0
imp 3461 3462
+ 1 162
= 3464 13
= 162 5
imp 3465 3466
all 3467
spec 46 179 553
spec 3468 0 3469
spec 3463 5 3470
+ 17 6
= 3472 1
+ 162 5
= 3474 1
= 1 1364
refl 1362
law 3477
subst 3476 1362 5 1368 3478
subst 3475 5 1362 3479 553
+ 51 13
= 1 3474
+ 1253 5
= 3483 1
+ 51 18
= 3485 1173
spec 1356 1 1357
refl 1260
law 3488
subst 3486 8 13 3487 3489
spec 1258 1 1264
subst 3484 1260 3481 3490 3491
= 3474 13
refl 7
law 3494
subst 3493 6 1251 1378 3495
subst 3475 1259 3481 3492 3496
subst 3482 7 3481 3497 3495
+ 5 1173
+ 17 1251
= 3500 1
spec 1176 1 1182
subst 3501 1260 3481 3490 3502
= 3472 25
refl 3458
law 3505
subst 3504 179 1173 1673 3506
subst 3473 3499 3481 3503 3507
subst 3473 3481 7 3498 3508
subst 3473 7 1362 3480 3509
mp 3459 3471 3510
mp 3420 3457 3511
mp 83 553 3512
intro 3513
gen 3514
mp 173 553 3515
intro 3516
dne 3517
intro 3518
gen 3519
mp 176 3455 3520
intro 3521
spec 1629 1 553
+ 230 5
= 3524 179
= 1 129
refl 25
law 3527
subst 3526 25 5 553 3528
subst 782 5 25 3529 788
= 3524 1
+ 51 42
s 25
s 129
= 1 3534
= 3534 1
+ 42 51
+ 2107 51
= 3538 1
+ 1 1253
= 3499 1260
spec 34 1 553
spec 33 51 3542
spec 3541 17 3543
+ 1 1359
+ 5 1580
= 3546 8
refl 3545
law 3548
subst 3547 1359 1253 2868 3549
+ 2107 1
= 3551 1178
spec 23 1 553
spec 22 17 3553
spec 3552 51 3554
subst 3539 3545 3540 3550 3555
subst 3539 3540 3532 3544 3556
s 42
= 1 3538
+ 42 0
s 3560
+ 2107 0
s 3562
= 3563 179
add0 42
law 3565
refl 3561
law 3567
subst 3564 3560 42 3566 3568
addS 42 0
law 3570
subst 3539 3561 3558 3569 3571
refl 3537
law 3573
subst 3559 3537 3558 3572 3574
= 3534 179
spec 962 1 963
refl 3533
law 3578
subst 3576 25 42 3577 3579
subst 3536 3558 3537 3575 3580
subst 3536 3537 3532 3557 3581
subst 3535 3533 3532 3582 3579
+ 2795 5
= 3584 1
+ 51 129
= 3586 1173
refl 1175
law 3588
subst 3587 25 42 3577 3589
spec 2801 1 2802
subst 3585 1175 3532 3590 3591
= 3524 13
refl 163
law 3594
subst 3593 162 1253 2885 3595
subst 3531 1257 3532 3592 3596
subst 3531 3532 3533 3583 3597
subst 3525 25 5 3530 3598
mp 164 3523 3599
intro 3600
mp 1631 553 3601
intro 3602
gen 3603
mp 101 553 3604
intro 3605
dne 3606
intro 3607
gen 3608
gen 3609
mp 170 3522 3610
intro 3611
spec 124 1 553
+ 107 5
= 3614 18
= 902 107
= 901 106
imp 3616 3617
+ 311 17
+ 3619 1
= 3620 8
= 3619 5
imp 3621 3622
all 3623
spec 40 107 553
spec 3624 17 3625
spec 3618 5 3626
+ 901 17
= 3628 1
+ 1 2107
+ 127 5
= 1 3631
= 3631 1
+ 2109 5
= 3634 1
+ 5 779
spec 1180 1 1181
spec 32 106 3637
+ 17 901
= 3639 25
refl 1178
law 3641
subst 3640 107 779 3255 3642
+ 2109 1
= 3644 2137
spec 1206 106 1207
spec 3645 1 3646
subst 3635 1178 3636 3643 3647
subst 3635 3636 3630 3638 3648
= 3631 13
refl 153
law 3651
subst 3650 129 2107 2125 3652
subst 3633 3551 3630 3649 3653
subst 3632 153 3630 3654 3652
+ 779 5
+ 619 17
= 3657 1
+ 1 129
+ 5 127
= 3660 8
refl 3659
law 3662
subst 3661 129 2107 2125 3663
+ 619 1
= 3665 2904
spec 22 106 3553
spec 3666 5 3667
subst 3658 3659 3630 3664 3668
= 3628 42
refl 3614
law 3671
subst 3670 107 779 3255 3672
subst 3629 3656 3630 3669 3673
subst 3629 3630 153 3655 3674
subst 3629 153 18 553 3675
mp 3615 3627 3676
mp 108 3613 3677
intro 3678
mp 126 553 3679
intro 3680
gen 3681
mp 156 553 3682
intro 3683
dne 3684
intro 3685
gen 3686
gen 3687
gen 3688
mp 161 3612 3689
intro 3690
* 311 106
+ 3692 1
= 3693 140
imp 3694 83
all 3695
imp 3696 83
* 409 121
+ 3698 1
= 3699 3692
imp 3700 83
all 3701
imp 3702 83
* 5 106
+ 3704 2823
+ 3692 3705
= 3706 140
spec 3701 3705 553
* 17 121
+ 3709 64
+ 3698 3710
* 1 106
= 3711 3712
+ 409 17
= 1 3714
refl 828
law 3716
subst 3715 828 121 553 3717
subst 1703 121 828 3718 1705
* 3714 5
+ 3709 3720
+ 3698 3721
* 3714 1
= 3722 3723
= 1 901
refl 107
law 3726
subst 3725 107 17 553 3727
subst 1448 17 107 3728 1450
= 3722 1
* 1 311
* 106 311
+ 3704 3732
+ 3731 3733
+ 64 3734
* 828 107
* 3714 901
= 1 3737
= 3737 1
+ 5 311
* 3740 779
+ 17 409
* 3742 619
= 3743 1
+ 64 3704
+ 3731 3732
+ 3745 3746
* 5 17
+ 3748 3709
* 5 409
* 121 409
+ 3750 3751
+ 3749 3752
= 3753 1
+ 3704 3746
+ 64 3755
+ 3709 3752
+ 3748 3757
+ 3748 1
= 3758 3759
+ 3750 1
+ 3709 3761
+ 3709 1
+ 3750 3763
= 3762 3764
+ 3732 8
+ 3732 1
+ 5 3767
= 3766 3768
all 3769
spec 34 3704 553
spec 3770 3731 3771
spec 3765 3732 3772
refl 3756
law 3774
subst 3760 3755 3734 3773 3775
+ 3749 1
+ 3748 3763
= 3777 3778
* 17 106
+ 3780 5
+ 3781 1
+ 3780 8
= 3782 3783
all 3784
spec 23 64 553
spec 3785 3704 3786
spec 3779 3746 3787
subst 3754 3756 3735 3776 3788
* 5 779
* 311 779
+ 3790 3791
* 17 619
* 409 619
+ 3793 3794
= 3795 1
+ 3745 3791
+ 3749 3794
= 3798 3777
= 3794 1
* 311 1
+ 3801 3692
* 409 5
+ 3803 3698
= 3804 1
+ 3731 3692
+ 3750 3698
= 3807 3761
* 409 1
* 1 409
= 3809 3810
spec 66 311 553
spec 3811 106 3812
refl 3806
law 3814
subst 3808 3692 3732 3813 3815
+ 1 3698
= 3804 3817
spec 3811 1 3812
refl 3802
law 3820
subst 3818 3801 3731 3819 3821
subst 3805 3806 3746 3816 3822
* 409 8
+ 3803 3809
= 3824 3825
* 406 8
* 406 5
* 406 1
+ 3828 3829
= 3827 3830
all 3831
spec 74 311 553
spec 3832 1 3833
spec 3826 106 3834
subst 3800 3802 3746 3823 3835
refl 3797
law 3837
subst 3799 3791 3746 3836 3838
+ 1 3794
= 3795 3840
= 3793 1
+ 59 3704
+ 69 3709
+ 1 3709
= 3844 3845
* 1 17
= 70 3847
spec 66 5 553
spec 3848 1 3849
refl 3843
law 3851
subst 3846 59 64 3850 3852
spec 1293 1 1294
spec 72 106 3854
subst 3842 3843 3745 3853 3855
refl 3792
law 3857
subst 3841 3790 3745 3856 3858
subst 3796 3797 3747 3839 3859
* 3742 1
+ 70 3809
= 3861 3862
* 129 1
+ 1290 59
= 3864 3865
all 3866
spec 80 5 553
spec 3867 311 3868
spec 3863 779 3869
subst 3744 3792 3747 3860 3870
subst 3744 3747 3735 3789 3871
* 3740 107
* 3742 901
= 3874 3861
refl 3873
law 3876
subst 3875 107 779 3255 3877
* 1 901
= 3737 3879
= 418 2090
spec 15 311 553
spec 3881 5 3882
refl 3736
law 3884
subst 3880 828 3740 3883 3885
subst 3739 3873 3741 3878 3886
subst 3739 3741 3735 3872 3887
subst 3738 3736 3735 3888 3885
+ 3731 3704
+ 64 3890
+ 3732 3891
+ 3750 3709
+ 3748 3893
+ 3751 3894
= 3895 1
+ 3732 3890
+ 64 3897
+ 3751 3893
+ 3748 3899
= 3900 3759
= 3899 1
+ 3732 3704
+ 3731 3903
+ 3751 3709
+ 3750 3905
= 3906 3761
+ 3751 1
+ 1 3751
= 3908 3909
spec 15 3732 553
spec 3910 3704 3911
refl 3904
law 3913
subst 3907 3903 3733 3912 3914
+ 3751 3761
+ 3750 3908
= 3916 3917
* 311 406
+ 3919 8
+ 3919 1
+ 5 3921
= 3920 3922
all 3923
spec 34 3732 553
spec 3924 3731 3925
spec 3918 3704 3926
subst 3902 3904 3734 3915 3927
refl 3898
law 3929
subst 3901 3897 3734 3928 3930
+ 3751 3759
+ 3748 3908
= 3932 3933
spec 3924 64 3925
spec 3934 3890 3935
subst 3896 3898 3735 3931 3936
* 828 1
+ 3704 3938
+ 3732 3939
+ 3751 3721
= 3941 3908
= 3721 1
+ 64 3731
+ 3704 3944
+ 3748 3750
+ 3709 3946
= 3947 1
+ 3704 3731
+ 64 3949
+ 3709 3750
+ 3748 3951
= 3952 3759
= 3763 3845
spec 15 3704 553
spec 3954 3731 3955
refl 3950
law 3957
subst 3953 3949 3890 3956 3958
+ 3709 3759
= 3960 3778
spec 3770 64 3771
spec 3961 3731 3962
subst 3948 3950 3891 3959 3963
= 3721 3763
= 3720 1
* 3740 1
* 3742 5
= 3968 1
+ 59 3801
+ 69 3803
= 3971 1
+ 64 3801
+ 3748 3803
= 3974 3759
refl 3973
law 3976
subst 3975 3801 3731 3819 3977
+ 1 3803
= 3971 3979
refl 3970
law 3981
subst 3980 59 64 3850 3982
subst 3972 3973 3944 3978 3983
spec 3863 1 3869
subst 3969 3970 3944 3984 3985
= 3720 64
refl 3938
law 3988
subst 3987 828 3740 3883 3989
subst 3966 3967 3944 3986 3990
refl 3939
law 3992
subst 3965 3938 3944 3991 3993
subst 3943 3945 3891 3964 3994
refl 3940
law 3996
subst 3942 3939 3891 3995 3997
+ 1 3721
= 3722 3999
+ 3692 3939
refl 4001
law 4002
subst 4000 3692 3732 3813 4003
subst 3730 3940 3892 3998 4004
subst 3730 3892 3735 3937 4005
subst 3730 3735 3736 3889 4006
subst 3724 107 17 3729 4007
subst 3713 828 121 3719 4008
mp 3707 3708 4009
intro 4010
mp 3703 553 4011
intro 4012
gen 4013
mp 110 553 4014
intro 4015
dne 4016
mp 3697 553 4017
intro 4018
gen 4019
mp 125 553 4020
intro 4021
dne 4022
intro 4023
intro 4024
gen 4025
gen 4026
gen 4027
gen 4028
mp 152 3691 4029
intro 4030
+ 311 106
+ 4032 1
= 4033 127
imp 4034 83
all 4035
imp 4036 83
+ 409 121
+ 4038 1
= 4039 4032
imp 4040 83
all 4041
imp 4042 83
+ 4032 8
= 4044 127
spec 4041 8 553
+ 4038 18
= 4047 779
+ 3714 1
= 4047 4049
= 4047 1
+ 106 311
+ 5 4052
+ 1 4053
+ 828 107
+ 3714 901
= 1 4056
= 4056 1
+ 3740 779
+ 3742 619
= 4060 1
+ 1 4052
+ 5 4062
spec 32 4052 3637
+ 311 779
+ 5 4065
+ 409 619
+ 17 4067
= 4068 25
= 4067 1
+ 1 4032
+ 5 4038
= 4072 8
spec 3881 106 3882
refl 4071
law 4075
subst 4073 4032 4052 4074 4076
+ 406 8
+ 5 441
= 4078 4079
all 4080
spec 34 311 553
spec 4081 1 4082
spec 1972 106 4083
subst 4070 4071 4062 4077 4084
refl 4066
law 4086
subst 4069 4065 4062 4085 4087
+ 3742 1
+ 17 418
= 4089 4090
spec 1206 311 1207
spec 4091 779 4092
subst 4061 4066 4063 4088 4093
subst 4061 4063 4054 4064 4094
+ 3740 107
+ 3742 901
= 4097 4089
refl 4096
law 4099
subst 4098 107 779 3255 4100
+ 1 901
= 4056 4102
refl 4055
law 4104
subst 4103 828 3740 3883 4105
subst 4058 4096 4059 4101 4106
subst 4058 4059 4054 4095 4107
subst 4057 4055 4054 4108 4105
+ 4052 13
+ 121 409
+ 4111 365
= 4112 1
+ 1 3740
+ 106 4114
+ 5 3742
+ 121 4116
= 4117 1
+ 106 3740
+ 1 4119
+ 121 3742
+ 5 4121
= 4122 8
spec 2138 311 2139
refl 4120
law 4125
subst 4123 4119 4053 4124 4126
spec 808 1 809
spec 2905 3740 4128
subst 4118 4120 4054 4127 4129
+ 311 13
+ 106 4131
+ 409 365
+ 121 4133
= 4134 122
= 4133 1
+ 1 828
+ 5 3714
= 4138 8
refl 4137
law 4140
subst 4139 828 3740 3883 4141
spec 1972 5 4083
subst 4136 4137 4114 4142 4143
refl 4132
law 4145
subst 4135 4131 4114 4144 4146
+ 4111 1
+ 121 418
= 4148 4149
spec 831 311 832
spec 4150 13 4151
subst 4113 4132 4115 4147 4152
subst 4113 4115 4054 4130 4153
+ 4052 8
+ 4111 18
= 4156 4148
refl 4155
law 4158
subst 4157 8 13 3487 4159
+ 1 18
= 4047 4161
refl 4044
law 4163
subst 4162 4032 4052 4074 4164
subst 4051 4155 4110 4160 4165
subst 4051 4110 4054 4154 4166
subst 4051 4054 4055 4109 4167
subst 4050 107 17 3729 4168
subst 4048 828 121 3719 4169
mp 4045 4046 4170
intro 4171
mp 4043 553 4172
intro 4173
gen 4174
mp 110 553 4175
intro 4176
dne 4177
mp 4037 553 4178
intro 4179
gen 4180
mp 125 553 4181
intro 4182
dne 4183
intro 4184
intro 4185
gen 4186
gen 4187
gen 4188
gen 4189
mp 139 4031 4190
intro 4191
= 470 106
imp 4193 83
all 4194
imp 4195 83
= 2745 17
spec 4194 8 553
+ 311 18
= 4199 1
= 4199 13
= 1 3619
refl 901
law 4203
subst 4202 901 106 553 4204
subst 783 106 901 4205 785
+ 1 619
+ 3619 5
= 1 4208
= 4208 1
+ 17 311
+ 4211 5
= 4212 1
+ 5 868
spec 32 121 3637
+ 17 828
= 4216 25
spec 1955 1 1956
refl 2904
law 4219
subst 4217 122 868 4218 4220
+ 4211 1
+ 17 470
= 4222 4223
spec 1206 121 1207
spec 4224 1 4225
subst 4213 2904 4214 4221 4226
subst 4213 4214 4207 4215 4227
= 4208 13
spec 1955 5 1956
refl 902
law 4231
subst 4229 901 619 4230 4232
subst 4210 3665 4207 4228 4233
subst 4209 902 4207 4234 4232
+ 121 13
+ 311 365
= 4237 1
+ 5 3619
= 4239 8
refl 4102
law 4241
subst 4240 901 619 4230 4242
spec 1973 1 1974
spec 807 5 4244
subst 4238 4102 4207 4243 4245
= 4199 470
refl 2745
law 4248
subst 4247 8 13 3487 4249
subst 4200 4236 4207 4246 4250
subst 4200 4207 902 4235 4251
subst 4201 901 106 4206 4252
subst 4200 107 17 3729 4253
mp 4197 4198 4254
intro 4255
mp 4196 553 4256
intro 4257
gen 4258
mp 110 553 4259
intro 4260
dne 4261
mp 1566 553 4262
intro 4263
gen 4264
mp 110 553 4265
intro 4266
dne 4267
intro 4268
intro 4269
gen 4270
gen 4271
gen 4272
mp 120 4192 4273
intro 4274
= 1362 1
spec 100 0 553
= 1364 1
subst 4278 5 1 553 1368
mp 4276 4277 4279
intro 4280
intro 4281
gen 4282
gen 4283
mp 105 4275 4284
intro 4285
= 1596 179
spec 94 51 553
= 1 6
subst 4289 179 1173 1673 3447
subst 1660 1173 179 4290 1656
mp 4287 4288 4291
intro 4292
gen 4293
mp 97 4286 4294
intro 4295
spec 89 1 553
spec 3 1 553
mp 3 4297 4298
intro 4299
gen 4300
mp 92 4296 4301
intro 4302
= 1661 1
spec 84 0 553
mp 4304 4305 1665
intro 4306
gen 4307
mp 87 4303 4308
intro 4309
* 867 5
= 4311 1
* 1 18
* 5 867
= 4314 1
+ 3847 64
+ 3704 3748
= 4317 1
+ 70 64
+ 142 3748
+ 142 1
= 4320 4321
spec 66 1 553
spec 65 5 4323
refl 4319
law 4325
subst 4322 64 59 4324 4326
+ 1 3748
= 4317 4328
spec 65 17 4323
refl 4316
law 4331
subst 4329 3847 70 4330 4332
subst 4318 4319 77 4327 4333
* 5 107
+ 3704 59
= 4335 4336
spec 74 1 553
spec 73 17 4338
spec 4337 5 4339
subst 4315 4316 77 4334 4340
* 867 1
* 1 867
= 4342 4343
spec 66 18 553
spec 4344 1 4345
subst 4312 4313 77 4341 4346
gen 4347
gen 4348
gen 4349
mp 81 4310 4350
intro 4351
* 17 3458
* 17 179
+ 69 4354
= 4353 4355
imp 72 4356
all 4357
* 5 1661
* 5 0
+ 59 4360
= 4359 4361
ind 72
* 17 1362
= 4364 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4368 4369
* 17 0
= 1 4371
mul0 5
law 4373
refl 4360
law 4375
subst 4372 4360 0 4374 4376
refl 4367
law 4378
subst 4370 0 4360 4377 4379
= 1 4368
add0 59
law 4382
subst 4381 4367 59 4383 4379
subst 4366 4367 4361 4380 4384
= 4364 70
refl 4359
law 4387
subst 4386 1661 1 1665 4388
subst 4365 59 4361 4385 4389
mp 4362 4363 4390
* 106 3472
= 4392 1
* 17 9
s 18
* 106 4395
= 4396 1
+ 68 17
* 106 18
+ 4399 106
= 4400 1
+ 71 17
* 106 17
+ 4403 142
+ 4404 106
= 4405 1
+ 70 17
+ 69 4407
+ 142 106
+ 4403 4409
+ 4403 1
= 4410 4411
* 106 6
= 1 4413
mulS 17 1
law 4415
refl 4354
law 4417
subst 4414 4354 4407 4416 4418
refl 4408
law 4420
subst 4412 4407 4354 4419 4421
+ 4404 1
+ 4403 4321
= 4423 4424
* 121 106
+ 4426 5
+ 4427 1
+ 4426 8
= 4428 4429
all 4430
spec 23 69 553
spec 4431 70 4432
spec 4425 17 4433
subst 4406 4408 4355 4422 4434
= 4400 779
refl 4398
law 4437
subst 4436 68 71 553 4438
subst 4401 4402 4355 4435 4439
mulS 17 8
law 4441
subst 4397 4398 4355 4440 4442
= 4392 1290
addS 5 1
law 4445
refl 4353
law 4447
subst 4444 3458 9 4446 4448
subst 4393 4394 4355 4443 4449
intro 4450
gen 4451
mp 4358 4391 4452
gen 4453
gen 4454
mp 75 4352 4455
intro 4456
* 5 179
* 179 5
= 4458 4459
imp 65 4460
all 4461
* 1 0
= 4463 48
ind 65
= 4360 1
* 0 5
= 1 4467
spec 49 1 553
refl 48
law 4470
subst 4468 48 0 4469 4471
mul0 1
law 4473
subst 4466 0 48 4472 4474
mp 4464 4465 4475
* 17 6
= 4477 1
+ 59 5
+ 69 17
= 4480 1
+ 64 5
* 6 17
= 1 4483
spec 62 1 553
spec 61 5 4485
refl 4459
law 4487
subst 4484 4459 4482 4486 4488
= 4480 42
refl 4479
law 4491
subst 4490 59 64 553 4492
subst 4481 4482 4459 4489 4493
mulS 5 1
law 4495
subst 4478 4479 4459 4494 4496
intro 4497
gen 4498
mp 4462 4476 4499
gen 4500
mp 67 4457 4501
intro 4502
* 6 179
+ 4458 179
= 4504 4505
imp 61 4506
all 4507
* 179 0
+ 4463 0
= 4509 4510
ind 61
* 6 0
= 4513 1
= 0 1
+ 4360 0
= 1 4516
add0 4463
law 4518
refl 4510
law 4520
subst 4517 4510 4463 4519 4521
= 1 4360
refl 4463
law 4524
subst 4523 4463 0 4474 4525
subst 4515 4463 4510 4522 4526
mul0 179
law 4528
subst 4514 0 4510 4527 4529
mp 4511 4512 4530
* 162 6
= 4532 1
+ 58 6
* 162 5
+ 4535 162
= 4536 1
+ 60 6
+ 69 5
+ 4539 162
= 4540 1
+ 60 5
s 4542
+ 4539 17
s 4544
= 4545 1
+ 4479 1
s 4547
+ 4480 5
s 4549
= 4550 1
+ 4479 179
+ 4480 6
= 4553 3460
= 1 4477
refl 4458
law 4556
subst 4555 4458 4479 4496 4557
refl 4552
law 4559
subst 4554 4479 4458 4558 4560
= 1 4553
addS 4479 1
law 4563
subst 4562 4552 4548 4564 4560
subst 4551 4552 4505 4561 4565
= 4545 179
+ 4539 1
+ 4369 5
= 4568 4569
+ 4403 5
+ 4571 1
+ 4411 5
= 4572 4573
all 4574
spec 29 59 553
spec 4575 1 4576
spec 4570 5 4577
refl 4543
law 4579
subst 4567 4542 4547 4578 4580
subst 4546 4548 4505 4566 4581
addS 60 5
law 4583
subst 4541 4543 4505 4582 4584
= 4536 3464
refl 4534
law 4587
subst 4586 58 60 553 4588
subst 4537 4538 4505 4585 4589
mulS 6 1
law 4591
subst 4533 4534 4505 4590 4592
intro 4593
gen 4594
mp 4508 4531 4595
gen 4596
mp 63 4503 4597
intro 4598
* 51 179
= 4600 179
imp 56 4601
all 4602
* 51 0
= 4604 0
ind 56
mul0 51
law 4607
mp 4605 4606 4608
* 51 6
= 4610 1
+ 55 51
+ 1305 51
= 4613 1
+ 55 0
s 4615
+ 1305 0
s 4617
= 4618 1
s 55
s 1305
= 4621 179
refl 4620
law 4623
subst 4622 55 1 553 4624
= 4618 179
add0 55
law 4627
refl 4616
law 4629
subst 4626 4615 55 4628 4630
subst 4619 4620 179 4625 4631
addS 55 0
law 4633
subst 4614 4616 179 4632 4634
mulS 51 1
law 4636
subst 4611 4612 179 4635 4637
intro 4638
gen 4639
mp 4603 4609 4640
mp 57 4599 4641
intro 4642
= 1277 1
+ 4463 1
+ 4360 5
= 4646 1
= 4646 13
refl 4645
law 4649
subst 4648 4463 0 4474 4650
subst 4647 2 1 4298 4651
mulS 1 0
law 4653
subst 4644 4645 1 4652 4654
gen 4655
mp 54 4643 4656
intro 4657
* 0 179
= 4659 0
imp 49 4660
all 4661
* 0 0
= 4663 0
ind 49
mul0 0
law 4666
mp 4664 4665 4667
* 0 6
= 4669 1
+ 48 0
+ 4467 0
= 4672 1
add0 48
law 4674
subst 4673 48 0 553 4675
mulS 0 1
law 4677
subst 4670 4671 0 4676 4678
intro 4679
gen 4680
mp 4662 4668 4681
mp 50 4658 4682
intro 4683
= 107 25
imp 4685 575
= 122 8
imp 4687 505
all 4688
spec 40 17 553
spec 4689 5 4690
spec 4686 1 4691
= 129 1
= 2107 1
spec 14 5 1655
subst 4694 13 8 4695 553
subst 4693 42 8 4696 3577
mp 36 4692 4697
intro 4698
gen 4699
gen 4700
gen 4701
mp 47 4684 4702
intro 4703
+ 17 179
= 4705 3458
imp 4706 37
imp 38 4707
all 4708
= 1362 1661
imp 4710 98
ind 38
subst 4278 1661 1 1665 553
subst 3007 1362 1 4713 3479
intro 4714
mp 4711 4712 4715
= 3533 9
inj 25 8
law 4718
+ 106 6
= 4720 1
subst 4721 3458 9 4446 553
= 1 4720
addS 17 1
law 4724
refl 4705
law 4726
subst 4723 4705 3533 4725 4727
subst 3536 4705 9 4722 4728
mp 4717 4719 4729
mp 36 553 4730
intro 4731
intro 4732
gen 4733
mp 4709 4716 4734
gen 4735
gen 4736
mp 41 4704 4737
intro 4738
+ 106 18
= 4740 1
+ 867 5
= 4742 1
+ 365 1
+ 580 1
+ 17 107
= 4745 4746
spec 1206 17 1207
spec 4747 1 4748
= 4742 13
refl 19
law 4751
subst 4750 18 365 964 4752
subst 4743 4744 31 4749 4753
= 1 4742
+ 106 25
= 895 4756
spec 2747 5 2748
spec 4757 1 4758
subst 4755 19 20 4759 4752
subst 4741 19 31 4754 4760
gen 4761
gen 4762
gen 4763
mp 35 4739 4764
intro 4765
+ 17 13
+ 129 17
= 1 4768
spec 2747 1 2748
spec 1205 5 4770
refl 26
law 4772
subst 4769 26 4767 4771 4773
= 4740 107
refl 20
law 4776
subst 4775 8 13 3487 4777
subst 4741 4767 26 4774 4778
subst 4743 20 26 4779 4759
gen 4780
gen 4781
gen 4782
mp 30 4766 4783
intro 4784
+ 18 179
+ 17 3458
= 4786 4787
imp 21 4788
all 4789
+ 8 0
+ 5 1661
= 4791 4792
ind 21
+ 18 0
= 4795 1
= 18 25
= 1 1362
refl 1661
law 4799
subst 4798 1661 1 1665 4800
refl 8
law 4802
subst 4797 1 1661 4801 4803
add0 8
law 4805
subst 4796 8 4792 4804 4806
mp 4793 4794 4807
+ 867 6
= 4809 1
s 19
s 4742
= 4812 1
s 20
s 4740
= 4815 1
+ 17 9
+ 106 4395
= 4818 107
= 1 3472
subst 4820 3458 9 4446 3506
refl 4817
law 4822
subst 4819 9 3458 4821 4823
= 1 4818
addS 17 8
law 4826
subst 4825 4817 4814 4827 4823
subst 4816 4817 4787 4824 4828
= 4812 179
refl 4811
law 4831
subst 4830 19 20 553 4832
subst 4813 4814 4787 4829 4833
addS 18 1
law 4835
subst 4810 4811 4787 4834 4836
intro 4837
gen 4838
mp 4790 4808 4839
gen 4840
gen 4841
mp 24 4785 4842
intro 4843
+ 179 5
= 3458 4845
imp 14 4846
all 4847
= 1661 2
ind 14
+ 0 5
= 1 4851
refl 2
law 4853
subst 4852 2 1 4298 4854
subst 4276 1 2 4855 1665
mp 4849 4850 4856
= 4395 1
s 13
+ 6 17
= 1 4860
spec 11 1 553
spec 10 5 4862
refl 4845
law 4864
subst 4861 4845 4859 4863 4865
= 4395 179
refl 9
law 4868
subst 4867 8 13 553 4869
subst 4858 4859 4845 4866 4870
subst 3473 9 4845 4871 4446
intro 4872
gen 4873
mp 4848 4857 4874
gen 4875
mp 16 4844 4876
intro 4877
+ 6 179
s 3458
= 4879 4880
imp 10 4881
all 4882
+ 179 0
= 4884 1662
ind 10
+ 6 0
= 4887 1
subst 3422 1 1661 4801 3447
add0 179
law 4890
subst 4888 179 1662 4889 4891
mp 4885 4886 4892
+ 162 6
= 4894 1
s 7
s 3474
= 4897 1
s 9
s 4395
= 4900 179
refl 4899
law 4902
subst 4901 9 3458 4821 4903
= 4897 179
refl 4896
law 4906
subst 4905 7 9 553 4907
subst 4898 4899 4880 4904 4908
addS 6 1
law 4910
subst 4895 4896 4880 4909 4911
intro 4912
gen 4913
mp 4883 4893 4914
gen 4915
mp 12 4878 4916
intro 4917
+ 0 179
= 4919 179
imp 3 4920
all 4921
+ 0 0
= 4923 0
ind 3
add0 0
law 4926
mp 4924 4925 4927
+ 0 6
= 4929 1
s 2
s 4851
= 4932 179
refl 4931
law 4934
subst 4933 2 1 553 4935
addS 0 1
law 4937
subst 4930 4931 179 4936 4938
intro 4939
gen 4940
mp 4922 4928 4941
mp 4 4918 4942"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → (((((((∀ n7 : Nat, ((((n5 * n5) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = ((Nat.succ n5) * (Nat.succ n5))) → False)) → False) → False)) → False) → ((((((n5 * n5) + n6) = n2) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n5) → False)) → False) → (((n3 = n6) → ((n4 = n5) → False)) → False)) → ((((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False) → (((n3 = n5) → (((n5 + n4) = n6) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((n3 = n0) → ((n4 = n1) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((((∃ n7 : Nat, (((n5 * n5) + n7) = n2)) ∧ (∃ n7 : Nat, (((Nat.succ n2) + n7) = ((Nat.succ n5) * (Nat.succ n5))))) ∧ ((((n5 * n5) + n6) = n2) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n5)) → ((n3 = n6) ∧ (n4 = n5))) ∧ ((∃ n7 : Nat, ((n5 + n7) = n6)) → ((n3 = n5) ∧ ((n5 + n4) = n6)))))) → ((n3 = n0) ∧ (n4 = n1))))))))))) :=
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
