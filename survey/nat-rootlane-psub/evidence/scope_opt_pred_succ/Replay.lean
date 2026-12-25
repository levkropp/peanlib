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
v n0
+ 1 2
v n3
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 11 1
v n2
s 13
= 3 14
imp 15 7
imp 12 16
imp 17 7
imp 10 18
s 5
+ 20 2
= 21 1
imp 22 7
all 23
imp 24 7
= 11 0
= 2 0
imp 27 7
imp 26 28
imp 29 7
imp 25 30
imp 31 7
imp 19 32
imp 33 7
= 2 13
imp 35 7
imp 12 36
imp 37 7
imp 34 38
all 39
all 40
all 41"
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
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
s 17
+ 72 1
= 73 6
imp 74 44
all 75
imp 76 44
imp 53 77
all 78
all 79
= 7 5
imp 81 44
all 82
imp 83 44
imp 84 44
all 85
= 73 5
imp 87 44
all 88
imp 89 44
imp 49 44
imp 90 91
all 92
all 93
= 1 0
imp 95 44
s 1
= 5 97
imp 98 44
all 99
imp 100 44
imp 96 101
all 102
imp 53 44
= 8 17
imp 105 44
all 106
imp 107 44
imp 104 108
all 109
all 110
imp 91 90
imp 53 112
all 113
all 114
s 0
+ 116 1
= 117 6
imp 118 44
all 119
imp 120 44
all 121
= 7 17
imp 123 44
all 124
imp 125 44
imp 104 126
all 127
all 128
v n4
+ 130 1
v n5
= 131 132
imp 133 44
all 134
imp 135 44
= 17 116
+ 57 5
= 138 130
imp 139 44
imp 137 140
imp 141 44
imp 136 142
s 132
+ 144 1
= 145 130
imp 146 44
all 147
imp 148 44
= 17 0
= 5 0
imp 151 44
imp 150 152
imp 153 44
imp 149 154
imp 155 44
imp 143 156
imp 157 44
imp 137 91
imp 159 44
+ 1 57
= 161 130
imp 160 162
imp 162 160
imp 164 44
imp 163 165
imp 166 44
imp 158 167
all 168
all 169
all 170
all 171
all 172
+ 17 116
= 174 72
= 5 116
= 1 17
imp 177 44
imp 176 178
imp 179 44
imp 180 175
imp 175 180
imp 182 44
imp 181 183
s 57
= 117 185
imp 186 44
all 187
imp 188 44
= 117 72
imp 190 44
imp 176 191
imp 192 44
imp 189 193
s 185
+ 195 1
= 196 116
imp 197 44
all 198
imp 199 44
imp 151 96
imp 201 44
imp 200 202
imp 203 44
imp 194 204
imp 205 44
s 130
= 117 207
imp 208 44
all 209
imp 210 44
+ 116 5
= 212 185
imp 213 44
imp 137 214
imp 215 44
imp 211 216
s 207
+ 218 1
= 219 116
imp 220 44
all 221
imp 222 44
imp 223 154
imp 224 44
imp 217 225
imp 226 44
+ 1 116
= 228 185
imp 160 229
imp 229 160
imp 231 44
imp 230 232
imp 233 44
imp 227 234
= 117 144
imp 236 44
all 237
imp 238 44
= 57 116
= 212 207
imp 241 44
imp 240 242
imp 243 44
imp 239 244
s 144
+ 246 1
= 247 116
imp 248 44
all 249
imp 250 44
= 57 0
imp 252 152
imp 253 44
imp 251 254
imp 255 44
imp 245 256
imp 257 44
imp 240 91
imp 259 44
= 228 207
imp 260 261
imp 261 260
imp 263 44
imp 262 264
imp 265 44
imp 258 266
all 267
v n6
s 269
= 117 270
imp 271 44
all 272
imp 273 44
= 212 144
imp 275 44
imp 137 276
imp 277 44
imp 274 278
s 270
+ 280 1
= 281 116
imp 282 44
all 283
imp 284 44
imp 285 154
imp 286 44
imp 279 287
imp 288 44
= 228 144
imp 160 290
imp 290 160
imp 292 44
imp 291 293
imp 294 44
imp 289 295
all 296
all 297
v n7
s 299
= 131 300
imp 301 44
all 302
imp 303 44
= 138 270
imp 305 44
imp 137 306
imp 307 44
imp 304 308
s 300
+ 310 1
= 311 130
imp 312 44
all 313
imp 314 44
imp 315 154
imp 316 44
imp 309 317
imp 318 44
= 161 270
imp 160 320
imp 320 160
imp 322 44
imp 321 323
imp 324 44
imp 319 325
all 326
all 327
all 328
hyp
spec 172 72 330
spec 329 116 331
spec 298 5 332
spec 268 1 333
spec 235 17 334
mp 206 335 330
mp 182 330 330
intro 337
intro 338
mp 184 336 339
intro 340
dne 341
+ 57 116
= 343 1
+ 116 17
= 1 185
= 185 1
= 58 161
spec 15 17 330
spec 348 116 349
= 1 343
+ 17 0
s 352
+ 57 0
s 354
= 355 97
add0 17
law 357
refl 353
law 359
subst 356 352 17 358 360
addS 17 0
law 362
subst 344 353 72 361 363
refl 174
law 365
subst 351 174 72 364 366
subst 347 174 345 350 367
refl 72
law 369
subst 346 72 345 368 370
subst 344 345 72 371 350
mp 175 342 372
intro 373
gen 374
gen 375
gen 376
intro 377
imp 136 44
= 0 116
= 117 116
imp 381 44
all 382
imp 383 44
= 117 5
imp 385 44
all 386
imp 387 44
= 0 1
imp 389 44
imp 388 390
spec 93 0 330
spec 391 116 392
spec 121 0 330
mp 384 393 394
= 1 57
mp 155 330 330
intro 397
intro 398
mp 157 330 399
intro 400
dne 401
+ 132 1
= 403 5
imp 404 44
all 405
imp 406 44
imp 407 44
= 7 132
imp 409 44
all 410
imp 411 44
imp 408 412
spec 128 57 330
spec 413 130 414
mp 379 415 330
mp 149 402 416
mp 150 330 330
intro 418
intro 419
mp 153 417 420
intro 421
dne 422
refl 17
law 424
subst 396 17 0 423 425
subst 389 17 116 330 426
mp 380 395 427
intro 428
dne 429
mp 162 330 430
intro 431
+ 5 130
= 433 1
mp 143 330 330
intro 435
intro 436
mp 157 330 437
intro 438
dne 439
mp 136 440 330
mp 139 330 330
intro 442
intro 443
mp 141 441 444
intro 445
dne 446
= 433 131
refl 5
law 449
subst 177 5 1 330 450
+ 130 5
= 1 452
+ 1 130
= 131 454
spec 15 57 330
spec 455 1 456
refl 58
law 458
subst 453 58 161 457 459
subst 448 1 5 451 460
subst 434 138 130 447 461
mp 162 330 462
intro 463
mp 379 432 464
intro 465
dne 466
intro 467
mp 49 330 330
intro 469
intro 470
mp 159 330 471
intro 472
dne 473
mp 49 468 474
intro 475
mp 137 330 330
intro 477
intro 478
mp 159 330 479
intro 480
dne 481
mp 137 476 482
intro 483
mp 160 484 330
intro 485
mp 163 330 486
mp 141 441 479
intro 488
dne 489
mp 137 330 490
= 138 58
= 161 13
= 57 5
imp 493 494
all 495
spec 41 5 330
spec 496 1 497
spec 39 57 498
+ 130 17
= 500 1
= 132 1
= 1 433
refl 161
law 504
subst 503 161 130 330 505
subst 502 161 58 460 506
subst 501 130 58 507 447
mp 492 499 508
mp 49 491 509
intro 510
intro 511
= 58 130
spec 134 1 330
= 452 1
subst 515 161 130 330 457
mp 513 514 516
intro 517
mp 136 512 518
intro 519
mp 164 487 520
intro 521
intro 522
gen 523
gen 524
gen 525
gen 526
gen 527
mp 173 378 528
intro 529
= 1 5
imp 531 44
spec 114 1 330
spec 113 5 533
imp 66 44
= 8 57
imp 536 44
all 537
imp 538 44
imp 535 539
spec 110 5 330
spec 540 1 541
mp 104 542 330
mp 108 534 543
= 17 1
imp 545 66
spec 55 5 330
spec 546 1 547
refl 1
law 549
subst 531 1 5 330 550
mp 49 548 551
mp 53 330 552
intro 553
mp 532 544 554
intro 555
gen 556
gen 557
mp 129 530 558
intro 559
imp 47 121
spec 79 0 330
spec 561 1 562
spec 47 1 330
mp 47 563 564
gen 565
mp 122 560 566
intro 567
+ 185 1
= 569 17
imp 570 44
all 571
imp 572 44
spec 102 1 330
mp 96 574 330
+ 207 1
= 576 57
imp 577 44
all 578
imp 579 44
spec 578 1 330
+ 207 5
= 582 1
= 1 500
refl 138
law 585
subst 584 138 17 330 586
subst 396 17 138 587 425
= 582 131
subst 177 5 97 330 450
+ 116 161
+ 57 97
+ 130 6
= 1 593
= 593 1
+ 57 117
+ 130 212
= 597 1
+ 116 58
+ 116 452
= 600 117
refl 599
law 602
subst 601 58 161 457 603
+ 130 117
+ 116 131
= 605 606
+ 132 8
+ 5 403
= 608 609
all 610
spec 29 57 330
spec 611 116 612
spec 607 1 613
subst 598 599 591 604 614
= 593 131
= 6 1
spec 15 1 330
spec 14 116 618
+ 5 116
= 1 620
= 620 1
+ 1 0
s 623
+ 5 0
s 625
= 626 97
add0 1
law 628
refl 624
law 630
subst 627 623 1 629 631
addS 1 0
law 633
subst 622 624 97 632 634
refl 228
law 636
subst 621 228 97 635 637
subst 617 228 117 619 638
refl 592
law 640
subst 616 97 117 639 641
subst 595 596 591 615 642
subst 594 592 591 643 641
+ 116 57
+ 645 1
+ 116 130
+ 647 5
= 648 1
+ 647 1
= 650 606
+ 212 1
+ 116 8
= 652 653
all 654
spec 23 116 330
spec 655 57 656
spec 651 1 657
subst 649 599 591 604 658
= 582 13
= 207 1
spec 455 116 456
+ 130 116
= 1 663
= 663 1
+ 130 0
s 666
= 667 97
add0 57
law 669
refl 355
law 671
subst 668 354 57 670 672
addS 57 0
law 674
subst 665 355 185 673 675
refl 343
law 677
subst 664 343 185 676 678
subst 661 343 645 662 679
refl 569
law 681
subst 660 185 645 680 682
subst 583 646 591 659 683
subst 583 591 592 644 684
subst 589 97 5 590 685
subst 583 138 17 588 686
mp 570 581 687
intro 688
mp 580 330 689
intro 690
gen 691
mp 100 575 692
intro 693
dne 694
mp 573 330 695
intro 696
= 57 1
= 57 58
subst 531 1 0 330 550
= 1 354
refl 352
law 702
subst 701 352 17 358 703
subst 699 0 1 700 704
subst 698 25 5 330 705
mp 32 330 706
intro 707
dne 708
mp 573 330 709
intro 710
mp 96 697 711
intro 712
dne 713
mp 573 330 714
intro 715
gen 716
mp 52 330 717
intro 718
dne 719
intro 720
intro 721
gen 722
gen 723
mp 115 568 724
intro 725
imp 90 44
= 8 72
imp 728 44
all 729
imp 730 44
imp 727 731
all 732
imp 110 733
all 734
imp 47 44
= 8 0
imp 737 44
all 738
imp 739 44
imp 736 740
all 741
ind 110
mp 47 330 564
intro 744
dne 745
intro 746
gen 747
mp 742 743 748
= 25 185
imp 750 44
all 751
imp 752 44
= 8 207
imp 754 44
all 755
imp 756 44
spec 79 1 330
spec 78 17 758
= 131 5
imp 760 44
all 761
imp 762 44
imp 763 44
= 8 130
imp 765 44
all 766
imp 767 44
imp 764 768
spec 769 1 330
= 576 5
imp 771 44
all 772
imp 773 44
= 576 6
imp 775 44
all 776
imp 777 44
imp 763 778
spec 79 17 330
spec 779 1 780
mp 66 781 330
subst 774 97 5 590 782
mp 573 330 783
intro 784
mp 535 770 785
mp 539 759 786
subst 757 97 5 590 787
mp 753 330 788
intro 789
gen 790
mp 100 575 791
intro 792
dne 793
mp 731 330 794
intro 795
= 8 185
imp 797 44
all 798
imp 799 44
spec 47 6 330
subst 800 0 1 700 801
mp 731 330 802
intro 803
mp 96 796 804
intro 805
dne 806
intro 807
gen 808
intro 809
gen 810
mp 735 749 811
mp 111 726 812
intro 813
= 97 0
imp 815 44
= 6 97
imp 817 44
all 818
imp 819 44
imp 816 820
imp 102 821
all 822
= 0 0
imp 824 44
= 0 97
imp 826 44
all 827
imp 828 44
imp 825 829
ind 102
refl 0
law 832
mp 824 330 833
intro 834
dne 835
intro 836
mp 830 831 837
= 97 97
spec 818 1 330
refl 97
law 841
mp 839 840 842
intro 843
intro 844
intro 845
gen 846
mp 823 838 847
mp 103 814 848
intro 849
= 73 17
imp 851 44
all 852
imp 853 44
spec 85 5 330
= 569 5
imp 856 44
all 857
imp 858 44
imp 53 859
imp 573 860
= 576 17
imp 862 44
all 863
imp 864 44
imp 53 774
imp 865 866
all 867
spec 70 6 330
spec 868 1 869
spec 861 5 870
mp 90 871 330
spec 55 1 330
spec 54 5 873
mp 531 874 451
mp 108 872 875
mp 854 855 876
intro 877
intro 878
gen 879
gen 880
mp 94 850 881
intro 882
nz 1
law 884
+ 5 97
= 886 625
+ 1 6
= 888 623
= 6 0
imp 889 890
+ 1 72
= 892 13
= 72 5
imp 893 894
all 895
spec 41 97 330
spec 896 0 897
spec 891 5 898
+ 17 6
= 900 1
+ 72 5
= 902 1
= 1 352
add0 5
law 905
refl 625
law 907
subst 904 625 5 906 908
subst 903 5 625 909 330
+ 116 13
= 1 902
+ 345 5
= 913 1
+ 116 18
= 915 117
= 25 37
spec 15 5 330
spec 917 1 918
refl 653
law 920
subst 916 8 13 919 921
+ 345 1
+ 116 25
= 923 924
spec 655 5 656
spec 925 1 926
subst 914 653 911 922 927
= 902 13
= 72 1
spec 917 116 918
= 1 174
= 174 1
= 353 97
refl 626
law 935
subst 934 625 5 906 936
addS 5 0
law 938
subst 933 626 6 937 939
refl 620
law 941
subst 932 620 6 940 942
subst 930 620 212 931 943
refl 7
law 945
subst 929 6 212 944 946
subst 903 652 911 928 947
subst 912 7 911 948 946
+ 5 117
+ 17 212
= 951 1
+ 17 117
= 953 924
+ 57 8
+ 5 58
= 955 956
all 957
spec 29 5 330
spec 958 116 959
spec 954 1 960
subst 952 653 911 922 961
= 900 25
refl 886
law 964
subst 963 97 117 639 965
subst 901 950 911 962 966
subst 901 911 7 949 967
subst 901 7 625 910 968
mp 887 899 969
mp 815 885 970
mp 44 330 971
intro 972
gen 973
mp 83 330 974
intro 975
dne 976
intro 977
gen 978
mp 86 883 979
intro 980
= 569 72
imp 982 44
all 983
imp 984 44
spec 983 1 330
+ 185 5
= 987 97
= 1 138
refl 25
law 990
subst 989 25 5 330 991
subst 177 5 25 992 450
= 987 1
+ 116 37
s 25
s 138
= 1 997
= 997 1
+ 37 116
+ 5 57
+ 1001 116
= 1002 1
+ 1 345
= 950 653
spec 29 1 330
spec 28 116 1006
spec 1005 17 1007
+ 1 174
+ 5 343
= 1010 8
refl 1009
law 1012
subst 1011 174 345 350 1013
+ 1001 1
= 1015 956
spec 23 1 330
spec 22 17 1017
spec 1016 116 1018
subst 1003 1009 1004 1014 1019
subst 1003 1004 995 1008 1020
s 37
= 1 1002
+ 37 0
s 1024
+ 1001 0
s 1026
= 1027 97
add0 37
law 1029
refl 1025
law 1031
subst 1028 1024 37 1030 1032
addS 37 0
law 1034
subst 1003 1025 1022 1033 1035
refl 1000
law 1037
subst 1023 1000 1022 1036 1038
= 997 97
spec 348 1 349
refl 996
law 1042
subst 1040 25 37 1041 1043
subst 999 1022 1000 1039 1044
subst 999 1000 995 1021 1045
subst 998 996 995 1046 1043
+ 645 5
= 1048 1
+ 116 138
= 1050 117
refl 924
law 1052
subst 1051 25 37 1041 1053
= 646 599
spec 655 17 656
spec 1055 1 1056
subst 1049 924 995 1054 1057
= 987 13
refl 73
law 1060
subst 1059 72 345 368 1061
subst 994 923 995 1058 1062
subst 994 995 996 1047 1063
subst 988 25 5 993 1064
mp 74 986 1065
intro 1066
mp 985 330 1067
intro 1068
gen 1069
mp 52 330 1070
intro 1071
dne 1072
intro 1073
gen 1074
gen 1075
mp 80 981 1076
intro 1077
= 131 17
imp 1079 44
all 1080
imp 1081 44
= 403 57
imp 1083 44
all 1084
imp 1085 44
+ 130 8
= 1087 17
spec 1084 8 330
+ 132 18
= 1090 1
subst 453 58 17 330 459
subst 396 17 58 1092 425
= 1090 13
= 1 130
+ 132 17
= 1 1096
refl 452
law 1098
subst 1097 452 57 330 1099
refl 57
law 1101
subst 1095 57 452 1100 1102
+ 1 433
+ 452 1
+ 1096 5
= 1 1106
= 1106 1
+ 433 1
+ 17 132
+ 1110 5
= 1111 1
+ 5 454
spec 958 1 959
spec 27 130 1114
+ 5 131
+ 132 5
+ 17 1117
= 1118 25
+ 1 132
= 403 1120
spec 15 130 330
spec 1121 1 1122
refl 1116
law 1124
subst 1119 131 454 1123 1125
+ 1110 1
+ 17 403
= 1127 1128
+ 138 1
= 1130 955
all 1131
spec 23 5 330
spec 1132 130 1133
spec 1129 1 1134
subst 1112 1116 1113 1126 1135
subst 1112 1113 1104 1115 1136
= 1106 13
spec 1121 5 1122
refl 1105
law 1140
subst 1138 452 433 1139 1141
subst 1108 1109 1104 1137 1142
subst 1107 1105 1104 1143 1141
+ 130 13
+ 5 17
+ 132 1146
= 1147 1
+ 1 452
+ 5 1096
= 1150 8
refl 1149
law 1152
subst 1151 452 433 1139 1153
+ 269 8
+ 269 1
+ 5 1156
= 1155 1157
all 1158
spec 29 130 330
spec 1159 1 1160
spec 610 5 1161
subst 1148 1149 1104 1154 1162
= 1090 403
refl 1087
law 1165
subst 1164 8 13 919 1166
subst 1091 1145 1104 1163 1167
subst 1091 1104 1105 1144 1168
subst 1094 452 57 1103 1169
subst 1091 58 17 1093 1170
mp 1088 1089 1171
intro 1172
mp 1086 330 1173
intro 1174
gen 1175
mp 61 330 1176
intro 1177
dne 1178
mp 1082 330 1179
intro 1180
gen 1181
mp 61 330 1182
intro 1183
dne 1184
intro 1185
intro 1186
gen 1187
gen 1188
gen 1189
mp 71 1078 1190
intro 1191
= 625 1
spec 51 0 330
= 352 1
subst 1195 5 1 330 906
mp 1193 1194 1196
intro 1197
intro 1198
gen 1199
gen 1200
mp 56 1192 1201
intro 1202
spec 45 1 330
spec 3 1 330
mp 3 1204 1205
intro 1206
gen 1207
mp 48 1203 1208
intro 1209
= 58 25
= 57 17
imp 1211 1212
= 131 8
= 130 5
imp 1214 1215
all 1216
spec 35 17 330
spec 1217 5 1218
spec 1213 1 1219
= 138 1
= 1001 1
spec 14 5 618
subst 1222 13 8 1223 330
subst 1221 37 8 1224 1041
mp 31 1220 1225
intro 1226
gen 1227
gen 1228
gen 1229
mp 42 1210 1230
intro 1231
+ 17 97
= 1233 886
imp 1234 32
imp 33 1235
all 1236
= 625 623
imp 1238 49
ind 33
subst 1195 623 1 629 330
subst 545 625 1 1241 909
intro 1242
mp 1239 1240 1243
= 996 9
inj 25 8
law 1246
+ 57 6
= 1248 1
addS 5 1
law 1250
subst 1249 886 9 1251 330
= 1 1248
addS 17 1
law 1254
refl 1233
law 1256
subst 1253 1233 996 1255 1257
subst 999 1233 9 1252 1258
mp 1245 1247 1259
mp 31 330 1260
intro 1261
intro 1262
gen 1263
mp 1237 1244 1264
gen 1265
gen 1266
mp 36 1232 1267
intro 1268
+ 57 18
= 1270 1
+ 57 17
+ 1272 5
= 1273 1
+ 1146 1
+ 17 57
+ 1276 1
+ 17 58
= 1277 1278
spec 1132 17 1133
spec 1279 1 1280
= 1273 13
spec 348 5 349
refl 19
law 1284
subst 1282 18 1146 1283 1285
subst 1274 1275 26 1281 1286
= 1 1273
+ 1272 1
+ 57 25
= 1289 1290
= 1105 1087
all 1292
spec 23 17 330
spec 1293 5 1294
spec 1291 1 1295
subst 1288 19 20 1296 1285
subst 1271 19 26 1287 1297
gen 1298
gen 1299
gen 1300
mp 30 1269 1301
intro 1302
+ 18 97
+ 17 886
= 1304 1305
imp 21 1306
all 1307
+ 8 0
+ 5 623
= 1309 1310
ind 21
+ 18 0
= 1313 1
= 18 25
= 1 625
refl 623
law 1317
subst 1316 623 1 629 1318
refl 8
law 1320
subst 1315 1 623 1319 1321
add0 8
law 1323
subst 1314 8 1310 1322 1324
mp 1311 1312 1325
+ 1272 6
= 1327 1
s 19
s 1273
= 1330 1
s 20
s 1270
= 1333 1
+ 17 9
s 18
+ 57 1336
= 1337 58
= 1 900
subst 1339 886 9 1251 965
refl 1335
law 1341
subst 1338 9 886 1340 1342
= 1 1337
addS 17 8
law 1345
subst 1344 1335 1332 1346 1342
subst 1334 1335 1305 1343 1347
= 1330 97
refl 1329
law 1350
subst 1349 19 20 330 1351
subst 1331 1332 1305 1348 1352
addS 18 1
law 1354
subst 1328 1329 1305 1353 1355
intro 1356
gen 1357
mp 1308 1326 1358
gen 1359
gen 1360
mp 24 1303 1361
intro 1362
+ 97 5
= 886 1364
imp 14 1365
all 1366
= 623 2
ind 14
+ 0 5
= 1 1370
refl 2
law 1372
subst 1371 2 1 1205 1373
subst 1193 1 2 1374 629
mp 1368 1369 1375
= 1336 1
s 13
+ 6 17
= 1 1379
spec 11 1 330
spec 10 5 1381
refl 1364
law 1383
subst 1380 1364 1378 1382 1384
= 1336 97
refl 9
law 1387
subst 1386 8 13 330 1388
subst 1377 1378 1364 1385 1389
subst 901 9 1364 1390 1251
intro 1391
gen 1392
mp 1367 1376 1393
gen 1394
mp 16 1363 1395
intro 1396
+ 6 97
s 886
= 1398 1399
imp 10 1400
all 1401
+ 97 0
= 1403 624
ind 10
+ 6 0
= 1406 1
subst 817 1 623 1319 842
add0 97
law 1409
subst 1407 97 624 1408 1410
mp 1404 1405 1411
+ 72 6
= 1413 1
s 7
s 902
= 1416 1
s 9
s 1336
= 1419 97
refl 1418
law 1421
subst 1420 9 886 1340 1422
= 1416 97
refl 1415
law 1425
subst 1424 7 9 330 1426
subst 1417 1418 1399 1423 1427
addS 6 1
law 1429
subst 1414 1415 1399 1428 1430
intro 1431
gen 1432
mp 1402 1412 1433
gen 1434
mp 12 1397 1435
intro 1436
+ 0 97
= 1438 97
imp 3 1439
all 1440
+ 0 0
= 1442 0
ind 3
add0 0
law 1445
mp 1443 1444 1446
+ 0 6
= 1448 1
s 2
s 1370
= 1451 97
refl 1450
law 1453
subst 1452 2 1 330 1454
addS 0 1
law 1456
subst 1449 1450 97 1455 1457
intro 1458
gen 1459
mp 1441 1447 1460
mp 4 1437 1461"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 18
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 18 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → (((n1 = (Nat.succ 0)) → ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ n0)) + n3) = (Nat.succ 0)) → False)) → False) → (((n1 = 0) → ((n2 = 0) → False)) → False)) → False)) → False) → (((n1 = (Nat.succ 0)) → ((n2 = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((n1 = (Nat.succ 0)) ∧ (((Nat.succ 0) + n2) = (Nat.succ n0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ n0)) + n3) = (Nat.succ 0))) → ((n1 = 0) ∧ (n2 = 0)))) → ((n1 = (Nat.succ 0)) ∧ (n2 = n0)))))) :=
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
