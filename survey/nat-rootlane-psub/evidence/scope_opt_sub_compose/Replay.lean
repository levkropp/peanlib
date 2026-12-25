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
  peanis_table% "v n8
v n0
+ 0 1
v n9
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
z
s 10
= 9 11
v n7
v n4
+ 13 14
= 15 0
imp 16 5
imp 12 17
imp 18 5
imp 8 19
s 3
+ 21 1
= 22 0
imp 23 5
all 24
imp 25 5
= 9 10
= 14 10
imp 28 5
imp 27 29
imp 30 5
imp 26 31
imp 32 5
imp 20 33
imp 34 5
+ 13 1
= 36 9
imp 37 5
all 38
imp 39 5
v n3
= 41 11
v n6
v n2
+ 43 44
= 45 14
imp 46 5
imp 42 47
imp 48 5
imp 40 49
s 9
+ 51 1
= 52 13
imp 53 5
all 54
imp 55 5
= 41 10
= 44 10
imp 58 5
imp 57 59
imp 60 5
imp 56 61
imp 62 5
imp 50 63
imp 64 5
+ 0 13
+ 66 1
= 67 3
imp 68 5
all 69
imp 70 5
v n1
= 72 11
+ 13 43
+ 74 1
= 75 0
imp 76 5
imp 73 77
imp 78 5
imp 71 79
= 22 66
imp 81 5
all 82
imp 83 5
= 72 10
= 1 10
imp 86 5
imp 85 87
imp 88 5
imp 84 89
imp 90 5
imp 80 91
imp 92 5
imp 27 89
= 72 41
= 1 44
imp 96 5
imp 95 97
imp 98 5
imp 12 99
imp 100 5
imp 94 101
imp 102 5
imp 93 103
imp 65 104
imp 35 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112
all 113
all 114"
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
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
v n4
+ 77 1
= 78 62
imp 79 44
all 80
imp 81 44
+ 77 17
+ 83 1
+ 62 5
= 84 85
imp 86 44
all 87
imp 88 44
imp 58 89
imp 82 90
all 91
all 92
all 93
all 94
s 17
+ 96 1
= 97 6
imp 98 44
all 99
imp 100 44
imp 58 101
all 102
all 103
= 7 5
imp 105 44
all 106
imp 107 44
imp 108 44
all 109
= 97 5
imp 111 44
all 112
imp 113 44
imp 54 44
imp 114 115
all 116
all 117
= 1 0
imp 119 44
s 1
= 5 121
imp 122 44
all 123
imp 124 44
imp 120 125
all 126
imp 58 44
= 8 17
imp 129 44
all 130
imp 131 44
imp 128 132
all 133
all 134
imp 115 114
imp 58 136
all 137
all 138
s 0
+ 140 1
= 141 6
imp 142 44
all 143
imp 144 44
all 145
= 7 17
imp 147 44
all 148
imp 149 44
imp 128 150
all 151
all 152
imp 114 44
imp 154 132
all 155
all 156
= 63 77
imp 158 44
all 159
imp 160 44
= 5 140
= 25 62
imp 163 44
imp 162 164
imp 165 44
imp 161 166
s 77
+ 168 1
= 169 62
imp 170 44
all 171
imp 172 44
= 5 0
imp 174 120
imp 175 44
imp 173 176
imp 177 44
imp 167 178
imp 179 44
imp 174 173
imp 173 174
imp 182 44
imp 181 183
imp 184 44
imp 180 185
all 186
all 187
all 188
all 189
v n5
= 78 191
imp 192 44
all 193
imp 194 44
= 17 140
= 85 77
imp 197 44
imp 196 198
imp 199 44
imp 195 200
s 191
+ 202 1
= 203 77
imp 204 44
all 205
imp 206 44
= 17 0
imp 174 44
imp 208 209
imp 210 44
imp 207 211
imp 212 44
imp 201 213
imp 214 44
imp 196 115
imp 216 44
+ 1 62
= 218 77
imp 217 219
imp 219 217
imp 221 44
imp 220 222
imp 223 44
imp 215 224
all 225
all 226
all 227
all 228
all 229
s 83
+ 231 1
= 232 85
imp 233 44
all 234
imp 235 44
imp 58 236
imp 173 237
all 238
all 239
all 240
all 241
= 191 140
= 5 62
= 1 17
imp 245 44
imp 244 246
imp 247 44
imp 243 248
= 191 0
imp 250 176
hyp
v n9
s 253
+ 254 1
v n8
v n7
+ 256 257
= 255 258
imp 259 44
all 260
imp 261 44
+ 258 1
= 263 253
imp 264 44
all 265
imp 266 44
v n6
+ 257 268
+ 269 1
= 270 256
imp 271 44
imp 162 272
imp 273 44
imp 267 274
imp 262 176
imp 276 44
imp 275 277
mp 276 252 252
intro 279
intro 280
mp 278 252 281
intro 282
dne 283
+ 256 1
= 285 258
imp 286 44
all 287
imp 288 44
= 255 256
imp 290 44
all 291
imp 292 44
v n10
s 294
+ 295 1
= 296 253
imp 297 44
all 298
imp 299 44
+ 253 1
= 301 5
imp 302 44
all 303
imp 304 44
= 296 5
imp 306 44
all 307
imp 308 44
imp 305 309
imp 300 310
v n11
s 312
+ 313 1
= 314 17
imp 315 44
all 316
imp 317 44
= 314 5
imp 319 44
all 320
imp 321 44
imp 58 322
imp 318 323
all 324
s 256
spec 75 326 252
spec 325 257 327
spec 311 269 328
imp 250 293
imp 293 250
imp 331 44
imp 330 332
= 285 253
imp 334 44
all 335
imp 336 44
+ 257 77
= 338 256
imp 339 44
imp 243 340
imp 341 44
imp 337 342
= 77 0
imp 344 44
imp 250 345
imp 346 44
imp 293 347
imp 348 44
imp 343 349
imp 350 44
= 301 294
imp 352 44
all 353
imp 354 44
= 268 140
imp 356 335
imp 357 44
imp 355 358
= 268 0
imp 360 120
imp 361 44
imp 300 362
imp 363 44
imp 359 364
imp 365 44
imp 360 300
imp 300 360
imp 368 44
imp 367 369
imp 370 44
imp 366 371
+ 294 1
= 373 312
imp 374 44
all 375
imp 376 44
imp 162 353
imp 378 44
imp 377 379
= 314 294
imp 381 44
all 382
imp 383 44
imp 384 176
imp 385 44
imp 380 386
imp 387 44
imp 174 384
imp 384 174
imp 390 44
imp 389 391
imp 392 44
imp 388 393
all 394
v n12
= 63 396
imp 397 44
all 398
imp 399 44
= 25 312
imp 401 44
imp 162 402
imp 403 44
imp 400 404
s 396
+ 406 1
= 407 62
imp 408 44
all 409
imp 410 44
imp 411 176
imp 412 44
imp 405 413
imp 414 44
imp 174 411
imp 411 174
imp 417 44
imp 416 418
imp 419 44
imp 415 420
all 421
all 422
spec 189 256 252
spec 423 257 424
spec 395 191 425
spec 372 77 426
mp 351 427 252
mp 330 252 252
intro 429
intro 430
mp 333 428 431
intro 432
dne 433
mp 250 434 252
mp 293 329 435
= 269 269
spec 287 268 252
refl 269
law 439
mp 437 438 440
intro 441
mp 289 436 442
mp 262 284 443
intro 444
mp 251 252 445
= 256 338
+ 257 1
= 448 191
imp 449 44
all 450
imp 451 44
imp 452 44
= 203 257
imp 454 44
all 455
imp 456 44
= 17 1
= 1 77
= 62 0
imp 208 44
imp 460 461
= 62 140
+ 268 17
= 464 77
imp 465 44
imp 463 466
imp 467 44
imp 452 468
imp 462 44
imp 457 470
imp 471 44
imp 469 472
mp 471 252 252
intro 474
intro 475
mp 473 252 476
intro 477
dne 478
mp 457 479 252
mp 460 252 252
intro 481
intro 482
mp 462 480 483
intro 484
dne 485
refl 62
law 487
subst 459 62 0 486 488
mp 262 284 252
mp 174 252 252
intro 491
intro 492
mp 175 490 493
intro 494
dne 495
subst 458 0 62 489 496
mp 244 252 497
= 1 62
mp 208 252 252
intro 500
intro 501
mp 462 480 502
intro 503
dne 504
refl 17
law 506
subst 499 17 0 505 507
mp 119 252 252
intro 509
intro 510
mp 175 490 511
intro 512
dne 513
subst 54 0 17 508 514
mp 245 498 515
intro 516
intro 517
+ 253 256
= 7 519
imp 520 44
all 521
imp 522 44
= 1 253
refl 256
law 525
subst 524 256 338 252 526
+ 191 256
s 528
+ 529 1
= 530 258
imp 531 44
all 532
imp 533 44
+ 256 191
s 535
+ 536 1
= 537 529
imp 538 44
all 539
imp 540 44
+ 253 268
s 542
+ 543 1
+ 268 253
s 545
= 544 546
imp 547 44
all 548
imp 549 44
+ 546 1
= 551 5
imp 552 44
all 553
imp 554 44
= 544 5
imp 556 44
all 557
imp 558 44
imp 555 559
imp 550 560
+ 294 257
s 562
+ 563 1
= 564 17
imp 565 44
all 566
imp 567 44
= 564 5
imp 569 44
all 570
imp 571 44
imp 58 572
imp 568 573
all 574
+ 77 257
s 576
s 338
spec 75 578 252
spec 575 577 579
spec 561 269 580
= 578 577
= 536 1
imp 583 559
spec 60 578 252
spec 584 577 585
+ 140 576
= 1 529
= 529 1
+ 576 140
+ 528 140
= 591 1
+ 140 257
+ 77 593
+ 191 141
+ 191 1
+ 140 596
= 595 597
+ 268 8
+ 268 1
+ 5 600
= 599 601
all 602
spec 29 77 252
spec 603 140 604
spec 598 257 605
+ 257 140
+ 77 607
+ 256 140
+ 191 609
= 610 596
+ 1 256
= 285 612
spec 15 257 252
spec 613 140 614
refl 608
law 616
subst 611 607 593 615 617
+ 528 1
+ 191 285
= 619 620
+ 268 5
+ 622 1
= 623 599
all 624
spec 23 77 252
spec 625 257 626
spec 621 140 627
subst 592 608 594 618 628
subst 592 594 587 606 629
= 1 591
+ 576 0
s 632
+ 528 0
s 634
= 635 121
add0 576
law 637
refl 633
law 639
subst 636 632 576 638 640
addS 576 0
law 642
subst 592 633 577 641 643
refl 590
law 645
subst 631 590 577 644 646
subst 589 590 587 630 647
refl 577
law 649
subst 588 577 587 648 650
= 536 121
spec 613 77 614
refl 578
law 654
subst 652 338 576 653 655
subst 583 577 590 647 656
subst 583 590 587 630 657
subst 583 587 577 651 658
mp 582 586 659
mp 541 581 660
+ 257 256
+ 662 1
= 663 258
imp 664 44
all 665
imp 666 44
= 530 662
imp 668 44
all 669
imp 670 44
+ 256 253
= 551 672
imp 673 44
all 674
imp 675 44
+ 672 1
= 677 5
imp 678 44
all 679
imp 680 44
imp 681 555
imp 676 682
+ 257 294
s 684
+ 685 1
= 686 17
imp 687 44
all 688
imp 689 44
= 686 5
imp 691 44
all 692
imp 693 44
imp 58 694
imp 690 695
all 696
+ 268 257
spec 75 577 252
spec 697 698 699
spec 683 269 700
= 285 256
imp 702 44
all 703
imp 704 44
s 268
+ 706 1
= 707 256
imp 708 44
all 709
imp 710 44
+ 256 5
= 551 712
imp 713 44
all 714
imp 715 44
imp 305 716
imp 711 717
s 257
+ 719 1
= 720 253
imp 721 44
all 722
imp 723 44
+ 257 17
s 725
+ 726 1
+ 253 5
= 727 728
imp 729 44
all 730
imp 731 44
imp 58 732
imp 724 733
all 734
+ 326 1
= 736 62
imp 737 44
all 738
imp 739 44
+ 256 17
s 741
+ 742 1
= 743 85
imp 744 44
all 745
imp 746 44
imp 58 747
imp 740 748
all 749
all 750
spec 241 77 252
spec 751 268 752
spec 735 257 753
spec 718 257 754
mp 457 755 252
spec 47 257 252
mp 705 756 757
mp 671 701 758
= 698 269
= 662 1
imp 761 681
spec 60 698 252
spec 762 269 763
= 1 258
spec 613 268 614
subst 765 269 698 766 440
mp 760 764 767
mp 667 759 768
mp 534 661 769
subst 523 338 256 527 770
mp 262 518 771
intro 772
= 285 5
imp 774 44
all 775
imp 776 44
imp 777 44
= 7 256
imp 779 44
all 780
imp 781 44
imp 778 782
spec 152 268 252
spec 783 77 784
mp 453 785 252
mp 457 773 786
mp 248 252 787
intro 788
mp 469 252 252
intro 790
intro 791
mp 473 252 792
intro 793
dne 794
mp 452 795 252
mp 463 252 252
intro 797
intro 798
mp 467 796 799
intro 800
dne 801
subst 459 62 140 802 488
mp 275 252 252
intro 804
intro 805
mp 278 252 806
intro 807
dne 808
mp 267 809 252
mp 162 252 252
intro 811
intro 812
mp 273 810 813
intro 814
dne 815
subst 458 140 62 803 816
mp 244 252 817
+ 269 17
= 270 819
= 13 218
imp 821 244
spec 41 1 252
spec 40 17 823
spec 822 269 824
+ 258 5
= 826 1
+ 258 62
= 1 828
= 828 1
+ 257 464
+ 257 62
+ 256 832
= 833 1
= 833 285
mp 465 252 252
intro 836
intro 837
mp 467 796 838
intro 839
dne 840
refl 831
law 842
subst 835 464 77 841 843
subst 834 338 256 527 844
+ 17 698
= 1 833
+ 17 268
+ 257 848
+ 62 257
+ 256 850
= 851 1
+ 17 269
+ 62 258
= 854 63
refl 853
law 856
subst 855 269 698 766 857
+ 256 63
+ 62 285
= 859 860
+ 253 8
+ 5 301
= 862 863
all 864
spec 29 257 252
spec 865 17 866
spec 861 268 867
subst 852 853 846 858 868
+ 1 257
= 448 870
spec 15 268 252
spec 871 17 872
subst 835 464 848 873 843
subst 834 849 846 869 874
subst 847 831 846 875 843
+ 698 17
+ 662 62
= 878 1
+ 17 257
+ 268 880
+ 257 63
+ 62 448
= 882 883
+ 256 8
+ 5 285
= 885 886
all 887
spec 29 268 252
spec 888 17 889
spec 884 257 890
+ 268 725
+ 256 62
+ 257 893
= 894 448
spec 613 17 614
refl 892
law 897
subst 895 725 880 896 898
+ 257 285
= 663 900
+ 712 1
= 902 885
all 903
spec 23 268 252
spec 904 257 905
spec 901 17 906
subst 879 892 881 899 907
subst 879 881 846 891 908
= 828 218
refl 819
law 911
subst 910 269 698 766 912
subst 830 877 846 909 913
subst 830 846 831 876 914
subst 830 831 256 845 915
subst 829 819 256 916 912
mp 271 252 252
intro 918
intro 919
mp 273 810 920
intro 921
dne 922
subst 827 256 819 917 923
mp 820 825 924
mp 245 818 925
intro 926
intro 927
= 819 256
spec 265 17 252
mp 929 930 916
intro 931
mp 267 928 932
mp 248 252 933
intro 934
mp 453 789 935
intro 936
dne 937
intro 938
= 253 1
= 1 535
refl 338
law 942
subst 941 338 576 653 943
= 1 528
= 77 77
imp 946 44
imp 243 947
imp 948 44
= 576 256
imp 949 950
imp 950 949
imp 952 44
imp 951 953
= 535 253
imp 955 44
imp 356 956
imp 957 44
imp 355 958
imp 250 44
imp 360 960
imp 961 44
imp 300 962
imp 963 44
imp 959 964
imp 965 44
= 191 1
imp 967 44
imp 356 968
imp 969 44
= 612 253
imp 970 971
imp 971 970
imp 973 44
imp 972 974
imp 975 44
imp 966 976
= 257 140
= 728 294
imp 979 44
imp 978 980
imp 981 44
imp 377 982
= 257 0
imp 984 209
imp 985 44
imp 384 986
imp 987 44
imp 983 988
imp 989 44
imp 978 115
imp 991 44
+ 1 253
= 993 294
imp 992 994
imp 994 992
imp 996 44
imp 995 997
imp 998 44
imp 990 999
all 1000
+ 312 1
= 1002 396
imp 1003 44
all 1004
imp 1005 44
+ 294 5
= 1007 312
imp 1008 44
imp 196 1009
imp 1010 44
imp 1006 1011
= 407 312
imp 1013 44
all 1014
imp 1015 44
imp 1016 211
imp 1017 44
imp 1012 1018
imp 1019 44
+ 1 294
= 1021 312
imp 217 1022
imp 1022 217
imp 1024 44
imp 1023 1025
imp 1026 44
imp 1020 1027
all 1028
all 1029
v n13
= 78 1031
imp 1032 44
all 1033
imp 1034 44
= 85 396
imp 1036 44
imp 196 1037
imp 1038 44
imp 1035 1039
s 1031
+ 1041 1
= 1042 77
imp 1043 44
all 1044
imp 1045 44
imp 1046 211
imp 1047 44
imp 1040 1048
imp 1049 44
= 218 396
imp 217 1051
imp 1051 217
imp 1053 44
imp 1052 1054
imp 1055 44
imp 1050 1056
all 1057
all 1058
all 1059
spec 229 256 252
spec 1060 257 1061
spec 1030 191 1062
spec 1001 77 1063
spec 977 77 1064
mp 351 1065 252
mp 951 252 252
intro 1067
intro 1068
mp 954 1066 1069
intro 1070
dne 1071
mp 243 252 252
refl 77
law 1074
mp 946 1073 1075
intro 1076
mp 949 1072 1077
refl 576
law 1079
subst 945 576 256 1078 1080
subst 940 576 338 944 1081
mp 447 939 1082
intro 1083
mp 249 446 1084
intro 1085
intro 1086
intro 1087
intro 1088
gen 1089
gen 1090
gen 1091
gen 1092
gen 1093
gen 1094
gen 1095
gen 1096
gen 1097
intro 1098
+ 168 17
+ 1100 1
= 1101 85
imp 1102 44
all 1103
imp 1104 44
= 232 1100
imp 1106 44
all 1107
imp 1108 44
+ 191 62
s 1110
+ 1111 1
+ 202 62
= 1112 1113
imp 1114 44
all 1115
imp 1116 44
+ 1113 1
= 1118 5
imp 1119 44
all 1120
imp 1121 44
= 1112 5
imp 1123 44
all 1124
imp 1125 44
imp 1122 1126
imp 1117 1127
+ 268 77
s 1129
+ 1130 1
= 1131 17
imp 1132 44
all 1133
imp 1134 44
= 1131 5
imp 1136 44
all 1137
imp 1138 44
imp 58 1139
imp 1135 1140
all 1141
s 62
+ 1143 5
s 85
spec 75 1145 252
spec 1142 1144 1146
spec 1128 25 1147
= 1145 1144
= 231 1
imp 1150 1126
spec 60 1145 252
spec 1151 1144 1152
= 1 1100
s 78
= 169 1155
spec 11 62 252
spec 1156 5 1157
refl 1144
law 1159
subst 1154 1144 1145 1158 1160
mp 1149 1153 1161
mp 1109 1148 1162
+ 77 5
= 1118 1164
imp 1165 44
all 1166
imp 1167 44
imp 71 1168
imp 207 1169
= 707 191
imp 1171 44
all 1172
imp 1173 44
+ 706 17
+ 1175 1
+ 191 5
= 1176 1177
imp 1178 44
all 1179
imp 1180 44
imp 58 1181
imp 1174 1182
all 1183
= 720 62
imp 1185 44
all 1186
imp 1187 44
+ 719 17
+ 1189 1
= 1190 85
imp 1191 44
all 1192
imp 1193 44
imp 58 1194
imp 1188 1195
all 1196
all 1197
spec 94 1143 252
spec 1198 17 1199
spec 1184 5 1200
spec 1170 1 1201
mp 173 1202 252
mp 58 1203 252
mp 1105 1163 1204
intro 1205
intro 1206
gen 1207
gen 1208
gen 1209
gen 1210
mp 242 1099 1211
intro 1212
imp 195 44
= 0 140
= 141 140
imp 1216 44
all 1217
imp 1218 44
= 141 5
imp 1220 44
all 1221
imp 1222 44
= 0 1
imp 1224 44
imp 1223 1225
spec 117 0 252
spec 1226 140 1227
spec 145 0 252
mp 1219 1228 1229
mp 212 252 252
intro 1231
intro 1232
mp 214 252 1233
intro 1234
dne 1235
= 596 5
imp 1237 44
all 1238
imp 1239 44
imp 1240 44
= 7 191
imp 1242 44
all 1243
imp 1244 44
imp 1241 1245
spec 152 62 252
spec 1246 77 1247
mp 1214 1248 252
mp 207 1236 1249
mp 210 1250 502
intro 1251
dne 1252
subst 499 17 0 1253 507
subst 1224 17 140 252 1254
mp 1215 1230 1255
intro 1256
dne 1257
mp 219 252 1258
intro 1259
+ 5 77
= 1261 1
mp 201 252 252
intro 1263
intro 1264
mp 214 252 1265
intro 1266
dne 1267
mp 195 1268 252
mp 197 252 252
intro 1270
intro 1271
mp 199 1269 1272
intro 1273
dne 1274
= 1261 78
refl 5
law 1277
subst 245 5 1 252 1278
= 1 1164
+ 1 77
= 78 1281
spec 15 62 252
spec 1282 1 1283
refl 63
law 1285
subst 1280 63 218 1284 1286
subst 1276 1 5 1279 1287
subst 1262 85 77 1275 1288
mp 219 252 1289
intro 1290
mp 1214 1260 1291
intro 1292
dne 1293
intro 1294
mp 54 252 252
intro 1296
intro 1297
mp 216 252 1298
intro 1299
dne 1300
mp 54 1295 1301
intro 1302
mp 196 252 252
intro 1304
intro 1305
mp 216 252 1306
intro 1307
dne 1308
mp 196 1303 1309
intro 1310
mp 217 1311 252
intro 1312
mp 220 252 1313
mp 199 1269 1306
intro 1315
dne 1316
mp 196 252 1317
= 85 63
= 218 13
= 62 5
imp 1320 1321
all 1322
spec 41 5 252
spec 1323 1 1324
spec 39 62 1325
= 83 1
= 1 1261
refl 218
law 1329
subst 1328 218 77 252 1330
subst 967 218 63 1287 1331
subst 1327 77 63 1332 1275
mp 1319 1326 1333
mp 54 1318 1334
intro 1335
intro 1336
spec 193 1 252
= 1164 1
subst 1339 218 77 252 1284
mp 158 1338 1340
intro 1341
mp 195 1337 1342
intro 1343
mp 221 1314 1344
intro 1345
intro 1346
gen 1347
gen 1348
gen 1349
gen 1350
gen 1351
mp 230 1213 1352
intro 1353
imp 173 44
mp 167 252 252
intro 1356
intro 1357
mp 179 252 1358
intro 1359
dne 1360
= 203 5
imp 1362 44
all 1363
imp 1364 44
imp 1365 44
= 8 191
imp 1367 44
all 1368
imp 1369 44
imp 1366 1370
spec 156 62 252
spec 1371 17 1372
mp 1355 1373 252
mp 161 1361 1374
mp 165 1375 813
intro 1376
dne 1377
subst 245 5 0 252 1278
subst 1224 5 140 1378 1379
mp 1215 1230 1380
intro 1381
dne 1382
mp 173 252 1383
intro 1384
mp 173 252 252
intro 1386
mp 1355 1385 1387
intro 1388
dne 1389
intro 1390
mp 181 252 1391
mp 177 252 252
intro 1393
intro 1394
mp 179 252 1395
intro 1396
dne 1397
mp 173 1398 252
mp 175 1399 493
intro 1400
dne 1401
intro 1402
mp 182 1392 1403
intro 1404
intro 1405
gen 1406
gen 1407
gen 1408
gen 1409
mp 190 1354 1410
intro 1411
imp 132 44
spec 152 1 252
spec 151 5 1414
mp 1413 1415 252
mp 114 252 1416
intro 1417
dne 1418
intro 1419
gen 1420
gen 1421
mp 157 1412 1422
intro 1423
= 1 5
imp 1425 44
spec 138 1 252
spec 137 5 1427
imp 71 44
= 8 62
imp 1430 44
all 1431
imp 1432 44
imp 1429 1433
spec 134 5 252
spec 1434 1 1435
mp 128 1436 252
mp 132 1428 1437
imp 458 71
spec 60 5 252
spec 1439 1 1440
refl 1
law 1442
subst 1425 1 5 252 1443
mp 54 1441 1444
mp 58 252 1445
intro 1446
mp 1426 1438 1447
intro 1448
gen 1449
gen 1450
mp 153 1424 1451
intro 1452
imp 52 145
spec 103 0 252
spec 1454 1 1455
spec 52 1 252
mp 52 1456 1457
gen 1458
mp 146 1453 1459
intro 1460
+ 1143 1
= 1462 17
imp 1463 44
all 1464
imp 1465 44
spec 126 1 252
mp 120 1467 252
spec 171 1 252
+ 168 5
= 1470 1
= 1 83
refl 85
law 1473
subst 1472 85 17 252 1474
subst 499 17 85 1475 507
= 1470 78
subst 245 5 121 252 1278
+ 140 218
+ 62 121
+ 77 6
= 1 1481
= 1481 1
+ 62 141
+ 140 5
+ 77 1485
= 1486 1
+ 140 63
+ 140 1164
= 1489 141
refl 1488
law 1491
subst 1490 63 218 1284 1492
+ 77 141
+ 140 78
= 1494 1495
+ 191 8
+ 5 596
= 1497 1498
all 1499
spec 29 62 252
spec 1500 140 1501
spec 1496 1 1502
subst 1487 1488 1479 1493 1503
= 1481 78
= 6 1
+ 1 140
spec 15 1 252
spec 14 140 1508
+ 5 140
= 1 1510
= 1510 1
+ 1 0
s 1513
+ 5 0
s 1515
= 1516 121
add0 1
law 1518
refl 1514
law 1520
subst 1517 1513 1 1519 1521
addS 1 0
law 1523
subst 1512 1514 121 1522 1524
refl 1507
law 1526
subst 1511 1507 121 1525 1527
subst 1506 1507 141 1509 1528
refl 1480
law 1530
subst 1505 121 141 1529 1531
subst 1483 1484 1479 1504 1532
subst 1482 1480 1479 1533 1531
+ 140 62
+ 1535 1
+ 140 77
+ 1537 5
= 1538 1
+ 1537 1
= 1540 1495
+ 1485 1
+ 140 8
= 1542 1543
all 1544
spec 23 140 252
spec 1545 62 1546
spec 1541 1 1547
subst 1539 1488 1479 1493 1548
= 1470 13
= 168 1
+ 62 140
spec 1282 140 1283
+ 77 140
= 1 1554
= 1554 1
+ 62 0
s 1557
+ 77 0
s 1559
= 1560 121
add0 62
law 1562
refl 1558
law 1564
subst 1561 1557 62 1563 1565
addS 62 0
law 1567
subst 1556 1558 1143 1566 1568
refl 1552
law 1570
subst 1555 1552 1143 1569 1571
subst 1551 1552 1535 1553 1572
refl 1462
law 1574
subst 1550 1143 1535 1573 1575
subst 1471 1536 1479 1549 1576
subst 1471 1479 1480 1534 1577
subst 1477 121 5 1478 1578
subst 1471 85 17 1476 1579
mp 1463 1469 1580
intro 1581
mp 173 252 1582
intro 1583
gen 1584
mp 124 1468 1585
intro 1586
dne 1587
mp 1466 252 1588
intro 1589
= 62 1
= 62 63
subst 1425 1 0 252 1443
= 1 1557
+ 17 0
add0 17
law 1596
refl 1595
law 1598
subst 1594 1595 17 1597 1599
subst 1592 0 1 1593 1600
subst 1591 25 5 252 1601
mp 32 252 1602
intro 1603
dne 1604
mp 1466 252 1605
intro 1606
mp 120 1590 1607
intro 1608
dne 1609
mp 1466 252 1610
intro 1611
gen 1612
mp 57 252 1613
intro 1614
dne 1615
intro 1616
intro 1617
gen 1618
gen 1619
mp 139 1461 1620
intro 1621
= 8 96
imp 1623 44
all 1624
imp 1625 44
imp 154 1626
all 1627
imp 134 1628
all 1629
imp 52 44
= 8 0
imp 1632 44
all 1633
imp 1634 44
imp 1631 1635
all 1636
ind 134
mp 52 252 1457
intro 1639
dne 1640
intro 1641
gen 1642
mp 1637 1638 1643
= 25 1143
imp 1645 44
all 1646
imp 1647 44
= 8 168
imp 1649 44
all 1650
imp 1651 44
spec 103 1 252
spec 102 17 1653
= 78 5
imp 1655 44
all 1656
imp 1657 44
imp 1658 44
= 8 77
imp 1660 44
all 1661
imp 1662 44
imp 1659 1663
spec 1664 1 252
= 169 5
imp 1666 44
all 1667
imp 1668 44
= 169 6
imp 1670 44
all 1671
imp 1672 44
imp 1658 1673
spec 103 17 252
spec 1674 1 1675
mp 71 1676 252
subst 1669 121 5 1478 1677
mp 1466 252 1678
intro 1679
mp 1429 1665 1680
mp 1433 1654 1681
subst 1652 121 5 1478 1682
mp 1648 252 1683
intro 1684
gen 1685
mp 124 1468 1686
intro 1687
dne 1688
mp 1626 252 1689
intro 1690
= 8 1143
imp 1692 44
all 1693
imp 1694 44
spec 52 6 252
subst 1695 0 1 1593 1696
mp 1626 252 1697
intro 1698
mp 120 1691 1699
intro 1700
dne 1701
intro 1702
gen 1703
intro 1704
gen 1705
mp 1630 1644 1706
mp 135 1622 1707
intro 1708
= 121 0
imp 1710 44
= 6 121
imp 1712 44
all 1713
imp 1714 44
imp 1711 1715
imp 126 1716
all 1717
= 0 0
imp 1719 44
= 0 121
imp 1721 44
all 1722
imp 1723 44
imp 1720 1724
ind 126
refl 0
law 1727
mp 1719 252 1728
intro 1729
dne 1730
intro 1731
mp 1725 1726 1732
= 121 121
spec 1713 1 252
refl 121
law 1736
mp 1734 1735 1737
intro 1738
intro 1739
intro 1740
gen 1741
mp 1718 1733 1742
mp 127 1709 1743
intro 1744
= 97 17
imp 1746 44
all 1747
imp 1748 44
spec 109 5 252
= 1462 5
imp 1751 44
all 1752
imp 1753 44
imp 58 1754
imp 1466 1755
= 169 17
imp 1757 44
all 1758
imp 1759 44
imp 58 1669
imp 1760 1761
all 1762
spec 75 6 252
spec 1763 1 1764
spec 1756 5 1765
mp 114 1766 252
spec 60 1 252
spec 59 5 1768
mp 1425 1769 1279
mp 132 1767 1770
mp 1749 1750 1771
intro 1772
intro 1773
gen 1774
gen 1775
mp 118 1745 1776
intro 1777
nz 1
law 1779
+ 5 121
= 1781 1515
+ 1 6
= 1783 1513
= 6 0
imp 1784 1785
+ 1 96
= 1787 13
= 96 5
imp 1788 1789
all 1790
spec 41 121 252
spec 1791 0 1792
spec 1786 5 1793
+ 17 6
= 1795 1
+ 96 5
= 1797 1
= 1 1595
add0 5
law 1800
refl 1515
law 1802
subst 1799 1515 5 1801 1803
subst 1798 5 1515 1804 252
+ 140 13
= 1 1797
+ 140 17
+ 1808 5
= 1809 1
+ 140 18
= 1811 141
= 25 37
spec 15 5 252
spec 1813 1 1814
refl 1543
law 1816
subst 1812 8 13 1815 1817
+ 1808 1
+ 140 25
= 1819 1820
spec 1545 5 1546
spec 1821 1 1822
subst 1810 1543 1806 1818 1823
= 1797 13
= 96 1
spec 1813 140 1814
+ 17 140
= 1 1828
= 1828 1
s 1595
= 1831 121
refl 1516
law 1833
subst 1832 1515 5 1801 1834
addS 5 0
law 1836
subst 1830 1516 6 1835 1837
refl 1510
law 1839
subst 1829 1510 6 1838 1840
subst 1826 1510 1485 1827 1841
refl 7
law 1843
subst 1825 6 1485 1842 1844
subst 1798 1542 1806 1824 1845
subst 1807 7 1806 1846 1844
+ 5 141
+ 17 1485
= 1849 1
+ 17 141
= 1851 1820
+ 62 8
+ 5 63
= 1853 1854
all 1855
spec 29 5 252
spec 1856 140 1857
spec 1852 1 1858
subst 1850 1543 1806 1818 1859
= 1795 25
refl 1781
law 1862
subst 1861 121 141 1529 1863
subst 1796 1848 1806 1860 1864
subst 1796 1806 7 1847 1865
subst 1796 7 1515 1805 1866
mp 1782 1794 1867
mp 1710 1780 1868
mp 44 252 1869
intro 1870
gen 1871
mp 107 252 1872
intro 1873
dne 1874
intro 1875
gen 1876
mp 110 1778 1877
intro 1878
= 1462 96
imp 1880 44
all 1881
imp 1882 44
spec 1881 1 252
= 1144 121
= 1 85
refl 25
law 1887
subst 1886 25 5 252 1888
subst 245 5 25 1889 1278
= 1144 1
+ 140 37
s 25
= 1 1145
= 1145 1
+ 37 140
+ 5 62
+ 1897 140
= 1898 1
+ 1 1808
= 1848 1543
spec 29 1 252
spec 28 140 1902
spec 1901 17 1903
+ 1 1828
+ 5 1552
= 1906 8
= 63 218
spec 15 17 252
spec 1908 140 1909
refl 1905
law 1911
subst 1907 1828 1808 1910 1912
+ 1897 1
= 1914 1854
spec 23 1 252
spec 22 17 1916
spec 1915 140 1917
subst 1899 1905 1900 1913 1918
subst 1899 1900 1892 1904 1919
s 37
= 1 1898
+ 37 0
s 1923
+ 1897 0
s 1925
= 1926 121
add0 37
law 1928
refl 1924
law 1930
subst 1927 1923 37 1929 1931
addS 37 0
law 1933
subst 1899 1924 1921 1932 1934
refl 1896
law 1936
subst 1922 1896 1921 1935 1937
= 1145 121
spec 1908 1 1909
refl 1893
law 1941
subst 1939 25 37 1940 1942
subst 1895 1921 1896 1938 1943
subst 1895 1896 1892 1920 1944
subst 1894 1893 1892 1945 1942
+ 1535 5
= 1947 1
+ 140 85
= 1949 141
refl 1820
law 1951
subst 1950 25 37 1940 1952
= 1536 1488
spec 1545 17 1546
spec 1954 1 1955
subst 1948 1820 1892 1953 1956
= 1144 13
= 1143 1
= 1 1552
= 1552 1
= 1558 121
refl 1831
law 1963
subst 1962 1595 17 1597 1964
addS 17 0
law 1966
subst 1961 1831 96 1965 1967
refl 1828
law 1969
subst 1960 1828 96 1968 1970
subst 1959 1828 1808 1910 1971
refl 97
law 1973
subst 1958 96 1808 1972 1974
subst 1891 1819 1892 1957 1975
subst 1891 1892 1893 1946 1976
subst 1885 25 5 1890 1977
mp 98 1884 1978
intro 1979
mp 1883 252 1980
intro 1981
gen 1982
mp 57 252 1983
intro 1984
dne 1985
intro 1986
gen 1987
gen 1988
mp 104 1879 1989
intro 1990
+ 1110 1
= 1992 83
imp 1993 44
all 1994
imp 1995 44
+ 1129 1
= 1997 1110
imp 1998 44
all 1999
imp 2000 44
+ 1110 8
= 2002 83
spec 1999 8 252
+ 1129 18
= 2005 218
= 1 191
= 1 464
refl 1177
law 2009
subst 2008 1177 77 252 2010
subst 2007 77 1177 2011 1075
+ 464 1
= 2005 2013
subst 1280 63 17 252 1286
subst 499 17 63 2015 507
= 2005 1
+ 62 191
+ 5 2018
+ 1 2019
+ 1177 63
+ 464 1164
= 1 2022
= 2022 1
+ 5 191
+ 2025 218
+ 848 1261
= 2027 1
+ 1 2018
+ 5 2029
spec 1856 1 1857
spec 27 2018 2031
+ 191 218
+ 5 2033
+ 268 1261
+ 17 2035
= 2036 25
= 2035 1
+ 1 1110
+ 5 1129
= 2040 8
+ 1 268
= 600 2042
spec 15 191 252
spec 2043 62 2044
refl 2039
law 2046
subst 2041 1110 2018 2045 2047
+ 257 8
+ 5 448
= 2049 2050
all 2051
spec 29 191 252
spec 2052 1 2053
spec 602 62 2054
subst 2038 2039 2029 2048 2055
refl 2034
law 2057
subst 2037 2033 2029 2056 2058
+ 848 1
+ 17 600
= 2060 2061
+ 85 1
= 2063 1853
all 2064
spec 23 5 252
spec 2065 191 2066
spec 2062 218 2067
subst 2028 2034 2030 2059 2068
subst 2028 2030 2020 2032 2069
+ 2025 63
+ 848 1164
= 2072 2060
refl 2071
law 2074
subst 2073 63 218 1284 2075
+ 1 1164
= 2022 2077
spec 2043 5 2044
refl 2021
law 2080
subst 2078 1177 2025 2079 2081
subst 2024 2071 2026 2076 2082
subst 2024 2026 2020 2070 2083
subst 2023 2021 2020 2084 2081
+ 2018 13
+ 77 268
+ 5 17
+ 2087 2088
= 2089 1
+ 1 2025
+ 62 2091
+ 5 848
+ 77 2093
= 2094 1
+ 62 2025
+ 1 2096
+ 77 848
+ 5 2098
= 2099 8
+ 77 25
+ 17 78
= 2101 2102
spec 1500 5 1501
spec 2103 191 2104
refl 2097
law 2106
subst 2100 2096 2019 2105 2107
+ 77 8
+ 5 78
= 2109 2110
spec 1500 1 1501
spec 2111 2025 2112
subst 2095 2097 2020 2108 2113
+ 191 13
+ 62 2115
+ 268 2088
+ 77 2117
= 2118 78
= 2117 1
+ 1 1177
+ 5 464
= 2122 8
refl 2121
law 2124
subst 2123 1177 2025 2079 2125
spec 602 5 2054
subst 2120 2121 2091 2126 2127
refl 2116
law 2129
subst 2119 2115 2091 2128 2130
+ 2087 1
+ 77 600
= 2132 2133
+ 1177 1
= 2135 1497
all 2136
spec 23 62 252
spec 2137 191 2138
spec 2134 13 2139
subst 2090 2116 2092 2131 2140
subst 2090 2092 2020 2114 2141
+ 2018 8
+ 2087 18
= 2144 2132
refl 2143
law 2146
subst 2145 8 13 1815 2147
+ 1 18
= 2005 2149
refl 2002
law 2151
subst 2150 1110 2018 2045 2152
subst 2017 2143 2086 2148 2153
subst 2017 2086 2020 2142 2154
subst 2017 2020 2021 2085 2155
subst 2014 63 17 2016 2156
subst 2006 1177 77 2012 2157
mp 2003 2004 2158
intro 2159
mp 2001 252 2160
intro 2161
gen 2162
mp 66 252 2163
intro 2164
dne 2165
mp 1996 252 2166
intro 2167
gen 2168
mp 81 252 2169
intro 2170
dne 2171
intro 2172
intro 2173
gen 2174
gen 2175
gen 2176
gen 2177
mp 95 1991 2178
intro 2179
= 78 17
imp 2181 44
all 2182
imp 2183 44
= 596 62
imp 2185 44
all 2186
imp 2187 44
= 2109 17
spec 2186 8 252
+ 191 18
= 2191 1
= 2191 13
+ 191 17
= 1 2194
refl 1164
law 2196
subst 2195 1164 62 252 2197
subst 459 62 1164 2198 488
+ 1 1261
+ 1164 1
+ 2194 5
= 1 2202
= 2202 1
+ 1261 1
+ 17 191
+ 2206 5
= 2207 1
+ 5 1281
spec 27 77 2031
+ 17 1177
= 2211 25
+ 1 191
= 596 2213
spec 15 77 252
spec 2214 1 2215
refl 2110
law 2217
subst 2212 78 1281 2216 2218
+ 2206 1
+ 17 596
= 2220 2221
spec 2065 77 2066
spec 2222 1 2223
subst 2208 2110 2209 2219 2224
subst 2208 2209 2200 2210 2225
= 2202 13
spec 2214 5 2215
refl 2201
law 2229
subst 2227 1164 1261 2228 2230
subst 2204 2205 2200 2226 2231
subst 2203 2201 2200 2232 2230
+ 77 13
+ 191 2088
= 2235 1
+ 5 2194
= 2237 8
refl 2077
law 2239
subst 2238 1164 1261 2228 2240
spec 603 1 604
spec 1499 5 2242
subst 2236 2077 2200 2241 2243
= 2191 596
refl 2109
law 2246
subst 2245 8 13 1815 2247
subst 2192 2234 2200 2244 2248
subst 2192 2200 2201 2233 2249
subst 2193 1164 62 2199 2250
subst 2192 63 17 2016 2251
mp 2189 2190 2252
intro 2253
mp 2188 252 2254
intro 2255
gen 2256
mp 66 252 2257
intro 2258
dne 2259
mp 2184 252 2260
intro 2261
gen 2262
mp 66 252 2263
intro 2264
dne 2265
intro 2266
intro 2267
gen 2268
gen 2269
gen 2270
mp 76 2180 2271
intro 2272
= 1515 1
spec 56 0 252
= 1595 1
subst 2276 5 1 252 1801
mp 2274 2275 2277
intro 2278
intro 2279
gen 2280
gen 2281
mp 61 2273 2282
intro 2283
spec 50 1 252
spec 3 1 252
mp 3 2285 2286
intro 2287
gen 2288
mp 53 2284 2289
intro 2290
= 1513 1
spec 45 0 252
mp 2292 2293 1519
intro 2294
gen 2295
mp 48 2291 2296
intro 2297
= 63 25
= 62 17
imp 2299 2300
= 78 8
= 77 5
imp 2302 2303
all 2304
spec 35 17 252
spec 2305 5 2306
spec 2301 1 2307
= 85 1
= 1897 1
spec 14 5 1508
subst 2310 13 8 2311 252
subst 2309 37 8 2312 1940
mp 31 2308 2313
intro 2314
gen 2315
gen 2316
gen 2317
mp 42 2298 2318
intro 2319
+ 17 121
= 2321 1781
imp 2322 32
imp 33 2323
all 2324
= 1515 1513
imp 2326 54
ind 33
subst 2276 1513 1 1519 252
subst 458 1515 1 2329 1804
intro 2330
mp 2327 2328 2331
= 1893 9
inj 25 8
law 2334
+ 62 6
= 2336 1
addS 5 1
law 2338
subst 2337 1781 9 2339 252
= 1 2336
addS 17 1
law 2342
refl 2321
law 2344
subst 2341 2321 1893 2343 2345
subst 1895 2321 9 2340 2346
mp 2333 2335 2347
mp 31 252 2348
intro 2349
intro 2350
gen 2351
mp 2325 2332 2352
gen 2353
gen 2354
mp 36 2320 2355
intro 2356
+ 62 18
= 2358 1
+ 62 17
+ 2360 5
= 2361 1
+ 2088 1
+ 17 62
+ 2364 1
+ 17 63
= 2365 2366
spec 2065 17 2066
spec 2367 1 2368
= 2361 13
spec 1908 5 1909
refl 19
law 2372
subst 2370 18 2088 2371 2373
subst 2362 2363 26 2369 2374
= 1 2361
+ 2360 1
+ 62 25
= 2377 2378
= 2201 2109
all 2380
spec 23 17 252
spec 2381 5 2382
spec 2379 1 2383
subst 2376 19 20 2384 2373
subst 2359 19 26 2375 2385
gen 2386
gen 2387
gen 2388
mp 30 2357 2389
intro 2390
+ 18 121
+ 17 1781
= 2392 2393
imp 21 2394
all 2395
+ 8 0
+ 5 1513
= 2397 2398
ind 21
+ 18 0
= 2401 1
= 18 25
= 1 1515
refl 1513
law 2405
subst 2404 1513 1 1519 2406
refl 8
law 2408
subst 2403 1 1513 2407 2409
add0 8
law 2411
subst 2402 8 2398 2410 2412
mp 2399 2400 2413
+ 2360 6
= 2415 1
s 19
s 2361
= 2418 1
s 20
s 2358
= 2421 1
+ 17 9
s 18
+ 62 2424
= 2425 63
= 1 1795
subst 2427 1781 9 2339 1863
refl 2423
law 2429
subst 2426 9 1781 2428 2430
= 1 2425
addS 17 8
law 2433
subst 2432 2423 2420 2434 2430
subst 2422 2423 2393 2431 2435
= 2418 121
refl 2417
law 2438
subst 2437 19 20 252 2439
subst 2419 2420 2393 2436 2440
addS 18 1
law 2442
subst 2416 2417 2393 2441 2443
intro 2444
gen 2445
mp 2396 2414 2446
gen 2447
gen 2448
mp 24 2391 2449
intro 2450
+ 121 5
= 1781 2452
imp 14 2453
all 2454
= 1513 2
ind 14
+ 0 5
= 1 2458
refl 2
law 2460
subst 2459 2 1 2286 2461
subst 2274 1 2 2462 1519
mp 2456 2457 2463
= 2424 1
s 13
+ 6 17
= 1 2467
spec 11 1 252
spec 10 5 2469
refl 2452
law 2471
subst 2468 2452 2466 2470 2472
= 2424 121
refl 9
law 2475
subst 2474 8 13 252 2476
subst 2465 2466 2452 2473 2477
subst 1796 9 2452 2478 2339
intro 2479
gen 2480
mp 2455 2464 2481
gen 2482
mp 16 2451 2483
intro 2484
+ 6 121
s 1781
= 2486 2487
imp 10 2488
all 2489
+ 121 0
= 2491 1514
ind 10
+ 6 0
= 2494 1
subst 1712 1 1513 2407 1737
add0 121
law 2497
subst 2495 121 1514 2496 2498
mp 2492 2493 2499
+ 96 6
= 2501 1
s 7
s 1797
= 2504 1
s 9
s 2424
= 2507 121
refl 2506
law 2509
subst 2508 9 1781 2428 2510
= 2504 121
refl 2503
law 2513
subst 2512 7 9 252 2514
subst 2505 2506 2487 2511 2515
addS 6 1
law 2517
subst 2502 2503 2487 2516 2518
intro 2519
gen 2520
mp 2490 2500 2521
gen 2522
mp 12 2485 2523
intro 2524
+ 0 121
= 2526 121
imp 3 2527
all 2528
+ 0 0
= 2530 0
ind 3
add0 0
law 2533
mp 2531 2532 2534
+ 0 6
= 2536 1
s 2
s 2458
= 2539 121
refl 2538
law 2541
subst 2540 2 1 252 2542
addS 0 1
law 2544
subst 2537 2538 121 2543 2545
intro 2546
gen 2547
mp 2529 2535 2548
mp 4 2525 2549"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((∀ n9 : Nat, (((n1 + n9) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → (((n1 + n4) = n0) → False)) → False)) → ((((∀ n9 : Nat, ((((Nat.succ n0) + n9) = n1) → False)) → False) → (((n3 = 0) → ((n4 = 0) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, (((n2 + n9) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → (((n2 + n6) = n4) → False)) → False)) → ((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = n2) → False)) → False) → (((n5 = 0) → ((n6 = 0) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((n1 + n2) + n9) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → ((((n1 + n2) + n8) = n0) → False)) → False)) → ((((∀ n9 : Nat, ((((Nat.succ n0) + n9) = (n1 + n2)) → False)) → False) → (((n7 = 0) → ((n8 = 0) → False)) → False)) → False)) → False) → ((((n3 = 0) → (((n7 = 0) → ((n8 = 0) → False)) → False)) → (((n3 = (Nat.succ 0)) → (((n7 = n5) → ((n8 = n6) → False)) → False)) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, ((n1 + n9) = n0)) → ((n3 = (Nat.succ 0)) ∧ ((n1 + n4) = n0))) ∧ ((∃ n9 : Nat, (((Nat.succ n0) + n9) = n1)) → ((n3 = 0) ∧ (n4 = 0)))) → ((((∃ n9 : Nat, ((n2 + n9) = n4)) → ((n5 = (Nat.succ 0)) ∧ ((n2 + n6) = n4))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = n2)) → ((n5 = 0) ∧ (n6 = 0)))) → ((((∃ n9 : Nat, (((n1 + n2) + n9) = n0)) → ((n7 = (Nat.succ 0)) ∧ (((n1 + n2) + n8) = n0))) ∧ ((∃ n9 : Nat, (((Nat.succ n0) + n9) = (n1 + n2))) → ((n7 = 0) ∧ (n8 = 0)))) → (((n3 = 0) → ((n7 = 0) ∧ (n8 = 0))) ∧ ((n3 = (Nat.succ 0)) → ((n7 = n5) ∧ (n8 = n6)))))))))))))))) :=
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
