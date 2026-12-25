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
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
z
s 10
= 9 11
v n3
v n1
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
= 36 0
imp 8 37
+ 3 1
= 39 0
imp 40 5
all 41
imp 42 5
= 1 10
imp 43 44
imp 45 5
imp 38 46
imp 47 5
= 14 1
imp 48 49
imp 35 50
all 51
all 52
all 53
all 54
all 55"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 6
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
s 17
+ 122 1
= 123 6
imp 124 89
all 125
imp 126 89
imp 103 127
all 128
all 129
= 1 0
imp 131 89
s 1
= 5 133
imp 134 89
all 135
imp 136 89
imp 132 137
all 138
imp 103 89
= 8 17
imp 141 89
all 142
imp 143 89
imp 140 144
all 145
all 146
imp 99 89
= 123 5
imp 149 89
all 150
imp 151 89
imp 148 152
imp 103 153
all 154
all 155
= 7 17
imp 157 89
all 158
imp 159 89
imp 140 160
all 161
all 162
v n4
+ 164 1
v n5
= 165 166
imp 167 89
all 168
imp 169 89
imp 170 89
hyp
s 166
+ 173 1
= 174 164
imp 175 89
all 176
imp 177 89
= 17 1
= 1 5
+ 166 1
= 181 164
imp 182 89
all 183
imp 184 89
= 108 164
imp 170 186
imp 185 131
imp 188 89
imp 187 189
mp 188 172 172
intro 191
intro 192
mp 190 172 193
intro 194
dne 195
= 181 173
imp 197 89
all 198
imp 199 89
v n6
+ 201 1
s 201
= 202 203
imp 204 89
all 205
imp 206 89
+ 203 1
= 208 5
imp 209 89
all 210
imp 211 89
= 202 5
imp 213 89
all 214
imp 215 89
imp 212 216
imp 207 217
v n7
+ 219 1
= 220 17
imp 221 89
all 222
imp 223 89
= 220 5
imp 225 89
all 226
imp 227 89
imp 103 228
imp 224 229
all 230
s 164
spec 120 164 172
spec 231 232 233
spec 218 107 234
spec 97 164 172
mp 200 235 236
mp 178 237 172
mp 185 196 238
refl 1
law 240
subst 180 1 0 239 241
= 17 0
= 5 0
imp 244 89
imp 243 245
= 17 51
+ 107 5
= 248 164
imp 249 89
imp 247 250
imp 251 89
imp 170 252
imp 246 89
imp 178 254
imp 255 89
imp 253 256
mp 255 172 172
intro 258
intro 259
mp 257 172 260
intro 261
dne 262
mp 178 263 172
mp 244 172 172
intro 265
intro 266
mp 246 264 267
intro 268
dne 269
subst 179 0 1 242 270
intro 271
= 181 5
imp 273 89
all 274
imp 275 89
imp 276 89
= 7 166
imp 278 89
all 279
imp 280 89
imp 277 281
spec 162 107 172
spec 282 164 283
mp 171 284 172
mp 178 272 285
mp 99 172 286
intro 287
= 248 108
+ 1 107
= 290 13
= 107 5
imp 291 292
all 293
spec 46 5 172
spec 294 1 295
spec 44 107 296
+ 164 17
= 298 1
+ 164 5
= 1 300
mp 187 172 172
intro 302
intro 303
mp 190 172 304
intro 305
dne 306
mp 170 307 172
refl 108
law 309
subst 301 108 164 308 310
mp 253 172 172
intro 312
intro 313
mp 257 172 314
intro 315
dne 316
mp 170 317 172
mp 249 172 172
intro 319
intro 320
mp 251 318 321
intro 322
dne 323
subst 299 164 108 311 324
mp 289 297 325
mp 99 172 326
intro 327
mp 171 288 328
intro 329
dne 330
intro 331
intro 332
gen 333
gen 334
gen 335
gen 336
gen 337
intro 338
imp 180 89
spec 155 1 172
spec 154 5 341
imp 116 89
= 8 107
imp 344 89
all 345
imp 346 89
imp 343 347
spec 146 5 172
spec 348 1 349
mp 140 350 172
mp 144 342 351
imp 179 116
spec 105 5 172
spec 353 1 354
subst 180 1 5 172 241
mp 99 355 356
mp 103 172 357
intro 358
mp 340 352 359
intro 360
gen 361
gen 362
mp 163 339 363
intro 364
s 107
+ 366 1
= 367 17
imp 368 89
all 369
imp 370 89
spec 138 1 172
mp 132 372 172
+ 232 1
= 374 107
imp 375 89
all 376
imp 377 89
spec 376 1 172
+ 232 5
= 380 1
= 1 107
= 1 298
refl 248
law 384
subst 383 248 17 172 385
refl 17
law 387
subst 382 17 248 386 388
= 380 165
= 1 17
refl 5
law 392
subst 391 5 133 172 393
+ 51 290
+ 107 133
+ 164 6
= 1 397
= 397 1
+ 51 1
+ 107 400
+ 51 5
+ 164 402
= 403 1
+ 51 108
+ 51 300
= 406 400
+ 1 164
= 165 408
spec 15 107 172
spec 409 1 410
refl 405
law 412
subst 407 108 290 411 413
+ 164 400
+ 51 165
= 415 416
+ 166 8
+ 5 181
= 418 419
all 420
spec 34 107 172
spec 421 51 422
spec 417 1 423
subst 404 405 395 414 424
= 397 165
= 6 1
+ 1 51
spec 15 1 172
spec 14 51 429
+ 5 51
= 1 431
= 431 1
+ 1 0
s 434
+ 5 0
s 436
= 437 133
add0 1
law 439
refl 435
law 441
subst 438 434 1 440 442
addS 1 0
law 444
subst 433 435 133 443 445
refl 428
law 447
subst 432 428 133 446 448
subst 427 428 400 430 449
refl 396
law 451
subst 426 133 400 450 452
subst 399 401 395 425 453
subst 398 396 395 454 452
+ 51 107
+ 456 1
+ 51 164
+ 458 5
= 459 1
+ 458 1
= 461 416
+ 402 1
+ 51 8
= 463 464
all 465
spec 23 51 172
spec 466 107 467
spec 462 1 468
subst 460 405 395 414 469
= 380 13
= 232 1
+ 107 51
spec 409 51 410
+ 164 51
= 1 475
= 475 1
+ 107 0
s 478
+ 164 0
s 480
= 481 133
add0 107
law 483
refl 479
law 485
subst 482 478 107 484 486
addS 107 0
law 488
subst 477 479 366 487 489
refl 473
law 491
subst 476 473 366 490 492
subst 472 473 456 474 493
refl 367
law 495
subst 471 366 456 494 496
subst 381 457 395 470 497
subst 381 395 396 455 498
subst 390 133 5 394 499
subst 381 248 17 389 500
mp 368 379 501
intro 502
mp 378 172 503
intro 504
gen 505
mp 136 373 506
intro 507
dne 508
mp 371 172 509
intro 510
= 107 1
= 107 108
subst 180 1 0 172 241
= 1 478
+ 17 0
add0 17
law 517
refl 516
law 519
subst 515 516 17 518 520
subst 513 0 1 514 521
subst 512 25 5 172 522
mp 37 172 523
intro 524
dne 525
mp 371 172 526
intro 527
mp 132 511 528
intro 529
dne 530
mp 371 172 531
intro 532
gen 533
mp 102 172 534
intro 535
dne 536
intro 537
intro 538
gen 539
gen 540
mp 156 365 541
intro 542
imp 152 89
= 8 122
imp 545 89
all 546
imp 547 89
imp 544 548
all 549
imp 146 550
all 551
imp 92 89
= 8 0
imp 554 89
all 555
imp 556 89
imp 553 557
all 558
ind 146
spec 92 1 172
mp 92 172 561
intro 562
dne 563
intro 564
gen 565
mp 559 560 566
= 25 366
imp 568 89
all 569
imp 570 89
= 8 232
imp 572 89
all 573
imp 574 89
spec 129 1 172
spec 128 17 576
= 165 5
imp 578 89
all 579
imp 580 89
imp 581 89
= 8 164
imp 583 89
all 584
imp 585 89
imp 582 586
spec 587 1 172
= 374 5
imp 589 89
all 590
imp 591 89
= 374 6
imp 593 89
all 594
imp 595 89
imp 581 596
spec 129 17 172
spec 597 1 598
mp 116 599 172
subst 592 133 5 394 600
mp 371 172 601
intro 602
mp 343 588 603
mp 347 577 604
subst 575 133 5 394 605
mp 571 172 606
intro 607
gen 608
mp 136 373 609
intro 610
dne 611
mp 548 172 612
intro 613
= 8 366
imp 615 89
all 616
imp 617 89
spec 92 6 172
subst 618 0 1 514 619
mp 548 172 620
intro 621
mp 132 614 622
intro 623
dne 624
intro 625
gen 626
intro 627
gen 628
mp 552 567 629
mp 147 543 630
intro 631
= 133 0
imp 633 89
= 6 133
imp 635 89
all 636
imp 637 89
imp 634 638
imp 138 639
all 640
= 0 0
imp 642 89
= 0 133
imp 644 89
all 645
imp 646 89
imp 643 647
ind 138
refl 0
law 650
mp 642 172 651
intro 652
dne 653
intro 654
mp 648 649 655
= 133 133
spec 636 1 172
refl 133
law 659
mp 657 658 660
intro 661
intro 662
intro 663
gen 664
mp 641 656 665
mp 139 632 666
intro 667
= 367 122
imp 669 89
all 670
imp 671 89
spec 670 1 172
+ 366 5
= 674 133
= 1 248
refl 25
law 677
subst 676 25 5 172 678
subst 391 5 25 679 393
= 674 1
+ 51 42
s 25
s 248
= 1 684
= 684 1
+ 42 51
+ 5 107
+ 688 51
= 689 1
+ 51 17
+ 1 691
+ 5 400
= 693 464
spec 34 1 172
spec 33 51 695
spec 694 17 696
+ 17 51
+ 1 698
+ 5 473
= 700 8
= 108 290
spec 15 17 172
spec 702 51 703
refl 699
law 705
subst 701 698 691 704 706
+ 688 1
+ 5 108
= 708 709
spec 23 1 172
spec 22 17 711
spec 710 51 712
subst 690 699 692 707 713
subst 690 692 682 697 714
s 42
= 1 689
+ 42 0
s 718
+ 688 0
s 720
= 721 133
add0 42
law 723
refl 719
law 725
subst 722 718 42 724 726
addS 42 0
law 728
subst 690 719 716 727 729
refl 687
law 731
subst 717 687 716 730 732
= 684 133
spec 702 1 703
refl 683
law 736
subst 734 25 42 735 737
subst 686 716 687 733 738
subst 686 687 682 715 739
subst 685 683 682 740 737
+ 691 1
+ 456 5
= 743 1
+ 51 25
+ 51 248
= 746 400
refl 745
law 748
subst 747 25 42 735 749
= 457 405
spec 466 17 467
spec 751 1 752
subst 744 745 682 750 753
= 674 13
= 366 1
= 1 473
= 473 1
s 516
= 479 133
refl 759
law 761
subst 760 516 17 518 762
addS 17 0
law 764
subst 758 759 122 763 765
refl 698
law 767
subst 757 698 122 766 768
subst 756 698 691 704 769
refl 123
law 771
subst 755 122 691 770 772
subst 681 742 682 754 773
subst 681 682 683 741 774
subst 675 25 5 680 775
mp 124 673 776
intro 777
mp 672 172 778
intro 779
gen 780
mp 102 172 781
intro 782
dne 783
intro 784
gen 785
gen 786
mp 130 668 787
intro 788
= 165 17
imp 790 89
all 791
imp 792 89
= 181 107
imp 794 89
all 795
imp 796 89
+ 164 8
= 798 17
spec 795 8 172
+ 166 18
= 801 1
subst 301 108 17 172 310
subst 382 17 108 803 388
= 801 13
= 1 164
+ 166 17
= 1 807
refl 300
law 809
subst 808 300 107 172 810
refl 107
law 812
subst 806 107 300 811 813
+ 5 164
+ 1 815
+ 300 1
+ 807 5
= 1 818
= 818 1
+ 815 1
+ 17 166
+ 822 5
= 823 1
+ 5 408
+ 107 8
= 826 709
all 827
spec 34 5 172
spec 828 1 829
spec 32 164 830
+ 5 165
+ 166 5
+ 17 833
= 834 25
+ 1 166
= 181 836
spec 15 164 172
spec 837 1 838
refl 832
law 840
subst 835 165 408 839 841
+ 822 1
+ 17 181
= 843 844
+ 248 1
= 846 826
all 847
spec 23 5 172
spec 848 164 849
spec 845 1 850
subst 824 832 825 842 851
subst 824 825 816 831 852
= 818 13
spec 837 5 838
refl 817
law 856
subst 854 300 815 855 857
subst 820 821 816 853 858
subst 819 817 816 859 857
+ 164 13
+ 5 17
+ 166 862
= 863 1
+ 1 300
+ 5 807
= 866 8
refl 865
law 868
subst 867 300 815 855 869
+ 201 8
+ 5 202
= 871 872
all 873
spec 34 164 172
spec 874 1 875
spec 420 5 876
subst 864 865 816 870 877
= 801 181
= 25 42
spec 15 5 172
spec 880 1 881
refl 798
law 883
subst 879 8 13 882 884
subst 802 861 816 878 885
subst 802 816 817 860 886
subst 805 300 107 814 887
subst 802 108 17 804 888
mp 799 800 889
intro 890
mp 797 172 891
intro 892
gen 893
mp 111 172 894
intro 895
dne 896
mp 793 172 897
intro 898
gen 899
mp 111 172 900
intro 901
dne 902
intro 903
intro 904
gen 905
gen 906
gen 907
mp 121 789 908
intro 909
= 436 1
spec 101 0 172
= 516 1
add0 5
law 914
subst 913 5 1 172 915
mp 911 912 916
intro 917
intro 918
gen 919
gen 920
mp 106 910 921
intro 922
= 428 133
spec 95 51 172
= 1 6
subst 926 133 400 450 660
subst 433 400 133 927 430
mp 924 925 928
intro 929
gen 930
mp 98 923 931
intro 932
spec 90 1 172
spec 3 1 172
mp 3 934 935
intro 936
gen 937
mp 93 933 938
intro 939
* 69 133
* 5 133
* 17 942
= 941 943
imp 84 944
all 945
* 59 0
* 1 0
* 5 948
= 947 949
ind 84
* 69 0
= 952 1
= 0 1
* 5 0
* 17 0
= 956 70
= 1 955
mul0 1
law 959
refl 948
law 961
subst 958 948 0 960 962
refl 955
law 964
subst 957 0 948 963 965
= 1 956
mul0 5
law 968
subst 967 955 0 969 965
subst 954 955 949 966 970
mul0 59
law 972
subst 953 0 949 971 973
mp 950 951 974
* 107 17
* 976 6
= 977 1
+ 82 69
* 976 5
+ 980 976
= 981 1
+ 83 69
* 107 69
+ 984 976
= 985 1
+ 59 5
* 17 987
+ 69 17
* 107 989
* 107 1
= 990 991
* 17 6
= 1 993
mulS 5 1
law 995
refl 942
law 997
subst 994 942 987 996 998
refl 988
law 1000
subst 992 987 942 999 1001
= 1 990
+ 69 1
* 107 1004
+ 984 991
= 1005 1006
* 164 8
* 164 5
* 164 1
+ 1009 1010
= 1008 1011
all 1012
spec 74 17 172
spec 1013 59 1014
spec 1007 5 1015
subst 1003 988 983 1016 1001
subst 986 988 943 1002 1017
+ 1 976
= 981 1019
refl 979
law 1021
subst 1020 82 83 172 1022
subst 982 983 943 1018 1023
mulS 69 1
law 1025
subst 978 979 943 1024 1026
intro 1027
gen 1028
mp 946 975 1029
gen 1030
gen 1031
mp 87 940 1032
intro 1033
+ 107 17
* 1035 5
= 1036 1
* 1 18
* 5 1035
= 1039 1
* 1 17
+ 1041 64
* 5 107
* 5 17
+ 1043 1044
= 1045 1
+ 70 64
* 107 5
+ 1048 1044
+ 1048 1
= 1049 1050
spec 66 1 172
spec 65 5 1052
refl 1047
law 1054
subst 1051 64 59 1053 1055
+ 1 1044
= 1045 1057
spec 65 17 1052
refl 1042
law 1060
subst 1058 1041 70 1059 1061
subst 1046 1047 77 1056 1062
* 5 108
+ 1043 59
= 1064 1065
spec 74 1 172
spec 73 17 1067
spec 1066 5 1068
subst 1040 1042 77 1063 1069
* 1035 1
* 1 1035
= 1071 1072
spec 66 18 172
spec 1073 1 1074
subst 1037 1038 77 1070 1075
gen 1076
gen 1077
gen 1078
mp 81 1034 1079
intro 1080
+ 5 133
* 17 1082
* 17 133
+ 69 1084
= 1083 1085
imp 72 1086
all 1087
* 5 434
+ 59 955
= 1089 1090
ind 72
* 17 436
= 1093 1
= 69 1
+ 59 0
+ 69 0
= 1097 1004
refl 1096
law 1099
subst 1098 0 955 970 1100
= 1 1097
add0 59
law 1103
subst 1102 1096 59 1104 1100
subst 1095 1096 1090 1101 1105
= 1093 70
refl 1089
law 1108
subst 1107 434 1 440 1109
subst 1094 59 1090 1106 1110
mp 1091 1092 1111
+ 17 6
* 107 1113
= 1114 1
* 17 9
s 18
* 107 1117
= 1118 1
+ 68 17
* 107 18
+ 1121 107
= 1122 1
+ 71 17
+ 976 1048
+ 1125 107
= 1126 1
+ 70 17
+ 69 1128
+ 1048 107
+ 976 1130
+ 976 1
= 1131 1132
* 107 6
= 1 1134
mulS 17 1
law 1136
refl 1084
law 1138
subst 1135 1084 1128 1137 1139
refl 1129
law 1141
subst 1133 1128 1084 1140 1142
+ 1125 1
+ 976 1050
= 1144 1145
* 164 107
+ 1147 5
+ 1148 1
+ 1147 8
= 1149 1150
all 1151
spec 23 69 172
spec 1152 70 1153
spec 1146 17 1154
subst 1127 1129 1085 1143 1155
= 1122 290
refl 1120
law 1158
subst 1157 68 71 172 1159
subst 1123 1124 1085 1156 1160
mulS 17 8
law 1162
subst 1119 1120 1085 1161 1163
= 1114 991
addS 5 1
law 1166
refl 1083
law 1168
subst 1165 1082 9 1167 1169
subst 1115 1116 1085 1164 1170
intro 1171
gen 1172
mp 1088 1112 1173
gen 1174
gen 1175
mp 75 1081 1176
intro 1177
* 133 5
= 942 1179
imp 65 1180
all 1181
= 948 48
ind 65
= 955 1
* 0 5
= 1 1186
spec 49 1 172
refl 48
law 1189
subst 1187 48 0 1188 1190
subst 1185 0 48 1191 960
mp 1183 1184 1192
= 993 1
= 989 1
+ 64 5
* 6 17
= 1 1197
spec 62 1 172
spec 61 5 1199
refl 1179
law 1201
subst 1198 1179 1196 1200 1202
= 989 42
refl 987
law 1205
subst 1204 59 64 172 1206
subst 1195 1196 1179 1203 1207
subst 1194 987 1179 1208 996
intro 1209
gen 1210
mp 1182 1193 1211
gen 1212
mp 67 1178 1213
intro 1214
* 6 133
+ 942 133
= 1216 1217
imp 61 1218
all 1219
* 133 0
+ 948 0
= 1221 1222
ind 61
* 6 0
= 1225 1
+ 955 0
= 1 1227
add0 948
law 1229
refl 1222
law 1231
subst 1228 1222 948 1230 1232
subst 954 948 1222 1233 963
mul0 133
law 1235
subst 1226 0 1222 1234 1236
mp 1223 1224 1237
* 122 6
= 1239 1
+ 58 6
* 122 5
+ 1242 122
= 1243 1
+ 60 6
+ 69 5
+ 1246 122
= 1247 1
+ 60 5
s 1249
+ 1246 17
s 1251
= 1252 1
+ 987 1
s 1254
+ 989 5
s 1256
= 1257 1
+ 987 133
+ 989 6
+ 1 6
= 1260 1261
refl 1259
law 1263
subst 1262 987 942 999 1264
= 1 1260
addS 987 1
law 1267
subst 1266 1259 1255 1268 1264
subst 1258 1259 1217 1265 1269
= 1252 133
+ 1246 1
+ 1004 5
= 1272 1273
+ 976 5
+ 1275 1
+ 1132 5
= 1276 1277
all 1278
spec 29 59 172
spec 1279 1 1280
spec 1274 5 1281
refl 1250
law 1283
subst 1271 1249 1254 1282 1284
subst 1253 1255 1217 1270 1285
addS 60 5
law 1287
subst 1248 1250 1217 1286 1288
+ 1 122
= 1243 1290
refl 1241
law 1292
subst 1291 58 60 172 1293
subst 1244 1245 1217 1289 1294
mulS 6 1
law 1296
subst 1240 1241 1217 1295 1297
intro 1298
gen 1299
mp 1220 1238 1300
gen 1301
mp 63 1215 1302
intro 1303
* 51 133
= 1305 133
imp 56 1306
all 1307
* 51 0
= 1309 0
ind 56
mul0 51
law 1312
mp 1310 1311 1313
* 51 6
= 1315 1
+ 55 51
* 51 5
+ 1318 51
= 1319 1
+ 55 0
s 1321
+ 1318 0
s 1323
= 1324 1
s 55
s 1318
= 1327 133
refl 1326
law 1329
subst 1328 55 1 172 1330
= 1324 133
add0 55
law 1333
refl 1322
law 1335
subst 1332 1321 55 1334 1336
subst 1325 1326 133 1331 1337
addS 55 0
law 1339
subst 1320 1322 133 1338 1340
mulS 51 1
law 1342
subst 1316 1317 133 1341 1343
intro 1344
gen 1345
mp 1308 1314 1346
mp 57 1304 1347
intro 1348
* 5 51
= 1350 1
+ 948 1
+ 955 5
= 1353 1
= 1353 13
refl 1352
law 1356
subst 1355 948 0 960 1357
subst 1354 2 1 935 1358
mulS 1 0
law 1360
subst 1351 1352 1 1359 1361
gen 1362
mp 54 1349 1363
intro 1364
* 0 133
= 1366 0
imp 49 1367
all 1368
* 0 0
= 1370 0
ind 49
mul0 0
law 1373
mp 1371 1372 1374
* 0 6
= 1376 1
+ 48 0
+ 1186 0
= 1379 1
add0 48
law 1381
subst 1380 48 0 172 1382
mulS 0 1
law 1384
subst 1377 1378 0 1383 1385
intro 1386
gen 1387
mp 1369 1375 1388
mp 50 1365 1389
intro 1390
= 108 25
= 107 17
imp 1392 1393
= 165 8
= 164 5
imp 1395 1396
all 1397
spec 40 17 172
spec 1398 5 1399
spec 1394 1 1400
= 248 1
= 688 1
spec 14 5 429
subst 1403 13 8 1404 172
subst 1402 42 8 1405 735
mp 36 1401 1406
intro 1407
gen 1408
gen 1409
gen 1410
mp 47 1391 1411
intro 1412
+ 17 133
= 1414 1082
imp 1415 37
imp 38 1416
all 1417
= 436 434
imp 1419 99
ind 38
subst 913 434 1 440 172
= 1 516
refl 436
law 1424
subst 1423 436 5 915 1425
subst 179 436 1 1422 1426
intro 1427
mp 1420 1421 1428
= 683 9
inj 25 8
law 1431
+ 107 6
= 1433 1
subst 1434 1082 9 1167 172
= 1 1433
addS 17 1
law 1437
refl 1414
law 1439
subst 1436 1414 683 1438 1440
subst 686 1414 9 1435 1441
mp 1430 1432 1442
mp 36 172 1443
intro 1444
intro 1445
gen 1446
mp 1418 1429 1447
gen 1448
gen 1449
mp 41 1413 1450
intro 1451
+ 107 18
= 1453 1
+ 1035 5
= 1455 1
+ 862 1
+ 17 107
+ 1458 1
+ 17 108
= 1459 1460
spec 848 17 849
spec 1461 1 1462
= 1455 13
spec 702 5 703
refl 19
law 1466
subst 1464 18 862 1465 1467
subst 1456 1457 31 1463 1468
= 1 1455
+ 1035 1
+ 107 25
= 1471 1472
= 817 798
all 1474
spec 23 17 172
spec 1475 5 1476
spec 1473 1 1477
subst 1470 19 20 1478 1467
subst 1454 19 31 1469 1479
gen 1480
gen 1481
gen 1482
mp 35 1452 1483
intro 1484
+ 17 13
+ 248 17
= 1 1487
spec 1475 1 1476
spec 847 5 1489
refl 26
law 1491
subst 1488 26 1486 1490 1492
= 1453 108
refl 20
law 1495
subst 1494 8 13 882 1496
subst 1454 1486 26 1493 1497
subst 1456 20 26 1498 1478
gen 1499
gen 1500
gen 1501
mp 30 1485 1502
intro 1503
+ 18 133
+ 17 1082
= 1505 1506
imp 21 1507
all 1508
+ 8 0
+ 5 434
= 1510 1511
ind 21
+ 18 0
= 1514 1
= 18 25
= 1 436
refl 434
law 1518
subst 1517 434 1 440 1519
refl 8
law 1521
subst 1516 1 434 1520 1522
add0 8
law 1524
subst 1515 8 1511 1523 1525
mp 1512 1513 1526
+ 1035 6
= 1528 1
s 19
s 1455
= 1531 1
s 20
s 1453
= 1534 1
+ 17 9
+ 107 1117
= 1537 108
= 1 1113
refl 1082
law 1540
subst 1539 1082 9 1167 1541
refl 1536
law 1543
subst 1538 9 1082 1542 1544
= 1 1537
addS 17 8
law 1547
subst 1546 1536 1533 1548 1544
subst 1535 1536 1506 1545 1549
= 1531 133
refl 1530
law 1552
subst 1551 19 20 172 1553
subst 1532 1533 1506 1550 1554
addS 18 1
law 1556
subst 1529 1530 1506 1555 1557
intro 1558
gen 1559
mp 1509 1527 1560
gen 1561
gen 1562
mp 24 1504 1563
intro 1564
+ 133 5
= 1082 1566
imp 14 1567
all 1568
= 434 2
ind 14
+ 0 5
= 1 1572
refl 2
law 1574
subst 1573 2 1 935 1575
subst 911 1 2 1576 440
mp 1570 1571 1577
= 1113 1
= 1117 1
s 13
+ 6 17
= 1 1582
spec 11 1 172
spec 10 5 1584
refl 1566
law 1586
subst 1583 1566 1581 1585 1587
= 1117 133
refl 9
law 1590
subst 1589 8 13 172 1591
subst 1580 1581 1566 1588 1592
subst 1579 9 1566 1593 1167
intro 1594
gen 1595
mp 1569 1578 1596
gen 1597
mp 16 1565 1598
intro 1599
+ 6 133
s 1082
= 1601 1602
imp 10 1603
all 1604
+ 133 0
= 1606 435
ind 10
+ 6 0
= 1609 1
subst 635 1 434 1520 660
add0 133
law 1612
subst 1610 133 435 1611 1613
mp 1607 1608 1614
+ 122 6
= 1616 1
s 7
+ 122 5
s 1619
= 1620 1
s 9
s 1117
= 1623 133
refl 1622
law 1625
subst 1624 9 1082 1542 1626
= 1620 133
refl 1618
law 1629
subst 1628 7 9 172 1630
subst 1621 1622 1602 1627 1631
addS 6 1
law 1633
subst 1617 1618 1602 1632 1634
intro 1635
gen 1636
mp 1605 1615 1637
gen 1638
mp 12 1600 1639
intro 1640
+ 0 133
= 1642 133
imp 3 1643
all 1644
+ 0 0
= 1646 0
ind 3
add0 0
law 1649
mp 1647 1648 1650
+ 0 6
= 1652 1
s 2
s 1572
= 1655 133
refl 1654
law 1657
subst 1656 2 1 172 1658
addS 0 1
law 1660
subst 1653 1654 133 1659 1661
intro 1662
gen 1663
mp 1645 1651 1664
mp 4 1641 1665"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → (((n1 + n3) = n0) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((n1 + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → (n3 = n4)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n2 = (Nat.succ 0)) ∧ ((n1 + n3) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((n2 = 0) ∧ (n3 = 0)))) → ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n1 + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n4 = 0))) → (n3 = n4)))))))) :=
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
