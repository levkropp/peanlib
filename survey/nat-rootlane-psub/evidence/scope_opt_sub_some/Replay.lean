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
= 14 1
imp 36 5
imp 12 37
imp 38 5
+ 1 13
= 40 0
imp 39 41
imp 41 39
imp 43 5
imp 42 44
imp 45 5
imp 35 46
all 47
all 48
all 49
all 50
all 51"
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
+ 1 57
v n4
= 130 131
= 17 116
imp 133 91
imp 134 44
imp 132 135
imp 135 132
hyp
+ 131 1
v n5
= 139 140
imp 141 44
all 142
imp 143 44
imp 144 44
= 0 116
= 117 116
imp 147 44
all 148
imp 149 44
= 117 5
imp 151 44
all 152
imp 153 44
= 0 1
imp 155 44
imp 154 156
spec 93 0 138
spec 157 116 158
spec 121 0 138
mp 150 159 160
= 1 57
= 17 0
= 5 0
imp 164 44
imp 163 165
s 140
+ 167 1
= 168 131
imp 169 44
all 170
imp 171 44
+ 57 5
= 173 131
imp 174 44
imp 133 175
imp 176 44
imp 144 177
imp 166 44
imp 172 179
imp 180 44
imp 178 181
mp 180 138 138
intro 183
intro 184
mp 182 138 185
intro 186
dne 187
+ 140 1
= 189 5
imp 190 44
all 191
imp 192 44
imp 193 44
= 7 140
imp 195 44
all 196
imp 197 44
imp 194 198
spec 128 57 138
spec 199 131 200
mp 145 201 138
mp 172 188 202
mp 163 138 138
intro 204
intro 205
mp 166 203 206
intro 207
dne 208
refl 17
law 210
subst 162 17 0 209 211
subst 155 17 116 138 212
mp 146 161 213
intro 214
dne 215
mp 132 138 216
intro 217
+ 5 131
= 219 1
mp 178 138 138
intro 221
intro 222
mp 182 138 223
intro 224
dne 225
mp 144 226 138
mp 174 138 138
intro 228
intro 229
mp 176 227 230
intro 231
dne 232
= 219 139
= 1 17
refl 5
law 236
subst 235 5 1 138 237
+ 131 5
= 1 239
+ 1 131
= 139 241
spec 15 57 138
spec 242 1 243
refl 58
law 245
subst 240 58 130 244 246
subst 234 1 5 238 247
subst 220 173 131 233 248
mp 132 138 249
intro 250
mp 145 218 251
intro 252
dne 253
intro 254
mp 49 138 138
intro 256
intro 257
mp 134 138 258
intro 259
dne 260
mp 49 255 261
intro 262
mp 133 138 138
intro 264
intro 265
mp 134 138 266
intro 267
dne 268
mp 133 263 269
intro 270
mp 135 271 138
intro 272
mp 137 138 273
mp 176 227 266
intro 275
dne 276
mp 133 138 277
= 173 58
= 130 13
= 57 5
imp 280 281
all 282
spec 41 5 138
spec 283 1 284
spec 39 57 285
+ 131 17
= 287 1
= 140 1
= 1 219
refl 130
law 291
subst 290 130 131 138 292
subst 289 130 58 247 293
subst 288 131 58 294 233
mp 279 286 295
mp 49 278 296
intro 297
intro 298
= 58 131
spec 142 1 138
= 239 1
subst 302 130 131 138 244
mp 300 301 303
intro 304
mp 144 299 305
intro 306
mp 136 274 307
intro 308
intro 309
gen 310
gen 311
gen 312
gen 313
gen 314
intro 315
= 1 5
imp 317 44
spec 114 1 138
spec 113 5 319
imp 66 44
= 8 57
imp 322 44
all 323
imp 324 44
imp 321 325
spec 110 5 138
spec 326 1 327
mp 104 328 138
mp 108 320 329
= 17 1
imp 331 66
spec 55 5 138
spec 332 1 333
refl 1
law 335
subst 317 1 5 138 336
mp 49 334 337
mp 53 138 338
intro 339
mp 318 330 340
intro 341
gen 342
gen 343
mp 129 316 344
intro 345
imp 47 121
spec 79 0 138
spec 347 1 348
spec 47 1 138
mp 47 349 350
gen 351
mp 122 346 352
intro 353
s 57
+ 355 1
= 356 17
imp 357 44
all 358
imp 359 44
spec 102 1 138
mp 96 361 138
s 131
+ 363 1
= 364 57
imp 365 44
all 366
imp 367 44
spec 366 1 138
+ 363 5
= 370 1
= 1 287
refl 173
law 373
subst 372 173 17 138 374
subst 162 17 173 375 211
= 370 139
subst 235 5 97 138 237
+ 116 130
+ 57 97
+ 131 6
= 1 381
= 381 1
+ 57 117
+ 116 5
+ 131 385
= 386 1
+ 116 58
+ 116 239
= 389 117
refl 388
law 391
subst 390 58 130 244 392
+ 131 117
+ 116 139
= 394 395
+ 140 8
+ 5 189
= 397 398
all 399
spec 29 57 138
spec 400 116 401
spec 396 1 402
subst 387 388 379 393 403
= 381 139
= 6 1
+ 1 116
spec 15 1 138
spec 14 116 408
+ 5 116
= 1 410
= 410 1
+ 1 0
s 413
+ 5 0
s 415
= 416 97
add0 1
law 418
refl 414
law 420
subst 417 413 1 419 421
addS 1 0
law 423
subst 412 414 97 422 424
refl 407
law 426
subst 411 407 97 425 427
subst 406 407 117 409 428
refl 380
law 430
subst 405 97 117 429 431
subst 383 384 379 404 432
subst 382 380 379 433 431
+ 116 57
+ 435 1
+ 116 131
+ 437 5
= 438 1
+ 437 1
= 440 395
+ 385 1
+ 116 8
= 442 443
all 444
spec 23 116 138
spec 445 57 446
spec 441 1 447
subst 439 388 379 393 448
= 370 13
= 363 1
+ 57 116
spec 242 116 243
+ 131 116
= 1 454
= 454 1
+ 57 0
s 457
+ 131 0
s 459
= 460 97
add0 57
law 462
refl 458
law 464
subst 461 457 57 463 465
addS 57 0
law 467
subst 456 458 355 466 468
refl 452
law 470
subst 455 452 355 469 471
subst 451 452 435 453 472
refl 356
law 474
subst 450 355 435 473 475
subst 371 436 379 449 476
subst 371 379 380 434 477
subst 377 97 5 378 478
subst 371 173 17 376 479
mp 357 369 480
intro 481
mp 368 138 482
intro 483
gen 484
mp 100 362 485
intro 486
dne 487
mp 360 138 488
intro 489
= 57 1
= 57 58
subst 317 1 0 138 336
= 1 457
+ 17 0
add0 17
law 496
refl 495
law 498
subst 494 495 17 497 499
subst 492 0 1 493 500
subst 491 25 5 138 501
mp 32 138 502
intro 503
dne 504
mp 360 138 505
intro 506
mp 96 490 507
intro 508
dne 509
mp 360 138 510
intro 511
gen 512
mp 52 138 513
intro 514
dne 515
intro 516
intro 517
gen 518
gen 519
mp 115 354 520
intro 521
imp 90 44
= 8 72
imp 524 44
all 525
imp 526 44
imp 523 527
all 528
imp 110 529
all 530
imp 47 44
= 8 0
imp 533 44
all 534
imp 535 44
imp 532 536
all 537
ind 110
mp 47 138 350
intro 540
dne 541
intro 542
gen 543
mp 538 539 544
= 25 355
imp 546 44
all 547
imp 548 44
= 8 363
imp 550 44
all 551
imp 552 44
spec 79 1 138
spec 78 17 554
= 139 5
imp 556 44
all 557
imp 558 44
imp 559 44
= 8 131
imp 561 44
all 562
imp 563 44
imp 560 564
spec 565 1 138
= 364 5
imp 567 44
all 568
imp 569 44
= 364 6
imp 571 44
all 572
imp 573 44
imp 559 574
spec 79 17 138
spec 575 1 576
mp 66 577 138
subst 570 97 5 378 578
mp 360 138 579
intro 580
mp 321 566 581
mp 325 555 582
subst 553 97 5 378 583
mp 549 138 584
intro 585
gen 586
mp 100 362 587
intro 588
dne 589
mp 527 138 590
intro 591
= 8 355
imp 593 44
all 594
imp 595 44
spec 47 6 138
subst 596 0 1 493 597
mp 527 138 598
intro 599
mp 96 592 600
intro 601
dne 602
intro 603
gen 604
intro 605
gen 606
mp 531 545 607
mp 111 522 608
intro 609
= 97 0
imp 611 44
= 6 97
imp 613 44
all 614
imp 615 44
imp 612 616
imp 102 617
all 618
= 0 0
imp 620 44
= 0 97
imp 622 44
all 623
imp 624 44
imp 621 625
ind 102
refl 0
law 628
mp 620 138 629
intro 630
dne 631
intro 632
mp 626 627 633
= 97 97
spec 614 1 138
refl 97
law 637
mp 635 636 638
intro 639
intro 640
intro 641
gen 642
mp 619 634 643
mp 103 610 644
intro 645
= 73 17
imp 647 44
all 648
imp 649 44
spec 85 5 138
= 356 5
imp 652 44
all 653
imp 654 44
imp 53 655
imp 360 656
= 364 17
imp 658 44
all 659
imp 660 44
imp 53 570
imp 661 662
all 663
spec 70 6 138
spec 664 1 665
spec 657 5 666
mp 90 667 138
spec 55 1 138
spec 54 5 669
mp 317 670 238
mp 108 668 671
mp 650 651 672
intro 673
intro 674
gen 675
gen 676
mp 94 646 677
intro 678
nz 1
law 680
+ 5 97
= 682 415
+ 1 6
= 684 413
= 6 0
imp 685 686
+ 1 72
= 688 13
= 72 5
imp 689 690
all 691
spec 41 97 138
spec 692 0 693
spec 687 5 694
+ 17 6
= 696 1
+ 72 5
= 698 1
= 1 495
add0 5
law 701
refl 415
law 703
subst 700 415 5 702 704
subst 699 5 415 705 138
+ 116 13
= 1 698
+ 116 17
+ 709 5
= 710 1
+ 116 18
= 712 117
= 25 37
spec 15 5 138
spec 714 1 715
refl 443
law 717
subst 713 8 13 716 718
+ 709 1
+ 116 25
= 720 721
spec 445 5 446
spec 722 1 723
subst 711 443 707 719 724
= 698 13
= 72 1
spec 714 116 715
+ 17 116
= 1 729
= 729 1
s 495
= 732 97
refl 416
law 734
subst 733 415 5 702 735
addS 5 0
law 737
subst 731 416 6 736 738
refl 410
law 740
subst 730 410 6 739 741
subst 727 410 385 728 742
refl 7
law 744
subst 726 6 385 743 745
subst 699 442 707 725 746
subst 708 7 707 747 745
+ 5 117
+ 17 385
= 750 1
+ 17 117
= 752 721
+ 57 8
+ 5 58
= 754 755
all 756
spec 29 5 138
spec 757 116 758
spec 753 1 759
subst 751 443 707 719 760
= 696 25
refl 682
law 763
subst 762 97 117 429 764
subst 697 749 707 761 765
subst 697 707 7 748 766
subst 697 7 415 706 767
mp 683 695 768
mp 611 681 769
mp 44 138 770
intro 771
gen 772
mp 83 138 773
intro 774
dne 775
intro 776
gen 777
mp 86 679 778
intro 779
= 356 72
imp 781 44
all 782
imp 783 44
spec 782 1 138
+ 355 5
= 786 97
= 1 173
refl 25
law 789
subst 788 25 5 138 790
subst 235 5 25 791 237
= 786 1
+ 116 37
s 25
s 173
= 1 796
= 796 1
+ 37 116
+ 5 57
+ 800 116
= 801 1
+ 1 709
= 749 443
spec 29 1 138
spec 28 116 805
spec 804 17 806
+ 1 729
+ 5 452
= 809 8
= 58 130
spec 15 17 138
spec 811 116 812
refl 808
law 814
subst 810 729 709 813 815
+ 800 1
= 817 755
spec 23 1 138
spec 22 17 819
spec 818 116 820
subst 802 808 803 816 821
subst 802 803 794 807 822
s 37
= 1 801
+ 37 0
s 826
+ 800 0
s 828
= 829 97
add0 37
law 831
refl 827
law 833
subst 830 826 37 832 834
addS 37 0
law 836
subst 802 827 824 835 837
refl 799
law 839
subst 825 799 824 838 840
= 796 97
spec 811 1 812
refl 795
law 844
subst 842 25 37 843 845
subst 798 824 799 841 846
subst 798 799 794 823 847
subst 797 795 794 848 845
+ 435 5
= 850 1
+ 116 173
= 852 117
refl 721
law 854
subst 853 25 37 843 855
= 436 388
spec 445 17 446
spec 857 1 858
subst 851 721 794 856 859
= 786 13
= 355 1
= 1 452
= 452 1
= 458 97
refl 732
law 866
subst 865 495 17 497 867
addS 17 0
law 869
subst 864 732 72 868 870
refl 729
law 872
subst 863 729 72 871 873
subst 862 729 709 813 874
refl 73
law 876
subst 861 72 709 875 877
subst 793 720 794 860 878
subst 793 794 795 849 879
subst 787 25 5 792 880
mp 74 785 881
intro 882
mp 784 138 883
intro 884
gen 885
mp 52 138 886
intro 887
dne 888
intro 889
gen 890
gen 891
mp 80 780 892
intro 893
= 139 17
imp 895 44
all 896
imp 897 44
= 189 57
imp 899 44
all 900
imp 901 44
+ 131 8
= 903 17
spec 900 8 138
+ 140 18
= 906 1
subst 240 58 17 138 246
subst 162 17 58 908 211
= 906 13
= 1 131
+ 140 17
= 1 912
refl 239
law 914
subst 913 239 57 138 915
refl 57
law 917
subst 911 57 239 916 918
+ 1 219
+ 239 1
+ 912 5
= 1 922
= 922 1
+ 219 1
+ 17 140
+ 926 5
= 927 1
+ 5 241
spec 757 1 758
spec 27 131 930
+ 5 139
+ 140 5
+ 17 933
= 934 25
+ 1 140
= 189 936
spec 15 131 138
spec 937 1 938
refl 932
law 940
subst 935 139 241 939 941
+ 926 1
+ 17 189
= 943 944
+ 173 1
= 946 754
all 947
spec 23 5 138
spec 948 131 949
spec 945 1 950
subst 928 932 929 942 951
subst 928 929 920 931 952
= 922 13
spec 937 5 938
refl 921
law 956
subst 954 239 219 955 957
subst 924 925 920 953 958
subst 923 921 920 959 957
+ 131 13
+ 5 17
+ 140 962
= 963 1
+ 1 239
+ 5 912
= 966 8
refl 965
law 968
subst 967 239 219 955 969
v n6
+ 971 8
+ 971 1
+ 5 973
= 972 974
all 975
spec 29 131 138
spec 976 1 977
spec 399 5 978
subst 964 965 920 970 979
= 906 189
refl 903
law 982
subst 981 8 13 716 983
subst 907 961 920 980 984
subst 907 920 921 960 985
subst 910 239 57 919 986
subst 907 58 17 909 987
mp 904 905 988
intro 989
mp 902 138 990
intro 991
gen 992
mp 61 138 993
intro 994
dne 995
mp 898 138 996
intro 997
gen 998
mp 61 138 999
intro 1000
dne 1001
intro 1002
intro 1003
gen 1004
gen 1005
gen 1006
mp 71 894 1007
intro 1008
= 415 1
spec 51 0 138
= 495 1
subst 1012 5 1 138 702
mp 1010 1011 1013
intro 1014
intro 1015
gen 1016
gen 1017
mp 56 1009 1018
intro 1019
spec 45 1 138
spec 3 1 138
mp 3 1021 1022
intro 1023
gen 1024
mp 48 1020 1025
intro 1026
= 58 25
= 57 17
imp 1028 1029
= 139 8
= 131 5
imp 1031 1032
all 1033
spec 35 17 138
spec 1034 5 1035
spec 1030 1 1036
= 173 1
= 800 1
spec 14 5 408
subst 1039 13 8 1040 138
subst 1038 37 8 1041 843
mp 31 1037 1042
intro 1043
gen 1044
gen 1045
gen 1046
mp 42 1027 1047
intro 1048
+ 17 97
= 1050 682
imp 1051 32
imp 33 1052
all 1053
= 415 413
imp 1055 49
ind 33
subst 1012 413 1 419 138
subst 331 415 1 1058 705
intro 1059
mp 1056 1057 1060
= 795 9
inj 25 8
law 1063
+ 57 6
= 1065 1
addS 5 1
law 1067
subst 1066 682 9 1068 138
= 1 1065
addS 17 1
law 1071
refl 1050
law 1073
subst 1070 1050 795 1072 1074
subst 798 1050 9 1069 1075
mp 1062 1064 1076
mp 31 138 1077
intro 1078
intro 1079
gen 1080
mp 1054 1061 1081
gen 1082
gen 1083
mp 36 1049 1084
intro 1085
+ 57 18
= 1087 1
+ 57 17
+ 1089 5
= 1090 1
+ 962 1
+ 17 57
+ 1093 1
+ 17 58
= 1094 1095
spec 948 17 949
spec 1096 1 1097
= 1090 13
spec 811 5 812
refl 19
law 1101
subst 1099 18 962 1100 1102
subst 1091 1092 26 1098 1103
= 1 1090
+ 1089 1
+ 57 25
= 1106 1107
= 921 903
all 1109
spec 23 17 138
spec 1110 5 1111
spec 1108 1 1112
subst 1105 19 20 1113 1102
subst 1088 19 26 1104 1114
gen 1115
gen 1116
gen 1117
mp 30 1086 1118
intro 1119
+ 18 97
+ 17 682
= 1121 1122
imp 21 1123
all 1124
+ 8 0
+ 5 413
= 1126 1127
ind 21
+ 18 0
= 1130 1
= 18 25
= 1 415
refl 413
law 1134
subst 1133 413 1 419 1135
refl 8
law 1137
subst 1132 1 413 1136 1138
add0 8
law 1140
subst 1131 8 1127 1139 1141
mp 1128 1129 1142
+ 1089 6
= 1144 1
s 19
s 1090
= 1147 1
s 20
s 1087
= 1150 1
+ 17 9
s 18
+ 57 1153
= 1154 58
= 1 696
subst 1156 682 9 1068 764
refl 1152
law 1158
subst 1155 9 682 1157 1159
= 1 1154
addS 17 8
law 1162
subst 1161 1152 1149 1163 1159
subst 1151 1152 1122 1160 1164
= 1147 97
refl 1146
law 1167
subst 1166 19 20 138 1168
subst 1148 1149 1122 1165 1169
addS 18 1
law 1171
subst 1145 1146 1122 1170 1172
intro 1173
gen 1174
mp 1125 1143 1175
gen 1176
gen 1177
mp 24 1120 1178
intro 1179
+ 97 5
= 682 1181
imp 14 1182
all 1183
= 413 2
ind 14
+ 0 5
= 1 1187
refl 2
law 1189
subst 1188 2 1 1022 1190
subst 1010 1 2 1191 419
mp 1185 1186 1192
= 1153 1
s 13
+ 6 17
= 1 1196
spec 11 1 138
spec 10 5 1198
refl 1181
law 1200
subst 1197 1181 1195 1199 1201
= 1153 97
refl 9
law 1204
subst 1203 8 13 138 1205
subst 1194 1195 1181 1202 1206
subst 697 9 1181 1207 1068
intro 1208
gen 1209
mp 1184 1193 1210
gen 1211
mp 16 1180 1212
intro 1213
+ 6 97
s 682
= 1215 1216
imp 10 1217
all 1218
+ 97 0
= 1220 414
ind 10
+ 6 0
= 1223 1
subst 613 1 413 1136 638
add0 97
law 1226
subst 1224 97 414 1225 1227
mp 1221 1222 1228
+ 72 6
= 1230 1
s 7
s 698
= 1233 1
s 9
s 1153
= 1236 97
refl 1235
law 1238
subst 1237 9 682 1157 1239
= 1233 97
refl 1232
law 1242
subst 1241 7 9 138 1243
subst 1234 1235 1216 1240 1244
addS 6 1
law 1246
subst 1231 1232 1216 1245 1247
intro 1248
gen 1249
mp 1219 1229 1250
gen 1251
mp 12 1214 1252
intro 1253
+ 0 97
= 1255 97
imp 3 1256
all 1257
+ 0 0
= 1259 0
ind 3
add0 0
law 1262
mp 1260 1261 1263
+ 0 6
= 1265 1
s 2
s 1187
= 1268 97
refl 1267
law 1270
subst 1269 2 1 138 1271
addS 0 1
law 1273
subst 1266 1267 97 1272 1274
intro 1275
gen 1276
mp 1258 1264 1277
mp 4 1254 1278"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → (((n1 + n3) = n0) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → False)) → False) → ((((((n2 = (Nat.succ 0)) → ((n3 = n4) → False)) → False) → ((n4 + n1) = n0)) → ((((n4 + n1) = n0) → (((n2 = (Nat.succ 0)) → ((n3 = n4) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n2 = (Nat.succ 0)) ∧ ((n1 + n3) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((n2 = 0) ∧ (n3 = 0)))) → ((((n2 = (Nat.succ 0)) ∧ (n3 = n4)) → ((n4 + n1) = n0)) ∧ (((n4 + n1) = n0) → ((n2 = (Nat.succ 0)) ∧ (n3 = n4)))))))))) :=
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
