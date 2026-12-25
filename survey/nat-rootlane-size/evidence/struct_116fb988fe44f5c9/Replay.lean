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
  peanis_table% "v n1
z
= 0 1
v n0
= 3 1
imp 2 4
bot
imp 2 6
s 1
s 8
+ 9 3
= 10 8
imp 11 6
all 12
imp 13 6
imp 14 4
v n2
= 16 1
imp 17 4
= 10 9
imp 19 6
all 20
imp 21 6
+ 8 3
v n3
= 23 24
imp 25 6
all 26
imp 27 6
* 8 0
s 29
= 10 30
imp 31 6
all 32
imp 33 6
* 3 30
+ 35 8
= 16 36
imp 37 6
all 38
imp 39 6
imp 40 6
imp 34 41
imp 42 6
s 16
+ 44 3
v n6
= 45 46
imp 47 6
all 48
imp 49 6
s 0
+ 51 3
* 44 24
s 53
= 52 54
imp 55 6
all 56
imp 57 6
v n4
* 3 54
+ 60 0
= 59 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 58 66
imp 67 6
* 0 9
s 69
+ 70 3
s 44
* 72 24
s 73
= 71 74
imp 75 6
all 76
imp 77 6
* 3 74
+ 79 69
= 59 80
imp 81 6
all 82
imp 83 6
imp 84 6
imp 78 85
imp 86 6
imp 68 87
imp 50 88
all 89
all 90
s 24
+ 92 3
s 59
* 94 0
s 95
= 93 96
imp 97 6
all 98
imp 99 6
* 3 96
+ 101 24
= 16 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 91 110
imp 111 6
imp 112 6
imp 43 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
+ 0 3
= 122 59
imp 123 6
all 124
imp 125 6
+ 94 3
= 127 69
imp 128 6
all 129
imp 130 6
imp 131 6
imp 126 132
imp 133 6
imp 134 6
imp 121 135
imp 136 6
imp 137 6
all 138
imp 139 6
imp 28 140
imp 22 141
imp 142 6
imp 18 143
imp 144 6
imp 145 6
imp 15 146
imp 147 6
s 3
= 0 149
imp 148 150
all 151
imp 7 152
imp 153 6
imp 5 154
imp 155 6
imp 156 4
all 157
imp 158 4
imp 4 158
imp 160 6
imp 159 161
imp 162 6
all 163"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 232 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 420 1
= 563 253
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 456 584
imp 451 585
imp 447 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 252 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 292 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 308 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 252 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 400
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 252 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 252
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 232 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 296 376
all 1330
all 1331
imp 473 89
all 1333
imp 1334 89
all 1335
all 1336
= 70 5
imp 1338 89
all 1339
imp 1340 89
imp 192 108
imp 1341 1342
all 1343
all 1344
imp 831 89
all 1346
imp 1347 89
all 1348
all 1349
= 563 533
imp 1351 89
all 1352
imp 1353 89
+ 538 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 1362 89
imp 786 1363
imp 1364 89
imp 1365 89
imp 232 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 797 104
imp 1374 1375
all 1376
all 1377
all 1378
all 1379
imp 399 527
all 1381
all 1382
imp 1383 436
imp 1384 89
imp 1385 89
imp 232 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
+ 400 395
= 169 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 527
all 1400
all 1401
* 252 112
s 1403
+ 1404 1
+ 395 127
s 1406
* 1407 5
s 1408
= 1405 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 1403
= 17 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
imp 1402 1423
imp 1424 89
imp 1425 89
imp 232 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1394 1434
all 1435
all 1436
imp 831 1437
all 1438
all 1439
all 1440
= 169 400
imp 1442 89
all 1443
imp 1444 89
imp 1445 527
all 1446
all 1447
* 748 5
s 1449
= 563 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 127
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1448 1464
imp 1465 89
imp 1466 89
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 558 1341
imp 1475 1476
imp 132 1477
all 1478
all 1479
all 1480
all 1481
all 1482
= 304 252
imp 1484 89
all 1485
imp 1486 89
imp 558 108
imp 1475 1488
imp 132 1489
imp 1487 1490
all 1491
all 1492
all 1493
all 1494
all 1495
= 217 252
imp 1497 89
all 1498
imp 1499 89
+ 252 1
= 1501 51
imp 1502 89
all 1503
imp 1504 89
imp 1505 505
= 112 0
imp 1507 505
v n10
* 5 1509
s 1510
+ 1511 1
= 1512 258
imp 1513 89
all 1514
imp 1515 89
+ 263 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 251 1524
imp 1445 1525
all 1526
all 1527
= 330 1450
imp 1529 89
all 1530
imp 1531 89
+ 1455 112
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1540 89
imp 1528 1541
imp 1542 89
imp 1543 89
imp 232 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 8 252
imp 1553 89
all 1554
imp 1555 89
+ 531 1
= 1557 691
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 89
imp 1552 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 945 1570
imp 1500 1571
imp 1572 89
imp 1508 1573
imp 1574 89
imp 1575 89
imp 1506 1576
imp 1577 89
= 330 17
imp 1579 89
all 1580
imp 1581 89
= 563 5
imp 1583 89
all 1584
imp 1585 89
imp 1394 1586
imp 1582 1587
imp 1578 1588
imp 945 1589
imp 1500 1590
all 1591
all 1592
all 1593
all 1594
all 1595
imp 296 191
imp 297 191
= 304 355
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1306 1603
imp 1604 89
imp 1605 89
imp 831 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1302 1611
imp 303 1612
imp 1613 89
imp 1598 1614
imp 1615 89
imp 1616 89
imp 1597 1617
imp 1618 89
imp 1619 191
all 1620
all 1621
imp 473 191
imp 391 1623
all 1624
all 1625
all 1626
imp 503 191
imp 505 191
imp 1394 571
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 499 1634
imp 495 1635
imp 1636 89
imp 1629 1637
imp 1638 89
imp 1639 89
imp 1628 1640
imp 1641 89
imp 1642 104
imp 584 1643
all 1644
all 1645
all 1646
all 1647
imp 393 89
= 217 51
imp 1650 89
all 1651
imp 1652 89
imp 1653 191
= 217 216
imp 1655 89
all 1656
imp 1657 89
* 5 216
s 1659
+ 1660 1
= 1661 258
imp 1662 89
all 1663
imp 1664 89
+ 263 1659
= 127 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 251 1673
imp 399 1674
all 1675
all 1676
imp 1677 436
imp 1678 89
imp 1679 89
imp 232 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
= 563 1659
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 562 1693
imp 1694 89
imp 1695 89
imp 1688 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 499 1701
imp 1658 1702
imp 1703 89
imp 1629 1704
imp 1705 89
imp 1706 89
imp 1654 1707
imp 1708 89
imp 1709 194
all 1710
imp 1649 1711
imp 1712 89
imp 394 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
all 1718
imp 1715 191
all 1720
imp 191 1721
imp 1721 191
hyp
= 330 1659
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 451 1729
imp 1730 89
imp 1731 89
imp 1688 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 387 1737
imp 1658 1738
imp 1739 89
imp 394 1740
imp 1741 89
imp 1742 89
imp 1654 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
spec 1336 216 1724
spec 1748 1 1749
imp 505 89
imp 1507 191
= 1557 1659
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1556 1757
imp 1758 89
imp 1759 89
imp 1688 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 945 1765
imp 1658 1766
imp 1767 89
imp 1752 1768
imp 1769 89
imp 1770 89
imp 1654 1771
imp 1772 89
imp 1773 194
all 1774
imp 1751 1775
imp 1776 89
imp 1629 1777
imp 1778 89
imp 1779 89
all 1780
spec 1718 5 1724
= 0 6
= 0 1
imp 1784 89
imp 308 1785
spec 189 0 1724
spec 1786 6 1787
spec 483 5 1724
mp 1259 1788 1789
= 1 168
= 168 1
imp 1507 89
= 127 0
imp 1794 191
= 8 395
imp 1796 89
all 1797
imp 1798 89
+ 748 1
= 1800 1659
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1799 1805
imp 1806 89
imp 1807 89
imp 1688 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1487 1813
imp 1658 1814
imp 1815 89
imp 1795 1816
imp 1817 89
imp 1818 89
imp 1654 1819
imp 1820 89
imp 1821 194
all 1822
imp 1793 1823
imp 1824 89
imp 1752 1825
imp 1826 89
imp 1827 191
spec 1828 1 1724
mp 1779 1829 1724
= 1 5
imp 1653 393
imp 510 1674
all 1833
all 1834
imp 1835 547
imp 1836 89
imp 1837 89
imp 232 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 1696
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 499 1851
imp 1658 1852
imp 1853 89
imp 506 1854
imp 1855 89
imp 1856 89
imp 1832 1857
imp 1858 89
mp 1776 1724 1724
intro 1860
intro 1861
mp 1778 1724 1862
intro 1863
dne 1864
mp 1751 1865 1724
spec 1774 5 1866
mp 1859 1867 1724
refl 1
law 1869
subst 1831 1 6 1868 1870
subst 1792 1 0 1830 1871
refl 6
law 1873
subst 1791 6 0 1872 1874
mp 1783 1790 1875
mp 89 1724 1876
intro 1877
gen 1878
mp 1781 1782 1879
intro 1880
dne 1881
mp 89 1724 1882
intro 1883
gen 1884
mp 1747 1750 1885
intro 1886
dne 1887
intro 1888
dne 1889
intro 1890
mp 1723 1724 1891
mp 394 1724 1724
intro 1893
intro 1894
mp 1714 1724 1895
intro 1896
dne 1897
mp 393 1898 1724
intro 1899
gen 1900
intro 1901
mp 1722 1892 1902
intro 1903
gen 1904
intro 1905
imp 1781 89
= 193 0
imp 393 1908
= 6 193
imp 1709 1910
all 1911
imp 1649 1912
imp 1913 89
imp 1909 1914
imp 1915 89
spec 1780 193 1724
mp 393 1724 1724
intro 1918
dne 1919
intro 1920
mp 1909 1724 1921
= 168 193
imp 1653 505
imp 1445 1674
all 1925
all 1926
imp 1927 1541
imp 1928 89
imp 1929 89
imp 232 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 1760
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 945 1943
imp 1658 1944
imp 1945 89
imp 1508 1946
imp 1947 89
imp 1948 89
imp 1924 1949
imp 1950 89
= 17 1
imp 1773 1952
imp 1951 1953
imp 1794 393
imp 1846 1808
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1487 1960
imp 1658 1961
imp 1962 89
imp 1955 1963
imp 1964 89
imp 1965 89
imp 1832 1966
imp 1967 89
imp 1821 104
imp 1968 1969
all 1970
imp 1709 104
imp 1859 1972
all 1973
all 1974
spec 1647 216 1724
spec 1975 17 1976
spec 1971 5 1977
spec 1954 1 1978
mp 1859 1979 1724
mp 1709 1980 1724
subst 1923 5 1 1981 1874
intro 1982
gen 1983
intro 1984
mp 1913 1922 1985
intro 1986
mp 1916 1917 1987
intro 1988
mp 1907 1724 1989
intro 1990
gen 1991
mp 1747 1750 1992
intro 1993
dne 1994
mp 1718 1724 1995
intro 1996
= 0 193
imp 1745 1998
all 1999
imp 192 2000
imp 2001 89
imp 299 2002
imp 2003 89
spec 1716 0 1724
refl 0
law 2006
intro 2007
mp 299 1724 2008
mp 191 1724 1724
intro 2010
dne 2011
intro 2012
mp 2001 2009 2013
intro 2014
mp 2004 2005 2015
intro 2016
mp 1718 1724 2017
intro 2018
mp 192 1997 2019
intro 2020
dne 2021
gen 2022
mp 1719 1906 2023
intro 2024
imp 503 89
imp 451 1952
imp 121 2027
spec 214 5 1724
spec 2028 1 2029
imp 292 89
spec 490 1 1724
spec 489 5 2032
imp 1505 191
imp 399 1525
all 2035
all 2036
imp 2037 436
imp 2038 89
imp 2039 89
imp 232 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1565
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 945 2053
imp 1500 2054
imp 2055 89
imp 1752 2056
imp 2057 89
imp 2058 89
imp 2034 2059
imp 2060 89
imp 2061 2053
imp 945 2062
imp 1500 2063
= 217 395
imp 2065 89
all 2066
imp 2067 89
+ 395 1
= 2069 51
imp 2070 89
all 2071
imp 2072 89
imp 2073 191
v n11
* 5 2075
s 2076
+ 2077 1
= 2078 258
imp 2079 89
all 2080
imp 2081 89
+ 263 2076
= 127 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
imp 251 2090
imp 399 2091
all 2092
all 2093
imp 2094 436
imp 2095 89
imp 2096 89
imp 232 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
= 330 310
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 451 2110
imp 2111 89
imp 2112 89
imp 2105 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 387 2118
imp 2068 2119
imp 2120 89
imp 394 2121
imp 2122 89
imp 2123 89
imp 2074 2124
imp 2125 89
imp 2126 2118
imp 387 2127
imp 2068 2128
all 2129
spec 478 112 1724
spec 2130 17 2131
spec 2064 5 2132
mp 495 2133 1724
mp 499 2134 1724
mp 584 2135 1724
= 563 127
imp 2137 89
all 2138
imp 2139 89
spec 181 112 1724
= 1557 17
imp 2142 89
all 2143
imp 2144 89
= 1557 5
imp 2146 89
all 2147
imp 2148 89
imp 108 2149
imp 2145 2150
= 1800 17
imp 2152 89
all 2153
imp 2154 89
= 1800 5
imp 2156 89
all 2157
imp 2158 89
imp 108 2159
imp 2155 2160
all 2161
spec 125 329 1724
spec 2162 1 2163
spec 2151 112 2164
imp 1505 393
imp 1507 393
imp 510 1525
all 2168
all 2169
imp 2170 547
imp 2171 89
imp 2172 89
imp 232 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 1565
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 945 2186
imp 1500 2187
imp 2188 89
imp 2167 2189
imp 2190 89
imp 2191 89
imp 2166 2192
imp 2193 89
imp 2073 505
imp 1794 505
imp 1445 2091
all 2197
all 2198
imp 2199 1541
imp 2200 89
imp 2201 89
imp 232 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
= 1800 310
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 1799 2215
imp 2216 89
imp 2217 89
imp 2210 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 1487 2223
imp 2068 2224
imp 2225 89
imp 2196 2226
imp 2227 89
imp 2228 89
imp 2195 2229
imp 2230 89
= 330 127
imp 2232 89
all 2233
imp 2234 89
imp 1552 2149
imp 2235 2236
imp 2231 2237
imp 1487 2238
imp 2068 2239
= 217 309
imp 2241 89
all 2242
imp 2243 89
= 304 395
imp 2245 89
all 2246
imp 2247 89
+ 309 1
= 2249 51
imp 2250 89
all 2251
imp 2252 89
imp 2253 1507
= 252 0
imp 2255 1507
= 169 511
imp 2257 89
all 2258
imp 2259 89
v n12
* 5 2261
s 2262
+ 2263 1
= 2264 258
imp 2265 89
all 2266
imp 2267 89
+ 263 2262
= 127 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2268 2274
imp 2275 89
imp 251 2276
imp 2260 2277
all 2278
all 2279
s 309
* 2281 5
s 2282
= 330 2283
imp 2284 89
all 2285
imp 2286 89
* 1 2283
+ 2288 112
= 17 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
imp 2296 89
imp 2280 2297
imp 2298 89
imp 2299 89
imp 232 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
= 8 309
imp 2309 89
all 2310
imp 2311 89
+ 2281 1
= 2313 401
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 2320 89
imp 2308 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2248 2326
imp 2244 2327
imp 2328 89
imp 2256 2329
imp 2330 89
imp 2331 89
imp 2254 2332
imp 2333 89
= 563 17
imp 2335 89
all 2336
imp 2337 89
imp 2105 2159
imp 2338 2339
imp 2334 2340
imp 2248 2341
imp 2244 2342
all 2343
= 217 400
imp 2345 89
all 2346
imp 2347 89
= 304 309
imp 2349 89
all 2350
imp 2351 89
+ 400 1
= 2353 51
imp 2354 89
all 2355
imp 2356 89
imp 2357 505
= 395 0
imp 2359 505
v n13
* 5 2361
s 2362
+ 2363 1
= 2364 258
imp 2365 89
all 2366
imp 2367 89
+ 263 2362
= 127 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
imp 251 2376
imp 1445 2377
all 2378
all 2379
imp 2380 1541
imp 2381 89
imp 2382 89
imp 232 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
= 8 400
imp 2392 89
all 2393
imp 2394 89
s 400
+ 2396 1
= 2397 512
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
imp 2404 89
imp 2391 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2352 2410
imp 2348 2411
imp 2412 89
imp 2360 2413
imp 2414 89
imp 2415 89
imp 2358 2416
imp 2417 89
imp 399 2277
all 2419
all 2420
imp 2421 436
imp 2422 89
imp 2423 89
imp 232 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
= 2313 5
imp 2433 89
all 2434
imp 2435 89
imp 2432 2436
imp 1582 2437
imp 2418 2438
imp 2352 2439
imp 2348 2440
all 2441
all 2442
= 217 511
imp 2444 89
all 2445
imp 2446 89
+ 511 1
= 2448 51
imp 2449 89
all 2450
imp 2451 89
imp 2452 505
v n14
* 5 2454
s 2455
+ 2456 1
= 2457 258
imp 2458 89
all 2459
imp 2460 89
+ 263 2455
= 127 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2461 2467
imp 2468 89
imp 251 2469
imp 1445 2470
all 2471
all 2472
imp 2473 1541
imp 2474 89
imp 2475 89
imp 232 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
= 1557 1510
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 1556 2489
imp 2490 89
imp 2491 89
imp 2484 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 945 2497
imp 2447 2498
imp 2499 89
imp 1508 2500
imp 2501 89
imp 2502 89
imp 2453 2503
imp 2504 89
imp 399 2377
all 2506
all 2507
imp 2508 436
imp 2509 89
imp 2510 89
imp 232 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 1586
imp 1582 2520
imp 2505 2521
imp 945 2522
imp 2447 2523
all 2524
all 2525
all 2526
spec 1595 127 1724
spec 2527 112 2528
spec 2443 5 2529
spec 2344 17 2530
spec 2240 1 2531
mp 1500 2532 1724
mp 945 2533 1724
mp 2194 2534 1724
mp 1201 2535 1724
mp 558 2536 1724
mp 1586 2165 2537
mp 562 2538 1724
mp 2140 2141 2539
intro 2540
mp 567 1724 1724
intro 2542
intro 2543
mp 569 1724 2544
intro 2545
dne 2546
mp 567 2541 2547
intro 2548
mp 562 1724 1724
intro 2550
intro 2551
mp 569 1724 2552
intro 2553
dne 2554
mp 562 2549 2555
intro 2556
mp 570 1724 1724
intro 2558
intro 2559
mp 572 1724 2560
intro 2561
dne 2562
mp 570 2557 2563
intro 2564
mp 558 1724 1724
intro 2566
intro 2567
mp 572 1724 2568
intro 2569
dne 2570
mp 558 2565 2571
intro 2572
mp 573 2573 1724
mp 89 1724 2574
intro 2575
gen 2576
mp 575 2136 2577
intro 2578
dne 2579
intro 2580
mp 2031 2033 2581
mp 108 2030 2582
= 330 5
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2588 451
spec 490 5 1724
spec 2589 1 2590
spec 2064 1 2132
mp 495 2592 1724
mp 499 2593 1724
mp 1642 2594 1724
imp 2073 1507
imp 1794 1507
imp 2260 2091
all 2598
all 2599
imp 2600 2297
imp 2601 89
imp 2602 89
imp 232 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 2218
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 1487 2616
imp 2068 2617
imp 2618 89
imp 2597 2619
imp 2620 89
imp 2621 89
imp 2596 2622
imp 2623 89
imp 2181 2149
imp 840 2625
imp 2624 2626
imp 1487 2627
imp 2068 2628
imp 2253 1794
imp 2255 1794
= 169 1509
imp 2632 89
all 2633
imp 2634 89
imp 2635 2277
all 2636
all 2637
* 2396 5
s 2639
= 330 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 112
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
imp 2653 89
imp 2638 2654
imp 2655 89
imp 2656 89
imp 232 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 2321
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2248 2670
imp 2244 2671
imp 2672 89
imp 2631 2673
imp 2674 89
imp 2675 89
imp 2630 2676
imp 2677 89
imp 2145 2339
imp 2678 2679
imp 2248 2680
imp 2244 2681
all 2682
spec 2443 17 2529
spec 2683 5 2684
spec 2629 1 2685
mp 1500 2686 1724
mp 945 2687 1724
mp 1578 2688 1724
mp 1582 2689 1724
mp 1394 2690 1724
mp 1586 2165 2691
mp 562 2692 1724
mp 2140 2141 2693
intro 2694
mp 567 2695 2547
intro 2696
mp 562 2697 2555
intro 2698
mp 1630 1724 2560
intro 2700
dne 2701
mp 570 2699 2702
intro 2703
mp 1394 1724 1724
intro 2705
intro 2706
mp 1630 1724 2707
intro 2708
dne 2709
mp 1394 2704 2710
intro 2711
mp 1631 2712 1724
mp 89 1724 2713
intro 2714
gen 2715
mp 1633 2595 2716
intro 2717
dne 2718
intro 2719
mp 488 2591 2720
mp 204 2583 2721
intro 2722
= 0 17
imp 2724 89
= 2 112
imp 2726 89
all 2727
imp 2728 89
imp 1785 308
imp 97 2730
spec 210 0 1724
spec 2731 17 2732
spec 97 17 1724
mp 2729 2733 2734
subst 191 0 17 1724 2007
mp 505 1724 2736
intro 2737
mp 2725 2735 2738
mp 499 2723 2739
intro 2740
= 1501 5
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
= 7 252
imp 2747 89
all 2748
imp 2749 89
imp 2746 2750
spec 486 112 1724
spec 2751 51 2752
mp 2026 2753 1724
mp 495 2741 2754
mp 104 1724 2755
intro 2756
= 304 253
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 1306 2762
imp 2763 89
imp 2764 89
imp 1394 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 1302 2770
imp 495 2771
imp 2772 89
imp 1598 2773
imp 2774 89
imp 2775 89
imp 1628 2776
imp 2777 89
= 304 691
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 1306 2783
imp 2784 89
imp 2785 89
imp 2048 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 1302 2791
imp 1500 2792
imp 2793 89
imp 1598 2794
imp 2795 89
imp 2796 89
imp 2034 2797
imp 2798 89
imp 2799 191
spec 1621 112 1724
spec 2800 1 2801
= 169 691
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 204 2807
imp 2808 89
imp 2809 89
imp 2181 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 308 2815
imp 1500 2816
imp 2817 89
imp 855 2818
imp 2819 89
imp 2820 89
imp 2166 2821
imp 2822 89
subst 2823 17 0 1724 1724
mp 2778 2802 2824
subst 1831 1 0 2825 1870
imp 297 393
imp 558 2765
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 1302 2832
imp 495 2833
imp 2834 89
imp 2827 2835
imp 2836 89
imp 2837 89
imp 504 2838
imp 2839 89
spec 2800 5 2801
imp 191 505
imp 1552 2810
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 308 2847
imp 1500 2848
imp 2849 89
imp 2842 2850
imp 2851 89
imp 2852 89
imp 1506 2853
imp 2854 89
subst 2855 17 0 1724 1724
mp 2840 2841 2856
subst 1952 0 1 2826 2857
mp 104 1724 2858
intro 2859
mp 1751 2757 2860
intro 2861
dne 2862
mp 104 1724 2863
intro 2864
imp 2061 191
imp 1505 2866
imp 2126 191
imp 2073 2868
all 2869
spec 1626 112 1724
spec 2870 17 2871
spec 2867 1 2872
mp 503 2873 1724
mp 1642 2874 1724
subst 1831 1 0 2875 1870
spec 2867 5 2872
mp 503 2877 1724
mp 584 2878 1724
subst 1952 0 1 2876 2879
mp 104 1724 2880
intro 2881
mp 2026 2865 2882
intro 2883
dne 2884
intro 2885
intro 2886
gen 2887
gen 2888
gen 2889
gen 2890
mp 1648 2025 2891
intro 2892
mp 392 1724 1724
intro 2894
intro 2895
mp 472 1724 2896
intro 2897
dne 2898
mp 391 2899 1724
intro 2900
intro 2901
gen 2902
gen 2903
gen 2904
mp 1627 2893 2905
intro 2906
mp 1616 1724 1724
intro 2908
intro 2909
mp 1618 1724 2910
intro 2911
dne 2912
mp 1598 1724 1724
intro 2914
intro 2915
mp 1615 2913 2916
intro 2917
dne 2918
mp 297 2919 2007
intro 2920
gen 2921
gen 2922
mp 1622 2907 2923
intro 2924
imp 2105 2218
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 1487 2930
imp 2068 2931
imp 2932 89
imp 1795 2933
imp 2934 89
imp 2935 89
imp 2074 2936
imp 2937 89
imp 2938 2930
imp 1487 2939
imp 2068 2940
imp 2253 191
= 330 401
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 451 2947
imp 2948 89
imp 2949 89
imp 2432 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 387 2955
imp 2244 2956
imp 2957 89
imp 394 2958
imp 2959 89
imp 2960 89
imp 2942 2961
imp 2962 89
imp 2963 2955
imp 387 2964
imp 2244 2965
all 2966
spec 478 127 1724
spec 2967 112 2968
spec 2941 17 2969
mp 1500 2970 1724
mp 945 2971 1724
mp 1578 2972 1724
+ 691 1
= 2974 17
imp 2975 89
all 2976
imp 2977 89
* 17 309
= 1800 2979
imp 2980 89
all 2981
imp 2982 89
+ 2979 1
= 2984 5
imp 2985 89
all 2986
imp 2987 89
imp 2988 2159
imp 2983 2989
= 2313 17
imp 2991 89
all 2992
imp 2993 89
imp 108 2436
imp 2994 2995
all 2996
* 1 252
spec 125 420 1724
spec 2997 2998 2999
spec 2990 5 3000
mp 1561 3001 1724
imp 2170 1363
imp 3003 89
imp 3004 89
imp 232 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
= 169 2396
imp 3014 89
all 3015
imp 3016 89
imp 3017 1525
all 3018
all 3019
* 112 400
s 3021
+ 3022 1
s 748
* 3024 5
s 3025
= 3023 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 3021
= 17 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
imp 3039 89
imp 3020 3040
imp 3041 89
imp 3042 89
imp 232 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
= 1557 127
imp 3052 89
all 3053
imp 3054 89
s 511
= 169 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 2091
all 3061
all 3062
* 127 511
s 3064
+ 3065 1
s 2281
* 3067 5
s 3068
= 3066 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 3064
= 17 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
imp 3082 89
imp 3063 3083
imp 3084 89
imp 3085 89
imp 232 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2210 2988
imp 3094 3095
imp 3055 3096
imp 2352 3097
= 304 400
imp 3099 89
all 3100
imp 3101 89
= 1800 252
imp 3103 89
all 3104
imp 3105 89
s 1509
= 169 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 2277
all 3112
all 3113
s 2396
* 3115 5
s 3116
= 563 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 127
= 17 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
imp 3130 89
imp 3114 3131
imp 3132 89
imp 3133 89
imp 232 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 2308 108
imp 3142 3143
imp 3106 3144
imp 3102 3145
all 3146
= 304 511
imp 3148 89
all 3149
imp 3150 89
= 2313 112
imp 3152 89
all 3153
imp 3154 89
s 2075
= 169 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 2377
all 3161
all 3162
s 3056
* 3164 5
s 3165
= 563 3166
imp 3167 89
all 3168
imp 3169 89
* 1 3166
+ 3171 127
= 17 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3170 3177
imp 3178 89
imp 3179 89
imp 3163 3180
imp 3181 89
imp 3182 89
imp 232 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 510 2377
all 3192
all 3193
imp 3194 547
imp 3195 89
imp 3196 89
imp 232 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 108
imp 3191 3206
imp 3155 3207
imp 3151 3208
all 3209
all 3210
= 304 1509
imp 3212 89
all 3213
imp 3214 89
imp 2473 1464
imp 3216 89
imp 3217 89
imp 232 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 510 2470
all 3227
all 3228
imp 3229 547
imp 3230 89
imp 3231 89
imp 232 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 108
imp 3226 3241
imp 132 3242
imp 3215 3243
all 3244
all 3245
all 3246
spec 1495 252 1724
spec 3247 329 3248
spec 3211 17 3249
spec 3147 2998 3250
spec 3098 5 3251
= 304 216
imp 3253 89
all 3254
imp 3255 89
imp 1253 308
imp 3256 3257
imp 108 308
imp 387 3259
all 3260
spec 125 51 1724
spec 3261 216 3262
spec 3258 252 3263
spec 102 51 1724
mp 3256 3264 3265
mp 2068 3266 1724
mp 2248 3252 3267
mp 840 3268 1724
* 112 511
s 3270
+ 3271 1
= 3272 3069
imp 3273 89
all 3274
imp 3275 89
+ 3074 3270
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3284 89
imp 3063 3285
imp 3286 89
imp 3287 89
imp 232 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 2611 3296
imp 752 2277
all 3298
all 3299
* 112 1509
s 3301
+ 3302 1
= 3303 758
imp 3304 89
all 3305
imp 3306 89
+ 763 3301
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
imp 3315 89
imp 3300 3316
imp 3317 89
imp 3318 89
imp 232 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 2432 3327
all 3328
spec 1248 252 1724
spec 3329 112 3330
spec 3297 1 3331
mp 1552 3332 1724
mp 3051 3269 3333
mp 3013 3334 1724
mp 2978 3002 3335
intro 3336
mp 1561 1724 1724
intro 3338
intro 3339
mp 1563 1724 3340
intro 3341
dne 3342
mp 1561 3337 3343
intro 3344
mp 1556 1724 1724
intro 3346
intro 3347
mp 1563 1724 3348
intro 3349
dne 3350
mp 1556 3345 3351
intro 3352
mp 1564 1724 1724
intro 3354
intro 3355
mp 1566 1724 3356
intro 3357
dne 3358
mp 1564 3353 3359
intro 3360
mp 1552 1724 1724
intro 3362
intro 3363
mp 1566 1724 3364
intro 3365
dne 3366
mp 1552 3361 3367
intro 3368
mp 1567 3369 1724
mp 2145 1724 3370
intro 3371
gen 3372
mp 1569 2973 3373
intro 3374
dne 3375
intro 3376
intro 3377
intro 3378
intro 3379
intro 3380
gen 3381
gen 3382
gen 3383
gen 3384
gen 3385
mp 1596 2925 3386
intro 3387
= 882 5
imp 3389 89
all 3390
imp 3391 89
imp 192 121
imp 3392 3393
spec 1344 5 1724
spec 3394 1 3395
= 1501 127
imp 3397 89
all 3398
imp 3399 89
imp 2260 1525
all 3401
all 3402
= 1557 2283
imp 3404 89
all 3405
imp 3406 89
+ 2288 252
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3407 3413
imp 3414 89
imp 3415 89
imp 3403 3416
imp 3417 89
imp 3418 89
imp 232 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 1552 3392
imp 3427 3428
imp 3400 3429
= 2069 252
imp 3431 89
all 3432
imp 3433 89
imp 2635 2091
all 3435
all 3436
= 563 2640
imp 3438 89
all 3439
imp 3440 89
+ 2645 127
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 3449 89
imp 3437 3450
imp 3451 89
imp 3452 89
imp 232 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 2611 1341
imp 3461 3462
imp 3434 3463
all 3464
= 2249 112
imp 3466 89
all 3467
imp 3468 89
= 169 2075
imp 3470 89
all 3471
imp 3472 89
imp 3473 2277
all 3474
all 3475
* 3056 5
s 3477
= 563 3478
imp 3479 89
all 3480
imp 3481 89
* 1 3478
+ 3483 127
= 17 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3482 3489
imp 3490 89
imp 3491 89
imp 3476 3492
imp 3493 89
imp 3494 89
imp 232 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 510 2277
all 3504
all 3505
imp 3506 547
imp 3507 89
imp 3508 89
imp 232 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 1341
imp 3503 3518
imp 3469 3519
all 3520
all 3521
imp 2380 1464
imp 3523 89
imp 3524 89
imp 232 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3205 1341
imp 3533 3534
imp 132 3535
all 3536
all 3537
all 3538
spec 1482 127 1724
spec 3539 112 3540
spec 3522 17 3541
spec 3465 5 3542
spec 3430 1 3543
mp 132 3544 1724
mp 1475 3545 1724
mp 558 3546 1724
mp 1341 3396 3547
spec 1786 1 1787
imp 1552 308
imp 2105 308
all 3551
spec 835 127 1724
mp 1487 3553 1724
spec 3552 17 3554
spec 3550 1 3555
mp 558 3556 1724
mp 308 3549 3557
subst 1831 1 0 1724 1870
mp 1784 3558 3559
intro 3560
mp 192 3548 3561
intro 3562
intro 3563
intro 3564
intro 3565
gen 3566
gen 3567
gen 3568
gen 3569
gen 3570
mp 1496 3388 3571
intro 3572
imp 2105 89
all 3574
imp 2432 89
all 3576
imp 3577 89
spec 1349 252 1724
spec 3578 1 3579
* 127 1
= 3581 112
imp 3582 89
all 3583
imp 3584 89
* 252 1
= 3586 5
imp 3587 89
all 3588
imp 3589 89
imp 2600 3416
imp 3591 89
imp 3592 89
imp 232 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
* 395 112
s 3602
+ 3603 1
= 3604 2283
imp 3605 89
all 3606
imp 3607 89
+ 2288 3602
= 17 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3608 3614
imp 3615 89
imp 3616 89
imp 2600 3617
imp 3618 89
imp 3619 89
imp 232 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
* 309 127
s 3629
+ 3630 1
= 3631 2640
imp 3632 89
all 3633
imp 3634 89
+ 2645 3629
= 17 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3635 3641
imp 3642 89
imp 3643 89
imp 2638 3644
imp 3645 89
imp 3646 89
imp 232 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
* 127 5
= 3656 1
imp 2665 3657
imp 3655 3658
imp 3473 2377
all 3660
all 3661
imp 3662 3492
imp 3663 89
imp 3664 89
imp 232 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
= 330 3478
imp 3674 89
all 3675
imp 3676 89
+ 3483 112
= 17 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
imp 3685 89
imp 3662 3686
imp 3687 89
imp 3688 89
imp 232 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 104
imp 3673 3698
all 3699
imp 3229 1363
imp 3701 89
imp 3702 89
imp 232 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3240 104
imp 3711 3712
all 3713
all 3714
spec 1379 395 1724
spec 3715 127 3716
spec 3700 882 3717
spec 3659 17 3718
imp 1069 2277
all 3720
all 3721
* 329 5
s 3723
= 3631 3724
imp 3725 89
all 3726
imp 3727 89
* 1 3724
+ 3729 3629
= 17 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3728 3735
imp 3736 89
imp 3737 89
imp 3722 3738
imp 3739 89
imp 3740 89
imp 232 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
+ 2075 309
= 169 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 2277
all 3755
all 3756
* 309 112
s 3758
+ 3759 1
+ 511 252
s 3761
* 3762 5
s 3763
= 3760 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 3758
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
imp 3777 89
imp 3757 3778
imp 3779 89
imp 3780 89
imp 232 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3517 3789
+ 2261 395
= 169 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 2377
all 3796
all 3797
* 400 112
s 3799
+ 3800 1
+ 1509 127
s 3802
* 3803 5
s 3804
= 3801 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 3799
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 3818 89
imp 3798 3819
imp 3820 89
imp 3821 89
imp 232 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 2519 3830
all 3831
= 1800 2640
imp 3833 89
all 3834
imp 3835 89
+ 2645 395
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
imp 3844 89
imp 3437 3845
imp 3846 89
imp 3847 89
imp 232 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3476 3686
imp 3857 89
imp 3858 89
imp 232 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 399 2470
all 3868
all 3869
imp 3870 436
imp 3871 89
imp 3872 89
imp 232 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
+ 2361 395
= 169 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 2470
all 3887
all 3888
+ 2075 127
s 3890
* 3891 5
s 3892
= 1405 3893
imp 3894 89
all 3895
imp 3896 89
* 1 3893
+ 3898 1403
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 89
imp 3889 3907
imp 3908 89
imp 3909 89
imp 232 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3881 3918
all 3919
all 3920
imp 3867 3921
v n15
* 5 3923
s 3924
+ 3925 1
= 3926 258
imp 3927 89
all 3928
imp 3929 89
+ 263 3924
= 127 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 251 3938
imp 399 3939
all 3940
all 3941
imp 3942 436
imp 3943 89
imp 3944 89
imp 232 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 1399 3939
all 3954
all 3955
imp 3956 1423
imp 3957 89
imp 3958 89
imp 232 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3953 3967
all 3968
all 3969
imp 2519 3970
all 3971
spec 1440 395 1724
spec 3972 252 3973
spec 3922 112 3974
mp 3856 3975 1724
spec 3832 5 3976
spec 3790 1 3977
mp 2105 3978 1724
subst 3749 1037 127 1724 3979
mp 3628 3719 3980
mp 3601 3981 1724
= 882 882
= 3581 3656
imp 3984 89
spec 3985 1 1724
refl 882
law 3987
mp 3983 3986 3988
intro 3989
subst 3590 882 17 3982 3990
mp 3585 1724 3991
intro 3992
gen 3993
mp 3575 3580 3994
intro 3995
dne 3996
mp 886 1724 3997
intro 3998
gen 3999
mp 131 1724 4000
intro 4001
dne 4002
intro 4003
intro 4004
intro 4005
gen 4006
gen 4007
gen 4008
gen 4009
gen 4010
mp 1483 3573 4011
intro 4012
imp 752 527
all 4014
all 4015
imp 4016 772
imp 4017 89
imp 4018 89
imp 232 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
+ 400 748
= 169 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 527
all 4033
all 4034
+ 395 420
s 4036
* 4037 5
s 4038
= 1405 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 1403
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 4052 89
imp 4035 4053
imp 4054 89
imp 4055 89
imp 232 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4027 4064
all 4065
imp 1436 4066
all 4067
imp 236 416
all 4069
all 4070
imp 4071 343
imp 4072 89
imp 4073 89
imp 232 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
+ 309 0
= 169 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 416
all 4088
all 4089
* 127 112
s 4091
+ 4092 1
+ 252 0
s 4094
* 4095 5
s 4096
= 4093 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 4091
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
imp 4110 89
imp 4090 4111
imp 4112 89
imp 4113 89
imp 232 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4082 4122
all 4123
ind 1436
+ 400 0
= 169 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 527
all 4131
all 4132
+ 395 0
s 4134
* 4135 5
s 4136
= 330 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 112
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 4150 89
imp 4133 4151
imp 4152 89
imp 4153 89
imp 232 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
= 1 69
= 70 17
imp 236 527
all 4165
all 4166
imp 4167 343
imp 4168 89
imp 4169 89
imp 232 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 721
spec 723 112 1724
spec 4179 1 4180
mp 4082 4181 1724
subst 1831 1 51 4182 1870
spec 53 5 1724
subst 4164 51 1 4183 4184
refl 59
law 4186
subst 4163 59 5 4185 4187
imp 1069 527
all 4189
all 4190
= 1557 3724
imp 4192 89
all 4193
imp 4194 89
+ 3729 252
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 4203 89
imp 4191 4204
imp 4205 89
imp 4206 89
imp 232 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
+ 17 0
+ 112 0
= 1 4217
add0 17
law 4219
refl 4216
law 4221
subst 4218 4216 17 4220 4222
subst 4215 17 4216 4223 1724
subst 4162 5 59 4188 4224
intro 4225
gen 4226
mp 4124 4125 4227
= 5 2998
imp 4229 89
imp 2181 4230
imp 4231 89
imp 4232 89
all 4233
= 169 2281
imp 4235 89
all 4236
imp 4237 89
imp 4238 1525
all 4239
all 4240
s 531
* 4242 5
s 4243
= 330 4244
imp 4245 89
all 4246
imp 4247 89
* 1 4244
+ 4249 112
= 17 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
imp 4257 89
imp 4241 4258
imp 4259 89
imp 4260 89
imp 232 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
* 1 395
= 5 4270
imp 4271 89
imp 2210 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4269 4277
imp 752 2091
all 4279
all 4280
imp 4281 772
imp 4282 89
imp 4283 89
imp 232 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
* 1 309
= 5 4293
imp 4294 89
imp 3517 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4292 4300
all 4301
spec 808 127 1724
spec 4302 5 4303
spec 4278 1 4304
mp 4027 4305 1724
+ 511 2281
= 169 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 1525
all 4312
all 4313
* 395 127
s 4315
+ 4316 1
+ 309 531
s 4318
* 4319 5
s 4320
= 4317 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 4315
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
imp 4334 89
imp 4314 4335
imp 4336 89
imp 4337 89
imp 232 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
+ 1509 2396
= 169 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 2091
all 4352
all 4353
s 4028
* 4355 5
s 4356
= 330 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 112
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4354 4371
imp 4372 89
imp 4373 89
imp 232 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
* 882 252
* 3656 395
= 4384 1
* 112 2998
* 127 691
= 4387 3581
= 1 17
refl 5
law 4390
subst 4389 5 2998 1724 4391
refl 4386
law 4393
subst 4388 2998 5 4392 4394
* 1 1219
= 1 4387
= 4387 1
* 798 252
* 452 1
* 5 3581
= 4400 4401
spec 86 1 1724
spec 85 112 4403
spec 4402 252 4404
= 4384 4270
* 1 127
= 3581 4407
spec 66 112 1724
spec 4408 1 4409
refl 4383
law 4411
subst 4406 882 798 4410 4412
= 1 4384
* 3656 1
* 127 59
= 4415 4416
* 252 5
* 4418 1
* 252 59
= 4419 4420
all 4421
spec 86 112 1724
spec 4422 1 4423
spec 4417 252 4424
subst 4414 4383 4386 4425 4412
subst 4398 4383 4399 4413 4426
subst 4398 4399 4396 4405 4427
subst 4397 4386 4396 4428 4394
subst 4385 4399 4396 4405 4413
subst 4385 4396 4386 4429 4430
subst 4385 4386 148 4395 4431
imp 1069 2091
all 4433
all 4434
* 3629 511
s 4436
+ 4437 1
= 4438 3724
imp 4439 89
all 4440
imp 4441 89
+ 3729 4436
= 17 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4442 4448
imp 4449 89
imp 4450 89
imp 4435 4451
imp 4452 89
imp 4453 89
imp 232 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
s 133
+ 127 168
+ 252 112
s 4465
= 4466 1
+ 17 127
+ 51 4468
+ 252 329
= 1 4470
= 4470 1
+ 51 17
+ 127 4473
+ 51 112
+ 252 4475
= 4476 1
+ 51 133
+ 51 4465
= 4479 304
+ 1 252
= 1501 4481
spec 15 127 1724
spec 4482 17 4483
refl 4478
law 4485
subst 4480 133 4468 4484 4486
+ 252 304
+ 51 1501
= 4488 4489
+ 395 8
+ 5 2069
= 4491 4492
all 4493
spec 34 127 1724
spec 4494 51 4495
spec 4490 17 4496
subst 4477 4478 4469 4487 4497
= 4470 1501
= 329 1
+ 17 51
+ 1 112
= 113 4502
spec 15 17 1724
spec 4503 51 4504
+ 112 51
= 1 4506
= 4506 1
s 4216
s 4217
= 4510 193
refl 4509
law 4512
subst 4511 4216 17 4220 4513
addS 17 0
law 4515
subst 4508 4509 168 4514 4516
refl 4501
law 4518
subst 4507 4501 168 4517 4519
subst 4500 4501 4473 4505 4520
refl 4464
law 4522
subst 4499 168 4473 4521 4523
subst 4472 4474 4469 4498 4524
subst 4471 4464 4469 4525 4523
+ 4468 51
+ 112 252
+ 4528 51
= 4529 1
+ 51 127
+ 17 4531
+ 112 304
+ 51 113
= 4533 4534
+ 127 8
+ 5 128
= 4536 4537
all 4538
spec 34 17 1724
spec 4539 51 4540
spec 4535 127 4541
+ 127 51
+ 17 4543
+ 252 51
+ 112 4545
= 4546 113
spec 4482 51 4483
refl 4544
law 4549
subst 4547 4543 4531 4548 4550
+ 4528 1
+ 112 1501
= 4552 4553
+ 127 5
+ 4555 1
= 4556 4536
all 4557
spec 23 17 1724
spec 4558 127 4559
spec 4554 51 4560
subst 4530 4544 4532 4551 4561
subst 4530 4532 4469 4542 4562
s 4468
= 1 4529
+ 4468 0
s 4566
+ 4528 0
s 4568
= 4569 193
add0 4468
law 4571
refl 4567
law 4573
subst 4570 4566 4468 4572 4574
addS 4468 0
law 4576
subst 4530 4567 4564 4575 4577
refl 4527
law 4579
subst 4565 4527 4564 4578 4580
= 4466 193
refl 4463
law 4583
subst 4582 133 4468 4484 4584
subst 4467 4564 4527 4581 4585
subst 4467 4527 4469 4563 4586
subst 4467 4469 4464 4526 4587
+ 511 309
= 169 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 1525
all 4594
all 4595
+ 309 252
s 4597
* 4598 5
s 4599
= 3604 4600
imp 4601 89
all 4602
imp 4603 89
* 1 4600
+ 4605 3602
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4604 4611
imp 4612 89
imp 4613 89
imp 4596 4614
imp 4615 89
imp 4616 89
imp 232 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
+ 1509 400
= 169 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 2091
all 4631
all 4632
s 1395
* 4634 5
s 4635
= 330 4636
imp 4637 89
all 4638
imp 4639 89
* 1 4636
+ 4641 112
= 17 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4640 4647
imp 4648 89
imp 4649 89
imp 4633 4650
imp 4651 89
imp 4652 89
imp 232 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
s 4626
= 169 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 2091
all 4667
all 4668
s 4634
* 4670 5
s 4671
= 3272 4672
imp 4673 89
all 4674
imp 4675 89
* 1 4672
+ 4677 3270
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4676 4683
imp 4684 89
imp 4685 89
imp 4669 4686
imp 4687 89
imp 4688 89
imp 232 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4661 4697
spec 3329 133 3330
spec 4698 882 4699
= 3760 4636
imp 4701 89
all 4702
imp 4703 89
+ 4641 3758
= 17 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
imp 4712 89
imp 4633 4713
imp 4714 89
imp 4715 89
imp 232 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 2210 4724
spec 4725 1 1724
mp 2181 4726 1724
mp 4625 4700 4727
subst 4462 4463 4464 4588 4728
subst 4382 4383 148 4432 4729
intro 4730
mp 4229 1724 1724
intro 4732
intro 4733
mp 4231 1724 4734
intro 4735
dne 4736
mp 4229 4731 4737
intro 4738
mp 2181 1724 1724
intro 4740
intro 4741
mp 4231 1724 4742
intro 4743
dne 4744
mp 2181 4739 4745
intro 4746
mp 4232 4747 1724
mp 4346 1724 4748
intro 4749
gen 4750
mp 4234 4306 4751
intro 4752
dne 4753
intro 4754
gen 4755
intro 4756
gen 4757
mp 4068 4228 4758
intro 4759
gen 4760
gen 4761
gen 4762
mp 1441 4013 4763
intro 4764
imp 4238 416
all 4766
all 4767
= 563 4244
imp 4769 89
all 4770
imp 4771 89
+ 4249 127
= 17 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
imp 4780 89
imp 4768 4781
imp 4782 89
imp 4783 89
imp 232 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4768 4258
imp 4793 89
imp 4794 89
imp 232 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 104
imp 4792 4804
all 4805
all 4806
imp 1378 4807
all 4808
= 563 219
imp 4810 89
all 4811
imp 4812 89
+ 224 127
= 17 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4813 4819
imp 4820 89
imp 4821 89
imp 328 4822
imp 4823 89
imp 4824 89
imp 232 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 354 104
imp 4833 4834
all 4835
all 4836
ind 1378
imp 4082 721
spec 723 17 1724
spec 4839 1 4840
mp 354 4841 1724
subst 1831 1 51 4842 1870
spec 4839 5 4840
mp 4833 4844 1724
subst 1952 51 1 4843 4845
intro 4846
intro 4847
gen 4848
gen 4849
mp 4837 4838 4850
imp 1448 1541
imp 4852 89
imp 4853 89
imp 232 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
= 17 4407
imp 4863 89
imp 4862 4864
imp 4865 89
imp 4866 89
all 4867
imp 3017 527
all 4869
all 4870
= 330 3026
imp 4872 89
all 4873
imp 4874 89
+ 3031 112
= 17 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4875 4881
imp 4882 89
imp 4883 89
imp 4871 4884
imp 4885 89
imp 4886 89
imp 232 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 3403 2297
imp 4896 89
imp 4897 89
imp 232 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 4230
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4895 4911
imp 752 1525
all 4913
all 4914
imp 4915 772
imp 4916 89
imp 4917 89
imp 232 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 510 2091
all 4927
all 4928
imp 4929 547
imp 4930 89
imp 4931 89
imp 232 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 4272
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4926 4945
all 4946
spec 808 112 1724
spec 4947 17 4948
spec 4912 5 4949
mp 4792 4950 1724
= 17 2998
imp 4952 89
imp 4906 4953
imp 4954 89
imp 4955 89
all 4956
= 563 3026
imp 4958 89
all 4959
imp 4960 89
+ 3031 127
= 17 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
imp 4969 89
imp 4871 4970
imp 4971 89
imp 4972 89
imp 232 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 3060 1525
all 4982
all 4983
= 330 3069
imp 4985 89
all 4986
imp 4987 89
+ 3074 112
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4988 4994
imp 4995 89
imp 4996 89
imp 4984 4997
imp 4998 89
imp 4999 89
imp 232 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 3437 2654
imp 5009 89
imp 5010 89
imp 232 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 4272
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5008 5024
spec 4302 112 4303
spec 5025 5 5026
mp 4981 5027 1724
= 112 17
= 127 1
* 17 395
= 5031 1
= 1 112
mp 4952 1724 1724
intro 5034
intro 5035
mp 4954 1724 5036
intro 5037
dne 5038
refl 17
law 5040
subst 5033 17 2998 5039 5041
= 5031 4270
= 563 2283
imp 5044 89
all 5045
imp 5046 89
+ 2288 127
= 17 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
imp 5055 89
imp 3403 5056
imp 5057 89
imp 5058 89
imp 232 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
= 1557 2640
imp 5068 89
all 5069
imp 5070 89
+ 2645 252
= 17 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5071 5077
imp 5078 89
imp 5079 89
imp 3437 5080
imp 5081 89
imp 5082 89
imp 232 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5019 1952
imp 5091 5092
imp 3867 104
imp 3503 5094
all 5095
spec 5096 5 1724
spec 5093 1 5097
= 112 253
imp 5099 89
imp 5067 5100
mp 5067 1724 1724
intro 5102
intro 5103
mp 5101 1724 5104
intro 5105
dne 5106
mp 5067 5098 5107
mp 4906 1724 1724
intro 5109
intro 5110
mp 4954 1724 5111
intro 5112
dne 5113
mp 4906 5108 5114
refl 253
law 5116
subst 5043 5 1 5115 5117
subst 5032 2998 17 5042 5118
mp 5099 1724 1724
intro 5120
intro 5121
mp 5101 1724 5122
intro 5123
dne 5124
subst 5030 253 17 5119 5125
mp 5029 1724 5126
intro 5127
gen 5128
mp 4957 5028 5129
intro 5130
dne 5131
mp 37 1724 5132
intro 5133
gen 5134
mp 4868 4951 5135
intro 5136
dne 5137
intro 5138
intro 5139
gen 5140
gen 5141
intro 5142
gen 5143
mp 4809 4851 5144
gen 5145
mp 1380 4765 5146
intro 5147
imp 783 89
all 5149
imp 5150 89
imp 1348 5151
all 5152
imp 720 89
all 5154
imp 5155 89
ind 1348
spec 5154 51 1724
spec 287 1 1724
mp 287 5158 5159
intro 5160
mp 5156 5157 5161
imp 4803 89
all 5163
imp 5164 89
* 1 17
spec 5163 5166 1724
* 112 395
s 5168
+ 5169 1
= 5170 4244
imp 5171 89
all 5172
imp 5173 89
+ 4249 5168
= 17 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5174 5180
imp 5181 89
imp 5182 89
imp 4768 5183
imp 5184 89
imp 5185 89
imp 232 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 797 5194
* 112 309
s 5196
+ 5197 1
= 5198 758
imp 5199 89
all 5200
imp 5201 89
+ 763 5196
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 5210 89
imp 4016 5211
imp 5212 89
imp 5213 89
imp 232 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 1394 5222
all 5223
spec 1248 17 1724
spec 5224 5 5225
spec 5195 1 5226
mp 831 5227 1724
mp 1245 5167 5228
intro 5229
mp 5165 1724 5230
intro 5231
gen 5232
mp 1347 1724 5233
intro 5234
dne 5235
intro 5236
gen 5237
mp 5153 5162 5238
gen 5239
mp 1350 5148 5240
intro 5241
+ 148 1
= 5243 17
imp 5244 89
all 5245
imp 5246 89
= 113 148
imp 5248 89
all 5249
imp 5250 89
= 128 146
imp 5252 89
all 5253
imp 5254 89
= 147 5
imp 5256 89
all 5257
imp 5258 89
imp 5259 1117
imp 5255 5260
= 1501 17
imp 5262 89
all 5263
imp 5264 89
imp 108 2745
imp 5265 5266
all 5267
spec 125 17 1724
spec 5268 70 5269
spec 5261 5 5270
= 128 3656
imp 5272 89
all 5273
imp 5274 89
imp 308 5275
spec 903 17 1724
spec 5276 1 5277
spec 2731 1 2732
spec 97 1 1724
mp 97 5279 5280
subst 191 0 1 1724 2007
mp 191 1724 5282
intro 5283
mp 1785 5281 5284
mp 308 5278 5285
mp 5251 5271 5286
= 148 1
imp 5288 5259
spec 110 70 1724
spec 5289 5 5290
mp 1338 5291 1724
mp 5247 5287 5292
intro 5293
* 17 0
mul0 17
law 5296
= 148 882
refl 70
law 5299
subst 5298 1 0 1724 5300
subst 5288 5295 0 5297 5301
= 1 148
subst 5303 70 5 1724 5300
subst 1952 70 0 5302 5304
mp 393 1724 5305
intro 5306
mp 192 5294 5307
mp 117 1724 5308
intro 5309
gen 5310
mp 1340 1724 5311
intro 5312
dne 5313
intro 5314
intro 5315
gen 5316
gen 5317
mp 1345 5242 5318
intro 5319
imp 296 89
spec 198 1 1724
mp 192 5322 1724
imp 1642 89
all 5324
imp 5325 89
= 330 691
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 451 5331
imp 5332 89
imp 5333 89
imp 2048 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 387 5339
imp 1500 5340
imp 5341 89
imp 394 5342
imp 5343 89
imp 5344 89
imp 2034 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
subst 4389 5 193 1724 4391
= 1265 691
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 1263 5356
imp 5357 89
imp 5358 89
imp 2048 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 1259 5364
imp 1500 5365
imp 5366 89
imp 1255 5367
imp 5368 89
imp 5369 89
imp 2034 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
spec 1291 17 1724
imp 391 89
imp 1117 89
= 7 127
imp 5379 89
all 5380
imp 5381 89
imp 5378 5382
spec 486 17 1724
spec 5383 51 5384
mp 5377 5385 1724
mp 383 5376 5386
spec 5375 1 5387
subst 5350 193 5 5351 5388
mp 5326 1724 5389
intro 5390
gen 5391
mp 196 5323 5392
intro 5393
dne 5394
mp 1335 1724 5395
intro 5396
spec 1333 0 1724
imp 391 297
imp 4082 863
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 308 5404
imp 383 5405
imp 5406 89
imp 299 5407
imp 5408 89
imp 5409 89
imp 5399 5410
imp 5411 89
spec 1328 5 1724
subst 5412 0 1 3559 5413
mp 376 5398 5414
intro 5415
mp 1335 1724 5416
intro 5417
mp 192 5397 5418
intro 5419
dne 5420
mp 1335 1724 5421
intro 5422
imp 391 5412
spec 1331 5 1724
spec 5424 1 5425
mp 296 5426 1724
mp 376 5398 5427
intro 5428
mp 1335 1724 5429
intro 5430
mp 5321 5423 5431
intro 5432
dne 5433
gen 5434
gen 5435
mp 1337 5320 5436
intro 5437
mp 298 1724 2008
spec 181 51 1724
imp 121 1253
imp 383 5441
imp 108 1253
imp 303 5443
all 5444
spec 125 216 1724
spec 5445 5 5446
spec 5442 51 5447
mp 303 5448 1724
mp 296 5449 1724
mp 1653 5440 5450
intro 5451
dne 5452
intro 5453
intro 5454
mp 370 2009 5455
intro 5456
mp 373 5439 5457
intro 5458
intro 5459
gen 5460
gen 5461
mp 1332 5438 5462
intro 5463
mp 1297 1724 2008
mp 1298 1724 2008
spec 181 0 1724
= 2 0
imp 5468 89
all 5469
imp 5470 89
imp 97 308
imp 1302 5472
spec 3261 0 3262
spec 5473 0 5474
mp 1302 5475 1724
spec 92 0 1724
mp 5471 5476 5477
mp 1302 5467 5478
intro 5479
dne 5480
intro 5481
intro 5482
mp 1322 5466 5483
intro 5484
mp 1325 5465 5485
intro 5486
gen 5487
mp 1329 5464 5488
intro 5489
s 6
= 5491 0
imp 5492 191
= 304 256
imp 5494 89
all 5495
imp 5496 89
= 8 1264
imp 5498 89
all 5499
imp 5500 89
s 1264
+ 5502 1
= 5503 452
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
imp 5510 89
imp 447 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5497 5516
imp 383 5517
imp 5518 89
imp 5493 5519
imp 5520 89
imp 5521 89
imp 392 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 1289 5527
all 5528
= 51 0
imp 5530 191
= 304 51
imp 5532 89
all 5533
imp 5534 89
= 217 355
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 1296 5540
imp 5541 89
imp 5542 89
imp 831 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5535 5548
imp 303 5549
imp 5550 89
imp 5531 5551
imp 5552 89
imp 5553 89
imp 1597 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
ind 1289
imp 5530 297
= 217 1307
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 1296 5566
imp 5567 89
imp 5568 89
imp 720 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5535 5574
imp 1253 5575
imp 5576 89
imp 5561 5577
imp 5578 89
imp 5579 89
imp 1297 5580
imp 5581 89
spec 5557 0 1724
spec 378 1 1724
spec 377 51 5584
mp 1253 5585 1724
mp 5582 5583 5586
intro 5587
mp 5559 5560 5588
= 256 0
imp 5590 191
= 304 1264
imp 5592 89
all 5593
imp 5594 89
= 8 756
imp 5596 89
all 5597
imp 5598 89
s 756
+ 5600 1
= 5601 253
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
imp 5608 89
imp 1394 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5595 5614
imp 495 5615
imp 5616 89
imp 5591 5617
imp 5618 89
imp 5619 89
imp 1628 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
= 304 329
imp 5626 89
all 5627
imp 5628 89
= 168 0
imp 5630 191
= 8 420
imp 5632 89
all 5633
imp 5634 89
+ 756 1
= 5636 253
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5635 5641
imp 5642 89
imp 5643 89
imp 1394 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5629 5649
imp 495 5650
imp 5651 89
imp 5631 5652
imp 5653 89
imp 5654 89
imp 1628 5655
imp 5656 89
imp 5657 5649
imp 5629 5658
imp 495 5659
imp 5347 5339
imp 387 5661
imp 1500 5662
all 5663
spec 478 17 1724
spec 5664 6 5665
spec 5660 1 5666
mp 383 5667 1724
mp 1259 5668 1789
mp 1286 5669 1724
= 1264 0
imp 5671 191
= 304 756
imp 5673 89
all 5674
imp 5675 89
= 8 4242
imp 5677 89
all 5678
imp 5679 89
s 4242
+ 5681 1
= 5682 691
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
imp 5689 89
imp 2048 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5676 5695
imp 1500 5696
imp 5697 89
imp 5672 5698
imp 5699 89
imp 5700 89
imp 2034 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 503 1254
imp 5590 1254
imp 4238 527
all 5709
all 5710
imp 5711 4258
imp 5712 89
imp 5713 89
imp 232 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 5609
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5595 5727
imp 495 5728
imp 5729 89
imp 5708 5730
imp 5731 89
imp 5732 89
imp 5707 5733
imp 5734 89
spec 5704 6 1724
imp 1505 5630
imp 191 5630
imp 3020 4884
imp 5739 89
imp 5740 89
imp 232 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 2810
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 308 5754
imp 1500 5755
imp 5756 89
imp 5738 5757
imp 5758 89
imp 5759 89
imp 5737 5760
imp 5761 89
+ 452 1
= 5763 1264
imp 5764 89
all 5765
imp 5766 89
* 17 252
+ 5768 1
= 5769 5
imp 5770 89
all 5771
imp 5772 89
= 8 5768
imp 5774 89
all 5775
imp 5776 89
= 452 1
imp 5777 5778
imp 5773 5779
spec 214 798 1724
spec 5780 256 5781
= 5601 5
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5787 5599
spec 490 256 1724
spec 5788 798 5789
mp 5508 5790 1724
mp 5767 5782 5791
mp 1269 5792 1724
imp 752 416
all 5794
all 5795
= 5170 758
imp 5797 89
all 5798
imp 5799 89
+ 763 5168
= 17 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5800 5806
imp 5807 89
imp 5808 89
imp 5796 5809
imp 5810 89
imp 5811 89
imp 232 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5722 5762
imp 1500 5821
imp 2073 393
= 169 310
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 204 5828
imp 5829 89
imp 5830 89
imp 4940 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 308 5836
imp 2068 5837
imp 5838 89
imp 855 5839
imp 5840 89
imp 5841 89
imp 5823 5842
imp 5843 89
imp 2048 5844
imp 2068 5845
all 5846
spec 880 112 1724
spec 5847 6 5848
spec 5822 798 5849
mp 495 5850 1724
= 5198 4244
imp 5852 89
all 5853
imp 5854 89
+ 4249 5196
= 17 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5855 5861
imp 5862 89
imp 5863 89
imp 5711 5864
imp 5865 89
imp 5866 89
imp 232 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 558 5875
= 3023 758
imp 5877 89
all 5878
imp 5879 89
+ 763 3021
= 17 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
imp 5888 89
imp 4915 5889
imp 5890 89
imp 5891 89
imp 232 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 2048 5900
all 5901
spec 1248 112 1724
spec 5902 5 5903
spec 5876 1 5904
mp 447 5905 1724
mp 5820 5851 5906
subst 5762 798 256 5793 5907
mp 5735 5736 5908
intro 5909
mp 5706 1724 5910
intro 5911
imp 5590 393
imp 558 5609
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5595 5918
imp 495 5919
imp 5920 89
imp 5913 5921
imp 5922 89
imp 5923 89
imp 504 5924
imp 5925 89
spec 5704 5 1724
imp 5671 505
imp 1552 5690
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5676 5933
imp 1500 5934
imp 5935 89
imp 5928 5936
imp 5937 89
imp 5938 89
imp 1506 5939
imp 5940 89
imp 5605 5941
imp 5599 5942
imp 558 5943
imp 5676 5944
imp 1500 5945
= 304 4242
imp 5947 89
all 5948
imp 5949 89
= 756 0
imp 5951 393
= 8 3024
imp 5953 89
all 5954
imp 5955 89
s 3024
+ 5957 1
= 5958 310
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
imp 5965 89
imp 4940 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5950 5971
imp 2068 5972
imp 5973 89
imp 5952 5974
imp 5975 89
imp 5976 89
imp 5823 5977
imp 5978 89
imp 5686 5979
imp 5680 5980
imp 2048 5981
imp 5950 5982
imp 2068 5983
all 5984
imp 2253 393
= 563 401
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 562 5991
imp 5992 89
imp 5993 89
imp 3517 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 499 5999
imp 2244 6000
imp 6001 89
imp 506 6002
imp 6003 89
imp 6004 89
imp 5986 6005
imp 6006 89
imp 2109 6007
imp 451 6008
imp 2105 6009
imp 499 6010
imp 2244 6011
all 6012
all 6013
spec 592 112 1724
spec 6014 256 6015
spec 5985 5 6016
spec 5946 1 6017
mp 495 6018 1724
spec 483 168 1724
mp 5595 6019 6020
mp 447 6021 1724
= 330 1264
imp 6023 89
all 6024
imp 6025 89
= 25 420
imp 6027 89
all 6028
imp 6029 89
imp 1586 108
imp 6030 6031
spec 125 1 1724
spec 124 168 6033
spec 6032 256 6034
mp 1263 6035 1724
spec 102 168 1724
mp 6026 6036 6037
mp 5501 6022 6038
mp 5507 6039 1724
mp 5926 5927 6040
intro 6041
mp 5706 1724 6042
intro 6043
mp 5508 5912 6044
intro 6045
dne 6046
intro 6047
mp 1269 1724 1724
intro 6049
intro 6050
mp 1271 1724 6051
intro 6052
dne 6053
mp 1269 6048 6054
intro 6055
mp 1263 1724 1724
intro 6057
intro 6058
mp 1271 1724 6059
intro 6060
dne 6061
mp 1263 6056 6062
intro 6063
mp 1272 1724 1724
intro 6065
intro 6066
mp 1274 1724 6067
intro 6068
dne 6069
mp 1272 6064 6070
intro 6071
mp 447 1724 1724
intro 6073
intro 6074
mp 1274 1724 6075
intro 6076
dne 6077
mp 447 6072 6078
intro 6079
mp 1275 6080 1724
mp 5706 1724 6081
intro 6082
gen 6083
mp 1277 5670 6084
intro 6085
dne 6086
mp 5625 1724 6087
intro 6088
gen 6089
mp 1288 1724 6090
intro 6091
dne 6092
intro 6093
gen 6094
mp 5529 5589 6095
intro 6096
gen 6097
mp 1292 5490 6098
intro 6099
* 127 395
s 6101
+ 6102 1
= 6103 4244
imp 6104 89
all 6105
imp 6106 89
+ 4249 6101
= 17 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6107 6113
imp 6114 89
imp 6115 89
imp 4768 6116
imp 6117 89
imp 6118 89
imp 232 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
* 252 309
s 6128
+ 6129 1
= 6130 3026
imp 6131 89
all 6132
imp 6133 89
+ 3031 6128
= 17 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6142 89
imp 4871 6143
imp 6144 89
imp 6145 89
imp 232 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
= 7 958
imp 6155 89
all 6156
imp 6157 89
* 1 958
+ 6159 5
= 395 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
imp 6167 251
imp 3017 6168
all 6169
all 6170
imp 6171 89
imp 6142 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 1084 251
imp 3060 6180
all 6181
all 6182
imp 6183 89
imp 4996 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
* 17 127
= 511 1154
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 1152 6198
imp 6199 89
imp 6200 251
imp 399 6201
all 6202
all 6203
imp 6204 89
imp 435 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
all 6213
all 6214
spec 1177 5 1724
spec 6215 1 6216
spec 1175 329 6217
spec 6192 6193 6218
* 395 400
s 6220
+ 6221 1
= 6222 3069
imp 6223 89
all 6224
imp 6225 89
+ 3074 6220
= 17 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6226 6232
imp 6233 89
imp 6234 89
imp 4984 6235
imp 6236 89
imp 6237 89
imp 232 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 3111 2091
all 6247
all 6248
* 309 511
s 6250
+ 6251 1
= 6252 3117
imp 6253 89
all 6254
imp 6255 89
+ 3122 6250
= 17 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6256 6262
imp 6263 89
imp 6264 89
imp 6249 6265
imp 6266 89
imp 6267 89
imp 232 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
= 112 225
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 223 6281
imp 6282 89
= 252 244
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 242 6288
imp 6289 89
= 252 1517
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 1516 6295
imp 6296 89
imp 6290 6297
imp 3060 6298
all 6299
all 6300
= 112 6227
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6226 6306
imp 6307 89
imp 6308 89
imp 6301 6309
imp 6310 89
imp 6311 89
imp 6283 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
spec 6274 5 1724
spec 6315 1 1724
* 51 112
s 6320
= 217 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 51
= 127 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
= 304 748
imp 6335 89
all 6336
imp 6337 89
= 304 2281
imp 6339 89
all 6340
imp 6341 89
* 51 127
s 6343
= 7 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 5
= 252 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
* 51 17
s 6358
= 7 6359
imp 6360 89
all 6361
imp 6362 89
* 1 6359
+ 6364 5
= 112 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6363 6370
imp 6371 89
imp 6357 6372
imp 6342 6373
spec 6170 0 1724
spec 6374 51 6375
spec 483 252 1724
mp 6338 6376 6377
mp 6334 6378 1724
mp 232 1724 6379
= 5 309
imp 6381 89
* 256 252
s 6383
= 514 6384
imp 6385 89
all 6386
imp 6387 89
* 1 6384
+ 6389 512
= 395 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6388 6395
imp 6396 89
+ 256 1
= 6398 2396
imp 6399 89
all 6400
imp 6401 89
= 1265 3056
imp 6403 89
all 6404
imp 6405 89
* 1264 395
s 6407
= 7 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 5
= 309 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
* 1264 127
s 6422
= 7 6423
imp 6424 89
all 6425
imp 6426 89
* 1 6423
+ 6428 5
= 252 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
imp 6421 6436
imp 6406 6437
* 1 400
imp 1161 6167
imp 3111 6440
all 6441
spec 6442 6 1724
spec 6438 6439 6443
= 1265 6
imp 6445 89
all 6446
imp 6447 89
imp 2587 6448
spec 175 6 1724
spec 6449 309 6450
mp 1445 6451 1724
mp 6402 6444 6452
= 330 511
imp 6454 89
all 6455
imp 6456 89
* 329 395
s 6458
= 7 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 5
= 309 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
= 1512 6408
imp 6473 89
all 6474
imp 6475 89
+ 6413 1510
= 309 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6476 6482
imp 6483 89
imp 6472 6484
imp 6457 6485
* 256 309
s 6487
= 2078 6488
imp 6489 89
all 6490
imp 6491 89
* 1 6488
+ 6493 2076
= 400 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6492 6499
imp 6500 89
imp 1161 6501
imp 2635 6502
all 6503
spec 6504 5 1724
spec 6486 1 6505
mp 1445 6506 1724
all 6442
imp 3160 1194
all 6509
all 6510
= 330 3056
imp 6512 89
all 6513
imp 6514 89
imp 683 6472
imp 6515 6516
imp 6511 6517
s 2261
= 169 6519
imp 6520 89
all 6521
imp 6522 89
* 168 511
s 6524
= 7 6525
imp 6526 89
all 6527
imp 6528 89
* 1 6525
+ 6530 5
= 1509 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6529 6536
imp 6537 89
imp 6538 1161
imp 6523 6539
all 6540
all 6541
imp 6167 1161
imp 3111 6543
imp 6542 6544
all 6545
* 168 1509
s 6547
= 7 6548
imp 6549 89
all 6550
imp 6551 89
* 1 6548
+ 6553 5
= 2075 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6552 6559
imp 6560 89
imp 6561 1193
imp 1069 6562
all 6563
all 6564
imp 1084 1193
imp 1201 6566
imp 6565 6567
all 6568
all 6569
* 168 2075
s 6571
= 7 6572
imp 6573 89
all 6574
imp 6575 89
* 1 6572
+ 6577 5
= 2261 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6576 6583
imp 6584 89
= 1509 1077
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 1075 6590
imp 6591 89
imp 6585 6592
imp 1069 6593
all 6594
all 6595
= 400 1125
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 1123 6601
imp 6602 89
imp 6603 6538
imp 1201 6604
imp 6596 6605
all 6606
all 6607
all 6608
* 168 2261
s 6610
= 7 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 5
= 2361 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6624 1084
imp 1069 6625
all 6626
all 6627
imp 1208 6561
imp 1201 6629
imp 6628 6630
all 6631
all 6632
all 6633
all 6634
= 2454 1186
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 1184 6640
imp 6641 89
imp 6642 1084
imp 1069 6643
all 6644
all 6645
= 2261 1077
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 1075 6651
imp 6652 89
imp 1208 6653
imp 1201 6654
imp 6646 6655
all 6656
all 6657
all 6658
all 6659
all 6660
spec 1217 252 1724
spec 6661 127 6662
spec 6635 112 6663
spec 6609 17 6664
spec 6570 2281 6665
spec 6546 5 6666
spec 6518 1 6667
mp 6508 6668 1724
mp 3017 6669 1724
mp 251 6670 1724
mp 6167 6507 6671
mp 6397 6453 6672
intro 6673
= 25 400
imp 6675 89
all 6676
imp 6677 89
imp 1952 89
imp 6679 2587
imp 121 6680
spec 210 5 1724
spec 6681 309 6682
= 330 6
imp 6684 89
all 6685
imp 6686 89
imp 6687 121
spec 896 5 1724
spec 6688 309 6689
mp 3017 6690 1724
mp 6678 6683 6691
mp 6382 6692 1724
mp 1445 6674 6693
mp 526 1724 6694
intro 6695
* 17 1509
s 6697
+ 6698 1
* 5491 127
s 6700
= 6699 6701
imp 6702 89
all 6703
imp 6704 89
* 1 6701
+ 6706 6697
= 252 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6705 6712
imp 6713 89
subst 4389 5 309 1724 4391
* 3164 127
s 6716
= 1512 6717
imp 6718 89
all 6719
imp 6720 89
* 1 6717
+ 6722 1510
= 252 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6721 6728
imp 6729 89
* 2396 112
s 6731
= 7 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 5
= 127 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
= 2313 6732
imp 6746 89
all 6747
imp 6748 89
+ 6737 309
= 127 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
* 3056 127
s 6758
= 2397 6759
imp 6760 89
all 6761
imp 6762 89
* 1 6759
+ 6764 400
= 252 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6763 6770
imp 6771 89
= 7 6759
imp 6773 89
all 6774
imp 6775 89
+ 6764 5
= 252 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6776 6782
imp 6783 89
= 309 1
imp 6784 6785
imp 6772 6786
* 3107 252
s 6788
= 169 6789
imp 6790 89
all 6791
imp 6792 89
* 1 6789
+ 6794 17
= 395 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6793 6800
imp 6801 89
= 7 6789
imp 6803 89
all 6804
imp 6805 89
+ 6794 5
= 395 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6806 6812
imp 6813 89
imp 6814 104
imp 6802 6815
all 6816
= 169 6459
imp 6818 89
all 6819
imp 6820 89
+ 6464 17
= 309 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
imp 6472 104
imp 6829 6830
all 6831
all 6832
= 400 664
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 662 6838
imp 6839 89
= 400 676
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 675 6845
imp 6846 89
imp 6847 104
imp 6840 6848
all 6849
all 6850
all 6851
spec 689 112 1724
spec 6852 17 6853
spec 6833 309 6854
spec 6817 395 6855
spec 6787 1 6856
* 2396 252
s 6858
= 2313 6859
imp 6860 89
all 6861
imp 6862 89
* 1 6859
+ 6864 309
= 395 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6863 6870
imp 6871 89
= 2397 2396
imp 6873 89
all 6874
imp 6875 89
+ 3056 1
= 6877 3056
imp 6878 89
all 6879
imp 6880 89
* 3056 395
s 6882
= 7 6883
imp 6884 89
all 6885
imp 6886 89
* 1 6883
+ 6888 5
= 309 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6887 6894
imp 6895 89
imp 6896 6784
imp 6881 6897
spec 6442 309 1724
spec 6898 395 6899
spec 92 2281 1724
mp 6876 6900 6901
mp 6872 6902 1724
mp 6757 6857 6903
= 169 1002
imp 6905 89
all 6906
imp 6907 89
* 1 1002
+ 6909 17
= 252 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
subst 6917 5 309 1724 1724
mp 6745 6904 6918
subst 6730 395 1 6919 1724
subst 6714 309 5 6715 6920
mp 526 1724 6921
intro 6922
mp 6382 6696 6923
intro 6924
dne 6925
intro 6926
intro 6927
gen 6928
gen 6929
mp 4871 1724 6930
mp 6142 6931 1724
intro 6932
mp 6145 6380 6933
intro 6934
mp 6148 6319 6935
intro 6936
mp 6317 6318 6937
intro 6938
intro 6939
mp 6171 1724 1724
intro 6941
intro 6942
mp 6173 1724 6943
intro 6944
dne 6945
mp 6171 6940 6946
intro 6947
mp 6142 1724 1724
intro 6949
intro 6950
mp 6173 1724 6951
intro 6952
dne 6953
mp 6142 6948 6954
intro 6955
mp 6174 6956 1724
mp 6276 1724 6957
intro 6958
gen 6959
mp 6176 1724 6960
intro 6961
dne 6962
mp 6246 1724 6963
intro 6964
gen 6965
mp 6179 6219 6966
intro 6967
dne 6968
intro 6969
mp 435 1724 1724
intro 6971
intro 6972
mp 821 1724 6973
intro 6974
dne 6975
mp 435 6970 6976
intro 6977
mp 820 1724 1724
intro 6979
intro 6980
mp 821 1724 6981
intro 6982
dne 6983
mp 820 6978 6984
intro 6985
mp 822 1724 1724
intro 6987
intro 6988
mp 824 1724 6989
intro 6990
dne 6991
mp 822 6986 6992
intro 6993
mp 232 1724 1724
intro 6995
intro 6996
mp 824 1724 6997
intro 6998
dne 6999
mp 232 6994 7000
intro 7001
mp 825 7002 1724
mp 6154 1724 7003
intro 7004
gen 7005
mp 827 1724 7006
intro 7007
dne 7008
mp 6127 1724 7009
intro 7010
gen 7011
mp 830 1724 7012
intro 7013
dne 7014
intro 7015
gen 7016
gen 7017
gen 7018
mp 1249 6100 7019
intro 7020
* 329 309
s 7022
= 7 7023
imp 7024 89
all 7025
imp 7026 89
* 1 7023
+ 7028 5
= 400 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7027 7034
imp 7035 89
imp 7036 89
all 7037
imp 1193 89
all 7039
imp 7040 89
= 1509 244
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 242 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
all 7051
spec 746 395 1724
spec 7052 252 7053
spec 7041 5 7054
= 169 7023
imp 7056 89
all 7057
imp 7058 89
+ 7028 17
= 400 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7059 7065
imp 7066 89
* 420 400
s 7068
= 7 7069
imp 7070 89
all 7071
imp 7072 89
* 1 7069
+ 7074 5
= 511 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7073 7080
imp 7081 89
= 169 961
imp 7083 89
all 7084
imp 7085 89
* 1 961
+ 7087 17
= 395 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
= 7 961
imp 7096 89
all 7097
imp 7098 89
+ 7087 5
= 395 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7099 7105
imp 7106 89
* 420 395
s 7108
= 169 7109
imp 7110 89
all 7111
imp 7112 89
* 1 7109
+ 7114 17
= 309 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7113 7120
imp 7121 89
= 7 7109
imp 7123 89
all 7124
imp 7125 89
+ 7114 5
= 309 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7126 7132
imp 7133 89
imp 7134 104
imp 7122 7135
* 531 309
s 7137
= 169 7138
imp 7139 89
all 7140
imp 7141 89
* 1 7138
+ 7143 17
= 400 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7142 7149
imp 7150 89
= 7 7138
imp 7152 89
all 7153
imp 7154 89
+ 7143 5
= 400 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 104
imp 7151 7164
all 7165
* 329 400
s 7167
= 169 7168
imp 7169 89
all 7170
imp 7171 89
* 1 7168
+ 7173 17
= 511 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7172 7179
imp 7180 89
= 7 7168
imp 7182 89
all 7183
imp 7184 89
+ 7173 5
= 511 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7185 7191
imp 7192 89
imp 7193 104
imp 7181 7194
all 7195
all 7196
= 1509 664
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 662 7202
imp 7203 89
= 1509 676
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 675 7209
imp 7210 89
imp 7211 104
imp 7204 7212
all 7213
all 7214
all 7215
spec 689 252 1724
spec 7216 127 7217
spec 7197 17 7218
spec 7166 1 7219
spec 7136 5 7220
= 563 252
imp 7222 89
all 7223
imp 7224 89
imp 7082 7134
imp 7225 7226
imp 399 6539
all 7228
spec 7229 17 1724
spec 7227 1 7230
mp 2235 7231 1724
mp 7036 7232 1724
mp 7107 7221 7233
mp 7095 7234 1724
subst 7082 1 5 7235 1724
mp 7067 1724 7236
intro 7237
gen 7238
mp 7038 7055 7239
intro 7240
dne 7241
intro 7242
intro 7243
intro 7244
gen 7245
gen 7246
gen 7247
gen 7248
gen 7249
gen 7250
gen 7251
mp 1218 7021 7252
intro 7253
imp 562 908
imp 308 7255
all 7256
+ 252 17
+ 7258 1
= 7259 5
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
imp 7266 89
imp 308 7267
imp 7268 89
imp 7269 89
all 7270
+ 395 112
+ 7272 1
= 7273 5
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 911 7278
imp 7279 89
imp 7280 89
imp 308 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
spec 921 113 1724
spec 7286 5 7287
imp 1193 251
imp 510 7289
all 7290
all 7291
imp 7292 89
imp 1362 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 1161 1132
imp 399 7302
all 7303
all 7304
imp 7305 89
all 7306
imp 1556 908
imp 308 7308
all 7309
= 2069 5
imp 7311 89
all 7312
imp 7313 89
imp 1193 1132
imp 510 7315
all 7316
all 7317
imp 7318 89
all 7319
imp 7320 89
imp 7314 7321
imp 7310 7322
imp 308 7323
= 2249 5
imp 7325 89
all 7326
imp 7327 89
imp 6538 1132
imp 1069 7329
all 7330
all 7331
imp 7332 89
all 7333
imp 7334 89
imp 7328 7335
imp 911 7336
imp 308 7337
all 7338
= 2353 5
imp 7340 89
all 7341
imp 7342 89
= 2075 1077
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 1075 7348
imp 7349 89
imp 7350 1132
imp 1069 7351
all 7352
all 7353
imp 7354 89
all 7355
imp 7356 89
imp 7343 7357
imp 911 7358
imp 308 7359
all 7360
all 7361
spec 1145 127 1724
spec 7362 112 7363
spec 7339 17 7364
spec 7324 1 7365
mp 308 7366 1724
mp 7257 7367 1724
= 1501 7258
imp 7369 89
all 7370
imp 7371 89
= 2069 7272
imp 7373 89
all 7374
imp 7375 89
imp 7277 7314
imp 7376 7377
= 2249 17
imp 7379 89
all 7380
imp 7381 89
imp 108 7328
imp 7382 7383
all 7384
spec 125 127 1724
spec 7385 4555 7386
spec 7378 1 7387
= 4555 4555
spec 7370 5 1724
refl 4555
law 7391
mp 7389 7390 7392
intro 7393
mp 7372 7388 7394
mp 7263 7395 1724
mp 2745 7368 7396
= 1557 1450
imp 7398 89
all 7399
imp 7400 89
+ 1455 252
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
imp 6538 251
imp 1445 7410
all 7411
all 7412
imp 7413 89
imp 7409 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
* 531 112
s 7423
= 563 7424
imp 7425 89
all 7426
imp 7427 89
* 1 7424
+ 7429 127
= 5 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7428 7435
imp 7436 89
= 127 6160
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 6158 7442
imp 7443 89
= 112 6160
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 6158 7449
imp 7450 89
imp 7444 7451
imp 510 7452
all 7453
all 7454
imp 7455 89
imp 7437 7456
imp 7457 89
imp 7458 89
all 7459
imp 1556 993
imp 308 7461
all 7462
imp 1799 1055
imp 308 7464
all 7465
* 748 127
s 7467
= 169 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 17
= 5 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
= 252 1077
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 1075 7486
imp 7487 89
imp 7488 1091
imp 1445 7489
all 7490
all 7491
imp 7492 89
imp 7481 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 451 7498
imp 7466 7499
imp 499 7500
imp 451 949
imp 308 7502
all 7503
= 5 7088
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7086 7509
imp 7510 89
= 395 1154
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 1152 7516
imp 7517 89
= 112 1154
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 1152 7523
imp 7524 89
imp 7518 7525
imp 1069 7526
all 7527
all 7528
imp 7529 89
imp 7511 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 562 7535
imp 7504 7536
imp 945 7537
all 7538
spec 1107 1 1724
spec 1106 5 7540
spec 7539 112 7541
spec 7501 17 7542
mp 387 7543 1724
mp 7463 7544 1724
= 7273 17
imp 7546 89
all 7547
imp 7548 89
= 113 7272
imp 7550 89
all 7551
imp 7552 89
+ 309 127
= 128 7554
imp 7555 89
all 7556
imp 7557 89
+ 7554 1
= 7559 5
imp 7560 89
all 7561
imp 7562 89
imp 7563 1117
imp 7558 7564
spec 5268 7258 5269
spec 7565 5 7566
+ 17 252
= 7568 7258
spec 7551 252 1724
spec 4503 252 4504
mp 7569 7570 7571
intro 7572
mp 7553 7567 7573
mp 7549 7574 1724
mp 117 7545 7575
= 1800 2283
imp 7577 89
all 7578
imp 7579 89
+ 2288 395
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
imp 6561 251
imp 2260 7589
all 7590
all 7591
imp 7592 89
imp 7588 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
spec 7599 1 1724
imp 1193 7451
imp 510 7603
all 7604
all 7605
imp 7606 89
imp 7437 7607
imp 7608 89
spec 7417 17 1724
mp 7437 1724 1724
= 330 400
imp 7612 89
all 7613
imp 7614 89
= 252 6465
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 6463 7620
imp 7621 89
= 127 6465
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 6463 7627
imp 7628 89
imp 7622 7629
imp 7615 7630
= 252 1154
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 1152 7636
imp 7637 89
imp 7518 7638
imp 2260 7639
all 7640
spec 7641 5 1724
spec 7631 1 7642
mp 510 7643 1724
* 329 511
s 7645
= 7 7646
imp 7647 89
all 7648
imp 7649 89
* 1 7646
+ 7651 5
= 1509 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7650 7657
imp 7658 89
imp 7659 7622
imp 7615 7660
imp 6561 7518
imp 2260 7662
all 7663
spec 7664 5 1724
spec 7661 1 7665
mp 510 7666 1724
mp 1193 7667 1724
mp 7444 7644 7668
intro 7669
intro 7670
gen 7671
gen 7672
mp 7606 7611 7673
intro 7674
mp 7609 7610 7675
intro 7676
mp 7419 7602 7677
intro 7678
intro 7679
mp 7455 1724 1724
intro 7681
intro 7682
mp 7457 1724 7683
intro 7684
dne 7685
mp 7455 7680 7686
intro 7687
intro 7611
intro 7689
mp 7457 1724 7690
intro 7691
dne 7692
mp 7437 7688 7693
intro 7694
mp 7458 7695 1724
mp 7601 1724 7696
intro 7697
gen 7698
mp 7460 7576 7699
intro 7700
dne 7701
mp 7422 1724 7702
intro 7703
gen 7704
mp 7307 7397 7705
intro 7706
dne 7707
intro 7708
mp 7263 1724 1724
intro 7710
intro 7711
mp 7265 1724 7712
intro 7713
dne 7714
mp 7263 7709 7715
intro 7716
mp 7257 1724 1724
intro 7718
intro 7719
mp 7265 1724 7720
intro 7721
dne 7722
mp 7257 7717 7723
intro 7724
mp 7266 1724 1724
intro 7726
intro 7727
mp 7268 1724 7728
intro 7729
dne 7730
mp 7266 7725 7731
intro 7732
mp 308 1724 1724
intro 7734
intro 7735
mp 7268 1724 7736
intro 7737
dne 7738
mp 308 7733 7739
intro 7740
mp 7269 7741 1724
mp 7301 1724 7742
intro 7743
gen 7744
mp 7271 7288 7745
intro 7746
dne 7747
gen 7748
gen 7749
gen 7750
gen 7751
mp 1178 7254 7752
intro 7753
= 169 127
imp 7755 89
all 7756
imp 7757 89
imp 1161 7451
imp 7758 7759
all 7760
all 7761
imp 7762 89
all 7763
imp 7764 89
imp 451 7765
all 7766
= 25 17
imp 7768 89
all 7769
imp 7770 89
spec 7766 5 1724
spec 92 5 1724
mp 7771 7772 7773
intro 7774
= 169 420
imp 7776 89
all 7777
imp 7778 89
imp 7779 7759
all 7780
all 7781
imp 7782 89
all 7783
imp 7784 89
imp 1000 7785
imp 7766 7786
all 7787
= 2 17
imp 7789 89
all 7790
imp 7791 89
imp 236 1133
all 7793
all 7794
imp 7795 89
all 7796
imp 7797 89
imp 7792 7798
ind 7766
= 0 244
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 242 7805
imp 7806 89
imp 6167 7807
imp 236 7808
all 7809
all 7810
spec 7796 0 1724
= 169 17
imp 7813 89
all 7814
imp 7815 89
spec 181 5 1724
= 330 0
imp 7818 89
all 7819
imp 7820 89
imp 97 2587
imp 7821 7822
imp 108 1586
imp 2338 7824
all 7825
spec 125 6 1724
spec 7826 0 7827
spec 7823 5 7828
mp 236 7829 1724
spec 97 5 1724
mp 7792 7830 7831
mp 7816 7817 7832
intro 7833
dne 7834
intro 7835
intro 7836
gen 7837
gen 7838
mp 7811 7812 7839
intro 7840
intro 7841
mp 7799 7800 7842
mp 451 1724 1724
= 169 531
imp 7845 89
all 7846
imp 7847 89
imp 1193 1091
imp 7848 7849
all 7850
all 7851
imp 7852 89
all 7853
imp 7854 89
imp 6472 89
all 7856
imp 1161 89
all 7858
imp 7859 89
= 511 244
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 242 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
all 7870
spec 746 252 1724
spec 7871 127 7872
spec 7860 5 7873
imp 6538 7525
imp 752 7875
all 7876
all 7877
imp 7878 89
all 7879
imp 7880 89
* 420 252
s 7882
= 169 7883
imp 7884 89
all 7885
imp 7886 89
* 1 7883
+ 7888 17
= 5 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7887 7894
imp 7895 89
imp 7638 7525
imp 399 7897
all 7898
all 7899
imp 7900 89
imp 7896 7901
imp 7902 89
imp 7903 89
all 7904
= 59 395
imp 7906 89
all 7907
imp 7908 89
imp 1556 7909
imp 308 7910
all 7911
* 531 395
s 7913
= 169 7914
imp 7915 89
all 7916
imp 7917 89
* 1 7914
+ 7919 17
= 5 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7918 7925
imp 7926 89
= 395 1186
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 1184 7932
imp 7933 89
= 112 1186
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 1184 7939
imp 7940 89
imp 7934 7941
imp 510 7942
all 7943
all 7944
imp 7945 89
imp 7927 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 1556 7951
imp 7912 7952
imp 1487 7953
= 59 309
imp 7955 89
all 7956
imp 7957 89
imp 451 7958
imp 308 7959
all 7960
= 5 7060
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7059 7966
imp 7967 89
= 309 6531
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 6529 7973
imp 7974 89
= 112 6531
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 6529 7980
imp 7981 89
imp 7975 7982
imp 1069 7983
all 7984
all 7985
imp 7986 89
imp 7968 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 1799 7992
imp 7961 7993
imp 2248 7994
all 7995
= 400 1077
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 1075 8001
imp 8002 89
imp 8003 1091
imp 1069 8004
all 8005
all 8006
imp 8007 89
imp 1065 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 451 8013
imp 1058 8014
imp 499 8015
all 8016
all 8017
spec 1107 5 1724
spec 8018 112 8019
spec 7996 17 8020
spec 7954 1 8021
mp 945 8022 1724
imp 2312 7909
imp 308 8024
spec 8025 1 1724
mp 308 8026 1724
= 128 395
imp 8028 89
all 8029
imp 8030 89
= 25 252
imp 8032 89
all 8033
imp 8034 89
imp 2745 108
imp 8035 8036
spec 124 112 6033
spec 8037 252 8038
mp 562 8039 1724
mp 8031 8040 1724
mp 1799 8027 8041
intro 8042
intro 8043
gen 8044
mp 952 8023 8045
= 2249 127
imp 8047 89
all 8048
imp 8049 89
imp 7343 108
imp 6678 8051
spec 124 395 6033
spec 8052 112 8053
* 420 309
s 8055
= 7 8056
imp 8057 89
all 8058
imp 8059 89
* 1 8056
+ 8061 5
= 400 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 8060 8067
imp 8068 89
imp 8069 2395
= 8 511
imp 8071 89
all 8072
imp 8073 89
imp 1193 8074
all 8075
= 8 1509
imp 8077 89
all 8078
imp 8079 89
imp 7048 8080
all 8081
all 8082
spec 1112 395 1724
spec 8083 252 8084
spec 8076 17 8085
spec 8070 1 8086
mp 6472 8087 1724
mp 2312 8054 8088
mp 8050 8089 1724
mp 562 8046 8090
imp 6561 7941
imp 4238 8092
all 8093
all 8094
imp 8095 89
all 8096
imp 8097 89
spec 8096 1 1724
= 5 252
imp 8100 89
= 330 309
imp 8102 89
all 8103
imp 8104 89
= 395 7186
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 7185 8110
imp 8111 89
= 127 7186
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 7185 8117
imp 8118 89
imp 8112 8119
imp 8105 8120
= 252 6531
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 6529 8126
imp 8127 89
imp 7975 8128
imp 1445 8129
all 8130
spec 8131 5 1724
spec 8121 1 8132
mp 399 8133 1724
* 329 1509
s 8135
= 7 8136
imp 8137 89
all 8138
imp 8139 89
* 1 8136
+ 8141 5
= 2075 8142
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 8140 8147
imp 8148 89
imp 8149 8112
imp 8105 8150
imp 6585 7975
imp 1445 8152
all 8153
spec 8154 5 1724
spec 8151 1 8155
mp 399 8156 1724
mp 6538 8157 1724
mp 7638 8134 8158
intro 8159
= 25 395
imp 8161 89
all 8162
imp 8163 89
spec 6681 252 6682
spec 6688 252 6689
mp 752 8166 1724
mp 8164 8165 8167
mp 8101 8168 1724
mp 399 8160 8169
mp 7525 1724 8170
intro 8171
* 6 400
s 8173
= 169 8174
imp 8175 89
all 8176
imp 8177 89
* 1 8174
+ 8179 17
= 127 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8178 8185
imp 8186 89
subst 4389 5 252 1724 4391
* 748 511
s 8189
= 7 8190
imp 8191 89
all 8192
imp 8193 89
* 1 8190
+ 8195 5
= 1509 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8194 8201
imp 8202 89
* 2281 400
s 8204
= 7 8205
imp 8206 89
all 8207
imp 8208 89
* 1 8205
+ 8210 5
= 127 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8209 8216
imp 8217 89
= 563 8190
imp 8219 89
all 8220
imp 8221 89
+ 8195 127
= 1509 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8222 8228
imp 8229 89
* 2281 1509
s 8231
= 1557 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 252
= 2075 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
= 7 8232
imp 8246 89
all 8247
imp 8248 89
+ 8237 5
= 2075 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 8249 8255
imp 8256 89
imp 8257 5030
imp 8245 8258
* 2396 2075
s 8260
= 169 8261
imp 8262 89
all 8263
imp 8264 89
* 1 8261
+ 8266 17
= 2261 8267
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 8265 8272
imp 8273 89
= 7 8261
imp 8275 89
all 8276
imp 8277 89
+ 8266 5
= 2261 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 8278 8284
imp 8285 89
imp 8286 104
imp 8274 8287
all 8288
* 329 2261
s 8290
= 169 8291
imp 8292 89
all 8293
imp 8294 89
* 1 8291
+ 8296 17
= 2361 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8295 8302
imp 8303 89
= 7 8291
imp 8305 89
all 8306
imp 8307 89
+ 8296 5
= 2361 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8308 8314
imp 8315 89
imp 8316 104
imp 8304 8317
all 8318
all 8319
= 2454 664
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 662 8325
imp 8326 89
= 2454 676
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
imp 675 8332
imp 8333 89
imp 8334 104
imp 8327 8335
all 8336
all 8337
all 8338
spec 689 511 1724
spec 8339 400 8340
spec 8320 252 8341
spec 8289 112 8342
spec 8259 1 8343
mp 8230 8344 1724
mp 8203 8345 1724
subst 8218 112 1 8346 1724
intro 8347
* 6 1509
s 8349
= 169 8350
imp 8351 89
all 8352
imp 8353 89
* 1 8350
+ 8355 17
= 2075 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8354 8361
imp 8362 89
= 1 395
refl 252
law 8365
subst 8364 252 5 8188 8366
subst 8363 5 252 8367 1724
mp 8203 8348 8368
subst 8187 252 5 8188 8369
mp 7525 1724 8370
intro 8371
mp 8101 8172 8372
intro 8373
dne 8374
intro 8375
intro 8376
gen 8377
gen 8378
mp 7878 8099 8379
intro 8380
intro 8381
mp 7900 1724 1724
intro 8383
intro 8384
mp 7902 1724 8385
intro 8386
dne 8387
mp 7900 8382 8388
intro 8389
mp 7896 1724 1724
intro 8391
intro 8392
mp 7902 1724 8393
intro 8394
dne 8395
mp 7896 8390 8396
intro 8397
mp 7903 8398 1724
mp 8098 1724 8399
intro 8400
gen 8401
mp 7905 8091 8402
intro 8403
dne 8404
mp 7881 1724 8405
intro 8406
gen 8407
mp 7857 7874 8408
intro 8409
dne 8410
mp 7855 1724 8411
intro 8412
gen 8413
mp 7764 7844 8414
intro 8415
dne 8416
intro 8417
= 25 168
imp 8419 89
all 8420
imp 8421 89
imp 186 108
imp 8422 8423
spec 124 193 6033
spec 8424 17 8425
spec 102 1 1724
mp 102 8426 8427
mp 1000 8428 1724
mp 451 8418 8429
intro 8430
intro 8431
gen 8432
mp 7788 7843 8433
mp 7767 7775 8434
intro 8435
intro 8436
intro 8437
gen 8438
gen 8439
gen 8440
gen 8441
mp 1146 7754 8442
intro 8443
mp 248 1724 1724
intro 8445
intro 8446
mp 250 1724 8447
intro 8448
dne 8449
+ 5 243
= 8451 127
spec 8033 243 1724
* 5 658
+ 17 8454
= 8455 1
= 1 252
refl 127
law 8458
subst 8457 127 244 1724 8459
= 25 42
spec 15 5 1724
spec 8461 243 8462
subst 8456 244 127 8460 8463
mp 8452 8453 8464
intro 8465
mp 8035 1724 8466
intro 8467
gen 8468
mp 247 8450 8469
intro 8470
dne 8471
intro 8472
gen 8473
gen 8474
gen 8475
gen 8476
mp 1113 8444 8477
intro 8478
* 6 252
s 8480
* 8481 1
* 7883 17
s 8483
= 8482 8484
imp 8485 89
all 8486
imp 8487 89
imp 5382 8488
all 8489
imp 8490 89
all 8491
imp 204 949
imp 308 8493
all 8494
* 6 395
s 8496
* 8497 1
* 6459 17
s 8499
= 8498 8500
imp 8501 89
all 8502
imp 8503 89
imp 1000 8504
all 8505
imp 8506 89
all 8507
imp 8508 89
imp 8495 8509
imp 945 8510
spec 1017 17 1724
spec 8511 5 8512
mp 499 8513 1724
mp 1058 8514 1724
= 330 7883
imp 8516 89
all 8517
imp 8518 89
+ 7888 112
= 5 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 8519 8525
imp 8526 89
imp 1161 7525
imp 399 8528
all 8529
all 8530
imp 8531 89
imp 8527 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
* 658 5
s 8538
* 657 252
+ 8540 17
* 8539 8541
+ 252 8542
= 8543 664
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
imp 662 8548
imp 8549 89
* 7914 112
s 8551
* 7913 309
+ 8553 127
* 8552 8554
+ 309 8555
= 8556 1077
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 1075 8561
imp 8562 89
imp 1084 8563
imp 1069 8564
all 8565
all 8566
imp 8567 89
imp 8550 8568
imp 8569 89
s 643
* 237 127
+ 8572 5
* 8571 8573
+ 127 8574
spec 8535 8575 1724
= 25 657
imp 8577 89
all 8578
imp 8579 89
imp 121 6687
spec 175 5 1724
spec 8581 237 8582
= 128 657
imp 8584 89
all 8585
imp 8586 89
= 25 127
imp 8588 89
all 8589
imp 8590 89
= 113 252
imp 8592 89
all 8593
imp 8594 89
imp 2745 121
imp 8595 8596
= 128 17
imp 8598 89
all 8599
imp 8600 89
imp 108 1117
imp 8601 8602
all 8603
spec 125 5 1724
spec 8604 112 8605
spec 8597 237 8606
mp 8591 8607 1724
+ 6343 1
= 8609 657
imp 8610 89
all 8611
imp 8612 89
= 128 6343
imp 8614 89
all 8615
imp 8616 89
* 51 252
= 1501 8618
imp 8619 89
all 8620
imp 8621 89
+ 8618 1
= 8623 5
imp 8624 89
all 8625
imp 8626 89
imp 8627 2745
imp 8622 8628
= 2069 17
imp 8630 89
all 8631
imp 8632 89
imp 108 7314
imp 8633 8634
all 8635
spec 125 112 1724
spec 8636 6320 8637
spec 8629 237 8638
= 112 6320
imp 5030 2745
spec 110 112 1724
spec 8641 6320 8642
= 1 6343
spec 56 112 1724
refl 6320
law 8646
subst 8644 6320 112 8645 8647
mp 8640 8643 8648
mp 8617 8639 8649
= 128 127
imp 8651 89
all 8652
imp 8653 89
= 304 420
imp 8655 89
all 8656
imp 8657 89
= 8623 421
imp 8659 89
all 8660
imp 8661 89
imp 2745 8662
imp 8658 8663
= 304 531
imp 8665 89
all 8666
imp 8667 89
+ 6358 1
= 8669 532
imp 8670 89
all 8671
imp 8672 89
imp 108 8673
imp 8668 8674
all 8675
= 8669 148
imp 8677 89
all 8678
imp 8679 89
imp 108 8680
imp 499 8681
all 8682
all 8683
spec 157 51 1724
spec 8684 168 8685
spec 8676 112 8686
spec 8664 112 8687
spec 483 17 1724
mp 5629 8688 8689
spec 92 112 1724
mp 8654 8690 8691
mp 8613 8650 8692
mp 8587 8608 8693
mp 8580 8583 8694
mp 662 1724 8695
* 1 8573
+ 8697 127
* 8698 238
+ 8699 5
= 8575 8700
spec 8545 8698 1724
s 1032
* 8703 8541
+ 252 8704
* 1 8541
+ 8706 252
* 8707 658
+ 8708 17
= 8705 8709
* 7883 1
s 8711
* 7882 395
+ 8713 5
* 8712 8714
+ 395 8715
* 1 8714
+ 8717 395
* 8718 7883
+ 8719 5
= 8716 8720
all 8721
* 7914 1
s 8723
* 7913 17
+ 8725 5
* 8724 8726
+ 17 8727
* 1 8726
+ 8729 17
* 8730 7914
+ 8731 5
= 8728 8732
all 8733
all 8734
spec 1030 237 1724
spec 8735 127 8736
spec 8722 5 8737
spec 8710 1 8738
mp 8701 8702 8739
intro 8740
mp 8547 8696 8741
intro 8742
mp 8550 1724 8743
* 1071 1
= 8745 8555
imp 8746 89
all 8747
imp 8748 89
* 7023 1
= 8750 5
imp 8751 89
all 8752
imp 8753 89
+ 400 5
= 8755 7060
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 7059 8760
imp 8761 89
imp 8754 8762
imp 7067 8763
+ 8713 112
* 8484 8765
= 169 7069
imp 8767 89
all 8768
imp 8769 89
+ 7074 17
= 511 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8770 8776
imp 8777 89
* 7069 1
= 8779 5
imp 8780 89
all 8781
imp 8782 89
+ 511 5
= 8784 8771
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8770 8789
imp 8790 89
imp 8783 8791
imp 8778 8792
all 8793
= 169 7646
imp 8795 89
all 8796
imp 8797 89
+ 7651 17
= 1509 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
* 7646 1
= 8807 5
imp 8808 89
all 8809
imp 8810 89
+ 1509 5
= 8812 8799
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8798 8817
imp 8818 89
imp 8811 8819
imp 8806 8820
all 8821
all 8822
= 2075 664
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 662 8828
imp 8829 89
+ 2075 5
= 8831 664
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 662 8836
imp 8837 89
imp 1036 8838
imp 8830 8839
all 8840
all 8841
all 8842
spec 1050 395 1724
spec 8843 252 8844
spec 8823 5 8845
spec 8794 1 8846
spec 8764 8766 8847
mp 1084 8848 1724
= 8745 8552
imp 8850 89
all 8851
imp 8852 89
* 748 309
s 8854
* 8855 127
s 8856
= 8750 8857
imp 8858 89
all 8859
imp 8860 89
* 8857 5
= 8750 8862
imp 8863 89
all 8864
imp 8865 89
imp 8861 8866
= 8779 17
imp 8868 89
all 8869
imp 8870 89
= 8779 69
imp 8872 89
all 8873
imp 8874 89
imp 8871 8875
all 8876
spec 893 8481 1724
spec 8877 8484 8878
spec 8867 8765 8879
= 7 395
imp 8881 89
all 8882
imp 8883 89
* 6 309
s 8885
* 8886 1
= 8887 8857
imp 8888 89
all 8889
imp 8890 89
imp 8884 8891
spec 8892 5 1724
mp 1069 8893 1724
mp 8853 8880 8894
mp 8749 8849 8895
intro 8896
intro 8897
gen 8898
gen 8899
mp 8567 8744 8900
intro 8901
mp 8570 8576 8902
intro 8903
mp 8537 1724 8904
intro 8905
gen 8906
mp 8492 8515 8907
intro 8908
dne 8909
intro 8910
intro 8911
intro 8912
gen 8913
gen 8914
gen 8915
gen 8916
mp 1108 8479 8917
intro 8918
mp 662 1724 1724
intro 8920
intro 8921
mp 670 1724 8922
intro 8923
dne 8924
mp 662 1724 8925
mp 668 1724 1724
intro 8927
intro 8928
mp 670 1724 8929
intro 8930
dne 8931
+ 395 17
= 8933 8520
imp 8934 89
all 8935
imp 8936 89
= 8711 17
imp 8938 89
all 8939
+ 309 112
+ 7919 127
= 8941 8942
imp 8943 89
all 8944
imp 8945 89
* 8 7883
+ 8947 112
= 8933 8948
spec 8944 8 1724
* 18 7914
+ 8951 127
= 4502 8952
* 5 7883
+ 8954 112
= 1 309
refl 395
law 8957
subst 8956 395 8955 1724 8958
* 17 7914
+ 8960 127
+ 8961 1
= 8962 8952
* 7914 5
= 1 8964
refl 8711
law 8966
subst 8965 8711 17 1724 8967
subst 5033 17 8711 8968 5041
+ 8961 8964
= 8970 1
* 127 252
* 1 8972
* 5 8972
+ 253 112
+ 8974 8975
+ 5 8976
+ 2998 8977
+ 8973 8978
+ 1 8979
= 1 8952
= 8952 1
+ 8974 253
+ 5 8983
+ 2998 8984
+ 8973 8985
+ 1 8986
+ 8987 112
* 252 395
* 5 8989
* 17 8989
+ 8991 5031
+ 17 8992
+ 691 8993
+ 8990 8994
+ 5 8995
+ 8996 127
= 8997 1
+ 8986 112
+ 1 8999
+ 8995 127
+ 5 9001
= 9002 8
= 9001 1
+ 8985 112
+ 8973 9005
+ 8994 127
+ 8990 9007
+ 8990 1
= 9008 9009
= 9007 1
+ 8984 112
+ 2998 9012
+ 8993 127
+ 691 9014
= 9015 2974
= 9014 1
+ 8983 112
+ 5 9018
+ 8992 127
+ 17 9020
= 9021 25
+ 8992 1
+ 5031 1
+ 8991 9024
= 9023 9025
* 395 309
* 112 9027
+ 9028 5
+ 9029 1
+ 9028 8
= 9030 9031
all 9032
spec 23 8974 1724
spec 9033 253 9034
spec 9026 112 9035
refl 9019
law 9037
subst 9022 9018 8976 9036 9038
+ 8993 1
+ 17 9023
= 9040 9041
+ 112 8
= 159 9043
all 9044
spec 23 5 1724
spec 9045 8983 9046
spec 9042 112 9047
subst 9017 9019 8977 9039 9048
refl 9013
law 9050
subst 9016 9012 8977 9049 9051
+ 8994 1
+ 691 9040
= 9053 9054
+ 2979 5
+ 9056 1
+ 2979 8
= 9057 9058
all 9059
spec 23 2998 1724
spec 9060 8984 9061
spec 9055 112 9062
subst 9011 9013 8978 9052 9063
refl 9006
law 9065
subst 9010 9005 8978 9064 9066
+ 8995 1
+ 8990 9053
= 9068 9069
* 17 9027
+ 9071 5
+ 9072 1
+ 9071 8
= 9073 9074
all 9075
spec 23 8973 1724
spec 9076 8985 9077
spec 9070 112 9078
subst 9004 9006 8979 9067 9079
refl 9000
law 9081
subst 9003 8999 8979 9080 9082
+ 8996 1
+ 5 9068
= 9084 9085
spec 23 1 1724
spec 22 8986 9087
spec 9086 112 9088
subst 8998 9000 8980 9083 9089
+ 1 127
= 8952 9091
= 8951 1
+ 8972 252
+ 51 9094
* 13 9095
+ 5 17
+ 8989 395
+ 51 9098
* 9097 9099
= 9100 1
+ 8973 2998
+ 1 9102
+ 9103 8984
+ 8990 691
+ 5 9105
+ 9106 8993
= 9107 1
+ 9102 8984
+ 1 9109
+ 9105 8993
+ 5 9111
= 9112 8
+ 9105 1
+ 8990 2974
= 9114 9115
spec 9076 2998 9077
spec 9116 8984 9117
refl 9110
law 9119
subst 9113 9109 8986 9118 9120
+ 9106 1
+ 5 9114
= 9122 9123
spec 22 9102 9087
spec 9124 8984 9125
subst 9108 9110 8987 9121 9126
* 1 9095
* 5 9095
+ 9128 9129
* 5 9099
* 17 9099
+ 9131 9132
= 9133 1
+ 9103 9129
+ 9106 9132
= 9136 9122
= 9132 1
* 5 51
* 5 9094
+ 9139 9140
* 17 51
* 17 9098
+ 9142 9143
= 9144 1
+ 5 9140
+ 17 9143
= 9147 25
+ 8989 1
* 17 9149
+ 8991 70
= 9150 9151
* 112 8
+ 148 882
= 9153 9154
all 9155
spec 74 5 1724
spec 9156 8972 9157
spec 9152 252 9158
refl 9146
law 9160
subst 9148 9140 8983 9159 9161
+ 1 9143
= 9144 9163
refl 9141
law 9165
subst 9164 9139 5 4184 9166
subst 9145 9146 8984 9162 9167
* 17 304
+ 9142 70
= 9169 9170
spec 9156 51 9157
spec 9171 9094 9172
subst 9138 9141 8984 9168 9173
refl 9135
law 9175
subst 9137 9129 8984 9174 9176
+ 1 9132
= 9133 9178
= 9131 1
* 1 9094
+ 52 9181
* 5 9098
+ 9139 9183
= 9184 1
+ 1 9181
+ 5 9183
= 9187 8
* 5 9149
+ 8990 59
= 9189 9190
spec 74 1 1724
spec 73 8972 9192
spec 9191 252 9193
refl 9186
law 9195
subst 9188 9181 9102 9194 9196
+ 1 9183
= 9184 9198
spec 53 1 1724
refl 9182
law 9201
subst 9199 52 1 9200 9202
subst 9185 9186 9103 9197 9203
* 5 304
+ 9139 59
= 9205 9206
spec 73 51 9192
spec 9207 9094 9208
subst 9180 9182 9103 9204 9209
refl 9130
law 9211
subst 9179 9128 9103 9210 9212
subst 9134 9135 9104 9177 9213
* 9097 1
+ 59 70
= 9215 9216
spec 80 1 1724
spec 79 5 9218
spec 9217 9095 9219
subst 9101 9130 9104 9214 9220
subst 9101 9104 8987 9127 9221
* 13 7883
* 9097 7914
= 9224 9215
= 7914 1
+ 9094 51
+ 9098 51
= 9228 1
+ 51 252
+ 8972 9230
+ 8989 304
+ 51 9149
= 9232 9233
+ 9027 8
+ 9027 1
+ 5 9236
= 9235 9237
all 9238
spec 34 8972 1724
spec 9239 51 9240
spec 9234 252 9241
+ 8972 4545
+ 395 51
+ 8989 9244
= 9245 9149
+ 1 395
= 2069 9247
spec 15 252 1724
spec 9248 51 9249
refl 9243
law 9251
subst 9246 4545 9230 9250 9252
+ 9098 1
+ 8989 2069
= 9254 9255
+ 9027 5
+ 9257 1
= 9258 9235
all 9259
spec 23 8972 1724
spec 9260 252 9261
spec 9256 51 9262
subst 9229 9243 9231 9253 9263
subst 9229 9231 9095 9242 9264
s 9094
= 1 9228
+ 9094 0
s 9268
+ 9098 0
s 9270
= 9271 193
add0 9094
law 9273
refl 9269
law 9275
subst 9272 9268 9094 9274 9276
addS 9094 0
law 9278
subst 9229 9269 9266 9277 9279
refl 9227
law 9281
subst 9267 9227 9266 9280 9282
= 7914 193
= 7913 1
* 4531 252
* 9230 395
= 9287 1
+ 252 8972
spec 9248 8972 9249
+ 8618 8972
* 51 395
+ 9292 8989
+ 1 8989
= 9293 9294
spec 56 252 1724
refl 9291
law 9297
subst 9295 8618 252 9296 9298
* 9230 1
+ 55 3586
= 9300 9301
+ 51 5
* 9303 1
+ 55 59
= 9304 9305
all 9306
spec 80 51 1724
spec 9307 127 9308
spec 9302 252 9309
subst 9288 9291 9289 9299 9310
subst 9288 9289 9094 9290 9311
= 7913 4270
= 531 1
= 1 4545
= 4545 1
+ 127 0
s 9317
= 4095 193
add0 127
law 9320
refl 9318
law 9322
subst 9319 9317 127 9321 9323
addS 127 0
law 9325
subst 9316 9318 420 9324 9326
refl 4543
law 9328
subst 9315 4543 420 9327 9329
subst 9314 4543 4531 4548 9330
refl 7882
law 9332
subst 9313 420 4531 9331 9333
subst 9285 9286 9094 9312 9334
refl 7883
law 9336
subst 9284 7882 9094 9335 9337
subst 9226 9266 9227 9283 9338
subst 9226 9227 9095 9265 9339
refl 9223
law 9341
subst 9225 7883 9095 9340 9342
= 8951 7919
spec 8461 1 8462
refl 8947
law 9346
subst 9344 8 13 9345 9347
subst 9093 9223 9096 9343 9348
subst 9093 9096 8987 9222 9349
refl 8948
law 9351
subst 9092 8947 8987 9350 9352
subst 8982 8988 8980 9090 9353
subst 8981 8948 8980 9354 9352
+ 8977 9103
+ 5031 127
+ 8991 9357
+ 17 9358
+ 9359 9106
= 9360 1
+ 2998 8976
+ 8973 9362
+ 1 9363
+ 5 9364
+ 691 9358
+ 8990 9366
+ 5 9367
+ 17 9368
= 9369 1
+ 5 9363
+ 1 9371
+ 17 9367
+ 5 9373
= 9374 8
= 9373 1
+ 5 9362
+ 8973 9377
+ 17 9366
+ 8990 9379
= 9380 9009
+ 17 2974
+ 691 25
= 9382 9383
+ 5 113
= 9043 9385
all 9386
spec 34 5 1724
spec 9387 2998 9388
spec 9384 8976 9389
refl 9378
law 9391
subst 9381 9377 8978 9390 9392
+ 17 9009
+ 8990 25
= 9394 9395
spec 9387 8973 9388
spec 9396 9362 9397
subst 9376 9378 8979 9393 9398
refl 9372
law 9400
subst 9375 9371 8979 9399 9401
spec 9387 1 9388
spec 32 9363 9403
subst 9370 9372 8980 9402 9404
+ 8976 9103
+ 5 9406
+ 9358 9106
+ 17 9408
= 9409 25
= 9408 1
+ 2998 8975
+ 8973 9412
+ 1 9413
+ 8974 9414
+ 691 9357
+ 8990 9416
+ 5 9417
+ 8991 9418
= 9419 1
+ 8974 9413
+ 1 9421
+ 8991 9417
+ 5 9423
= 9424 8
= 9423 1
+ 8974 9412
+ 8973 9427
+ 8991 9416
+ 8990 9429
= 9430 9009
+ 8991 2974
+ 8991 1
+ 691 9433
= 9432 9434
+ 9028 1
+ 5 9436
= 9031 9437
all 9438
spec 34 8974 1724
spec 9439 2998 9440
spec 9435 8975 9441
refl 9428
law 9443
subst 9431 9427 9362 9442 9444
+ 8991 9009
+ 8990 9433
= 9446 9447
spec 9439 8973 9440
spec 9448 9412 9449
subst 9426 9428 9363 9445 9450
refl 9422
law 9452
subst 9425 9421 9363 9451 9453
+ 8991 8
+ 5 9433
= 9455 9456
spec 9439 1 9440
spec 9457 9413 9458
subst 9420 9422 9364 9454 9459
+ 8975 9103
+ 8974 9461
+ 9357 9106
+ 8991 9463
= 9464 9433
= 9463 1
+ 2998 112
+ 8973 9467
+ 1 9468
+ 253 9469
+ 691 127
+ 8990 9471
+ 5 9472
+ 5031 9473
= 9474 1
+ 253 9468
+ 1 9476
+ 5031 9472
+ 5 9478
= 9479 8
= 9478 1
+ 253 9467
+ 8973 9482
+ 5031 9471
+ 8990 9484
= 9485 9009
+ 5031 2974
+ 691 9024
= 9487 9488
+ 5196 8
+ 5196 1
+ 5 9491
= 9490 9492
all 9493
spec 34 253 1724
spec 9494 2998 9495
spec 9489 112 9496
refl 9483
law 9498
subst 9486 9482 9412 9497 9499
+ 5031 9009
+ 8990 9024
= 9501 9502
spec 9494 8973 9495
spec 9503 9467 9504
subst 9481 9483 9413 9500 9505
refl 9477
law 9507
subst 9480 9476 9413 9506 9508
+ 5031 8
+ 5 9024
= 9510 9511
spec 9494 1 9495
spec 9512 9468 9513
subst 9475 9477 9414 9509 9514
+ 112 9103
+ 253 9516
+ 127 9106
+ 5031 9518
= 9519 9024
= 9518 1
+ 112 9102
+ 1 9522
+ 127 9105
+ 5 9524
= 9525 8
= 9524 1
+ 112 2998
+ 8973 9528
+ 127 691
+ 8990 9530
= 9531 9009
= 128 9091
spec 15 112 1724
spec 9533 2998 9534
refl 9529
law 9536
subst 9532 9528 9467 9535 9537
+ 127 9009
+ 8990 128
= 9539 9540
+ 252 8
+ 5 1501
= 9542 9543
all 9544
spec 34 112 1724
spec 9545 8973 9546
spec 9541 2998 9547
subst 9527 9529 9468 9538 9548
refl 9523
law 9550
subst 9526 9522 9468 9549 9551
spec 9545 1 9546
spec 4538 9102 9553
subst 9521 9523 9469 9552 9554
refl 9517
law 9556
subst 9520 9516 9469 9555 9557
+ 9357 1
+ 5031 128
= 9559 9560
+ 5196 5
+ 9562 1
= 9563 9490
all 9564
spec 23 253 1724
spec 9565 112 9566
spec 9561 9103 9567
subst 9466 9517 9470 9558 9568
subst 9466 9470 9414 9515 9569
refl 9462
law 9571
subst 9465 9461 9414 9570 9572
+ 9358 1
+ 8991 9559
= 9574 9575
spec 9033 8975 9034
spec 9576 9103 9577
subst 9411 9462 9415 9573 9578
subst 9411 9415 9364 9460 9579
refl 9407
law 9581
subst 9410 9406 9364 9580 9582
+ 9359 1
+ 17 9574
= 9584 9585
spec 9045 8976 9046
spec 9586 9103 9587
subst 9361 9407 9365 9583 9588
subst 9361 9365 8980 9405 9589
+ 8977 8711
+ 9359 8964
= 9592 9584
= 8964 1
* 9095 1
* 9099 5
= 9596 1
* 9094 1
+ 55 9598
* 9098 5
+ 218 9600
= 9601 1
+ 1 9598
+ 5 9600
= 9604 8
= 9600 1
* 8972 1
+ 9607 3586
* 8989 5
* 395 5
+ 9609 9610
= 9611 1
+ 8973 3586
+ 8990 9610
= 9614 9009
* 395 1
= 9616 4270
spec 66 252 1724
spec 9617 1 9618
refl 9613
law 9620
subst 9615 3586 2998 9619 9621
+ 1 9610
= 9611 9623
= 9609 1
* 127 2998
* 252 691
= 9627 1
* 4407 252
* 253 1
* 5 3586
= 9630 9631
spec 85 127 4403
spec 9632 252 9633
* 3581 252
* 4418 395
= 9636 4270
= 3586 2998
spec 66 127 1724
spec 9638 1 9639
refl 9635
law 9641
subst 9637 3581 4407 9640 9642
= 1 9636
* 9610 1
* 395 59
= 9645 9646
all 9647
spec 86 127 1724
spec 9648 1 9649
spec 4421 252 9650
subst 9644 9635 9626 9651 9642
subst 9628 9635 9629 9643 9652
subst 9628 9629 8973 9634 9653
* 127 3586
* 252 9610
= 9656 3586
refl 9655
law 9658
subst 9657 3586 2998 9619 9659
* 8989 1
* 252 9616
= 9661 9662
spec 9648 252 9649
spec 9663 1 9664
subst 9625 9655 9626 9660 9665
subst 9625 9626 8973 9654 9666
refl 9608
law 9668
subst 9624 9607 8973 9667 9669
subst 9612 9613 9102 9622 9670
* 9098 1
+ 9661 9616
= 9672 9673
* 9257 1
* 9027 1
+ 9676 59
= 9675 9677
all 9678
spec 80 8972 1724
spec 9679 252 9680
spec 9674 1 9681
subst 9606 9608 9102 9671 9682
refl 9603
law 9684
subst 9605 9598 9102 9683 9685
+ 1 9600
= 9601 9687
spec 56 1 1724
refl 9599
law 9690
subst 9688 55 1 9689 9691
subst 9602 9603 9103 9686 9692
* 9099 1
+ 55 9672
= 9694 9695
spec 9307 9094 9308
spec 9696 1 9697
subst 9597 9599 9103 9693 9698
= 8964 64
subst 9700 7883 9095 9340 8967
subst 9594 9595 9103 9699 9701
refl 9591
law 9703
subst 9593 8711 9103 9702 9704
+ 1 8964
= 8970 9706
= 8961 1
= 8961 9091
= 8960 1
= 8960 70
refl 8954
law 9712
subst 9711 7883 9095 9340 9713
subst 9710 9129 8984 9174 9714
refl 8955
law 9716
subst 9709 8954 8984 9715 9717
subst 9708 9012 8977 9049 9718
+ 8955 8711
refl 9720
law 9721
subst 9707 8955 8977 9719 9722
subst 8971 9591 9356 9705 9723
subst 8971 9356 8980 9590 9724
subst 8971 8980 8948 9355 9725
subst 8963 8711 17 8969 9726
subst 8953 8955 395 8959 9727
mp 8949 8950 9728
intro 9729
mp 8946 1724 9730
intro 9731
gen 9732
mp 8940 1724 9733
intro 9734
dne 9735
mp 8937 1724 9736
intro 9737
gen 9738
mp 667 8932 9739
intro 9740
dne 9741
mp 1041 8926 9742
intro 9743
intro 9744
intro 9745
gen 9746
gen 9747
gen 9748
gen 9749
gen 9750
mp 1051 8919 9751
intro 9752
+ 4091 17
* 422 9754
+ 112 9755
= 9756 1
* 1 355
* 17 112
* 1 9759
* 112 112
* 17 9761
* 1 9762
+ 17 9759
+ 5 9764
+ 9763 9765
+ 9760 9766
+ 9758 9767
+ 64 9768
* 5 9754
+ 9770 112
* 9771 420
+ 9772 17
= 1 9773
= 9773 1
+ 9763 9764
+ 9760 9776
+ 9758 9777
+ 64 9778
+ 9779 5
* 5 6193
* 112 127
* 5 9782
* 127 127
* 112 9784
* 5 9785
+ 112 9782
+ 9786 9787
+ 9783 9788
+ 9781 9789
+ 1307 9790
+ 9791 17
= 9792 1
+ 9778 5
+ 64 9794
+ 9790 17
+ 1307 9796
+ 1307 1
= 9797 9798
= 9796 1
+ 9777 5
+ 9758 9801
+ 9789 17
+ 9781 9803
+ 9781 1
= 9804 9805
= 9803 1
+ 9776 5
+ 9760 9808
+ 9788 17
+ 9783 9810
+ 9783 1
= 9811 9812
= 9810 1
+ 9764 5
+ 9763 9815
+ 9787 17
+ 9786 9817
+ 9786 1
= 9818 9819
= 9817 1
+ 5 9759
+ 17 9822
+ 112 25
+ 17 113
= 9824 9825
spec 4539 5 4540
spec 9826 9759 9827
+ 9759 5
+ 17 9829
+ 9782 17
+ 112 9831
= 9832 113
+ 9782 1
+ 1 9782
= 9834 9835
spec 15 9759 1724
spec 9836 5 9837
refl 9830
law 9839
subst 9833 9829 9822 9838 9840
+ 9787 1
+ 112 9834
= 9842 9843
spec 4558 9759 4559
spec 9844 5 9845
subst 9821 9830 9823 9841 9846
subst 9821 9823 9765 9828 9847
refl 9816
law 9849
subst 9820 9815 9765 9848 9850
+ 9788 1
+ 9786 9842
= 9852 9853
* 252 252
* 127 9855
* 17 9856
+ 9857 5
+ 9858 1
+ 9857 8
= 9859 9860
all 9861
spec 23 9763 1724
spec 9862 9764 9863
spec 9854 5 9864
subst 9814 9816 9766 9851 9865
refl 9809
law 9867
subst 9813 9808 9766 9866 9868
+ 9789 1
+ 9783 9852
= 9870 9871
* 17 8972
+ 9873 5
+ 9874 1
+ 9873 8
= 9875 9876
all 9877
spec 23 9760 1724
spec 9878 9776 9879
spec 9872 5 9880
subst 9807 9809 9767 9869 9881
refl 9802
law 9883
subst 9806 9801 9767 9882 9884
+ 9790 1
+ 9781 9870
= 9886 9887
* 17 1219
+ 9889 5
+ 9890 1
+ 9889 8
= 9891 9892
all 9893
spec 23 9758 1724
spec 9894 9777 9895
spec 9888 5 9896
subst 9800 9802 9768 9885 9897
refl 9795
law 9899
subst 9799 9794 9768 9898 9900
+ 9791 1
+ 1307 9886
= 9902 9903
+ 9829 1
+ 9759 8
= 9905 9906
all 9907
spec 23 64 1724
spec 9908 9778 9909
spec 9904 5 9910
subst 9793 9795 9769 9901 9911
= 9773 42
= 9772 1
+ 9760 17
+ 64 9915
* 9916 4475
+ 9783 112
+ 1307 9918
* 9919 4531
= 9920 1
+ 64 9758
+ 9922 9777
+ 1307 9781
+ 9924 1
+ 1307 9805
= 9925 9926
spec 9908 9758 9909
spec 9927 9777 9928
* 64 4475
* 9915 4475
+ 9930 9931
* 1307 4531
* 9918 4531
+ 9933 9934
= 9935 1
+ 9922 9931
+ 9924 9934
= 9938 9925
= 9934 1
+ 9760 9763
+ 9941 9764
+ 9783 9786
+ 9943 1
+ 9783 9819
= 9944 9945
spec 9878 9763 9879
spec 9946 9764 9947
* 9760 4475
* 17 4475
+ 9949 9950
* 9783 4531
* 112 4531
+ 9952 9953
= 9954 1
+ 9941 9950
+ 9943 9953
= 9957 9944
= 9953 1
+ 9142 9759
* 112 51
+ 9961 9782
= 9962 9835
spec 53 17 1724
refl 9960
law 9965
subst 9963 9142 17 9964 9966
* 112 304
+ 9961 882
= 9968 9969
* 127 8
+ 3656 3581
= 9971 9972
all 9973
spec 74 17 1724
spec 9974 51 9975
spec 9970 112 9976
subst 9959 9960 9764 9967 9977
refl 9956
law 9979
subst 9958 9950 9764 9978 9980
+ 1 9953
= 9954 9982
= 9952 1
* 9760 51
* 9760 112
+ 9985 9986
* 9783 51
* 9783 127
+ 9988 9989
= 9990 1
+ 9760 9986
+ 9783 9989
= 9993 9812
= 9989 1
* 9759 112
* 1 9996
* 9782 127
* 5 9998
= 9999 59
* 9782 1
* 112 3581
= 10001 10002
all 4417
spec 86 17 1724
spec 10004 112 10005
spec 10003 112 10006
refl 9997
law 10008
subst 10000 9996 9762 10007 10009
* 9783 1
* 5 10001
= 10011 10012
spec 85 9759 4403
spec 10013 112 10014
subst 9995 9997 9763 10010 10015
refl 9992
law 10017
subst 9994 9986 9763 10016 10018
+ 1 9989
= 9990 10020
spec 53 9760 1724
refl 9987
law 10023
subst 10021 9985 9760 10022 10024
subst 9991 9992 9941 10019 10025
* 9783 304
+ 9988 10011
= 10027 10028
* 9873 8
* 9873 5
* 9873 1
+ 10031 10032
= 10030 10033
all 10034
spec 74 9760 1724
spec 10035 51 10036
spec 10029 112 10037
subst 9984 9987 9941 10026 10038
refl 9951
law 10040
subst 9983 9949 9941 10039 10041
subst 9955 9956 9942 9981 10042
* 9918 1
+ 10011 882
= 10044 10045
* 9874 1
+ 10032 59
= 10047 10048
all 10049
spec 80 9760 1724
spec 10050 17 10051
spec 10046 4475 10052
subst 9940 9951 9942 10043 10053
subst 9940 9942 9777 9948 10054
refl 9937
law 10056
subst 9939 9931 9777 10055 10057
+ 1 9934
= 9935 10059
= 9933 1
* 64 51
* 64 112
+ 10062 10063
* 1307 51
* 1307 127
+ 10065 10066
= 10067 1
+ 64 10063
+ 1307 10066
= 10070 9798
* 1307 1
* 5 70
= 10072 10073
spec 85 5 4403
spec 10074 112 10075
refl 10069
law 10077
subst 10071 10063 9758 10076 10078
+ 1 10066
= 10067 10080
spec 53 64 1724
refl 10064
law 10083
subst 10081 10062 64 10082 10084
subst 10068 10069 9922 10079 10085
* 1307 304
+ 10065 10072
= 10087 10088
* 9759 8
* 9759 5
* 9759 1
+ 10091 10092
= 10090 10093
all 10094
spec 74 64 1724
spec 10095 51 10096
spec 10089 112 10097
subst 10061 10064 9922 10086 10098
refl 9932
law 10100
subst 10060 9930 9922 10099 10101
subst 9936 9937 9923 10058 10102
* 9919 1
+ 10072 10044
= 10104 10105
* 9829 1
+ 10092 59
= 10107 10108
all 10109
spec 80 64 1724
spec 10110 9915 10111
spec 10106 4475 10112
subst 9921 9932 9923 10103 10113
subst 9921 9923 9779 9929 10114
* 9916 329
* 9919 420
= 10117 10104
= 420 1
spec 9533 51 9534
= 1 4543
= 4543 1
= 9318 193
add0 112
law 10124
refl 4510
law 10126
subst 10123 4217 112 10125 10127
addS 112 0
law 10129
subst 10122 4510 329 10128 10130
refl 4506
law 10132
subst 10121 4506 329 10131 10133
subst 10119 4506 4475 10120 10134
refl 10116
law 10136
subst 10118 329 4475 10135 10137
* 1 420
= 9772 10139
= 9771 1
+ 64 9760
+ 10142 17
+ 1307 9783
+ 10144 1
+ 1307 9812
= 10145 10146
spec 9908 9760 9909
spec 10147 17 10148
= 9771 4502
= 9770 1
* 1 9822
* 5 25
+ 1307 59
= 10153 10154
spec 73 5 9192
spec 10155 9759 10156
= 9770 59
= 9754 1
= 9754 42
spec 4408 17 4409
refl 1020
law 10162
subst 10160 934 9759 10161 10163
subst 10159 9829 9822 9838 10164
refl 1023
law 10166
subst 10158 1020 9822 10165 10167
subst 10151 10152 10142 10157 10168
refl 1024
law 10170
subst 10150 1023 10142 10169 10171
subst 10141 10143 9916 10149 10172
refl 1025
law 10174
subst 10140 1024 9916 10173 10175
subst 9914 10116 9917 10138 10176
subst 9914 9917 9779 10115 10177
refl 1026
law 10179
subst 9913 1025 9779 10178 10180
subst 9775 9780 9769 9912 10181
subst 9774 1026 9769 10182 10180
+ 9763 9822
+ 9760 10184
+ 9758 10185
+ 64 10186
+ 17 10187
+ 17 9782
+ 9786 10189
+ 9783 10190
+ 9781 10191
+ 1307 10192
+ 112 10193
= 10194 1
+ 17 10186
+ 64 10196
+ 112 10192
+ 1307 10198
= 10199 9798
= 10198 1
+ 17 10185
+ 9758 10202
+ 112 10191
+ 9781 10204
= 10205 9805
= 10204 1
+ 17 10184
+ 9760 10208
+ 112 10190
+ 9783 10210
= 10211 9812
= 10210 1
+ 9763 9823
+ 112 10189
+ 9786 10215
= 10216 9819
refl 10214
law 10218
subst 10217 9823 9765 9828 10219
+ 112 9819
+ 9786 113
= 10221 10222
spec 4539 9763 4540
spec 10223 9822 10224
subst 10213 10214 9766 10220 10225
refl 10209
law 10227
subst 10212 10208 9766 10226 10228
+ 112 9812
+ 9783 113
= 10230 10231
spec 4539 9760 4540
spec 10232 10184 10233
subst 10207 10209 9767 10229 10234
refl 10203
law 10236
subst 10206 10202 9767 10235 10237
+ 112 9805
+ 9781 113
= 10239 10240
spec 4539 9758 4540
spec 10241 10185 10242
subst 10201 10203 9768 10238 10243
refl 10197
law 10245
subst 10200 10196 9768 10244 10246
+ 112 9798
+ 1307 113
= 10248 10249
spec 4539 64 4540
spec 10250 10186 10251
subst 10195 10197 9769 10247 10252
= 9756 113
= 9755 1
+ 1 798
+ 51 10256
* 10257 9822
+ 5 452
+ 51 10259
* 10260 10189
= 10261 1
+ 9758 9941
+ 64 10263
+ 9822 10264
+ 9781 9943
+ 1307 10266
+ 10189 10267
= 10268 1
+ 9763 9759
+ 9760 10270
+ 9758 10271
+ 64 10272
+ 5 10273
+ 9786 9782
+ 9783 10275
+ 9781 10276
+ 1307 10277
+ 17 10278
= 10279 1
+ 5 10272
+ 64 10281
+ 17 10277
+ 1307 10283
= 10284 9798
= 10283 1
+ 5 10271
+ 9758 10287
+ 17 10276
+ 9781 10289
= 10290 9805
= 10289 1
+ 5 10270
+ 9760 10293
+ 17 10275
+ 9783 10295
= 10296 9812
+ 17 9819
+ 9786 25
= 10298 10299
spec 9387 9763 9388
spec 10300 9759 10301
refl 10294
law 10303
subst 10297 10293 10184 10302 10304
+ 17 9812
+ 9783 25
= 10306 10307
spec 9387 9760 9388
spec 10308 10270 10309
subst 10292 10294 10185 10305 10310
refl 10288
law 10312
subst 10291 10287 10185 10311 10313
+ 17 9805
+ 9781 25
= 10315 10316
spec 9387 9758 9388
spec 10317 10271 10318
subst 10286 10288 10186 10314 10319
refl 10282
law 10321
subst 10285 10281 10186 10320 10322
+ 17 9798
+ 1307 25
= 10324 10325
spec 9387 64 9388
spec 10326 10272 10327
subst 10280 10282 10187 10323 10328
+ 9759 10264
+ 5 10330
+ 9782 10267
+ 17 10332
= 10333 25
= 10332 1
+ 9759 10263
+ 64 10336
+ 9782 10266
+ 1307 10338
= 10339 9798
= 10338 1
+ 9759 9941
+ 9758 10342
+ 9782 9943
+ 9781 10344
= 10345 9805
= 10344 1
+ 9759 9763
+ 9760 10348
+ 9782 9786
+ 9783 10350
= 10351 9812
spec 9836 9763 9837
refl 10349
law 10354
subst 10352 10348 10270 10353 10355
+ 9782 9812
+ 9783 9834
= 10357 10358
+ 8972 8
+ 8972 1
+ 5 10361
= 10360 10362
all 10363
spec 34 9759 1724
spec 10364 9760 10365
spec 10359 9763 10366
subst 10347 10349 10271 10356 10367
refl 10343
law 10369
subst 10346 10342 10271 10368 10370
+ 9782 9805
+ 9781 9834
= 10372 10373
spec 10364 9758 10365
spec 10374 9941 10375
subst 10341 10343 10272 10371 10376
refl 10337
law 10378
subst 10340 10336 10272 10377 10379
+ 9782 9798
+ 1307 9834
= 10381 10382
spec 10364 64 10365
spec 10383 10263 10384
subst 10335 10337 10273 10380 10385
refl 10331
law 10387
subst 10334 10330 10273 10386 10388
+ 10189 1
+ 17 9834
= 10390 10391
spec 9045 9759 9046
spec 10392 10264 10393
subst 10269 10331 10274 10389 10394
subst 10269 10274 10187 10329 10395
* 51 9822
* 10256 9822
+ 10397 10398
* 51 10189
* 10259 10189
+ 10400 10401
= 10402 1
+ 9822 10398
+ 10189 10401
= 10405 10390
= 10401 1
+ 9758 9763
+ 10142 10408
+ 9781 9786
+ 10144 10410
= 10411 1
+ 9760 10408
+ 64 10413
+ 9783 10410
+ 1307 10415
= 10416 9798
+ 9783 9805
+ 9781 9812
= 10418 10419
+ 9873 1
+ 5 10421
= 9876 10422
all 10423
spec 34 9760 1724
spec 10424 9758 10425
spec 10420 9763 10426
refl 10414
law 10428
subst 10417 10413 10263 10427 10429
spec 10147 10408 10148
subst 10412 10414 10264 10430 10431
* 798 9822
+ 10152 10433
* 5 10189
* 452 10189
+ 10435 10436
= 10437 1
+ 10142 10433
+ 10144 10436
= 10440 10145
= 10436 1
* 798 5
* 798 9759
+ 10443 10444
* 452 17
* 452 9782
+ 10446 10447
= 10448 1
+ 9758 10444
+ 9781 10447
= 10451 9805
= 10447 1
* 112 9759
* 1 10454
* 127 9782
* 5 10456
= 10457 59
= 10456 1
* 934 112
* 4091 127
= 10461 4407
refl 10460
law 10463
subst 10462 934 9759 10161 10464
= 1 10461
* 4091 1
* 127 882
= 10467 10468
spec 4422 17 4423
spec 10469 112 10470
subst 10466 10460 10454 10471 10464
subst 10459 10460 9996 10465 10472
subst 10459 9996 9762 10007 10473
refl 10455
law 10475
subst 10458 10454 9762 10474 10476
spec 4402 9759 4404
subst 10453 10455 9763 10477 10478
refl 10450
law 10480
subst 10452 10444 9763 10479 10481
+ 1 10447
= 10448 10483
= 10446 1
* 1 148
* 5 146
= 10487 59
spec 4408 5 4409
refl 10486
law 10490
subst 10488 148 355 10489 10491
spec 4402 5 4404
subst 10485 10486 9758 10492 10493
refl 10445
law 10495
subst 10484 10443 9758 10494 10496
subst 10449 10450 10408 10482 10497
* 452 25
+ 10446 4400
= 10499 10500
* 5768 8
* 5768 5
* 5768 1
+ 10503 10504
= 10502 10505
all 10506
spec 74 798 1724
spec 10507 5 10508
spec 10501 9759 10509
subst 10442 10445 10408 10498 10510
refl 10439
law 10512
subst 10441 10433 10408 10511 10513
+ 1 10436
= 10437 10515
refl 10434
law 10517
subst 10516 10152 10142 10157 10518
subst 10438 10439 10409 10514 10519
* 10259 1
+ 59 4400
= 10521 10522
spec 79 798 9218
spec 10523 9822 10524
subst 10407 10434 10409 10520 10525
subst 10407 10409 10264 10432 10526
refl 10404
law 10528
subst 10406 10398 10264 10527 10529
+ 1 10401
= 10402 10531
= 10400 1
* 51 9759
+ 218 10534
* 51 9782
+ 6358 10536
= 10537 1
+ 5 10534
+ 17 10536
= 10540 25
spec 56 9759 1724
refl 10539
law 10543
subst 10541 10534 9759 10542 10544
+ 1 10536
= 10537 10546
spec 56 5 1724
refl 10535
law 10549
subst 10547 218 5 10548 10550
subst 10538 10539 9822 10545 10551
* 51 25
+ 6358 55
= 10553 10554
* 51 8
+ 218 55
= 10556 10557
all 10558
spec 74 51 1724
spec 10559 5 10560
spec 10555 9759 10561
subst 10533 10535 9822 10552 10562
refl 10399
law 10564
subst 10532 10397 9822 10563 10565
subst 10403 10404 10265 10530 10566
* 10260 1
+ 55 10521
= 10568 10569
spec 9307 10256 9308
spec 10570 9822 10571
subst 10262 10399 10265 10567 10572
subst 10262 10265 10187 10396 10573
* 10257 1020
* 10260 9754
= 10576 10568
refl 10575
law 10578
subst 10577 1020 9822 10165 10579
* 1 9754
= 9755 10581
= 422 1
+ 10256 51
+ 10259 51
= 10585 1
+ 51 798
+ 1 10587
+ 5 304
+ 51 8
= 10589 10590
spec 34 1 1724
spec 33 51 10592
spec 10591 798 10593
+ 798 51
+ 1 10595
+ 452 51
+ 5 10597
= 10598 8
+ 1 452
= 5763 10600
spec 15 798 1724
spec 10601 51 10602
refl 10596
law 10604
subst 10599 10595 10587 10603 10605
+ 10259 1
+ 5 5763
= 10607 10608
spec 22 798 9087
spec 10609 51 10610
subst 10586 10596 10588 10606 10611
subst 10586 10588 10257 10594 10612
s 10256
= 1 10585
+ 10256 0
s 10616
+ 10259 0
s 10618
= 10619 193
add0 10256
law 10621
refl 10617
law 10623
subst 10620 10616 10256 10622 10624
addS 10256 0
law 10626
subst 10586 10617 10614 10625 10627
refl 10584
law 10629
subst 10615 10584 10614 10628 10630
= 422 193
= 421 1
* 4475 1
* 4531 5
= 10635 1
+ 55 882
+ 218 3656
= 10638 1
+ 1 882
+ 5 3656
= 10641 8
refl 10640
law 10643
subst 10642 882 798 4410 10644
+ 1 3656
= 10638 10646
refl 10637
law 10648
subst 10647 55 1 9689 10649
subst 10639 10640 10256 10645 10650
* 4531 1
+ 55 3581
= 10652 10653
spec 9307 112 9308
spec 10654 1 10655
subst 10636 10637 10256 10651 10656
= 421 64
refl 616
law 10659
subst 10658 329 4475 10135 10660
subst 10633 10634 10256 10657 10661
refl 1019
law 10663
subst 10632 616 10256 10662 10664
subst 10583 10614 10584 10631 10665
subst 10583 10584 10257 10613 10666
refl 1021
law 10668
subst 10582 1019 10257 10667 10669
subst 10255 10575 10258 10580 10670
subst 10255 10258 10187 10574 10671
refl 1022
law 10673
subst 10254 1021 10187 10672 10674
subst 9757 10188 9769 10253 10675
subst 9757 9769 1026 10183 10676
gen 10677
gen 10678
gen 10679
gen 10680
mp 1031 9753 10681
intro 10682
imp 1000 8488
all 10684
imp 10685 89
all 10686
imp 10687 89
imp 204 10688
all 10689
spec 10689 1 1724
spec 92 1 1724
mp 92 10691 10692
intro 10693
imp 628 8488
all 10695
imp 10696 89
all 10697
imp 10698 89
imp 292 10699
imp 10689 10700
all 10701
= 7 0
imp 10703 89
all 10704
imp 10705 89
imp 10706 1009
all 10707
imp 10708 89
all 10709
imp 10710 89
imp 97 10711
ind 10689
* 6 112
s 10714
* 10715 1
* 238 0
s 10717
= 10716 10718
imp 10719 89
all 10720
imp 10721 89
imp 10706 10722
all 10723
spec 10709 0 1724
spec 181 1 1724
imp 97 186
imp 236 10727
imp 108 2587
imp 1582 10729
all 10730
spec 125 193 1724
spec 10731 0 10732
spec 10728 1 10733
mp 10706 10734 1724
mp 97 10735 5280
mp 180 10726 10736
intro 10737
dne 10738
intro 10739
gen 10740
mp 10724 10725 10741
intro 10742
intro 10743
mp 10712 10713 10744
spec 8424 5 8425
mp 102 10746 8427
mp 292 10747 1724
mp 204 1724 10748
= 7 420
imp 10750 89
all 10751
imp 10752 89
* 7914 17
s 10754
= 8498 10755
imp 10756 89
all 10757
imp 10758 89
imp 10753 10759
all 10760
imp 10761 89
all 10762
imp 10763 89
* 961 5
= 10765 8712
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
all 10770
= 113 112
imp 10772 89
all 10773
imp 10774 89
* 1071 5
= 10776 8724
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 5382 10783
imp 8654 10784
imp 7912 10785
imp 1487 10786
imp 1799 7958
imp 308 10788
all 10789
* 1148 5
s 8750
= 10791 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 292 10799
imp 8035 10800
imp 10790 10801
imp 2248 10802
all 10803
= 59 400
imp 10805 89
all 10806
imp 10807 89
imp 562 10808
imp 308 10809
all 10810
* 1180 5
* 7168 1
s 10813
= 10812 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 292 10821
imp 956 10822
imp 10811 10823
imp 2352 10824
all 10825
all 10826
spec 977 112 1724
spec 10827 17 10828
spec 10804 17 10829
spec 10787 5 10830
mp 945 10831 1724
mp 952 10832 1724
spec 92 17 1724
mp 10775 10833 10834
mp 1201 10835 1724
= 7 531
imp 10837 89
all 10838
imp 10839 89
* 8855 17
s 10841
= 8887 10842
imp 10843 89
all 10844
imp 10845 89
imp 10840 10846
all 10847
imp 10848 89
all 10849
imp 10850 89
= 7 748
imp 10852 89
all 10853
imp 10854 89
* 8174 1
* 8205 17
s 10857
= 10856 10858
imp 10859 89
all 10860
imp 10861 89
imp 10855 10862
all 10863
imp 10864 89
all 10865
imp 10866 89
* 127 10842
+ 10868 17
* 8855 10869
s 10870
= 8887 10871
imp 10872 89
all 10873
imp 10874 89
imp 10840 10875
all 10876
* 17 8712
+ 10878 1
spec 10865 10879 1724
* 1180 1
= 10881 5
imp 10882 89
all 10883
imp 10884 89
s 8964
* 8552 10886
* 112 10886
+ 10888 5
* 7914 10889
s 10890
= 1 10871
* 8855 1
s 10893
* 127 10894
+ 10895 1
* 8855 10896
s 10897
* 8857 10894
= 10898 10899
* 8205 1
s 10901
* 5 10902
+ 10903 1
* 8205 10904
s 10905
* 8205 5
s 10907
* 10908 10902
= 10906 10909
all 10910
spec 988 7914 1724
spec 10911 112 10912
spec 10900 5 10913
refl 10891
law 10915
subst 10892 10891 10887 10914 10916
= 1 127
imp 10918 89
* 8857 10842
= 8887 10920
imp 10921 89
all 10922
imp 10923 89
* 8205 252
s 10925
= 10881 10926
imp 10927 89
all 10928
imp 10929 89
* 10926 5
= 10881 10931
imp 10932 89
all 10933
imp 10934 89
imp 10930 10935
= 8807 17
imp 10937 89
all 10938
imp 10939 89
= 8807 69
imp 10941 89
all 10942
imp 10943 89
imp 10940 10944
all 10945
* 193 395
s 10947
spec 893 10948 1724
spec 10946 8552 10949
spec 10936 10886 10950
= 10856 10926
imp 10952 89
all 10953
imp 10954 89
imp 8884 10955
spec 10956 1 1724
spec 210 1 1724
spec 209 127 10958
spec 896 1 1724
spec 895 127 10960
mp 10840 10961 1724
mp 1556 10959 10962
mp 10919 10963 1724
mp 2750 10957 10964
mp 8891 10951 10965
mp 10924 1724 10966
intro 10967
* 8205 112
s 10969
* 10926 10970
= 10856 10971
imp 10972 89
all 10973
imp 10974 89
subst 1831 1 127 1724 1870
* 748 400
s 10977
* 10978 1
= 10979 5
imp 10980 89
all 10981
imp 10982 89
* 10886 8552
= 1 10920
* 8857 1
* 1 8857
= 10986 10987
spec 66 8552 1724
spec 10988 10886 10989
refl 10887
law 10991
subst 10985 10887 10984 10990 10992
* 7138 1
= 10994 10842
imp 10995 89
all 10996
imp 10997 89
= 10979 10970
imp 10999 89
all 11000
imp 11001 89
* 10970 5
= 10979 11003
imp 11004 89
all 11005
imp 11006 89
imp 11002 11007
* 2281 511
s 11009
* 11010 1
= 11011 17
imp 11012 89
all 11013
imp 11014 89
= 11011 69
imp 11016 89
all 11017
imp 11018 89
imp 11015 11019
all 11020
spec 893 7109 1724
spec 11021 10886 11022
spec 11008 8552 11023
* 7109 17
= 11025 10886
spec 10996 17 1724
mp 11026 11027 1724
intro 11028
mp 10998 11024 11029
subst 10983 10984 10887 10993 11030
subst 10975 127 1 10976 11031
mp 10924 1724 11032
intro 11033
mp 10919 10968 11034
intro 11035
dne 11036
subst 10885 10887 10891 10917 11037
intro 11038
gen 11039
mp 10877 10880 11040
intro 11041
mp 10867 1724 11042
intro 11043
gen 11044
mp 10768 1724 11045
intro 11046
dne 11047
mp 10851 1724 11048
intro 11049
gen 11050
mp 10771 10836 11051
intro 11052
dne 11053
mp 10764 1724 11054
intro 11055
gen 11056
mp 10687 10749 11057
intro 11058
dne 11059
intro 11060
intro 11061
gen 11062
mp 10702 10745 11063
mp 10690 10694 11064
intro 11065
intro 11066
gen 11067
gen 11068
mp 1018 10683 11069
intro 11070
s 148
* 17 11072
+ 11073 5
* 112 11074
s 11075
= 11076 1
* 17 17
* 5 11078
* 1 11079
+ 5166 1307
+ 11080 11081
+ 51 11082
s 934
* 11084 11072
= 1 11085
= 11085 1
+ 51 1307
+ 51 5166
* 11088 11089
+ 51 9759
+ 51 355
* 11091 11092
= 11093 1
+ 11080 1307
+ 11089 11095
* 5 9762
+ 11097 9759
+ 11092 11098
= 11099 1
+ 5166 11095
+ 51 11101
+ 355 11098
+ 51 11103
= 11104 304
+ 11097 1
+ 355 11106
+ 355 1
+ 11097 11108
= 11107 11109
+ 6193 8
+ 6193 1
+ 5 11112
= 11111 11113
all 11114
spec 34 5166 1724
spec 11115 11080 11116
spec 11110 1307 11117
refl 11102
law 11119
subst 11105 11101 11082 11118 11120
+ 11092 1
+ 51 11108
= 11122 11123
+ 9303 1
= 11125 10590
all 11126
spec 23 51 1724
spec 11127 5166 11128
spec 11124 11095 11129
subst 11100 11102 11083 11121 11130
* 51 11089
* 1307 11089
+ 11132 11133
* 51 11092
* 9759 11092
+ 11135 11136
= 11137 1
+ 11089 11133
+ 11092 11136
= 11140 11122
= 11136 1
+ 1307 11080
+ 9759 1
+ 1 9759
= 11144 11145
spec 15 1307 1724
spec 11146 11080 11147
* 1307 5166
+ 10065 11149
* 9759 51
* 9759 355
+ 11151 11152
= 11153 1
+ 1307 11149
+ 9759 11152
= 11156 11144
= 11152 1
* 1 11078
* 5 11159
* 5 9761
* 17 11161
= 11162 1
* 64 11078
spec 10074 11078 10075
* 59 11078
* 69 9761
* 1 9761
= 11167 11168
= 70 5166
spec 66 5 1724
spec 11170 1 11171
refl 11166
law 11173
subst 11169 59 64 11172 11174
= 1 11167
* 148 1
* 112 59
= 11177 11178
all 11179
spec 86 5 1724
spec 11180 1 11181
spec 84 11078 11182
subst 11176 11166 11160 11183 11174
subst 11163 11166 11164 11175 11184
subst 11163 11164 11080 11165 11185
* 17 5166
* 5 11187
* 112 355
* 17 11189
= 11190 70
= 11189 1
* 5166 17
* 355 1
* 5 882
= 11194 11195
spec 85 17 4403
spec 11196 17 11197
* 70 17
* 148 112
= 11200 798
= 882 798
spec 66 17 1724
spec 11202 1 11203
refl 11199
law 11205
subst 11201 70 5166 11204 11206
= 1 11200
spec 10004 1 10005
spec 11179 17 11209
subst 11208 11199 11187 11210 11206
subst 11192 11199 11193 11207 11211
subst 11192 11193 11159 11198 11212
refl 11188
law 11214
subst 11191 11187 11159 11213 11215
* 17 882
= 10092 11217
spec 11180 17 11181
spec 11218 5166 11219
subst 11158 11188 11160 11216 11220
subst 11158 11160 11080 11186 11221
refl 11155
law 11223
subst 11157 11149 11080 11222 11224
+ 1 11152
= 11153 11226
spec 53 1307 1724
refl 11150
law 11229
subst 11227 10065 1307 11228 11230
subst 11154 11155 11143 11225 11231
* 9759 304
+ 11151 10092
= 11233 11234
* 9782 8
* 9782 5
+ 11237 10001
= 11236 11238
all 11239
spec 74 1307 1724
spec 11240 51 11241
spec 11235 5166 11242
subst 11142 11150 11143 11232 11243
subst 11142 11143 11095 11148 11244
refl 11139
law 11246
subst 11141 11133 11095 11245 11247
+ 1 11136
= 11137 11249
= 11135 1
* 51 51
* 51 5166
+ 11252 11253
* 51 355
+ 11252 11255
= 11256 1
+ 51 11253
+ 51 11255
= 11259 304
spec 56 5166 1724
refl 11258
law 11262
subst 11260 11253 5166 11261 11263
+ 1 11255
= 11256 11265
spec 56 51 1724
refl 11254
law 11268
subst 11266 11252 51 11267 11269
subst 11257 11258 11089 11264 11270
* 51 304
+ 11252 55
= 11272 11273
spec 10559 51 10560
spec 11274 5166 11275
subst 11251 11254 11089 11271 11276
refl 11134
law 11278
subst 11250 11132 11089 11277 11279
subst 11138 11139 11096 11248 11280
* 11091 1
+ 55 10092
= 11282 11283
spec 9307 1307 9308
spec 11284 11089 11285
subst 11094 11134 11096 11281 11286
subst 11094 11096 11083 11131 11287
* 11088 979
* 11091 11072
= 11290 11282
= 11072 1
+ 5166 51
+ 1 355
= 11108 11294
spec 15 5166 1724
spec 11295 51 11296
s 5166
+ 355 51
= 1 11299
= 11299 1
+ 5166 0
s 11302
+ 355 0
s 11304
= 11305 193
add0 5166
law 11307
refl 11303
law 11309
subst 11306 11302 5166 11308 11310
addS 5166 0
law 11312
subst 11301 11303 11298 11311 11313
refl 11293
law 11315
subst 11300 11293 11298 11314 11316
= 11072 193
refl 979
law 11319
subst 11318 70 5166 11204 11320
subst 11292 11298 11293 11317 11321
subst 11292 11293 11089 11297 11322
refl 11289
law 11324
subst 11291 979 11089 11323 11325
* 1 11072
= 11085 11327
= 11084 1
+ 1307 51
spec 11146 51 11147
s 1307
+ 9759 51
= 1 11333
= 11333 1
+ 1307 0
s 11336
+ 9759 0
s 11338
= 11339 193
add0 1307
law 11341
refl 11337
law 11343
subst 11340 11336 1307 11342 11344
addS 1307 0
law 11346
subst 11335 11337 11332 11345 11347
refl 11330
law 11349
subst 11334 11330 11332 11348 11350
= 11084 193
spec 11202 5 11203
refl 984
law 11354
subst 11352 69 1307 11353 11355
subst 11329 11332 11330 11351 11356
subst 11329 11330 11088 11331 11357
refl 985
law 11359
subst 11328 984 11088 11358 11360
subst 11087 11289 11090 11326 11361
subst 11087 11090 11083 11288 11362
subst 11086 985 11083 11363 11360
+ 11082 51
+ 355 9759
+ 11097 11366
+ 11367 51
= 11368 1
+ 51 11081
+ 11080 11370
+ 11097 304
+ 51 11106
= 11372 11373
* 17 9785
+ 11375 8
+ 11375 1
+ 5 11377
= 11376 11378
all 11379
spec 34 11080 1724
spec 11380 51 11381
spec 11374 11081 11382
+ 11081 51
+ 11080 11384
+ 11366 51
+ 11097 11386
= 11387 11106
= 11386 1
+ 5166 11088
+ 355 304
= 11391 11123
spec 11115 51 11116
spec 11392 1307 11393
+ 5166 11330
+ 355 11333
= 11396 11108
refl 11395
law 11398
subst 11397 11330 11088 11331 11399
+ 11366 1
+ 355 11144
= 11401 11402
+ 6193 5
+ 11404 1
= 11405 11111
all 11406
spec 23 5166 1724
spec 11407 1307 11408
spec 11403 51 11409
subst 11389 11395 11390 11400 11410
subst 11389 11390 11370 11394 11411
refl 11385
law 11413
subst 11388 11384 11370 11412 11414
+ 11367 1
+ 11097 11401
= 11416 11417
+ 11375 5
+ 11419 1
= 11420 11376
all 11421
spec 23 11080 1724
spec 11422 11081 11423
spec 11418 51 11424
subst 11369 11385 11371 11415 11425
subst 11369 11371 11083 11383 11426
s 11082
= 1 11368
+ 11082 0
s 11430
+ 11367 0
s 11432
= 11433 193
add0 11082
law 11435
refl 11431
law 11437
subst 11434 11430 11082 11436 11438
addS 11082 0
law 11440
subst 11369 11431 11428 11439 11441
refl 11365
law 11443
subst 11429 11365 11428 11442 11444
= 11076 193
= 11075 1
* 1 1307
+ 11448 5
+ 1 11449
* 17 11450
* 5 9759
+ 11452 17
+ 5 11453
* 112 11454
= 11455 1
* 17 11449
+ 70 11457
* 112 11453
+ 148 11459
= 11460 1
+ 5166 11457
+ 355 11459
= 11463 11108
= 11459 1
* 17 11448
+ 11466 69
* 112 11452
+ 11468 934
= 11469 1
+ 11080 69
+ 11097 934
= 11472 11106
refl 11471
law 11474
subst 11473 69 1307 11353 11475
+ 1 934
= 11469 11477
= 11468 1
* 17 1307
* 1 11480
* 5 10454
= 11482 59
= 10454 1
* 1307 17
spec 11218 17 11219
* 69 17
= 10460 798
refl 11487
law 11489
subst 11488 69 1307 11353 11490
= 1 10460
* 934 1
* 112 70
= 11493 11494
spec 10004 5 10005
spec 11495 17 11496
subst 11492 11487 11480 11497 11490
subst 11484 11487 11485 11491 11498
subst 11484 11485 11079 11486 11499
refl 11481
law 11501
subst 11483 11480 11079 11500 11502
* 5166 1307
spec 11196 1307 11197
* 70 1307
* 148 9759
= 11507 9760
refl 11506
law 11509
subst 11508 70 5166 11204 11510
= 1 11507
spec 11179 1307 11209
subst 11512 11506 11466 11513 11510
subst 11479 11506 11504 11511 11514
subst 11479 11504 11481 11505 11515
subst 11479 11481 11080 11503 11516
refl 11467
law 11518
subst 11478 11466 11080 11517 11519
subst 11470 11471 11095 11476 11520
+ 11452 1
* 112 11522
+ 11468 882
= 11523 11524
spec 9974 11448 9975
spec 11525 5 11526
subst 11465 11467 11095 11521 11527
refl 11462
law 11529
subst 11464 11457 11095 11528 11530
+ 1 11459
= 11460 11532
refl 11458
law 11534
subst 11533 70 5166 11204 11535
subst 11461 11462 11101 11531 11536
spec 9974 1 9975
spec 9155 11449 11538
subst 11456 11458 11101 11537 11539
subst 11456 11101 11082 11118 11540
= 11075 882
= 11074 1
+ 11449 1
+ 11453 5
= 11545 1
+ 11448 13
+ 11452 8
+ 5 11522
= 11548 11549
* 17 9782
+ 11551 8
+ 11551 1
+ 5 11553
= 11552 11554
all 11555
spec 34 11448 1724
spec 11556 1 11557
spec 11550 5 11558
+ 11448 8
+ 11452 18
= 11561 11522
refl 11560
law 11563
subst 11562 8 13 9345 11564
+ 11453 1
+ 11452 25
= 11566 11567
+ 11551 5
+ 11569 1
= 11570 11552
all 11571
spec 23 11448 1724
spec 11572 5 11573
spec 11568 1 11574
subst 11546 11560 11547 11565 11575
subst 11546 11547 11450 11559 11576
= 11074 13
= 11073 1
* 5 11089
* 17 11092
= 11581 1
+ 5 11448
spec 8461 11448 8462
* 5 5166
+ 9139 11585
* 17 355
+ 9142 11587
= 11588 1
+ 5 11585
+ 17 11587
= 11591 25
= 11587 1
* 64 17
spec 10074 17 10075
* 59 17
* 69 112
= 11597 798
refl 11596
law 11599
subst 11598 59 64 11172 11600
= 1 11597
spec 84 17 11182
subst 11602 11596 11585 11603 11600
subst 11593 11596 11594 11601 11604
subst 11593 11594 11448 11595 11605
refl 11590
law 11607
subst 11592 11585 11448 11606 11608
+ 1 11587
= 11588 11610
refl 11586
law 11612
subst 11611 9139 5 4184 11613
subst 11589 11590 11583 11609 11614
spec 9171 5166 9172
subst 11582 11586 11583 11615 11616
subst 11582 11583 11449 11584 11617
= 11073 70
refl 980
law 11620
subst 11619 979 11089 11323 11621
subst 11579 11580 11449 11618 11622
refl 981
law 11624
subst 11578 980 11449 11623 11625
subst 11543 11544 11450 11577 11626
refl 982
law 11628
subst 11542 981 11450 11627 11629
subst 11447 11451 11082 11541 11630
refl 983
law 11632
subst 11446 982 11082 11631 11633
subst 11077 11428 11365 11445 11634
subst 11077 11365 11083 11427 11635
subst 11077 11083 985 11364 11636
gen 11637
gen 11638
gen 11639
mp 989 11071 11640
intro 11641
* 6459 5
* 7109 1
s 11644
= 11643 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
= 58 252
imp 11653 89
all 11654
spec 7911 193 1724
spec 483 1 1724
mp 483 11656 11657
= 113 127
imp 11659 89
all 11660
imp 11661 89
imp 1117 186
imp 7758 11663
spec 10731 17 10732
spec 11664 112 11665
+ 193 5
= 11667 17
spec 998 5 1724
+ 6 17
= 11670 1
+ 51 13
+ 168 5
= 1 11673
= 11673 1
+ 4473 5
= 11676 1
+ 51 18
= 11678 304
refl 10590
law 11680
subst 11679 8 13 9345 11681
+ 4473 1
+ 51 25
= 11683 11684
spec 11127 5 11128
spec 11685 1 11686
subst 11677 10590 11672 11682 11687
= 11673 13
+ 5 51
spec 8461 51 8462
= 1 4501
= 4501 1
+ 5 0
s 11694
= 4509 193
add0 5
law 11697
refl 11695
law 11699
subst 11696 11694 5 11698 11700
addS 5 0
law 11702
subst 11693 11695 6 11701 11703
refl 11690
law 11705
subst 11692 11690 6 11704 11706
subst 1792 11690 9303 11691 11707
refl 7
law 11709
subst 11689 6 9303 11708 11710
subst 11675 11125 11672 11688 11711
subst 11674 7 11672 11712 11710
+ 304 5
spec 11127 1 11128
spec 11126 5 11715
= 11670 42
= 6 1
+ 1 51
spec 15 1 1724
spec 14 51 11720
= 1 11690
= 11690 1
+ 1 0
s 11724
= 11695 193
add0 1
law 11727
refl 11725
law 11729
subst 11726 11724 1 11728 11730
addS 1 0
law 11732
subst 11723 11725 193 11731 11733
refl 11719
law 11735
subst 11722 11719 193 11734 11736
subst 11718 11719 304 11721 11737
refl 11667
law 11739
subst 11717 193 304 11738 11740
subst 11671 11714 11672 11716 11741
subst 11671 11672 7 11713 11742
subst 11671 7 17 1724 11743
mp 11668 11669 11744
intro 11745
mp 1000 11666 11746
mp 11662 11747 1724
mp 5382 11658 11748
* 8056 5
s 10994
= 11750 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
* 6459 1
* 6458 6458
* 6458 11760
s 11761
= 11759 11762
imp 11763 89
all 11764
= 304 6458
imp 11766 89
all 11767
imp 11768 89
spec 932 957 1724
= 304 421
imp 11771 89
all 11772
imp 11773 89
imp 308 11774
imp 8658 11775
spec 816 168 1724
spec 11776 252 11777
mp 5629 11778 8689
mp 2248 11779 1724
mp 11769 11770 11780
* 531 400
s 11782
* 11783 5
s 10979
= 11784 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
* 420 17
* 420 8055
* 11793 11794
+ 11795 5
* 8056 11796
= 11797 11751
imp 11798 89
all 11799
imp 11800 89
* 329 6458
* 3723 11802
+ 11803 1
spec 11790 11804 1724
* 6459 11804
* 7109 11803
s 11807
= 11806 11808
spec 11799 11803 1724
= 11797 1
* 6459 11803
+ 11812 11759
* 8056 11795
+ 11814 11750
= 11815 1
+ 11812 11762
* 8055 8055
* 8055 11818
s 11819
+ 11814 11820
= 11821 1
* 1070 11803
s 11823
+ 11812 11824
* 7022 11795
s 11826
+ 11814 11827
= 11828 1
+ 6459 1070
* 11830 11803
s 11831
+ 8056 7022
* 11833 11795
s 11834
* 1 11795
s 11836
= 11835 11837
= 1 7138
= 7138 1
+ 329 168
* 11841 395
s 11842
+ 420 329
* 11844 309
s 11845
= 11846 1
+ 6458 1070
s 11848
= 1 11833
+ 8056 1
+ 8055 1
s 11852
= 11851 11853
spec 11 6458 1724
spec 11854 1070 11855
refl 11830
law 11857
subst 11850 11830 11849 11856 11858
= 11846 193
* 11844 1
+ 600 616
= 11861 11862
+ 531 5
* 11864 1
* 531 1
+ 11866 59
= 11865 11867
all 11868
spec 80 329 1724
spec 11869 168 11870
spec 11863 395 11871
refl 11843
law 11873
subst 11860 11842 11848 11872 11874
subst 11847 11849 11830 11859 11875
s 4293
= 7138 11877
+ 329 17
s 11879
= 1 11844
addS 329 17
law 11882
refl 11841
law 11884
subst 11881 11841 11880 11883 11885
= 531 193
+ 420 112
= 1 11888
refl 11879
law 11890
subst 11889 11879 127 1724 11891
refl 420
law 11893
subst 11887 127 11879 11892 11894
subst 9314 11880 11841 11886 11895
refl 7109
law 11897
subst 11878 420 11841 11896 11898
subst 11840 11843 11830 11876 11899
subst 11839 7109 11830 11900 11898
refl 11832
law 11902
subst 11838 11830 7109 11901 11903
+ 11812 11823
s 11905
+ 11814 11826
s 11907
= 11908 193
= 1 11834
* 11833 1
* 8056 1
* 7022 1
+ 11912 11913
= 11911 11914
+ 11783 5
* 11916 1
* 11783 1
+ 11918 59
= 11917 11919
all 11920
spec 80 6459 1724
spec 11921 1070 11922
spec 11915 11803 11923
refl 11831
law 11925
subst 11910 11831 11905 11924 11926
refl 11906
law 11928
subst 11909 11905 11831 11927 11929
addS 11812 11823
law 11931
subst 11829 11906 11832 11930 11932
subst 11829 11832 11808 11904 11933
+ 11814 193
= 11821 11935
= 1 11826
= 11826 1
* 168 3723
* 395 11802
* 11939 11940
* 309 11794
* 1 11942
= 11943 11819
* 329 11793
= 1 11945
= 11945 1
* 168 5
* 329 11948
* 329 17
* 420 11950
= 11951 600
refl 11949
law 11953
subst 11952 11948 395 1724 11954
+ 11452 355
+ 1307 11956
+ 5 11957
= 1 11951
= 11951 1
+ 5 1307
* 4475 11961
* 4531 9764
= 11963 1
+ 11961 11956
+ 9764 1
+ 17 11144
= 11966 11967
spec 9045 1307 9046
spec 11968 11956 11969
* 51 11961
* 112 11961
+ 11971 11972
* 51 9764
* 127 9764
+ 11974 11975
= 11976 1
+ 11961 11972
+ 9764 11975
= 11979 11966
= 11975 1
+ 355 11452
+ 1 6193
= 11112 11983
spec 15 355 1724
spec 11984 11452 11985
* 112 1307
+ 148 11987
* 127 9759
+ 146 11989
= 11990 1
+ 355 11987
+ 6193 11989
= 11993 11112
= 11989 1
* 5 934
* 17 4091
= 11997 70
refl 11996
law 11999
subst 11998 934 9759 10161 12000
* 355 17
* 6193 1
* 17 3581
= 12003 12004
spec 11180 112 11181
spec 12005 17 12006
* 148 17
* 146 112
= 12009 798
refl 12008
law 12011
subst 12010 148 355 10489 12012
= 1 12009
* 146 1
* 127 70
= 12015 12016
spec 4422 5 4423
spec 12017 17 12018
subst 12014 12008 11987 12019 12012
subst 11995 12008 12002 12013 12020
subst 11995 12002 11996 12007 12021
subst 11995 11996 11452 12001 12022
refl 11992
law 12024
subst 11994 11987 11452 12023 12025
+ 1 11989
= 11990 12027
refl 11988
law 12029
subst 12028 148 355 10489 12030
subst 11991 11992 11982 12026 12031
* 127 25
+ 146 3581
= 12033 12034
* 252 8
+ 4418 3586
= 12036 12037
all 12038
spec 74 112 1724
spec 12039 5 12040
spec 12035 1307 12041
subst 11981 11988 11982 12032 12042
subst 11981 11982 11956 11986 12043
refl 11978
law 12045
subst 11980 11972 11956 12044 12046
+ 1 11975
= 11976 12048
= 11974 1
* 51 1307
+ 218 12051
+ 6358 10534
= 12053 1
+ 5 12051
+ 17 10534
= 12056 25
spec 56 1307 1724
refl 12055
law 12059
subst 12057 12051 1307 12058 12060
+ 1 10534
= 12053 12062
refl 12052
law 12064
subst 12063 218 5 10548 12065
subst 12054 12055 11961 12061 12066
spec 10555 1307 10561
subst 12050 12052 11961 12067 12068
refl 11973
law 12070
subst 12049 11971 11961 12069 12071
subst 11977 11978 11965 12047 12072
spec 10654 11961 10655
subst 11964 11973 11965 12073 12074
subst 11964 11965 11958 11970 12075
* 4475 11948
* 4531 11950
= 12078 10652
= 11950 1
* 4473 5
* 4475 17
= 12082 1
+ 218 69
+ 6358 934
= 12085 1
+ 5 69
+ 17 934
= 12088 25
refl 12087
law 12090
subst 12089 69 1307 11353 12091
= 12085 11477
refl 12084
law 12094
subst 12093 218 5 10548 12095
subst 12086 12087 11961 12092 12096
= 10634 10637
spec 9307 17 9308
spec 12098 5 12099
subst 12083 12084 11961 12097 12100
= 11950 5166
refl 11948
law 12103
subst 12102 168 4473 4521 12104
subst 12080 12081 11961 12101 12105
refl 12077
law 12107
subst 12079 11948 11961 12106 12108
* 1 11950
= 11951 12110
subst 12111 329 4475 10135 11954
subst 11960 12077 11962 12109 12112
subst 11960 11962 11958 12076 12113
subst 11959 11949 11958 12114 11954
+ 5 355
* 4473 12116
+ 17 6193
* 4475 12118
= 12119 1
+ 1307 11452
+ 12116 12121
+ 9759 11551
+ 12118 12123
= 12124 1
+ 355 12121
+ 5 12126
+ 6193 12123
+ 17 12128
= 12129 25
= 12128 1
+ 1307 11982
+ 6193 11551
+ 9759 12133
= 12134 11144
refl 12132
law 12136
subst 12135 11982 11956 11986 12137
+ 6193 11144
+ 9759 11112
= 12139 12140
+ 1219 8
+ 1219 1
+ 5 12143
= 12142 12144
all 12145
spec 34 355 1724
spec 12146 1307 12147
spec 12141 11452 12148
subst 12131 12132 11957 12138 12149
refl 12127
law 12151
subst 12130 12126 11957 12150 12152
+ 12118 1
+ 17 11112
= 12154 12155
spec 9045 355 9046
spec 12156 12121 12157
subst 12125 12127 11958 12153 12158
* 51 12116
* 17 12116
+ 12160 12161
* 51 12118
* 112 12118
+ 12163 12164
= 12165 1
+ 12116 12161
+ 12118 12164
= 12168 12154
= 12164 1
+ 69 11587
* 112 6193
+ 934 12172
= 12173 1
+ 1307 11587
+ 9759 12172
= 12176 11144
= 12172 1
* 1307 112
spec 11218 112 11219
* 934 127
= 12181 4407
refl 11597
law 12183
subst 12182 69 1307 11353 12184
= 1 12181
spec 11495 112 11496
subst 12186 11597 11587 12187 12184
subst 12178 11597 12179 12185 12188
subst 12178 12179 11452 12180 12189
refl 12175
law 12191
subst 12177 11587 11452 12190 12192
+ 1 12172
= 12173 12194
refl 12171
law 12196
subst 12195 69 1307 11353 12197
subst 12174 12175 12121 12193 12198
* 112 25
+ 934 882
= 12200 12201
spec 9974 5 9975
spec 12202 355 12203
subst 12170 12171 12121 12199 12204
refl 12167
law 12206
subst 12169 12161 12121 12205 12207
+ 1 12164
= 12165 12209
= 12163 1
+ 218 11255
* 51 6193
+ 6358 12213
= 12214 1
+ 5 11255
+ 17 12213
= 12217 25
spec 56 355 1724
refl 12216
law 12220
subst 12218 11255 355 12219 12221
+ 1 12213
= 12214 12223
refl 12212
law 12225
subst 12224 218 5 10548 12226
subst 12215 12216 12116 12222 12227
spec 10555 355 10561
subst 12211 12212 12116 12228 12229
refl 12162
law 12231
subst 12210 12160 12116 12230 12232
subst 12166 12167 12122 12208 12233
spec 12098 12116 12099
subst 12120 12162 12122 12234 12235
subst 12120 12122 11958 12159 12236
* 4473 3723
* 4475 11793
= 12239 10634
= 11793 1
* 4475 5
* 4531 17
= 12243 1
+ 218 148
+ 6358 146
= 12246 1
+ 5 148
+ 17 146
= 12249 25
refl 12248
law 12251
subst 12250 148 355 10489 12252
+ 1 146
= 12246 12254
refl 12245
law 12256
subst 12255 218 5 10548 12257
subst 12247 12248 12116 12253 12258
spec 10654 5 10655
subst 12244 12245 12116 12259 12260
= 11793 5166
refl 3723
law 12263
subst 12262 329 4475 10135 12264
subst 12241 12242 12116 12261 12265
refl 12238
law 12267
subst 12240 3723 12116 12266 12268
* 1 11793
= 11945 12270
refl 11939
law 12272
subst 12271 168 4473 4521 12273
subst 11947 12238 12117 12269 12274
subst 11947 12117 11958 12237 12275
subst 11947 11958 11949 12115 12276
subst 11947 11949 6458 11955 12277
subst 11946 11939 6458 12278 12273
* 8055 1
= 12280 11819
= 1 11942
= 11942 1
* 395 329
* 12284 6458
* 309 420
* 12286 8055
* 1 8055
= 12287 12288
* 309 1
= 12290 4293
spec 66 395 1724
spec 12291 329 12292
refl 12285
law 12294
subst 12289 12284 6458 12293 12295
= 1 12287
* 12286 1
* 309 600
= 12298 12299
* 400 5
* 12301 1
* 400 59
= 12302 12303
all 12304
spec 86 395 1724
spec 12305 329 12306
spec 12300 6458 12307
subst 12297 12285 11940 12308 12295
subst 12283 12285 11760 12296 12309
refl 11940
law 12311
subst 12282 11940 11760 12310 12312
refl 11761
law 12314
subst 12281 11760 11940 12313 12315
subst 11944 6458 11939 12279 12316
* 11793 1
* 7022 12318
* 11945 12290
= 12319 12320
* 7068 59
* 400 1
* 421 12323
= 12322 12324
all 12325
* 531 17
* 12327 59
* 532 70
= 12328 12329
all 12330
all 12331
spec 940 168 1724
spec 12332 395 12333
spec 12326 3723 12334
spec 12321 11802 12335
subst 11938 11941 11761 12317 12336
refl 11823
law 12338
subst 11937 11823 11761 12337 12339
refl 11817
law 12341
subst 11936 11761 11823 12340 12342
subst 11822 11825 11808 11934 12343
+ 11814 1
= 11815 12345
refl 11813
law 12347
subst 12346 11759 11762 1724 12348
subst 11816 11817 11808 12344 12349
+ 11795 1
* 8056 12351
+ 11814 11912
= 12352 12353
* 11783 8
+ 11784 11918
= 12355 12356
all 12357
spec 74 6459 1724
spec 12358 11803 12359
spec 12354 1 12360
subst 11811 11813 11808 12350 12361
mp 11809 11810 12362
intro 12363
mp 11801 11805 12364
intro 12365
mp 11792 1724 12366
intro 12367
gen 12368
mp 11765 11781 12369
intro 12370
dne 12371
mp 11758 1724 12372
intro 12373
gen 12374
mp 11655 11749 12375
intro 12376
dne 12377
mp 11652 1724 12378
intro 12379
gen 12380
mp 291 1724 12381
intro 12382
dne 12383
intro 12384
intro 12385
intro 12386
intro 12387
gen 12388
gen 12389
gen 12390
gen 12391
mp 978 11642 12392
intro 12393
* 4091 69
= 12395 1
* 112 83
* 112 69
* 127 12398
= 12399 1
* 112 10073
* 146 148
= 1 12402
spec 12017 70 12018
refl 936
law 12405
subst 12403 936 12401 12404 12406
= 12399 3581
= 12398 1
* 17 148
= 1 12410
= 12410 1
= 12410 70
refl 10073
law 12414
subst 12413 70 5166 11204 12415
subst 12412 11585 11448 11606 12416
subst 12411 10073 11448 12417 12415
* 17 64
= 11987 1
* 1 69
= 11996 59
refl 12421
law 12423
subst 12422 69 1307 11353 12424
* 5166 5
spec 11196 5 11197
* 70 5
= 12008 5166
refl 12428
law 12430
subst 12429 70 5166 11204 12431
= 1 12008
spec 11179 5 11209
subst 12433 12428 12419 12434 12431
subst 12420 12428 12426 12432 12435
subst 12420 12426 12421 12427 12436
subst 12420 12421 11448 12425 12437
= 12398 882
refl 83
law 12440
subst 12439 59 64 11172 12441
subst 12409 12419 11448 12438 12442
subst 12409 11448 10073 12418 12443
refl 12397
law 12445
subst 12408 83 10073 12444 12446
subst 12400 12401 936 12407 12447
spec 10469 59 10470
subst 12396 12397 936 12448 12449
gen 12450
gen 12451
gen 12452
gen 12453
mp 941 12394 12454
intro 12455
spec 923 1 1724
mp 308 12457 1724
* 168 1
* 17 11078
s 12460
= 12459 12461
imp 12462 89
all 12463
imp 12464 89
s 59
* 6 12466
= 12467 927
spec 12463 12466 1724
s 64
* 193 12470
* 1 1
* 1 12472
s 12473
= 12471 12474
* 6 5
s 12476
* 5491 12477
= 12478 1
+ 12472 12473
+ 12472 12480
+ 12472 12481
+ 1 12482
+ 1 12483
+ 1 12484
+ 51 12485
+ 51 12486
* 193 193
* 193 12488
s 12489
* 6 6
* 6 12491
s 12492
= 1 12493
= 12493 1
+ 12486 51
+ 925 926
+ 925 12497
+ 925 12498
+ 5 12499
+ 5 12500
+ 5 12501
+ 51 12502
+ 12503 51
= 12504 1
+ 12485 51
+ 51 12506
+ 12502 51
+ 51 12508
= 12509 304
= 12508 1
+ 51 12484
+ 1 12512
spec 10591 12484 10593
+ 12484 51
+ 1 12515
+ 12501 51
+ 5 12517
= 12518 8
= 12517 1
+ 51 12483
+ 1 12521
spec 10591 12483 10593
+ 12483 51
+ 1 12524
+ 12500 51
+ 5 12526
= 12527 8
= 12526 1
+ 51 12482
+ 1 12530
spec 10591 12482 10593
+ 12482 51
+ 1 12533
+ 12499 51
+ 5 12535
= 12536 8
= 12535 1
+ 51 12481
+ 12472 12539
+ 925 304
+ 925 1
+ 51 12542
= 12541 12543
+ 11078 8
+ 11078 1
+ 5 12546
= 12545 12547
all 12548
spec 34 12472 1724
spec 12549 51 12550
spec 12544 12481 12551
+ 12481 51
+ 12472 12553
+ 12498 51
+ 925 12555
= 12556 12542
= 12555 1
+ 51 12480
+ 12472 12559
spec 12544 12480 12551
+ 12480 51
+ 12472 12562
+ 12497 51
+ 925 12564
= 12565 12542
= 12564 1
+ 51 12473
+ 12472 12568
spec 12544 12473 12551
+ 12473 51
+ 12472 12571
+ 926 51
+ 925 12573
= 12574 12542
+ 926 1
+ 1 926
= 12576 12577
spec 15 12473 1724
spec 12578 51 12579
refl 12572
law 12581
subst 12575 12571 12568 12580 12582
+ 12497 1
+ 925 12576
= 12584 12585
+ 11078 5
+ 12587 1
= 12588 12545
all 12589
spec 23 12472 1724
spec 12590 12473 12591
spec 12586 51 12592
subst 12567 12572 12569 12583 12593
subst 12567 12569 12559 12570 12594
refl 12563
law 12596
subst 12566 12562 12559 12595 12597
+ 12498 1
+ 925 12584
= 12599 12600
spec 12590 12480 12591
spec 12601 51 12602
subst 12558 12563 12560 12598 12603
subst 12558 12560 12539 12561 12604
refl 12554
law 12606
subst 12557 12553 12539 12605 12607
+ 12499 1
+ 925 12599
= 12609 12610
spec 12590 12481 12591
spec 12611 51 12612
subst 12538 12554 12540 12608 12613
subst 12538 12540 12530 12552 12614
refl 12534
law 12616
subst 12537 12533 12530 12615 12617
+ 12500 1
+ 5 12609
= 12619 12620
spec 22 12482 9087
spec 12621 51 12622
subst 12529 12534 12531 12618 12623
subst 12529 12531 12521 12532 12624
refl 12525
law 12626
subst 12528 12524 12521 12625 12627
+ 12501 1
+ 5 12619
= 12629 12630
spec 22 12483 9087
spec 12631 51 12632
subst 12520 12525 12522 12628 12633
subst 12520 12522 12512 12523 12634
refl 12516
law 12636
subst 12519 12515 12512 12635 12637
+ 12502 1
+ 5 12629
= 12639 12640
spec 22 12484 9087
spec 12641 51 12642
subst 12511 12516 12513 12638 12643
subst 12511 12513 12486 12514 12644
refl 12507
law 12646
subst 12510 12506 12486 12645 12647
+ 12503 1
+ 51 12639
= 12649 12650
spec 11127 12485 11128
spec 12651 51 12652
subst 12505 12507 12487 12648 12653
s 12486
= 1 12504
+ 12486 0
s 12657
+ 12503 0
s 12659
= 12660 193
add0 12486
law 12662
refl 12658
law 12664
subst 12661 12657 12486 12663 12665
addS 12486 0
law 12667
subst 12505 12658 12655 12666 12668
refl 12496
law 12670
subst 12656 12496 12655 12669 12671
= 12493 193
= 12492 1
+ 1 12472
+ 1 12675
+ 51 12676
* 304 12677
+ 5 925
+ 5 12679
+ 51 12680
* 9303 12681
= 12682 1
+ 1 12481
+ 12677 12684
+ 5 12498
+ 12681 12686
= 12687 1
+ 12676 12684
+ 51 12689
+ 12680 12686
+ 51 12691
= 12692 304
= 12691 1
+ 12675 12684
+ 1 12695
+ 12679 12686
+ 5 12697
= 12698 8
= 12697 1
+ 12472 12684
+ 1 12701
+ 925 12686
+ 5 12703
= 12704 8
+ 925 8
+ 5 12542
= 12706 12707
spec 12549 1 12550
spec 12708 12481 12709
refl 12702
law 12711
subst 12705 12701 12483 12710 12712
+ 12679 1
= 12714 12707
spec 22 12472 9087
spec 12715 12684 12716
subst 12700 12702 12484 12713 12717
refl 12696
law 12719
subst 12699 12695 12484 12718 12720
+ 12680 1
+ 5 12714
= 12722 12723
spec 22 12675 9087
spec 12724 12684 12725
subst 12694 12696 12485 12721 12726
refl 12690
law 12728
subst 12693 12689 12485 12727 12729
+ 12681 1
+ 51 12722
= 12731 12732
spec 11127 12676 11128
spec 12733 12684 12734
subst 12688 12690 12486 12730 12735
* 51 12677
* 1 12677
+ 12737 12738
* 51 12681
* 5 12681
+ 12740 12741
= 12742 1
+ 12677 12738
+ 12681 12741
= 12745 12731
= 12741 1
* 1 12676
+ 52 12748
* 5 12680
+ 9139 12750
= 12751 1
+ 1 12748
+ 5 12750
= 12754 8
= 12750 1
* 1 12675
+ 12472 12757
* 5 12679
+ 925 12759
= 12760 12542
* 5 8
+ 925 59
= 12762 12763
spec 73 1 9192
spec 12764 12472 12765
refl 12758
law 12767
subst 12761 12757 12480 12766 12768
spec 12764 12675 12765
subst 12756 12758 12481 12769 12770
refl 12753
law 12772
subst 12755 12748 12481 12771 12773
+ 1 12750
= 12751 12775
refl 12749
law 12777
subst 12776 52 1 9200 12778
subst 12752 12753 12684 12774 12779
spec 9207 12676 9208
subst 12747 12749 12684 12780 12781
refl 12744
law 12783
subst 12746 12738 12684 12782 12784
+ 1 12741
= 12742 12786
= 12740 1
* 51 12676
+ 11252 12789
* 51 12680
+ 11252 12791
= 12792 1
+ 51 12789
+ 51 12791
= 12795 304
= 12791 1
* 51 12675
+ 55 12798
* 51 12679
+ 218 12800
= 12801 1
+ 1 12798
+ 5 12800
= 12804 8
= 12800 1
* 51 12472
+ 55 12807
* 51 925
+ 218 12809
= 12810 1
+ 1 12807
+ 5 12809
= 12813 8
spec 56 12472 1724
refl 12812
law 12816
subst 12814 12807 12472 12815 12817
+ 1 12809
= 12810 12819
refl 12808
law 12821
subst 12820 55 1 9689 12822
subst 12811 12812 12675 12818 12823
spec 10559 1 10560
spec 10558 12472 12825
subst 12806 12808 12675 12824 12826
refl 12803
law 12828
subst 12805 12798 12675 12827 12829
+ 1 12800
= 12801 12831
refl 12799
law 12833
subst 12832 55 1 9689 12834
subst 12802 12803 12676 12830 12835
spec 10558 12675 12825
subst 12797 12799 12676 12836 12837
refl 12794
law 12839
subst 12796 12789 12676 12838 12840
+ 1 12791
= 12792 12842
refl 12790
law 12844
subst 12843 11252 51 11267 12845
subst 12793 12794 12677 12841 12846
spec 11274 12676 11275
subst 12788 12790 12677 12847 12848
refl 12739
law 12850
subst 12787 12737 12677 12849 12851
subst 12743 12744 12685 12785 12852
spec 9307 1 9308
spec 9306 12677 12854
subst 12683 12739 12685 12853 12855
subst 12683 12685 12486 12736 12856
* 304 12488
* 9303 12491
= 12859 9304
= 12491 1
* 304 304
* 9303 9303
= 12863 1
+ 304 12675
spec 11126 12675 11715
* 1 304
+ 11272 12867
* 51 9303
* 5 9303
+ 12869 12870
= 12871 1
+ 304 12867
+ 9303 12870
= 12874 11125
= 12870 1
+ 52 12472
+ 9139 925
+ 1 925
= 12878 12879
refl 12877
law 12881
subst 12880 52 1 9200 12882
spec 9207 1 9208
subst 12876 12877 12675 12883 12884
refl 12873
law 12886
subst 12875 12867 12675 12885 12887
+ 1 12870
= 12871 12889
= 12869 1
+ 11252 218
= 12892 1
+ 51 55
+ 51 218
= 12895 304
refl 12894
law 12897
subst 12896 55 1 9689 12898
+ 1 218
= 12892 12900
refl 11273
law 12902
subst 12901 11252 51 11267 12903
subst 12893 12894 304 12899 12904
spec 11274 1 11275
subst 12891 11273 304 12905 12906
refl 12868
law 12908
subst 12890 11272 304 12907 12909
subst 12872 12873 12865 12888 12910
spec 9306 304 12854
subst 12864 12868 12865 12911 12912
subst 12864 12865 12677 12866 12913
* 304 193
* 9303 6
= 12916 9304
refl 12915
law 12918
subst 12917 193 304 11738 12919
* 1 6
= 12491 12921
refl 12488
law 12923
subst 12922 193 304 11738 12924
subst 12861 12915 12862 12920 12925
subst 12861 12862 12677 12914 12926
refl 12858
law 12928
subst 12860 12488 12677 12927 12929
* 1 12491
= 12492 12931
refl 12489
law 12933
subst 12932 193 304 11738 12934
subst 12674 12858 12678 12930 12935
subst 12674 12678 12486 12857 12936
refl 12490
law 12938
subst 12673 12489 12486 12937 12939
subst 12495 12655 12496 12672 12940
subst 12495 12496 12487 12654 12941
subst 12494 12490 12487 12942 12939
+ 51 304
+ 51 12675
* 12944 12945
+ 51 9303
+ 51 12679
* 12947 12948
= 12949 1
+ 1 12684
+ 51 12951
+ 12945 12952
+ 5 12686
+ 51 12954
+ 12948 12955
= 12956 1
+ 12675 12952
+ 51 12958
+ 12679 12955
+ 51 12960
= 12961 304
= 12960 1
+ 12472 12952
+ 1 12964
+ 925 12955
+ 5 12966
= 12967 8
= 12966 1
+ 12472 12951
+ 51 12970
+ 925 12954
+ 51 12972
= 12973 304
= 12972 1
spec 12708 12684 12709
subst 12975 12702 12484 12713 12976
refl 12971
law 12978
subst 12974 12970 12484 12977 12979
spec 12544 12951 12551
subst 12969 12971 12512 12980 12981
refl 12965
law 12983
subst 12968 12964 12512 12982 12984
spec 12715 12952 12716
subst 12963 12965 12513 12985 12986
subst 12963 12513 12486 12514 12987
refl 12959
law 12989
subst 12962 12958 12486 12988 12990
+ 12948 1
+ 51 12714
= 12992 12993
spec 11127 12675 11128
spec 12994 12952 12995
subst 12957 12959 12487 12991 12996
* 51 12945
* 304 12945
+ 12998 12999
* 51 12948
* 9303 12948
+ 13001 13002
= 13003 1
+ 12945 12999
+ 12948 13002
= 13006 12992
= 13002 1
+ 1 12480
+ 12945 13009
+ 5 12497
+ 12948 13011
= 13012 1
+ 12675 13009
+ 51 13014
+ 12679 13011
+ 51 13016
= 13017 304
= 13016 1
+ 12472 13009
+ 1 13020
+ 925 13011
+ 5 13022
= 13023 8
spec 12708 12480 12709
refl 13021
law 13026
subst 13024 13020 12684 13025 13027
spec 12715 13009 12716
subst 13019 13021 12951 13028 13029
refl 13015
law 13031
subst 13018 13014 12951 13030 13032
spec 12994 13009 12995
subst 13013 13015 12952 13033 13034
* 1 12945
+ 12998 13036
* 5 12948
+ 13001 13038
= 13039 1
+ 12945 13036
+ 12948 13038
= 13042 12992
= 13038 1
+ 52 12757
+ 9139 12759
= 13046 1
+ 1 12757
+ 5 12759
= 13049 8
refl 13048
law 13051
subst 13050 12757 12480 12766 13052
+ 1 12759
= 13046 13054
refl 13045
law 13056
subst 13055 52 1 9200 13057
subst 13047 13048 13009 13053 13058
spec 9207 12675 9208
subst 13044 13045 13009 13059 13060
refl 13041
law 13062
subst 13043 13036 13009 13061 13063
+ 1 13038
= 13039 13065
= 13001 1
+ 11252 12798
+ 11252 12800
= 13069 1
+ 51 12798
+ 51 12800
= 13072 304
refl 13071
law 13074
subst 13073 12798 12675 12827 13075
= 13069 12831
refl 13068
law 13078
subst 13077 11252 51 11267 13079
subst 13070 13071 12945 13076 13080
spec 11274 12675 11275
subst 13067 13068 12945 13081 13082
refl 13037
law 13084
subst 13066 12998 12945 13083 13085
subst 13040 13041 13010 13064 13086
spec 9306 12945 12854
subst 13008 13037 13010 13087 13088
subst 13008 13010 12952 13035 13089
refl 13005
law 13091
subst 13007 12999 12952 13090 13092
+ 1 13002
= 13003 13094
refl 13000
law 13096
subst 13095 12998 12945 13083 13097
subst 13004 13005 12953 13093 13098
* 12947 1
+ 55 9304
= 13100 13101
spec 9307 304 9308
spec 13102 12945 13103
subst 12950 13000 12953 13099 13104
subst 12950 12953 12487 12997 13105
* 193 1
s 13107
* 12944 13108
* 12947 12477
= 13110 13100
= 12477 1
+ 12675 51
+ 12679 51
= 13114 1
+ 51 12472
+ 1 13116
spec 10591 12472 10593
+ 12472 51
+ 1 13119
+ 925 51
+ 5 13121
= 13122 8
= 12542 12879
spec 15 12472 1724
spec 13124 51 13125
refl 13120
law 13127
subst 13123 13119 13116 13126 13128
spec 12715 51 12716
subst 13115 13120 13117 13129 13130
subst 13115 13117 12945 13118 13131
s 12675
= 1 13114
+ 12675 0
s 13135
+ 12679 0
s 13137
= 13138 193
add0 12675
law 13140
refl 13136
law 13142
subst 13139 13135 12675 13141 13143
addS 12675 0
law 13145
subst 13115 13136 13133 13144 13146
refl 13113
law 13148
subst 13134 13113 13133 13147 13149
= 12477 193
= 12476 1
* 304 1
* 9303 5
= 13154 1
+ 55 12472
+ 218 925
= 13157 12879
refl 13156
law 13159
subst 13158 55 1 9689 13160
spec 9306 1 12854
subst 13155 13156 12675 13161 13162
= 12476 64
refl 13107
law 13165
subst 13164 193 304 11738 13166
subst 13152 13153 12675 13163 13167
refl 13108
law 13169
subst 13151 13107 12675 13168 13170
subst 13112 13133 13113 13150 13171
subst 13112 13113 12945 13132 13172
refl 13109
law 13174
subst 13111 13108 12945 13173 13175
* 1 12477
= 12478 13177
s 193
= 5491 1
+ 304 51
+ 9303 51
= 13182 1
+ 51 11719
+ 51 11690
= 13185 304
refl 13184
law 13187
subst 13186 11719 304 11721 13188
spec 11126 51 11715
subst 13183 13184 12944 13189 13190
s 304
= 1 13182
+ 304 0
s 13194
+ 9303 0
s 13196
= 13197 193
add0 304
law 13199
refl 13195
law 13201
subst 13198 13194 304 13200 13202
addS 304 0
law 13204
subst 13183 13195 13192 13203 13205
refl 13181
law 13207
subst 13193 13181 13192 13206 13208
= 5491 193
refl 13179
law 13211
subst 13210 193 304 11738 13212
subst 13180 13192 13181 13209 13213
subst 13180 13181 12944 13191 13214
* 13179 13108
refl 13216
law 13217
subst 13178 13179 12944 13215 13218
subst 12479 13109 12946 13176 13219
subst 12479 12946 12487 13106 13220
subst 12479 12487 12490 12943 13221
subst 12475 193 5 5351 13222
mp 12468 12469 13223
intro 13224
mp 12465 1724 13225
intro 13226
gen 13227
mp 196 12458 13228
intro 13229
dne 13230
intro 13231
gen 13232
mp 933 12456 13233
intro 13234
mp 308 3549 1724
mp 1784 13236 3559
intro 13237
mp 192 5322 13238
intro 13239
gen 13240
mp 924 13235 13241
intro 13242
imp 1263 908
imp 308 13244
all 13245
imp 13246 912
imp 13247 89
imp 13248 89
imp 308 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 920 13254
all 13255
imp 1306 908
imp 308 13257
all 13258
imp 13259 200
imp 13260 89
imp 13261 89
imp 308 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
ind 920
= 59 168
imp 13269 89
all 13270
imp 13271 89
imp 1306 13272
imp 308 13273
all 13274
imp 102 89
imp 13275 13276
imp 13277 89
imp 13278 89
imp 483 13279
imp 13280 89
spec 13265 193 1724
mp 483 1724 11657
spec 3261 1 3262
spec 3260 0 13284
mp 308 13285 1724
mp 1306 13286 1724
mp 1302 5467 13287
intro 13288
dne 13289
intro 13290
intro 13291
gen 13292
mp 13275 1724 13293
mp 102 13294 8427
intro 13295
mp 13278 13283 13296
intro 13297
mp 13281 13282 13298
intro 13299
mp 13267 13268 13300
imp 5635 908
imp 308 13302
all 13303
imp 13304 5378
imp 13305 89
imp 13306 89
imp 308 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
* 5 168
= 304 13313
imp 13314 89
all 13315
imp 13316 89
* 17 329
= 59 13318
imp 13319 89
all 13320
imp 13321 89
imp 1263 13322
imp 308 13323
all 13324
= 113 13313
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13325 13330
imp 13331 89
imp 13332 89
imp 13317 13333
imp 13334 89
spec 13310 12921 1724
spec 816 1 1724
spec 815 6 13337
mp 308 13338 1724
mp 1259 13339 1789
mp 13317 1724 13340
imp 1791 89
= 70 112
imp 13343 89
all 13344
imp 13345 89
= 70 148
imp 13347 89
all 13348
imp 13349 89
imp 13346 13350
spec 893 1 1724
spec 892 5 13352
spec 13351 168 13353
imp 562 993
imp 308 13355
spec 13356 1 1724
mp 308 13357 1724
spec 895 17 10960
spec 209 168 10958
mp 1263 13360 1724
mp 13342 13361 1724
mp 628 13359 13362
mp 451 13358 13363
mp 908 13354 13364
mp 13322 1724 13365
intro 13366
= 64 13313
spec 13320 5 1724
= 5166 13318
subst 1831 1 168 1724 1870
* 1 329
= 616 13372
spec 66 168 1724
spec 13373 5 13374
subst 13370 168 1 13371 13375
mp 13368 13369 13376
intro 13377
mp 13322 1724 13378
intro 13379
mp 13342 13367 13380
intro 13381
dne 13382
intro 13383
intro 13384
gen 13385
mp 13325 1724 13386
= 8 13313
imp 13388 89
all 13389
imp 13390 89
spec 5268 1 5269
spec 8603 12921 13392
mp 121 13393 1724
spec 903 1 1724
spec 902 6 13395
mp 1259 13396 1789
mp 13391 13394 13397
mp 13329 13387 13398
intro 13399
mp 13332 13341 13400
intro 13401
mp 13335 13336 13402
intro 13403
intro 13404
mp 121 1724 1724
intro 13406
intro 13407
mp 913 1724 13408
intro 13409
dne 13410
mp 121 13405 13411
intro 13412
mp 911 1724 1724
intro 13414
intro 13415
mp 913 1724 13416
intro 13417
dne 13418
mp 911 13413 13419
intro 13420
mp 914 1724 1724
intro 13422
intro 13423
mp 916 1724 13424
intro 13425
dne 13426
mp 914 13421 13427
intro 13428
mp 916 1724 7736
intro 13430
dne 13431
mp 308 13429 13432
intro 13433
mp 917 13434 1724
mp 13312 1724 13435
intro 13436
gen 13437
mp 919 1724 13438
intro 13439
dne 13440
intro 13441
gen 13442
mp 13256 13301 13443
gen 13444
mp 922 13243 13445
intro 13446
+ 9142 1
= 13448 69
imp 13449 89
all 13450
imp 13451 89
= 25 9142
imp 13453 89
all 13454
imp 13455 89
= 113 9961
imp 13457 89
all 13458
imp 13459 89
+ 9961 1
= 13461 5
imp 13462 89
all 13463
imp 13464 89
imp 13465 121
imp 13460 13466
spec 8604 9139 8605
spec 13467 59 13468
= 5 9139
imp 1952 121
spec 110 5 1724
spec 13471 9139 13472
= 1 9142
refl 9139
law 13475
subst 13474 9139 5 4184 13476
mp 13470 13473 13477
mp 13456 13469 13478
= 13461 148
imp 13480 89
all 13481
imp 13482 89
imp 308 13483
imp 10775 13484
= 147 3656
imp 13486 89
all 13487
imp 13488 89
imp 108 13489
imp 8654 13490
all 13491
= 1501 112
imp 13493 89
all 13494
imp 13495 89
* 252 17
+ 13497 1
= 13498 148
imp 13499 89
all 13500
imp 13501 89
imp 108 13502
imp 13496 13503
all 13504
all 13505
spec 157 5 1724
spec 13506 5 13507
spec 13492 51 13508
spec 13485 1 13509
mp 7771 13510 7773
mp 308 13511 1724
mp 13452 13479 13512
intro 13513
gen 13514
gen 13515
mp 904 13447 13516
intro 13517
+ 4501 1
= 13519 11690
imp 13520 89
all 13521
imp 13522 89
= 4556 18
imp 13524 89
all 13525
imp 13526 89
imp 13527 8601
all 13528
spec 166 5 1724
spec 13529 1 13530
spec 164 51 13531
= 169 11690
imp 13533 89
all 13534
imp 13535 89
= 13519 168
imp 13537 89
all 13538
imp 13539 89
+ 4506 1
= 13541 329
imp 13542 89
all 13543
imp 13544 89
= 13541 5
imp 13546 89
all 13547
imp 13548 89
imp 2587 13549
imp 13545 13550
+ 4543 1
= 13552 17
imp 13553 89
all 13554
imp 13555 89
= 13552 5
imp 13557 89
all 13558
imp 13559 89
imp 108 13560
imp 13556 13561
all 13562
spec 125 11690 1724
spec 13563 6 13564
spec 13551 11719 13565
= 11690 6
imp 11693 13549
spec 110 11690 1724
spec 13568 6 13569
subst 1791 6 9303 11708 1874
subst 11693 9303 6 13571 11691
mp 13567 13570 13572
mp 13540 13566 13573
= 7 11690
imp 13575 89
all 13576
imp 13577 89
= 330 168
imp 13579 89
all 13580
imp 13581 89
imp 186 2587
imp 13582 13583
spec 7826 193 7827
spec 13584 11719 13585
mp 173 13586 1724
= 193 11719
imp 11718 186
spec 110 193 1724
spec 13589 11719 13590
subst 11722 11719 304 11721 11736
subst 11718 304 11719 13592 11738
mp 13588 13591 13593
mp 13578 13587 13594
mp 13536 13574 13595
mp 13523 13532 13596
intro 13597
gen 13598
gen 13599
mp 897 13518 13600
intro 13601
= 3581 934
imp 13603 89
all 13604
imp 13605 89
* 112 64
= 13607 69
spec 13604 64 1724
* 127 1307
= 13610 1
* 882 5
* 3656 17
= 13613 5166
refl 13612
law 13615
subst 13614 882 17 1724 13616
= 1 13613
spec 4417 5 4424
subst 13618 13612 13607 13619 13616
subst 13611 13612 69 13617 13620
mp 13608 13609 13621
intro 13622
mp 13606 1724 13623
intro 13624
gen 13625
mp 885 1724 13626
intro 13627
dne 13628
intro 13629
gen 13630
gen 13631
gen 13632
mp 894 13602 13633
intro 13634
= 7 355
imp 13636 89
all 13637
imp 13638 89
imp 503 505
imp 393 505
= 330 253
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 451 13646
imp 13647 89
imp 13648 89
imp 4862 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 387 13654
imp 495 13655
imp 13656 89
imp 13641 13657
imp 13658 89
imp 13659 89
imp 13640 13660
imp 13661 89
imp 859 13662
imp 204 13663
imp 797 13664
imp 387 13665
imp 495 13666
= 563 691
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 562 13672
imp 13673 89
imp 13674 89
imp 2181 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 499 13680
imp 1500 13681
imp 13682 89
imp 506 13683
imp 13684 89
imp 13685 89
imp 2166 13686
imp 13687 89
imp 13645 13688
imp 451 13689
imp 1394 13690
imp 499 13691
imp 1500 13692
all 13693
= 563 310
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
imp 562 13699
imp 13700 89
imp 13701 89
imp 4940 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 499 13707
imp 2068 13708
imp 13709 89
imp 506 13710
imp 13711 89
imp 13712 89
imp 5823 13713
imp 13714 89
imp 5330 13715
imp 451 13716
imp 2048 13717
imp 499 13718
imp 2068 13719
all 13720
all 13721
spec 592 17 1724
spec 13722 1 13723
spec 13694 5 13724
spec 13667 1 13725
mp 383 13726 1724
imp 797 308
imp 1394 308
all 13729
spec 835 17 1724
spec 3258 17 3263
mp 3256 13732 3265
mp 383 13733 1724
mp 499 13731 13734
spec 13730 5 13735
spec 13728 1 13736
mp 831 13737 1724
mp 308 13727 13738
mp 831 13739 1724
mp 92 13740 10692
+ 219 1
= 13742 355
imp 13743 89
all 13744
imp 13745 89
= 7 219
imp 13747 89
all 13748
imp 13749 89
= 169 6359
imp 13751 89
all 13752
imp 13753 89
+ 6359 1
= 13755 5
imp 13756 89
all 13757
imp 13758 89
imp 13759 186
imp 13754 13760
s 55
spec 10731 13762 10732
spec 13761 5166 13763
= 193 13762
spec 13589 13762 13590
= 1 219
= 219 1
= 219 193
refl 13762
law 13770
subst 13769 55 1 9689 13771
subst 13768 193 11719 11737 13772
subst 13768 11719 304 11721 13773
subst 13767 13762 304 13774 13771
subst 11718 304 13762 13775 11738
mp 13765 13766 13776
mp 13750 13764 13777
= 5243 355
imp 13779 89
all 13780
imp 13781 89
= 13742 148
imp 13783 89
all 13784
imp 13785 89
= 13755 146
imp 13787 89
all 13788
imp 13789 89
imp 5259 13759
imp 13790 13791
+ 6321 1
= 13793 17
imp 13794 89
all 13795
imp 13796 89
= 13793 5
imp 13798 89
all 13799
imp 13800 89
imp 108 13801
imp 13797 13802
all 13803
spec 125 13762 1724
spec 13804 70 13805
spec 13792 5166 13806
= 13755 3656
imp 13808 89
all 13809
imp 13810 89
imp 108 13811
imp 387 13812
imp 495 13813
= 13755 4418
imp 13815 89
all 13816
imp 13817 89
imp 108 13818
imp 387 13819
imp 1500 13820
all 13821
= 13755 148
imp 13823 89
all 13824
imp 13825 89
imp 108 13826
imp 387 13827
imp 383 13828
all 13829
all 13830
spec 852 51 1724
spec 13831 17 13832
spec 13822 1 13833
spec 13814 1 13834
mp 383 13835 1724
mp 308 13836 13738
mp 92 13837 10692
mp 13786 13807 13838
spec 5289 5166 5290
mp 11170 13840 11204
mp 13782 13839 13841
mp 13746 13778 13842
mp 13639 13741 13843
intro 13844
intro 13845
gen 13846
gen 13847
gen 13848
mp 881 13635 13849
intro 13850
+ 11793 1
= 13852 148
imp 13853 89
all 13854
imp 13855 89
= 842 11793
imp 13857 89
all 13858
imp 13859 89
= 1405 7423
imp 13861 89
all 13862
imp 13863 89
+ 7423 1
= 13865 5
imp 13866 89
all 13867
imp 13868 89
= 1405 5
imp 13870 89
all 13871
imp 13872 89
imp 13869 13873
imp 13864 13874
= 4317 17
imp 13876 89
all 13877
imp 13878 89
= 4317 5
imp 13880 89
all 13881
imp 13882 89
imp 108 13883
imp 13879 13884
all 13885
spec 125 11072 1724
spec 13886 3723 13887
spec 13875 70 13888
+ 146 51
+ 13890 1
= 13891 11793
imp 13892 89
all 13893
imp 13894 89
= 842 13890
imp 13896 89
all 13897
imp 13898 89
+ 1403 51
= 1405 13900
imp 13901 89
all 13902
imp 13903 89
+ 13900 1
= 13905 5
imp 13906 89
all 13907
imp 13908 89
imp 13909 13873
imp 13904 13910
+ 148 51
spec 13886 13912 13887
spec 13911 3723 13913
= 11072 13912
= 841 1
imp 13916 13873
spec 110 11072 1724
spec 13917 13912 13918
= 1 13890
= 13890 1
spec 11984 51 11985
= 13890 11719
refl 13912
law 13924
subst 13923 148 355 10489 13925
subst 13921 11299 11092 13922 13926
subst 13920 13912 11092 13927 13925
s 355
+ 6193 51
= 1 13930
= 13930 1
+ 6193 0
s 13933
= 13934 193
add0 355
law 13936
refl 11305
law 13938
subst 13935 11304 355 13937 13939
addS 355 0
law 13941
subst 13932 11305 13929 13940 13942
refl 11299
law 13944
subst 13931 11299 13929 13943 13945
= 841 193
refl 11072
law 13948
subst 13947 148 355 10489 13949
subst 13916 13929 11299 13946 13950
subst 13916 11299 11092 13922 13951
subst 13916 11092 13912 13928 13952
mp 13915 13919 13953
mp 13899 13914 13954
+ 146 17
+ 13956 1
= 13957 11793
imp 13958 89
all 13959
imp 13960 89
= 13891 13956
imp 13962 89
all 13963
imp 13964 89
+ 1403 112
= 13905 13966
imp 13967 89
all 13968
imp 13969 89
+ 13966 1
= 13971 5
imp 13972 89
all 13973
imp 13974 89
imp 13975 13909
imp 13970 13976
+ 4315 51
+ 13978 1
= 13979 17
imp 13980 89
all 13981
imp 13982 89
= 13979 5
imp 13984 89
all 13985
imp 13986 89
imp 108 13987
imp 13983 13988
all 13989
+ 148 5
spec 125 13912 1724
spec 13990 13991 13992
spec 13977 3723 13993
= 147 146
imp 13995 89
all 13996
imp 13997 89
+ 1403 1
= 13999 1403
imp 14000 89
all 14001
imp 14002 89
+ 1403 5
= 13905 14004
imp 14005 89
all 14006
imp 14007 89
imp 308 14008
imp 14003 14009
+ 4315 1
= 14011 4315
imp 14012 89
all 14013
imp 14014 89
+ 4315 17
+ 14016 1
+ 4315 5
= 14017 14018
imp 14019 89
all 14020
imp 14021 89
imp 108 14022
imp 14015 14023
all 14024
* 309 252
+ 14026 1
= 14027 112
imp 14028 89
all 14029
imp 14030 89
+ 14026 17
+ 14032 1
= 14033 135
imp 14034 89
all 14035
imp 14036 89
imp 108 14037
imp 14031 14038
all 14039
all 14040
spec 144 148 1724
spec 14041 148 14042
spec 14025 51 14043
spec 14010 5 14044
spec 92 148 1724
mp 13998 14045 14046
mp 387 14047 1724
mp 13965 13994 14048
= 13991 3723
= 13956 1
imp 14051 13975
spec 110 13991 1724
spec 14052 3723 14053
= 1 11793
subst 14055 3723 12116 12266 12264
+ 355 5
spec 11984 5 11985
= 13956 42
refl 13991
law 14060
subst 14059 148 355 10489 14061
subst 14051 14057 12116 14058 14062
subst 14051 12116 3723 14056 14063
mp 14050 14054 14064
mp 13961 14049 14065
mp 13895 13955 14066
mp 13860 13889 14067
= 13865 3656
imp 14069 89
all 14070
imp 14071 89
imp 121 14072
imp 3055 14073
* 748 17
+ 14075 1
= 14076 4418
imp 14077 89
all 14078
imp 14079 89
imp 108 14080
imp 3106 14081
all 14082
* 2281 17
+ 14084 1
= 14085 148
imp 14086 89
all 14087
imp 14088 89
imp 108 14089
imp 3155 14090
all 14091
all 14092
spec 157 329 1724
spec 14093 17 14094
spec 14083 5 14095
spec 14074 1 14096
mp 840 14097 1724
mp 108 14098 1724
mp 13856 14068 14099
intro 14100
intro 14101
intro 14102
gen 14103
gen 14104
gen 14105
gen 14106
mp 853 13851 14107
intro 14108
imp 783 308
all 14110
imp 833 14111
all 14112
imp 720 308
all 14114
ind 833
imp 354 721
spec 723 5 1724
spec 14117 1 14118
mp 720 14119 1724
subst 1831 1 51 14120 1870
spec 92 51 1724
subst 308 51 1 14121 14122
intro 14123
gen 14124
mp 14115 14116 14125
= 5 4407
imp 14127 89
imp 4862 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 4803 14133
imp 4234 89
imp 4027 14135
all 14136
spec 808 17 1724
spec 14137 5 14138
spec 14134 1 14139
mp 783 14140 1724
mp 799 1724 1724
intro 14142
intro 14143
mp 801 1724 14144
intro 14145
dne 14146
subst 4389 5 798 14147 4391
spec 815 112 13337
imp 4862 308
spec 14150 1 1724
mp 797 1724 1724
intro 14152
intro 14153
mp 801 1724 14154
intro 14155
dne 14156
mp 797 14151 14157
mp 308 14149 14158
mp 945 14159 1724
subst 308 798 5 14148 14160
mp 387 1724 14161
intro 14162
gen 14163
mp 804 14141 14164
intro 14165
dne 14166
intro 14167
gen 14168
intro 14169
gen 14170
mp 14113 14126 14171
intro 14172
gen 14173
mp 836 14109 14174
intro 14175
+ 11252 1
= 14177 69
imp 14178 89
all 14179
imp 14180 89
= 304 11252
imp 14182 89
all 14183
imp 14184 89
= 14177 5
imp 14186 89
all 14187
imp 14188 89
imp 14189 308
imp 14185 14190
spec 3261 11252 3262
spec 14191 59 14192
= 51 11252
= 51 1
imp 14195 308
spec 110 51 1724
spec 14196 11252 14197
= 1 11252
refl 11252
law 14200
subst 14199 11252 51 11267 14201
mp 14194 14198 14202
mp 14185 14193 14203
= 14177 148
imp 14205 89
all 14206
imp 14207 89
imp 308 14208
imp 499 14209
= 8669 3656
imp 14211 89
all 14212
imp 14213 89
imp 108 14214
imp 945 14215
all 14216
spec 8684 5 8685
spec 14217 51 14218
spec 14210 1 14219
mp 387 14220 1724
mp 308 14221 1724
mp 14181 14204 14222
intro 14223
intro 14224
gen 14225
gen 14226
mp 817 14176 14227
intro 14228
imp 4868 89
= 112 2998
imp 14231 89
imp 4906 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
s 12327
= 7 14238
imp 14239 89
all 14240
imp 14241 89
* 1 14238
+ 14243 5
= 112 14244
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 14242 14249
imp 14250 89
imp 14251 89
all 14252
imp 6290 89
all 14254
imp 14255 89
all 14256
spec 746 5 1724
spec 14257 1 14258
spec 744 112 14259
= 127 4270
imp 14261 89
imp 5019 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
spec 14265 1 1724
= 127 225
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 223 14273
imp 14274 89
= 395 244
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 242 14280
imp 14281 89
= 395 519
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 518 14287
imp 14288 89
imp 14282 14289
imp 1445 14290
all 14291
all 14292
= 169 1450
imp 14294 89
all 14295
imp 14296 89
+ 1455 17
= 127 14298
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 14297 14303
imp 14304 89
imp 14305 89
imp 14293 14306
imp 14307 89
imp 14308 89
imp 14275 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
spec 4904 17 1724
= 217 6359
imp 14316 89
all 14317
imp 14318 89
+ 6364 51
= 112 14320
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 14319 14325
imp 14326 89
* 256 127
s 14328
= 403 14329
imp 14330 89
all 14331
imp 14332 89
* 1 14329
+ 14334 401
= 252 14335
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14333 14340
imp 14341 89
imp 1208 14342
imp 510 14343
all 14344
all 14345
imp 14346 14252
imp 14347 89
imp 14348 89
imp 14327 14349
imp 14350 89
spec 14312 5 1724
mp 14327 1724 1724
= 330 2396
imp 14354 89
all 14355
imp 14356 89
* 1264 252
s 14358
= 514 14359
imp 14360 89
all 14361
imp 14362 89
* 1 14359
+ 14364 512
= 395 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14363 14370
imp 14371 89
imp 7107 14372
imp 14357 14373
* 256 395
s 14375
= 1512 14376
imp 14377 89
all 14378
imp 14379 89
* 1 14376
+ 14381 1510
= 309 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 14380 14387
imp 14388 89
imp 1084 14389
imp 3060 14390
all 14391
spec 14392 5 1724
spec 14374 1 14393
= 2249 2281
imp 14395 89
all 14396
imp 14397 89
imp 7343 2587
imp 7615 14399
spec 7826 395 7827
spec 14400 748 14401
mp 510 14402 1724
spec 102 395 1724
mp 14398 14403 14404
mp 4238 14394 14405
mp 1208 14406 1724
intro 14407
intro 14408
gen 14409
gen 14410
mp 14346 1724 14411
mp 14251 14412 1724
intro 14413
mp 14348 14353 14414
intro 14415
mp 14351 14352 14416
intro 14417
mp 14314 14315 14418
intro 14419
mp 4906 1724 14420
* 4242 17
s 14422
= 693 14423
imp 14424 89
all 14425
imp 14426 89
* 1 14423
+ 14428 691
= 112 14429
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 14427 14434
imp 14435 89
= 563 14423
imp 14437 89
all 14438
imp 14439 89
+ 14428 127
= 112 14441
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 14440 14446
imp 14447 89
* 3024 112
s 14449
= 1557 14450
imp 14451 89
all 14452
imp 14453 89
* 1 14450
+ 14455 252
= 127 14456
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 14454 14461
imp 14462 89
= 7 14450
imp 14464 89
all 14465
imp 14466 89
+ 14455 5
= 127 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 14467 14473
imp 14474 89
imp 14475 5030
imp 14463 14476
* 3067 127
s 14478
= 169 14479
imp 14480 89
all 14481
imp 14482 89
* 1 14479
+ 14484 17
= 252 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14483 14490
imp 14491 89
= 7 14479
imp 14493 89
all 14494
imp 14495 89
+ 14484 5
= 252 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 14496 14502
imp 14503 89
imp 14504 104
imp 14492 14505
all 14506
imp 7107 104
imp 7095 14508
all 14509
all 14510
= 309 664
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 662 14516
imp 14517 89
= 309 676
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 675 14523
imp 14524 89
imp 14525 104
imp 14518 14526
all 14527
all 14528
all 14529
spec 689 17 1724
spec 14530 5 14531
spec 14511 420 14532
spec 14507 112 14533
spec 14477 2998 14534
mp 14448 14535 1724
= 1557 531
imp 14537 89
all 14538
imp 14539 89
= 1800 748
imp 14541 89
all 14542
imp 14543 89
* 748 112
s 14545
= 7 14546
imp 14547 89
all 14548
imp 14549 89
* 1 14546
+ 14551 5
= 127 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14550 14557
imp 14558 89
= 312 14450
imp 14560 89
all 14561
imp 14562 89
+ 14455 310
= 127 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14563 14569
imp 14570 89
imp 14559 14571
imp 14544 14572
imp 4238 14343
all 14574
spec 14575 127 1724
spec 14573 1 14576
spec 92 420 1724
mp 14540 14577 14578
mp 14251 14579 1724
mp 14436 14536 14580
mp 14231 14421 14581
intro 14582
mp 14234 14268 14583
intro 14584
mp 14267 1724 14585
intro 14586
gen 14587
mp 14253 14260 14588
intro 14589
dne 14590
intro 14591
mp 771 1724 1724
intro 14593
intro 14594
mp 773 1724 14595
intro 14596
dne 14597
mp 771 14592 14598
intro 14599
mp 755 1724 1724
intro 14601
intro 14602
mp 773 1724 14603
intro 14604
dne 14605
mp 755 14600 14606
intro 14607
mp 774 1724 1724
intro 14609
intro 14610
mp 776 1724 14611
intro 14612
dne 14613
mp 774 14608 14614
intro 14615
mp 776 1724 6997
intro 14617
dne 14618
mp 232 14616 14619
intro 14620
mp 777 14621 1724
mp 14237 1724 14622
intro 14623
gen 14624
mp 779 1724 14625
intro 14626
dne 14627
mp 14230 1724 14628
intro 14629
gen 14630
mp 782 1724 14631
intro 14632
dne 14633
intro 14634
gen 14635
gen 14636
gen 14637
mp 809 14229 14638
intro 14639
imp 651 89
all 14641
+ 1032 5
= 14643 17
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 675 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
* 193 5
spec 735 14654 1724
spec 14653 17 14655
imp 683 89
all 14657
imp 14658 89
spec 14657 1 1724
= 14643 252
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 675 14665
imp 14666 89
imp 14667 683
* 958 1
+ 14669 5
= 14670 395
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 6158 14675
imp 14676 89
imp 14677 6167
all 14678
= 644 309
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 242 14684
imp 14685 89
= 309 244
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
imp 242 14691
imp 14692 89
imp 14686 14693
all 14694
all 14695
spec 740 112 1724
spec 14696 17 14697
spec 14679 5 14698
spec 14668 1 14699
mp 651 14700 1724
mp 251 14660 14701
intro 14702
mp 14659 1724 14703
intro 14704
gen 14705
mp 14642 14656 14706
intro 14707
dne 14708
gen 14709
gen 14710
gen 14711
mp 747 14640 14712
intro 14713
mp 242 1724 1724
intro 14715
intro 14716
mp 650 1724 14717
intro 14718
dne 14719
mp 242 1724 14720
mp 648 1724 1724
intro 14722
intro 14723
mp 650 1724 14724
intro 14725
dne 14726
spec 666 1 1724
= 252 1
+ 8538 17
= 14730 42
= 1032 663
spec 66 238 1724
spec 14732 1 14733
refl 644
law 14735
subst 14731 643 243 14734 14736
= 1 14730
subst 14738 644 127 1724 14736
subst 14729 644 244 14737 14739
mp 245 14728 14740
intro 14741
mp 668 1724 14742
intro 14743
gen 14744
mp 647 14727 14745
intro 14746
dne 14747
mp 248 14721 14748
intro 14749
intro 14750
gen 14751
gen 14752
gen 14753
gen 14754
mp 741 14714 14755
intro 14756
= 629 168
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 628 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 734 14767
all 14768
= 7 168
imp 14770 89
all 14771
imp 14772 89
+ 12459 5
= 14774 0
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 14773 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
ind 734
+ 58 0
= 14786 0
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 483 14791
imp 14792 89
spec 14782 0 1724
* 193 0
+ 14795 0
= 14796 0
spec 14788 0 1724
* 6 0
+ 14799 0
= 14800 1
mul0 193
law 14802
add0 14795
law 14804
subst 14801 14795 0 14803 14805
mp 14797 14798 14806
intro 14807
mp 14790 13283 14808
intro 14809
mp 14793 14794 14810
intro 14811
mp 14784 14785 14812
+ 600 5
= 14814 329
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 10753 14819
imp 14820 89
imp 14821 89
all 14822
imp 14823 89
mp 728 1724 1724
intro 14825
intro 14826
mp 730 1724 14827
intro 14828
dne 14829
+ 11866 5
= 14831 420
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
imp 10840 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
= 6 329
imp 14842 89
= 6398 420
imp 14844 89
all 14845
imp 14846 89
+ 600 168
= 14848 329
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
imp 14847 14853
imp 14854 89
spec 14839 6 1724
imp 1792 89
= 1265 5
imp 14858 89
all 14859
imp 14860 89
imp 14857 14861
imp 2587 14862
spec 210 6 1724
spec 14863 329 14864
mp 7779 14865 1724
mp 14843 14866 1724
mp 14847 1724 14867
+ 616 6
= 14869 168
spec 14850 1 1724
+ 421 168
= 14872 1
s 629
+ 421 17
s 14875
= 14876 193
refl 14874
law 14878
subst 14877 629 17 1724 14879
addS 616 5
law 14881
subst 14873 14874 168 14880 14882
mp 14870 14871 14883
intro 14884
mp 14852 14868 14885
intro 14886
mp 14855 14856 14887
intro 14888
mp 14841 1724 14889
intro 14890
+ 600 0
= 14892 329
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 8658 14897
imp 14898 89
spec 14839 0 1724
spec 483 112 1724
mp 8658 1724 14901
* 329 193
+ 14903 0
= 14904 168
spec 14894 193 1724
* 420 6
+ 14907 0
= 14908 1
+ 616 329
+ 421 420
= 14911 1
+ 64 1
+ 64 168
= 14913 14914
= 1 420
subst 1791 6 329 1724 1874
refl 329
law 14918
subst 14916 329 6 14917 14919
+ 58 6
refl 14921
law 14922
subst 14915 6 329 14920 14923
subst 14912 14869 168 14883 14924
mulS 329 1
law 14926
add0 14903
law 14928
subst 14909 14903 14910 14927 14929
subst 14909 14910 168 14925 14930
mp 14905 14906 14931
intro 14932
mp 14896 14902 14933
intro 14934
mp 14899 14900 14935
intro 14936
mp 14841 1724 14937
intro 14938
mp 14843 14891 14939
intro 14940
dne 14941
mp 14841 1724 14942
intro 14943
gen 14944
mp 727 14830 14945
intro 14946
dne 14947
intro 14948
mp 628 1724 1724
intro 14950
intro 14951
mp 730 1724 14952
intro 14953
dne 14954
mp 628 14949 14955
mp 14824 1724 14956
intro 14957
gen 14958
mp 733 1724 14959
intro 14960
dne 14961
intro 14962
gen 14963
mp 14769 14813 14964
gen 14965
mp 736 14757 14966
intro 14967
= 5 51
= 17 51
= 563 6359
imp 14971 89
all 14972
imp 14973 89
+ 6364 127
= 112 14975
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
imp 14974 14980
imp 14981 89
= 112 1
imp 6372 14983
imp 14982 14984
= 169 6321
imp 14986 89
all 14987
imp 14988 89
+ 6326 17
= 127 14990
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
imp 14989 14995
imp 14996 89
= 7 6321
imp 14998 89
all 14999
imp 15000 89
+ 6326 5
= 127 15002
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
imp 15001 15007
imp 15008 89
imp 15009 104
imp 14997 15010
all 15011
= 395 664
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 662 15017
imp 15018 89
= 395 676
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 675 15024
imp 15025 89
imp 15026 104
imp 15019 15027
all 15028
all 15029
all 15030
spec 689 5 1724
spec 15031 1 15032
spec 687 0 15033
spec 15012 17 15034
spec 14985 51 15035
mp 342 15036 1724
mp 232 15037 1724
intro 15038
mp 342 1724 1724
intro 15040
intro 15041
mp 710 1724 15042
intro 15043
dne 15044
mp 342 15039 15045
intro 15046
mp 709 1724 1724
intro 15048
intro 15049
mp 710 1724 15050
intro 15051
dne 15052
mp 709 15047 15053
intro 15054
mp 711 1724 1724
intro 15056
intro 15057
mp 713 1724 15058
intro 15059
dne 15060
mp 711 15055 15061
intro 15062
mp 713 1724 6997
intro 15064
dne 15065
mp 232 15063 15066
intro 15067
mp 714 15068 1724
mp 14970 1724 15069
intro 15070
gen 15071
mp 716 1724 15072
intro 15073
dne 15074
mp 14969 1724 15075
intro 15076
gen 15077
mp 719 1724 15078
intro 15079
dne 15080
intro 15081
gen 15082
gen 15083
mp 724 14968 15084
intro 15085
+ 1032 17
= 15087 252
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 662 15092
imp 15093 89
+ 8711 112
= 15095 395
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 8519 15100
imp 15101 89
= 7 7883
imp 15103 89
all 15104
imp 15105 89
+ 8711 5
= 15107 395
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 15106 15112
imp 15113 89
imp 15114 1952
imp 15102 15115
+ 8723 17
= 15117 309
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
imp 7918 15122
imp 15123 89
= 7 7914
imp 15125 89
all 15126
imp 15127 89
+ 8723 5
= 15129 309
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
imp 15128 15134
imp 15135 89
imp 15136 104
imp 15124 15137
all 15138
= 617 400
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 615 15144
imp 15145 89
= 629 400
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
imp 628 15151
imp 15152 89
imp 15153 104
imp 15146 15154
all 15155
all 15156
spec 641 127 1724
spec 15157 237 15158
spec 15139 5 15159
spec 15116 1 15160
+ 7888 5
= 395 15162
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
imp 15106 15167
imp 15168 89
imp 15169 15114
+ 8745 5
= 15171 309
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 1075 15176
imp 15177 89
imp 1084 15178
all 15179
= 400 244
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 242 15185
imp 15186 89
= 644 400
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 242 15192
imp 15193 89
imp 15187 15194
all 15195
all 15196
spec 655 127 1724
spec 15197 112 15198
spec 15180 17 15199
spec 15170 5 15200
mp 671 15201 1724
mp 15094 15161 15202
spec 15170 1 15200
mp 683 15204 1724
mp 14667 15203 15205
intro 15206
intro 15207
gen 15208
gen 15209
gen 15210
gen 15211
gen 15212
mp 690 15086 15213
intro 15214
mp 250 1724 14717
intro 15216
dne 15217
mp 242 1724 15218
spec 15089 1 1724
= 14730 1
subst 15221 244 127 8460 14737
mp 645 15220 15222
intro 15223
mp 15091 1724 15224
intro 15225
gen 15226
mp 247 8450 15227
intro 15228
dne 15229
mp 648 15219 15230
intro 15231
intro 15232
gen 15233
gen 15234
gen 15235
gen 15236
mp 656 15215 15237
intro 15238
imp 602 89
all 15240
= 598 14875
= 9091 4502
= 127 112
imp 15243 15244
= 4481 13
= 252 5
imp 15246 15247
all 15248
spec 46 112 1724
spec 15249 17 15250
spec 15245 421 15251
+ 12327 127
= 15253 1
= 395 1
+ 11866 112
+ 12327 112
= 15256 15257
= 330 531
imp 15259 89
all 15260
imp 15261 89
= 563 748
imp 15263 89
all 15264
imp 15265 89
+ 532 112
= 15267 395
+ 11866 127
= 15269 395
imp 15270 204
imp 15268 15271
imp 15266 15272
= 1557 2281
imp 15274 89
all 15275
imp 15276 89
+ 1449 127
= 15278 309
* 748 1
+ 15280 252
= 15281 309
imp 15282 204
imp 15279 15283
imp 15277 15284
all 15285
= 1800 2396
imp 15287 89
all 15288
imp 15289 89
+ 2282 252
= 15291 400
* 2281 1
+ 15293 17
= 15294 400
imp 15295 204
imp 15292 15296
imp 15290 15297
all 15298
all 15299
= 563 3056
imp 15301 89
all 15302
imp 15303 89
+ 2639 112
= 15305 511
* 2396 1
+ 15307 17
= 15308 511
imp 15309 204
imp 15306 15310
imp 15304 15311
all 15312
all 15313
all 15314
= 598 1509
= 601 1509
imp 15317 204
imp 15316 15318
imp 597 15319
all 15320
all 15321
all 15322
all 15323
spec 610 252 1724
spec 15324 127 15325
spec 15315 17 15326
spec 15300 112 15327
spec 15286 1 15328
spec 15273 5 15329
mp 15262 15330 1724
mp 602 15331 1724
mp 599 15332 1724
mp 108 2030 15333
= 1557 748
imp 15335 89
all 15336
imp 15337 89
= 15253 395
= 15256 395
imp 15340 451
imp 15339 15341
imp 15338 15342
= 1800 2281
imp 15344 89
all 15345
imp 15346 89
+ 1449 252
= 15348 309
+ 15280 127
= 15350 309
imp 15351 204
imp 15349 15352
imp 15347 15353
all 15354
= 2313 2396
imp 15356 89
all 15357
imp 15358 89
+ 2282 395
= 15360 400
imp 15361 15296
imp 15359 15362
all 15363
all 15364
spec 15315 112 15326
spec 15365 17 15366
spec 15355 5 15367
spec 15343 1 15368
mp 597 15369 1724
mp 599 15370 1724
mp 602 15371 1724
mp 204 15334 15372
subst 4389 5 1 15373 4391
subst 1831 1 5 15374 1870
refl 14875
law 15376
subst 15258 5 1 15375 15377
= 1 15267
refl 601
law 15380
subst 15379 601 252 1724 15381
subst 15255 601 14875 15378 15382
subst 15254 252 14875 15383 1724
mp 15242 15252 15384
mp 5029 1724 15385
intro 15386
gen 15387
mp 15241 1724 15388
intro 15389
dne 15390
mp 37 1724 15391
intro 15392
gen 15393
mp 620 1724 15394
intro 15395
dne 15396
intro 15397
mp 633 1724 1724
intro 15399
intro 15400
mp 635 1724 15401
intro 15402
dne 15403
mp 633 15398 15404
intro 15405
mp 635 1724 14952
intro 15407
dne 15408
mp 628 15406 15409
intro 15410
mp 636 15411 1724
intro 15412
mp 621 1724 1724
intro 15414
intro 15415
mp 623 1724 15416
intro 15417
dne 15418
mp 621 15413 15419
intro 15420
mp 615 1724 1724
intro 15422
intro 15423
mp 623 1724 15424
intro 15425
dne 15426
mp 615 15421 15427
intro 15428
mp 624 15429 1724
intro 15430
intro 15431
gen 15432
gen 15433
gen 15434
gen 15435
mp 642 15239 15436
intro 15437
s 15253
+ 15439 1
= 15440 15253
imp 15441 89
all 15442
imp 15443 89
spec 181 598 1724
+ 15267 1
= 15446 15253
imp 15447 89
all 15448
imp 15449 89
= 15440 15267
imp 15451 89
all 15452
imp 15453 89
+ 14545 252
s 15455
+ 15456 1
+ 14075 127
= 15457 15458
imp 15459 89
all 15460
imp 15461 89
+ 15458 1
= 15463 5
imp 15464 89
all 15465
imp 15466 89
= 15457 5
imp 15468 89
all 15469
imp 15470 89
imp 15467 15471
imp 15462 15472
* 2281 127
+ 15474 395
s 15475
+ 15476 1
= 15477 17
imp 15478 89
all 15479
imp 15480 89
= 15477 5
imp 15482 89
all 15483
imp 15484 89
imp 108 15485
imp 15481 15486
all 15487
s 598
spec 125 15489 1724
spec 15488 601 15490
spec 15473 598 15491
+ 12327 531
+ 15493 1
= 15494 15267
imp 15495 89
all 15496
imp 15497 89
= 15440 15493
imp 15499 89
all 15500
imp 15501 89
+ 14545 748
= 15457 15503
imp 15504 89
all 15505
imp 15506 89
+ 15503 1
= 15508 5
imp 15509 89
all 15510
imp 15511 89
imp 15512 15471
imp 15507 15513
spec 15488 14911 15490
spec 15514 601 15515
+ 12327 420
+ 15517 1
= 15518 15493
imp 15519 89
all 15520
imp 15521 89
= 15440 15517
imp 15523 89
all 15524
imp 15525 89
+ 14545 531
= 15457 15527
imp 15528 89
all 15529
imp 15530 89
+ 15527 1
= 15532 5
imp 15533 89
all 15534
imp 15535 89
imp 15536 15471
imp 15531 15537
+ 421 329
spec 15488 15539 15490
spec 15538 14911 15540
= 15489 15539
= 15439 1
imp 15543 15471
spec 110 15489 1724
spec 15544 15539 15545
= 1 15517
addS 421 112
law 15548
refl 15539
law 15550
subst 15547 15539 15489 15549 15551
mp 15542 15546 15552
mp 15526 15541 15553
+ 12327 1
= 15555 12327
imp 15556 89
all 15557
imp 15558 89
+ 14545 1
= 15560 14545
imp 15561 89
all 15562
imp 15563 89
+ 14545 5
= 15532 15565
imp 15566 89
all 15567
imp 15568 89
imp 2149 15569
imp 15564 15570
+ 15474 1
= 15572 15474
imp 15573 89
all 15574
imp 15575 89
+ 15474 17
+ 15577 1
+ 15474 5
= 15578 15579
imp 15580 89
all 15581
imp 15582 89
imp 108 15583
imp 15576 15584
all 15585
+ 6858 1
= 15587 112
imp 15588 89
all 15589
imp 15590 89
+ 6858 17
+ 15592 1
= 15593 135
imp 15594 89
all 15595
imp 15596 89
imp 108 15597
imp 15591 15598
all 15599
all 15600
spec 144 421 1724
spec 15601 421 15602
spec 15586 329 15603
spec 15571 420 15604
spec 92 421 1724
mp 15559 15605 15606
mp 597 15607 1724
mp 15522 15554 15608
mp 15502 15516 15609
+ 532 1
= 15611 15267
imp 15612 89
all 15613
imp 15614 89
= 15494 532
imp 15616 89
all 15617
imp 15618 89
= 15508 14075
imp 15620 89
all 15621
imp 15622 89
= 14076 5
imp 15624 89
all 15625
imp 15626 89
imp 15627 15512
imp 15623 15628
+ 15474 2281
+ 15630 1
= 15631 17
imp 15632 89
all 15633
imp 15634 89
= 15631 5
imp 15636 89
all 15637
imp 15638 89
imp 108 15639
imp 15635 15640
all 15641
spec 125 14911 1724
spec 15642 600 15643
spec 15629 601 15644
* 531 168
+ 15646 1
= 15647 532
imp 15648 89
all 15649
imp 15650 89
= 15494 15646
imp 15652 89
all 15653
imp 15654 89
* 748 329
= 15508 15656
imp 15657 89
all 15658
imp 15659 89
+ 15656 1
= 15661 5
imp 15662 89
all 15663
imp 15664 89
imp 15665 15512
imp 15660 15666
spec 15642 14907 15643
spec 15667 600 15668
= 14911 14907
= 15493 1
imp 15671 15512
spec 110 14911 1724
spec 15672 14907 15673
= 1 15646
mulS 420 5
law 15676
refl 14907
law 15678
subst 15675 14907 14911 15677 15679
mp 15670 15674 15680
mp 15655 15669 15681
= 15661 1449
imp 15683 89
all 15684
imp 15685 89
imp 2587 15686
imp 14544 15687
= 2313 2281
imp 15689 89
all 15690
imp 15691 89
= 14085 2282
imp 15693 89
all 15694
imp 15695 89
imp 108 15696
imp 15692 15697
all 15698
= 2397 112
imp 15700 89
all 15701
imp 15702 89
* 2396 17
+ 15704 1
= 15705 148
imp 15706 89
all 15707
imp 15708 89
imp 108 15709
imp 15703 15710
all 15711
all 15712
spec 157 420 1724
spec 15713 420 15714
spec 15699 6 15715
spec 15688 1 15716
mp 14540 15717 14578
mp 186 15718 1724
mp 15651 15682 15719
mp 15619 15645 15720
= 601 601
spec 15613 17 1724
mp 15722 15723 15381
intro 15724
mp 15615 15721 15725
mp 15498 15610 15726
mp 15454 15492 15727
= 601 598
= 15267 1
imp 15730 15467
spec 110 601 1724
spec 15731 598 15732
= 1 15253
refl 598
law 15735
subst 15734 598 252 1724 15736
subst 15730 252 598 15737 1724
mp 15729 15733 15738
mp 15450 15728 15739
mp 15444 15445 15740
intro 15741
imp 204 89
spec 486 1 1724
spec 485 5 15744
mp 15743 15745 1724
mp 186 15742 15746
intro 15747
dne 15748
intro 15749
intro 15750
intro 15751
gen 15752
gen 15753
gen 15754
gen 15755
gen 15756
gen 15757
mp 611 15438 15758
intro 15759
imp 2745 1253
imp 1500 15761
spec 5445 112 5446
spec 15762 51 15763
mp 495 15764 1724
mp 503 15765 1724
mp 1653 5440 15766
intro 15767
dne 15768
intro 15769
mp 504 1724 15770
= 113 0
imp 15772 89
all 15773
imp 15774 89
imp 1117 308
imp 945 15776
spec 3261 17 3262
spec 15777 0 15778
mp 499 15779 1724
imp 14983 1117
spec 110 17 1724
spec 15781 0 15782
mp 505 15783 1724
mp 15775 15780 15784
mp 1302 5467 15785
intro 15786
dne 15787
intro 15788
mp 506 1724 15789
spec 574 1 1724
mp 456 7844 1724
intro 15792
mp 459 6073 15793
intro 15794
mp 462 15791 15795
intro 15796
intro 15797
intro 15798
mp 578 15790 15799
intro 15800
mp 581 15771 15801
intro 15802
intro 15803
intro 15804
intro 15805
intro 15806
intro 15807
gen 15808
gen 15809
gen 15810
gen 15811
mp 593 15760 15812
intro 15813
mp 186 1724 15746
intro 15815
dne 15816
intro 15817
gen 15818
gen 15819
mp 491 15814 15820
intro 15821
imp 1831 89
spec 209 5 10958
imp 912 451
spec 206 5 1724
spec 15825 1 15826
mp 200 15827 1724
mp 204 15824 15828
spec 13471 1 13472
subst 1831 1 5 1724 1870
mp 104 15830 15831
mp 108 1724 15832
intro 15833
mp 15823 15829 15834
intro 15835
gen 15836
gen 15837
mp 487 15822 15838
intro 15839
imp 97 483
spec 175 0 1724
spec 15841 1 15842
mp 97 15843 5280
gen 15844
mp 484 15840 15845
intro 15846
mp 470 1724 1724
intro 15848
intro 15849
mp 472 1724 15850
intro 15851
dne 15852
mp 467 1724 1724
intro 15854
intro 15855
mp 469 15853 15856
intro 15857
dne 15858
mp 383 15859 1724
mp 387 15860 1724
intro 15861
intro 15862
intro 15863
gen 15864
gen 15865
gen 15866
mp 479 15847 15867
intro 15868
imp 709 276
imp 15870 89
imp 15871 89
imp 232 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
= 7 6358
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 308 15885
imp 15886 89
imp 15887 89
imp 15880 15888
imp 15889 89
spec 366 51 1724
spec 287 5 1724
mp 15880 1724 15892
= 1 6358
refl 218
law 15895
subst 15894 218 5 10548 15896
subst 186 5 218 15897 1724
mp 15884 7734 15898
intro 15899
mp 15887 15893 15900
intro 15901
mp 15890 15891 15902
intro 15903
intro 15904
intro 15905
mp 370 2009 15906
intro 15907
mp 373 5439 15908
intro 15909
intro 15910
gen 15911
gen 15912
mp 379 15869 15913
intro 15914
= 51 225
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 223 15920
imp 15921 89
= 51 244
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 242 15927
imp 15928 89
s 452
+ 15930 1
= 15931 258
imp 15932 89
all 15933
imp 15934 89
+ 263 452
= 51 15936
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 15935 15941
imp 15942 89
imp 15929 15943
imp 236 15944
all 15945
all 15946
imp 15922 89
imp 15947 15948
imp 15949 89
imp 15950 89
imp 15922 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
spec 285 51 1724
s 11252
= 217 15958
imp 15959 89
all 15960
imp 15961 89
* 1 15958
+ 15963 51
= 51 15964
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
imp 15962 15969
imp 15970 89
* 168 51
s 15972
= 7 15973
imp 15974 89
all 15975
imp 15976 89
* 1 15973
+ 15978 5
= 51 15979
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
imp 15977 15984
imp 15985 89
+ 13929 1
* 256 51
s 15988
= 15987 15989
imp 15990 89
all 15991
imp 15992 89
* 1 15989
+ 15994 355
= 51 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15993 16000
imp 16001 89
imp 15986 16002
imp 236 16003
all 16004
all 16005
imp 15971 89
imp 16006 16007
imp 16008 89
imp 16009 89
imp 15971 16010
imp 16011 89
spec 15954 51 1724
+ 216 0
= 16014 15958
spec 15960 0 1724
= 16014 1
+ 51 51
= 1 15958
= 15958 1
= 1 16018
= 16018 1
+ 51 0
s 16023
= 16024 193
add0 51
law 16026
refl 16024
law 16028
subst 16025 16023 51 16027 16029
addS 51 0
law 16031
subst 16022 16024 216 16030 16032
refl 16018
law 16034
subst 16021 16018 216 16033 16035
= 15958 193
refl 15958
law 16038
subst 16037 11252 51 11267 16039
subst 16020 216 16018 16036 16040
subst 16019 15958 16018 16041 16039
+ 16018 0
add0 16018
law 16044
= 16014 11724
refl 16014
law 16047
subst 16046 216 16018 16036 16048
subst 16017 16043 16018 16045 16049
subst 16017 16018 15958 16042 16050
mp 16015 16016 16051
intro 16052
mp 15962 1724 16053
* 0 15958
+ 16055 51
= 51 16056
spec 15966 0 1724
= 1 16056
= 16056 1
+ 0 51
spec 3 51 1724
= 16056 11719
= 16055 1
* 0 16018
spec 49 16018 1724
= 16055 48
refl 16055
law 16068
subst 16067 15958 16018 16041 16069
subst 16064 16065 0 16066 16070
refl 16056
law 16072
subst 16063 16055 0 16071 16073
subst 16060 16061 51 16062 16074
subst 16059 16056 51 16075 16073
mp 16057 16058 16076
intro 16077
mp 15968 16054 16078
intro 16079
mp 15971 1724 16080
mp 16006 1724 7839
mp 15971 16082 16080
intro 16083
mp 16009 16081 16084
intro 16085
mp 16012 16013 16086
intro 16087
mp 15956 15957 16088
intro 16089
gen 16090
mp 288 15915 16091
intro 16092
spec 7826 1 7827
spec 10730 5 16094
spec 6681 1 6682
mp 108 16096 1724
mp 187 16097 1724
mp 186 16095 16098
mp 204 16099 1724
mp 7816 7817 16100
intro 16101
dne 16102
intro 16103
intro 16104
gen 16105
gen 16106
mp 215 16093 16107
intro 16108
spec 838 1 1724
+ 420 5
= 16111 1
= 1 133
refl 135
law 16114
subst 16113 135 17 1724 16115
subst 5033 17 135 16116 5041
= 16111 128
+ 51 4502
+ 112 193
+ 127 6
= 1 16121
= 16121 1
+ 127 9303
= 16124 1
+ 51 4555
= 16126 304
spec 9533 1 9534
refl 4534
law 16129
subst 16127 113 4502 16128 16130
+ 127 304
+ 51 128
= 16132 16133
spec 9545 51 9546
spec 16134 1 16135
subst 16125 4534 16119 16131 16136
= 16121 128
refl 16120
law 16139
subst 16138 193 304 11738 16140
subst 16123 4533 16119 16137 16141
subst 16122 16120 16119 16142 16140
+ 4475 1
+ 4531 5
= 16145 1
+ 4531 1
= 16147 16133
spec 11127 112 11128
spec 16148 1 16149
subst 16146 4534 16119 16131 16150
= 16111 13
refl 330
law 16153
subst 16152 329 4475 10135 16154
subst 16112 16144 16119 16151 16155
subst 16112 16119 16120 16143 16156
subst 16118 193 5 5351 16157
subst 16112 135 17 16117 16158
mp 1579 16110 16159
intro 16160
mp 840 1724 16161
intro 16162
gen 16163
mp 196 5323 16164
intro 16165
dne 16166
mp 1582 1724 16167
intro 16168
= 112 113
subst 16170 0 1 3559 4223
subst 14983 25 5 1724 16171
mp 37 1724 16172
intro 16173
dne 16174
mp 1582 1724 16175
intro 16176
mp 192 16169 16177
intro 16178
dne 16179
mp 1582 1724 16180
intro 16181
gen 16182
mp 107 1724 16183
intro 16184
dne 16185
intro 16186
intro 16187
gen 16188
gen 16189
mp 211 16109 16190
intro 16191
= 8 168
imp 16193 89
all 16194
imp 16195 89
imp 488 16196
all 16197
imp 206 16198
all 16199
imp 97 89
imp 16201 1306
all 16202
ind 206
mp 97 1724 5280
intro 16205
dne 16206
intro 16207
gen 16208
mp 16203 16204 16209
= 25 329
imp 16211 89
all 16212
imp 16213 89
spec 175 1 1724
spec 174 17 16215
imp 5378 562
spec 16217 1 1724
= 563 6
imp 16219 89
all 16220
imp 16221 89
imp 1117 16222
spec 175 17 1724
spec 16223 1 16224
mp 121 16225 1724
subst 1586 193 5 5351 16226
mp 1582 1724 16227
intro 16228
mp 912 16218 16229
mp 451 16216 16230
subst 5635 193 5 5351 16231
mp 16214 1724 16232
intro 16233
gen 16234
mp 196 5323 16235
intro 16236
dne 16237
mp 16196 1724 16238
intro 16239
spec 97 6 1724
subst 1263 0 1 3559 16241
mp 16196 1724 16242
intro 16243
mp 192 16240 16244
intro 16245
dne 16246
intro 16247
gen 16248
intro 16249
gen 16250
mp 16200 16210 16251
mp 207 16192 16252
intro 16253
imp 1908 89
imp 1910 89
all 16256
imp 16257 89
imp 16255 16258
imp 198 16259
all 16260
imp 297 89
imp 1998 89
all 16263
imp 16264 89
imp 16262 16265
ind 198
mp 297 1724 2007
intro 16268
dne 16269
intro 16270
mp 16266 16267 16271
= 193 193
spec 16256 1 1724
refl 193
law 16275
mp 16273 16274 16276
intro 16277
intro 16278
intro 16279
gen 16280
mp 16261 16272 16281
mp 199 16254 16282
intro 16283
mp 186 16095 1724
spec 110 1 1724
spec 109 5 16286
subst 4389 5 1 1724 4391
mp 1831 16287 16288
mp 204 16285 16289
mp 7816 7817 16290
intro 16291
intro 16292
gen 16293
gen 16294
mp 190 16284 16295
intro 16296
nz 1
law 16298
+ 5 193
= 16300 11694
+ 1 6
= 16302 11724
imp 16303 1254
+ 1 168
= 16305 13
= 168 5
imp 16306 16307
all 16308
spec 46 193 1724
spec 16309 0 16310
spec 16304 5 16311
+ 17 6
= 16313 1
= 1 4216
refl 11694
law 16316
subst 16315 11694 5 11698 16317
subst 11675 5 11694 16318 1724
+ 17 9303
= 16320 1
+ 17 304
= 16322 11684
spec 9387 51 9388
spec 16323 1 16324
subst 16321 10590 11672 11682 16325
= 16313 25
refl 16300
law 16328
subst 16327 193 304 11738 16329
subst 16314 10589 11672 16326 16330
subst 16314 11672 7 11713 16331
subst 16314 7 11694 16319 16332
mp 16301 16312 16333
mp 1908 16299 16334
mp 89 1724 16335
intro 16336
gen 16337
mp 179 1724 16338
intro 16339
dne 16340
intro 16341
gen 16342
mp 182 16297 16343
intro 16344
spec 13580 1 1724
+ 329 5
= 16347 193
= 1 135
refl 25
law 16350
subst 16349 25 5 1724 16351
subst 4389 5 25 16352 4391
= 16347 1
+ 51 42
s 25
s 135
= 1 16357
= 16357 1
+ 42 51
+ 5 112
+ 16361 51
= 16362 1
+ 1 4473
spec 10591 17 10593
+ 1 4501
+ 5 4506
= 16367 8
refl 16366
law 16369
subst 16368 4501 4473 4505 16370
+ 16361 1
= 16372 9385
spec 22 17 9087
spec 16373 51 16374
subst 16363 16366 16364 16371 16375
subst 16363 16364 16355 16365 16376
s 42
= 1 16362
+ 42 0
s 16380
+ 16361 0
s 16382
= 16383 193
add0 42
law 16385
refl 16381
law 16387
subst 16384 16380 42 16386 16388
addS 42 0
law 16390
subst 16363 16381 16378 16389 16391
refl 16360
law 16393
subst 16379 16360 16378 16392 16394
= 16357 193
spec 4503 1 4504
refl 16356
law 16398
subst 16396 25 42 16397 16399
subst 16359 16378 16360 16395 16400
subst 16359 16360 16355 16377 16401
subst 16358 16356 16355 16402 16399
+ 4475 5
= 16404 1
+ 51 135
= 16406 304
refl 11684
law 16408
subst 16407 25 42 16397 16409
= 16144 4534
spec 11127 17 11128
spec 16411 1 16412
subst 16405 11684 16355 16410 16413
= 16347 13
refl 169
law 16416
subst 16415 168 4473 4521 16417
subst 16354 11683 16355 16414 16418
subst 16354 16355 16356 16403 16419
subst 16348 25 5 16353 16420
mp 170 16346 16421
intro 16422
mp 13582 1724 16423
intro 16424
gen 16425
mp 107 1724 16426
intro 16427
dne 16428
intro 16429
gen 16430
gen 16431
mp 176 16345 16432
intro 16433
spec 130 1 1724
+ 113 5
= 16436 18
= 4556 113
= 4555 112
imp 16438 16439
= 7259 8
= 7258 5
imp 16441 16442
all 16443
spec 40 113 1724
spec 16444 17 16445
spec 16440 5 16446
+ 4555 17
= 16448 1
+ 1 16361
+ 133 5
= 1 16451
= 16451 1
+ 4468 5
= 16454 1
+ 5 4502
spec 32 112 9403
+ 17 4555
= 16458 25
refl 9385
law 16460
subst 16459 113 4502 16128 16461
+ 4468 1
+ 17 128
= 16463 16464
spec 9045 112 9046
spec 16465 1 16466
subst 16455 9385 16456 16462 16467
subst 16455 16456 16450 16457 16468
= 16451 13
spec 9533 5 9534
refl 159
law 16472
subst 16470 135 16361 16471 16473
subst 16453 16372 16450 16469 16474
subst 16452 159 16450 16475 16473
+ 4502 5
+ 5 127
+ 16478 17
= 16479 1
+ 1 135
+ 5 133
= 16482 8
refl 16481
law 16484
subst 16483 135 16361 16471 16485
+ 16478 1
= 16487 4537
spec 22 112 9087
spec 16488 5 16489
subst 16480 16481 16450 16486 16490
= 16448 42
refl 16436
law 16493
subst 16492 113 4502 16128 16494
subst 16449 16477 16450 16491 16495
subst 16449 16450 159 16476 16496
subst 16449 159 18 1724 16497
mp 16437 16447 16498
mp 114 16435 16499
intro 16500
mp 132 1724 16501
intro 16502
gen 16503
mp 162 1724 16504
intro 16505
dne 16506
intro 16507
gen 16508
gen 16509
gen 16510
mp 167 16434 16511
intro 16512
= 13999 146
imp 16514 89
all 16515
imp 16516 89
= 14011 1403
imp 16518 89
all 16519
imp 16520 89
+ 355 3581
+ 1403 16522
= 16523 146
spec 16519 16522 1724
+ 6193 64
+ 4315 16526
= 16527 798
= 1 8933
refl 1037
law 16530
subst 16529 1037 127 1724 16531
subst 8457 127 1037 16532 8459
* 8933 5
+ 6193 16534
+ 4315 16535
* 8933 1
= 16536 16537
= 1 4555
refl 113
law 16540
subst 16539 113 17 1724 16541
subst 5033 17 113 16542 5041
= 16536 1
+ 355 1219
+ 2998 16545
+ 64 16546
* 1037 113
* 8933 4555
= 1 16549
= 16549 1
+ 5 252
* 16552 4502
+ 17 395
* 16554 16478
= 16555 1
+ 64 355
+ 2998 1219
+ 16557 16558
+ 1307 6193
+ 691 6101
+ 16560 16561
= 16562 1
+ 355 16558
+ 64 16564
+ 6193 16561
+ 1307 16566
= 16567 9798
+ 6193 2974
+ 691 11112
= 16569 16570
spec 12146 2998 12147
spec 16571 1219 16572
refl 16565
law 16574
subst 16568 16564 16546 16573 16575
+ 16560 1
+ 1307 11112
= 16577 16578
spec 9908 355 9909
spec 16579 16558 16580
subst 16563 16565 16547 16576 16581
* 5 4502
* 252 4502
+ 16583 16584
* 17 16478
* 395 16478
+ 16586 16587
= 16588 1
+ 16557 16584
+ 16560 16587
= 16591 16577
= 16587 1
+ 3586 1403
+ 9610 4315
= 16595 1
+ 2998 1403
+ 691 4315
= 16598 2974
spec 9617 112 9618
refl 16597
law 16601
subst 16599 1403 1219 16600 16602
+ 1 4315
= 16595 16604
refl 16594
law 16606
subst 16605 3586 2998 9619 16607
subst 16596 16597 16558 16603 16608
* 395 8
+ 9610 9616
= 16610 16611
* 309 8
* 309 5
+ 16614 12290
= 16613 16615
all 16616
spec 74 252 1724
spec 16617 1 16618
spec 16612 112 16619
subst 16593 16594 16558 16609 16620
refl 16590
law 16622
subst 16592 16584 16558 16621 16623
+ 1 16587
= 16588 16625
= 16586 1
+ 59 355
+ 69 6193
= 16629 11983
refl 16628
law 16631
subst 16630 59 64 11172 16632
spec 9156 1 9157
spec 72 112 16634
subst 16627 16628 16557 16633 16635
refl 16585
law 16637
subst 16626 16583 16557 16636 16638
subst 16589 16590 16559 16624 16639
* 16554 1
+ 70 9616
= 16641 16642
* 135 1
+ 882 59
= 16644 16645
all 16646
spec 80 5 1724
spec 16647 252 16648
spec 16643 4502 16649
subst 16556 16585 16559 16640 16650
subst 16556 16559 16547 16582 16651
* 16552 113
* 16554 4555
= 16654 16641
refl 16653
law 16656
subst 16655 113 4502 16128 16657
* 1 4555
= 16549 16659
spec 9248 5 9249
refl 16548
law 16662
subst 16660 1037 16552 16661 16663
subst 16551 16653 16553 16658 16664
subst 16551 16553 16547 16652 16665
subst 16550 16548 16547 16666 16663
+ 2998 355
+ 64 16668
+ 1219 16669
+ 691 6193
+ 1307 16671
+ 6101 16672
= 16673 1
+ 1219 16668
+ 64 16675
+ 6101 16671
+ 1307 16677
= 16678 9798
= 16677 1
+ 1219 355
+ 2998 16681
+ 6101 6193
+ 691 16683
= 16684 2974
+ 6101 1
+ 1 6101
= 16686 16687
spec 15 1219 1724
spec 16688 355 16689
refl 16682
law 16691
subst 16685 16681 16545 16690 16692
+ 6101 2974
+ 691 16686
= 16694 16695
+ 6128 8
+ 6128 1
+ 5 16698
= 16697 16699
all 16700
spec 34 1219 1724
spec 16701 2998 16702
spec 16696 355 16703
subst 16680 16682 16546 16693 16704
refl 16676
law 16706
subst 16679 16675 16546 16705 16707
+ 6101 9798
+ 1307 16686
= 16709 16710
spec 16701 64 16702
spec 16711 16668 16712
subst 16674 16676 16547 16708 16713
* 1037 1
+ 355 16715
+ 1219 16716
+ 6101 16535
= 16718 16686
= 16535 1
+ 64 2998
+ 355 16721
+ 1307 691
+ 6193 16723
= 16724 1
+ 355 2998
+ 64 16726
+ 6193 691
+ 1307 16728
= 16729 9798
spec 11984 2998 11985
refl 16727
law 16732
subst 16730 16726 16668 16731 16733
+ 6193 9798
= 16735 16578
spec 12146 64 12147
spec 16736 2998 16737
subst 16725 16727 16669 16734 16738
= 16535 11112
= 16534 1
* 16552 1
* 16554 5
= 16743 1
+ 59 3586
+ 69 9610
= 16746 1
+ 64 3586
+ 1307 9610
= 16749 9798
refl 16748
law 16751
subst 16750 3586 2998 9619 16752
= 16746 9623
refl 16745
law 16755
subst 16754 59 64 11172 16756
subst 16747 16748 16721 16753 16757
spec 16643 1 16649
subst 16744 16745 16721 16758 16759
= 16534 64
refl 16715
law 16762
subst 16761 1037 16552 16661 16763
subst 16741 16742 16721 16760 16764
refl 16716
law 16766
subst 16740 16715 16721 16765 16767
subst 16720 16722 16669 16739 16768
refl 16717
law 16770
subst 16719 16716 16669 16769 16771
+ 1 16535
= 16536 16773
+ 1403 16716
refl 16775
law 16776
subst 16774 1403 1219 16600 16777
subst 16544 16717 16670 16772 16778
subst 16544 16670 16547 16714 16779
subst 16544 16547 16548 16667 16780
subst 16538 113 17 16543 16781
subst 16528 1037 127 16533 16782
mp 16524 16525 16783
intro 16784
mp 16521 1724 16785
intro 16786
gen 16787
mp 116 1724 16788
intro 16789
dne 16790
mp 16517 1724 16791
intro 16792
gen 16793
mp 131 1724 16794
intro 16795
dne 16796
intro 16797
intro 16798
gen 16799
gen 16800
gen 16801
gen 16802
mp 158 16513 16803
intro 16804
+ 4465 1
= 16806 133
imp 16807 89
all 16808
imp 16809 89
+ 1406 1
= 16811 4465
imp 16812 89
all 16813
imp 16814 89
+ 4465 8
= 16816 133
spec 16813 8 1724
+ 1406 18
= 16819 4502
+ 8933 1
= 16819 16821
= 16819 1
+ 5 4528
+ 1 16824
+ 1037 113
+ 8933 4555
= 1 16827
= 16827 1
+ 16552 4502
+ 16554 16478
= 16831 1
+ 1 4528
+ 5 16833
spec 32 4528 9403
+ 252 4502
+ 5 16836
+ 395 16478
+ 17 16838
= 16839 25
= 16838 1
+ 1 4465
+ 5 1406
= 16843 8
spec 9248 112 9249
refl 16842
law 16846
subst 16844 4465 4528 16845 16847
+ 309 8
+ 5 2249
= 16849 16850
all 16851
spec 34 252 1724
spec 16852 1 16853
spec 4493 112 16854
subst 16841 16842 16833 16848 16855
refl 16837
law 16857
subst 16840 16836 16833 16856 16858
+ 16554 1
+ 17 2069
= 16860 16861
spec 9045 252 9046
spec 16862 4502 16863
subst 16832 16837 16834 16859 16864
subst 16832 16834 16825 16835 16865
+ 16552 113
+ 16554 4555
= 16868 16860
refl 16867
law 16870
subst 16869 113 4502 16128 16871
+ 1 4555
= 16827 16873
refl 16826
law 16875
subst 16874 1037 16552 16661 16876
subst 16829 16867 16830 16872 16877
subst 16829 16830 16825 16866 16878
subst 16828 16826 16825 16879 16876
+ 4528 13
+ 127 395
+ 16882 9097
= 16883 1
+ 1 16552
+ 112 16885
+ 5 16554
+ 127 16887
= 16888 1
+ 112 16552
+ 1 16890
+ 127 16554
+ 5 16892
= 16893 8
+ 127 25
= 16895 16464
spec 9545 5 9546
spec 16896 252 16897
refl 16891
law 16899
subst 16894 16890 16824 16898 16900
spec 4538 16552 9553
subst 16889 16891 16825 16901 16902
+ 252 13
+ 112 16904
+ 395 9097
+ 127 16906
= 16907 128
= 16906 1
+ 1 1037
+ 5 8933
= 16911 8
refl 16910
law 16913
subst 16912 1037 16552 16661 16914
spec 4493 5 16854
subst 16909 16910 16885 16915 16916
refl 16905
law 16918
subst 16908 16904 16885 16917 16919
+ 16882 1
+ 127 2069
= 16921 16922
+ 1037 1
= 16924 9542
all 16925
spec 23 112 1724
spec 16926 252 16927
spec 16923 13 16928
subst 16884 16905 16886 16920 16929
subst 16884 16886 16825 16903 16930
+ 4528 8
+ 16882 18
= 16933 16921
refl 16932
law 16935
subst 16934 8 13 9345 16936
+ 1 18
= 16819 16938
refl 16816
law 16940
subst 16939 4465 4528 16845 16941
subst 16823 16932 16881 16937 16942
subst 16823 16881 16825 16931 16943
subst 16823 16825 16826 16880 16944
subst 16822 113 17 16543 16945
subst 16820 1037 127 16533 16946
mp 16817 16818 16947
intro 16948
mp 16815 1724 16949
intro 16950
gen 16951
mp 116 1724 16952
intro 16953
dne 16954
mp 16810 1724 16955
intro 16956
gen 16957
mp 131 1724 16958
intro 16959
dne 16960
intro 16961
intro 16962
gen 16963
gen 16964
gen 16965
gen 16966
mp 145 16805 16967
intro 16968
= 4536 17
spec 13494 8 1724
+ 252 18
= 16972 1
= 16972 13
= 1 7258
subst 16975 4555 112 1724 7392
refl 112
law 16977
subst 10918 112 4555 16976 16978
+ 1 16478
+ 7258 5
= 1 16981
= 16981 1
+ 7568 5
= 16984 1
+ 5 9091
spec 32 127 9403
+ 17 1037
= 16988 25
spec 4482 1 4483
refl 4537
law 16991
subst 16989 128 9091 16990 16992
+ 7568 1
+ 17 1501
= 16994 16995
spec 9045 127 9046
spec 16996 1 16997
subst 16985 4537 16986 16993 16998
subst 16985 16986 16980 16987 16999
= 16981 13
spec 4482 5 4483
refl 4556
law 17003
subst 17001 4555 16478 17002 17004
subst 16983 16487 16980 17000 17005
subst 16982 4556 16980 17006 17004
+ 127 13
+ 252 9097
= 17009 1
+ 5 7258
= 17011 8
refl 16873
law 17013
subst 17012 4555 16478 17002 17014
spec 4494 1 4495
spec 9544 5 17016
subst 17010 16873 16980 17015 17017
= 16972 1501
refl 4536
law 17020
subst 17019 8 13 9345 17021
subst 16973 17008 16980 17018 17022
subst 16973 16980 4556 17007 17023
subst 16974 4555 112 16979 17024
subst 16973 113 17 16543 17025
mp 16970 16971 17026
intro 17027
mp 13496 1724 17028
intro 17029
gen 17030
mp 116 1724 17031
intro 17032
dne 17033
mp 8601 1724 17034
intro 17035
gen 17036
mp 116 1724 17037
intro 17038
dne 17039
intro 17040
intro 17041
gen 17042
gen 17043
gen 17044
mp 126 16969 17045
intro 17046
= 11694 1
spec 106 0 1724
= 4216 1
subst 17050 5 1 1724 11698
mp 17048 17049 17051
intro 17052
intro 17053
gen 17054
gen 17055
mp 111 17047 17056
intro 17057
= 11719 193
spec 100 51 1724
= 1 6
subst 17061 193 304 11738 16276
subst 11723 304 193 17062 11721
mp 17059 17060 17063
intro 17064
gen 17065
mp 103 17058 17066
intro 17067
spec 95 1 1724
spec 3 1 1724
mp 3 17069 17070
intro 17071
gen 17072
mp 98 17068 17073
intro 17074
= 11724 1
spec 90 0 1724
mp 17076 17077 11728
intro 17078
gen 17079
mp 93 17075 17080
intro 17081
* 69 193
* 5 193
* 17 17084
= 17083 17085
imp 84 17086
all 17087
* 59 0
* 1 0
* 5 17090
= 17089 17091
ind 84
* 69 0
= 17094 1
* 5 0
= 5295 70
= 1 17096
mul0 1
law 17099
refl 17090
law 17101
subst 17098 17090 0 17100 17102
refl 17096
law 17104
subst 17097 0 17090 17103 17105
= 1 5295
mul0 5
law 17108
subst 17107 17096 0 17109 17105
subst 1784 17096 17091 17106 17110
mul0 59
law 17112
subst 17095 0 17091 17111 17113
mp 17092 17093 17114
* 934 6
= 17116 1
+ 82 69
* 934 5
+ 17119 934
= 17120 1
+ 83 69
+ 12398 934
= 17123 1
+ 59 5
* 17 17125
+ 69 17
* 112 17127
= 17128 882
* 17 6
= 1 17130
mulS 5 1
law 17132
refl 17084
law 17134
subst 17131 17084 17125 17133 17135
refl 17126
law 17137
subst 17129 17125 17084 17136 17138
= 1 17128
+ 69 1
* 112 17141
+ 12398 882
= 17142 17143
spec 9974 59 9975
spec 17144 5 17145
subst 17140 17126 17122 17146 17138
subst 17124 17126 17085 17139 17147
= 17120 11477
refl 17118
law 17150
subst 17149 82 83 1724 17151
subst 17121 17122 17085 17148 17152
mulS 69 1
law 17154
subst 17117 17118 17085 17153 17155
intro 17156
gen 17157
mp 17088 17115 17158
gen 17159
gen 17160
mp 87 17082 17161
intro 17162
+ 112 17
* 17164 5
= 17165 1
* 1 18
* 5 17164
= 17168 1
+ 5166 64
+ 355 1307
= 17171 1
+ 70 64
+ 148 1307
= 17174 5243
spec 66 1 1724
spec 65 5 17176
refl 17173
law 17178
subst 17175 64 59 17177 17179
+ 1 1307
= 17171 17181
spec 65 17 17176
refl 17170
law 17184
subst 17182 5166 70 17183 17185
subst 17172 17173 77 17180 17186
* 5 113
+ 355 59
= 17188 17189
spec 73 17 9192
spec 17190 5 17191
subst 17169 17170 77 17187 17192
* 17164 1
* 1 17164
= 17194 17195
spec 66 18 1724
spec 17196 1 17197
subst 17166 17167 77 17193 17198
gen 17199
gen 17200
gen 17201
mp 81 17163 17202
intro 17203
* 17 16300
* 17 193
+ 69 17206
= 17205 17207
imp 72 17208
all 17209
* 5 11724
+ 59 17096
= 17211 17212
ind 72
* 17 11694
= 17215 1
= 69 1
+ 59 0
+ 69 0
= 17219 17141
refl 17218
law 17221
subst 17220 0 17096 17110 17222
= 1 17219
add0 59
law 17225
subst 17224 17218 59 17226 17222
subst 17217 17218 17212 17223 17227
= 17215 70
refl 17211
law 17230
subst 17229 11724 1 11728 17231
subst 17216 59 17212 17228 17232
mp 17213 17214 17233
* 112 16313
= 17235 1
* 17 9
s 18
* 112 17238
= 17239 1
+ 68 17
* 112 18
+ 17242 112
= 17243 1
+ 71 17
+ 934 148
+ 17246 112
= 17247 1
+ 70 17
+ 69 17249
+ 148 112
+ 934 17251
+ 934 1
= 17252 17253
* 112 6
= 1 17255
mulS 17 1
law 17257
refl 17206
law 17259
subst 17256 17206 17249 17258 17260
refl 17250
law 17262
subst 17254 17249 17206 17261 17263
+ 17246 1
+ 934 5243
= 17265 17266
+ 4091 5
+ 17268 1
+ 4091 8
= 17269 17270
all 17271
spec 23 69 1724
spec 17272 70 17273
spec 17267 17 17274
subst 17248 17250 17207 17264 17275
= 17243 4502
refl 17241
law 17278
subst 17277 68 71 1724 17279
subst 17244 17245 17207 17276 17280
mulS 17 8
law 17282
subst 17240 17241 17207 17281 17283
= 17235 882
addS 5 1
law 17286
refl 17205
law 17288
subst 17285 16300 9 17287 17289
subst 17236 17237 17207 17284 17290
intro 17291
gen 17292
mp 17210 17234 17293
gen 17294
gen 17295
mp 75 17204 17296
intro 17297
= 17084 14654
imp 65 17299
all 17300
= 17090 48
ind 65
= 17096 1
* 0 5
= 1 17305
spec 49 1 1724
refl 48
law 17308
subst 17306 48 0 17307 17309
subst 17304 0 48 17310 17100
mp 17302 17303 17311
= 17130 1
= 17127 1
+ 64 5
* 6 17
= 1 17316
spec 62 1 1724
spec 61 5 17318
refl 14654
law 17320
subst 17317 14654 17315 17319 17321
= 17127 42
refl 17125
law 17324
subst 17323 59 64 1724 17325
subst 17314 17315 14654 17322 17326
subst 17313 17125 14654 17327 17133
intro 17328
gen 17329
mp 17301 17312 17330
gen 17331
mp 67 17298 17332
intro 17333
* 6 193
+ 17084 193
= 17335 17336
imp 61 17337
all 17338
+ 17090 0
= 14795 17340
ind 61
= 14799 1
+ 17096 0
= 1 17344
add0 17090
law 17346
refl 17340
law 17348
subst 17345 17340 17090 17347 17349
subst 1784 17090 17340 17350 17103
subst 17343 0 17340 17351 14803
mp 17341 17342 17352
* 168 6
= 17354 1
+ 11948 168
= 17356 1
+ 60 6
+ 69 5
+ 17359 168
= 17360 1
+ 60 5
s 17362
+ 17359 17
s 17364
= 17365 1
+ 17125 1
s 17367
+ 17127 5
s 17369
= 17370 1
+ 17125 193
+ 17127 6
= 17373 16302
refl 17372
law 17375
subst 17374 17125 17084 17136 17376
= 1 17373
addS 17125 1
law 17379
subst 17378 17372 17368 17380 17376
subst 17371 17372 17336 17377 17381
= 17365 193
+ 17359 1
+ 17141 5
= 17384 17385
+ 1020 1
+ 17253 5
= 17387 17388
all 17389
spec 29 59 1724
spec 17390 1 17391
spec 17386 5 17392
refl 17363
law 17394
subst 17383 17362 17367 17393 17395
subst 17366 17368 17336 17382 17396
addS 60 5
law 17398
subst 17361 17363 17336 17397 17399
= 17356 16305
subst 17401 58 60 1724 14923
subst 17357 17358 17336 17400 17402
mulS 6 1
law 17404
subst 17355 14921 17336 17403 17405
intro 17406
gen 17407
mp 17339 17353 17408
gen 17409
mp 63 17334 17410
intro 17411
* 51 193
= 17413 193
imp 56 17414
all 17415
* 51 0
= 17417 0
ind 56
mul0 51
law 17420
mp 17418 17419 17421
* 51 6
= 17423 1
+ 55 51
+ 218 51
= 17426 1
+ 55 0
s 17428
+ 218 0
s 17430
= 17431 1
subst 13769 55 1 1724 13771
= 17431 193
add0 55
law 17435
refl 17429
law 17437
subst 17434 17428 55 17436 17438
subst 17432 13762 193 17433 17439
addS 55 0
law 17441
subst 17427 17429 193 17440 17442
mulS 51 1
law 17444
subst 17424 17425 193 17443 17445
intro 17446
gen 17447
mp 17416 17422 17448
mp 57 17412 17449
intro 17450
= 9139 1
+ 17090 1
+ 17096 5
= 17454 1
= 17454 13
refl 17453
law 17457
subst 17456 17090 0 17100 17458
subst 17455 2 1 17070 17459
mulS 1 0
law 17461
subst 17452 17453 1 17460 17462
gen 17463
mp 54 17451 17464
intro 17465
* 0 193
= 17467 0
imp 49 17468
all 17469
* 0 0
= 17471 0
ind 49
mul0 0
law 17474
mp 17472 17473 17475
* 0 6
= 17477 1
+ 48 0
+ 17305 0
= 17480 1
add0 48
law 17482
subst 17481 48 0 1724 17483
mulS 0 1
law 17485
subst 17478 17479 0 17484 17486
intro 17487
gen 17488
mp 17470 17476 17489
mp 50 17466 17490
intro 17491
= 113 25
imp 17493 5029
= 128 8
= 127 5
imp 17495 17496
all 17497
spec 40 17 1724
spec 17498 5 17499
spec 17494 1 17500
= 135 1
= 16361 1
spec 14 5 11720
subst 17503 13 8 17504 1724
subst 17502 42 8 17505 16397
mp 36 17501 17506
intro 17507
gen 17508
gen 17509
gen 17510
mp 47 17492 17511
intro 17512
+ 17 193
= 17514 16300
imp 17515 37
imp 38 17516
all 17517
= 11694 11724
imp 17519 104
ind 38
subst 17050 11724 1 11728 1724
subst 1952 11694 1 17522 16318
intro 17523
mp 17520 17521 17524
= 16356 9
inj 25 8
law 17527
+ 112 6
= 17529 1
subst 17530 16300 9 17287 1724
= 1 17529
addS 17 1
law 17533
refl 17514
law 17535
subst 17532 17514 16356 17534 17536
subst 16359 17514 9 17531 17537
mp 17526 17528 17538
mp 36 1724 17539
intro 17540
intro 17541
gen 17542
mp 17518 17525 17543
gen 17544
gen 17545
mp 41 17513 17546
intro 17547
+ 112 18
= 17549 1
+ 17164 5
= 17551 1
+ 9097 1
+ 17 112
+ 17554 1
= 17555 9825
spec 9045 17 9046
spec 17556 1 17557
= 17551 13
spec 4503 5 4504
refl 19
law 17561
subst 17559 18 9097 17560 17562
subst 17552 17553 31 17558 17563
= 1 17551
+ 17164 1
= 17566 9824
spec 4558 5 4559
spec 17567 1 17568
subst 17565 19 20 17569 17562
subst 17550 19 31 17564 17570
gen 17571
gen 17572
gen 17573
mp 35 17548 17574
intro 17575
+ 17 13
+ 135 17
= 1 17578
spec 4558 1 4559
spec 9044 5 17580
refl 26
law 17582
subst 17579 26 17577 17581 17583
= 17549 113
refl 20
law 17586
subst 17585 8 13 9345 17587
subst 17550 17577 26 17584 17588
subst 17552 20 26 17589 17569
gen 17590
gen 17591
gen 17592
mp 30 17576 17593
intro 17594
+ 18 193
+ 17 16300
= 17596 17597
imp 21 17598
all 17599
+ 8 0
+ 5 11724
= 17601 17602
ind 21
+ 18 0
= 17605 1
= 18 25
= 1 11694
refl 11724
law 17609
subst 17608 11724 1 11728 17610
refl 8
law 17612
subst 17607 1 11724 17611 17613
add0 8
law 17615
subst 17606 8 17602 17614 17616
mp 17603 17604 17617
+ 17164 6
= 17619 1
s 19
s 17551
= 17622 1
s 20
s 17549
= 17625 1
+ 17 9
+ 112 17238
= 17628 113
= 1 16313
subst 17630 16300 9 17287 16329
refl 17627
law 17632
subst 17629 9 16300 17631 17633
= 1 17628
addS 17 8
law 17636
subst 17635 17627 17624 17637 17633
subst 17626 17627 17597 17634 17638
= 17622 193
refl 17621
law 17641
subst 17640 19 20 1724 17642
subst 17623 17624 17597 17639 17643
addS 18 1
law 17645
subst 17620 17621 17597 17644 17646
intro 17647
gen 17648
mp 17600 17618 17649
gen 17650
gen 17651
mp 24 17595 17652
intro 17653
= 16300 11667
imp 14 17655
all 17656
= 11724 2
ind 14
+ 0 5
= 1 17660
refl 2
law 17662
subst 17661 2 1 17070 17663
subst 17048 1 2 17664 11728
mp 17658 17659 17665
= 17238 1
s 13
= 1 11670
spec 11 1 1724
spec 10 5 17670
subst 17669 11667 17668 17671 11740
= 17238 193
refl 9
law 17674
subst 17673 8 13 1724 17675
subst 17667 17668 11667 17672 17676
subst 16314 9 11667 17677 17287
intro 17678
gen 17679
mp 17657 17666 17680
gen 17681
mp 16 17654 17682
intro 17683
+ 6 193
s 16300
= 17685 17686
imp 10 17687
all 17688
+ 193 0
= 17690 11725
ind 10
+ 6 0
= 17693 1
subst 1910 1 11724 17611 16276
add0 193
law 17696
subst 17694 193 11725 17695 17697
mp 17691 17692 17698
+ 168 6
= 17700 1
s 7
s 11673
= 17703 1
s 9
s 17238
= 17706 193
refl 17705
law 17708
subst 17707 9 16300 17631 17709
= 17703 193
refl 17702
law 17712
subst 17711 7 9 1724 17713
subst 17704 17705 17686 17710 17714
addS 6 1
law 17716
subst 17701 17702 17686 17715 17717
intro 17718
gen 17719
mp 17689 17699 17720
gen 17721
mp 12 17684 17722
intro 17723
+ 0 193
= 17725 193
imp 3 17726
all 17727
+ 0 0
= 17729 0
ind 3
add0 0
law 17732
mp 17730 17731 17733
+ 0 6
= 17735 1
s 2
s 17660
= 17738 193
refl 17737
law 17740
subst 17739 2 1 1724 17741
addS 0 1
law 17743
subst 17736 17737 193 17742 17744
intro 17745
gen 17746
mp 17728 17734 17747
mp 4 17724 17748"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 5 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n1 = (Nat.succ n2))))) → False)) → False) → (n1 = 0))) → (n0 = 0)) → (((n0 = 0) → (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n1 = (Nat.succ n2))))) → False)) → False) → (n1 = 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (n1 = (Nat.succ n2)))))) → (n1 = 0))) → (n0 = 0)) ∧ ((n0 = 0) → (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (n1 = (Nat.succ n2)))))) → (n1 = 0)))))) :=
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
