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
= 0 0
v n0
= 2 0
imp 1 3
bot
imp 1 5
s 0
s 7
+ 8 2
= 9 7
imp 10 5
all 11
imp 12 5
imp 13 3
= 9 8
imp 15 5
all 16
imp 17 5
+ 7 2
= 19 0
imp 20 5
all 21
imp 22 5
v n1
* 7 24
s 25
= 9 26
imp 27 5
all 28
imp 29 5
v n2
* 2 26
+ 32 7
= 31 33
imp 34 5
all 35
imp 36 5
imp 37 5
imp 30 38
imp 39 5
s 31
+ 41 2
v n6
= 42 43
imp 44 5
all 45
imp 46 5
s 24
+ 48 2
v n3
* 41 50
s 51
= 49 52
imp 53 5
all 54
imp 55 5
v n4
* 2 52
+ 58 24
= 57 59
imp 60 5
all 61
imp 62 5
imp 63 5
imp 56 64
imp 65 5
* 24 8
s 67
+ 68 2
s 41
* 70 50
s 71
= 69 72
imp 73 5
all 74
imp 75 5
* 2 72
+ 77 67
= 57 78
imp 79 5
all 80
imp 81 5
imp 82 5
imp 76 83
imp 84 5
imp 66 85
imp 47 86
all 87
all 88
s 50
+ 90 2
s 57
* 92 24
s 93
= 91 94
imp 95 5
all 96
imp 97 5
* 2 94
+ 99 50
= 31 100
imp 101 5
all 102
imp 103 5
imp 104 5
imp 98 105
imp 106 5
imp 107 5
imp 89 108
imp 109 5
imp 110 5
imp 40 111
imp 112 5
imp 113 5
all 114
imp 115 5
imp 116 5
all 117
imp 118 5
+ 24 2
= 120 0
imp 121 5
all 122
imp 123 5
= 19 67
imp 125 5
all 126
imp 127 5
imp 128 5
imp 124 129
imp 130 5
imp 131 5
imp 119 132
imp 133 5
imp 134 5
all 135
imp 136 5
imp 23 137
imp 18 138
imp 139 5
imp 4 140
imp 141 5
imp 142 5
imp 14 143
imp 144 5
s 2
= 24 146
imp 145 147
all 148
imp 6 149
imp 150 5
imp 4 151
imp 152 5
imp 153 3
all 154"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 5 20
imp 175 83
all 176
imp 177 83
imp 178 82
= 28 1
imp 180 83
all 181
imp 182 83
imp 183 145
imp 184 83
imp 179 185
imp 186 83
= 0 8
imp 187 188
all 189
all 190
= 10 20
imp 192 83
all 193
imp 194 83
imp 154 195
all 196
all 197
imp 166 83
imp 199 158
all 200
all 201
= 96 8
= 20 0
+ 96 20
= 205 11
imp 204 206
imp 203 207
all 208
all 209
all 210
all 211
+ 54 0
= 147 213
all 214
* 1 20
+ 216 0
= 8 217
imp 88 218
all 219
all 220
all 221
v n6
v n5
+ 223 224
= 225 20
+ 111 96
= 227 8
* 223 0
+ 229 111
* 224 0
+ 231 96
+ 230 232
+ 70 8
= 233 234
imp 228 235
imp 226 236
all 237
all 238
all 239
all 240
all 241
all 242
all 243
= 5 1
imp 245 83
all 246
imp 247 83
imp 248 245
imp 248 145
imp 250 83
imp 249 251
imp 252 83
imp 253 145
hyp
spec 190 1 255
spec 254 0 256
= 1 1
imp 258 145
imp 258 83
s 54
+ 261 0
= 262 54
imp 263 83
all 264
imp 265 83
imp 266 145
= 262 261
imp 268 83
all 269
imp 270 83
= 213 1
imp 272 83
all 273
imp 274 83
* 54 8
s 276
= 262 277
imp 278 83
all 279
imp 280 83
* 0 277
+ 282 54
= 20 283
imp 284 83
all 285
imp 286 83
imp 287 83
imp 281 288
imp 289 83
= 131 223
imp 291 83
all 292
imp 293 83
* 130 96
s 295
= 10 296
imp 297 83
all 298
imp 299 83
* 0 296
+ 301 8
= 111 302
imp 303 83
all 304
imp 305 83
imp 306 83
imp 300 307
imp 308 83
* 8 261
s 310
+ 311 0
s 130
* 313 96
s 314
= 312 315
imp 316 83
all 317
imp 318 83
* 0 315
+ 320 310
= 111 321
imp 322 83
all 323
imp 324 83
imp 325 83
imp 319 326
imp 327 83
imp 309 328
imp 294 329
all 330
all 331
s 96
+ 333 0
s 111
* 335 8
s 336
= 334 337
imp 338 83
all 339
imp 340 83
* 0 337
+ 342 96
= 20 343
imp 344 83
all 345
imp 346 83
imp 347 83
imp 341 348
imp 349 83
imp 350 83
imp 332 351
imp 352 83
imp 353 83
imp 290 354
imp 355 83
imp 356 83
all 357
imp 358 83
imp 359 83
all 360
imp 361 83
= 11 1
imp 363 83
all 364
imp 365 83
= 213 310
imp 367 83
all 368
imp 369 83
imp 370 83
imp 366 371
imp 372 83
imp 373 83
imp 362 374
imp 375 83
imp 376 83
all 377
imp 378 83
imp 275 379
imp 271 380
imp 381 83
imp 259 382
imp 383 83
imp 384 83
imp 267 385
imp 386 83
imp 387 148
all 388
imp 260 389
+ 1 8
= 5 391
imp 392 83
all 393
imp 394 83
+ 391 0
= 396 1
imp 397 83
all 398
imp 399 83
+ 1 20
+ 401 0
= 402 8
imp 403 83
all 404
imp 405 83
= 11 401
imp 407 83
all 408
imp 409 83
= 391 0
imp 410 411
imp 406 412
spec 173 5 255
spec 413 1 414
= 213 391
imp 416 83
all 417
imp 418 83
imp 419 83
= 213 8
imp 421 83
all 422
imp 423 83
imp 424 83
imp 425 366
spec 201 1 255
spec 426 5 427
+ 1 391
s 429
+ 430 0
= 431 429
imp 432 83
all 433
imp 434 83
+ 1 5
spec 143 436 255
+ 8 54
+ 438 0
= 439 429
imp 440 83
all 441
imp 442 83
= 431 438
imp 444 83
all 445
imp 446 83
+ 1 401
s 448
+ 449 0
+ 20 54
= 450 451
imp 452 83
all 453
imp 454 83
+ 451 0
= 456 8
imp 457 83
all 458
imp 459 83
= 450 8
imp 461 83
all 462
imp 463 83
imp 460 464
imp 455 465
+ 1 96
+ 1 467
s 468
+ 469 0
= 470 20
imp 471 83
all 472
imp 473 83
= 470 8
imp 475 83
all 476
imp 477 83
imp 92 478
imp 474 479
all 480
+ 0 54
s 436
spec 109 483 255
spec 481 482 484
spec 466 436 485
+ 483 1
= 487 482
spec 445 1 255
+ 430 1
= 490 0
+ 55 54
= 0 438
= 438 0
+ 55 1
+ 51 54
+ 495 496
+ 1 54
= 498 54
+ 54 1
= 500 54
= 497 492
imp 499 502
imp 501 503
= 498 8
+ 55 8
= 497 506
imp 505 507
imp 501 508
all 509
= 500 20
= 497 234
imp 505 512
imp 511 513
all 514
all 515
= 467 8
+ 51 96
+ 495 518
= 519 234
imp 517 520
imp 511 521
all 522
all 523
all 524
+ 55 111
+ 526 518
= 527 234
imp 228 528
imp 511 529
all 530
all 531
all 532
all 533
+ 54 224
= 535 20
+ 526 232
= 537 234
imp 228 538
imp 536 539
all 540
all 541
all 542
all 543
all 544
spec 243 54 255
spec 545 1 546
spec 534 1 547
spec 525 54 548
spec 516 54 549
spec 510 54 550
spec 504 0 551
spec 3 54 255
mp 501 552 553
spec 6 54 255
mp 499 554 555
= 54 496
= 0 495
+ 276 1
= 8 559
= 54 0
+ 559 0
= 438 562
imp 561 563
imp 560 564
= 451 11
imp 561 566
imp 40 567
all 568
spec 211 0 255
spec 210 54 570
spec 569 495 571
spec 565 496 572
= 0 559
= 559 0
add0 0
law 576
= 559 2
spec 56 0 255
refl 495
law 580
subst 578 55 0 579 581
subst 575 2 0 577 582
subst 574 495 0 583 581
mp 558 573 584
= 500 0
+ 51 1
+ 496 587
+ 1 1
= 589 1
= 588 496
imp 501 591
imp 590 592
= 500 8
+ 51 8
= 588 595
imp 594 596
imp 590 597
all 598
= 589 20
= 588 234
imp 594 601
imp 600 602
all 603
all 604
+ 54 96
= 606 8
+ 496 518
= 608 234
imp 607 609
imp 600 610
all 611
all 612
all 613
+ 51 111
+ 615 518
= 616 234
imp 228 617
imp 600 618
all 619
all 620
all 621
all 622
+ 1 224
= 624 20
+ 615 232
= 626 234
imp 228 627
imp 625 628
all 629
all 630
all 631
all 632
all 633
spec 243 1 255
spec 634 1 635
spec 623 54 636
spec 614 1 637
spec 605 1 638
spec 599 54 639
spec 593 0 640
spec 3 1 255
mp 590 641 642
mp 501 643 553
= 1 587
* 1 8
+ 646 54
= 54 647
= 1 0
+ 647 0
= 500 650
imp 649 651
imp 648 652
= 54 8
= 500 11
imp 649 655
imp 654 656
all 657
+ 54 20
= 659 11
imp 204 660
imp 654 661
all 662
all 663
spec 211 54 255
spec 664 1 665
spec 658 496 666
spec 653 587 667
= 54 54
+ 646 0
= 54 670
imp 561 671
spec 221 0 255
spec 220 54 673
spec 672 54 674
refl 54
law 676
mp 669 675 677
mp 557 668 678
= 1 670
imp 649 680
spec 220 1 673
spec 681 1 682
refl 1
law 684
mp 258 683 685
mp 645 679 686
subst 586 588 496 644 687
spec 214 1 255
subst 561 500 496 688 689
mp 557 585 690
subst 494 497 492 556 691
refl 482
law 693
subst 493 482 492 692 694
+ 492 587
= 696 492
imp 501 697
imp 501 698
= 696 506
imp 594 700
imp 501 701
all 702
= 696 234
imp 594 704
imp 511 705
all 706
all 707
+ 492 518
= 709 234
imp 607 710
imp 511 711
all 712
all 713
all 714
spec 534 54 547
spec 715 1 716
spec 708 54 717
spec 703 54 718
spec 699 0 719
mp 501 720 553
mp 501 721 553
= 483 492
+ 276 54
= 430 724
+ 724 0
= 490 726
imp 649 727
imp 725 728
= 449 8
+ 449 1
= 731 11
imp 649 732
imp 730 733
all 734
= 469 8
+ 469 20
= 737 11
imp 204 738
imp 736 739
all 740
all 741
spec 211 483 255
spec 742 1 743
spec 735 492 744
spec 729 587 745
= 430 0
+ 54 436
+ 54 429
= 749 0
+ 496 495
= 751 492
imp 501 752
imp 499 753
= 751 506
imp 594 755
imp 499 756
all 757
= 498 20
= 751 234
imp 594 760
imp 759 761
all 762
all 763
+ 55 96
+ 496 765
= 766 234
imp 607 767
imp 759 768
all 769
all 770
all 771
+ 615 765
= 773 234
imp 228 774
imp 759 775
all 776
all 777
all 778
all 779
spec 634 54 635
spec 780 54 781
spec 772 1 782
spec 764 54 783
spec 758 54 784
spec 754 0 785
mp 499 786 555
mp 501 787 553
= 436 495
= 429 0
= 749 650
imp 790 791
imp 648 792
= 448 0
+ 54 448
= 795 11
imp 794 796
imp 654 797
all 798
spec 664 436 665
spec 799 496 800
spec 793 495 801
mp 557 802 678
+ 587 495
= 804 495
imp 590 805
imp 499 806
= 589 8
= 804 506
imp 808 809
imp 499 810
all 811
= 804 234
imp 808 813
imp 759 814
all 815
all 816
+ 587 765
= 818 234
imp 517 819
imp 759 820
all 821
all 822
all 823
spec 780 1 781
spec 824 1 825
spec 817 54 826
spec 812 1 827
spec 807 0 828
mp 499 829 555
mp 590 830 642
= 5 495
+ 646 1
= 1 833
+ 833 0
= 429 835
imp 411 836
imp 834 837
= 1 8
= 401 0
= 448 11
imp 840 841
imp 839 842
all 843
= 401 11
imp 204 845
imp 839 846
all 847
all 848
spec 211 1 255
spec 849 5 850
spec 844 587 851
spec 838 495 852
mp 645 853 686
= 391 835
imp 88 855
imp 834 856
spec 849 0 850
spec 848 587 858
spec 857 495 859
mp 645 860 686
mp 558 861 584
subst 411 804 495 831 862
mp 832 854 863
subst 790 804 495 831 864
mp 789 803 865
subst 750 751 492 788 866
spec 214 436 255
subst 747 748 492 867 868
mp 723 746 869
mp 645 870 686
subst 491 696 492 722 871
subst 491 492 482 695 872
mp 488 489 873
intro 874
mp 447 486 875
= 456 391
imp 877 83
all 878
imp 879 83
imp 424 880
imp 183 881
= 97 1
imp 883 83
all 884
imp 885 83
+ 205 0
= 887 391
imp 888 83
all 889
imp 890 83
imp 92 891
imp 886 892
all 893
spec 128 0 255
spec 127 1 895
spec 894 54 896
spec 882 5 897
spec 94 0 255
spec 93 1 899
mp 145 900 255
mp 366 898 901
mp 419 902 255
mp 443 876 903
mp 435 437 904
intro 905
mp 420 428 906
mp 400 415 907
s 391
+ 909 0
= 910 1
imp 911 83
all 912
imp 913 83
imp 914 83
s 401
+ 916 0
= 917 8
imp 918 83
all 919
imp 920 83
imp 921 83
imp 922 410
spec 201 5 255
spec 923 1 924
spec 143 1 255
= 213 909
imp 927 83
all 928
imp 929 83
= 213 916
imp 931 83
all 932
imp 933 83
imp 921 424
imp 934 935
= 213 20
imp 937 83
all 938
imp 939 83
imp 92 424
imp 940 941
all 942
s 5
spec 109 54 255
spec 943 944 945
spec 936 1 946
= 213 944
spec 928 0 255
+ 54 8
= 950 0
= 0 909
= 909 0
+ 54 5
+ 54 391
= 955 0
= 955 650
imp 411 957
imp 648 958
+ 54 401
= 960 11
imp 840 961
imp 654 962
all 963
spec 664 5 665
spec 964 496 965
spec 959 495 966
mp 557 967 678
mp 832 968 863
subst 956 751 492 788 969
spec 214 5 255
subst 953 954 492 970 971
refl 944
law 973
subst 952 944 492 972 974
= 950 650
imp 88 976
imp 648 977
spec 664 0 665
spec 663 496 979
spec 978 495 980
mp 557 981 690
mp 558 982 584
subst 951 751 492 788 983
subst 951 492 944 975 984
mp 948 949 985
intro 986
mp 930 947 987
mp 914 988 255
mp 275 926 989
intro 990
mp 915 925 991
mp 395 908 992
intro 993
imp 366 649
imp 86 995
spec 173 1 255
spec 996 1 997
imp 275 83
spec 426 1 427
= 213 54
imp 1001 83
all 1002
imp 1003 83
imp 424 424
imp 1004 1005
spec 943 54 945
spec 1006 1 1007
spec 1002 1 255
= 0 54
subst 1010 54 496 690 677
mp 557 668 690
mp 645 1012 686
subst 586 588 496 644 1013
subst 586 496 54 1011 1014
mp 501 1009 1015
intro 1016
mp 1004 1008 1017
mp 275 1018 255
mp 275 926 1019
intro 1020
mp 999 1000 1021
mp 248 998 1022
mp 248 1023 1022
mp 258 255 1024
mp 145 994 1025
intro 1026
imp 390 83
imp 259 1028
mp 390 255 255
intro 1030
intro 1031
mp 1029 255 1032
intro 1033
dne 1034
mp 390 1027 1035
intro 1036
mp 259 255 255
intro 1038
intro 1039
mp 1029 255 1040
intro 1041
dne 1042
mp 259 1037 1043
intro 1044
mp 249 255 1045
intro 255
mp 145 1047 1025
intro 1048
mp 390 1049 1035
intro 1050
mp 259 1051 1043
intro 1052
mp 250 1046 1053
intro 1054
mp 253 257 1055
intro 1056
gen 1057
intro 1058
v n7
* 1060 8
+ 1061 224
* 223 8
+ 1063 111
+ 1062 1064
= 1065 0
* 225 0
+ 1067 227
+ 1060 223
* 1069 8
+ 224 111
+ 1070 1071
= 1072 0
+ 70 227
* 96 8
+ 1075 1071
+ 1075 0
= 1076 1077
refl 1074
law 1079
subst 1078 227 8 255 1080
+ 64 1071
= 1072 1082
refl 1068
law 1084
subst 1083 225 20 255 1085
subst 1073 1074 234 1081 1086
* 0 224
* 0 223
+ 96 111
+ 1089 1090
+ 1088 1091
= 0 1072
+ 1088 1089
+ 1094 1090
* 8 223
* 8 1060
+ 1096 1097
+ 1098 0
+ 1097 0
+ 1096 1100
= 1099 1101
* 20 1060
+ 1103 8
+ 1104 0
+ 1103 11
= 1105 1106
all 1107
spec 26 1088 255
spec 1108 1089 1109
spec 1102 1090 1110
+ 1094 227
+ 1098 1071
= 1113 1099
+ 224 0
+ 0 224
= 1115 1116
spec 18 111 255
spec 1117 96 1118
refl 1112
law 1120
subst 1114 227 1090 1119 1121
+ 0 1071
= 1072 1123
= 1070 0
+ 224 223
* 1126 0
+ 223 1060
* 1128 8
= 1129 0
+ 231 229
+ 1063 1061
= 1132 0
+ 1088 229
+ 1096 1061
+ 1096 0
= 1135 1136
* 1060 0
* 0 1060
= 1138 1139
spec 66 223 255
spec 1140 0 1141
refl 1134
law 1143
subst 1137 229 1089 1142 1144
+ 0 1061
= 1132 1146
= 229 1089
spec 66 224 255
spec 1148 0 1149
refl 1131
law 1151
subst 1147 231 1088 1150 1152
subst 1133 1134 1094 1145 1153
* 1128 0
+ 229 1138
= 1155 1156
+ 1060 8
* 1158 0
+ 1138 59
= 1159 1160
all 1161
spec 80 224 255
spec 1162 223 1163
spec 1157 0 1164
subst 1130 1131 1094 1154 1165
= 1070 64
+ 1060 0
+ 0 1060
= 1168 1169
spec 18 223 255
spec 1170 224 1171
refl 1067
law 1173
subst 1167 225 1126 1172 1174
subst 1125 1127 1094 1166 1175
subst 1124 1067 1094 1176 1085
subst 1073 1112 1095 1122 1177
subst 1073 1095 1092 1111 1178
subst 1093 1068 1092 1179 1085
+ 1089 111
+ 1088 96
+ 1181 1182
+ 1097 224
+ 1096 111
+ 1184 1185
= 1186 0
+ 1088 1090
+ 1089 1188
+ 1097 1136
= 1190 1101
v n8
* 20 1192
+ 1193 11
+ 1193 0
+ 8 1195
= 1194 1196
all 1197
spec 37 1089 255
spec 1198 1088 1199
spec 1191 1090 1200
+ 111 1182
+ 1089 1202
+ 224 1185
+ 1097 1204
= 1205 1100
= 1204 0
+ 1088 227
+ 1096 1071
= 1209 1136
refl 1208
law 1211
subst 1210 227 1090 1119 1212
+ 224 1136
+ 1096 1115
= 1214 1215
+ 223 11
+ 223 0
+ 8 1218
= 1217 1219
all 1220
spec 37 111 255
spec 1221 1088 1222
spec 1216 96 1223
subst 1207 1208 1188 1213 1224
refl 1203
law 1226
subst 1206 1202 1188 1225 1227
+ 1184 0
+ 1097 1115
= 1229 1230
+ 1193 8
+ 1232 0
= 1233 1194
all 1234
spec 26 1089 255
spec 1235 111 1236
spec 1231 1182 1237
subst 1187 1203 1189 1228 1238
subst 1187 1189 1092 1201 1239
+ 1181 232
+ 1184 1064
= 1242 1229
+ 0 111
= 1064 1244
refl 232
law 1246
subst 1245 231 1088 1150 1247
refl 1241
law 1249
subst 1243 232 1182 1248 1250
+ 0 1064
= 1065 1252
= 1062 1116
refl 230
law 1255
subst 1254 229 1089 1142 1256
refl 233
law 1258
subst 1253 230 1181 1257 1259
subst 1066 1241 1183 1251 1260
subst 1066 1183 1092 1240 1261
subst 1066 1092 1068 1180 1262
subst 1066 1068 234 1087 1263
intro 1264
intro 1265
gen 1266
gen 1267
gen 1268
gen 1269
gen 1270
gen 1271
gen 1272
mp 244 1059 1273
intro 1274
* 1 96
+ 1276 8
= 0 1277
= 1277 0
spec 6 0 255
= 1277 16
spec 52 20 255
refl 217
law 1283
subst 1281 216 1 1282 1284
subst 1279 5 0 1280 1285
subst 1278 217 0 1286 1284
subst 204 0 217 1287 255
intro 1288
gen 1289
gen 1290
gen 1291
mp 222 1275 1292
intro 1293
= 9 0
spec 18 0 255
spec 17 54 1296
s 2
+ 8 1
s 1299
= 1300 147
refl 1298
law 1302
subst 1301 2 0 577 1303
addS 0 1
law 1305
subst 494 1298 147 1304 1306
subst 493 482 147 1307 694
subst 1295 482 213 1297 1308
gen 1309
mp 215 1294 1310
intro 1311
= 227 0
+ 8 20
+ 20 96
= 1315 28
refl 1314
law 1317
subst 1316 20 0 255 1318
+ 0 96
= 227 1320
refl 205
law 1322
subst 1321 96 8 255 1323
subst 1313 1314 11 1319 1324
intro 1325
intro 1326
gen 1327
gen 1328
gen 1329
gen 1330
mp 212 1312 1331
intro 1332
imp 158 83
spec 197 0 255
spec 196 8 1335
mp 1334 1336 255
mp 166 255 1337
intro 1338
dne 1339
intro 1340
gen 1341
gen 1342
mp 202 1333 1343
intro 1344
imp 188 83
spec 169 0 255
spec 168 8 1347
imp 105 83
= 11 96
imp 1350 83
all 1351
imp 1352 83
imp 1349 1353
spec 160 8 255
spec 1354 0 1355
mp 154 1356 255
mp 158 1348 1357
imp 204 105
spec 94 8 255
spec 1359 0 1360
refl 0
law 1362
subst 188 0 8 255 1363
mp 88 1361 1364
mp 92 255 1365
intro 1366
mp 1346 1358 1367
intro 1368
gen 1369
gen 1370
mp 198 1345 1371
intro 1372
mp 179 255 255
intro 1374
intro 1375
mp 186 255 1376
intro 1377
dne 1378
spec 86 8 255
mp 178 1379 1380
= 0 391
refl 5
law 1383
subst 1382 5 0 1280 1384
subst 88 5 8 1381 1385
intro 1386
gen 1387
gen 1388
mp 191 1373 1389
intro 1390
= 131 20
imp 1392 83
all 1393
imp 1394 83
spec 143 8 255
= 334 20
imp 1397 83
all 1398
imp 1399 83
= 334 8
imp 1401 83
all 1402
imp 1403 83
imp 92 1404
imp 1400 1405
+ 335 0
= 1407 20
imp 1408 83
all 1409
imp 1410 83
= 1407 8
imp 1412 83
all 1413
imp 1414 83
imp 92 1415
imp 1411 1416
all 1417
spec 109 9 255
spec 1418 0 1419
spec 1406 8 1420
imp 204 83
imp 1422 1404
imp 105 1423
spec 169 8 255
spec 1424 0 1425
mp 92 1426 255
mp 162 1427 255
mp 166 1421 1428
mp 158 1429 255
mp 1395 1396 1430
intro 1431
dne 1432
intro 1433
intro 1434
gen 1435
gen 1436
mp 174 1391 1437
intro 1438
spec 152 0 255
mp 146 1440 255
= 1407 96
imp 1442 83
all 1443
imp 1444 83
spec 1443 0 255
+ 335 8
= 1447 0
= 0 96
= 0 117
refl 119
law 1451
subst 1450 119 20 255 1452
refl 20
law 1454
subst 1449 20 119 1453 1455
= 1447 112
= 0 20
refl 8
law 1459
subst 1458 8 147 255 1460
+ 54 1320
+ 96 147
+ 111 9
= 0 1464
= 1464 0
+ 96 213
+ 111 950
= 1468 0
+ 54 97
+ 111 8
+ 54 1471
= 1472 213
= 112 1244
spec 18 96 255
spec 1474 0 1475
refl 1470
law 1477
subst 1473 97 1320 1476 1478
+ 111 213
+ 54 112
= 1480 1481
+ 224 11
+ 8 1115
= 1483 1484
all 1485
spec 37 96 255
spec 1486 54 1487
spec 1482 0 1488
subst 1469 1470 1462 1479 1489
= 1464 112
refl 1463
law 1492
subst 1491 147 213 1309 1493
subst 1466 1467 1462 1490 1494
subst 1465 1463 1462 1495 1493
+ 606 0
+ 54 111
+ 1498 8
= 1499 0
+ 1498 0
= 1501 1481
+ 950 0
+ 54 11
= 1503 1504
all 1505
spec 26 54 255
spec 1506 96 1507
spec 1502 0 1508
subst 1500 1470 1462 1479 1509
= 1447 16
= 335 0
+ 96 54
spec 1474 54 1475
+ 111 54
= 0 1515
= 1515 0
+ 96 1
s 1518
+ 111 1
s 1520
= 1521 147
add0 96
law 1523
refl 1519
law 1525
subst 1522 1518 96 1524 1526
addS 96 1
law 1528
subst 1517 1519 333 1527 1529
refl 1513
law 1531
subst 1516 1513 333 1530 1532
subst 1512 1513 606 1514 1533
refl 334
law 1535
subst 1511 333 606 1534 1536
subst 1448 1497 1462 1510 1537
subst 1448 1462 1463 1496 1538
subst 1457 147 8 1461 1539
subst 1448 119 20 1456 1540
mp 1397 1446 1541
intro 1542
mp 1445 255 1543
intro 1544
gen 1545
mp 150 1441 1546
intro 1547
dne 1548
mp 1400 255 1549
intro 1550
= 96 0
= 96 97
subst 188 0 1 255 1363
= 0 1518
+ 20 1
add0 20
law 1557
refl 1556
law 1559
subst 1555 1556 20 1558 1560
subst 1553 1 0 1554 1561
subst 1552 28 8 255 1562
mp 40 255 1563
intro 1564
dne 1565
mp 1400 255 1566
intro 1567
mp 146 1551 1568
intro 1569
dne 1570
mp 1400 255 1571
intro 1572
gen 1573
mp 91 255 1574
intro 1575
dne 1576
intro 1577
intro 1578
gen 1579
gen 1580
mp 170 1439 1581
intro 1582
= 11 130
imp 1584 83
all 1585
imp 1586 83
imp 199 1587
all 1588
imp 160 1589
all 1590
imp 86 83
imp 1592 366
all 1593
ind 160
spec 86 0 255
mp 86 255 1596
intro 1597
dne 1598
intro 1599
gen 1600
mp 1594 1595 1601
= 28 333
imp 1603 83
all 1604
imp 1605 83
= 11 335
imp 1607 83
all 1608
imp 1609 83
spec 137 0 255
spec 136 20 1611
= 112 8
imp 1613 83
all 1614
imp 1615 83
imp 1616 83
= 11 111
imp 1618 83
all 1619
imp 1620 83
imp 1617 1621
spec 1622 0 255
= 1407 9
imp 1624 83
all 1625
imp 1626 83
imp 1616 1627
spec 137 20 255
spec 1628 0 1629
mp 105 1630 255
subst 1415 147 8 1461 1631
mp 1400 255 1632
intro 1633
mp 1349 1623 1634
mp 1353 1612 1635
subst 1610 147 8 1461 1636
mp 1606 255 1637
intro 1638
gen 1639
mp 150 1441 1640
intro 1641
dne 1642
mp 1587 255 1643
intro 1644
= 11 333
imp 1646 83
all 1647
imp 1648 83
spec 86 9 255
subst 1649 1 0 1554 1650
mp 1587 255 1651
intro 1652
mp 146 1645 1653
intro 1654
dne 1655
intro 1656
gen 1657
intro 1658
gen 1659
mp 1591 1602 1660
mp 161 1583 1661
intro 1662
= 147 1
imp 1664 83
= 9 147
imp 1666 83
all 1667
imp 1668 83
imp 1665 1669
imp 152 1670
all 1671
= 1 147
imp 1673 83
all 1674
imp 1675 83
imp 260 1676
ind 152
mp 258 255 685
intro 1679
dne 1680
intro 1681
mp 1677 1678 1682
= 147 147
spec 1667 0 255
refl 147
law 1686
mp 1684 1685 1687
intro 1688
intro 1689
intro 1690
gen 1691
mp 1672 1683 1692
mp 153 1663 1693
intro 1694
nz 0
law 1696
+ 8 147
= 1698 1299
+ 0 9
= 1700 2
= 9 1
imp 1701 1702
+ 0 130
= 1704 16
= 130 8
imp 1705 1706
all 1707
spec 49 147 255
spec 1708 1 1709
spec 1703 8 1710
+ 20 9
= 1712 0
+ 130 8
= 1714 0
= 0 1556
add0 8
law 1717
refl 1299
law 1719
subst 1716 1299 8 1718 1720
subst 1715 8 1299 1721 255
+ 54 16
= 0 1714
+ 659 8
= 1725 0
+ 54 21
= 1727 213
= 28 45
spec 18 8 255
spec 1729 0 1730
refl 1504
law 1732
subst 1728 11 16 1731 1733
+ 659 0
+ 54 28
= 1735 1736
spec 1506 8 1507
spec 1737 0 1738
subst 1726 1504 1723 1734 1739
= 1714 16
= 130 0
spec 1729 54 1730
= 0 451
= 451 0
s 1556
= 1746 147
refl 1300
law 1748
subst 1747 1299 8 1718 1749
addS 8 1
law 1751
subst 1745 1300 9 1750 1752
refl 438
law 1754
subst 1744 438 9 1753 1755
subst 1742 438 950 1743 1756
refl 10
law 1758
subst 1741 9 950 1757 1759
subst 1715 1503 1723 1740 1760
subst 1724 10 1723 1761 1759
+ 8 213
+ 20 950
= 1764 0
+ 20 213
= 1766 1736
+ 96 11
+ 8 97
= 1768 1769
all 1770
spec 37 8 255
spec 1771 54 1772
spec 1767 0 1773
subst 1765 1504 1723 1734 1774
= 1712 28
refl 1698
law 1777
subst 1776 147 213 1309 1778
subst 1713 1763 1723 1775 1779
subst 1713 1723 10 1762 1780
subst 1713 10 1299 1722 1781
mp 1699 1711 1782
mp 1664 1697 1783
mp 83 255 1784
intro 1785
gen 1786
mp 141 255 1787
intro 1788
dne 1789
intro 1790
gen 1791
mp 144 1695 1792
intro 1793
= 334 130
imp 1795 83
all 1796
imp 1797 83
spec 1796 0 255
+ 333 8
= 1800 147
= 0 119
refl 28
law 1803
subst 1802 28 8 255 1804
subst 1458 8 28 1805 1460
= 1800 0
+ 54 45
s 28
s 119
= 0 1810
= 1810 0
+ 45 54
+ 8 96
+ 1814 54
= 1815 0
+ 0 659
= 1763 1504
spec 37 0 255
spec 36 54 1819
spec 1818 20 1820
+ 0 451
+ 8 1513
= 1823 11
= 97 1320
spec 18 20 255
spec 1825 54 1826
refl 1822
law 1828
subst 1824 451 659 1827 1829
+ 1814 0
= 1831 1769
spec 26 0 255
spec 25 20 1833
spec 1832 54 1834
subst 1816 1822 1817 1830 1835
subst 1816 1817 1808 1821 1836
s 45
= 0 1815
+ 45 1
s 1840
+ 1814 1
s 1842
= 1843 147
add0 45
law 1845
refl 1841
law 1847
subst 1844 1840 45 1846 1848
addS 45 1
law 1850
subst 1816 1841 1838 1849 1851
refl 1813
law 1853
subst 1839 1813 1838 1852 1854
= 1810 147
spec 1825 0 1826
refl 1809
law 1858
subst 1856 28 45 1857 1859
subst 1812 1838 1813 1855 1860
subst 1812 1813 1808 1837 1861
subst 1811 1809 1808 1862 1859
+ 606 8
= 1864 0
+ 54 119
= 1866 213
refl 1736
law 1868
subst 1867 28 45 1857 1869
= 1497 1470
spec 1506 20 1507
spec 1871 0 1872
subst 1865 1736 1808 1870 1873
= 1800 16
= 333 0
= 0 1513
= 1513 0
= 1519 147
refl 1746
law 1880
subst 1879 1556 20 1558 1881
addS 20 1
law 1883
subst 1878 1746 130 1882 1884
refl 451
law 1886
subst 1877 451 130 1885 1887
subst 1876 451 659 1827 1888
refl 131
law 1890
subst 1875 130 659 1889 1891
subst 1807 1735 1808 1874 1892
subst 1807 1808 1809 1863 1893
subst 1801 28 8 1806 1894
mp 132 1799 1895
intro 1896
mp 1798 255 1897
intro 1898
gen 1899
mp 91 255 1900
intro 1901
dne 1902
intro 1903
gen 1904
gen 1905
mp 138 1794 1906
intro 1907
+ 224 96
+ 1909 0
= 1910 117
imp 1911 83
all 1912
imp 1913 83
+ 223 111
+ 1915 0
= 1916 1909
imp 1917 83
all 1918
imp 1919 83
+ 1909 11
= 1921 117
spec 1918 11 255
+ 1915 21
= 1924 1320
+ 224 8
= 0 224
+ 223 20
= 0 1928
refl 1926
law 1930
subst 1929 1926 111 255 1931
refl 111
law 1933
subst 1927 111 1926 1932 1934
+ 1928 0
= 1924 1936
= 0 1471
refl 97
law 1939
subst 1938 97 20 255 1940
subst 1449 20 97 1941 1455
= 1924 0
+ 96 224
+ 8 1944
+ 0 1945
+ 1926 97
+ 1928 1471
= 0 1948
= 1948 0
+ 8 224
+ 1951 1320
+ 20 223
+ 8 111
+ 1953 1954
= 1955 0
+ 0 1944
+ 8 1957
spec 1771 0 1772
spec 35 1944 1959
+ 224 1320
+ 8 1961
+ 223 1954
+ 20 1963
= 1964 28
= 1963 0
+ 0 1909
+ 8 1915
= 1968 11
+ 0 223
= 1218 1970
spec 18 224 255
spec 1971 96 1972
refl 1967
law 1974
subst 1969 1909 1944 1973 1975
+ 1060 11
+ 8 1168
= 1977 1978
all 1979
spec 37 224 255
spec 1980 0 1981
spec 1220 96 1982
subst 1966 1967 1957 1976 1983
refl 1962
law 1985
subst 1965 1961 1957 1984 1986
+ 1953 0
+ 20 1218
= 1988 1989
+ 119 0
= 1991 1768
all 1992
spec 26 8 255
spec 1993 224 1994
spec 1990 1320 1995
subst 1956 1962 1958 1987 1996
subst 1956 1958 1946 1960 1997
+ 1951 97
+ 1953 1471
= 2000 1988
refl 1999
law 2002
subst 2001 97 1320 1476 2003
+ 0 1471
= 1948 2005
spec 1971 8 1972
refl 1947
law 2008
subst 2006 1926 1951 2007 2009
subst 1950 1999 1952 2004 2010
subst 1950 1952 1946 1998 2011
subst 1949 1947 1946 2012 2009
+ 1944 16
+ 111 223
+ 2015 1314
= 2016 0
+ 0 1951
+ 96 2018
+ 8 1953
+ 111 2020
= 2021 0
+ 96 1951
+ 0 2023
+ 111 1953
+ 8 2025
= 2026 11
+ 111 28
+ 20 112
= 2028 2029
spec 1486 8 1487
spec 2030 224 2031
refl 2024
law 2033
subst 2027 2023 1945 2032 2034
+ 111 11
+ 8 112
= 2036 2037
spec 1486 0 1487
spec 2038 1951 2039
subst 2022 2024 1946 2035 2040
+ 224 16
+ 96 2042
+ 223 1314
+ 111 2044
= 2045 112
= 2044 0
+ 0 1926
+ 8 1928
= 2049 11
refl 2048
law 2051
subst 2050 1926 1951 2007 2052
spec 1220 8 1982
subst 2047 2048 2018 2053 2054
refl 2043
law 2056
subst 2046 2042 2018 2055 2057
+ 2015 0
+ 111 1218
= 2059 2060
+ 1926 0
= 2062 1483
all 2063
spec 26 96 255
spec 2064 224 2065
spec 2061 16 2066
subst 2017 2043 2019 2058 2067
subst 2017 2019 1946 2041 2068
+ 1944 11
+ 2015 21
= 2071 2059
refl 2070
law 2073
subst 2072 11 16 1731 2074
+ 0 21
= 1924 2076
refl 1921
law 2078
subst 2077 1909 1944 1973 2079
subst 1943 2070 2014 2075 2080
subst 1943 2014 1946 2069 2081
subst 1943 1946 1947 2013 2082
subst 1937 97 20 1942 2083
subst 1925 1926 111 1935 2084
mp 1922 1923 2085
intro 2086
mp 1920 255 2087
intro 2088
gen 2089
mp 100 255 2090
intro 2091
dne 2092
mp 1914 255 2093
intro 2094
gen 2095
mp 115 255 2096
intro 2097
dne 2098
intro 2099
intro 2100
gen 2101
gen 2102
gen 2103
gen 2104
mp 129 1908 2105
intro 2106
= 112 20
imp 2108 83
all 2109
imp 2110 83
= 1115 96
imp 2112 83
all 2113
imp 2114 83
= 2036 20
spec 2113 11 255
+ 224 21
= 2118 0
= 2118 16
= 0 111
+ 224 20
= 0 2122
refl 1471
law 2124
subst 2123 1471 96 255 2125
refl 96
law 2127
subst 2121 96 1471 2126 2128
+ 0 1954
+ 1471 0
+ 2122 8
= 0 2132
= 2132 0
+ 1954 0
+ 20 224
+ 2136 8
= 2137 0
+ 8 1244
spec 35 111 1959
+ 20 1926
= 2141 28
spec 1117 0 1118
refl 2037
law 2144
subst 2142 112 1244 2143 2145
+ 2136 0
+ 20 1115
= 2147 2148
spec 1993 111 1994
spec 2149 0 2150
subst 2138 2037 2139 2146 2151
subst 2138 2139 2130 2140 2152
= 2132 16
spec 1117 8 1118
refl 2131
law 2156
subst 2154 1471 1954 2155 2157
subst 2134 2135 2130 2153 2158
subst 2133 2131 2130 2159 2157
+ 111 16
+ 224 1314
= 2162 0
+ 8 2122
= 2164 11
refl 2005
law 2166
subst 2165 1471 1954 2155 2167
spec 1221 0 1222
spec 1485 8 2169
subst 2163 2005 2130 2168 2170
= 2118 1115
refl 2036
law 2173
subst 2172 11 16 1731 2174
subst 2119 2161 2130 2171 2175
subst 2119 2130 2131 2160 2176
subst 2120 1471 96 2129 2177
subst 2119 97 20 1942 2178
mp 2116 2117 2179
intro 2180
mp 2115 255 2181
intro 2182
gen 2183
mp 100 255 2184
intro 2185
dne 2186
mp 2111 255 2187
intro 2188
gen 2189
mp 100 255 2190
intro 2191
dne 2192
intro 2193
intro 2194
gen 2195
gen 2196
gen 2197
mp 110 2107 2198
intro 2199
= 1299 0
spec 90 1 255
= 1556 0
subst 2203 8 0 255 1718
mp 2201 2202 2204
intro 2205
intro 2206
gen 2207
gen 2208
mp 95 2200 2209
intro 2210
spec 84 0 255
mp 6 2212 1280
intro 2213
gen 2214
mp 87 2211 2215
intro 2216
* 205 8
= 2218 0
* 0 21
* 8 205
= 2221 0
* 0 20
+ 2223 64
* 8 96
* 8 20
+ 2225 2226
= 2227 0
+ 70 64
+ 1075 2226
= 2230 1077
spec 66 0 255
spec 65 8 2232
refl 2229
law 2234
subst 2231 64 59 2233 2235
+ 0 2226
= 2227 2237
spec 65 20 2232
refl 2224
law 2240
subst 2238 2223 70 2239 2241
subst 2228 2229 77 2236 2242
* 8 97
+ 2225 59
= 2244 2245
spec 74 0 255
spec 73 20 2247
spec 2246 8 2248
subst 2222 2224 77 2243 2249
* 205 0
* 0 205
= 2251 2252
spec 66 21 255
spec 2253 0 2254
subst 2219 2220 77 2250 2255
gen 2256
gen 2257
gen 2258
mp 81 2217 2259
intro 2260
* 20 1698
* 20 147
+ 69 2263
= 2262 2264
imp 72 2265
all 2266
* 8 2
* 8 1
+ 59 2269
= 2268 2270
ind 72
* 20 1299
= 2273 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2277 2278
* 20 1
= 0 2280
mul0 8
law 2282
refl 2269
law 2284
subst 2281 2269 1 2283 2285
refl 2276
law 2287
subst 2279 1 2269 2286 2288
= 0 2277
add0 59
law 2291
subst 2290 2276 59 2292 2288
subst 2275 2276 2270 2289 2293
= 2273 70
refl 2268
law 2296
subst 2295 2 0 577 2297
subst 2274 59 2270 2294 2298
mp 2271 2272 2299
* 96 1712
= 2301 0
* 20 12
s 21
* 96 2304
= 2305 0
+ 68 20
* 96 21
+ 2308 96
= 2309 0
+ 71 20
* 96 20
+ 2312 1075
+ 2313 96
= 2314 0
+ 70 20
+ 69 2316
+ 1075 96
+ 2312 2318
+ 2312 0
= 2319 2320
* 96 9
= 0 2322
mulS 20 0
law 2324
refl 2263
law 2326
subst 2323 2263 2316 2325 2327
refl 2317
law 2329
subst 2321 2316 2263 2328 2330
+ 2313 0
+ 2312 1077
= 2332 2333
* 111 96
+ 2335 8
+ 2336 0
+ 2335 11
= 2337 2338
all 2339
spec 26 69 255
spec 2340 70 2341
spec 2334 20 2342
subst 2315 2317 2264 2331 2343
= 2309 1320
refl 2307
law 2346
subst 2345 68 71 255 2347
subst 2310 2311 2264 2344 2348
mulS 20 11
law 2350
subst 2306 2307 2264 2349 2351
* 96 0
= 2301 2353
addS 8 0
law 2355
refl 2262
law 2357
subst 2354 1698 12 2356 2358
subst 2302 2303 2264 2352 2359
intro 2360
gen 2361
mp 2267 2300 2362
gen 2363
gen 2364
mp 75 2261 2365
intro 2366
* 8 147
* 147 8
= 2368 2369
imp 65 2370
all 2371
* 0 1
= 2373 51
ind 65
= 2269 0
= 0 646
spec 52 0 255
refl 51
law 2379
subst 2377 51 1 2378 2380
mul0 0
law 2382
subst 2376 1 51 2381 2383
mp 2374 2375 2384
* 20 9
= 2386 0
+ 59 8
+ 69 20
= 2389 0
+ 64 8
* 9 20
= 0 2392
spec 62 0 255
spec 61 8 2394
refl 2369
law 2396
subst 2393 2369 2391 2395 2397
= 2389 45
refl 2388
law 2400
subst 2399 59 64 255 2401
subst 2390 2391 2369 2398 2402
mulS 8 0
law 2404
subst 2387 2388 2369 2403 2405
intro 2406
gen 2407
mp 2372 2385 2408
gen 2409
mp 67 2367 2410
intro 2411
* 9 147
+ 2368 147
= 2413 2414
imp 61 2415
all 2416
* 147 1
+ 2373 1
= 2418 2419
ind 61
* 9 1
= 2422 0
+ 2269 1
= 0 2424
add0 2373
law 2426
refl 2419
law 2428
subst 2425 2419 2373 2427 2429
= 0 2269
refl 2373
law 2432
subst 2431 2373 1 2383 2433
subst 649 2373 2419 2430 2434
mul0 147
law 2436
subst 2423 1 2419 2435 2437
mp 2420 2421 2438
* 130 9
= 2440 0
+ 58 9
* 130 8
+ 2443 130
= 2444 0
+ 60 9
+ 69 8
+ 2447 130
= 2448 0
+ 60 8
s 2450
+ 2447 20
s 2452
= 2453 0
+ 2388 0
s 2455
+ 2389 8
s 2457
= 2458 0
+ 2388 147
+ 2389 9
= 2461 1700
= 0 2386
refl 2368
law 2464
subst 2463 2368 2388 2405 2465
refl 2460
law 2467
subst 2462 2388 2368 2466 2468
= 0 2461
addS 2388 0
law 2471
subst 2470 2460 2456 2472 2468
subst 2459 2460 2414 2469 2473
= 2453 147
+ 2447 0
+ 2278 8
= 2476 2477
+ 2312 8
+ 2479 0
+ 2320 8
= 2480 2481
all 2482
spec 32 59 255
spec 2483 0 2484
spec 2478 8 2485
refl 2451
law 2487
subst 2475 2450 2455 2486 2488
subst 2454 2456 2414 2474 2489
addS 60 8
law 2491
subst 2449 2451 2414 2490 2492
= 2444 1704
refl 2442
law 2495
subst 2494 58 60 255 2496
subst 2445 2446 2414 2493 2497
mulS 9 0
law 2499
subst 2441 2442 2414 2498 2500
intro 2501
gen 2502
mp 2417 2439 2503
gen 2504
mp 63 2412 2505
intro 2506
* 54 147
= 2508 147
imp 56 2509
all 2510
* 54 1
= 2512 1
ind 56
mul0 54
law 2515
mp 2513 2514 2516
* 54 9
= 2518 0
= 724 0
s 495
s 559
= 2522 0
s 55
= 277 147
refl 2524
law 2526
subst 2525 55 0 255 2527
= 2522 147
add0 55
law 2530
refl 2521
law 2532
subst 2529 495 55 2531 2533
subst 2523 2524 147 2528 2534
addS 55 1
law 2536
subst 2520 2521 147 2535 2537
mulS 54 0
law 2539
subst 2519 492 147 2538 2540
intro 2541
gen 2542
mp 2511 2517 2543
mp 57 2507 2544
intro 2545
* 1 147
= 2547 1
imp 52 2548
all 2549
* 1 1
= 2551 1
ind 52
mul0 1
law 2554
mp 2552 2553 2555
* 1 9
= 2557 0
= 833 0
add0 51
law 2560
subst 2559 51 1 255 2561
mulS 1 0
law 2563
subst 2558 587 1 2562 2564
intro 2565
gen 2566
mp 2550 2556 2567
mp 53 2546 2568
intro 2569
= 97 28
= 96 20
imp 2571 2572
= 112 11
= 111 8
imp 2574 2575
all 2576
spec 43 20 255
spec 2577 8 2578
spec 2573 0 2579
= 119 0
= 1814 0
spec 17 8 1296
subst 2582 16 11 2583 255
subst 2581 45 11 2584 1857
mp 39 2580 2585
intro 2586
gen 2587
gen 2588
gen 2589
mp 50 2570 2590
intro 2591
+ 20 147
= 2593 1698
imp 2594 40
imp 41 2595
all 2596
= 1299 2
imp 2598 88
ind 41
subst 2203 2 0 577 255
subst 204 1299 0 2601 1721
intro 2602
mp 2599 2600 2603
= 1809 12
inj 28 11
law 2606
+ 96 9
= 2608 0
subst 2609 1698 12 2356 255
= 0 2608
addS 20 0
law 2612
refl 2593
law 2614
subst 2611 2593 1809 2613 2615
subst 1812 2593 12 2610 2616
mp 2605 2607 2617
mp 39 255 2618
intro 2619
intro 2620
gen 2621
mp 2597 2604 2622
gen 2623
gen 2624
mp 44 2592 2625
intro 2626
+ 96 21
= 2628 0
+ 205 8
= 2630 0
+ 1314 0
+ 1315 0
+ 20 97
= 2633 2634
spec 1993 20 1994
spec 2635 0 2636
= 2630 16
spec 1825 8 1826
refl 22
law 2640
subst 2638 21 1314 2639 2641
subst 2631 2632 34 2637 2642
= 0 2630
+ 96 28
= 887 2645
= 2131 2036
all 2647
spec 26 20 255
spec 2648 8 2649
spec 2646 0 2650
subst 2644 22 23 2651 2641
subst 2629 22 34 2643 2652
gen 2653
gen 2654
gen 2655
mp 38 2627 2656
intro 2657
+ 20 16
+ 119 20
= 0 2660
spec 2648 0 2649
spec 1992 8 2662
refl 29
law 2664
subst 2661 29 2659 2663 2665
= 2628 97
refl 23
law 2668
subst 2667 11 16 1731 2669
subst 2629 2659 29 2666 2670
subst 2631 23 29 2671 2651
gen 2672
gen 2673
gen 2674
mp 33 2658 2675
intro 2676
+ 21 147
+ 20 1698
= 2678 2679
imp 24 2680
all 2681
+ 11 1
+ 8 2
= 2683 2684
ind 24
+ 21 1
= 2687 0
= 21 28
= 0 1299
refl 2
law 2691
subst 2690 2 0 577 2692
refl 11
law 2694
subst 2689 0 2 2693 2695
add0 11
law 2697
subst 2688 11 2684 2696 2698
mp 2685 2686 2699
+ 205 9
= 2701 0
s 22
s 2630
= 2704 0
s 23
s 2628
= 2707 0
+ 20 12
+ 96 2304
= 2710 97
= 0 1712
subst 2712 1698 12 2356 1778
refl 2709
law 2714
subst 2711 12 1698 2713 2715
= 0 2710
addS 20 11
law 2718
subst 2717 2709 2706 2719 2715
subst 2708 2709 2679 2716 2720
= 2704 147
refl 2703
law 2723
subst 2722 22 23 255 2724
subst 2705 2706 2679 2721 2725
addS 21 0
law 2727
subst 2702 2703 2679 2726 2728
intro 2729
gen 2730
mp 2682 2700 2731
gen 2732
gen 2733
mp 27 2677 2734
intro 2735
+ 147 8
= 1698 2737
imp 17 2738
all 2739
= 2 5
ind 17
subst 2201 0 5 1385 577
mp 2741 2742 2743
= 2304 0
s 16
+ 9 20
= 0 2747
spec 14 0 255
spec 13 8 2749
refl 2737
law 2751
subst 2748 2737 2746 2750 2752
= 2304 147
refl 12
law 2755
subst 2754 11 16 255 2756
subst 2745 2746 2737 2753 2757
subst 1713 12 2737 2758 2356
intro 2759
gen 2760
mp 2740 2744 2761
gen 2762
mp 19 2736 2763
intro 2764
+ 9 147
s 1698
= 2766 2767
imp 13 2768
all 2769
+ 147 1
= 2771 1298
ind 13
+ 9 1
= 2774 0
subst 1666 0 2 2693 1687
add0 147
law 2777
subst 2775 147 1298 2776 2778
mp 2772 2773 2779
+ 130 9
= 2781 0
s 10
s 1714
= 2784 0
s 12
s 2304
= 2787 147
refl 2786
law 2789
subst 2788 12 1698 2713 2790
= 2784 147
refl 2783
law 2793
subst 2792 10 12 255 2794
subst 2785 2786 2767 2791 2795
addS 9 0
law 2797
subst 2782 2783 2767 2796 2798
intro 2799
gen 2800
mp 2770 2780 2801
gen 2802
mp 15 2765 2803
intro 2804
+ 1 147
= 2806 147
imp 6 2807
all 2808
ind 6
add0 1
law 2811
mp 590 2810 2812
+ 1 9
= 2814 0
= 909 147
subst 2816 5 0 255 974
addS 1 0
law 2818
subst 2815 944 147 2817 2819
intro 2820
gen 2821
mp 2809 2813 2822
mp 7 2805 2823
intro 2824
gen 577
mp 4 2825 2826"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((0 = 0) → (n0 = 0)) → ((((0 = 0) → False) → (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = 0) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = 0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n2 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n0 = (Nat.succ n1))))) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((0 = 0) → (n0 = 0)) ∧ (((0 = 0) → False) → (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ 0))) → (n1 = 0)) ∧ (((0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = 0)) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ ((∃ n3 : Nat, ((n2 + n3) = 0)) ∧ (∃ n3 : Nat, (((Nat.succ 0) + n3) = (n2 * (Nat.succ (Nat.succ 0)))))))))))) → (n0 = (Nat.succ n1)))))) → (n0 = 0))) :=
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
