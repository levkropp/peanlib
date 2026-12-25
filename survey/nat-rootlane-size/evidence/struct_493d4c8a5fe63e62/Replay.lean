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
bot
imp 2 3
s 1
s 5
v n0
+ 6 7
* 5 0
s 9
= 8 10
imp 11 3
all 12
imp 13 3
v n2
* 7 10
+ 16 5
= 15 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 14 22
imp 23 3
s 15
+ 25 7
v n8
= 26 27
imp 28 3
all 29
imp 30 3
s 0
+ 32 7
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 7 36
+ 42 0
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
* 0 6
s 51
+ 52 7
s 25
* 54 34
s 55
= 53 56
imp 57 3
all 58
imp 59 3
* 7 56
+ 61 51
= 41 62
imp 63 3
all 64
imp 65 3
imp 66 3
imp 60 67
imp 68 3
imp 50 69
imp 31 70
all 71
all 72
v n5
s 74
+ 75 7
v n6
s 77
* 78 0
s 79
= 76 80
imp 81 3
all 82
imp 83 3
* 7 80
+ 85 74
= 15 86
imp 87 3
all 88
imp 89 3
imp 90 3
imp 84 91
imp 92 3
imp 93 3
imp 73 94
imp 95 3
imp 96 3
imp 24 97
imp 98 3
imp 99 3
all 100
imp 101 3
imp 102 3
all 103
imp 104 3
* 41 15
= 106 1
imp 107 2
imp 107 3
= 8 5
imp 110 3
all 111
imp 112 3
= 7 1
imp 113 114
* 74 34
= 116 1
imp 117 114
= 8 6
imp 119 3
all 120
imp 121 3
+ 5 7
* 77 41
= 123 124
imp 125 3
all 126
imp 127 3
= 26 77
imp 129 3
all 130
imp 131 3
imp 132 70
all 133
all 134
s 34
+ 136 7
s 41
* 138 0
s 139
= 137 140
imp 141 3
all 142
imp 143 3
* 7 140
+ 145 34
= 15 146
imp 147 3
all 148
imp 149 3
imp 150 3
imp 144 151
imp 152 3
imp 153 3
imp 135 154
imp 155 3
imp 156 3
imp 24 157
imp 158 3
imp 159 3
all 160
imp 161 3
imp 162 3
all 163
imp 164 3
+ 0 7
v n7
* 167 74
= 166 168
imp 169 3
all 170
imp 171 3
s 168
+ 173 7
= 174 51
imp 175 3
all 176
imp 177 3
imp 178 3
imp 172 179
imp 180 3
imp 181 3
imp 165 182
imp 183 3
imp 184 3
all 185
imp 186 3
imp 128 187
imp 122 188
imp 189 3
imp 118 190
imp 191 3
imp 192 3
imp 115 193
imp 194 3
s 7
= 15 196
imp 195 197
all 198
imp 109 199
imp 200 3
imp 108 201
imp 202 3
= 41 1
imp 204 114
imp 204 3
= 74 1
imp 207 114
= 123 77
imp 209 3
all 210
imp 211 3
= 166 167
imp 213 3
all 214
imp 215 3
s 167
+ 217 7
= 218 51
imp 219 3
all 220
imp 221 3
imp 222 3
imp 216 223
imp 224 3
imp 225 3
imp 165 226
imp 227 3
imp 228 3
all 229
imp 230 3
imp 212 231
imp 122 232
imp 233 3
imp 208 234
imp 235 3
imp 236 3
imp 115 237
imp 238 3
= 0 196
imp 239 240
all 241
imp 206 242
imp 243 3
imp 205 244
imp 245 3
+ 7 34
= 0 247
imp 246 248
imp 203 249
imp 105 250
all 251
all 252
all 253
imp 4 254
all 255
all 256"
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
s 309
= 169 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 416
all 1654
all 1655
s 531
* 1657 5
s 1658
= 330 1659
imp 1660 89
all 1661
imp 1662 89
* 1 1659
+ 1664 112
= 17 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1663 1670
imp 1671 89
imp 1672 89
imp 1656 1673
imp 1674 89
imp 1675 89
imp 232 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
= 1 355
imp 1684 1685
imp 1374 1686
all 1687
all 1688
all 1689
all 1690
imp 359 383
imp 204 1692
all 1693
all 1694
all 1695
all 587
all 1697
all 1698
all 1699
= 193 0
imp 391 1701
= 1307 0
imp 1703 1701
* 17 112
= 304 1705
imp 1706 89
all 1707
imp 1708 89
imp 752 416
all 1710
all 1711
imp 1712 772
imp 1713 89
imp 1714 89
imp 232 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
* 112 127
= 8 1724
imp 1725 89
all 1726
imp 1727 89
s 1724
+ 1729 1
= 1730 452
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
imp 1723 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1709 1743
imp 383 1744
imp 1745 89
imp 1704 1746
imp 1747 89
imp 1748 89
imp 1702 1749
imp 1750 89
imp 473 1751
imp 387 1752
imp 383 1753
all 1754
all 1755
all 1756
* 5 216
s 1758
+ 1759 1
= 1760 258
imp 1761 89
all 1762
imp 1763 89
+ 263 1758
= 127 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1764 1770
imp 1771 89
imp 251 1772
imp 510 1773
all 1774
all 1775
imp 1776 1363
imp 1777 89
imp 1778 89
imp 232 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
= 217 51
imp 1788 89
all 1789
imp 1790 89
imp 1791 191
imp 1507 191
= 217 216
imp 1794 89
all 1795
imp 1796 89
imp 399 1773
all 1798
all 1799
imp 1800 436
imp 1801 89
imp 1802 89
imp 232 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
= 1557 1758
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1556 1816
imp 1817 89
imp 1818 89
imp 1811 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 945 1824
imp 1797 1825
imp 1826 89
imp 1793 1827
imp 1828 89
imp 1829 89
imp 1792 1830
imp 1831 89
= 42 0
imp 1791 1833
= 148 0
imp 1835 1833
= 304 146
imp 1837 89
all 1838
imp 1839 89
+ 395 400
= 169 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 1773
all 1846
all 1847
+ 127 395
s 1849
* 1850 5
s 1851
= 330 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 112
= 17 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
imp 1865 89
imp 1848 1866
imp 1867 89
imp 1868 89
imp 232 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
= 8 1403
imp 1878 89
all 1879
imp 1880 89
= 1405 1758
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1881 1886
imp 1887 89
imp 1888 89
imp 1877 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1840 1894
imp 1797 1895
imp 1896 89
imp 1836 1897
imp 1898 89
imp 1899 89
imp 1834 1900
imp 1901 89
imp 1832 1902
imp 1787 1903
all 1904
all 1905
all 1906
imp 192 1907
all 1908
imp 1445 1773
all 1910
all 1911
= 1557 1450
imp 1913 89
all 1914
imp 1915 89
+ 1455 252
= 17 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 1924 89
imp 1912 1925
imp 1926 89
imp 1927 89
imp 232 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
= 146 0
imp 1937 393
imp 1937 89
= 1403 0
imp 1940 191
* 395 127
= 304 1942
imp 1943 89
all 1944
imp 1945 89
* 309 252
= 8 1947
imp 1948 89
all 1949
imp 1950 89
s 1947
+ 1952 1
= 1953 1758
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1951 1958
imp 1959 89
imp 1960 89
imp 1811 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1946 1966
imp 1797 1967
imp 1968 89
imp 1941 1969
imp 1970 89
imp 1971 89
imp 1792 1972
imp 1973 89
= 17 193
imp 1974 1975
all 1976
imp 1939 1977
imp 1978 89
imp 1938 1979
imp 1980 89
= 127 0
imp 1982 191
imp 1982 89
= 252 0
imp 1985 191
= 304 395
imp 1987 89
all 1988
imp 1989 89
= 8 309
imp 1991 89
all 1992
imp 1993 89
+ 1649 1
= 1995 1758
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1994 2000
imp 2001 89
imp 2002 89
imp 1811 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 1990 2008
imp 1797 2009
imp 2010 89
imp 1986 2011
imp 2012 89
imp 2013 89
imp 1792 2014
imp 2015 89
imp 2016 194
all 2017
imp 1984 2018
imp 2019 89
imp 1983 2020
imp 2021 89
+ 1 112
= 5 2023
imp 2022 2024
imp 1981 2025
imp 1936 2026
all 2027
all 2028
all 2029
all 2030
imp 192 2031
all 2032
* 252 17
= 2034 0
imp 2035 393
imp 2035 89
* 395 112
= 2038 0
imp 2039 191
* 309 127
= 304 2041
imp 2042 89
all 2043
imp 2044 89
* 400 252
= 8 2046
imp 2047 89
all 2048
imp 2049 89
s 2046
+ 2051 1
= 2052 1758
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2050 2057
imp 2058 89
imp 2059 89
imp 1811 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2045 2065
imp 1797 2066
imp 2067 89
imp 2040 2068
imp 2069 89
imp 2070 89
imp 1792 2071
imp 2072 89
imp 2073 1975
all 2074
imp 2037 2075
imp 2076 89
imp 2036 2077
imp 2078 89
imp 1985 89
= 395 0
imp 2081 191
= 304 309
imp 2083 89
all 2084
imp 2085 89
= 8 400
imp 2087 89
all 2088
imp 2089 89
s 400
+ 2091 1
= 2092 1758
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
imp 2099 89
imp 1811 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2086 2105
imp 1797 2106
imp 2107 89
imp 2082 2108
imp 2109 89
imp 2110 89
imp 1792 2111
imp 2112 89
imp 2113 194
all 2114
imp 2080 2115
imp 2116 89
imp 1986 2117
imp 2118 89
imp 2119 2024
imp 2079 2120
imp 1936 2121
all 2122
all 2123
all 2124
imp 393 89
hyp
spec 2032 5 2127
mp 2126 2128 2127
spec 2125 1 2129
intro 2130
gen 2131
gen 2132
intro 2133
imp 2016 89
all 2135
= 330 1758
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 451 2141
imp 2142 89
imp 2143 89
imp 1811 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 387 2149
imp 1797 2150
imp 2151 89
imp 394 2152
imp 2153 89
imp 2154 89
imp 1792 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
spec 1336 216 2127
spec 2160 127 2161
+ 5 127
= 17 2163
= 1942 0
imp 2165 191
= 304 1947
imp 2167 89
all 2168
imp 2169 89
* 400 395
= 8 2171
imp 2172 89
all 2173
imp 2174 89
s 2171
+ 2176 1
= 2177 1758
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
imp 2184 89
imp 1811 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2170 2190
imp 1797 2191
imp 2192 89
imp 2166 2193
imp 2194 89
imp 2195 89
imp 1792 2196
imp 2197 89
imp 2198 89
all 2199
spec 2160 1403 2161
+ 17 252
= 112 2202
= 127 1
= 6 1
+ 5 252
s 2206
+ 17 395
s 2208
+ 1 395
= 2209 2210
= 1 112
imp 1791 393
imp 2081 393
imp 1776 547
imp 2215 89
imp 2216 89
imp 232 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 2100
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2086 2230
imp 1797 2231
imp 2232 89
imp 2214 2233
imp 2234 89
imp 2235 89
imp 2213 2236
imp 2237 89
= 309 0
imp 2239 191
= 304 400
imp 2241 89
all 2242
imp 2243 89
= 8 511
imp 2245 89
all 2246
imp 2247 89
s 511
+ 2249 1
= 2250 1758
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
imp 2257 89
imp 1811 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2244 2263
imp 1797 2264
imp 2265 89
imp 2240 2266
imp 2267 89
imp 2268 89
imp 1792 2269
imp 2270 89
= 112 193
imp 2271 2272
imp 2081 89
imp 2081 505
all 2273
imp 2274 2276
imp 2277 89
imp 2275 2278
mp 2277 2127 2127
intro 2280
intro 2281
mp 2279 2127 2282
intro 2283
dne 2284
mp 2274 2285 2127
spec 2273 5 2286
mp 2238 2287 2127
refl 17
law 2289
subst 2212 17 6 2288 2290
= 2209 1
+ 51 2206
+ 6 252
+ 168 395
= 1 2295
= 2295 1
+ 51 5
+ 2298 252
+ 51 17
+ 2300 1
+ 51 25
= 2301 2302
+ 2298 1
+ 51 8
= 2304 2305
all 2306
spec 23 51 2127
spec 2307 5 2308
spec 2303 252 2309
= 2295 2210
= 168 1
+ 5 51
= 25 42
spec 15 5 2127
spec 2314 51 2315
+ 17 51
= 1 2317
= 2317 1
+ 5 0
s 2320
+ 17 0
s 2322
= 2323 193
add0 5
law 2325
refl 2321
law 2327
subst 2324 2320 5 2326 2328
addS 5 0
law 2330
subst 2319 2321 6 2329 2331
refl 2313
law 2333
subst 2318 2313 6 2332 2334
subst 2312 2313 2298 2316 2335
refl 2294
law 2337
subst 2311 6 2298 2336 2338
subst 2297 2299 2293 2310 2339
subst 2296 2294 2293 2340 2338
+ 2206 51
+ 2208 51
= 2343 1
+ 51 252
+ 5 2345
+ 17 304
= 2347 2302
+ 112 8
+ 5 113
= 2349 2350
all 2351
spec 34 5 2127
spec 2352 51 2353
spec 2348 252 2354
+ 252 51
+ 5 2356
+ 395 51
+ 17 2358
= 2359 25
+ 395 1
= 2361 2210
spec 15 252 2127
spec 2362 51 2363
refl 2357
law 2365
subst 2360 2356 2345 2364 2366
+ 2208 1
+ 17 2361
= 2368 2369
= 159 2349
all 2371
spec 23 5 2127
spec 2372 252 2373
spec 2370 51 2374
subst 2344 2357 2346 2367 2375
subst 2344 2346 2293 2355 2376
= 1 2343
+ 2206 0
s 2379
+ 2208 0
s 2381
= 2382 193
add0 2206
law 2384
refl 2380
law 2386
subst 2383 2379 2206 2385 2387
addS 2206 0
law 2389
subst 2344 2380 2207 2388 2390
refl 2342
law 2392
subst 2378 2342 2207 2391 2393
subst 2292 2342 2293 2377 2394
subst 2292 2293 2294 2341 2395
subst 2211 6 17 2291 2396
= 6 193
= 2206 0
imp 1791 2399
imp 2165 2399
v n11
+ 309 2402
= 169 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 1773
all 2408
all 2409
+ 252 511
s 2411
* 2412 5
s 2413
= 330 2414
imp 2415 89
all 2416
imp 2417 89
* 1 2414
+ 2419 112
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2418 2425
imp 2426 89
imp 2427 89
imp 2410 2428
imp 2429 89
imp 2430 89
imp 232 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 2185
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2170 2444
imp 1797 2445
imp 2446 89
imp 2401 2447
imp 2448 89
imp 2449 89
imp 2400 2450
imp 2451 89
= 1947 0
imp 2453 393
= 304 2171
imp 2455 89
all 2456
imp 2457 89
* 511 309
= 8 2459
imp 2460 89
all 2461
imp 2462 89
s 2459
+ 2464 1
= 2465 1758
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 89
imp 2225 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2458 2478
imp 1797 2479
imp 2480 89
imp 2454 2481
imp 2482 89
imp 2483 89
imp 2213 2484
imp 2485 89
imp 2453 191
imp 1811 2473
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2458 2492
imp 1797 2493
imp 2494 89
imp 2487 2495
imp 2496 89
imp 2497 89
imp 1792 2498
imp 2499 89
imp 2500 104
imp 2486 2501
= 2171 0
imp 2503 393
= 304 2459
imp 2505 89
all 2506
imp 2507 89
* 1509 400
= 8 2509
imp 2510 89
all 2511
imp 2512 89
s 2509
+ 2514 1
= 2515 1758
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2513 2520
imp 2521 89
imp 2522 89
imp 2225 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2508 2528
imp 1797 2529
imp 2530 89
imp 2504 2531
imp 2532 89
imp 2533 89
imp 2213 2534
imp 2535 89
imp 2503 191
imp 1811 2523
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2508 2542
imp 1797 2543
imp 2544 89
imp 2537 2545
imp 2546 89
imp 2547 89
imp 1792 2548
imp 2549 89
imp 2550 104
imp 2536 2551
all 2552
= 563 1758
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 562 2558
imp 2559 89
imp 2560 89
imp 2225 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 499 2566
imp 1797 2567
imp 2568 89
imp 506 2569
imp 2570 89
imp 2571 89
imp 2213 2572
imp 2573 89
imp 1811 2561
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 499 2579
imp 1797 2580
imp 2581 89
imp 1629 2582
imp 2583 89
imp 2584 89
imp 1792 2585
imp 2586 89
imp 2587 104
imp 2574 2588
all 2589
all 2590
spec 1647 216 2127
spec 2591 1942 2592
spec 2553 1 2593
spec 2502 2206 2594
mp 2198 2595 2127
= 169 1509
imp 2597 89
all 2598
imp 2599 89
imp 2600 1773
all 2601
all 2602
* 2091 5
s 2604
= 1995 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 309
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
imp 2618 89
imp 2603 2619
imp 2620 89
imp 2621 89
imp 232 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
= 169 2402
imp 2631 89
all 2632
imp 2633 89
imp 2634 1773
all 2635
all 2636
* 2249 5
s 2638
= 2092 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 400
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 89
imp 2637 2653
imp 2654 89
imp 2655 89
imp 232 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 2210 0
imp 1791 2665
imp 2453 2665
v n12
+ 395 2668
= 169 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 1773
all 2674
all 2675
+ 127 1509
s 2677
* 2678 5
s 2679
= 330 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 112
= 17 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
imp 2693 89
imp 2676 2694
imp 2695 89
imp 2696 89
imp 232 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 2473
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2458 2710
imp 1797 2711
imp 2712 89
imp 2667 2713
imp 2714 89
imp 2715 89
imp 2666 2716
imp 2717 89
imp 2271 2718
imp 2664 2719
= 169 2668
imp 2721 89
all 2722
imp 2723 89
imp 2724 1773
all 2725
all 2726
s 1509
* 2728 5
s 2729
= 563 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 127
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
imp 2743 89
imp 2727 2744
imp 2745 89
imp 2746 89
imp 232 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
= 400 0
imp 2756 191
= 304 511
imp 2758 89
all 2759
imp 2760 89
= 8 1509
imp 2762 89
all 2763
imp 2764 89
+ 2728 1
= 2766 1758
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 89
imp 1811 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2761 2779
imp 1797 2780
imp 2781 89
imp 2757 2782
imp 2783 89
imp 2784 89
imp 1792 2785
imp 2786 89
+ 1 309
= 2788 0
imp 1791 2789
* 400 5
= 2791 0
imp 2792 2789
* 511 17
= 304 2794
imp 2795 89
all 2796
imp 2797 89
v n13
+ 395 2799
= 169 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 1773
all 2805
all 2806
+ 127 2402
s 2808
* 2809 5
s 2810
= 330 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 112
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
imp 2824 89
imp 2807 2825
imp 2826 89
imp 2827 89
imp 232 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
* 1509 112
= 8 2837
imp 2838 89
all 2839
imp 2840 89
s 2837
+ 2842 1
= 2843 1758
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2850 89
imp 2836 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2798 2856
imp 1797 2857
imp 2858 89
imp 2793 2859
imp 2860 89
imp 2861 89
imp 2790 2862
imp 2863 89
imp 2787 2864
imp 2755 2865
all 2866
= 511 0
imp 2868 191
= 304 1509
imp 2870 89
all 2871
imp 2872 89
= 8 2402
imp 2874 89
all 2875
imp 2876 89
s 2402
+ 2878 1
= 2879 1758
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2877 2884
imp 2885 89
imp 2886 89
imp 1811 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2873 2892
imp 1797 2893
imp 2894 89
imp 2869 2895
imp 2896 89
imp 2897 89
imp 1792 2898
imp 2899 89
* 511 5
= 2901 0
imp 2902 1833
* 1509 17
= 304 2904
imp 2905 89
all 2906
imp 2907 89
* 2402 112
= 8 2909
imp 2910 89
all 2911
imp 2912 89
s 2909
+ 2914 1
= 2915 1758
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
imp 2922 89
imp 1877 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2908 2928
imp 1797 2929
imp 2930 89
imp 2903 2931
imp 2932 89
imp 2933 89
imp 1834 2934
imp 2935 89
imp 2900 2936
imp 1787 2937
all 2938
all 2939
spec 1908 395 2127
mp 2274 2941 2127
spec 2940 252 2942
spec 2867 127 2943
spec 2720 5 2944
mp 2630 2945 2127
mp 2238 2946 2127
mp 2452 2596 2947
refl 193
law 2949
subst 2398 1 2206 2948 2950
subst 2205 2207 2202 2397 2951
= 127 193
imp 2500 2953
imp 2165 89
imp 2165 1507
all 2954
imp 2955 2957
imp 2958 89
imp 2956 2959
mp 2958 2127 2127
intro 2961
intro 2962
mp 2960 2127 2963
intro 2964
dne 2965
= 0 1942
= 0 1
imp 2968 89
imp 308 2969
spec 189 0 2127
spec 2970 1942 2971
= 304 2791
imp 2973 89
all 2974
imp 2975 89
imp 308 2976
imp 2244 2977
spec 816 395 2127
spec 2978 127 2979
= 0 395
imp 2981 89
= 2 309
imp 2983 89
all 2984
imp 2985 89
imp 2969 308
imp 97 2987
spec 210 0 2127
spec 2988 395 2989
spec 97 395 2127
mp 2986 2990 2991
refl 0
law 2993
subst 191 0 395 2127 2994
mp 2081 2127 2995
intro 2996
mp 2982 2992 2997
mp 2086 2980 2998
= 330 2639
imp 3000 89
all 3001
imp 3002 89
+ 2644 112
= 17 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3003 3009
imp 3010 89
imp 3011 89
imp 2637 3012
imp 3013 89
imp 3014 89
imp 232 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 308
imp 1811 308
all 3025
= 304 216
imp 3027 89
all 3028
imp 3029 89
spec 835 216 2127
spec 483 51 2127
mp 3030 3031 3032
spec 3026 252 3033
spec 3024 127 3034
mp 2630 3035 2127
mp 1487 2999 3036
mp 2170 2972 3037
= 1 1947
refl 1942
law 3040
subst 3039 1942 0 2127 3041
mp 2967 3038 3042
intro 3043
mp 2955 2966 3044
spec 2954 1 3045
mp 2198 3046 2127
subst 2204 193 2202 2952 3047
mp 2203 2127 3048
intro 3049
gen 3050
mp 2200 2201 3051
intro 3052
dne 3053
mp 2164 2127 3054
intro 3055
gen 3056
mp 2136 2162 3057
intro 3058
dne 3059
intro 3060
intro 3061
intro 3062
gen 3063
gen 3064
gen 3065
gen 3066
intro 3067
gen 3068
mp 2033 2134 3069
intro 3070
imp 1653 1773
all 3072
all 3073
= 563 1659
imp 3075 89
all 3076
imp 3077 89
+ 1664 127
= 17 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3078 3084
imp 3085 89
imp 3086 89
imp 3074 3087
imp 3088 89
imp 3089 89
imp 232 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
+ 1 168
= 3099 0
imp 1791 3100
imp 1835 3100
+ 395 2091
= 169 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 1773
all 3108
all 3109
+ 127 748
s 3111
* 3112 5
s 3113
= 330 3114
imp 3115 89
all 3116
imp 3117 89
* 1 3114
+ 3119 112
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3118 3125
imp 3126 89
imp 3127 89
imp 3110 3128
imp 3129 89
imp 3130 89
imp 232 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 1889
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 1840 3144
imp 1797 3145
imp 3146 89
imp 3102 3147
imp 3148 89
imp 3149 89
imp 3101 3150
imp 3151 89
imp 1832 3152
imp 3098 3153
all 3154
all 3155
imp 1906 3156
all 3157
imp 236 1773
all 3159
all 3160
= 563 219
imp 3162 89
all 3163
imp 3164 89
+ 224 127
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
imp 3173 89
imp 3161 3174
imp 3175 89
imp 3176 89
imp 232 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
+ 1 0
= 3186 0
imp 1791 3187
= 69 0
imp 3189 3187
= 304 934
imp 3191 89
all 3192
imp 3193 89
+ 395 0
= 169 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 1773
all 3200
all 3201
+ 127 0
s 3203
* 3204 5
s 3205
= 330 3206
imp 3207 89
all 3208
imp 3209 89
* 1 3206
+ 3211 112
= 17 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3210 3217
imp 3218 89
imp 3219 89
imp 3202 3220
imp 3221 89
imp 3222 89
imp 232 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
* 127 112
= 8 3232
imp 3233 89
all 3234
imp 3235 89
s 3232
+ 3237 1
= 3238 1758
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
imp 3245 89
imp 3231 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3194 3251
imp 1797 3252
imp 3253 89
imp 3190 3254
imp 3255 89
imp 3256 89
imp 3188 3257
imp 3258 89
imp 2587 3259
imp 3185 3260
all 3261
all 3262
ind 1906
= 2320 0
imp 1791 3265
imp 191 3265
+ 309 0
= 169 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 1773
all 3273
all 3274
+ 252 0
s 3276
* 3277 5
s 3278
= 330 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 112
= 17 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 3292 89
imp 3275 3293
imp 3294 89
imp 3295 89
imp 232 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
= 169 1758
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 204 3309
imp 3310 89
imp 3311 89
imp 3304 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 308 3317
imp 1797 3318
imp 3319 89
imp 3267 3320
imp 3321 89
imp 3322 89
imp 3266 3323
imp 3324 89
= 112 882
= 1 17
imp 3161 343
imp 3328 89
imp 3329 89
imp 232 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 721
spec 723 216 2127
spec 3339 5 3340
mp 3185 3341 2127
refl 5
law 3343
subst 3327 5 51 3342 3344
* 112 51
= 1 3346
* 17 51
spec 53 17 2127
refl 3348
law 3350
subst 3347 3348 17 3349 3351
subst 3326 51 5 3345 3352
= 1 2320
add0 1
law 3355
refl 3186
law 3357
subst 3354 3186 1 3356 3358
subst 1832 1 3186 3359 2127
subst 3325 17 69 3353 3360
intro 3361
intro 3362
gen 3363
gen 3364
mp 3263 3264 3365
imp 1912 1541
imp 3367 89
imp 3368 89
imp 232 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 1811 89
all 3380
imp 3381 89
spec 1349 216 2127
spec 3382 17 3383
+ 5 329
= 3385 0
imp 1791 3386
imp 1937 3386
= 304 1403
imp 3389 89
all 3390
imp 3391 89
+ 309 2249
= 169 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 1773
all 3398
all 3399
+ 252 1649
s 3401
* 3402 5
s 3403
= 330 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 112
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
imp 3417 89
imp 3400 3418
imp 3419 89
imp 3420 89
imp 232 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
= 8 1942
imp 3430 89
all 3431
imp 3432 89
s 1942
+ 3434 1
= 3435 1758
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
imp 3442 89
imp 3429 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3392 3448
imp 1797 3449
imp 3450 89
imp 3388 3451
imp 3452 89
imp 3453 89
imp 3387 3454
imp 3455 89
+ 17 420
= 3457 0
imp 1791 3458
imp 191 3458
+ 400 2728
= 169 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 1773
all 3466
all 3467
s 3103
* 3469 5
s 3470
= 330 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 112
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
imp 3484 89
imp 3468 3485
imp 3486 89
imp 3487 89
imp 232 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 3312
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 308 3501
imp 1797 3502
imp 3503 89
imp 3460 3504
imp 3505 89
imp 3506 89
imp 3459 3507
imp 3508 89
* 127 1
* 3510 216
* 252 5
* 3512 216
= 3513 1
* 1 216
* 127 3515
* 252 1758
* 252 1
= 3517 3518
= 169 2091
imp 3520 89
all 3521
imp 3522 89
imp 3523 1773
all 3524
all 3525
s 748
* 3527 5
s 3528
= 1557 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 252
= 17 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
imp 3542 89
imp 3526 3543
imp 3544 89
imp 3545 89
imp 232 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
= 169 511
imp 3555 89
all 3556
imp 3557 89
imp 3558 1773
all 3559
all 3560
* 1649 5
s 3562
= 563 3563
imp 3564 89
all 3565
imp 3566 89
* 1 3563
+ 3568 127
= 17 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
imp 3576 89
imp 3561 3577
imp 3578 89
imp 3579 89
imp 232 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
= 169 2249
imp 3589 89
all 3590
imp 3591 89
imp 3592 1773
all 3593
all 3594
s 1649
* 3596 5
s 3597
= 330 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 112
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 89
imp 3595 3612
imp 3613 89
imp 3614 89
imp 232 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
= 1 1758
imp 3623 3624
imp 3588 3625
= 563 2605
imp 3627 89
all 3628
imp 3629 89
+ 2610 127
= 17 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
imp 3638 89
imp 2603 3639
imp 3640 89
imp 3641 89
imp 232 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
= 169 2728
imp 3651 89
all 3652
imp 3653 89
imp 3654 1773
all 3655
all 3656
s 2091
* 3658 5
s 3659
= 330 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 112
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
imp 3673 89
imp 3657 3674
imp 3675 89
imp 3676 89
imp 232 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 3624
imp 3650 3686
all 3687
imp 3074 1673
imp 3689 89
imp 3690 89
imp 232 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 3624
imp 1787 3700
all 3701
all 3702
spec 1690 216 2127
spec 3703 112 3704
spec 3688 1 3705
spec 3626 17 3706
mp 3377 3707 2127
mp 3554 3708 2127
subst 2212 17 3515 3709 2290
refl 3516
law 3711
subst 3519 3515 17 3710 3712
* 1 127
+ 3714 3714
= 1 3517
= 3517 1
+ 1 1
* 127 3718
+ 5 5
* 252 3720
= 3721 1
+ 3510 3510
+ 3512 3512
= 3724 1
+ 3714 3510
+ 253 3512
+ 253 1
= 3727 3728
* 1 252
= 3518 3730
spec 66 127 2127
spec 3731 1 3732
refl 3726
law 3734
subst 3729 3510 3714 3733 3735
+ 1 3512
= 3724 3737
refl 3723
law 3739
subst 3738 3510 3714 3733 3740
subst 3725 3726 3715 3736 3741
* 252 8
+ 3512 3518
= 3743 3744
* 395 8
* 395 5
* 395 1
+ 3747 3748
= 3746 3749
all 3750
spec 74 127 2127
spec 3751 1 3752
spec 3745 1 3753
subst 3722 3723 3715 3742 3754
= 1758 1
+ 51 51
* 1 3757
* 5 3757
= 3759 1
+ 52 52
* 5 51
+ 3762 3762
= 3763 1
+ 1 52
+ 5 3762
= 3766 8
spec 53 1 2127
refl 3765
law 3769
subst 3767 52 1 3768 3770
+ 1 3762
= 3763 3772
refl 3761
law 3774
subst 3773 52 1 3768 3775
subst 3764 3765 3718 3771 3776
* 5 304
+ 3762 59
= 3778 3779
spec 74 1 2127
spec 73 51 3781
spec 3780 51 3782
subst 3760 3761 3718 3777 3783
= 1758 59
= 1 3757
= 3757 1
+ 51 0
s 3788
= 3789 193
add0 51
law 3791
refl 3789
law 3793
subst 3790 3788 51 3792 3794
addS 51 0
law 3796
subst 3787 3789 216 3795 3797
refl 3757
law 3799
subst 3786 3757 216 3798 3800
refl 3515
law 3802
subst 3785 216 3757 3801 3803
subst 3756 3758 3718 3784 3804
subst 3519 3515 3718 3805 3712
subst 3717 3719 3715 3755 3806
subst 3716 3516 3715 3807 3712
* 3714 3757
* 253 3757
= 3810 1
* 3714 51
+ 3812 3812
* 253 51
+ 3814 3814
= 3815 1
+ 3714 3812
+ 253 3814
= 3818 3728
spec 53 3714 2127
refl 3817
law 3821
subst 3819 3812 3714 3820 3822
+ 1 3814
= 3815 3824
refl 3813
law 3826
subst 3825 3812 3714 3820 3827
subst 3816 3817 3715 3823 3828
* 253 304
* 253 1
+ 3814 3831
= 3830 3832
* 17 395
* 3834 8
* 3834 5
* 3834 1
+ 3836 3837
= 3835 3838
all 3839
spec 74 3714 2127
spec 3840 51 3841
spec 3833 51 3842
subst 3811 3813 3715 3829 3843
* 3714 216
* 253 216
= 3846 3831
refl 3845
law 3848
subst 3847 216 3757 3801 3849
= 3513 3515
refl 3511
law 3852
subst 3851 3510 3714 3733 3853
subst 3514 3845 3809 3850 3854
subst 3514 3809 3715 3844 3855
subst 3514 3715 3516 3808 3856
subst 3514 3516 146 3713 3857
= 3513 0
imp 3859 191
* 395 17
* 3861 216
= 304 3862
imp 3863 89
all 3864
imp 3865 89
* 309 112
* 3867 216
= 8 3868
imp 3869 89
all 3870
imp 3871 89
s 3868
+ 3873 1
= 3874 1758
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
imp 3881 89
imp 1811 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3866 3887
imp 1797 3888
imp 3889 89
imp 3860 3890
imp 3891 89
imp 3892 89
imp 1792 3893
imp 3894 89
+ 5 112
s 3896
+ 17 127
s 3898
= 3899 1
+ 51 3896
= 1 3457
= 3457 1
+ 51 112
+ 5 3904
spec 2348 112 2354
= 3457 25
= 420 1
+ 112 51
+ 1 127
= 128 3910
spec 15 112 2127
spec 3911 51 3912
+ 127 51
= 1 3914
= 3914 1
+ 112 0
s 3917
= 3204 193
add0 112
law 3920
refl 3918
law 3922
subst 3919 3917 112 3921 3923
addS 112 0
law 3925
subst 3916 3918 329 3924 3926
refl 3909
law 3928
subst 3915 3909 329 3927 3929
subst 3908 3909 3904 3913 3930
refl 3385
law 3932
subst 3907 329 3904 3931 3933
subst 3903 3905 3901 3906 3934
subst 3902 3385 3901 3935 3933
+ 3896 51
+ 3898 51
= 3938 1
+ 5 3909
+ 17 3914
= 3941 25
refl 3940
law 3943
subst 3942 3909 3904 3913 3944
+ 3898 1
+ 17 128
= 3946 3947
spec 2372 112 2373
spec 3948 51 3949
subst 3939 3940 3905 3945 3950
subst 3939 3905 3901 3906 3951
= 1 3938
+ 3896 0
s 3954
+ 3898 0
s 3956
= 3957 193
add0 3896
law 3959
refl 3955
law 3961
subst 3958 3954 3896 3960 3962
addS 3896 0
law 3964
subst 3939 3955 3897 3963 3965
refl 3937
law 3967
subst 3953 3937 3897 3966 3968
subst 3900 3937 3901 3952 3969
subst 3900 3901 3385 3936 3970
= 3896 0
imp 1791 3972
= 3510 0
imp 3974 3972
= 304 3512
imp 3976 89
all 3977
imp 3978 89
+ 309 511
= 169 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 1773
all 3985
all 3986
+ 252 309
s 3988
* 3989 5
s 3990
= 330 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 112
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
imp 4004 89
imp 3987 4005
imp 4006 89
imp 4007 89
imp 232 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
= 8 3861
imp 4017 89
all 4018
imp 4019 89
s 3861
+ 4021 1
= 4022 1758
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4020 4027
imp 4028 89
imp 4029 89
imp 4016 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 3979 4035
imp 1797 4036
imp 4037 89
imp 3975 4038
imp 4039 89
imp 4040 89
imp 3973 4041
imp 4042 89
= 304 3861
imp 4044 89
all 4045
imp 4046 89
= 3512 0
imp 4048 191
= 8 3867
imp 4050 89
all 4051
imp 4052 89
s 3867
+ 4054 1
= 4055 1758
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
imp 4062 89
imp 1811 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4047 4068
imp 1797 4069
imp 4070 89
imp 4049 4071
imp 4072 89
imp 4073 89
imp 1792 4074
imp 4075 89
imp 1791 1701
imp 3859 1701
imp 752 1773
all 4079
all 4080
imp 4081 772
imp 4082 89
imp 4083 89
imp 232 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 3882
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 3866 4097
imp 1797 4098
imp 4099 89
imp 4078 4100
imp 4101 89
imp 4102 89
imp 4077 4103
imp 4104 89
imp 4076 4105
imp 4047 4106
imp 1797 4107
= 1758 0
imp 4109 1701
* 17 216
= 304 4111
imp 4112 89
all 4113
imp 4114 89
* 112 216
= 8 4116
imp 4117 89
all 4118
imp 4119 89
s 4116
+ 4121 1
= 4122 1758
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 4129 89
imp 4092 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4115 4135
imp 1797 4136
imp 4137 89
imp 4110 4138
imp 4139 89
imp 4140 89
imp 4077 4141
imp 4142 89
imp 2157 4143
imp 387 4144
imp 1797 4145
all 4146
spec 1756 216 2127
spec 4147 3510 4148
spec 4108 3896 4149
spec 92 216 2127
mp 1797 4150 4151
= 304 3747
imp 4153 89
all 4154
imp 4155 89
imp 308 4156
imp 1990 4157
spec 816 127 2127
spec 4158 1 4159
= 0 127
imp 4161 89
= 2 252
imp 4163 89
all 4164
imp 4165 89
spec 2988 127 2989
spec 97 127 2127
mp 4166 4167 4168
subst 191 0 127 2127 2994
mp 1982 2127 4170
intro 4171
mp 4162 4169 4172
mp 1487 4160 4173
= 330 3563
imp 4175 89
all 4176
imp 4177 89
+ 3568 112
= 17 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4178 4184
imp 4185 89
imp 4186 89
imp 3561 4187
imp 4188 89
imp 4189 89
imp 232 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 308
spec 3026 112 3033
spec 4199 1 4200
mp 3377 4201 2127
mp 308 4174 4202
mp 3979 4152 4203
imp 1982 393
= 8 395
imp 4206 89
all 4207
imp 4208 89
+ 748 1
= 4210 1758
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4209 4215
imp 4216 89
imp 4217 89
imp 2225 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 1487 4223
imp 1797 4224
imp 4225 89
imp 4205 4226
imp 4227 89
imp 4228 89
imp 2213 4229
imp 4230 89
= 3910 0
imp 1791 4232
imp 4048 4232
+ 395 1509
= 169 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 1773
all 4240
all 4241
+ 127 400
s 4243
* 4244 5
s 4245
= 330 4246
imp 4247 89
all 4248
imp 4249 89
* 1 4246
+ 4251 112
= 17 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4250 4257
imp 4258 89
imp 4259 89
imp 4242 4260
imp 4261 89
imp 4262 89
imp 232 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 4063
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4047 4276
imp 1797 4277
imp 4278 89
imp 4234 4279
imp 4280 89
imp 4281 89
imp 4233 4282
imp 4283 89
imp 2016 4284
imp 3588 4285
+ 1 252
= 4287 0
imp 1791 4288
= 3747 0
imp 4290 4288
* 309 17
= 304 4292
imp 4293 89
all 4294
imp 4295 89
+ 395 2402
= 169 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 1773
all 4302
all 4303
+ 127 511
s 4305
* 4306 5
s 4307
= 330 4308
imp 4309 89
all 4310
imp 4311 89
* 1 4308
+ 4313 112
= 17 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4312 4319
imp 4320 89
imp 4321 89
imp 4304 4322
imp 4323 89
imp 4324 89
imp 232 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
* 400 112
= 8 4334
imp 4335 89
all 4336
imp 4337 89
s 4334
+ 4339 1
= 4340 1758
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4338 4345
imp 4346 89
imp 4347 89
imp 4333 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4296 4353
imp 1797 4354
imp 4355 89
imp 4291 4356
imp 4357 89
imp 4358 89
imp 4289 4359
imp 4360 89
imp 2113 4361
imp 3650 4362
all 4363
spec 4364 1 2127
spec 4286 5 4365
mp 3377 4366 2127
mp 4231 4367 2127
mp 4043 4204 4368
subst 3895 3897 3385 3971 4369
subst 3509 3511 146 3858 4370
mp 3456 2127 4371
intro 4372
gen 4373
mp 3379 3384 4374
intro 4375
dne 4376
intro 4377
intro 4378
gen 4379
gen 4380
intro 4381
gen 4382
mp 3158 3366 4383
intro 4384
gen 4385
mp 1909 3071 4386
intro 4387
imp 1642 1634
imp 499 4389
imp 495 4390
imp 1505 191
imp 399 1525
all 4393
all 4394
imp 4395 436
imp 4396 89
imp 4397 89
imp 232 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
= 330 691
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 451 4411
imp 4412 89
imp 4413 89
imp 4406 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 387 4419
imp 1500 4420
imp 4421 89
imp 394 4422
imp 4423 89
imp 4424 89
imp 4392 4425
imp 4426 89
imp 4427 4419
imp 387 4428
imp 1500 4429
all 4430
spec 478 17 2127
spec 4431 5 4432
spec 4391 1 4433
mp 383 4434 2127
mp 387 4435 2127
mp 473 4436 2127
imp 503 1254
= 1705 0
imp 4439 1254
= 304 1724
imp 4441 89
all 4442
imp 4443 89
imp 1653 527
all 4445
all 4446
imp 4447 1673
imp 4448 89
imp 4449 89
imp 232 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
* 127 252
= 8 4459
imp 4460 89
all 4461
imp 4462 89
s 4459
+ 4464 1
= 4465 253
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
imp 4472 89
imp 4458 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4444 4478
imp 495 4479
imp 4480 89
imp 4440 4481
imp 4482 89
imp 4483 89
imp 4438 4484
imp 4485 89
* 452 127
= 1730 4487
imp 4488 89
all 4489
imp 4490 89
+ 452 1
= 4492 1724
imp 4493 89
all 4494
imp 4495 89
* 112 395
s 4497
+ 4498 1
= 4499 758
imp 4500 89
all 4501
imp 4502 89
+ 763 4497
= 17 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4503 4509
imp 4510 89
imp 4511 89
imp 1712 4512
imp 4513 89
imp 4514 89
imp 232 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
= 168 0
imp 1505 4524
= 1724 0
imp 4526 4524
= 304 4459
imp 4528 89
all 4529
imp 4530 89
imp 3523 1525
all 4532
all 4533
= 330 3529
imp 4535 89
all 4536
imp 4537 89
+ 3534 112
= 17 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4538 4544
imp 4545 89
imp 4546 89
imp 4534 4547
imp 4548 89
imp 4549 89
imp 232 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
* 252 395
= 8 4559
imp 4560 89
all 4561
imp 4562 89
s 4559
+ 4564 1
= 4565 691
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4563 4570
imp 4571 89
imp 4572 89
imp 4558 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4531 4578
imp 1500 4579
imp 4580 89
imp 4527 4581
imp 4582 89
imp 4583 89
imp 4525 4584
imp 4585 89
imp 4469 4586
imp 4463 4587
imp 4458 4588
= 2361 51
imp 4590 89
all 4591
imp 4592 89
imp 4593 393
= 4459 0
imp 4595 393
= 217 395
imp 4597 89
all 4598
imp 4599 89
= 304 4559
imp 4601 89
all 4602
imp 4603 89
* 5 2402
s 4605
+ 4606 1
= 4607 258
imp 4608 89
all 4609
imp 4610 89
+ 263 4605
= 127 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4611 4617
imp 4618 89
imp 251 4619
imp 510 4620
all 4621
all 4622
imp 4623 547
imp 4624 89
imp 4625 89
imp 232 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
* 395 309
= 8 4635
imp 4636 89
all 4637
imp 4638 89
s 4635
+ 4640 1
= 4641 310
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 89
imp 4634 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4604 4654
imp 4600 4655
imp 4656 89
imp 4596 4657
imp 4658 89
imp 4659 89
imp 4594 4660
imp 4661 89
imp 4569 4662
imp 4563 4663
imp 4406 4664
all 4665
imp 399 4620
all 4667
all 4668
imp 4669 436
imp 4670 89
imp 4671 89
imp 232 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
= 330 310
imp 4681 89
all 4682
imp 4683 89
+ 309 1
= 4685 51
imp 4686 89
all 4687
imp 4688 89
imp 4689 393
= 217 309
imp 4691 89
all 4692
imp 4693 89
* 5 2668
s 4695
+ 4696 1
= 4697 258
imp 4698 89
all 4699
imp 4700 89
+ 263 4695
= 127 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4701 4707
imp 4708 89
imp 251 4709
imp 510 4710
all 4711
all 4712
imp 4713 547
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
= 563 401
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 562 4729
imp 4730 89
imp 4731 89
imp 4724 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 499 4737
imp 4694 4738
imp 4739 89
imp 506 4740
imp 4741 89
imp 4742 89
imp 4690 4743
imp 4744 89
imp 4684 4745
imp 451 4746
imp 4680 4747
all 4748
all 4749
spec 1699 112 2127
spec 4750 1705 4751
spec 4666 6 4752
spec 4589 798 4753
* 112 309
s 4755
+ 4756 1
= 4757 1659
imp 4758 89
all 4759
imp 4760 89
+ 1664 4755
= 17 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4761 4767
imp 4768 89
imp 4769 89
imp 4447 4770
imp 4771 89
imp 4772 89
imp 232 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 558 4781
imp 752 1525
all 4783
all 4784
* 112 400
s 4786
+ 4787 1
= 4788 758
imp 4789 89
all 4790
imp 4791 89
+ 763 4786
= 17 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4792 4798
imp 4799 89
imp 4800 89
imp 4785 4801
imp 4802 89
imp 4803 89
imp 232 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4406 4812
all 4813
spec 1248 112 2127
spec 4814 5 4815
spec 4782 1 4816
mp 447 4817 2127
mp 4523 4754 4818
= 128 127
imp 4820 89
all 4821
imp 4822 89
= 25 127
imp 4824 89
all 4825
imp 4826 89
= 1501 5
imp 4828 89
all 4829
imp 4830 89
* 17 252
+ 4832 1
* 127 5
= 4833 4834
imp 4835 89
all 4836
imp 4837 89
imp 4831 4838
imp 4827 4839
= 113 252
imp 4841 89
all 4842
imp 4843 89
+ 934 1
= 4845 3512
imp 4846 89
all 4847
imp 4848 89
imp 108 4849
imp 4844 4850
all 4851
spec 157 1 2127
spec 156 17 4853
spec 4852 112 4854
spec 4840 112 4855
mp 451 4856 2127
spec 92 112 2127
mp 4823 4857 4858
mp 4496 4819 4859
= 563 4832
imp 4861 89
all 4862
imp 4863 89
* 4832 5
= 4465 4865
imp 4866 89
all 4867
imp 4868 89
imp 4831 4869
imp 1487 4870
imp 4864 4871
= 1557 4497
imp 4873 89
all 4874
imp 4875 89
s 2034
+ 4877 1
* 4497 5
= 4878 4879
imp 4880 89
all 4881
imp 4882 89
imp 108 4883
imp 387 4884
imp 4876 4885
all 4886
= 4210 112
imp 4888 89
all 4889
imp 4890 89
= 4022 148
imp 4892 89
all 4893
imp 4894 89
imp 108 4895
imp 387 4896
imp 4891 4897
all 4898
all 4899
spec 852 17 2127
spec 4900 798 4901
spec 4887 112 4902
spec 4872 112 4903
mp 456 4904 2127
imp 1253 308
imp 3030 4906
imp 108 308
imp 387 4908
all 4909
spec 125 51 2127
spec 4910 216 4911
spec 4907 112 4912
spec 102 51 2127
mp 3030 4913 4914
mp 495 4915 2127
mp 945 4905 4916
mp 4823 4917 4858
mp 4491 4860 4918
intro 4919
mp 456 2127 2127
intro 4921
intro 4922
mp 458 2127 4923
intro 4924
dne 4925
mp 456 4920 4926
intro 4927
mp 451 2127 2127
intro 4929
intro 4930
mp 458 2127 4931
intro 4932
dne 4933
mp 451 4928 4934
intro 4935
mp 459 2127 2127
intro 4937
intro 4938
mp 461 2127 4939
intro 4940
dne 4941
mp 459 4936 4942
intro 4943
mp 447 2127 2127
intro 4945
intro 4946
mp 461 2127 4947
intro 4948
dne 4949
mp 447 4944 4950
intro 4951
mp 462 4952 2127
mp 4486 2127 4953
intro 4954
gen 4955
mp 464 4437 4956
intro 4957
dne 4958
intro 4959
intro 4960
intro 4961
gen 4962
gen 4963
gen 4964
mp 1757 4388 4965
intro 4966
imp 567 1578
imp 562 4968
imp 558 4969
imp 945 4970
imp 1500 4971
= 4210 310
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4209 4977
imp 4978 89
imp 4979 89
imp 4634 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 1487 4985
imp 4600 4986
imp 4987 89
imp 4205 4988
imp 4989 89
imp 4990 89
imp 4594 4991
imp 4992 89
imp 1561 4993
imp 1556 4994
imp 4406 4995
imp 1487 4996
imp 4600 4997
all 4998
imp 499 4748
imp 4694 5000
all 5001
all 5002
spec 592 112 2127
spec 5003 17 5004
spec 4999 5 5005
spec 4972 1 5006
mp 495 5007 2127
spec 4910 1 4911
spec 4909 17 5009
imp 558 308
imp 4406 308
all 5012
spec 835 112 2127
mp 945 5014 4916
spec 5013 5 5015
spec 5011 1 5016
mp 447 5017 2127
mp 308 5010 5018
mp 451 5019 2127
mp 499 5008 5020
mp 447 5021 2127
mp 451 5022 2127
mp 456 5023 2127
intro 5024
imp 567 1500
imp 562 5026
= 169 691
imp 5028 89
all 5029
imp 5030 89
imp 5031 4600
imp 204 5032
all 5033
spec 1695 112 2127
spec 5034 17 5035
spec 5027 1 5036
mp 451 5037 2127
mp 456 5038 2127
mp 495 5025 5039
intro 5040
intro 5041
intro 5042
gen 5043
gen 5044
gen 5045
gen 5046
mp 1700 4967 5047
intro 5048
imp 391 89
imp 1117 89
= 7 127
imp 5052 89
all 5053
imp 5054 89
imp 5051 5055
spec 486 17 2127
spec 5056 51 5057
= 169 17
imp 5059 89
all 5060
imp 5061 89
spec 181 5 2127
+ 355 1
= 5064 17
imp 5065 89
all 5066
imp 5067 89
* 17 127
= 330 5069
imp 5070 89
all 5071
imp 5072 89
+ 5069 1
= 5074 5
imp 5075 89
all 5076
imp 5077 89
= 330 5
imp 5079 89
all 5080
imp 5081 89
imp 5078 5082
imp 5073 5083
= 563 17
imp 5085 89
all 5086
imp 5087 89
imp 108 1586
imp 5088 5089
all 5090
* 1 17
spec 125 6 2127
spec 5091 5092 5093
spec 5084 5 5094
mp 359 5095 2127
= 5064 5
imp 5097 89
all 5098
imp 5099 89
= 5074 17
imp 5101 89
all 5102
imp 5103 89
imp 108 5078
imp 5104 5105
+ 1219 1
= 5107 17
imp 5108 89
all 5109
imp 5110 89
= 5107 5
imp 5112 89
all 5113
imp 5114 89
imp 108 5115
imp 5111 5116
all 5117
spec 125 5092 2127
spec 5118 1 5119
spec 5106 5 5120
= 5064 355
imp 5122 89
all 5123
imp 5124 89
= 5074 5069
imp 5126 89
all 5127
imp 5128 89
imp 5078 5078
imp 5129 5130
spec 5118 5092 5119
spec 5131 1 5132
= 5092 5092
= 355 1
imp 5135 5078
spec 110 5092 2127
spec 5136 5092 5137
refl 5092
law 5139
mp 5134 5138 5140
mp 5125 5133 5141
+ 3762 1
= 5143 5
imp 5144 89
all 5145
imp 5146 89
= 5064 3762
imp 5148 89
all 5149
imp 5150 89
= 5074 3348
imp 5152 89
all 5153
imp 5154 89
+ 3348 1
= 5156 5
imp 5157 89
all 5158
imp 5159 89
imp 5160 5078
imp 5155 5161
spec 5118 52 5119
spec 5162 1 5163
= 25 17
imp 5165 89
all 5166
imp 5167 89
= 5074 69
imp 5169 89
all 5170
imp 5171 89
imp 1117 5172
imp 5168 5173
= 113 112
imp 5175 89
all 5176
imp 5177 89
= 4845 148
imp 5179 89
all 5180
imp 5181 89
imp 108 5182
imp 5178 5183
all 5184
spec 156 1 4853
spec 5185 17 5186
spec 5174 51 5187
spec 92 1 2127
mp 92 5188 5189
mp 391 5190 2127
mp 5151 5164 5191
= 3762 1
imp 5193 5160
spec 110 52 2127
spec 5194 1 5195
mp 53 5196 3768
mp 5147 5192 5197
mp 5100 5142 5198
mp 5100 5121 5199
mp 204 5200 2127
mp 5068 5096 5201
mp 5062 5063 5202
intro 5203
mp 5050 5058 5204
intro 5205
intro 5206
gen 5207
gen 5208
gen 5209
mp 1696 5049 5210
intro 5211
* 127 395
s 5213
+ 5214 1
= 5215 1659
imp 5216 89
all 5217
imp 5218 89
+ 1664 5213
= 17 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 5227 89
imp 1656 5228
imp 5229 89
imp 5230 89
imp 232 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 3523 527
all 5240
all 5241
= 563 3529
imp 5243 89
all 5244
imp 5245 89
+ 3534 127
= 17 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5246 5252
imp 5253 89
imp 5254 89
imp 5242 5255
imp 5256 89
imp 5257 89
imp 232 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5242 4547
imp 5267 89
imp 5268 89
imp 232 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 104
imp 5266 5278
imp 3592 1525
all 5280
all 5281
= 563 3598
imp 5283 89
all 5284
imp 5285 89
+ 3603 127
= 17 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 5282 5295
imp 5296 89
imp 5297 89
imp 232 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5282 3612
imp 5307 89
imp 5308 89
imp 232 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 104
imp 5306 5318
all 5319
imp 4623 1363
imp 5321 89
imp 5322 89
imp 232 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 4634 104
imp 5331 5332
all 5333
all 5334
spec 1379 112 2127
spec 5335 168 5336
spec 5320 1 5337
spec 5279 355 5338
mp 1684 5339 2127
imp 1448 1541
imp 5341 89
imp 5342 89
imp 232 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
= 4757 3529
imp 5352 89
all 5353
imp 5354 89
+ 3534 4755
= 17 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5355 5361
imp 5362 89
imp 5363 89
imp 5242 5364
imp 5365 89
imp 5366 89
imp 232 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5351 5375
spec 4814 17 4815
spec 5376 5 5377
mp 1374 5378 2127
mp 5239 5340 5379
intro 5380
intro 5381
gen 5382
gen 5383
gen 5384
gen 5385
mp 1691 5212 5386
intro 5387
imp 503 89
imp 505 89
= 17 1
imp 451 5391
imp 121 5392
spec 214 5 2127
spec 5393 1 5394
imp 292 89
spec 490 1 2127
spec 489 5 5397
imp 4406 1565
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 945 5403
imp 1500 5404
imp 5405 89
imp 1793 5406
imp 5407 89
imp 5408 89
imp 4392 5409
imp 5410 89
imp 5411 5403
imp 945 5412
imp 1500 5413
imp 4593 191
imp 4684 89
imp 451 5416
imp 5417 89
imp 5418 89
imp 4680 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 387 5424
imp 4600 5425
imp 5426 89
imp 394 5427
imp 5428 89
imp 5429 89
imp 5415 5430
imp 5431 89
imp 5432 5424
imp 387 5433
imp 4600 5434
all 5435
spec 478 112 2127
spec 5436 17 5437
spec 5414 5 5438
mp 495 5439 2127
mp 499 5440 2127
mp 584 5441 2127
= 563 127
imp 5443 89
all 5444
imp 5445 89
spec 181 112 2127
= 1557 17
imp 5448 89
all 5449
imp 5450 89
= 1557 5
imp 5452 89
all 5453
imp 5454 89
imp 108 5455
imp 5451 5456
= 4210 17
imp 5458 89
all 5459
imp 5460 89
= 4210 5
imp 5462 89
all 5463
imp 5464 89
imp 108 5465
imp 5461 5466
all 5467
spec 125 329 2127
spec 5468 1 5469
spec 5457 112 5470
imp 1505 393
imp 1507 393
imp 510 1525
all 5474
all 5475
imp 5476 547
imp 5477 89
imp 5478 89
imp 232 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 1565
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 945 5492
imp 1500 5493
imp 5494 89
imp 5473 5495
imp 5496 89
imp 5497 89
imp 5472 5498
imp 5499 89
imp 4593 505
imp 1982 505
imp 1445 4620
all 5503
all 5504
imp 5505 1541
imp 5506 89
imp 5507 89
imp 232 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 4980
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 1487 5521
imp 4600 5522
imp 5523 89
imp 5502 5524
imp 5525 89
imp 5526 89
imp 5501 5527
imp 5528 89
= 330 127
imp 5530 89
all 5531
imp 5532 89
imp 1552 5455
imp 5533 5534
imp 5529 5535
imp 1487 5536
imp 4600 5537
imp 4689 1507
imp 1985 1507
imp 3558 4710
all 5541
all 5542
imp 5543 4187
imp 5544 89
imp 5545 89
imp 232 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
= 1995 401
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 1994 5559
imp 5560 89
imp 5561 89
imp 5554 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 1990 5567
imp 4694 5568
imp 5569 89
imp 5540 5570
imp 5571 89
imp 5572 89
imp 5539 5573
imp 5574 89
imp 4680 5465
imp 5088 5576
imp 5575 5577
imp 1990 5578
imp 4694 5579
all 5580
= 217 400
imp 5582 89
all 5583
imp 5584 89
+ 400 1
= 5586 51
imp 5587 89
all 5588
imp 5589 89
imp 5590 505
* 5 2799
s 5592
+ 5593 1
= 5594 258
imp 5595 89
all 5596
imp 5597 89
+ 263 5592
= 127 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 251 5606
imp 1445 5607
all 5608
all 5609
imp 5610 1541
imp 5611 89
imp 5612 89
imp 232 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
= 2092 512
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 2090 5626
imp 5627 89
imp 5628 89
imp 5621 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 2086 5634
imp 5585 5635
imp 5636 89
imp 2275 5637
imp 5638 89
imp 5639 89
imp 5591 5640
imp 5641 89
imp 399 4710
all 5643
all 5644
imp 5645 436
imp 5646 89
imp 5647 89
imp 232 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
= 1995 5
imp 5657 89
all 5658
imp 5659 89
imp 5656 5660
imp 1582 5661
imp 5642 5662
imp 2086 5663
imp 5585 5664
all 5665
all 5666
= 217 511
imp 5668 89
all 5669
imp 5670 89
+ 511 1
= 5672 51
imp 5673 89
all 5674
imp 5675 89
imp 5676 505
v n14
* 5 5678
s 5679
+ 5680 1
= 5681 258
imp 5682 89
all 5683
imp 5684 89
+ 263 5679
= 127 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
imp 251 5693
imp 1445 5694
all 5695
all 5696
imp 5697 1541
imp 5698 89
imp 5699 89
imp 232 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
= 1557 1510
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 1556 5713
imp 5714 89
imp 5715 89
imp 5708 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 945 5721
imp 5671 5722
imp 5723 89
imp 1508 5724
imp 5725 89
imp 5726 89
imp 5677 5727
imp 5728 89
imp 399 5607
all 5730
all 5731
imp 5732 436
imp 5733 89
imp 5734 89
imp 232 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 1586
imp 1582 5744
imp 5729 5745
imp 945 5746
imp 5671 5747
all 5748
all 5749
all 5750
spec 1595 127 2127
spec 5751 112 5752
spec 5667 5 5753
spec 5581 17 5754
spec 5538 1 5755
mp 1500 5756 2127
mp 945 5757 2127
mp 5500 5758 2127
mp 1201 5759 2127
mp 558 5760 2127
mp 1586 5471 5761
mp 562 5762 2127
mp 5446 5447 5763
intro 5764
mp 567 2127 2127
intro 5766
intro 5767
mp 569 2127 5768
intro 5769
dne 5770
mp 567 5765 5771
intro 5772
mp 562 2127 2127
intro 5774
intro 5775
mp 569 2127 5776
intro 5777
dne 5778
mp 562 5773 5779
intro 5780
mp 570 2127 2127
intro 5782
intro 5783
mp 572 2127 5784
intro 5785
dne 5786
mp 570 5781 5787
intro 5788
mp 558 2127 2127
intro 5790
intro 5791
mp 572 2127 5792
intro 5793
dne 5794
mp 558 5789 5795
intro 5796
mp 573 5797 2127
mp 89 2127 5798
intro 5799
gen 5800
mp 575 5442 5801
intro 5802
dne 5803
intro 5804
mp 5396 5398 5805
mp 108 5395 5806
imp 5082 89
imp 5808 451
spec 490 5 2127
spec 5809 1 5810
spec 5414 1 5438
mp 495 5812 2127
mp 499 5813 2127
mp 1642 5814 2127
imp 4593 1507
imp 1982 1507
imp 3558 4620
all 5818
all 5819
imp 5820 4187
imp 5821 89
imp 5822 89
imp 232 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 4980
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 1487 5836
imp 4600 5837
imp 5838 89
imp 5817 5839
imp 5840 89
imp 5841 89
imp 5816 5842
imp 5843 89
imp 5487 5455
imp 840 5845
imp 5844 5846
imp 1487 5847
imp 4600 5848
imp 4689 1982
imp 1985 1982
imp 2600 4710
all 5852
all 5853
= 330 2605
imp 5855 89
all 5856
imp 5857 89
+ 2610 112
= 17 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5858 5864
imp 5865 89
imp 5866 89
imp 5854 5867
imp 5868 89
imp 5869 89
imp 232 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 5562
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 1990 5883
imp 4694 5884
imp 5885 89
imp 5851 5886
imp 5887 89
imp 5888 89
imp 5850 5889
imp 5890 89
imp 5451 5576
imp 5891 5892
imp 1990 5893
imp 4694 5894
all 5895
spec 5667 17 5753
spec 5896 5 5897
spec 5849 1 5898
mp 1500 5899 2127
mp 945 5900 2127
mp 1578 5901 2127
mp 1582 5902 2127
mp 1394 5903 2127
mp 1586 5471 5904
mp 562 5905 2127
mp 5446 5447 5906
intro 5907
mp 567 5908 5771
intro 5909
mp 562 5910 5779
intro 5911
mp 1630 2127 5784
intro 5913
dne 5914
mp 570 5912 5915
intro 5916
mp 1394 2127 2127
intro 5918
intro 5919
mp 1630 2127 5920
intro 5921
dne 5922
mp 1394 5917 5923
intro 5924
mp 1631 5925 2127
mp 89 2127 5926
intro 5927
gen 5928
mp 1633 5815 5929
intro 5930
dne 5931
intro 5932
mp 488 5811 5933
mp 204 5807 5934
intro 5935
= 0 17
imp 5937 89
= 2 112
imp 5939 89
all 5940
imp 5941 89
spec 2988 17 2989
spec 97 17 2127
mp 5942 5943 5944
subst 191 0 17 2127 2994
mp 505 2127 5946
intro 5947
mp 5938 5945 5948
mp 499 5936 5949
intro 5950
imp 4831 89
= 7 252
imp 5953 89
all 5954
imp 5955 89
imp 5952 5956
spec 486 112 2127
spec 5957 51 5958
mp 5389 5959 2127
mp 495 5951 5960
mp 104 2127 5961
intro 5962
= 1 5
= 304 253
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 1306 5969
imp 5970 89
imp 5971 89
imp 1394 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 1302 5977
imp 495 5978
imp 5979 89
imp 1598 5980
imp 5981 89
imp 5982 89
imp 1628 5983
imp 5984 89
= 304 691
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 1306 5990
imp 5991 89
imp 5992 89
imp 4406 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 1302 5998
imp 1500 5999
imp 6000 89
imp 1598 6001
imp 6002 89
imp 6003 89
imp 4392 6004
imp 6005 89
imp 6006 191
spec 1621 112 2127
spec 6007 1 6008
imp 5031 89
imp 204 6010
imp 6011 89
imp 6012 89
imp 5487 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 308 6018
imp 1500 6019
imp 6020 89
imp 855 6021
imp 6022 89
imp 6023 89
imp 5472 6024
imp 6025 89
subst 6026 17 0 2127 2127
mp 5985 6009 6027
refl 1
law 6029
subst 5964 1 0 6028 6030
imp 297 393
imp 558 5972
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 1302 6037
imp 495 6038
imp 6039 89
imp 6032 6040
imp 6041 89
imp 6042 89
imp 504 6043
imp 6044 89
spec 6007 5 6008
imp 191 505
imp 1552 6013
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 308 6052
imp 1500 6053
imp 6054 89
imp 6047 6055
imp 6056 89
imp 6057 89
imp 1506 6058
imp 6059 89
subst 6060 17 0 2127 2127
mp 6045 6046 6061
subst 5391 0 1 6031 6062
mp 104 2127 6063
intro 6064
mp 5390 5963 6065
intro 6066
dne 6067
mp 104 2127 6068
intro 6069
imp 5411 191
imp 1505 6071
imp 5432 191
imp 4593 6073
all 6074
spec 1626 112 2127
spec 6075 17 6076
spec 6072 1 6077
mp 503 6078 2127
mp 1642 6079 2127
subst 5964 1 0 6080 6030
spec 6072 5 6077
mp 503 6082 2127
mp 584 6083 2127
subst 5391 0 1 6081 6084
mp 104 2127 6085
intro 6086
mp 5389 6070 6087
intro 6088
dne 6089
intro 6090
intro 6091
gen 6092
gen 6093
gen 6094
gen 6095
mp 1648 5388 6096
intro 6097
mp 392 2127 2127
intro 6099
intro 6100
mp 472 2127 6101
intro 6102
dne 6103
mp 391 6104 2127
intro 6105
intro 6106
gen 6107
gen 6108
gen 6109
mp 1627 6098 6110
intro 6111
mp 1616 2127 2127
intro 6113
intro 6114
mp 1618 2127 6115
intro 6116
dne 6117
mp 1598 2127 2127
intro 6119
intro 6120
mp 1615 6118 6121
intro 6122
dne 6123
mp 297 6124 2994
intro 6125
gen 6126
gen 6127
mp 1622 6112 6128
intro 6129
imp 4680 4980
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 1487 6135
imp 4600 6136
imp 6137 89
imp 1983 6138
imp 6139 89
imp 6140 89
imp 5415 6141
imp 6142 89
imp 6143 6135
imp 1487 6144
imp 4600 6145
imp 4689 191
= 330 401
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 451 6152
imp 6153 89
imp 6154 89
imp 5656 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 387 6160
imp 4694 6161
imp 6162 89
imp 394 6163
imp 6164 89
imp 6165 89
imp 6147 6166
imp 6167 89
imp 6168 6160
imp 387 6169
imp 4694 6170
all 6171
spec 478 127 2127
spec 6172 112 6173
spec 6146 17 6174
mp 1500 6175 2127
mp 945 6176 2127
mp 1578 6177 2127
+ 691 1
= 6179 17
imp 6180 89
all 6181
imp 6182 89
* 17 309
= 4210 6184
imp 6185 89
all 6186
imp 6187 89
+ 6184 1
= 6189 5
imp 6190 89
all 6191
imp 6192 89
imp 6193 5465
imp 6188 6194
= 1995 17
imp 6196 89
all 6197
imp 6198 89
imp 108 5660
imp 6199 6200
all 6201
spec 125 420 2127
spec 6202 3730 6203
spec 6195 5 6204
mp 1561 6205 2127
imp 5476 1363
imp 6207 89
imp 6208 89
imp 232 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
= 4788 3529
imp 6218 89
all 6219
imp 6220 89
+ 3534 4786
= 17 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
imp 6229 89
imp 4534 6230
imp 6231 89
imp 6232 89
imp 232 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
= 1557 127
imp 6242 89
all 6243
imp 6244 89
imp 3592 4620
all 6246
all 6247
* 127 511
s 6249
+ 6250 1
= 6251 3598
imp 6252 89
all 6253
imp 6254 89
+ 3603 6249
= 17 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6255 6261
imp 6262 89
imp 6263 89
imp 6248 6264
imp 6265 89
imp 6266 89
imp 232 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 5516 6193
imp 6275 6276
imp 6245 6277
imp 2086 6278
= 4210 252
imp 6280 89
all 6281
imp 6282 89
imp 3654 4710
all 6284
all 6285
= 563 3660
imp 6287 89
all 6288
imp 6289 89
+ 3665 127
= 17 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6290 6296
imp 6297 89
imp 6298 89
imp 6286 6299
imp 6300 89
imp 6301 89
imp 232 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 5554 108
imp 6310 6311
imp 6283 6312
imp 2244 6313
all 6314
= 1995 112
imp 6316 89
all 6317
imp 6318 89
= 169 2878
imp 6320 89
all 6321
imp 6322 89
imp 6323 5607
all 6324
all 6325
s 2249
* 6327 5
s 6328
= 563 6329
imp 6330 89
all 6331
imp 6332 89
* 1 6329
+ 6334 127
= 17 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
imp 6342 89
imp 6326 6343
imp 6344 89
imp 6345 89
imp 232 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 510 5607
all 6355
all 6356
imp 6357 547
imp 6358 89
imp 6359 89
imp 232 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 108
imp 6354 6369
imp 6319 6370
imp 2761 6371
all 6372
all 6373
imp 5697 1464
imp 6375 89
imp 6376 89
imp 232 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 510 5694
all 6386
all 6387
imp 6388 547
imp 6389 89
imp 6390 89
imp 232 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 108
imp 6385 6400
imp 132 6401
imp 2873 6402
all 6403
all 6404
all 6405
spec 1495 252 2127
spec 6406 329 6407
spec 6374 17 6408
spec 6315 3730 6409
spec 6279 5 6410
spec 4907 252 4912
mp 3030 6412 4914
mp 4600 6413 2127
mp 1990 6411 6414
mp 840 6415 2127
* 112 511
s 6417
+ 6418 1
= 6419 3598
imp 6420 89
all 6421
imp 6422 89
+ 3603 6417
= 17 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
imp 6431 89
imp 6248 6432
imp 6433 89
imp 6434 89
imp 232 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 5831 6443
imp 752 4710
all 6445
all 6446
* 112 1509
s 6448
+ 6449 1
= 6450 758
imp 6451 89
all 6452
imp 6453 89
+ 763 6448
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6454 6460
imp 6461 89
imp 6462 89
imp 6447 6463
imp 6464 89
imp 6465 89
imp 232 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 5656 6474
all 6475
spec 1248 252 2127
spec 6476 112 6477
spec 6444 1 6478
mp 1552 6479 2127
mp 6241 6416 6480
mp 6217 6481 2127
mp 6183 6206 6482
intro 6483
mp 1561 2127 2127
intro 6485
intro 6486
mp 1563 2127 6487
intro 6488
dne 6489
mp 1561 6484 6490
intro 6491
mp 1556 2127 2127
intro 6493
intro 6494
mp 1563 2127 6495
intro 6496
dne 6497
mp 1556 6492 6498
intro 6499
mp 1564 2127 2127
intro 6501
intro 6502
mp 1566 2127 6503
intro 6504
dne 6505
mp 1564 6500 6506
intro 6507
mp 1552 2127 2127
intro 6509
intro 6510
mp 1566 2127 6511
intro 6512
dne 6513
mp 1552 6508 6514
intro 6515
mp 1567 6516 2127
mp 5451 2127 6517
intro 6518
gen 6519
mp 1569 6178 6520
intro 6521
dne 6522
intro 6523
intro 6524
intro 6525
intro 6526
intro 6527
gen 6528
gen 6529
gen 6530
gen 6531
gen 6532
mp 1596 6130 6533
intro 6534
= 882 5
imp 6536 89
all 6537
imp 6538 89
imp 192 121
imp 6539 6540
spec 1344 5 2127
spec 6541 1 6542
= 1501 127
imp 6544 89
all 6545
imp 6546 89
imp 3558 1525
all 6548
all 6549
= 1557 3563
imp 6551 89
all 6552
imp 6553 89
+ 3568 252
= 17 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6554 6560
imp 6561 89
imp 6562 89
imp 6550 6563
imp 6564 89
imp 6565 89
imp 232 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 1552 6539
imp 6574 6575
imp 6547 6576
= 2361 252
imp 6578 89
all 6579
imp 6580 89
imp 2600 4620
all 6582
all 6583
imp 6584 3639
imp 6585 89
imp 6586 89
imp 232 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 5831 1341
imp 6595 6596
imp 6581 6597
all 6598
= 4685 112
imp 6600 89
all 6601
imp 6602 89
imp 2634 4710
all 6604
all 6605
= 563 2639
imp 6607 89
all 6608
imp 6609 89
+ 2644 127
= 17 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 6618 89
imp 6606 6619
imp 6620 89
imp 6621 89
imp 232 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 4724 1341
imp 6630 6631
imp 6603 6632
all 6633
all 6634
imp 5610 1464
imp 6636 89
imp 6637 89
imp 232 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6368 1341
imp 6646 6647
imp 132 6648
all 6649
all 6650
all 6651
spec 1482 127 2127
spec 6652 112 6653
spec 6635 17 6654
spec 6599 5 6655
spec 6577 1 6656
mp 132 6657 2127
mp 1475 6658 2127
mp 558 6659 2127
mp 1341 6543 6660
spec 2970 1 2971
imp 1552 308
imp 4680 308
all 6664
spec 835 127 2127
mp 1487 6666 2127
spec 6665 17 6667
spec 6663 1 6668
mp 558 6669 2127
mp 308 6662 6670
subst 5964 1 0 2127 6030
mp 2968 6671 6672
intro 6673
mp 192 6661 6674
intro 6675
intro 6676
intro 6677
intro 6678
gen 6679
gen 6680
gen 6681
gen 6682
gen 6683
mp 1496 6535 6684
intro 6685
imp 4680 89
all 6687
imp 5656 89
all 6689
imp 6690 89
spec 1349 252 2127
spec 6691 1 6692
= 3510 112
imp 6694 89
all 6695
imp 6696 89
= 3518 5
imp 6698 89
all 6699
imp 6700 89
imp 5820 6563
imp 6702 89
imp 6703 89
imp 232 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
s 2038
+ 6713 1
= 6714 3563
imp 6715 89
all 6716
imp 6717 89
+ 3568 2038
= 17 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6718 6724
imp 6725 89
imp 6726 89
imp 5820 6727
imp 6728 89
imp 6729 89
imp 232 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
s 2041
+ 6739 1
= 6740 2605
imp 6741 89
all 6742
imp 6743 89
+ 2610 2041
= 17 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6744 6750
imp 6751 89
imp 6752 89
imp 5854 6753
imp 6754 89
imp 6755 89
imp 232 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
= 4834 1
imp 5878 6765
imp 6764 6766
imp 2634 5607
all 6768
all 6769
imp 6770 6619
imp 6771 89
imp 6772 89
imp 232 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6770 3012
imp 6782 89
imp 6783 89
imp 232 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 104
imp 6781 6793
all 6794
imp 6388 1363
imp 6796 89
imp 6797 89
imp 232 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6399 104
imp 6806 6807
all 6808
all 6809
spec 1379 395 2127
spec 6810 127 6811
spec 6795 882 6812
spec 6767 17 6813
imp 1069 4710
all 6815
all 6816
* 329 5
s 6818
= 6740 6819
imp 6820 89
all 6821
imp 6822 89
* 1 6819
+ 6824 2041
= 17 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6823 6830
imp 6831 89
imp 6832 89
imp 6817 6833
imp 6834 89
imp 6835 89
imp 232 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
+ 2402 309
= 169 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 4710
all 6850
all 6851
+ 511 252
s 6853
* 6854 5
s 6855
= 4055 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 3867
= 17 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
imp 6869 89
imp 6852 6870
imp 6871 89
imp 6872 89
imp 232 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 4724 6881
+ 2668 395
= 169 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 5607
all 6888
all 6889
+ 1509 127
s 6891
* 6892 5
s 6893
= 4340 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 4334
= 17 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
imp 6907 89
imp 6890 6908
imp 6909 89
imp 6910 89
imp 232 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 5743 6919
all 6920
= 4210 2605
imp 6922 89
all 6923
imp 6924 89
+ 2610 395
= 17 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
imp 6933 89
imp 6584 6934
imp 6935 89
imp 6936 89
imp 232 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6606 3012
imp 6946 89
imp 6947 89
imp 232 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 399 5694
all 6957
all 6958
imp 6959 436
imp 6960 89
imp 6961 89
imp 232 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
+ 2799 395
= 169 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 5694
all 6976
all 6977
+ 2402 127
s 6979
* 6980 5
s 6981
= 1405 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 1403
= 17 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
imp 6995 89
imp 6978 6996
imp 6997 89
imp 6998 89
imp 232 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 6970 7007
all 7008
all 7009
imp 6956 7010
v n15
* 5 7012
s 7013
+ 7014 1
= 7015 258
imp 7016 89
all 7017
imp 7018 89
+ 263 7013
= 127 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7019 7025
imp 7026 89
imp 251 7027
imp 399 7028
all 7029
all 7030
imp 7031 436
imp 7032 89
imp 7033 89
imp 232 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 1399 7028
all 7043
all 7044
imp 7045 1423
imp 7046 89
imp 7047 89
imp 232 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7042 7056
all 7057
all 7058
imp 5743 7059
all 7060
spec 1440 395 2127
spec 7061 252 7062
spec 7011 112 7063
mp 6945 7064 2127
spec 6921 5 7065
spec 6882 1 7066
mp 4680 7067 2127
subst 6844 1037 127 2127 7068
mp 6738 6814 7069
mp 6712 7070 2127
= 882 882
= 3510 4834
imp 7073 89
spec 7074 1 2127
refl 882
law 7076
mp 7072 7075 7077
intro 7078
subst 6701 882 17 7071 7079
mp 6697 2127 7080
intro 7081
gen 7082
mp 6688 6693 7083
intro 7084
dne 7085
mp 886 2127 7086
intro 7087
gen 7088
mp 131 2127 7089
intro 7090
dne 7091
intro 7092
intro 7093
intro 7094
gen 7095
gen 7096
gen 7097
gen 7098
gen 7099
mp 1483 6686 7100
intro 7101
imp 752 527
all 7103
all 7104
imp 7105 772
imp 7106 89
imp 7107 89
imp 232 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
+ 400 748
= 169 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 527
all 7122
all 7123
+ 395 420
s 7125
* 7126 5
s 7127
= 1405 7128
imp 7129 89
all 7130
imp 7131 89
* 1 7128
+ 7133 1403
= 17 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 7132 7139
imp 7140 89
imp 7141 89
imp 7124 7142
imp 7143 89
imp 7144 89
imp 232 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7116 7153
all 7154
imp 1436 7155
all 7156
imp 236 416
all 7158
all 7159
imp 7160 343
imp 7161 89
imp 7162 89
imp 232 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 3272 416
all 7172
all 7173
= 3238 3279
imp 7175 89
all 7176
imp 7177 89
+ 3284 3232
= 17 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7178 7184
imp 7185 89
imp 7186 89
imp 7174 7187
imp 7188 89
imp 7189 89
imp 232 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7171 7198
all 7199
ind 1436
+ 400 0
= 169 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 527
all 7207
all 7208
s 3195
* 7210 5
s 7211
= 330 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 112
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
imp 7225 89
imp 7209 7226
imp 7227 89
imp 7228 89
imp 232 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
= 1 69
= 70 17
imp 236 527
all 7240
all 7241
imp 7242 343
imp 7243 89
imp 7244 89
imp 232 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 721
spec 723 112 2127
spec 7254 1 7255
mp 7171 7256 2127
subst 5964 1 51 7257 6030
spec 53 5 2127
subst 7239 51 1 7258 7259
refl 59
law 7261
subst 7238 59 5 7260 7262
imp 1069 527
all 7264
all 7265
= 1557 6819
imp 7267 89
all 7268
imp 7269 89
+ 6824 252
= 17 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7270 7276
imp 7277 89
imp 7278 89
imp 7266 7279
imp 7280 89
imp 7281 89
imp 232 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
= 1 3917
add0 17
law 7292
refl 2322
law 7294
subst 7291 2322 17 7293 7295
subst 7290 17 2322 7296 2127
subst 7237 5 59 7263 7297
intro 7298
gen 7299
mp 7200 7201 7300
= 5 3730
imp 7302 89
imp 5487 7303
imp 7304 89
imp 7305 89
all 7306
imp 1653 1525
all 7308
all 7309
imp 7310 1673
imp 7311 89
imp 7312 89
imp 232 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
* 1 395
= 5 7322
imp 7323 89
imp 5516 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7321 7329
imp 752 4620
all 7331
all 7332
imp 7333 772
imp 7334 89
imp 7335 89
imp 232 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
* 1 309
= 5 7345
imp 7346 89
imp 4724 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7344 7352
all 7353
spec 808 127 2127
spec 7354 5 7355
spec 7330 1 7356
mp 7116 7357 2127
+ 511 1649
= 169 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 1525
all 7364
all 7365
+ 309 531
s 7367
* 7368 5
s 7369
= 3435 7370
imp 7371 89
all 7372
imp 7373 89
* 1 7370
+ 7375 1942
= 17 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7374 7381
imp 7382 89
imp 7383 89
imp 7366 7384
imp 7385 89
imp 7386 89
imp 232 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
+ 1509 2091
= 169 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 4620
all 7401
all 7402
s 7117
* 7404 5
s 7405
= 330 7406
imp 7407 89
all 7408
imp 7409 89
* 1 7406
+ 7411 112
= 17 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7410 7417
imp 7418 89
imp 7419 89
imp 7403 7420
imp 7421 89
imp 7422 89
imp 232 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
* 882 252
* 4834 395
= 7433 1
* 112 3730
* 127 691
= 7436 3510
subst 3327 5 3730 2127 3344
refl 7435
law 7439
subst 7437 3730 5 7438 7440
* 1 1219
= 1 7436
= 7436 1
* 798 252
* 452 1
* 5 3510
= 7446 7447
spec 86 1 2127
spec 85 112 7449
spec 7448 252 7450
= 7433 7322
= 3510 3714
spec 66 112 2127
spec 7453 1 7454
refl 7432
law 7456
subst 7452 882 798 7455 7457
= 1 7433
* 4834 1
* 127 59
= 7460 7461
* 3512 1
* 252 59
= 7463 7464
all 7465
spec 86 112 2127
spec 7466 1 7467
spec 7462 252 7468
subst 7459 7432 7435 7469 7457
subst 7444 7432 7445 7458 7470
subst 7444 7445 7442 7451 7471
subst 7443 7435 7442 7472 7440
subst 7434 7445 7442 7451 7458
subst 7434 7442 7435 7473 7474
subst 7434 7435 148 7441 7475
imp 1069 4620
all 7477
all 7478
* 2041 511
s 7480
+ 7481 1
= 7482 6819
imp 7483 89
all 7484
imp 7485 89
+ 6824 7480
= 17 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7486 7492
imp 7493 89
imp 7494 89
imp 7479 7495
imp 7496 89
imp 7497 89
imp 232 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
s 133
+ 127 168
+ 252 112
s 7509
= 7510 1
+ 51 3898
+ 252 329
= 1 7513
= 7513 1
+ 127 2300
+ 252 3904
= 7517 1
+ 51 133
+ 51 7509
= 7520 304
= 1501 4287
spec 15 127 2127
spec 7522 17 7523
refl 7519
law 7525
subst 7521 133 3898 7524 7526
+ 252 304
+ 51 1501
= 7528 7529
+ 395 8
+ 5 2361
= 7531 7532
all 7533
spec 34 127 2127
spec 7534 51 7535
spec 7530 17 7536
subst 7518 7519 7512 7527 7537
= 7513 1501
= 329 1
= 113 2023
spec 15 17 2127
spec 7541 51 7542
= 1 3909
= 3909 1
= 3918 193
refl 2323
law 7547
subst 7546 2322 17 7293 7548
addS 17 0
law 7550
subst 7545 2323 168 7549 7551
refl 2317
law 7553
subst 7544 2317 168 7552 7554
subst 7540 2317 2300 7543 7555
refl 7508
law 7557
subst 7539 168 2300 7556 7558
subst 7515 7516 7512 7538 7559
subst 7514 7508 7512 7560 7558
+ 112 252
+ 7562 51
= 7563 1
+ 51 127
+ 17 7565
+ 112 304
+ 51 113
= 7567 7568
+ 127 8
+ 5 128
= 7570 7571
all 7572
spec 34 17 2127
spec 7573 51 7574
spec 7569 127 7575
+ 112 2356
= 7577 113
spec 7522 51 7523
refl 3941
law 7580
subst 7578 3914 7565 7579 7581
+ 7562 1
+ 112 1501
= 7583 7584
+ 127 5
+ 7586 1
= 7587 7570
all 7588
spec 23 17 2127
spec 7589 127 7590
spec 7585 51 7591
subst 7564 3941 7566 7582 7592
subst 7564 7566 7512 7576 7593
= 1 7563
+ 7562 0
s 7596
= 7597 193
add0 3898
law 7599
refl 3957
law 7601
subst 7598 3956 3898 7600 7602
addS 3898 0
law 7604
subst 7564 3957 3899 7603 7605
refl 3938
law 7607
subst 7595 3938 3899 7606 7608
= 7510 193
refl 7507
law 7611
subst 7610 133 3898 7524 7612
subst 7511 3899 3938 7609 7613
subst 7511 3938 7512 7594 7614
subst 7511 7512 7508 7561 7615
+ 511 309
= 169 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 1525
all 7622
all 7623
+ 309 252
s 7625
* 7626 5
s 7627
= 6714 7628
imp 7629 89
all 7630
imp 7631 89
* 1 7628
+ 7633 2038
= 17 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7632 7639
imp 7640 89
imp 7641 89
imp 7624 7642
imp 7643 89
imp 7644 89
imp 232 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
+ 1509 400
= 169 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 4620
all 7659
all 7660
s 1395
* 7662 5
s 7663
= 330 7664
imp 7665 89
all 7666
imp 7667 89
* 1 7664
+ 7669 112
= 17 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7668 7675
imp 7676 89
imp 7677 89
imp 7661 7678
imp 7679 89
imp 7680 89
imp 232 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
s 7654
= 169 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 4620
all 7695
all 7696
s 7662
* 7698 5
s 7699
= 6419 7700
imp 7701 89
all 7702
imp 7703 89
* 1 7700
+ 7705 6417
= 17 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7704 7711
imp 7712 89
imp 7713 89
imp 7697 7714
imp 7715 89
imp 7716 89
imp 232 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7689 7725
spec 6476 133 6477
spec 7726 882 7727
= 4055 7664
imp 7729 89
all 7730
imp 7731 89
+ 7669 3867
= 17 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7732 7738
imp 7739 89
imp 7740 89
imp 7661 7741
imp 7742 89
imp 7743 89
imp 232 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 5516 7752
spec 7753 1 2127
mp 5487 7754 2127
mp 7653 7728 7755
subst 7506 7507 7508 7616 7756
subst 7431 7432 148 7476 7757
intro 7758
mp 7302 2127 2127
intro 7760
intro 7761
mp 7304 2127 7762
intro 7763
dne 7764
mp 7302 7759 7765
intro 7766
mp 5487 2127 2127
intro 7768
intro 7769
mp 7304 2127 7770
intro 7771
dne 7772
mp 5487 7767 7773
intro 7774
mp 7305 7775 2127
mp 7395 2127 7776
intro 7777
gen 7778
mp 7307 7358 7779
intro 7780
dne 7781
intro 7782
gen 7783
intro 7784
gen 7785
mp 7157 7301 7786
intro 7787
gen 7788
gen 7789
gen 7790
mp 1441 7102 7791
intro 7792
imp 1656 3087
imp 7794 89
imp 7795 89
imp 232 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 1684 104
imp 7804 7805
all 7806
all 7807
imp 1378 7808
all 7809
imp 328 3174
imp 7811 89
imp 7812 89
imp 232 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 354 104
imp 7821 7822
all 7823
all 7824
ind 1378
imp 7171 721
spec 723 17 2127
spec 7827 1 7828
mp 354 7829 2127
subst 5964 1 51 7830 6030
spec 7827 5 7828
mp 7821 7832 2127
subst 5391 51 1 7831 7833
intro 7834
intro 7835
gen 7836
gen 7837
mp 7825 7826 7838
= 17 3714
imp 7840 89
imp 5351 7841
imp 7842 89
imp 7843 89
all 7844
imp 6550 4187
imp 7846 89
imp 7847 89
imp 232 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 7303
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 5277 7861
imp 4785 772
imp 7863 89
imp 7864 89
imp 232 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 4634 7324
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7873 7878
all 7879
spec 808 112 2127
spec 7880 17 7881
spec 7862 5 7882
mp 7804 7883 2127
= 17 3730
imp 7885 89
imp 7856 7886
imp 7887 89
imp 7888 89
all 7889
imp 6584 5867
imp 7891 89
imp 7892 89
imp 232 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 7324
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 5317 7906
spec 7354 112 7355
spec 7907 5 7908
mp 5266 7909 2127
= 112 17
= 3834 1
mp 7885 2127 2127
intro 7913
intro 7914
mp 7887 2127 7915
intro 7916
dne 7917
subst 2212 17 3730 7918 2290
= 3834 7322
imp 6550 3577
imp 7921 89
imp 7922 89
imp 232 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
= 1557 2605
imp 7932 89
all 7933
imp 7934 89
+ 2610 252
= 17 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7935 7941
imp 7942 89
imp 7943 89
imp 6584 7944
imp 7945 89
imp 7946 89
imp 232 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7901 5391
imp 7955 7956
imp 6956 104
imp 6630 7958
all 7959
spec 7960 5 2127
spec 7957 1 7961
= 112 253
imp 7963 89
imp 7931 7964
mp 7931 2127 2127
intro 7966
intro 7967
mp 7965 2127 7968
intro 7969
dne 7970
mp 7931 7962 7971
mp 7856 2127 2127
intro 7973
intro 7974
mp 7887 2127 7975
intro 7976
dne 7977
mp 7856 7972 7978
refl 253
law 7980
subst 7920 5 1 7979 7981
subst 7912 3730 17 7919 7982
mp 7963 2127 2127
intro 7984
intro 7985
mp 7965 2127 7986
intro 7987
dne 7988
subst 2204 253 17 7983 7989
mp 7911 2127 7990
intro 7991
gen 7992
mp 7890 7910 7993
intro 7994
dne 7995
mp 37 2127 7996
intro 7997
gen 7998
mp 7845 7884 7999
intro 8000
dne 8001
intro 8002
intro 8003
gen 8004
gen 8005
intro 8006
gen 8007
mp 7810 7839 8008
gen 8009
mp 1380 7793 8010
intro 8011
imp 783 89
all 8013
imp 8014 89
imp 1348 8015
all 8016
imp 720 89
all 8018
imp 8019 89
ind 1348
spec 8018 51 2127
spec 287 1 2127
mp 287 8022 8023
intro 8024
mp 8020 8021 8025
imp 1684 89
all 8027
imp 8028 89
spec 8027 5092 2127
= 4499 1659
imp 8031 89
all 8032
imp 8033 89
+ 1664 4497
= 17 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8034 8040
imp 8041 89
imp 8042 89
imp 1656 8043
imp 8044 89
imp 8045 89
imp 232 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 797 8054
= 4757 758
imp 8056 89
all 8057
imp 8058 89
+ 763 4755
= 17 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
imp 8067 89
imp 7105 8068
imp 8069 89
imp 8070 89
imp 232 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 1394 8079
all 8080
spec 1248 17 2127
spec 8081 5 8082
spec 8055 1 8083
mp 831 8084 2127
mp 1245 8030 8085
intro 8086
mp 8029 2127 8087
intro 8088
gen 8089
mp 1347 2127 8090
intro 8091
dne 8092
intro 8093
gen 8094
mp 8017 8026 8095
gen 8096
mp 1350 8012 8097
intro 8098
+ 148 1
= 8100 17
imp 8101 89
all 8102
imp 8103 89
= 113 148
imp 8105 89
all 8106
imp 8107 89
= 128 146
imp 8109 89
all 8110
imp 8111 89
= 147 5
imp 8113 89
all 8114
imp 8115 89
imp 8116 1117
imp 8112 8117
= 1501 17
imp 8119 89
all 8120
imp 8121 89
imp 108 4831
imp 8122 8123
all 8124
spec 125 17 2127
spec 8125 70 8126
spec 8118 5 8127
= 128 4834
imp 8129 89
all 8130
imp 8131 89
imp 308 8132
spec 903 17 2127
spec 8133 1 8134
spec 2988 1 2989
spec 97 1 2127
mp 97 8136 8137
subst 191 0 1 2127 2994
mp 191 2127 8139
intro 8140
mp 2969 8138 8141
mp 308 8135 8142
mp 8108 8128 8143
= 148 1
imp 8145 8116
spec 110 70 2127
spec 8146 5 8147
mp 1338 8148 2127
mp 8104 8144 8149
intro 8150
* 17 0
mul0 17
law 8153
= 148 882
refl 70
law 8156
subst 8155 1 0 2127 8157
subst 8145 8152 0 8154 8158
= 1 148
subst 8160 70 5 2127 8157
subst 5391 70 0 8159 8161
mp 393 2127 8162
intro 8163
mp 192 8151 8164
mp 117 2127 8165
intro 8166
gen 8167
mp 1340 2127 8168
intro 8169
dne 8170
intro 8171
intro 8172
gen 8173
gen 8174
mp 1345 8099 8175
intro 8176
imp 296 89
spec 198 1 2127
mp 192 8179 2127
imp 1642 89
all 8181
imp 8182 89
imp 4427 89
all 8184
imp 8185 89
subst 3327 5 193 2127 3344
= 1265 691
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 1263 8192
imp 8193 89
imp 8194 89
imp 4406 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 1259 8200
imp 1500 8201
imp 8202 89
imp 1255 8203
imp 8204 89
imp 8205 89
imp 4392 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
spec 1291 17 2127
mp 5050 5058 2127
mp 383 8212 8213
spec 8211 1 8214
subst 8186 193 5 8187 8215
mp 8183 2127 8216
intro 8217
gen 8218
mp 196 8180 8219
intro 8220
dne 8221
mp 1335 2127 8222
intro 8223
spec 1333 0 2127
imp 391 297
imp 7171 863
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 308 8231
imp 383 8232
imp 8233 89
imp 299 8234
imp 8235 89
imp 8236 89
imp 8226 8237
imp 8238 89
spec 1328 5 2127
subst 8239 0 1 6672 8240
mp 376 8225 8241
intro 8242
mp 1335 2127 8243
intro 8244
mp 192 8224 8245
intro 8246
dne 8247
mp 1335 2127 8248
intro 8249
imp 391 8239
spec 1331 5 2127
spec 8251 1 8252
mp 296 8253 2127
mp 376 8225 8254
intro 8255
mp 1335 2127 8256
intro 8257
mp 8178 8250 8258
intro 8259
dne 8260
gen 8261
gen 8262
mp 1337 8177 8263
intro 8264
intro 2994
mp 298 2127 8266
mp 299 2127 8266
spec 181 51 2127
imp 121 1253
imp 383 8270
imp 108 1253
imp 303 8272
all 8273
spec 125 216 2127
spec 8274 5 8275
spec 8271 51 8276
mp 303 8277 2127
mp 296 8278 2127
mp 1791 8269 8279
intro 8280
dne 8281
intro 8282
intro 8283
mp 370 8268 8284
intro 8285
mp 373 8267 8286
intro 8287
intro 8288
gen 8289
gen 8290
mp 1332 8265 8291
intro 8292
mp 1297 2127 8266
mp 1298 2127 8266
spec 181 0 2127
= 2 0
imp 8297 89
all 8298
imp 8299 89
imp 97 308
imp 1302 8301
spec 4910 0 4911
spec 8302 0 8303
mp 1302 8304 2127
spec 92 0 2127
mp 8300 8305 8306
mp 1302 8296 8307
intro 8308
dne 8309
intro 8310
intro 8311
mp 1322 8295 8312
intro 8313
mp 1325 8294 8314
intro 8315
gen 8316
mp 1329 8293 8317
intro 8318
s 6
= 8320 0
imp 8321 191
= 304 256
imp 8323 89
all 8324
imp 8325 89
= 8 1264
imp 8327 89
all 8328
imp 8329 89
s 1264
+ 8331 1
= 8332 452
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8330 8337
imp 8338 89
imp 8339 89
imp 447 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8326 8345
imp 383 8346
imp 8347 89
imp 8322 8348
imp 8349 89
imp 8350 89
imp 392 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 1289 8356
all 8357
= 51 0
imp 8359 191
= 304 51
imp 8361 89
all 8362
imp 8363 89
= 217 355
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 1296 8369
imp 8370 89
imp 8371 89
imp 831 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8364 8377
imp 303 8378
imp 8379 89
imp 8360 8380
imp 8381 89
imp 8382 89
imp 1597 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
ind 1289
imp 8359 297
= 217 1307
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 1296 8395
imp 8396 89
imp 8397 89
imp 720 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8364 8403
imp 1253 8404
imp 8405 89
imp 8390 8406
imp 8407 89
imp 8408 89
imp 1297 8409
imp 8410 89
spec 8386 0 2127
spec 378 1 2127
spec 377 51 8413
mp 1253 8414 2127
mp 8411 8412 8415
intro 8416
mp 8388 8389 8417
= 256 0
imp 8419 191
= 304 1264
imp 8421 89
all 8422
imp 8423 89
= 8 756
imp 8425 89
all 8426
imp 8427 89
s 756
+ 8429 1
= 8430 253
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 8428 8435
imp 8436 89
imp 8437 89
imp 1394 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8424 8443
imp 495 8444
imp 8445 89
imp 8420 8446
imp 8447 89
imp 8448 89
imp 1628 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
= 304 329
imp 8455 89
all 8456
imp 8457 89
imp 4524 191
= 8 420
imp 8460 89
all 8461
imp 8462 89
+ 756 1
= 8464 253
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8463 8469
imp 8470 89
imp 8471 89
imp 1394 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8458 8477
imp 495 8478
imp 8479 89
imp 8459 8480
imp 8481 89
imp 8482 89
imp 1628 8483
imp 8484 89
imp 8485 8477
imp 8458 8486
imp 495 8487
spec 4431 6 4432
spec 8488 1 8489
mp 383 8490 2127
spec 483 5 2127
mp 1259 8491 8492
mp 1286 8493 2127
= 1264 0
imp 8495 191
= 304 756
imp 8497 89
all 8498
imp 8499 89
= 8 1657
imp 8501 89
all 8502
imp 8503 89
s 1657
+ 8505 1
= 8506 691
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
imp 8513 89
imp 4406 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8500 8519
imp 1500 8520
imp 8521 89
imp 8496 8522
imp 8523 89
imp 8524 89
imp 4392 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8419 1254
imp 4458 8438
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8424 8536
imp 495 8537
imp 8538 89
imp 8531 8539
imp 8540 89
imp 8541 89
imp 4438 8542
imp 8543 89
spec 8528 6 2127
imp 191 4524
imp 4558 6013
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 308 8551
imp 1500 8552
imp 8553 89
imp 8546 8554
imp 8555 89
imp 8556 89
imp 4525 8557
imp 8558 89
= 4492 1264
imp 8560 89
all 8561
imp 8562 89
= 4833 5
imp 8564 89
all 8565
imp 8566 89
= 8 4832
imp 8568 89
all 8569
imp 8570 89
= 452 1
imp 8571 8572
imp 8567 8573
spec 214 798 2127
spec 8574 256 8575
= 8430 5
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8581 8428
spec 490 256 2127
spec 8582 798 8583
mp 8337 8584 2127
mp 8563 8576 8585
mp 1269 8586 2127
imp 4458 8559
imp 1500 8588
= 169 310
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 204 8594
imp 8595 89
imp 8596 89
imp 4634 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 308 8602
imp 4600 8603
imp 8604 89
imp 855 8605
imp 8606 89
imp 8607 89
imp 4594 8608
imp 8609 89
imp 4406 8610
imp 4600 8611
all 8612
spec 880 112 2127
spec 8613 6 8614
spec 8589 798 8615
mp 495 8616 2127
mp 4523 8617 4818
subst 8559 798 256 8587 8618
mp 8544 8545 8619
intro 8620
mp 8530 2127 8621
intro 8622
imp 8419 393
imp 558 8438
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8424 8629
imp 495 8630
imp 8631 89
imp 8624 8632
imp 8633 89
imp 8634 89
imp 504 8635
imp 8636 89
spec 8528 5 2127
imp 8495 505
imp 1552 8514
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8500 8644
imp 1500 8645
imp 8646 89
imp 8639 8647
imp 8648 89
imp 8649 89
imp 1506 8650
imp 8651 89
imp 8434 8652
imp 8428 8653
imp 558 8654
imp 8500 8655
imp 1500 8656
= 304 1657
imp 8658 89
all 8659
imp 8660 89
= 756 0
imp 8662 393
= 8 3527
imp 8664 89
all 8665
imp 8666 89
s 3527
+ 8668 1
= 8669 310
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8667 8674
imp 8675 89
imp 8676 89
imp 4634 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8661 8682
imp 4600 8683
imp 8684 89
imp 8663 8685
imp 8686 89
imp 8687 89
imp 4594 8688
imp 8689 89
imp 8510 8690
imp 8504 8691
imp 4406 8692
imp 8661 8693
imp 4600 8694
all 8695
spec 5003 256 5004
spec 8696 5 8697
spec 8657 1 8698
mp 495 8699 2127
spec 483 168 2127
mp 8424 8700 8701
mp 447 8702 2127
= 330 1264
imp 8704 89
all 8705
imp 8706 89
= 25 420
imp 8708 89
all 8709
imp 8710 89
imp 1586 108
imp 8711 8712
spec 125 1 2127
spec 124 168 8714
spec 8713 256 8715
mp 1263 8716 2127
spec 102 168 2127
mp 8707 8717 8718
mp 8330 8703 8719
mp 8336 8720 2127
mp 8637 8638 8721
intro 8722
mp 8530 2127 8723
intro 8724
mp 8337 8623 8725
intro 8726
dne 8727
intro 8728
mp 1269 2127 2127
intro 8730
intro 8731
mp 1271 2127 8732
intro 8733
dne 8734
mp 1269 8729 8735
intro 8736
mp 1263 2127 2127
intro 8738
intro 8739
mp 1271 2127 8740
intro 8741
dne 8742
mp 1263 8737 8743
intro 8744
mp 1272 2127 2127
intro 8746
intro 8747
mp 1274 2127 8748
intro 8749
dne 8750
mp 1272 8745 8751
intro 8752
mp 1274 2127 4947
intro 8754
dne 8755
mp 447 8753 8756
intro 8757
mp 1275 8758 2127
mp 8530 2127 8759
intro 8760
gen 8761
mp 1277 8494 8762
intro 8763
dne 8764
mp 8454 2127 8765
intro 8766
gen 8767
mp 1288 2127 8768
intro 8769
dne 8770
intro 8771
gen 8772
mp 8358 8418 8773
intro 8774
gen 8775
mp 1292 8319 8776
intro 8777
* 252 309
s 8779
+ 8780 1
= 8781 3529
imp 8782 89
all 8783
imp 8784 89
+ 3534 8779
= 17 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8785 8791
imp 8792 89
imp 8793 89
imp 5242 8794
imp 8795 89
imp 8796 89
imp 232 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
= 7 958
imp 8806 89
all 8807
imp 8808 89
* 1 958
+ 8810 5
= 395 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 8809 8816
imp 8817 89
imp 8818 251
imp 3523 8819
all 8820
all 8821
imp 8822 89
imp 8793 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 1084 251
imp 3592 8831
all 8832
all 8833
imp 8834 89
imp 3611 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
= 511 1154
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 1152 8848
imp 8849 89
imp 8850 251
imp 399 8851
all 8852
all 8853
imp 8854 89
imp 435 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
all 8863
all 8864
spec 1177 5 2127
spec 8865 1 8866
spec 1175 329 8867
spec 8843 5069 8868
* 395 400
s 8870
+ 8871 1
= 8872 3598
imp 8873 89
all 8874
imp 8875 89
+ 3603 8870
= 17 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 89
imp 5282 8885
imp 8886 89
imp 8887 89
imp 232 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 3654 4620
all 8897
all 8898
* 309 511
s 8900
+ 8901 1
= 8902 3660
imp 8903 89
all 8904
imp 8905 89
+ 3665 8900
= 17 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
imp 8914 89
imp 8899 8915
imp 8916 89
imp 8917 89
imp 232 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
= 112 225
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 223 8931
imp 8932 89
= 252 244
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 242 8938
imp 8939 89
= 252 1517
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 1516 8945
imp 8946 89
imp 8940 8947
imp 3592 8948
all 8949
all 8950
= 112 8877
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8876 8956
imp 8957 89
imp 8958 89
imp 8951 8959
imp 8960 89
imp 8961 89
imp 8933 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
spec 8924 5 2127
spec 8965 1 2127
* 51 112
s 8970
= 217 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 51
= 127 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
= 304 748
imp 8985 89
all 8986
imp 8987 89
= 304 1649
imp 8989 89
all 8990
imp 8991 89
* 51 127
s 8993
= 7 8994
imp 8995 89
all 8996
imp 8997 89
* 1 8994
+ 8999 5
= 252 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8998 9005
imp 9006 89
* 51 17
s 9008
= 7 9009
imp 9010 89
all 9011
imp 9012 89
* 1 9009
+ 9014 5
= 112 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9013 9020
imp 9021 89
imp 9007 9022
imp 8992 9023
spec 8821 0 2127
spec 9024 51 9025
spec 483 252 2127
mp 8988 9026 9027
mp 8984 9028 2127
mp 232 2127 9029
= 5 309
imp 9031 89
* 256 252
s 9033
= 514 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 512
= 395 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
+ 256 1
= 9048 2091
imp 9049 89
all 9050
imp 9051 89
= 1265 2249
imp 9053 89
all 9054
imp 9055 89
* 1264 395
s 9057
= 7 9058
imp 9059 89
all 9060
imp 9061 89
* 1 9058
+ 9063 5
= 309 9064
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 9062 9069
imp 9070 89
* 1264 127
s 9072
= 7 9073
imp 9074 89
all 9075
imp 9076 89
* 1 9073
+ 9078 5
= 252 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9077 9084
imp 9085 89
imp 9071 9086
imp 9056 9087
* 1 400
imp 1161 8818
imp 3654 9090
all 9091
spec 9092 6 2127
spec 9088 9089 9093
= 1265 6
imp 9095 89
all 9096
imp 9097 89
imp 5082 9098
spec 175 6 2127
spec 9099 309 9100
mp 1445 9101 2127
mp 9052 9094 9102
= 330 511
imp 9104 89
all 9105
imp 9106 89
* 329 395
s 9108
= 7 9109
imp 9110 89
all 9111
imp 9112 89
* 1 9109
+ 9114 5
= 309 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9113 9120
imp 9121 89
= 1512 9058
imp 9123 89
all 9124
imp 9125 89
+ 9063 1510
= 309 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9126 9132
imp 9133 89
imp 9122 9134
imp 9107 9135
* 256 309
s 9137
= 4607 9138
imp 9139 89
all 9140
imp 9141 89
* 1 9138
+ 9143 4605
= 400 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9142 9149
imp 9150 89
imp 1161 9151
imp 2600 9152
all 9153
spec 9154 5 2127
spec 9136 1 9155
mp 1445 9156 2127
all 9092
imp 6323 1194
all 9159
all 9160
= 330 2249
imp 9162 89
all 9163
imp 9164 89
imp 683 9122
imp 9165 9166
imp 9161 9167
s 2668
= 169 9169
imp 9170 89
all 9171
imp 9172 89
* 168 511
s 9174
= 7 9175
imp 9176 89
all 9177
imp 9178 89
* 1 9175
+ 9180 5
= 1509 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 9179 9186
imp 9187 89
imp 9188 1161
imp 9173 9189
all 9190
all 9191
imp 8818 1161
imp 3654 9193
imp 9192 9194
all 9195
* 168 1509
s 9197
= 7 9198
imp 9199 89
all 9200
imp 9201 89
* 1 9198
+ 9203 5
= 2402 9204
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 9202 9209
imp 9210 89
imp 9211 1193
imp 1069 9212
all 9213
all 9214
imp 1084 1193
imp 1201 9216
imp 9215 9217
all 9218
all 9219
* 168 2402
s 9221
= 7 9222
imp 9223 89
all 9224
imp 9225 89
* 1 9222
+ 9227 5
= 2668 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9226 9233
imp 9234 89
= 1509 1077
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 1075 9240
imp 9241 89
imp 9235 9242
imp 1069 9243
all 9244
all 9245
= 400 1125
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 1123 9251
imp 9252 89
imp 9253 9188
imp 1201 9254
imp 9246 9255
all 9256
all 9257
all 9258
* 168 2668
s 9260
= 7 9261
imp 9262 89
all 9263
imp 9264 89
* 1 9261
+ 9266 5
= 2799 9267
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
imp 9265 9272
imp 9273 89
imp 9274 1084
imp 1069 9275
all 9276
all 9277
imp 1208 9211
imp 1201 9279
imp 9278 9280
all 9281
all 9282
all 9283
all 9284
= 5678 1186
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 1184 9290
imp 9291 89
imp 9292 1084
imp 1069 9293
all 9294
all 9295
= 2668 1077
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
imp 1075 9301
imp 9302 89
imp 1208 9303
imp 1201 9304
imp 9296 9305
all 9306
all 9307
all 9308
all 9309
all 9310
spec 1217 252 2127
spec 9311 127 9312
spec 9285 112 9313
spec 9259 17 9314
spec 9220 1649 9315
spec 9196 5 9316
spec 9168 1 9317
mp 9158 9318 2127
mp 3523 9319 2127
mp 251 9320 2127
mp 8818 9157 9321
mp 9047 9103 9322
intro 9323
= 25 400
imp 9325 89
all 9326
imp 9327 89
imp 5391 89
imp 9329 5082
imp 121 9330
spec 210 5 2127
spec 9331 309 9332
= 330 6
imp 9334 89
all 9335
imp 9336 89
imp 9337 121
spec 896 5 2127
spec 9338 309 9339
mp 3523 9340 2127
mp 9328 9333 9341
mp 9032 9342 2127
mp 1445 9324 9343
mp 526 2127 9344
intro 9345
* 17 1509
s 9347
+ 9348 1
* 8320 127
s 9350
= 9349 9351
imp 9352 89
all 9353
imp 9354 89
* 1 9351
+ 9356 9347
= 252 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9355 9362
imp 9363 89
subst 3327 5 309 2127 3344
* 6327 127
s 9366
= 1512 9367
imp 9368 89
all 9369
imp 9370 89
* 1 9367
+ 9372 1510
= 252 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9371 9378
imp 9379 89
* 2091 112
s 9381
= 7 9382
imp 9383 89
all 9384
imp 9385 89
* 1 9382
+ 9387 5
= 127 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9386 9393
imp 9394 89
= 1995 9382
imp 9396 89
all 9397
imp 9398 89
+ 9387 309
= 127 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9399 9405
imp 9406 89
* 2249 127
s 9408
= 2092 9409
imp 9410 89
all 9411
imp 9412 89
* 1 9409
+ 9414 400
= 252 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9413 9420
imp 9421 89
= 7 9409
imp 9423 89
all 9424
imp 9425 89
+ 9414 5
= 252 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9426 9432
imp 9433 89
= 309 1
imp 9434 9435
imp 9422 9436
* 2728 252
s 9438
= 169 9439
imp 9440 89
all 9441
imp 9442 89
* 1 9439
+ 9444 17
= 395 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9443 9450
imp 9451 89
= 7 9439
imp 9453 89
all 9454
imp 9455 89
+ 9444 5
= 395 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9456 9462
imp 9463 89
imp 9464 104
imp 9452 9465
all 9466
= 169 9109
imp 9468 89
all 9469
imp 9470 89
+ 9114 17
= 309 9472
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 9471 9477
imp 9478 89
imp 9122 104
imp 9479 9480
all 9481
all 9482
= 400 664
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 662 9488
imp 9489 89
= 400 676
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 675 9495
imp 9496 89
imp 9497 104
imp 9490 9498
all 9499
all 9500
all 9501
spec 689 112 2127
spec 9502 17 9503
spec 9483 309 9504
spec 9467 395 9505
spec 9437 1 9506
* 2091 252
s 9508
= 1995 9509
imp 9510 89
all 9511
imp 9512 89
* 1 9509
+ 9514 309
= 395 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9513 9520
imp 9521 89
= 2092 2091
imp 9523 89
all 9524
imp 9525 89
= 2250 2249
imp 9527 89
all 9528
imp 9529 89
* 2249 395
s 9531
= 7 9532
imp 9533 89
all 9534
imp 9535 89
* 1 9532
+ 9537 5
= 309 9538
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 9536 9543
imp 9544 89
imp 9545 9434
imp 9530 9546
spec 9092 309 2127
spec 9547 395 9548
spec 92 1649 2127
mp 9526 9549 9550
mp 9522 9551 2127
mp 9407 9507 9552
= 169 1002
imp 9554 89
all 9555
imp 9556 89
* 1 1002
+ 9558 17
= 252 9559
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
imp 9557 9564
imp 9565 89
subst 9566 5 309 2127 2127
mp 9395 9553 9567
subst 9380 395 1 9568 2127
subst 9364 309 5 9365 9569
mp 526 2127 9570
intro 9571
mp 9032 9346 9572
intro 9573
dne 9574
intro 9575
intro 9576
gen 9577
gen 9578
mp 5242 2127 9579
mp 8793 9580 2127
intro 9581
mp 8796 9030 9582
intro 9583
mp 8799 8969 9584
intro 9585
mp 8967 8968 9586
intro 9587
intro 9588
mp 8822 2127 2127
intro 9590
intro 9591
mp 8824 2127 9592
intro 9593
dne 9594
mp 8822 9589 9595
intro 9596
mp 8793 2127 2127
intro 9598
intro 9599
mp 8824 2127 9600
intro 9601
dne 9602
mp 8793 9597 9603
intro 9604
mp 8825 9605 2127
mp 8926 2127 9606
intro 9607
gen 9608
mp 8827 2127 9609
intro 9610
dne 9611
mp 8896 2127 9612
intro 9613
gen 9614
mp 8830 8869 9615
intro 9616
dne 9617
intro 9618
mp 435 2127 2127
intro 9620
intro 9621
mp 821 2127 9622
intro 9623
dne 9624
mp 435 9619 9625
intro 9626
mp 820 2127 2127
intro 9628
intro 9629
mp 821 2127 9630
intro 9631
dne 9632
mp 820 9627 9633
intro 9634
mp 822 2127 2127
intro 9636
intro 9637
mp 824 2127 9638
intro 9639
dne 9640
mp 822 9635 9641
intro 9642
mp 232 2127 2127
intro 9644
intro 9645
mp 824 2127 9646
intro 9647
dne 9648
mp 232 9643 9649
intro 9650
mp 825 9651 2127
mp 8805 2127 9652
intro 9653
gen 9654
mp 827 2127 9655
intro 9656
dne 9657
mp 5239 2127 9658
intro 9659
gen 9660
mp 830 2127 9661
intro 9662
dne 9663
intro 9664
gen 9665
gen 9666
gen 9667
mp 1249 8778 9668
intro 9669
* 329 309
s 9671
= 7 9672
imp 9673 89
all 9674
imp 9675 89
* 1 9672
+ 9677 5
= 400 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9676 9683
imp 9684 89
imp 9685 89
all 9686
imp 1193 89
all 9688
imp 9689 89
= 1509 244
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 242 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
all 9700
spec 746 395 2127
spec 9701 252 9702
spec 9690 5 9703
= 169 9672
imp 9705 89
all 9706
imp 9707 89
+ 9677 17
= 400 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9708 9714
imp 9715 89
* 420 400
s 9717
= 7 9718
imp 9719 89
all 9720
imp 9721 89
* 1 9718
+ 9723 5
= 511 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9722 9729
imp 9730 89
= 169 961
imp 9732 89
all 9733
imp 9734 89
* 1 961
+ 9736 17
= 395 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9735 9742
imp 9743 89
= 7 961
imp 9745 89
all 9746
imp 9747 89
+ 9736 5
= 395 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
* 420 395
s 9757
= 169 9758
imp 9759 89
all 9760
imp 9761 89
* 1 9758
+ 9763 17
= 309 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9762 9769
imp 9770 89
= 7 9758
imp 9772 89
all 9773
imp 9774 89
+ 9763 5
= 309 9776
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 9775 9781
imp 9782 89
imp 9783 104
imp 9771 9784
* 531 309
s 9786
= 169 9787
imp 9788 89
all 9789
imp 9790 89
* 1 9787
+ 9792 17
= 400 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9791 9798
imp 9799 89
= 7 9787
imp 9801 89
all 9802
imp 9803 89
+ 9792 5
= 400 9805
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 9804 9810
imp 9811 89
imp 9812 104
imp 9800 9813
all 9814
* 329 400
s 9816
= 169 9817
imp 9818 89
all 9819
imp 9820 89
* 1 9817
+ 9822 17
= 511 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9821 9828
imp 9829 89
= 7 9817
imp 9831 89
all 9832
imp 9833 89
+ 9822 5
= 511 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9834 9840
imp 9841 89
imp 9842 104
imp 9830 9843
all 9844
all 9845
= 1509 664
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 662 9851
imp 9852 89
= 1509 676
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 675 9858
imp 9859 89
imp 9860 104
imp 9853 9861
all 9862
all 9863
all 9864
spec 689 252 2127
spec 9865 127 9866
spec 9846 17 9867
spec 9815 1 9868
spec 9785 5 9869
= 563 252
imp 9871 89
all 9872
imp 9873 89
imp 9731 9783
imp 9874 9875
imp 399 9189
all 9877
spec 9878 17 2127
spec 9876 1 9879
mp 5533 9880 2127
mp 9685 9881 2127
mp 9756 9870 9882
mp 9744 9883 2127
subst 9731 1 5 9884 2127
mp 9716 2127 9885
intro 9886
gen 9887
mp 9687 9704 9888
intro 9889
dne 9890
intro 9891
intro 9892
intro 9893
gen 9894
gen 9895
gen 9896
gen 9897
gen 9898
gen 9899
gen 9900
mp 1218 9670 9901
intro 9902
imp 562 908
imp 308 9904
all 9905
+ 252 17
+ 9907 1
= 9908 5
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9906 9913
imp 9914 89
imp 9915 89
imp 308 9916
imp 9917 89
imp 9918 89
all 9919
+ 395 112
+ 9921 1
= 9922 5
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 911 9927
imp 9928 89
imp 9929 89
imp 308 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
spec 921 113 2127
spec 9935 5 9936
imp 1193 251
imp 510 9938
all 9939
all 9940
imp 9941 89
imp 1362 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 1161 1132
imp 399 9951
all 9952
all 9953
imp 9954 89
all 9955
imp 1556 908
imp 308 9957
all 9958
= 2361 5
imp 9960 89
all 9961
imp 9962 89
imp 1193 1132
imp 510 9964
all 9965
all 9966
imp 9967 89
all 9968
imp 9969 89
imp 9963 9970
imp 9959 9971
imp 308 9972
= 4685 5
imp 9974 89
all 9975
imp 9976 89
imp 9188 1132
imp 1069 9978
all 9979
all 9980
imp 9981 89
all 9982
imp 9983 89
imp 9977 9984
imp 911 9985
imp 308 9986
all 9987
= 5586 5
imp 9989 89
all 9990
imp 9991 89
= 2402 1077
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
imp 1075 9997
imp 9998 89
imp 9999 1132
imp 1069 10000
all 10001
all 10002
imp 10003 89
all 10004
imp 10005 89
imp 9992 10006
imp 911 10007
imp 308 10008
all 10009
all 10010
spec 1145 127 2127
spec 10011 112 10012
spec 9988 17 10013
spec 9973 1 10014
mp 308 10015 2127
mp 9906 10016 2127
= 1501 9907
imp 10018 89
all 10019
imp 10020 89
= 2361 9921
imp 10022 89
all 10023
imp 10024 89
imp 9926 9963
imp 10025 10026
= 4685 17
imp 10028 89
all 10029
imp 10030 89
imp 108 9977
imp 10031 10032
all 10033
spec 125 127 2127
spec 10034 7586 10035
spec 10027 1 10036
= 7586 7586
spec 10019 5 2127
refl 7586
law 10040
mp 10038 10039 10041
intro 10042
mp 10021 10037 10043
mp 9912 10044 2127
mp 4831 10017 10045
imp 9188 251
imp 1445 10047
all 10048
all 10049
imp 10050 89
imp 1924 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
* 531 112
s 10060
= 563 10061
imp 10062 89
all 10063
imp 10064 89
* 1 10061
+ 10066 127
= 5 10067
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 10065 10072
imp 10073 89
= 127 8811
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 8809 10079
imp 10080 89
= 112 8811
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 8809 10086
imp 10087 89
imp 10081 10088
imp 510 10089
all 10090
all 10091
imp 10092 89
imp 10074 10093
imp 10094 89
imp 10095 89
all 10096
imp 1556 993
imp 308 10098
all 10099
imp 4209 1055
imp 308 10101
all 10102
* 748 127
s 10104
= 169 10105
imp 10106 89
all 10107
imp 10108 89
* 1 10105
+ 10110 17
= 5 10111
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10109 10116
imp 10117 89
= 252 1077
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 1075 10123
imp 10124 89
imp 10125 1091
imp 1445 10126
all 10127
all 10128
imp 10129 89
imp 10118 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 451 10135
imp 10103 10136
imp 499 10137
imp 451 949
imp 308 10139
all 10140
= 5 9737
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
imp 9735 10146
imp 10147 89
= 395 1154
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 1152 10153
imp 10154 89
= 112 1154
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 1152 10160
imp 10161 89
imp 10155 10162
imp 1069 10163
all 10164
all 10165
imp 10166 89
imp 10148 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 562 10172
imp 10141 10173
imp 945 10174
all 10175
spec 1107 1 2127
spec 1106 5 10177
spec 10176 112 10178
spec 10138 17 10179
mp 387 10180 2127
mp 10100 10181 2127
= 9922 17
imp 10183 89
all 10184
imp 10185 89
= 113 9921
imp 10187 89
all 10188
imp 10189 89
+ 309 127
= 128 10191
imp 10192 89
all 10193
imp 10194 89
+ 10191 1
= 10196 5
imp 10197 89
all 10198
imp 10199 89
imp 10200 1117
imp 10195 10201
spec 8125 9907 8126
spec 10202 5 10203
= 2202 9907
spec 10188 252 2127
spec 7541 252 7542
mp 10205 10206 10207
intro 10208
mp 10190 10204 10209
mp 10186 10210 2127
mp 117 10182 10211
= 4210 3563
imp 10213 89
all 10214
imp 10215 89
+ 3568 395
= 17 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10216 10222
imp 10223 89
imp 9211 251
imp 3558 10225
all 10226
all 10227
imp 10228 89
imp 10224 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
spec 10235 1 2127
imp 1193 10088
imp 510 10239
all 10240
all 10241
imp 10242 89
imp 10074 10243
imp 10244 89
spec 10054 17 2127
mp 10074 2127 2127
= 330 400
imp 10248 89
all 10249
imp 10250 89
= 252 9115
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 9113 10256
imp 10257 89
= 127 9115
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 9113 10263
imp 10264 89
imp 10258 10265
imp 10251 10266
= 252 1154
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 1152 10272
imp 10273 89
imp 10155 10274
imp 3558 10275
all 10276
spec 10277 5 2127
spec 10267 1 10278
mp 510 10279 2127
* 329 511
s 10281
= 7 10282
imp 10283 89
all 10284
imp 10285 89
* 1 10282
+ 10287 5
= 1509 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10286 10293
imp 10294 89
imp 10295 10258
imp 10251 10296
imp 9211 10155
imp 3558 10298
all 10299
spec 10300 5 2127
spec 10297 1 10301
mp 510 10302 2127
mp 1193 10303 2127
mp 10081 10280 10304
intro 10305
intro 10306
gen 10307
gen 10308
mp 10242 10247 10309
intro 10310
mp 10245 10246 10311
intro 10312
mp 10056 10238 10313
intro 10314
intro 10315
mp 10092 2127 2127
intro 10317
intro 10318
mp 10094 2127 10319
intro 10320
dne 10321
mp 10092 10316 10322
intro 10323
intro 10247
intro 10325
mp 10094 2127 10326
intro 10327
dne 10328
mp 10074 10324 10329
intro 10330
mp 10095 10331 2127
mp 10237 2127 10332
intro 10333
gen 10334
mp 10097 10212 10335
intro 10336
dne 10337
mp 10059 2127 10338
intro 10339
gen 10340
mp 9956 10046 10341
intro 10342
dne 10343
intro 10344
mp 9912 2127 2127
intro 10346
intro 10347
mp 9914 2127 10348
intro 10349
dne 10350
mp 9912 10345 10351
intro 10352
mp 9906 2127 2127
intro 10354
intro 10355
mp 9914 2127 10356
intro 10357
dne 10358
mp 9906 10353 10359
intro 10360
mp 9915 2127 2127
intro 10362
intro 10363
mp 9917 2127 10364
intro 10365
dne 10366
mp 9915 10361 10367
intro 10368
mp 308 2127 2127
intro 10370
intro 10371
mp 9917 2127 10372
intro 10373
dne 10374
mp 308 10369 10375
intro 10376
mp 9918 10377 2127
mp 9950 2127 10378
intro 10379
gen 10380
mp 9920 9937 10381
intro 10382
dne 10383
gen 10384
gen 10385
gen 10386
gen 10387
mp 1178 9903 10388
intro 10389
= 169 127
imp 10391 89
all 10392
imp 10393 89
imp 1161 10088
imp 10394 10395
all 10396
all 10397
imp 10398 89
all 10399
imp 10400 89
imp 451 10401
all 10402
spec 10402 5 2127
spec 92 5 2127
mp 5168 10404 10405
intro 10406
= 169 420
imp 10408 89
all 10409
imp 10410 89
imp 10411 10395
all 10412
all 10413
imp 10414 89
all 10415
imp 10416 89
imp 1000 10417
imp 10402 10418
all 10419
= 2 17
imp 10421 89
all 10422
imp 10423 89
imp 236 1133
all 10425
all 10426
imp 10427 89
all 10428
imp 10429 89
imp 10424 10430
ind 10402
= 0 244
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 242 10437
imp 10438 89
imp 8818 10439
imp 236 10440
all 10441
all 10442
spec 10428 0 2127
= 330 0
imp 10445 89
all 10446
imp 10447 89
imp 97 5082
imp 10448 10449
spec 5091 0 5093
spec 10450 5 10451
mp 236 10452 2127
spec 97 5 2127
mp 10424 10453 10454
mp 5062 5063 10455
intro 10456
dne 10457
intro 10458
intro 10459
gen 10460
gen 10461
mp 10443 10444 10462
intro 10463
intro 10464
mp 10431 10432 10465
= 169 531
imp 10467 89
all 10468
imp 10469 89
imp 1193 1091
imp 10470 10471
all 10472
all 10473
imp 10474 89
all 10475
imp 10476 89
imp 9122 89
all 10478
imp 1161 89
all 10480
imp 10481 89
= 511 244
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 242 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
all 10492
spec 746 252 2127
spec 10493 127 10494
spec 10482 5 10495
imp 9188 10162
imp 752 10497
all 10498
all 10499
imp 10500 89
all 10501
imp 10502 89
* 420 252
s 10504
= 169 10505
imp 10506 89
all 10507
imp 10508 89
* 1 10505
+ 10510 17
= 5 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10509 10516
imp 10517 89
imp 10274 10162
imp 399 10519
all 10520
all 10521
imp 10522 89
imp 10518 10523
imp 10524 89
imp 10525 89
all 10526
= 59 395
imp 10528 89
all 10529
imp 10530 89
imp 1556 10531
imp 308 10532
all 10533
* 531 395
s 10535
= 169 10536
imp 10537 89
all 10538
imp 10539 89
* 1 10536
+ 10541 17
= 5 10542
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 10540 10547
imp 10548 89
= 395 1186
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 1184 10554
imp 10555 89
= 112 1186
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
imp 1184 10561
imp 10562 89
imp 10556 10563
imp 510 10564
all 10565
all 10566
imp 10567 89
imp 10549 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 1556 10573
imp 10534 10574
imp 1487 10575
= 59 309
imp 10577 89
all 10578
imp 10579 89
imp 451 10580
imp 308 10581
all 10582
= 5 9709
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 9708 10588
imp 10589 89
= 309 9181
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 9179 10595
imp 10596 89
= 112 9181
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 9179 10602
imp 10603 89
imp 10597 10604
imp 1069 10605
all 10606
all 10607
imp 10608 89
imp 10590 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 4209 10614
imp 10583 10615
imp 1990 10616
all 10617
= 400 1077
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 1075 10623
imp 10624 89
imp 10625 1091
imp 1069 10626
all 10627
all 10628
imp 10629 89
imp 1065 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 451 10635
imp 1058 10636
imp 499 10637
all 10638
all 10639
spec 1107 5 2127
spec 10640 112 10641
spec 10618 17 10642
spec 10576 1 10643
mp 945 10644 2127
imp 1994 10531
imp 308 10646
spec 10647 1 2127
mp 308 10648 2127
= 128 395
imp 10650 89
all 10651
imp 10652 89
= 25 252
imp 10654 89
all 10655
imp 10656 89
imp 4831 108
imp 10657 10658
spec 124 112 8714
spec 10659 252 10660
mp 562 10661 2127
mp 10653 10662 2127
mp 4209 10649 10663
intro 10664
intro 10665
gen 10666
mp 952 10645 10667
= 4685 127
imp 10669 89
all 10670
imp 10671 89
imp 9992 108
imp 9328 10673
spec 124 395 8714
spec 10674 112 10675
* 420 309
s 10677
= 7 10678
imp 10679 89
all 10680
imp 10681 89
* 1 10678
+ 10683 5
= 400 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10682 10689
imp 10690 89
imp 10691 2090
imp 1193 2248
all 10693
imp 9697 2765
all 10695
all 10696
spec 1112 395 2127
spec 10697 252 10698
spec 10694 17 10699
spec 10692 1 10700
mp 9122 10701 2127
mp 1994 10676 10702
mp 10672 10703 2127
mp 562 10668 10704
imp 9211 10563
imp 1653 10706
all 10707
all 10708
imp 10709 89
all 10710
imp 10711 89
spec 10710 1 2127
= 5 252
imp 10714 89
= 330 309
imp 10716 89
all 10717
imp 10718 89
= 395 9835
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 9834 10724
imp 10725 89
= 127 9835
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 9834 10731
imp 10732 89
imp 10726 10733
imp 10719 10734
= 252 9181
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 9179 10740
imp 10741 89
imp 10597 10742
imp 1445 10743
all 10744
spec 10745 5 2127
spec 10735 1 10746
mp 399 10747 2127
* 329 1509
s 10749
= 7 10750
imp 10751 89
all 10752
imp 10753 89
* 1 10750
+ 10755 5
= 2402 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10754 10761
imp 10762 89
imp 10763 10726
imp 10719 10764
imp 9235 10597
imp 1445 10766
all 10767
spec 10768 5 2127
spec 10765 1 10769
mp 399 10770 2127
mp 9188 10771 2127
mp 10274 10748 10772
intro 10773
= 25 395
imp 10775 89
all 10776
imp 10777 89
spec 9331 252 9332
spec 9338 252 9339
mp 752 10780 2127
mp 10778 10779 10781
mp 10715 10782 2127
mp 399 10774 10783
mp 10162 2127 10784
intro 10785
* 6 400
s 10787
= 169 10788
imp 10789 89
all 10790
imp 10791 89
* 1 10788
+ 10793 17
= 127 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10792 10799
imp 10800 89
subst 3327 5 252 2127 3344
* 748 511
s 10803
= 7 10804
imp 10805 89
all 10806
imp 10807 89
* 1 10804
+ 10809 5
= 1509 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10808 10815
imp 10816 89
* 1649 400
s 10818
= 7 10819
imp 10820 89
all 10821
imp 10822 89
* 1 10819
+ 10824 5
= 127 10825
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 10823 10830
imp 10831 89
= 563 10804
imp 10833 89
all 10834
imp 10835 89
+ 10809 127
= 1509 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10836 10842
imp 10843 89
* 1649 1509
s 10845
= 1557 10846
imp 10847 89
all 10848
imp 10849 89
* 1 10846
+ 10851 252
= 2402 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10850 10857
imp 10858 89
= 7 10846
imp 10860 89
all 10861
imp 10862 89
+ 10851 5
= 2402 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10863 10869
imp 10870 89
imp 10871 2204
imp 10859 10872
* 2091 2402
s 10874
= 169 10875
imp 10876 89
all 10877
imp 10878 89
* 1 10875
+ 10880 17
= 2668 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 10879 10886
imp 10887 89
= 7 10875
imp 10889 89
all 10890
imp 10891 89
+ 10880 5
= 2668 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10892 10898
imp 10899 89
imp 10900 104
imp 10888 10901
all 10902
* 329 2668
s 10904
= 169 10905
imp 10906 89
all 10907
imp 10908 89
* 1 10905
+ 10910 17
= 2799 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10909 10916
imp 10917 89
= 7 10905
imp 10919 89
all 10920
imp 10921 89
+ 10910 5
= 2799 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10922 10928
imp 10929 89
imp 10930 104
imp 10918 10931
all 10932
all 10933
= 5678 664
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 662 10939
imp 10940 89
= 5678 676
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 675 10946
imp 10947 89
imp 10948 104
imp 10941 10949
all 10950
all 10951
all 10952
spec 689 511 2127
spec 10953 400 10954
spec 10934 252 10955
spec 10903 112 10956
spec 10873 1 10957
mp 10844 10958 2127
mp 10817 10959 2127
subst 10832 112 1 10960 2127
intro 10961
* 6 1509
s 10963
= 169 10964
imp 10965 89
all 10966
imp 10967 89
* 1 10964
+ 10969 17
= 2402 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10968 10975
imp 10976 89
= 1 395
refl 252
law 10979
subst 10978 252 5 10802 10980
subst 10977 5 252 10981 2127
mp 10817 10962 10982
subst 10801 252 5 10802 10983
mp 10162 2127 10984
intro 10985
mp 10715 10786 10986
intro 10987
dne 10988
intro 10989
intro 10990
gen 10991
gen 10992
mp 10500 10713 10993
intro 10994
intro 10995
mp 10522 2127 2127
intro 10997
intro 10998
mp 10524 2127 10999
intro 11000
dne 11001
mp 10522 10996 11002
intro 11003
mp 10518 2127 2127
intro 11005
intro 11006
mp 10524 2127 11007
intro 11008
dne 11009
mp 10518 11004 11010
intro 11011
mp 10525 11012 2127
mp 10712 2127 11013
intro 11014
gen 11015
mp 10527 10705 11016
intro 11017
dne 11018
mp 10503 2127 11019
intro 11020
gen 11021
mp 10479 10496 11022
intro 11023
dne 11024
mp 10477 2127 11025
intro 11026
gen 11027
mp 10400 4929 11028
intro 11029
dne 11030
intro 11031
= 25 168
imp 11033 89
all 11034
imp 11035 89
imp 186 108
imp 11036 11037
spec 124 193 8714
spec 11038 17 11039
spec 102 1 2127
mp 102 11040 11041
mp 1000 11042 2127
mp 451 11032 11043
intro 11044
intro 11045
gen 11046
mp 10420 10466 11047
mp 10403 10407 11048
intro 11049
intro 11050
intro 11051
gen 11052
gen 11053
gen 11054
gen 11055
mp 1146 10390 11056
intro 11057
mp 248 2127 2127
intro 11059
intro 11060
mp 250 2127 11061
intro 11062
dne 11063
+ 5 243
= 11065 127
spec 10655 243 2127
* 5 658
+ 17 11068
= 11069 1
= 1 252
refl 127
law 11072
subst 11071 127 244 2127 11073
spec 2314 243 2315
subst 11070 244 127 11074 11075
mp 11066 11067 11076
intro 11077
mp 10657 2127 11078
intro 11079
gen 11080
mp 247 11064 11081
intro 11082
dne 11083
intro 11084
gen 11085
gen 11086
gen 11087
gen 11088
mp 1113 11058 11089
intro 11090
* 6 252
s 11092
* 11093 1
* 10505 17
s 11095
= 11094 11096
imp 11097 89
all 11098
imp 11099 89
imp 5055 11100
all 11101
imp 11102 89
all 11103
imp 204 949
imp 308 11105
all 11106
* 6 395
s 11108
* 11109 1
* 9109 17
s 11111
= 11110 11112
imp 11113 89
all 11114
imp 11115 89
imp 1000 11116
all 11117
imp 11118 89
all 11119
imp 11120 89
imp 11107 11121
imp 945 11122
spec 1017 17 2127
spec 11123 5 11124
mp 499 11125 2127
mp 1058 11126 2127
= 330 10505
imp 11128 89
all 11129
imp 11130 89
+ 10510 112
= 5 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 11131 11137
imp 11138 89
imp 1161 10162
imp 399 11140
all 11141
all 11142
imp 11143 89
imp 11139 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
* 658 5
s 11150
* 657 252
+ 11152 17
* 11151 11153
+ 252 11154
= 11155 664
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 662 11160
imp 11161 89
* 10536 112
s 11163
* 10535 309
+ 11165 127
* 11164 11166
+ 309 11167
= 11168 1077
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 1075 11173
imp 11174 89
imp 1084 11175
imp 1069 11176
all 11177
all 11178
imp 11179 89
imp 11162 11180
imp 11181 89
s 643
* 237 127
+ 11184 5
* 11183 11185
+ 127 11186
spec 11147 11187 2127
= 25 657
imp 11189 89
all 11190
imp 11191 89
imp 121 9337
spec 175 5 2127
spec 11193 237 11194
= 128 657
imp 11196 89
all 11197
imp 11198 89
imp 4831 121
imp 4844 11200
= 128 17
imp 11202 89
all 11203
imp 11204 89
imp 108 1117
imp 11205 11206
all 11207
spec 125 5 2127
spec 11208 112 11209
spec 11201 237 11210
mp 4827 11211 2127
+ 8993 1
= 11213 657
imp 11214 89
all 11215
imp 11216 89
= 128 8993
imp 11218 89
all 11219
imp 11220 89
* 51 252
= 1501 11222
imp 11223 89
all 11224
imp 11225 89
+ 11222 1
= 11227 5
imp 11228 89
all 11229
imp 11230 89
imp 11231 4831
imp 11226 11232
= 2361 17
imp 11234 89
all 11235
imp 11236 89
imp 108 9963
imp 11237 11238
all 11239
spec 125 112 2127
spec 11240 8970 11241
spec 11233 237 11242
= 112 8970
imp 2204 4831
spec 110 112 2127
spec 11245 8970 11246
= 1 8993
spec 56 112 2127
refl 8970
law 11250
subst 11248 8970 112 11249 11251
mp 11244 11247 11252
mp 11221 11243 11253
= 304 420
imp 11255 89
all 11256
imp 11257 89
= 11227 421
imp 11259 89
all 11260
imp 11261 89
imp 4831 11262
imp 11258 11263
= 304 531
imp 11265 89
all 11266
imp 11267 89
+ 9008 1
= 11269 532
imp 11270 89
all 11271
imp 11272 89
imp 108 11273
imp 11268 11274
all 11275
= 11269 148
imp 11277 89
all 11278
imp 11279 89
imp 108 11280
imp 499 11281
all 11282
all 11283
spec 157 51 2127
spec 11284 168 11285
spec 11276 112 11286
spec 11264 112 11287
spec 483 17 2127
mp 8458 11288 11289
mp 4823 11290 4858
mp 11217 11254 11291
mp 11199 11212 11292
mp 11192 11195 11293
mp 662 2127 11294
* 1 11185
+ 11296 127
* 11297 238
+ 11298 5
= 11187 11299
spec 11157 11297 2127
s 1032
* 11302 11153
+ 252 11303
* 1 11153
+ 11305 252
* 11306 658
+ 11307 17
= 11304 11308
* 10505 1
s 11310
* 10504 395
+ 11312 5
* 11311 11313
+ 395 11314
* 1 11313
+ 11316 395
* 11317 10505
+ 11318 5
= 11315 11319
all 11320
* 10536 1
s 11322
* 10535 17
+ 11324 5
* 11323 11325
+ 17 11326
* 1 11325
+ 11328 17
* 11329 10536
+ 11330 5
= 11327 11331
all 11332
all 11333
spec 1030 237 2127
spec 11334 127 11335
spec 11321 5 11336
spec 11309 1 11337
mp 11300 11301 11338
intro 11339
mp 11159 11295 11340
intro 11341
mp 11162 2127 11342
* 1071 1
= 11344 11167
imp 11345 89
all 11346
imp 11347 89
* 9672 1
= 11349 5
imp 11350 89
all 11351
imp 11352 89
+ 400 5
= 11354 9709
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 9708 11359
imp 11360 89
imp 11353 11361
imp 9716 11362
+ 11312 112
* 11096 11364
= 169 9718
imp 11366 89
all 11367
imp 11368 89
+ 9723 17
= 511 11370
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
imp 11369 11375
imp 11376 89
* 9718 1
= 11378 5
imp 11379 89
all 11380
imp 11381 89
+ 511 5
= 11383 11370
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 11369 11388
imp 11389 89
imp 11382 11390
imp 11377 11391
all 11392
= 169 10282
imp 11394 89
all 11395
imp 11396 89
+ 10287 17
= 1509 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11397 11403
imp 11404 89
* 10282 1
= 11406 5
imp 11407 89
all 11408
imp 11409 89
+ 1509 5
= 11411 11398
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11397 11416
imp 11417 89
imp 11410 11418
imp 11405 11419
all 11420
all 11421
= 2402 664
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 662 11427
imp 11428 89
+ 2402 5
= 11430 664
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 662 11435
imp 11436 89
imp 1036 11437
imp 11429 11438
all 11439
all 11440
all 11441
spec 1050 395 2127
spec 11442 252 11443
spec 11422 5 11444
spec 11393 1 11445
spec 11363 11365 11446
mp 1084 11447 2127
= 11344 11164
imp 11449 89
all 11450
imp 11451 89
* 748 309
s 11453
* 11454 127
s 11455
= 11349 11456
imp 11457 89
all 11458
imp 11459 89
* 11456 5
= 11349 11461
imp 11462 89
all 11463
imp 11464 89
imp 11460 11465
= 11378 17
imp 11467 89
all 11468
imp 11469 89
= 11378 69
imp 11471 89
all 11472
imp 11473 89
imp 11470 11474
all 11475
spec 893 11093 2127
spec 11476 11096 11477
spec 11466 11364 11478
= 7 395
imp 11480 89
all 11481
imp 11482 89
* 6 309
s 11484
* 11485 1
= 11486 11456
imp 11487 89
all 11488
imp 11489 89
imp 11483 11490
spec 11491 5 2127
mp 1069 11492 2127
mp 11452 11479 11493
mp 11348 11448 11494
intro 11495
intro 11496
gen 11497
gen 11498
mp 11179 11343 11499
intro 11500
mp 11182 11188 11501
intro 11502
mp 11149 2127 11503
intro 11504
gen 11505
mp 11104 11127 11506
intro 11507
dne 11508
intro 11509
intro 11510
intro 11511
gen 11512
gen 11513
gen 11514
gen 11515
mp 1108 11091 11516
intro 11517
mp 662 2127 2127
intro 11519
intro 11520
mp 670 2127 11521
intro 11522
dne 11523
mp 662 2127 11524
mp 668 2127 2127
intro 11526
intro 11527
mp 670 2127 11528
intro 11529
dne 11530
+ 395 17
= 11532 11132
imp 11533 89
all 11534
imp 11535 89
= 11310 17
imp 11537 89
all 11538
+ 309 112
+ 10541 127
= 11540 11541
imp 11542 89
all 11543
imp 11544 89
* 8 10505
+ 11546 112
= 11532 11547
spec 11543 8 2127
* 18 10536
+ 11550 127
= 2023 11551
* 5 10505
+ 11553 112
= 1 309
refl 395
law 11556
subst 11555 395 11554 2127 11557
* 17 10536
+ 11559 127
+ 11560 1
= 11561 11551
* 10536 5
= 1 11563
refl 11310
law 11565
subst 11564 11310 17 2127 11566
subst 2212 17 11310 11567 2290
+ 11560 11563
= 11569 1
* 1 4459
* 5 4459
+ 253 112
+ 11572 11573
+ 5 11574
+ 3730 11575
+ 11571 11576
+ 1 11577
= 1 11551
= 11551 1
+ 11572 253
+ 5 11581
+ 3730 11582
+ 11571 11583
+ 1 11584
+ 11585 112
* 5 4559
* 17 4559
+ 11588 3834
+ 17 11589
+ 691 11590
+ 11587 11591
+ 5 11592
+ 11593 127
= 11594 1
+ 11584 112
+ 1 11596
+ 11592 127
+ 5 11598
= 11599 8
= 11598 1
+ 11583 112
+ 11571 11602
+ 11591 127
+ 11587 11604
+ 11587 1
= 11605 11606
= 11604 1
+ 11582 112
+ 3730 11609
+ 11590 127
+ 691 11611
= 11612 6179
= 11611 1
+ 11581 112
+ 5 11615
+ 11589 127
+ 17 11617
= 11618 25
+ 11589 1
+ 3834 1
+ 11588 11621
= 11620 11622
* 112 4635
+ 11624 5
+ 11625 1
+ 11624 8
= 11626 11627
all 11628
spec 23 11572 2127
spec 11629 253 11630
spec 11623 112 11631
refl 11616
law 11633
subst 11619 11615 11574 11632 11634
+ 11590 1
+ 17 11620
= 11636 11637
spec 2372 11581 2373
spec 11638 112 11639
subst 11614 11616 11575 11635 11640
refl 11610
law 11642
subst 11613 11609 11575 11641 11643
+ 11591 1
+ 691 11636
= 11645 11646
+ 6184 5
+ 11648 1
+ 6184 8
= 11649 11650
all 11651
spec 23 3730 2127
spec 11652 11582 11653
spec 11647 112 11654
subst 11608 11610 11576 11644 11655
refl 11603
law 11657
subst 11607 11602 11576 11656 11658
+ 11592 1
+ 11587 11645
= 11660 11661
* 17 4635
+ 11663 5
+ 11664 1
+ 11663 8
= 11665 11666
all 11667
spec 23 11571 2127
spec 11668 11583 11669
spec 11662 112 11670
subst 11601 11603 11577 11659 11671
refl 11597
law 11673
subst 11600 11596 11577 11672 11674
+ 11593 1
+ 5 11660
= 11676 11677
spec 23 1 2127
spec 22 11584 11679
spec 11678 112 11680
subst 11595 11597 11578 11675 11681
= 11551 3910
= 11550 1
+ 4459 252
+ 51 11685
* 13 11686
+ 5 17
+ 4559 395
+ 51 11689
* 11688 11690
= 11691 1
+ 11571 3730
+ 1 11693
+ 11694 11582
+ 11587 691
+ 5 11696
+ 11697 11590
= 11698 1
+ 11693 11582
+ 1 11700
+ 11696 11590
+ 5 11702
= 11703 8
+ 11696 1
+ 11587 6179
= 11705 11706
spec 11668 3730 11669
spec 11707 11582 11708
refl 11701
law 11710
subst 11704 11700 11584 11709 11711
+ 11697 1
+ 5 11705
= 11713 11714
spec 22 11693 11679
spec 11715 11582 11716
subst 11699 11701 11585 11712 11717
* 1 11686
* 5 11686
+ 11719 11720
* 5 11690
* 17 11690
+ 11722 11723
= 11724 1
+ 11694 11720
+ 11697 11723
= 11727 11713
= 11723 1
* 5 11685
+ 3762 11730
* 17 11689
+ 3348 11732
= 11733 1
+ 5 11730
+ 17 11732
= 11736 25
+ 4559 1
* 17 11738
+ 11588 70
= 11739 11740
* 112 8
+ 148 882
= 11742 11743
all 11744
spec 74 5 2127
spec 11745 4459 11746
spec 11741 252 11747
refl 11735
law 11749
subst 11737 11730 11581 11748 11750
+ 1 11732
= 11733 11752
refl 11731
law 11754
subst 11753 3762 5 7259 11755
subst 11734 11735 11582 11751 11756
* 17 304
+ 3348 70
= 11758 11759
spec 11745 51 11746
spec 11760 11685 11761
subst 11729 11731 11582 11757 11762
refl 11726
law 11764
subst 11728 11720 11582 11763 11765
+ 1 11723
= 11724 11767
= 11722 1
* 1 11685
+ 52 11770
* 5 11689
+ 3762 11772
= 11773 1
+ 1 11770
+ 5 11772
= 11776 8
* 5 11738
+ 11587 59
= 11778 11779
spec 73 4459 3781
spec 11780 252 11781
refl 11775
law 11783
subst 11777 11770 11693 11782 11784
+ 1 11772
= 11773 11786
refl 11771
law 11788
subst 11787 52 1 3768 11789
subst 11774 11775 11694 11785 11790
spec 3780 11685 3782
subst 11769 11771 11694 11791 11792
refl 11721
law 11794
subst 11768 11719 11694 11793 11795
subst 11725 11726 11695 11766 11796
* 11688 1
+ 59 70
= 11798 11799
spec 80 1 2127
spec 79 5 11801
spec 11800 11686 11802
subst 11692 11721 11695 11797 11803
subst 11692 11695 11585 11718 11804
* 13 10505
* 11688 10536
= 11807 11798
= 10536 1
+ 11685 51
+ 11689 51
= 11811 1
+ 4459 2345
+ 4559 304
+ 51 11738
= 11814 11815
+ 4635 8
+ 4635 1
+ 5 11818
= 11817 11819
all 11820
spec 34 4459 2127
spec 11821 51 11822
spec 11816 252 11823
+ 4459 2356
+ 4559 2358
= 11826 11738
refl 11825
law 11828
subst 11827 2356 2345 2364 11829
+ 11689 1
+ 4559 2361
= 11831 11832
+ 4635 5
+ 11834 1
= 11835 11817
all 11836
spec 23 4459 2127
spec 11837 252 11838
spec 11833 51 11839
subst 11812 11825 11813 11830 11840
subst 11812 11813 11686 11824 11841
s 11685
= 1 11811
+ 11685 0
s 11845
+ 11689 0
s 11847
= 11848 193
add0 11685
law 11850
refl 11846
law 11852
subst 11849 11845 11685 11851 11853
addS 11685 0
law 11855
subst 11812 11846 11843 11854 11856
refl 11810
law 11858
subst 11844 11810 11843 11857 11859
= 10536 193
= 10535 1
* 7565 252
* 2345 395
= 11864 1
+ 252 4459
spec 2362 4459 2363
+ 11222 4459
* 51 395
+ 11869 4559
+ 1 4559
= 11870 11871
spec 56 252 2127
refl 11868
law 11874
subst 11872 11222 252 11873 11875
* 2345 1
+ 55 3518
= 11877 11878
* 2298 1
+ 55 59
= 11880 11881
all 11882
spec 80 51 2127
spec 11883 127 11884
spec 11879 252 11885
subst 11865 11868 11866 11876 11886
subst 11865 11866 11685 11867 11887
= 10535 7322
= 531 1
= 1 2356
= 2356 1
= 3277 193
add0 127
law 11894
refl 3204
law 11896
subst 11893 3203 127 11895 11897
addS 127 0
law 11899
subst 11892 3204 420 11898 11900
refl 3914
law 11902
subst 11891 3914 420 11901 11903
subst 11890 3914 7565 7579 11904
refl 10504
law 11906
subst 11889 420 7565 11905 11907
subst 11862 11863 11685 11888 11908
refl 10505
law 11910
subst 11861 10504 11685 11909 11911
subst 11809 11843 11810 11860 11912
subst 11809 11810 11686 11842 11913
refl 11806
law 11915
subst 11808 10505 11686 11914 11916
= 11550 10541
spec 2314 1 2315
refl 11546
law 11920
subst 11918 8 13 11919 11921
subst 11684 11806 11687 11917 11922
subst 11684 11687 11585 11805 11923
refl 11547
law 11925
subst 11683 11546 11585 11924 11926
subst 11580 11586 11578 11682 11927
subst 11579 11547 11578 11928 11926
+ 11575 11694
+ 3834 127
+ 11588 11931
+ 17 11932
+ 11933 11697
= 11934 1
+ 3730 11574
+ 11571 11936
+ 1 11937
+ 5 11938
+ 691 11932
+ 11587 11940
+ 5 11941
+ 17 11942
= 11943 1
+ 5 11937
+ 1 11945
+ 17 11941
+ 5 11947
= 11948 8
= 11947 1
+ 5 11936
+ 11571 11951
+ 17 11940
+ 11587 11953
= 11954 11606
+ 17 6179
+ 691 25
= 11956 11957
spec 2352 3730 2353
spec 11958 11574 11959
refl 11952
law 11961
subst 11955 11951 11576 11960 11962
+ 17 11606
+ 11587 25
= 11964 11965
spec 2352 11571 2353
spec 11966 11936 11967
subst 11950 11952 11577 11963 11968
refl 11946
law 11970
subst 11949 11945 11577 11969 11971
spec 2352 1 2353
spec 32 11937 11973
subst 11944 11946 11578 11972 11974
+ 11574 11694
+ 5 11976
+ 11932 11697
+ 17 11978
= 11979 25
= 11978 1
+ 3730 11573
+ 11571 11982
+ 1 11983
+ 11572 11984
+ 691 11931
+ 11587 11986
+ 5 11987
+ 11588 11988
= 11989 1
+ 11572 11983
+ 1 11991
+ 11588 11987
+ 5 11993
= 11994 8
= 11993 1
+ 11572 11982
+ 11571 11997
+ 11588 11986
+ 11587 11999
= 12000 11606
+ 11588 6179
+ 11588 1
+ 691 12003
= 12002 12004
+ 11624 1
+ 5 12006
= 11627 12007
all 12008
spec 34 11572 2127
spec 12009 3730 12010
spec 12005 11573 12011
refl 11998
law 12013
subst 12001 11997 11936 12012 12014
+ 11588 11606
+ 11587 12003
= 12016 12017
spec 12009 11571 12010
spec 12018 11982 12019
subst 11996 11998 11937 12015 12020
refl 11992
law 12022
subst 11995 11991 11937 12021 12023
+ 11588 8
+ 5 12003
= 12025 12026
spec 12009 1 12010
spec 12027 11983 12028
subst 11990 11992 11938 12024 12029
+ 11573 11694
+ 11572 12031
+ 11931 11697
+ 11588 12033
= 12034 12003
= 12033 1
+ 3730 112
+ 11571 12037
+ 1 12038
+ 253 12039
+ 691 127
+ 11587 12041
+ 5 12042
+ 3834 12043
= 12044 1
+ 253 12038
+ 1 12046
+ 3834 12042
+ 5 12048
= 12049 8
= 12048 1
+ 253 12037
+ 11571 12052
+ 3834 12041
+ 11587 12054
= 12055 11606
+ 3834 6179
+ 691 11621
= 12057 12058
+ 4755 8
+ 4755 1
+ 5 12061
= 12060 12062
all 12063
spec 34 253 2127
spec 12064 3730 12065
spec 12059 112 12066
refl 12053
law 12068
subst 12056 12052 11982 12067 12069
+ 3834 11606
+ 11587 11621
= 12071 12072
spec 12064 11571 12065
spec 12073 12037 12074
subst 12051 12053 11983 12070 12075
refl 12047
law 12077
subst 12050 12046 11983 12076 12078
+ 3834 8
+ 5 11621
= 12080 12081
spec 12064 1 12065
spec 12082 12038 12083
subst 12045 12047 11984 12079 12084
+ 112 11694
+ 253 12086
+ 127 11697
+ 3834 12088
= 12089 11621
= 12088 1
+ 112 11693
+ 1 12092
+ 127 11696
+ 5 12094
= 12095 8
= 12094 1
+ 112 3730
+ 11571 12098
+ 127 691
+ 11587 12100
= 12101 11606
spec 3911 3730 3912
refl 12099
law 12104
subst 12102 12098 12037 12103 12105
+ 127 11606
+ 11587 128
= 12107 12108
+ 252 8
+ 5 1501
= 12110 12111
all 12112
spec 34 112 2127
spec 12113 11571 12114
spec 12109 3730 12115
subst 12097 12099 12038 12106 12116
refl 12093
law 12118
subst 12096 12092 12038 12117 12119
spec 12113 1 12114
spec 7572 11693 12121
subst 12091 12093 12039 12120 12122
refl 12087
law 12124
subst 12090 12086 12039 12123 12125
+ 11931 1
+ 3834 128
= 12127 12128
+ 4755 5
+ 12130 1
= 12131 12060
all 12132
spec 23 253 2127
spec 12133 112 12134
spec 12129 11694 12135
subst 12036 12087 12040 12126 12136
subst 12036 12040 11984 12085 12137
refl 12032
law 12139
subst 12035 12031 11984 12138 12140
+ 11932 1
+ 11588 12127
= 12142 12143
spec 11629 11573 11630
spec 12144 11694 12145
subst 11981 12032 11985 12141 12146
subst 11981 11985 11938 12030 12147
refl 11977
law 12149
subst 11980 11976 11938 12148 12150
+ 11933 1
+ 17 12142
= 12152 12153
spec 2372 11574 2373
spec 12154 11694 12155
subst 11935 11977 11939 12151 12156
subst 11935 11939 11578 11975 12157
+ 11575 11310
+ 11933 11563
= 12160 12152
= 11563 1
* 11686 1
* 11690 5
= 12164 1
* 11685 1
+ 55 12166
* 11689 5
+ 218 12168
= 12169 1
+ 1 12166
+ 5 12168
= 12172 8
= 12168 1
* 4459 1
+ 12175 3518
* 4559 5
+ 12177 3747
= 12178 1
+ 11571 3518
+ 11587 3747
= 12181 11606
= 3748 7322
spec 66 252 2127
spec 12183 1 12184
refl 12180
law 12186
subst 12182 3518 3730 12185 12187
+ 1 3747
= 12178 12189
= 12177 1
* 127 3730
* 252 691
= 12193 1
* 3714 252
* 5 3518
= 3831 12196
spec 85 127 7449
spec 12197 252 12198
* 3510 252
* 3512 395
= 12201 7322
refl 12200
law 12203
subst 12202 3510 3714 3733 12204
= 1 12201
* 3747 1
* 395 59
= 12207 12208
all 12209
spec 86 127 2127
spec 12210 1 12211
spec 7465 252 12212
subst 12206 12200 12192 12213 12204
subst 12194 12200 12195 12205 12214
subst 12194 12195 11571 12199 12215
* 127 3518
* 252 3747
= 12218 3518
refl 12217
law 12220
subst 12219 3518 3730 12185 12221
* 4559 1
* 252 3748
= 12223 12224
spec 12210 252 12211
spec 12225 1 12226
subst 12191 12217 12192 12222 12227
subst 12191 12192 11571 12216 12228
refl 12176
law 12230
subst 12190 12175 11571 12229 12231
subst 12179 12180 11693 12188 12232
* 11689 1
+ 12223 3748
= 12234 12235
* 11834 1
* 4635 1
+ 12238 59
= 12237 12239
all 12240
spec 80 4459 2127
spec 12241 252 12242
spec 12236 1 12243
subst 12174 12176 11693 12233 12244
refl 12171
law 12246
subst 12173 12166 11693 12245 12247
+ 1 12168
= 12169 12249
spec 56 1 2127
refl 12167
law 12252
subst 12250 55 1 12251 12253
subst 12170 12171 11694 12248 12254
* 11690 1
+ 55 12234
= 12256 12257
spec 11883 11685 11884
spec 12258 1 12259
subst 12165 12167 11694 12255 12260
= 11563 64
subst 12262 10505 11686 11914 11566
subst 12162 12163 11694 12261 12263
refl 12159
law 12265
subst 12161 11310 11694 12264 12266
+ 1 11563
= 11569 12268
= 11560 1
= 11560 3910
= 11559 1
= 11559 70
refl 11553
law 12274
subst 12273 10505 11686 11914 12275
subst 12272 11720 11582 11763 12276
refl 11554
law 12278
subst 12271 11553 11582 12277 12279
subst 12270 11609 11575 11641 12280
+ 11554 11310
refl 12282
law 12283
subst 12269 11554 11575 12281 12284
subst 11570 12159 11930 12267 12285
subst 11570 11930 11578 12158 12286
subst 11570 11578 11547 11929 12287
subst 11562 11310 17 11568 12288
subst 11552 11554 395 11558 12289
mp 11548 11549 12290
intro 12291
mp 11545 2127 12292
intro 12293
gen 12294
mp 11539 2127 12295
intro 12296
dne 12297
mp 11536 2127 12298
intro 12299
gen 12300
mp 667 11531 12301
intro 12302
dne 12303
mp 1041 11525 12304
intro 12305
intro 12306
intro 12307
gen 12308
gen 12309
gen 12310
gen 12311
gen 12312
mp 1051 11518 12313
intro 12314
+ 3232 17
* 422 12316
+ 112 12317
= 12318 1
* 1 355
* 1 1705
* 112 112
* 17 12322
* 1 12323
+ 17 1705
+ 5 12325
+ 12324 12326
+ 12321 12327
+ 12320 12328
+ 64 12329
* 5 12316
+ 12331 112
* 12332 420
+ 12333 17
= 1 12334
= 12334 1
+ 12324 12325
+ 12321 12337
+ 12320 12338
+ 64 12339
+ 12340 5
* 5 5069
* 5 1724
* 127 127
* 112 12344
* 5 12345
+ 112 1724
+ 12346 12347
+ 12343 12348
+ 12342 12349
+ 1307 12350
+ 12351 17
= 12352 1
+ 12339 5
+ 64 12354
+ 12350 17
+ 1307 12356
+ 1307 1
= 12357 12358
= 12356 1
+ 12338 5
+ 12320 12361
+ 12349 17
+ 12342 12363
+ 12342 1
= 12364 12365
= 12363 1
+ 12337 5
+ 12321 12368
+ 12348 17
+ 12343 12370
+ 12343 1
= 12371 12372
= 12370 1
+ 12325 5
+ 12324 12375
+ 12347 17
+ 12346 12377
+ 12346 1
= 12378 12379
= 12377 1
+ 5 1705
+ 17 12382
+ 112 25
+ 17 113
= 12384 12385
spec 7573 5 7574
spec 12386 1705 12387
+ 1705 5
+ 17 12389
+ 1724 17
+ 112 12391
= 12392 113
+ 1724 1
+ 1 1724
= 12394 12395
spec 15 1705 2127
spec 12396 5 12397
refl 12390
law 12399
subst 12393 12389 12382 12398 12400
+ 12347 1
+ 112 12394
= 12402 12403
spec 7589 1705 7590
spec 12404 5 12405
subst 12381 12390 12383 12401 12406
subst 12381 12383 12326 12388 12407
refl 12376
law 12409
subst 12380 12375 12326 12408 12410
+ 12348 1
+ 12346 12402
= 12412 12413
* 252 252
* 127 12415
* 17 12416
+ 12417 5
+ 12418 1
+ 12417 8
= 12419 12420
all 12421
spec 23 12324 2127
spec 12422 12325 12423
spec 12414 5 12424
subst 12374 12376 12327 12411 12425
refl 12369
law 12427
subst 12373 12368 12327 12426 12428
+ 12349 1
+ 12343 12412
= 12430 12431
* 17 4459
+ 12433 5
+ 12434 1
+ 12433 8
= 12435 12436
all 12437
spec 23 12321 2127
spec 12438 12337 12439
spec 12432 5 12440
subst 12367 12369 12328 12429 12441
refl 12362
law 12443
subst 12366 12361 12328 12442 12444
+ 12350 1
+ 12342 12430
= 12446 12447
* 17 1219
+ 12449 5
+ 12450 1
+ 12449 8
= 12451 12452
all 12453
spec 23 12320 2127
spec 12454 12338 12455
spec 12448 5 12456
subst 12360 12362 12329 12445 12457
refl 12355
law 12459
subst 12359 12354 12329 12458 12460
+ 12351 1
+ 1307 12446
= 12462 12463
+ 12389 1
+ 1705 8
= 12465 12466
all 12467
spec 23 64 2127
spec 12468 12339 12469
spec 12464 5 12470
subst 12353 12355 12330 12461 12471
= 12334 42
= 12333 1
+ 12321 17
+ 64 12475
* 12476 3904
+ 12343 112
+ 1307 12478
* 12479 7565
= 12480 1
+ 64 12320
+ 12482 12338
+ 1307 12342
+ 12484 1
+ 1307 12365
= 12485 12486
spec 12468 12320 12469
spec 12487 12338 12488
* 64 3904
* 12475 3904
+ 12490 12491
* 1307 7565
* 12478 7565
+ 12493 12494
= 12495 1
+ 12482 12491
+ 12484 12494
= 12498 12485
= 12494 1
+ 12321 12324
+ 12501 12325
+ 12343 12346
+ 12503 1
+ 12343 12379
= 12504 12505
spec 12438 12324 12439
spec 12506 12325 12507
* 12321 3904
* 17 3904
+ 12509 12510
* 12343 7565
* 112 7565
+ 12512 12513
= 12514 1
+ 12501 12510
+ 12503 12513
= 12517 12504
= 12513 1
+ 3348 1705
+ 3346 1724
= 12521 12395
refl 12520
law 12523
subst 12522 3348 17 3349 12524
* 112 304
+ 3346 882
= 12526 12527
* 127 8
+ 4834 3510
= 12529 12530
all 12531
spec 74 17 2127
spec 12532 51 12533
spec 12528 112 12534
subst 12519 12520 12325 12525 12535
refl 12516
law 12537
subst 12518 12510 12325 12536 12538
+ 1 12513
= 12514 12540
= 12512 1
* 12321 51
* 12321 112
+ 12543 12544
* 12343 51
* 12343 127
+ 12546 12547
= 12548 1
+ 12321 12544
+ 12343 12547
= 12551 12372
= 12547 1
* 1705 112
* 1 12554
* 1724 127
* 5 12556
= 12557 59
* 1724 1
* 112 3510
= 12559 12560
all 7462
spec 86 17 2127
spec 12562 112 12563
spec 12561 112 12564
refl 12555
law 12566
subst 12558 12554 12323 12565 12567
* 12343 1
* 5 12559
= 12569 12570
spec 85 1705 7449
spec 12571 112 12572
subst 12553 12555 12324 12568 12573
refl 12550
law 12575
subst 12552 12544 12324 12574 12576
+ 1 12547
= 12548 12578
spec 53 12321 2127
refl 12545
law 12581
subst 12579 12543 12321 12580 12582
subst 12549 12550 12501 12577 12583
* 12343 304
+ 12546 12569
= 12585 12586
* 12433 8
* 12433 5
* 12433 1
+ 12589 12590
= 12588 12591
all 12592
spec 74 12321 2127
spec 12593 51 12594
spec 12587 112 12595
subst 12542 12545 12501 12584 12596
refl 12511
law 12598
subst 12541 12509 12501 12597 12599
subst 12515 12516 12502 12539 12600
* 12478 1
+ 12569 882
= 12602 12603
* 12434 1
+ 12590 59
= 12605 12606
all 12607
spec 80 12321 2127
spec 12608 17 12609
spec 12604 3904 12610
subst 12500 12511 12502 12601 12611
subst 12500 12502 12338 12508 12612
refl 12497
law 12614
subst 12499 12491 12338 12613 12615
+ 1 12494
= 12495 12617
= 12493 1
* 64 51
* 64 112
+ 12620 12621
* 1307 51
* 1307 127
+ 12623 12624
= 12625 1
+ 64 12621
+ 1307 12624
= 12628 12358
* 1307 1
* 5 70
= 12630 12631
spec 85 5 7449
spec 12632 112 12633
refl 12627
law 12635
subst 12629 12621 12320 12634 12636
+ 1 12624
= 12625 12638
spec 53 64 2127
refl 12622
law 12641
subst 12639 12620 64 12640 12642
subst 12626 12627 12482 12637 12643
* 1307 304
+ 12623 12630
= 12645 12646
* 1705 8
* 1705 5
* 1705 1
+ 12649 12650
= 12648 12651
all 12652
spec 74 64 2127
spec 12653 51 12654
spec 12647 112 12655
subst 12619 12622 12482 12644 12656
refl 12492
law 12658
subst 12618 12490 12482 12657 12659
subst 12496 12497 12483 12616 12660
* 12479 1
+ 12630 12602
= 12662 12663
* 12389 1
+ 12650 59
= 12665 12666
all 12667
spec 80 64 2127
spec 12668 12475 12669
spec 12664 3904 12670
subst 12481 12492 12483 12661 12671
subst 12481 12483 12340 12489 12672
* 12476 329
* 12479 420
= 12675 12662
refl 12674
law 12677
subst 12676 329 3904 3931 12678
* 1 420
= 12333 12680
= 12332 1
+ 64 12321
+ 12683 17
+ 1307 12343
+ 12685 1
+ 1307 12372
= 12686 12687
spec 12468 12321 12469
spec 12688 17 12689
= 12332 2023
= 12331 1
* 1 12382
* 5 25
+ 1307 59
= 12694 12695
spec 73 5 3781
spec 12696 1705 12697
= 12331 59
= 12316 1
= 12316 42
spec 7453 17 7454
refl 1020
law 12703
subst 12701 934 1705 12702 12704
subst 12700 12389 12382 12398 12705
refl 1023
law 12707
subst 12699 1020 12382 12706 12708
subst 12692 12693 12683 12698 12709
refl 1024
law 12711
subst 12691 1023 12683 12710 12712
subst 12682 12684 12476 12690 12713
refl 1025
law 12715
subst 12681 1024 12476 12714 12716
subst 12474 12674 12477 12679 12717
subst 12474 12477 12340 12673 12718
refl 1026
law 12720
subst 12473 1025 12340 12719 12721
subst 12336 12341 12330 12472 12722
subst 12335 1026 12330 12723 12721
+ 12324 12382
+ 12321 12725
+ 12320 12726
+ 64 12727
+ 17 12728
+ 17 1724
+ 12346 12730
+ 12343 12731
+ 12342 12732
+ 1307 12733
+ 112 12734
= 12735 1
+ 17 12727
+ 64 12737
+ 112 12733
+ 1307 12739
= 12740 12358
= 12739 1
+ 17 12726
+ 12320 12743
+ 112 12732
+ 12342 12745
= 12746 12365
= 12745 1
+ 17 12725
+ 12321 12749
+ 112 12731
+ 12343 12751
= 12752 12372
= 12751 1
+ 12324 12383
+ 112 12730
+ 12346 12756
= 12757 12379
refl 12755
law 12759
subst 12758 12383 12326 12388 12760
+ 112 12379
+ 12346 113
= 12762 12763
spec 7573 12324 7574
spec 12764 12382 12765
subst 12754 12755 12327 12761 12766
refl 12750
law 12768
subst 12753 12749 12327 12767 12769
+ 112 12372
+ 12343 113
= 12771 12772
spec 7573 12321 7574
spec 12773 12725 12774
subst 12748 12750 12328 12770 12775
refl 12744
law 12777
subst 12747 12743 12328 12776 12778
+ 112 12365
+ 12342 113
= 12780 12781
spec 7573 12320 7574
spec 12782 12726 12783
subst 12742 12744 12329 12779 12784
refl 12738
law 12786
subst 12741 12737 12329 12785 12787
+ 112 12358
+ 1307 113
= 12789 12790
spec 7573 64 7574
spec 12791 12727 12792
subst 12736 12738 12330 12788 12793
= 12318 113
= 12317 1
+ 1 798
+ 51 12797
* 12798 12382
+ 5 452
+ 51 12800
* 12801 12730
= 12802 1
+ 12320 12501
+ 64 12804
+ 12382 12805
+ 12342 12503
+ 1307 12807
+ 12730 12808
= 12809 1
+ 12324 1705
+ 12321 12811
+ 12320 12812
+ 64 12813
+ 5 12814
+ 12346 1724
+ 12343 12816
+ 12342 12817
+ 1307 12818
+ 17 12819
= 12820 1
+ 5 12813
+ 64 12822
+ 17 12818
+ 1307 12824
= 12825 12358
= 12824 1
+ 5 12812
+ 12320 12828
+ 17 12817
+ 12342 12830
= 12831 12365
= 12830 1
+ 5 12811
+ 12321 12834
+ 17 12816
+ 12343 12836
= 12837 12372
+ 17 12379
+ 12346 25
= 12839 12840
spec 2352 12324 2353
spec 12841 1705 12842
refl 12835
law 12844
subst 12838 12834 12725 12843 12845
+ 17 12372
+ 12343 25
= 12847 12848
spec 2352 12321 2353
spec 12849 12811 12850
subst 12833 12835 12726 12846 12851
refl 12829
law 12853
subst 12832 12828 12726 12852 12854
+ 17 12365
+ 12342 25
= 12856 12857
spec 2352 12320 2353
spec 12858 12812 12859
subst 12827 12829 12727 12855 12860
refl 12823
law 12862
subst 12826 12822 12727 12861 12863
+ 17 12358
+ 1307 25
= 12865 12866
spec 2352 64 2353
spec 12867 12813 12868
subst 12821 12823 12728 12864 12869
+ 1705 12805
+ 5 12871
+ 1724 12808
+ 17 12873
= 12874 25
= 12873 1
+ 1705 12804
+ 64 12877
+ 1724 12807
+ 1307 12879
= 12880 12358
= 12879 1
+ 1705 12501
+ 12320 12883
+ 1724 12503
+ 12342 12885
= 12886 12365
= 12885 1
+ 1705 12324
+ 12321 12889
+ 1724 12346
+ 12343 12891
= 12892 12372
spec 12396 12324 12397
refl 12890
law 12895
subst 12893 12889 12811 12894 12896
+ 1724 12372
+ 12343 12394
= 12898 12899
+ 4459 8
+ 4459 1
+ 5 12902
= 12901 12903
all 12904
spec 34 1705 2127
spec 12905 12321 12906
spec 12900 12324 12907
subst 12888 12890 12812 12897 12908
refl 12884
law 12910
subst 12887 12883 12812 12909 12911
+ 1724 12365
+ 12342 12394
= 12913 12914
spec 12905 12320 12906
spec 12915 12501 12916
subst 12882 12884 12813 12912 12917
refl 12878
law 12919
subst 12881 12877 12813 12918 12920
+ 1724 12358
+ 1307 12394
= 12922 12923
spec 12905 64 12906
spec 12924 12804 12925
subst 12876 12878 12814 12921 12926
refl 12872
law 12928
subst 12875 12871 12814 12927 12929
+ 12730 1
+ 17 12394
= 12931 12932
spec 2372 1705 2373
spec 12933 12805 12934
subst 12810 12872 12815 12930 12935
subst 12810 12815 12728 12870 12936
* 51 12382
* 12797 12382
+ 12938 12939
* 51 12730
* 12800 12730
+ 12941 12942
= 12943 1
+ 12382 12939
+ 12730 12942
= 12946 12931
= 12942 1
+ 12320 12324
+ 12683 12949
+ 12342 12346
+ 12685 12951
= 12952 1
+ 12321 12949
+ 64 12954
+ 12343 12951
+ 1307 12956
= 12957 12358
+ 12343 12365
+ 12342 12372
= 12959 12960
+ 12433 1
+ 5 12962
= 12436 12963
all 12964
spec 34 12321 2127
spec 12965 12320 12966
spec 12961 12324 12967
refl 12955
law 12969
subst 12958 12954 12804 12968 12970
spec 12688 12949 12689
subst 12953 12955 12805 12971 12972
* 798 12382
+ 12693 12974
* 5 12730
* 452 12730
+ 12976 12977
= 12978 1
+ 12683 12974
+ 12685 12977
= 12981 12686
= 12977 1
* 798 5
* 798 1705
+ 12984 12985
* 452 17
* 452 1724
+ 12987 12988
= 12989 1
+ 12320 12985
+ 12342 12988
= 12992 12365
= 12988 1
* 112 1705
* 1 12995
* 127 1724
* 5 12997
= 12998 59
= 12997 1
* 934 112
* 3232 127
= 13002 3714
refl 13001
law 13004
subst 13003 934 1705 12702 13005
= 1 13002
* 3232 1
* 127 882
= 13008 13009
spec 7466 17 7467
spec 13010 112 13011
subst 13007 13001 12995 13012 13005
subst 13000 13001 12554 13006 13013
subst 13000 12554 12323 12565 13014
refl 12996
law 13016
subst 12999 12995 12323 13015 13017
spec 7448 1705 7450
subst 12994 12996 12324 13018 13019
refl 12991
law 13021
subst 12993 12985 12324 13020 13022
+ 1 12988
= 12989 13024
= 12987 1
* 1 148
* 5 146
= 13028 59
spec 7453 5 7454
refl 13027
law 13031
subst 13029 148 355 13030 13032
spec 7448 5 7450
subst 13026 13027 12320 13033 13034
refl 12986
law 13036
subst 13025 12984 12320 13035 13037
subst 12990 12991 12949 13023 13038
* 452 25
+ 12987 7446
= 13040 13041
* 4832 8
* 4832 1
+ 4865 13044
= 13043 13045
all 13046
spec 74 798 2127
spec 13047 5 13048
spec 13042 1705 13049
subst 12983 12986 12949 13039 13050
refl 12980
law 13052
subst 12982 12974 12949 13051 13053
+ 1 12977
= 12978 13055
refl 12975
law 13057
subst 13056 12693 12683 12698 13058
subst 12979 12980 12950 13054 13059
* 12800 1
+ 59 7446
= 13061 13062
spec 79 798 11801
spec 13063 12382 13064
subst 12948 12975 12950 13060 13065
subst 12948 12950 12805 12973 13066
refl 12945
law 13068
subst 12947 12939 12805 13067 13069
+ 1 12942
= 12943 13071
= 12941 1
* 51 1705
+ 218 13074
* 51 1724
+ 9008 13076
= 13077 1
+ 5 13074
+ 17 13076
= 13080 25
spec 56 1705 2127
refl 13079
law 13083
subst 13081 13074 1705 13082 13084
+ 1 13076
= 13077 13086
spec 56 5 2127
refl 13075
law 13089
subst 13087 218 5 13088 13090
subst 13078 13079 12382 13085 13091
* 51 25
+ 9008 55
= 13093 13094
* 51 8
+ 218 55
= 13096 13097
all 13098
spec 74 51 2127
spec 13099 5 13100
spec 13095 1705 13101
subst 13073 13075 12382 13092 13102
refl 12940
law 13104
subst 13072 12938 12382 13103 13105
subst 12944 12945 12806 13070 13106
* 12801 1
+ 55 13061
= 13108 13109
spec 11883 12797 11884
spec 13110 12382 13111
subst 12803 12940 12806 13107 13112
subst 12803 12806 12728 12937 13113
* 12798 1020
* 12801 12316
= 13116 13108
refl 13115
law 13118
subst 13117 1020 12382 12706 13119
* 1 12316
= 12317 13121
= 422 1
+ 12797 51
+ 12800 51
= 13125 1
+ 51 798
+ 1 13127
+ 5 304
= 13129 2305
spec 34 1 2127
spec 33 51 13131
spec 13130 798 13132
+ 798 51
+ 1 13134
+ 452 51
+ 5 13136
= 13137 8
+ 1 452
= 4492 13139
spec 15 798 2127
spec 13140 51 13141
refl 13135
law 13143
subst 13138 13134 13127 13142 13144
+ 12800 1
+ 5 4492
= 13146 13147
spec 22 798 11679
spec 13148 51 13149
subst 13126 13135 13128 13145 13150
subst 13126 13128 12798 13133 13151
s 12797
= 1 13125
+ 12797 0
s 13155
+ 12800 0
s 13157
= 13158 193
add0 12797
law 13160
refl 13156
law 13162
subst 13159 13155 12797 13161 13163
addS 12797 0
law 13165
subst 13126 13156 13153 13164 13166
refl 13124
law 13168
subst 13154 13124 13153 13167 13169
= 422 193
= 421 1
* 3904 1
* 7565 5
= 13174 1
+ 55 882
+ 218 4834
= 13177 1
+ 1 882
+ 5 4834
= 13180 8
refl 13179
law 13182
subst 13181 882 798 7455 13183
+ 1 4834
= 13177 13185
refl 13176
law 13187
subst 13186 55 1 12251 13188
subst 13178 13179 12797 13184 13189
* 7565 1
+ 55 3510
= 13191 13192
spec 11883 112 11884
spec 13193 1 13194
subst 13175 13176 12797 13190 13195
= 421 64
refl 616
law 13198
subst 13197 329 3904 3931 13199
subst 13172 13173 12797 13196 13200
refl 1019
law 13202
subst 13171 616 12797 13201 13203
subst 13123 13153 13124 13170 13204
subst 13123 13124 12798 13152 13205
refl 1021
law 13207
subst 13122 1019 12798 13206 13208
subst 12796 13115 12799 13120 13209
subst 12796 12799 12728 13114 13210
refl 1022
law 13212
subst 12795 1021 12728 13211 13213
subst 12319 12729 12330 12794 13214
subst 12319 12330 1026 12724 13215
gen 13216
gen 13217
gen 13218
gen 13219
mp 1031 12315 13220
intro 13221
imp 1000 11100
all 13223
imp 13224 89
all 13225
imp 13226 89
imp 204 13227
all 13228
spec 13228 1 2127
mp 92 13230 5189
intro 13231
imp 628 11100
all 13233
imp 13234 89
all 13235
imp 13236 89
imp 292 13237
imp 13228 13238
all 13239
= 7 0
imp 13241 89
all 13242
imp 13243 89
imp 13244 1009
all 13245
imp 13246 89
all 13247
imp 13248 89
imp 97 13249
ind 13228
* 6 112
s 13252
* 13253 1
* 238 0
s 13255
= 13254 13256
imp 13257 89
all 13258
imp 13259 89
imp 13244 13260
all 13261
spec 13247 0 2127
spec 181 1 2127
imp 97 186
imp 236 13265
imp 108 5082
imp 1582 13267
all 13268
spec 125 193 2127
spec 13269 0 13270
spec 13266 1 13271
mp 13244 13272 2127
mp 97 13273 8137
mp 180 13264 13274
intro 13275
dne 13276
intro 13277
gen 13278
mp 13262 13263 13279
intro 13280
intro 13281
mp 13250 13251 13282
spec 11038 5 11039
mp 102 13284 11041
mp 292 13285 2127
mp 204 2127 13286
= 7 420
imp 13288 89
all 13289
imp 13290 89
* 10536 17
s 13292
= 11110 13293
imp 13294 89
all 13295
imp 13296 89
imp 13291 13297
all 13298
imp 13299 89
all 13300
imp 13301 89
* 961 5
= 13303 11311
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
* 1071 5
= 13310 11323
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 5055 13317
imp 4823 13318
imp 10534 13319
imp 1487 13320
imp 4209 10580
imp 308 13322
all 13323
* 1148 5
s 11349
= 13325 13326
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 292 13333
imp 10657 13334
imp 13324 13335
imp 1990 13336
all 13337
= 59 400
imp 13339 89
all 13340
imp 13341 89
imp 562 13342
imp 308 13343
all 13344
* 1180 5
* 9817 1
s 13347
= 13346 13348
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 292 13355
imp 956 13356
imp 13345 13357
imp 2086 13358
all 13359
all 13360
spec 977 112 2127
spec 13361 17 13362
spec 13338 17 13363
spec 13321 5 13364
mp 945 13365 2127
mp 952 13366 2127
spec 92 17 2127
mp 5178 13367 13368
mp 1201 13369 2127
= 7 531
imp 13371 89
all 13372
imp 13373 89
* 11454 17
s 13375
= 11486 13376
imp 13377 89
all 13378
imp 13379 89
imp 13374 13380
all 13381
imp 13382 89
all 13383
imp 13384 89
= 7 748
imp 13386 89
all 13387
imp 13388 89
* 10788 1
* 10819 17
s 13391
= 13390 13392
imp 13393 89
all 13394
imp 13395 89
imp 13389 13396
all 13397
imp 13398 89
all 13399
imp 13400 89
* 127 13376
+ 13402 17
* 11454 13403
s 13404
= 11486 13405
imp 13406 89
all 13407
imp 13408 89
imp 13374 13409
all 13410
* 17 11311
+ 13412 1
spec 13399 13413 2127
* 1180 1
= 13415 5
imp 13416 89
all 13417
imp 13418 89
s 11563
* 11164 13420
* 112 13420
+ 13422 5
* 10536 13423
s 13424
= 1 13405
* 11454 1
s 13427
* 127 13428
+ 13429 1
* 11454 13430
s 13431
* 11456 13428
= 13432 13433
* 10819 1
s 13435
* 5 13436
+ 13437 1
* 10819 13438
s 13439
* 10819 5
s 13441
* 13442 13436
= 13440 13443
all 13444
spec 988 10536 2127
spec 13445 112 13446
spec 13434 5 13447
refl 13425
law 13449
subst 13426 13425 13421 13448 13450
= 1 127
imp 13452 89
* 11456 13376
= 11486 13454
imp 13455 89
all 13456
imp 13457 89
* 10819 252
s 13459
= 13415 13460
imp 13461 89
all 13462
imp 13463 89
* 13460 5
= 13415 13465
imp 13466 89
all 13467
imp 13468 89
imp 13464 13469
= 11406 17
imp 13471 89
all 13472
imp 13473 89
= 11406 69
imp 13475 89
all 13476
imp 13477 89
imp 13474 13478
all 13479
* 193 395
s 13481
spec 893 13482 2127
spec 13480 11164 13483
spec 13470 13420 13484
= 13390 13460
imp 13486 89
all 13487
imp 13488 89
imp 11483 13489
spec 13490 1 2127
spec 210 1 2127
spec 209 127 13492
spec 896 1 2127
spec 895 127 13494
mp 13374 13495 2127
mp 1556 13493 13496
mp 13453 13497 2127
mp 5956 13491 13498
mp 11490 13485 13499
mp 13458 2127 13500
intro 13501
* 10819 112
s 13503
* 13460 13504
= 13390 13505
imp 13506 89
all 13507
imp 13508 89
subst 5964 1 127 2127 6030
* 748 400
s 13511
* 13512 1
= 13513 5
imp 13514 89
all 13515
imp 13516 89
* 13420 11164
= 1 13454
* 11456 1
* 1 11456
= 13520 13521
spec 66 11164 2127
spec 13522 13420 13523
refl 13421
law 13525
subst 13519 13421 13518 13524 13526
* 9787 1
= 13528 13376
imp 13529 89
all 13530
imp 13531 89
= 13513 13504
imp 13533 89
all 13534
imp 13535 89
* 13504 5
= 13513 13537
imp 13538 89
all 13539
imp 13540 89
imp 13536 13541
* 1649 511
s 13543
* 13544 1
= 13545 17
imp 13546 89
all 13547
imp 13548 89
= 13545 69
imp 13550 89
all 13551
imp 13552 89
imp 13549 13553
all 13554
spec 893 9758 2127
spec 13555 13420 13556
spec 13542 11164 13557
* 9758 17
= 13559 13420
spec 13530 17 2127
mp 13560 13561 2127
intro 13562
mp 13532 13558 13563
subst 13517 13518 13421 13527 13564
subst 13509 127 1 13510 13565
mp 13458 2127 13566
intro 13567
mp 13453 13502 13568
intro 13569
dne 13570
subst 13419 13421 13425 13451 13571
intro 13572
gen 13573
mp 13411 13414 13574
intro 13575
mp 13401 2127 13576
intro 13577
gen 13578
mp 13306 2127 13579
intro 13580
dne 13581
mp 13385 2127 13582
intro 13583
gen 13584
mp 13309 13370 13585
intro 13586
dne 13587
mp 13302 2127 13588
intro 13589
gen 13590
mp 13226 13287 13591
intro 13592
dne 13593
intro 13594
intro 13595
gen 13596
mp 13240 13283 13597
mp 13229 13232 13598
intro 13599
intro 13600
gen 13601
gen 13602
mp 1018 13222 13603
intro 13604
s 148
* 17 13606
+ 13607 5
* 112 13608
s 13609
= 13610 1
* 17 17
* 5 13612
* 1 13613
+ 5092 1307
+ 13614 13615
+ 51 13616
s 934
* 13618 13606
= 1 13619
= 13619 1
+ 51 1307
+ 51 5092
* 13622 13623
+ 51 1705
+ 51 355
* 13625 13626
= 13627 1
+ 13614 1307
+ 13623 13629
* 5 12323
+ 13631 1705
+ 13626 13632
= 13633 1
+ 5092 13629
+ 51 13635
+ 355 13632
+ 51 13637
= 13638 304
+ 13631 1
+ 355 13640
+ 13631 5064
= 13641 13642
+ 5069 8
+ 5 5074
= 13644 13645
all 13646
spec 34 5092 2127
spec 13647 13614 13648
spec 13643 1307 13649
refl 13636
law 13651
subst 13639 13635 13616 13650 13652
+ 13626 1
+ 51 5064
= 13654 13655
spec 2307 5092 2308
spec 13656 13629 13657
subst 13634 13636 13617 13653 13658
* 51 13623
* 1307 13623
+ 13660 13661
* 51 13626
* 1705 13626
+ 13663 13664
= 13665 1
+ 13623 13661
+ 13626 13664
= 13668 13654
= 13664 1
+ 1307 13614
+ 1705 1
+ 1 1705
= 13672 13673
spec 15 1307 2127
spec 13674 13614 13675
* 1307 5092
+ 12623 13677
* 1705 51
* 1705 355
+ 13679 13680
= 13681 1
+ 1307 13677
+ 1705 13680
= 13684 13672
= 13680 1
* 1 13612
* 5 13687
* 5 12322
* 17 13689
= 13690 1
* 64 13612
spec 12632 13612 12633
* 59 13612
* 69 12322
* 1 12322
= 13695 13696
= 70 5092
spec 66 5 2127
spec 13698 1 13699
refl 13694
law 13701
subst 13697 59 64 13700 13702
= 1 13695
* 148 1
* 112 59
= 13705 13706
all 13707
spec 86 5 2127
spec 13708 1 13709
spec 84 13612 13710
subst 13704 13694 13688 13711 13702
subst 13691 13694 13692 13703 13712
subst 13691 13692 13614 13693 13713
* 17 5092
* 5 13715
* 112 355
* 17 13717
= 13718 70
= 13717 1
* 5092 17
* 355 1
* 5 882
= 13722 13723
spec 85 17 7449
spec 13724 17 13725
* 70 17
* 148 112
= 13728 798
= 882 798
spec 66 17 2127
spec 13730 1 13731
refl 13727
law 13733
subst 13729 70 5092 13732 13734
= 1 13728
spec 12562 1 12563
spec 13707 17 13737
subst 13736 13727 13715 13738 13734
subst 13720 13727 13721 13735 13739
subst 13720 13721 13687 13726 13740
refl 13716
law 13742
subst 13719 13715 13687 13741 13743
* 17 882
= 12650 13745
spec 13708 17 13709
spec 13746 5092 13747
subst 13686 13716 13688 13744 13748
subst 13686 13688 13614 13714 13749
refl 13683
law 13751
subst 13685 13677 13614 13750 13752
+ 1 13680
= 13681 13754
spec 53 1307 2127
refl 13678
law 13757
subst 13755 12623 1307 13756 13758
subst 13682 13683 13671 13753 13759
* 1705 304
+ 13679 12650
= 13761 13762
* 1724 8
* 1724 5
+ 13765 12559
= 13764 13766
all 13767
spec 74 1307 2127
spec 13768 51 13769
spec 13763 5092 13770
subst 13670 13678 13671 13760 13771
subst 13670 13671 13629 13676 13772
refl 13667
law 13774
subst 13669 13661 13629 13773 13775
+ 1 13664
= 13665 13777
= 13663 1
* 51 51
* 51 5092
+ 13780 13781
* 51 355
+ 13780 13783
= 13784 1
+ 51 13781
+ 51 13783
= 13787 304
spec 56 5092 2127
refl 13786
law 13790
subst 13788 13781 5092 13789 13791
+ 1 13783
= 13784 13793
spec 56 51 2127
refl 13782
law 13796
subst 13794 13780 51 13795 13797
subst 13785 13786 13623 13792 13798
* 51 304
+ 13780 55
= 13800 13801
spec 13099 51 13100
spec 13802 5092 13803
subst 13779 13782 13623 13799 13804
refl 13662
law 13806
subst 13778 13660 13623 13805 13807
subst 13666 13667 13630 13776 13808
* 13625 1
+ 55 12650
= 13810 13811
spec 11883 1307 11884
spec 13812 13623 13813
subst 13628 13662 13630 13809 13814
subst 13628 13630 13617 13659 13815
* 13622 979
* 13625 13606
= 13818 13810
= 13606 1
+ 5092 51
+ 1 355
= 5064 13822
spec 15 5092 2127
spec 13823 51 13824
s 5092
+ 355 51
= 1 13827
= 13827 1
+ 5092 0
s 13830
+ 355 0
s 13832
= 13833 193
add0 5092
law 13835
refl 13831
law 13837
subst 13834 13830 5092 13836 13838
addS 5092 0
law 13840
subst 13829 13831 13826 13839 13841
refl 13821
law 13843
subst 13828 13821 13826 13842 13844
= 13606 193
refl 979
law 13847
subst 13846 70 5092 13732 13848
subst 13820 13826 13821 13845 13849
subst 13820 13821 13623 13825 13850
refl 13817
law 13852
subst 13819 979 13623 13851 13853
* 1 13606
= 13619 13855
= 13618 1
+ 1307 51
spec 13674 51 13675
s 1307
+ 1705 51
= 1 13861
= 13861 1
+ 1307 0
s 13864
+ 1705 0
s 13866
= 13867 193
add0 1307
law 13869
refl 13865
law 13871
subst 13868 13864 1307 13870 13872
addS 1307 0
law 13874
subst 13863 13865 13860 13873 13875
refl 13858
law 13877
subst 13862 13858 13860 13876 13878
= 13618 193
spec 13730 5 13731
refl 984
law 13882
subst 13880 69 1307 13881 13883
subst 13857 13860 13858 13879 13884
subst 13857 13858 13622 13859 13885
refl 985
law 13887
subst 13856 984 13622 13886 13888
subst 13621 13817 13624 13854 13889
subst 13621 13624 13617 13816 13890
subst 13620 985 13617 13891 13888
+ 13616 51
+ 355 1705
+ 13631 13894
+ 13895 51
= 13896 1
+ 51 13615
+ 13614 13898
+ 13631 304
+ 51 13640
= 13900 13901
* 17 12345
+ 13903 8
+ 13903 1
+ 5 13905
= 13904 13906
all 13907
spec 34 13614 2127
spec 13908 51 13909
spec 13902 13615 13910
+ 13615 51
+ 13614 13912
+ 13894 51
+ 13631 13914
= 13915 13640
= 13914 1
+ 5092 13622
+ 355 304
= 13919 13655
spec 13647 51 13648
spec 13920 1307 13921
+ 5092 13858
+ 355 13861
= 13924 5064
refl 13923
law 13926
subst 13925 13858 13622 13859 13927
+ 13894 1
+ 355 13672
= 13929 13930
+ 5069 5
+ 13932 1
= 13933 13644
all 13934
spec 23 5092 2127
spec 13935 1307 13936
spec 13931 51 13937
subst 13917 13923 13918 13928 13938
subst 13917 13918 13898 13922 13939
refl 13913
law 13941
subst 13916 13912 13898 13940 13942
+ 13895 1
+ 13631 13929
= 13944 13945
+ 13903 5
+ 13947 1
= 13948 13904
all 13949
spec 23 13614 2127
spec 13950 13615 13951
spec 13946 51 13952
subst 13897 13913 13899 13943 13953
subst 13897 13899 13617 13911 13954
s 13616
= 1 13896
+ 13616 0
s 13958
+ 13895 0
s 13960
= 13961 193
add0 13616
law 13963
refl 13959
law 13965
subst 13962 13958 13616 13964 13966
addS 13616 0
law 13968
subst 13897 13959 13956 13967 13969
refl 13893
law 13971
subst 13957 13893 13956 13970 13972
= 13610 193
= 13609 1
* 1 1307
+ 13976 5
+ 1 13977
* 17 13978
* 5 1705
+ 13980 17
+ 5 13981
* 112 13982
= 13983 1
* 17 13977
+ 70 13985
* 112 13981
+ 148 13987
= 13988 1
+ 5092 13985
+ 355 13987
= 13991 5064
= 13987 1
* 17 13976
+ 13994 69
* 112 13980
+ 13996 934
= 13997 1
+ 13614 69
+ 13631 934
= 14000 13640
refl 13999
law 14002
subst 14001 69 1307 13881 14003
+ 1 934
= 13997 14005
= 13996 1
* 17 1307
* 1 14008
* 5 12995
= 14010 59
= 12995 1
* 1307 17
spec 13746 17 13747
* 69 17
= 13001 798
refl 14015
law 14017
subst 14016 69 1307 13881 14018
= 1 13001
* 934 1
* 112 70
= 14021 14022
spec 12562 5 12563
spec 14023 17 14024
subst 14020 14015 14008 14025 14018
subst 14012 14015 14013 14019 14026
subst 14012 14013 13613 14014 14027
refl 14009
law 14029
subst 14011 14008 13613 14028 14030
* 5092 1307
spec 13724 1307 13725
* 70 1307
* 148 1705
= 14035 12321
refl 14034
law 14037
subst 14036 70 5092 13732 14038
= 1 14035
spec 13707 1307 13737
subst 14040 14034 13994 14041 14038
subst 14007 14034 14032 14039 14042
subst 14007 14032 14009 14033 14043
subst 14007 14009 13614 14031 14044
refl 13995
law 14046
subst 14006 13994 13614 14045 14047
subst 13998 13999 13629 14004 14048
+ 13980 1
* 112 14050
+ 13996 882
= 14051 14052
spec 12532 13976 12533
spec 14053 5 14054
subst 13993 13995 13629 14049 14055
refl 13990
law 14057
subst 13992 13985 13629 14056 14058
+ 1 13987
= 13988 14060
refl 13986
law 14062
subst 14061 70 5092 13732 14063
subst 13989 13990 13635 14059 14064
spec 12532 1 12533
spec 11744 13977 14066
subst 13984 13986 13635 14065 14067
subst 13984 13635 13616 13650 14068
= 13609 882
= 13608 1
+ 13977 1
+ 13981 5
= 14073 1
+ 13976 13
+ 13980 8
+ 5 14050
= 14076 14077
* 17 1724
+ 14079 8
+ 14079 1
+ 5 14081
= 14080 14082
all 14083
spec 34 13976 2127
spec 14084 1 14085
spec 14078 5 14086
+ 13976 8
+ 13980 18
= 14089 14050
refl 14088
law 14091
subst 14090 8 13 11919 14092
+ 13981 1
+ 13980 25
= 14094 14095
+ 14079 5
+ 14097 1
= 14098 14080
all 14099
spec 23 13976 2127
spec 14100 5 14101
spec 14096 1 14102
subst 14074 14088 14075 14093 14103
subst 14074 14075 13978 14087 14104
= 13608 13
= 13607 1
* 5 13623
* 17 13626
= 14109 1
+ 5 13976
spec 2314 13976 2315
* 5 5092
+ 3762 14113
* 17 355
+ 3348 14115
= 14116 1
+ 5 14113
+ 17 14115
= 14119 25
= 14115 1
* 64 17
spec 12632 17 12633
* 59 17
* 69 112
= 14125 798
refl 14124
law 14127
subst 14126 59 64 13700 14128
= 1 14125
spec 84 17 13710
subst 14130 14124 14113 14131 14128
subst 14121 14124 14122 14129 14132
subst 14121 14122 13976 14123 14133
refl 14118
law 14135
subst 14120 14113 13976 14134 14136
+ 1 14115
= 14116 14138
refl 14114
law 14140
subst 14139 3762 5 7259 14141
subst 14117 14118 14111 14137 14142
spec 11760 5092 11761
subst 14110 14114 14111 14143 14144
subst 14110 14111 13977 14112 14145
= 13607 70
refl 980
law 14148
subst 14147 979 13623 13851 14149
subst 14107 14108 13977 14146 14150
refl 981
law 14152
subst 14106 980 13977 14151 14153
subst 14071 14072 13978 14105 14154
refl 982
law 14156
subst 14070 981 13978 14155 14157
subst 13975 13979 13616 14069 14158
refl 983
law 14160
subst 13974 982 13616 14159 14161
subst 13611 13956 13893 13973 14162
subst 13611 13893 13617 13955 14163
subst 13611 13617 985 13892 14164
gen 14165
gen 14166
gen 14167
mp 989 13605 14168
intro 14169
* 9109 5
* 9758 1
s 14172
= 14171 14173
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
= 58 252
imp 14181 89
all 14182
spec 10533 193 2127
spec 483 1 2127
mp 483 14184 14185
= 113 127
imp 14187 89
all 14188
imp 14189 89
imp 1117 186
imp 10394 14191
spec 13269 17 13270
spec 14192 112 14193
+ 193 5
= 14195 17
spec 998 5 2127
+ 6 17
= 14198 1
+ 51 13
+ 168 5
= 1 14201
= 14201 1
+ 2300 5
= 14204 1
+ 51 18
= 14206 304
refl 2305
law 14208
subst 14207 8 13 11919 14209
spec 2303 1 2309
subst 14205 2305 14200 14210 14211
= 14201 13
refl 7
law 14214
subst 14213 6 2298 2336 14215
subst 14203 2304 14200 14212 14216
subst 14202 7 14200 14217 14215
+ 304 5
spec 2307 1 2308
spec 2306 5 14220
= 14198 42
+ 1 51
spec 15 1 2127
spec 14 51 14224
= 1 2313
= 2313 1
s 3186
= 2321 193
refl 14228
law 14230
subst 14229 3186 1 3356 14231
addS 1 0
law 14233
subst 14227 14228 193 14232 14234
refl 14223
law 14236
subst 14226 14223 193 14235 14237
subst 2205 14223 304 14225 14238
refl 14195
law 14240
subst 14222 193 304 14239 14241
subst 14199 14219 14200 14221 14242
subst 14199 14200 7 14218 14243
subst 14199 7 17 2127 14244
mp 14196 14197 14245
intro 14246
mp 1000 14194 14247
mp 14190 14248 2127
mp 5055 14186 14249
* 10678 5
s 13528
= 14251 14252
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
* 9109 1
* 9108 9108
* 9108 14261
s 14262
= 14260 14263
imp 14264 89
all 14265
= 304 9108
imp 14267 89
all 14268
imp 14269 89
spec 932 957 2127
= 304 421
imp 14272 89
all 14273
imp 14274 89
imp 308 14275
imp 11258 14276
spec 816 168 2127
spec 14277 252 14278
mp 8458 14279 11289
mp 1990 14280 2127
mp 14270 14271 14281
* 531 400
s 14283
* 14284 5
s 13513
= 14285 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
* 420 17
* 420 10677
* 14294 14295
+ 14296 5
* 10678 14297
= 14298 14252
imp 14299 89
all 14300
imp 14301 89
* 329 9108
* 6818 14303
+ 14304 1
spec 14291 14305 2127
* 9109 14305
* 9758 14304
s 14308
= 14307 14309
spec 14300 14304 2127
= 14298 1
* 9109 14304
+ 14313 14260
* 10678 14296
+ 14315 14251
= 14316 1
+ 14313 14263
* 10677 10677
* 10677 14319
s 14320
+ 14315 14321
= 14322 1
* 1070 14304
s 14324
+ 14313 14325
* 9671 14296
s 14327
+ 14315 14328
= 14329 1
+ 9109 1070
* 14331 14304
s 14332
+ 10678 9671
* 14334 14296
s 14335
* 1 14296
s 14337
= 14336 14338
= 1 9787
= 9787 1
+ 329 168
* 14342 395
s 14343
+ 420 329
* 14345 309
s 14346
= 14347 1
+ 9108 1070
s 14349
= 1 14334
+ 10678 1
+ 10677 1
s 14353
= 14352 14354
spec 11 9108 2127
spec 14355 1070 14356
refl 14331
law 14358
subst 14351 14331 14350 14357 14359
= 14347 193
* 14345 1
+ 600 616
= 14362 14363
+ 531 5
* 14365 1
* 531 1
+ 14367 59
= 14366 14368
all 14369
spec 80 329 2127
spec 14370 168 14371
spec 14364 395 14372
refl 14344
law 14374
subst 14361 14343 14349 14373 14375
subst 14348 14350 14331 14360 14376
s 7345
= 9787 14378
+ 329 17
s 14380
= 1 14345
addS 329 17
law 14383
refl 14342
law 14385
subst 14382 14342 14381 14384 14386
= 531 193
+ 420 112
= 1 14389
refl 14380
law 14391
subst 14390 14380 127 2127 14392
refl 420
law 14394
subst 14388 127 14380 14393 14395
subst 11890 14381 14342 14387 14396
refl 9758
law 14398
subst 14379 420 14342 14397 14399
subst 14341 14344 14331 14377 14400
subst 14340 9758 14331 14401 14399
refl 14333
law 14403
subst 14339 14331 9758 14402 14404
+ 14313 14324
s 14406
+ 14315 14327
s 14408
= 14409 193
= 1 14335
* 14334 1
* 10678 1
* 9671 1
+ 14413 14414
= 14412 14415
+ 14284 5
* 14417 1
* 14284 1
+ 14419 59
= 14418 14420
all 14421
spec 80 9109 2127
spec 14422 1070 14423
spec 14416 14304 14424
refl 14332
law 14426
subst 14411 14332 14406 14425 14427
refl 14407
law 14429
subst 14410 14406 14332 14428 14430
addS 14313 14324
law 14432
subst 14330 14407 14333 14431 14433
subst 14330 14333 14309 14405 14434
+ 14315 193
= 14322 14436
= 1 14327
= 14327 1
* 168 6818
* 395 14303
* 14440 14441
* 309 14295
* 1 14443
= 14444 14320
* 329 14294
= 1 14446
= 14446 1
* 168 5
* 329 14449
* 329 17
* 420 14451
= 14452 600
refl 14450
law 14454
subst 14453 14449 395 2127 14455
+ 13980 355
+ 1307 14457
+ 5 14458
= 1 14452
= 14452 1
+ 5 1307
* 3904 14462
* 7565 12325
= 14464 1
+ 14462 14457
+ 12325 1
+ 17 13672
= 14467 14468
spec 2372 1307 2373
spec 14469 14457 14470
* 51 14462
* 112 14462
+ 14472 14473
* 51 12325
* 127 12325
+ 14475 14476
= 14477 1
+ 14462 14473
+ 12325 14476
= 14480 14467
= 14476 1
+ 355 13980
+ 1 5069
= 5074 14484
spec 15 355 2127
spec 14485 13980 14486
* 112 1307
+ 148 14488
* 127 1705
+ 146 14490
= 14491 1
+ 355 14488
+ 5069 14490
= 14494 5074
= 14490 1
* 5 934
* 17 3232
= 14498 70
refl 14497
law 14500
subst 14499 934 1705 12702 14501
* 355 17
* 5069 1
* 17 3510
= 14504 14505
spec 13708 112 13709
spec 14506 17 14507
* 148 17
* 146 112
= 14510 798
refl 14509
law 14512
subst 14511 148 355 13030 14513
= 1 14510
* 146 1
* 127 70
= 14516 14517
spec 7466 5 7467
spec 14518 17 14519
subst 14515 14509 14488 14520 14513
subst 14496 14509 14503 14514 14521
subst 14496 14503 14497 14508 14522
subst 14496 14497 13980 14502 14523
refl 14493
law 14525
subst 14495 14488 13980 14524 14526
+ 1 14490
= 14491 14528
refl 14489
law 14530
subst 14529 148 355 13030 14531
subst 14492 14493 14483 14527 14532
* 127 25
+ 146 3510
= 14534 14535
all 3745
spec 74 112 2127
spec 14537 5 14538
spec 14536 1307 14539
subst 14482 14489 14483 14533 14540
subst 14482 14483 14457 14487 14541
refl 14479
law 14543
subst 14481 14473 14457 14542 14544
+ 1 14476
= 14477 14546
= 14475 1
* 51 1307
+ 218 14549
+ 9008 13074
= 14551 1
+ 5 14549
+ 17 13074
= 14554 25
spec 56 1307 2127
refl 14553
law 14557
subst 14555 14549 1307 14556 14558
+ 1 13074
= 14551 14560
refl 14550
law 14562
subst 14561 218 5 13088 14563
subst 14552 14553 14462 14559 14564
spec 13095 1307 13101
subst 14548 14550 14462 14565 14566
refl 14474
law 14568
subst 14547 14472 14462 14567 14569
subst 14478 14479 14466 14545 14570
spec 13193 14462 13194
subst 14465 14474 14466 14571 14572
subst 14465 14466 14459 14471 14573
* 3904 14449
* 7565 14451
= 14576 13191
= 14451 1
* 2300 5
* 3904 17
= 14580 1
+ 218 69
+ 9008 934
= 14583 1
+ 5 69
+ 17 934
= 14586 25
refl 14585
law 14588
subst 14587 69 1307 13881 14589
= 14583 14005
refl 14582
law 14592
subst 14591 218 5 13088 14593
subst 14584 14585 14462 14590 14594
= 13173 13176
spec 11883 17 11884
spec 14596 5 14597
subst 14581 14582 14462 14595 14598
= 14451 5092
refl 14449
law 14601
subst 14600 168 2300 7556 14602
subst 14578 14579 14462 14599 14603
refl 14575
law 14605
subst 14577 14449 14462 14604 14606
* 1 14451
= 14452 14608
subst 14609 329 3904 3931 14455
subst 14461 14575 14463 14607 14610
subst 14461 14463 14459 14574 14611
subst 14460 14450 14459 14612 14455
+ 5 355
* 2300 14614
+ 17 5069
* 3904 14616
= 14617 1
+ 1307 13980
+ 14614 14619
+ 1705 14079
+ 14616 14621
= 14622 1
+ 355 14619
+ 5 14624
+ 5069 14621
+ 17 14626
= 14627 25
= 14626 1
+ 1307 14483
+ 5069 14079
+ 1705 14631
= 14632 13672
refl 14630
law 14634
subst 14633 14483 14457 14487 14635
+ 5069 13672
+ 1705 5074
= 14637 14638
+ 1219 8
+ 5 5107
= 14640 14641
all 14642
spec 34 355 2127
spec 14643 1307 14644
spec 14639 13980 14645
subst 14629 14630 14458 14636 14646
refl 14625
law 14648
subst 14628 14624 14458 14647 14649
+ 14616 1
+ 17 5074
= 14651 14652
spec 2372 355 2373
spec 14653 14619 14654
subst 14623 14625 14459 14650 14655
* 51 14614
* 17 14614
+ 14657 14658
* 51 14616
* 112 14616
+ 14660 14661
= 14662 1
+ 14614 14658
+ 14616 14661
= 14665 14651
= 14661 1
+ 69 14115
* 112 5069
+ 934 14669
= 14670 1
+ 1307 14115
+ 1705 14669
= 14673 13672
= 14669 1
* 1307 112
spec 13746 112 13747
* 934 127
= 14678 3714
refl 14125
law 14680
subst 14679 69 1307 13881 14681
= 1 14678
spec 14023 112 14024
subst 14683 14125 14115 14684 14681
subst 14675 14125 14676 14682 14685
subst 14675 14676 13980 14677 14686
refl 14672
law 14688
subst 14674 14115 13980 14687 14689
+ 1 14669
= 14670 14691
refl 14668
law 14693
subst 14692 69 1307 13881 14694
subst 14671 14672 14619 14690 14695
* 112 25
+ 934 882
= 14697 14698
spec 12532 5 12533
spec 14699 355 14700
subst 14667 14668 14619 14696 14701
refl 14664
law 14703
subst 14666 14658 14619 14702 14704
+ 1 14661
= 14662 14706
= 14660 1
+ 218 13783
* 51 5069
+ 9008 14710
= 14711 1
+ 5 13783
+ 17 14710
= 14714 25
spec 56 355 2127
refl 14713
law 14717
subst 14715 13783 355 14716 14718
+ 1 14710
= 14711 14720
refl 14709
law 14722
subst 14721 218 5 13088 14723
subst 14712 14713 14614 14719 14724
spec 13095 355 13101
subst 14708 14709 14614 14725 14726
refl 14659
law 14728
subst 14707 14657 14614 14727 14729
subst 14663 14664 14620 14705 14730
spec 14596 14614 14597
subst 14618 14659 14620 14731 14732
subst 14618 14620 14459 14656 14733
* 2300 6818
* 3904 14294
= 14736 13173
= 14294 1
* 3904 5
* 7565 17
= 14740 1
+ 218 148
+ 9008 146
= 14743 1
+ 5 148
+ 17 146
= 14746 25
refl 14745
law 14748
subst 14747 148 355 13030 14749
+ 1 146
= 14743 14751
refl 14742
law 14753
subst 14752 218 5 13088 14754
subst 14744 14745 14614 14750 14755
spec 13193 5 13194
subst 14741 14742 14614 14756 14757
= 14294 5092
refl 6818
law 14760
subst 14759 329 3904 3931 14761
subst 14738 14739 14614 14758 14762
refl 14735
law 14764
subst 14737 6818 14614 14763 14765
* 1 14294
= 14446 14767
refl 14440
law 14769
subst 14768 168 2300 7556 14770
subst 14448 14735 14615 14766 14771
subst 14448 14615 14459 14734 14772
subst 14448 14459 14450 14613 14773
subst 14448 14450 9108 14456 14774
subst 14447 14440 9108 14775 14770
* 10677 1
= 14777 14320
= 1 14443
= 14443 1
* 395 329
* 14781 9108
* 309 420
* 14783 10677
* 1 10677
= 14784 14785
* 309 1
= 14787 7345
spec 66 395 2127
spec 14788 329 14789
refl 14782
law 14791
subst 14786 14781 9108 14790 14792
= 1 14784
* 14783 1
* 309 600
= 14795 14796
* 2791 1
* 400 59
= 14798 14799
all 14800
spec 86 395 2127
spec 14801 329 14802
spec 14797 9108 14803
subst 14794 14782 14441 14804 14792
subst 14780 14782 14261 14793 14805
refl 14441
law 14807
subst 14779 14441 14261 14806 14808
refl 14262
law 14810
subst 14778 14261 14441 14809 14811
subst 14445 9108 14440 14776 14812
* 14294 1
* 9671 14814
* 14446 14787
= 14815 14816
* 9717 59
* 400 1
* 421 14819
= 14818 14820
all 14821
* 531 17
* 14823 59
* 532 70
= 14824 14825
all 14826
all 14827
spec 940 168 2127
spec 14828 395 14829
spec 14822 6818 14830
spec 14817 14303 14831
subst 14439 14442 14262 14813 14832
refl 14324
law 14834
subst 14438 14324 14262 14833 14835
refl 14318
law 14837
subst 14437 14262 14324 14836 14838
subst 14323 14326 14309 14435 14839
+ 14315 1
= 14316 14841
refl 14314
law 14843
subst 14842 14260 14263 2127 14844
subst 14317 14318 14309 14840 14845
+ 14296 1
* 10678 14847
+ 14315 14413
= 14848 14849
* 14284 8
+ 14285 14419
= 14851 14852
all 14853
spec 74 9109 2127
spec 14854 14304 14855
spec 14850 1 14856
subst 14312 14314 14309 14846 14857
mp 14310 14311 14858
intro 14859
mp 14302 14306 14860
intro 14861
mp 14293 2127 14862
intro 14863
gen 14864
mp 14266 14282 14865
intro 14866
dne 14867
mp 14259 2127 14868
intro 14869
gen 14870
mp 14183 14250 14871
intro 14872
dne 14873
mp 14180 2127 14874
intro 14875
gen 14876
mp 291 2127 14877
intro 14878
dne 14879
intro 14880
intro 14881
intro 14882
intro 14883
gen 14884
gen 14885
gen 14886
gen 14887
mp 978 14170 14888
intro 14889
* 3232 69
= 14891 1
* 112 83
* 112 69
* 127 14894
= 14895 1
* 112 12631
* 146 148
= 1 14898
spec 14518 70 14519
refl 936
law 14901
subst 14899 936 14897 14900 14902
= 14895 3510
= 14894 1
* 17 148
= 1 14906
= 14906 1
= 14906 70
refl 12631
law 14910
subst 14909 70 5092 13732 14911
subst 14908 14113 13976 14134 14912
subst 14907 12631 13976 14913 14911
* 17 64
= 14488 1
* 1 69
= 14497 59
refl 14917
law 14919
subst 14918 69 1307 13881 14920
* 5092 5
spec 13724 5 13725
* 70 5
= 14509 5092
refl 14924
law 14926
subst 14925 70 5092 13732 14927
= 1 14509
spec 13707 5 13737
subst 14929 14924 14915 14930 14927
subst 14916 14924 14922 14928 14931
subst 14916 14922 14917 14923 14932
subst 14916 14917 13976 14921 14933
= 14894 882
refl 83
law 14936
subst 14935 59 64 13700 14937
subst 14905 14915 13976 14934 14938
subst 14905 13976 12631 14914 14939
refl 14893
law 14941
subst 14904 83 12631 14940 14942
subst 14896 14897 936 14903 14943
spec 13010 59 13011
subst 14892 14893 936 14944 14945
gen 14946
gen 14947
gen 14948
gen 14949
mp 941 14890 14950
intro 14951
spec 923 1 2127
mp 308 14953 2127
* 168 1
* 17 13612
s 14956
= 14955 14957
imp 14958 89
all 14959
imp 14960 89
s 59
* 6 14962
= 14963 927
spec 14959 14962 2127
s 64
* 193 14966
* 1 1
* 1 14968
s 14969
= 14967 14970
* 6 5
s 14972
* 8320 14973
= 14974 1
+ 14968 14969
+ 14968 14976
+ 14968 14977
+ 1 14978
+ 1 14979
+ 1 14980
+ 51 14981
+ 51 14982
* 193 193
* 193 14984
s 14985
* 6 6
* 6 14987
s 14988
= 1 14989
= 14989 1
+ 14982 51
+ 925 926
+ 925 14993
+ 925 14994
+ 5 14995
+ 5 14996
+ 5 14997
+ 51 14998
+ 14999 51
= 15000 1
+ 14981 51
+ 51 15002
+ 14998 51
+ 51 15004
= 15005 304
= 15004 1
+ 51 14980
+ 1 15008
spec 13130 14980 13132
+ 14980 51
+ 1 15011
+ 14997 51
+ 5 15013
= 15014 8
= 15013 1
+ 51 14979
+ 1 15017
spec 13130 14979 13132
+ 14979 51
+ 1 15020
+ 14996 51
+ 5 15022
= 15023 8
= 15022 1
+ 51 14978
+ 1 15026
spec 13130 14978 13132
+ 14978 51
+ 1 15029
+ 14995 51
+ 5 15031
= 15032 8
= 15031 1
+ 51 14977
+ 14968 15035
+ 925 304
+ 925 1
+ 51 15038
= 15037 15039
+ 13612 8
+ 13612 1
+ 5 15042
= 15041 15043
all 15044
spec 34 14968 2127
spec 15045 51 15046
spec 15040 14977 15047
+ 14977 51
+ 14968 15049
+ 14994 51
+ 925 15051
= 15052 15038
= 15051 1
+ 51 14976
+ 14968 15055
spec 15040 14976 15047
+ 14976 51
+ 14968 15058
+ 14993 51
+ 925 15060
= 15061 15038
= 15060 1
+ 51 14969
+ 14968 15064
spec 15040 14969 15047
+ 14969 51
+ 14968 15067
+ 926 51
+ 925 15069
= 15070 15038
+ 926 1
+ 1 926
= 15072 15073
spec 15 14969 2127
spec 15074 51 15075
refl 15068
law 15077
subst 15071 15067 15064 15076 15078
+ 14993 1
+ 925 15072
= 15080 15081
+ 13612 5
+ 15083 1
= 15084 15041
all 15085
spec 23 14968 2127
spec 15086 14969 15087
spec 15082 51 15088
subst 15063 15068 15065 15079 15089
subst 15063 15065 15055 15066 15090
refl 15059
law 15092
subst 15062 15058 15055 15091 15093
+ 14994 1
+ 925 15080
= 15095 15096
spec 15086 14976 15087
spec 15097 51 15098
subst 15054 15059 15056 15094 15099
subst 15054 15056 15035 15057 15100
refl 15050
law 15102
subst 15053 15049 15035 15101 15103
+ 14995 1
+ 925 15095
= 15105 15106
spec 15086 14977 15087
spec 15107 51 15108
subst 15034 15050 15036 15104 15109
subst 15034 15036 15026 15048 15110
refl 15030
law 15112
subst 15033 15029 15026 15111 15113
+ 14996 1
+ 5 15105
= 15115 15116
spec 22 14978 11679
spec 15117 51 15118
subst 15025 15030 15027 15114 15119
subst 15025 15027 15017 15028 15120
refl 15021
law 15122
subst 15024 15020 15017 15121 15123
+ 14997 1
+ 5 15115
= 15125 15126
spec 22 14979 11679
spec 15127 51 15128
subst 15016 15021 15018 15124 15129
subst 15016 15018 15008 15019 15130
refl 15012
law 15132
subst 15015 15011 15008 15131 15133
+ 14998 1
+ 5 15125
= 15135 15136
spec 22 14980 11679
spec 15137 51 15138
subst 15007 15012 15009 15134 15139
subst 15007 15009 14982 15010 15140
refl 15003
law 15142
subst 15006 15002 14982 15141 15143
+ 14999 1
+ 51 15135
= 15145 15146
spec 2307 14981 2308
spec 15147 51 15148
subst 15001 15003 14983 15144 15149
s 14982
= 1 15000
+ 14982 0
s 15153
+ 14999 0
s 15155
= 15156 193
add0 14982
law 15158
refl 15154
law 15160
subst 15157 15153 14982 15159 15161
addS 14982 0
law 15163
subst 15001 15154 15151 15162 15164
refl 14992
law 15166
subst 15152 14992 15151 15165 15167
= 14989 193
= 14988 1
+ 1 14968
+ 1 15171
+ 51 15172
* 304 15173
+ 5 925
+ 5 15175
+ 51 15176
* 2298 15177
= 15178 1
+ 1 14977
+ 15173 15180
+ 5 14994
+ 15177 15182
= 15183 1
+ 15172 15180
+ 51 15185
+ 15176 15182
+ 51 15187
= 15188 304
= 15187 1
+ 15171 15180
+ 1 15191
+ 15175 15182
+ 5 15193
= 15194 8
= 15193 1
+ 14968 15180
+ 1 15197
+ 925 15182
+ 5 15199
= 15200 8
+ 925 8
+ 5 15038
= 15202 15203
spec 15045 1 15046
spec 15204 14977 15205
refl 15198
law 15207
subst 15201 15197 14979 15206 15208
+ 15175 1
= 15210 15203
spec 22 14968 11679
spec 15211 15180 15212
subst 15196 15198 14980 15209 15213
refl 15192
law 15215
subst 15195 15191 14980 15214 15216
+ 15176 1
+ 5 15210
= 15218 15219
spec 22 15171 11679
spec 15220 15180 15221
subst 15190 15192 14981 15217 15222
refl 15186
law 15224
subst 15189 15185 14981 15223 15225
+ 15177 1
+ 51 15218
= 15227 15228
spec 2307 15172 2308
spec 15229 15180 15230
subst 15184 15186 14982 15226 15231
* 51 15173
* 1 15173
+ 15233 15234
* 51 15177
* 5 15177
+ 15236 15237
= 15238 1
+ 15173 15234
+ 15177 15237
= 15241 15227
= 15237 1
* 1 15172
+ 52 15244
* 5 15176
+ 3762 15246
= 15247 1
+ 1 15244
+ 5 15246
= 15250 8
= 15246 1
* 1 15171
+ 14968 15253
* 5 15175
+ 925 15255
= 15256 15038
* 5 8
+ 925 59
= 15258 15259
spec 73 1 3781
spec 15260 14968 15261
refl 15254
law 15263
subst 15257 15253 14976 15262 15264
spec 15260 15171 15261
subst 15252 15254 14977 15265 15266
refl 15249
law 15268
subst 15251 15244 14977 15267 15269
+ 1 15246
= 15247 15271
refl 15245
law 15273
subst 15272 52 1 3768 15274
subst 15248 15249 15180 15270 15275
spec 3780 15172 3782
subst 15243 15245 15180 15276 15277
refl 15240
law 15279
subst 15242 15234 15180 15278 15280
+ 1 15237
= 15238 15282
= 15236 1
* 51 15172
+ 13780 15285
* 51 15176
+ 13780 15287
= 15288 1
+ 51 15285
+ 51 15287
= 15291 304
= 15287 1
* 51 15171
+ 55 15294
* 51 15175
+ 218 15296
= 15297 1
+ 1 15294
+ 5 15296
= 15300 8
= 15296 1
* 51 14968
+ 55 15303
* 51 925
+ 218 15305
= 15306 1
+ 1 15303
+ 5 15305
= 15309 8
spec 56 14968 2127
refl 15308
law 15312
subst 15310 15303 14968 15311 15313
+ 1 15305
= 15306 15315
refl 15304
law 15317
subst 15316 55 1 12251 15318
subst 15307 15308 15171 15314 15319
spec 13099 1 13100
spec 13098 14968 15321
subst 15302 15304 15171 15320 15322
refl 15299
law 15324
subst 15301 15294 15171 15323 15325
+ 1 15296
= 15297 15327
refl 15295
law 15329
subst 15328 55 1 12251 15330
subst 15298 15299 15172 15326 15331
spec 13098 15171 15321
subst 15293 15295 15172 15332 15333
refl 15290
law 15335
subst 15292 15285 15172 15334 15336
+ 1 15287
= 15288 15338
refl 15286
law 15340
subst 15339 13780 51 13795 15341
subst 15289 15290 15173 15337 15342
spec 13802 15172 13803
subst 15284 15286 15173 15343 15344
refl 15235
law 15346
subst 15283 15233 15173 15345 15347
subst 15239 15240 15181 15281 15348
spec 11883 1 11884
spec 11882 15173 15350
subst 15179 15235 15181 15349 15351
subst 15179 15181 14982 15232 15352
* 304 14984
* 2298 14987
= 15355 11880
= 14987 1
* 304 304
* 2298 2298
= 15359 1
+ 304 15171
spec 2306 15171 14220
* 1 304
+ 13800 15363
* 51 2298
* 5 2298
+ 15365 15366
= 15367 1
+ 304 15363
+ 2298 15366
= 15370 2304
= 15366 1
+ 52 14968
+ 3762 925
+ 1 925
= 15374 15375
refl 15373
law 15377
subst 15376 52 1 3768 15378
spec 3780 1 3782
subst 15372 15373 15171 15379 15380
refl 15369
law 15382
subst 15371 15363 15171 15381 15383
+ 1 15366
= 15367 15385
= 15365 1
+ 13780 218
= 15388 1
+ 51 55
+ 51 218
= 15391 304
refl 15390
law 15393
subst 15392 55 1 12251 15394
+ 1 218
= 15388 15396
refl 13801
law 15398
subst 15397 13780 51 13795 15399
subst 15389 15390 304 15395 15400
spec 13802 1 13803
subst 15387 13801 304 15401 15402
refl 15364
law 15404
subst 15386 13800 304 15403 15405
subst 15368 15369 15361 15384 15406
spec 11882 304 15350
subst 15360 15364 15361 15407 15408
subst 15360 15361 15173 15362 15409
* 304 193
* 2298 6
= 15412 11880
refl 15411
law 15414
subst 15413 193 304 14239 15415
* 1 6
= 14987 15417
refl 14984
law 15419
subst 15418 193 304 14239 15420
subst 15357 15411 15358 15416 15421
subst 15357 15358 15173 15410 15422
refl 15354
law 15424
subst 15356 14984 15173 15423 15425
* 1 14987
= 14988 15427
refl 14985
law 15429
subst 15428 193 304 14239 15430
subst 15170 15354 15174 15426 15431
subst 15170 15174 14982 15353 15432
refl 14986
law 15434
subst 15169 14985 14982 15433 15435
subst 14991 15151 14992 15168 15436
subst 14991 14992 14983 15150 15437
subst 14990 14986 14983 15438 15435
+ 51 304
+ 51 15171
* 15440 15441
+ 51 2298
+ 51 15175
* 15443 15444
= 15445 1
+ 1 15180
+ 51 15447
+ 15441 15448
+ 5 15182
+ 51 15450
+ 15444 15451
= 15452 1
+ 15171 15448
+ 51 15454
+ 15175 15451
+ 51 15456
= 15457 304
= 15456 1
+ 14968 15448
+ 1 15460
+ 925 15451
+ 5 15462
= 15463 8
= 15462 1
+ 14968 15447
+ 51 15466
+ 925 15450
+ 51 15468
= 15469 304
= 15468 1
spec 15204 15180 15205
subst 15471 15198 14980 15209 15472
refl 15467
law 15474
subst 15470 15466 14980 15473 15475
spec 15040 15447 15047
subst 15465 15467 15008 15476 15477
refl 15461
law 15479
subst 15464 15460 15008 15478 15480
spec 15211 15448 15212
subst 15459 15461 15009 15481 15482
subst 15459 15009 14982 15010 15483
refl 15455
law 15485
subst 15458 15454 14982 15484 15486
+ 15444 1
+ 51 15210
= 15488 15489
spec 2307 15171 2308
spec 15490 15448 15491
subst 15453 15455 14983 15487 15492
* 51 15441
* 304 15441
+ 15494 15495
* 51 15444
* 2298 15444
+ 15497 15498
= 15499 1
+ 15441 15495
+ 15444 15498
= 15502 15488
= 15498 1
+ 1 14976
+ 15441 15505
+ 5 14993
+ 15444 15507
= 15508 1
+ 15171 15505
+ 51 15510
+ 15175 15507
+ 51 15512
= 15513 304
= 15512 1
+ 14968 15505
+ 1 15516
+ 925 15507
+ 5 15518
= 15519 8
spec 15204 14976 15205
refl 15517
law 15522
subst 15520 15516 15180 15521 15523
spec 15211 15505 15212
subst 15515 15517 15447 15524 15525
refl 15511
law 15527
subst 15514 15510 15447 15526 15528
spec 15490 15505 15491
subst 15509 15511 15448 15529 15530
* 1 15441
+ 15494 15532
* 5 15444
+ 15497 15534
= 15535 1
+ 15441 15532
+ 15444 15534
= 15538 15488
= 15534 1
+ 52 15253
+ 3762 15255
= 15542 1
+ 1 15253
+ 5 15255
= 15545 8
refl 15544
law 15547
subst 15546 15253 14976 15262 15548
+ 1 15255
= 15542 15550
refl 15541
law 15552
subst 15551 52 1 3768 15553
subst 15543 15544 15505 15549 15554
spec 3780 15171 3782
subst 15540 15541 15505 15555 15556
refl 15537
law 15558
subst 15539 15532 15505 15557 15559
+ 1 15534
= 15535 15561
= 15497 1
+ 13780 15294
+ 13780 15296
= 15565 1
+ 51 15294
+ 51 15296
= 15568 304
refl 15567
law 15570
subst 15569 15294 15171 15323 15571
= 15565 15327
refl 15564
law 15574
subst 15573 13780 51 13795 15575
subst 15566 15567 15441 15572 15576
spec 13802 15171 13803
subst 15563 15564 15441 15577 15578
refl 15533
law 15580
subst 15562 15494 15441 15579 15581
subst 15536 15537 15506 15560 15582
spec 11882 15441 15350
subst 15504 15533 15506 15583 15584
subst 15504 15506 15448 15531 15585
refl 15501
law 15587
subst 15503 15495 15448 15586 15588
+ 1 15498
= 15499 15590
refl 15496
law 15592
subst 15591 15494 15441 15579 15593
subst 15500 15501 15449 15589 15594
* 15443 1
+ 55 11880
= 15596 15597
spec 11883 304 11884
spec 15598 15441 15599
subst 15446 15496 15449 15595 15600
subst 15446 15449 14983 15493 15601
* 193 1
s 15603
* 15440 15604
* 15443 14973
= 15606 15596
= 14973 1
+ 15171 51
+ 15175 51
= 15610 1
+ 51 14968
+ 1 15612
spec 13130 14968 13132
+ 14968 51
+ 1 15615
+ 925 51
+ 5 15617
= 15618 8
= 15038 15375
spec 15 14968 2127
spec 15620 51 15621
refl 15616
law 15623
subst 15619 15615 15612 15622 15624
spec 15211 51 15212
subst 15611 15616 15613 15625 15626
subst 15611 15613 15441 15614 15627
s 15171
= 1 15610
+ 15171 0
s 15631
+ 15175 0
s 15633
= 15634 193
add0 15171
law 15636
refl 15632
law 15638
subst 15635 15631 15171 15637 15639
addS 15171 0
law 15641
subst 15611 15632 15629 15640 15642
refl 15609
law 15644
subst 15630 15609 15629 15643 15645
= 14973 193
= 14972 1
* 304 1
* 2298 5
= 15650 1
+ 55 14968
+ 218 925
= 15653 15375
refl 15652
law 15655
subst 15654 55 1 12251 15656
spec 11882 1 15350
subst 15651 15652 15171 15657 15658
= 14972 64
refl 15603
law 15661
subst 15660 193 304 14239 15662
subst 15648 15649 15171 15659 15663
refl 15604
law 15665
subst 15647 15603 15171 15664 15666
subst 15608 15629 15609 15646 15667
subst 15608 15609 15441 15628 15668
refl 15605
law 15670
subst 15607 15604 15441 15669 15671
* 1 14973
= 14974 15673
s 193
= 8320 1
+ 304 51
+ 2298 51
= 15678 1
+ 51 14223
+ 51 2313
= 15681 304
refl 15680
law 15683
subst 15682 14223 304 14225 15684
spec 2306 51 14220
subst 15679 15680 15440 15685 15686
s 304
= 1 15678
+ 304 0
s 15690
+ 2298 0
s 15692
= 15693 193
add0 304
law 15695
refl 15691
law 15697
subst 15694 15690 304 15696 15698
addS 304 0
law 15700
subst 15679 15691 15688 15699 15701
refl 15677
law 15703
subst 15689 15677 15688 15702 15704
= 8320 193
refl 15675
law 15707
subst 15706 193 304 14239 15708
subst 15676 15688 15677 15705 15709
subst 15676 15677 15440 15687 15710
* 15675 15604
refl 15712
law 15713
subst 15674 15675 15440 15711 15714
subst 14975 15605 15442 15672 15715
subst 14975 15442 14983 15602 15716
subst 14975 14983 14986 15439 15717
subst 14971 193 5 8187 15718
mp 14964 14965 15719
intro 15720
mp 14961 2127 15721
intro 15722
gen 15723
mp 196 14954 15724
intro 15725
dne 15726
intro 15727
gen 15728
mp 933 14952 15729
intro 15730
mp 308 6662 2127
mp 2968 15732 6672
intro 15733
mp 192 8179 15734
intro 15735
gen 15736
mp 924 15731 15737
intro 15738
imp 1263 908
imp 308 15740
all 15741
imp 15742 912
imp 15743 89
imp 15744 89
imp 308 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 920 15750
all 15751
imp 1306 908
imp 308 15753
all 15754
imp 15755 200
imp 15756 89
imp 15757 89
imp 308 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
ind 920
= 59 168
imp 15765 89
all 15766
imp 15767 89
imp 1306 15768
imp 308 15769
all 15770
imp 102 89
imp 15771 15772
imp 15773 89
imp 15774 89
imp 483 15775
imp 15776 89
spec 15761 193 2127
mp 483 2127 14185
spec 4909 0 5009
mp 308 15780 2127
mp 1306 15781 2127
mp 1302 8296 15782
intro 15783
dne 15784
intro 15785
intro 15786
gen 15787
mp 15771 2127 15788
mp 102 15789 11041
intro 15790
mp 15774 15779 15791
intro 15792
mp 15777 15778 15793
intro 15794
mp 15763 15764 15795
imp 8463 908
imp 308 15797
all 15798
imp 15799 5051
imp 15800 89
imp 15801 89
imp 308 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
* 5 168
= 304 15808
imp 15809 89
all 15810
imp 15811 89
* 17 329
= 59 15813
imp 15814 89
all 15815
imp 15816 89
imp 1263 15817
imp 308 15818
all 15819
= 113 15808
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
imp 15820 15825
imp 15826 89
imp 15827 89
imp 15812 15828
imp 15829 89
spec 15805 15417 2127
spec 816 1 2127
spec 815 6 15832
mp 308 15833 2127
mp 1259 15834 8492
mp 15812 2127 15835
= 1 168
imp 15837 89
= 70 112
imp 15839 89
all 15840
imp 15841 89
= 70 148
imp 15843 89
all 15844
imp 15845 89
imp 15842 15846
spec 893 1 2127
spec 892 5 15848
spec 15847 168 15849
imp 562 993
imp 308 15851
spec 15852 1 2127
mp 308 15853 2127
spec 895 17 13494
spec 209 168 13492
mp 1263 15856 2127
mp 15838 15857 2127
mp 628 15855 15858
mp 451 15854 15859
mp 908 15850 15860
mp 15817 2127 15861
intro 15862
= 64 15808
spec 15815 5 2127
= 5092 15813
subst 5964 1 168 2127 6030
* 1 329
= 616 15868
spec 66 168 2127
spec 15869 5 15870
subst 15866 168 1 15867 15871
mp 15864 15865 15872
intro 15873
mp 15817 2127 15874
intro 15875
mp 15838 15863 15876
intro 15877
dne 15878
intro 15879
intro 15880
gen 15881
mp 15820 2127 15882
= 8 15808
imp 15884 89
all 15885
imp 15886 89
spec 8125 1 8126
spec 11207 15417 15888
mp 121 15889 2127
spec 903 1 2127
spec 902 6 15891
mp 1259 15892 8492
mp 15887 15890 15893
mp 15824 15883 15894
intro 15895
mp 15827 15836 15896
intro 15897
mp 15830 15831 15898
intro 15899
intro 15900
mp 121 2127 2127
intro 15902
intro 15903
mp 913 2127 15904
intro 15905
dne 15906
mp 121 15901 15907
intro 15908
mp 911 2127 2127
intro 15910
intro 15911
mp 913 2127 15912
intro 15913
dne 15914
mp 911 15909 15915
intro 15916
mp 914 2127 2127
intro 15918
intro 15919
mp 916 2127 15920
intro 15921
dne 15922
mp 914 15917 15923
intro 15924
mp 916 2127 10372
intro 15926
dne 15927
mp 308 15925 15928
intro 15929
mp 917 15930 2127
mp 15807 2127 15931
intro 15932
gen 15933
mp 919 2127 15934
intro 15935
dne 15936
intro 15937
gen 15938
mp 15752 15796 15939
gen 15940
mp 922 15739 15941
intro 15942
= 5156 69
imp 15944 89
all 15945
imp 15946 89
= 25 3348
imp 15948 89
all 15949
imp 15950 89
= 113 3346
imp 15952 89
all 15953
imp 15954 89
+ 3346 1
= 15956 5
imp 15957 89
all 15958
imp 15959 89
imp 15960 121
imp 15955 15961
spec 11208 3762 11209
spec 15962 59 15963
= 5 3762
imp 5391 121
spec 110 5 2127
spec 15966 3762 15967
= 1 3348
refl 3762
law 15970
subst 15969 3762 5 7259 15971
mp 15965 15968 15972
mp 15951 15964 15973
= 15956 148
imp 15975 89
all 15976
imp 15977 89
imp 308 15978
imp 5178 15979
= 147 4834
imp 15981 89
all 15982
imp 15983 89
imp 108 15984
imp 4823 15985
all 15986
= 1501 112
imp 15988 89
all 15989
imp 15990 89
+ 2034 1
= 15992 148
imp 15993 89
all 15994
imp 15995 89
imp 108 15996
imp 15991 15997
all 15998
all 15999
spec 157 5 2127
spec 16000 5 16001
spec 15987 51 16002
spec 15980 1 16003
mp 5168 16004 10405
mp 308 16005 2127
mp 15947 15974 16006
intro 16007
gen 16008
gen 16009
mp 904 15943 16010
intro 16011
+ 2317 1
= 16013 2313
imp 16014 89
all 16015
imp 16016 89
= 7587 18
imp 16018 89
all 16019
imp 16020 89
imp 16021 11205
all 16022
spec 166 5 2127
spec 16023 1 16024
spec 164 51 16025
= 169 2313
imp 16027 89
all 16028
imp 16029 89
= 16013 168
imp 16031 89
all 16032
imp 16033 89
+ 3909 1
= 16035 329
imp 16036 89
all 16037
imp 16038 89
= 16035 5
imp 16040 89
all 16041
imp 16042 89
imp 5082 16043
imp 16039 16044
+ 3914 1
= 16046 17
imp 16047 89
all 16048
imp 16049 89
= 16046 5
imp 16051 89
all 16052
imp 16053 89
imp 108 16054
imp 16050 16055
all 16056
spec 125 2313 2127
spec 16057 6 16058
spec 16045 14223 16059
= 2313 6
imp 2319 16043
spec 110 2313 2127
spec 16062 6 16063
refl 6
law 16065
subst 15837 6 2298 2336 16066
subst 2319 2298 6 16067 2316
mp 16061 16064 16068
mp 16034 16060 16069
= 7 2313
imp 16071 89
all 16072
imp 16073 89
= 330 168
imp 16075 89
all 16076
imp 16077 89
imp 186 5082
imp 16078 16079
spec 5091 193 5093
spec 16080 14223 16081
mp 173 16082 2127
= 193 14223
imp 2205 186
spec 110 193 2127
spec 16085 14223 16086
subst 14226 14223 304 14225 14237
subst 2205 304 14223 16088 14239
mp 16084 16087 16089
mp 16074 16083 16090
mp 16030 16070 16091
mp 16017 16026 16092
intro 16093
gen 16094
gen 16095
mp 897 16012 16096
intro 16097
= 3510 934
imp 16099 89
all 16100
imp 16101 89
* 112 64
= 16103 69
spec 16100 64 2127
* 127 1307
= 16106 1
* 882 5
* 4834 17
= 16109 5092
refl 16108
law 16111
subst 16110 882 17 2127 16112
= 1 16109
spec 7462 5 7468
subst 16114 16108 16103 16115 16112
subst 16107 16108 69 16113 16116
mp 16104 16105 16117
intro 16118
mp 16102 2127 16119
intro 16120
gen 16121
mp 885 2127 16122
intro 16123
dne 16124
intro 16125
gen 16126
gen 16127
gen 16128
mp 894 16098 16129
intro 16130
= 7 355
imp 16132 89
all 16133
imp 16134 89
imp 503 505
imp 393 505
= 330 253
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
imp 451 16142
imp 16143 89
imp 16144 89
imp 5351 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 387 16150
imp 495 16151
imp 16152 89
imp 16137 16153
imp 16154 89
imp 16155 89
imp 16136 16156
imp 16157 89
imp 859 16158
imp 204 16159
imp 797 16160
imp 387 16161
imp 495 16162
= 563 691
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
imp 562 16168
imp 16169 89
imp 16170 89
imp 5487 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 499 16176
imp 1500 16177
imp 16178 89
imp 506 16179
imp 16180 89
imp 16181 89
imp 5472 16182
imp 16183 89
imp 16141 16184
imp 451 16185
imp 1394 16186
imp 499 16187
imp 1500 16188
all 16189
= 563 310
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
imp 562 16195
imp 16196 89
imp 16197 89
imp 4634 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 499 16203
imp 4600 16204
imp 16205 89
imp 506 16206
imp 16207 89
imp 16208 89
imp 4594 16209
imp 16210 89
imp 4410 16211
imp 451 16212
imp 4406 16213
imp 499 16214
imp 4600 16215
all 16216
all 16217
spec 592 17 2127
spec 16218 1 16219
spec 16190 5 16220
spec 16163 1 16221
mp 383 16222 2127
imp 797 308
imp 1394 308
all 16225
spec 835 17 2127
spec 4907 17 4912
mp 3030 16228 4914
mp 383 16229 2127
mp 499 16227 16230
spec 16226 5 16231
spec 16224 1 16232
mp 831 16233 2127
mp 308 16223 16234
mp 831 16235 2127
mp 92 16236 5189
+ 219 1
= 16238 355
imp 16239 89
all 16240
imp 16241 89
= 7 219
imp 16243 89
all 16244
imp 16245 89
= 169 9009
imp 16247 89
all 16248
imp 16249 89
+ 9009 1
= 16251 5
imp 16252 89
all 16253
imp 16254 89
imp 16255 186
imp 16250 16256
s 55
spec 13269 16258 13270
spec 16257 5092 16259
= 193 16258
spec 16085 16258 16086
= 1 219
= 219 1
= 219 193
refl 16258
law 16266
subst 16265 55 1 12251 16267
subst 16264 193 14223 14238 16268
subst 16264 14223 304 14225 16269
subst 16263 16258 304 16270 16267
subst 2205 304 16258 16271 14239
mp 16261 16262 16272
mp 16246 16260 16273
= 8100 355
imp 16275 89
all 16276
imp 16277 89
= 16238 148
imp 16279 89
all 16280
imp 16281 89
= 16251 146
imp 16283 89
all 16284
imp 16285 89
imp 8116 16255
imp 16286 16287
+ 8971 1
= 16289 17
imp 16290 89
all 16291
imp 16292 89
= 16289 5
imp 16294 89
all 16295
imp 16296 89
imp 108 16297
imp 16293 16298
all 16299
spec 125 16258 2127
spec 16300 70 16301
spec 16288 5092 16302
= 16251 4834
imp 16304 89
all 16305
imp 16306 89
imp 108 16307
imp 387 16308
imp 495 16309
= 16251 3512
imp 16311 89
all 16312
imp 16313 89
imp 108 16314
imp 387 16315
imp 1500 16316
all 16317
= 16251 148
imp 16319 89
all 16320
imp 16321 89
imp 108 16322
imp 387 16323
imp 383 16324
all 16325
all 16326
spec 852 51 2127
spec 16327 17 16328
spec 16318 1 16329
spec 16310 1 16330
mp 383 16331 2127
mp 308 16332 16234
mp 92 16333 5189
mp 16282 16303 16334
spec 8146 5092 8147
mp 13698 16336 13732
mp 16278 16335 16337
mp 16242 16274 16338
mp 16135 16237 16339
intro 16340
intro 16341
gen 16342
gen 16343
gen 16344
mp 881 16131 16345
intro 16346
+ 14294 1
= 16348 148
imp 16349 89
all 16350
imp 16351 89
= 842 14294
imp 16353 89
all 16354
imp 16355 89
= 1405 10060
imp 16357 89
all 16358
imp 16359 89
+ 10060 1
= 16361 5
imp 16362 89
all 16363
imp 16364 89
= 1405 5
imp 16366 89
all 16367
imp 16368 89
imp 16365 16369
imp 16360 16370
= 3435 17
imp 16372 89
all 16373
imp 16374 89
= 3435 5
imp 16376 89
all 16377
imp 16378 89
imp 108 16379
imp 16375 16380
all 16381
spec 125 13606 2127
spec 16382 6818 16383
spec 16371 70 16384
+ 146 51
+ 16386 1
= 16387 14294
imp 16388 89
all 16389
imp 16390 89
= 842 16386
imp 16392 89
all 16393
imp 16394 89
+ 1403 51
= 1405 16396
imp 16397 89
all 16398
imp 16399 89
+ 16396 1
= 16401 5
imp 16402 89
all 16403
imp 16404 89
imp 16405 16369
imp 16400 16406
+ 148 51
spec 16382 16408 16383
spec 16407 6818 16409
= 13606 16408
= 841 1
imp 16412 16369
spec 110 13606 2127
spec 16413 16408 16414
= 1 16386
= 16386 1
spec 14485 51 14486
= 16386 14223
refl 16408
law 16420
subst 16419 148 355 13030 16421
subst 16417 13827 13626 16418 16422
subst 16416 16408 13626 16423 16421
s 355
+ 5069 51
= 1 16426
= 16426 1
+ 5069 0
s 16429
= 16430 193
add0 355
law 16432
refl 13833
law 16434
subst 16431 13832 355 16433 16435
addS 355 0
law 16437
subst 16428 13833 16425 16436 16438
refl 13827
law 16440
subst 16427 13827 16425 16439 16441
= 841 193
refl 13606
law 16444
subst 16443 148 355 13030 16445
subst 16412 16425 13827 16442 16446
subst 16412 13827 13626 16418 16447
subst 16412 13626 16408 16424 16448
mp 16411 16415 16449
mp 16395 16410 16450
+ 146 17
+ 16452 1
= 16453 14294
imp 16454 89
all 16455
imp 16456 89
= 16387 16452
imp 16458 89
all 16459
imp 16460 89
+ 1403 112
= 16401 16462
imp 16463 89
all 16464
imp 16465 89
+ 16462 1
= 16467 5
imp 16468 89
all 16469
imp 16470 89
imp 16471 16405
imp 16466 16472
+ 1942 51
+ 16474 1
= 16475 17
imp 16476 89
all 16477
imp 16478 89
= 16475 5
imp 16480 89
all 16481
imp 16482 89
imp 108 16483
imp 16479 16484
all 16485
+ 148 5
spec 125 16408 2127
spec 16486 16487 16488
spec 16473 6818 16489
= 147 146
imp 16491 89
all 16492
imp 16493 89
+ 1403 1
= 16495 1403
imp 16496 89
all 16497
imp 16498 89
+ 1403 5
= 16401 16500
imp 16501 89
all 16502
imp 16503 89
imp 308 16504
imp 16499 16505
+ 1942 1
= 16507 1942
imp 16508 89
all 16509
imp 16510 89
+ 1942 17
+ 16512 1
+ 1942 5
= 16513 16514
imp 16515 89
all 16516
imp 16517 89
imp 108 16518
imp 16511 16519
all 16520
+ 1947 1
= 16522 112
imp 16523 89
all 16524
imp 16525 89
+ 1947 17
+ 16527 1
= 16528 135
imp 16529 89
all 16530
imp 16531 89
imp 108 16532
imp 16526 16533
all 16534
all 16535
spec 144 148 2127
spec 16536 148 16537
spec 16521 51 16538
spec 16506 5 16539
spec 92 148 2127
mp 16494 16540 16541
mp 387 16542 2127
mp 16461 16490 16543
= 16487 6818
= 16452 1
imp 16546 16471
spec 110 16487 2127
spec 16547 6818 16548
= 1 14294
subst 16550 6818 14614 14763 14761
+ 355 5
spec 14485 5 14486
= 16452 42
refl 16487
law 16555
subst 16554 148 355 13030 16556
subst 16546 16552 14614 16553 16557
subst 16546 14614 6818 16551 16558
mp 16545 16549 16559
mp 16457 16544 16560
mp 16391 16451 16561
mp 16356 16385 16562
= 16361 4834
imp 16564 89
all 16565
imp 16566 89
imp 121 16567
imp 6245 16568
* 748 17
+ 16570 1
= 16571 3512
imp 16572 89
all 16573
imp 16574 89
imp 108 16575
imp 6283 16576
all 16577
* 1649 17
+ 16579 1
= 16580 148
imp 16581 89
all 16582
imp 16583 89
imp 108 16584
imp 6319 16585
all 16586
all 16587
spec 157 329 2127
spec 16588 17 16589
spec 16578 5 16590
spec 16569 1 16591
mp 840 16592 2127
mp 108 16593 2127
mp 16352 16563 16594
intro 16595
intro 16596
intro 16597
gen 16598
gen 16599
gen 16600
gen 16601
mp 853 16347 16602
intro 16603
imp 783 308
all 16605
imp 833 16606
all 16607
imp 720 308
all 16609
ind 833
imp 354 721
spec 723 5 2127
spec 16612 1 16613
mp 720 16614 2127
subst 5964 1 51 16615 6030
spec 92 51 2127
subst 308 51 1 16616 16617
intro 16618
gen 16619
mp 16610 16611 16620
= 5 3714
imp 16622 89
imp 5351 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
imp 1684 16628
imp 7307 89
imp 7116 16630
all 16631
spec 808 17 2127
spec 16632 5 16633
spec 16629 1 16634
mp 783 16635 2127
mp 799 2127 2127
intro 16637
intro 16638
mp 801 2127 16639
intro 16640
dne 16641
subst 3327 5 798 16642 3344
spec 815 112 15832
imp 5351 308
spec 16645 1 2127
mp 797 2127 2127
intro 16647
intro 16648
mp 801 2127 16649
intro 16650
dne 16651
mp 797 16646 16652
mp 308 16644 16653
mp 945 16654 2127
subst 308 798 5 16643 16655
mp 387 2127 16656
intro 16657
gen 16658
mp 804 16636 16659
intro 16660
dne 16661
intro 16662
gen 16663
intro 16664
gen 16665
mp 16608 16621 16666
intro 16667
gen 16668
mp 836 16604 16669
intro 16670
+ 13780 1
= 16672 69
imp 16673 89
all 16674
imp 16675 89
= 304 13780
imp 16677 89
all 16678
imp 16679 89
= 16672 5
imp 16681 89
all 16682
imp 16683 89
imp 16684 308
imp 16680 16685
spec 4910 13780 4911
spec 16686 59 16687
= 51 13780
= 51 1
imp 16690 308
spec 110 51 2127
spec 16691 13780 16692
= 1 13780
refl 13780
law 16695
subst 16694 13780 51 13795 16696
mp 16689 16693 16697
mp 16680 16688 16698
= 16672 148
imp 16700 89
all 16701
imp 16702 89
imp 308 16703
imp 499 16704
= 11269 4834
imp 16706 89
all 16707
imp 16708 89
imp 108 16709
imp 945 16710
all 16711
spec 11284 5 11285
spec 16712 51 16713
spec 16705 1 16714
mp 387 16715 2127
mp 308 16716 2127
mp 16676 16699 16717
intro 16718
intro 16719
gen 16720
gen 16721
mp 817 16671 16722
intro 16723
imp 7845 89
= 112 3730
imp 16726 89
imp 7856 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
s 14823
= 7 16733
imp 16734 89
all 16735
imp 16736 89
* 1 16733
+ 16738 5
= 112 16739
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
imp 16737 16744
imp 16745 89
imp 16746 89
all 16747
imp 8940 89
all 16749
imp 16750 89
all 16751
spec 746 5 2127
spec 16752 1 16753
spec 744 112 16754
= 127 7322
imp 16756 89
imp 7901 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
spec 16760 1 2127
= 127 225
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
imp 223 16768
imp 16769 89
= 395 244
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 242 16775
imp 16776 89
= 395 519
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 518 16782
imp 16783 89
imp 16777 16784
imp 1445 16785
all 16786
all 16787
= 169 1450
imp 16789 89
all 16790
imp 16791 89
+ 1455 17
= 127 16793
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 16792 16798
imp 16799 89
imp 16800 89
imp 16788 16801
imp 16802 89
imp 16803 89
imp 16770 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
spec 7854 17 2127
= 217 9009
imp 16811 89
all 16812
imp 16813 89
+ 9014 51
= 112 16815
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 16814 16820
imp 16821 89
* 256 127
s 16823
= 403 16824
imp 16825 89
all 16826
imp 16827 89
* 1 16824
+ 16829 401
= 252 16830
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 16828 16835
imp 16836 89
imp 1208 16837
imp 510 16838
all 16839
all 16840
imp 16841 16747
imp 16842 89
imp 16843 89
imp 16822 16844
imp 16845 89
spec 16807 5 2127
mp 16822 2127 2127
= 330 2091
imp 16849 89
all 16850
imp 16851 89
* 1264 252
s 16853
= 514 16854
imp 16855 89
all 16856
imp 16857 89
* 1 16854
+ 16859 512
= 395 16860
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
imp 16858 16865
imp 16866 89
imp 9756 16867
imp 16852 16868
* 256 395
s 16870
= 1512 16871
imp 16872 89
all 16873
imp 16874 89
* 1 16871
+ 16876 1510
= 309 16877
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
imp 16875 16882
imp 16883 89
imp 1084 16884
imp 3592 16885
all 16886
spec 16887 5 2127
spec 16869 1 16888
= 4685 1649
imp 16890 89
all 16891
imp 16892 89
imp 9992 5082
imp 10251 16894
spec 5091 395 5093
spec 16895 748 16896
mp 510 16897 2127
spec 102 395 2127
mp 16893 16898 16899
mp 1653 16889 16900
mp 1208 16901 2127
intro 16902
intro 16903
gen 16904
gen 16905
mp 16841 2127 16906
mp 16746 16907 2127
intro 16908
mp 16843 16848 16909
intro 16910
mp 16846 16847 16911
intro 16912
mp 16809 16810 16913
intro 16914
mp 7856 2127 16915
* 1657 17
s 16917
= 693 16918
imp 16919 89
all 16920
imp 16921 89
* 1 16918
+ 16923 691
= 112 16924
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
imp 16922 16929
imp 16930 89
= 563 16918
imp 16932 89
all 16933
imp 16934 89
+ 16923 127
= 112 16936
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
imp 16935 16941
imp 16942 89
* 3527 112
s 16944
= 1557 16945
imp 16946 89
all 16947
imp 16948 89
* 1 16945
+ 16950 252
= 127 16951
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
imp 16949 16956
imp 16957 89
= 7 16945
imp 16959 89
all 16960
imp 16961 89
+ 16950 5
= 127 16963
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
imp 16962 16968
imp 16969 89
imp 16970 2204
imp 16958 16971
* 3596 127
s 16973
= 169 16974
imp 16975 89
all 16976
imp 16977 89
* 1 16974
+ 16979 17
= 252 16980
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
imp 16978 16985
imp 16986 89
= 7 16974
imp 16988 89
all 16989
imp 16990 89
+ 16979 5
= 252 16992
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
imp 16991 16997
imp 16998 89
imp 16999 104
imp 16987 17000
all 17001
imp 9756 104
imp 9744 17003
all 17004
all 17005
= 309 664
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
imp 662 17011
imp 17012 89
= 309 676
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
imp 675 17018
imp 17019 89
imp 17020 104
imp 17013 17021
all 17022
all 17023
all 17024
spec 689 17 2127
spec 17025 5 17026
spec 17006 420 17027
spec 17002 112 17028
spec 16972 3730 17029
mp 16943 17030 2127
= 1557 531
imp 17032 89
all 17033
imp 17034 89
= 4210 748
imp 17036 89
all 17037
imp 17038 89
* 748 112
s 17040
= 7 17041
imp 17042 89
all 17043
imp 17044 89
* 1 17041
+ 17046 5
= 127 17047
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
imp 17045 17052
imp 17053 89
= 312 16945
imp 17055 89
all 17056
imp 17057 89
+ 16950 310
= 127 17059
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 17058 17064
imp 17065 89
imp 17054 17066
imp 17039 17067
imp 1653 16838
all 17069
spec 17070 127 2127
spec 17068 1 17071
spec 92 420 2127
mp 17035 17072 17073
mp 16746 17074 2127
mp 16931 17031 17075
mp 16726 16916 17076
intro 17077
mp 16729 16763 17078
intro 17079
mp 16762 2127 17080
intro 17081
gen 17082
mp 16748 16755 17083
intro 17084
dne 17085
intro 17086
mp 771 2127 2127
intro 17088
intro 17089
mp 773 2127 17090
intro 17091
dne 17092
mp 771 17087 17093
intro 17094
mp 755 2127 2127
intro 17096
intro 17097
mp 773 2127 17098
intro 17099
dne 17100
mp 755 17095 17101
intro 17102
mp 774 2127 2127
intro 17104
intro 17105
mp 776 2127 17106
intro 17107
dne 17108
mp 774 17103 17109
intro 17110
mp 776 2127 9646
intro 17112
dne 17113
mp 232 17111 17114
intro 17115
mp 777 17116 2127
mp 16732 2127 17117
intro 17118
gen 17119
mp 779 2127 17120
intro 17121
dne 17122
mp 16725 2127 17123
intro 17124
gen 17125
mp 782 2127 17126
intro 17127
dne 17128
intro 17129
gen 17130
gen 17131
gen 17132
mp 809 16724 17133
intro 17134
imp 651 89
all 17136
+ 1032 5
= 17138 17
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 675 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
* 193 5
spec 735 17149 2127
spec 17148 17 17150
imp 683 89
all 17152
imp 17153 89
spec 17152 1 2127
= 17138 252
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 675 17160
imp 17161 89
imp 17162 683
* 958 1
+ 17164 5
= 17165 395
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 8809 17170
imp 17171 89
imp 17172 8818
all 17173
= 644 309
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 242 17179
imp 17180 89
= 309 244
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
imp 242 17186
imp 17187 89
imp 17181 17188
all 17189
all 17190
spec 740 112 2127
spec 17191 17 17192
spec 17174 5 17193
spec 17163 1 17194
mp 651 17195 2127
mp 251 17155 17196
intro 17197
mp 17154 2127 17198
intro 17199
gen 17200
mp 17137 17151 17201
intro 17202
dne 17203
gen 17204
gen 17205
gen 17206
mp 747 17135 17207
intro 17208
mp 242 2127 2127
intro 17210
intro 17211
mp 650 2127 17212
intro 17213
dne 17214
mp 242 2127 17215
mp 648 2127 2127
intro 17217
intro 17218
mp 650 2127 17219
intro 17220
dne 17221
spec 666 1 2127
= 252 1
+ 11150 17
= 17225 42
= 1032 663
spec 66 238 2127
spec 17227 1 17228
refl 644
law 17230
subst 17226 643 243 17229 17231
= 1 17225
subst 17233 644 127 2127 17231
subst 17224 644 244 17232 17234
mp 245 17223 17235
intro 17236
mp 668 2127 17237
intro 17238
gen 17239
mp 647 17222 17240
intro 17241
dne 17242
mp 248 17216 17243
intro 17244
intro 17245
gen 17246
gen 17247
gen 17248
gen 17249
mp 741 17209 17250
intro 17251
= 629 168
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 628 17257
imp 17258 89
imp 17259 89
all 17260
imp 17261 89
imp 734 17262
all 17263
= 7 168
imp 17265 89
all 17266
imp 17267 89
+ 14955 5
= 17269 0
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 17268 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
ind 734
+ 58 0
= 17281 0
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
imp 483 17286
imp 17287 89
spec 17277 0 2127
* 193 0
+ 17290 0
= 17291 0
spec 17283 0 2127
* 6 0
+ 17294 0
= 17295 1
mul0 193
law 17297
add0 17290
law 17299
subst 17296 17290 0 17298 17300
mp 17292 17293 17301
intro 17302
mp 17285 15779 17303
intro 17304
mp 17288 17289 17305
intro 17306
mp 17279 17280 17307
+ 600 5
= 17309 329
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
imp 13291 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
mp 728 2127 2127
intro 17320
intro 17321
mp 730 2127 17322
intro 17323
dne 17324
+ 14367 5
= 17326 420
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
imp 13374 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
= 6 329
imp 17337 89
= 9048 420
imp 17339 89
all 17340
imp 17341 89
+ 600 168
= 17343 329
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
imp 17342 17348
imp 17349 89
spec 17334 6 2127
imp 2312 89
= 1265 5
imp 17353 89
all 17354
imp 17355 89
imp 17352 17356
imp 5082 17357
spec 210 6 2127
spec 17358 329 17359
mp 10411 17360 2127
mp 17338 17361 2127
mp 17342 2127 17362
+ 616 6
= 17364 168
spec 17345 1 2127
+ 421 168
= 17367 1
s 629
+ 421 17
s 17370
= 17371 193
refl 17369
law 17373
subst 17372 629 17 2127 17374
addS 616 5
law 17376
subst 17368 17369 168 17375 17377
mp 17365 17366 17378
intro 17379
mp 17347 17363 17380
intro 17381
mp 17350 17351 17382
intro 17383
mp 17336 2127 17384
intro 17385
+ 600 0
= 17387 329
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
imp 11258 17392
imp 17393 89
spec 17334 0 2127
spec 483 112 2127
mp 11258 2127 17396
* 329 193
+ 17398 0
= 17399 168
spec 17389 193 2127
* 420 6
+ 17402 0
= 17403 1
+ 616 329
+ 421 420
= 17406 1
+ 64 1
+ 64 168
= 17408 17409
= 1 420
subst 15837 6 329 2127 16066
refl 329
law 17413
subst 17411 329 6 17412 17414
+ 58 6
refl 17416
law 17417
subst 17410 6 329 17415 17418
subst 17407 17364 168 17378 17419
mulS 329 1
law 17421
add0 17398
law 17423
subst 17404 17398 17405 17422 17424
subst 17404 17405 168 17420 17425
mp 17400 17401 17426
intro 17427
mp 17391 17397 17428
intro 17429
mp 17394 17395 17430
intro 17431
mp 17336 2127 17432
intro 17433
mp 17338 17386 17434
intro 17435
dne 17436
mp 17336 2127 17437
intro 17438
gen 17439
mp 727 17325 17440
intro 17441
dne 17442
intro 17443
mp 628 2127 2127
intro 17445
intro 17446
mp 730 2127 17447
intro 17448
dne 17449
mp 628 17444 17450
mp 17319 2127 17451
intro 17452
gen 17453
mp 733 2127 17454
intro 17455
dne 17456
intro 17457
gen 17458
mp 17264 17308 17459
gen 17460
mp 736 17252 17461
intro 17462
= 5 51
= 17 51
= 563 9009
imp 17466 89
all 17467
imp 17468 89
+ 9014 127
= 112 17470
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
imp 17469 17475
imp 17476 89
= 112 1
imp 9022 17478
imp 17477 17479
= 169 8971
imp 17481 89
all 17482
imp 17483 89
+ 8976 17
= 127 17485
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
imp 17484 17490
imp 17491 89
= 7 8971
imp 17493 89
all 17494
imp 17495 89
+ 8976 5
= 127 17497
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 17496 17502
imp 17503 89
imp 17504 104
imp 17492 17505
all 17506
= 395 664
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
imp 662 17512
imp 17513 89
= 395 676
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 675 17519
imp 17520 89
imp 17521 104
imp 17514 17522
all 17523
all 17524
all 17525
spec 689 5 2127
spec 17526 1 17527
spec 687 0 17528
spec 17507 17 17529
spec 17480 51 17530
mp 342 17531 2127
mp 232 17532 2127
intro 17533
mp 342 2127 2127
intro 17535
intro 17536
mp 710 2127 17537
intro 17538
dne 17539
mp 342 17534 17540
intro 17541
mp 709 2127 2127
intro 17543
intro 17544
mp 710 2127 17545
intro 17546
dne 17547
mp 709 17542 17548
intro 17549
mp 711 2127 2127
intro 17551
intro 17552
mp 713 2127 17553
intro 17554
dne 17555
mp 711 17550 17556
intro 17557
mp 713 2127 9646
intro 17559
dne 17560
mp 232 17558 17561
intro 17562
mp 714 17563 2127
mp 17465 2127 17564
intro 17565
gen 17566
mp 716 2127 17567
intro 17568
dne 17569
mp 17464 2127 17570
intro 17571
gen 17572
mp 719 2127 17573
intro 17574
dne 17575
intro 17576
gen 17577
gen 17578
mp 724 17463 17579
intro 17580
+ 1032 17
= 17582 252
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
imp 662 17587
imp 17588 89
+ 11310 112
= 17590 395
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 11131 17595
imp 17596 89
= 7 10505
imp 17598 89
all 17599
imp 17600 89
+ 11310 5
= 17602 395
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
imp 17601 17607
imp 17608 89
imp 17609 5391
imp 17597 17610
+ 11322 17
= 17612 309
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
imp 10540 17617
imp 17618 89
= 7 10536
imp 17620 89
all 17621
imp 17622 89
+ 11322 5
= 17624 309
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 17623 17629
imp 17630 89
imp 17631 104
imp 17619 17632
all 17633
= 617 400
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 615 17639
imp 17640 89
= 629 400
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
imp 628 17646
imp 17647 89
imp 17648 104
imp 17641 17649
all 17650
all 17651
spec 641 127 2127
spec 17652 237 17653
spec 17634 5 17654
spec 17611 1 17655
+ 10510 5
= 395 17657
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
imp 17601 17662
imp 17663 89
imp 17664 17609
+ 11344 5
= 17666 309
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 1075 17671
imp 17672 89
imp 1084 17673
all 17674
= 400 244
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
imp 242 17680
imp 17681 89
= 644 400
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
imp 242 17687
imp 17688 89
imp 17682 17689
all 17690
all 17691
spec 655 127 2127
spec 17692 112 17693
spec 17675 17 17694
spec 17665 5 17695
mp 671 17696 2127
mp 17589 17656 17697
spec 17665 1 17695
mp 683 17699 2127
mp 17162 17698 17700
intro 17701
intro 17702
gen 17703
gen 17704
gen 17705
gen 17706
gen 17707
mp 690 17581 17708
intro 17709
mp 250 2127 17212
intro 17711
dne 17712
mp 242 2127 17713
spec 17584 1 2127
= 17225 1
subst 17716 244 127 11074 17232
mp 645 17715 17717
intro 17718
mp 17586 2127 17719
intro 17720
gen 17721
mp 247 11064 17722
intro 17723
dne 17724
mp 648 17714 17725
intro 17726
intro 17727
gen 17728
gen 17729
gen 17730
gen 17731
mp 656 17710 17732
intro 17733
imp 602 89
all 17735
= 598 17370
= 3910 2023
= 127 112
imp 17738 17739
= 4287 13
= 252 5
imp 17741 17742
all 17743
spec 46 112 2127
spec 17744 17 17745
spec 17740 421 17746
+ 14823 127
= 17748 1
= 395 1
+ 14367 112
+ 14823 112
= 17751 17752
= 330 531
imp 17754 89
all 17755
imp 17756 89
= 563 748
imp 17758 89
all 17759
imp 17760 89
+ 532 112
= 17762 395
+ 14367 127
= 17764 395
imp 17765 204
imp 17763 17766
imp 17761 17767
= 1557 1649
imp 17769 89
all 17770
imp 17771 89
+ 1449 127
= 17773 309
* 748 1
+ 17775 252
= 17776 309
imp 17777 204
imp 17774 17778
imp 17772 17779
all 17780
= 4210 2091
imp 17782 89
all 17783
imp 17784 89
+ 3562 252
= 17786 400
* 1649 1
+ 17788 17
= 17789 400
imp 17790 204
imp 17787 17791
imp 17785 17792
all 17793
all 17794
= 563 2249
imp 17796 89
all 17797
imp 17798 89
+ 2604 112
= 17800 511
* 2091 1
+ 17802 17
= 17803 511
imp 17804 204
imp 17801 17805
imp 17799 17806
all 17807
all 17808
all 17809
= 598 1509
= 601 1509
imp 17812 204
imp 17811 17813
imp 597 17814
all 17815
all 17816
all 17817
all 17818
spec 610 252 2127
spec 17819 127 17820
spec 17810 17 17821
spec 17795 112 17822
spec 17781 1 17823
spec 17768 5 17824
mp 17757 17825 2127
mp 602 17826 2127
mp 599 17827 2127
mp 108 5395 17828
= 1557 748
imp 17830 89
all 17831
imp 17832 89
= 17748 395
= 17751 395
imp 17835 451
imp 17834 17836
imp 17833 17837
= 4210 1649
imp 17839 89
all 17840
imp 17841 89
+ 1449 252
= 17843 309
+ 17775 127
= 17845 309
imp 17846 204
imp 17844 17847
imp 17842 17848
all 17849
= 1995 2091
imp 17851 89
all 17852
imp 17853 89
+ 3562 395
= 17855 400
imp 17856 17791
imp 17854 17857
all 17858
all 17859
spec 17810 112 17821
spec 17860 17 17861
spec 17850 5 17862
spec 17838 1 17863
mp 597 17864 2127
mp 599 17865 2127
mp 602 17866 2127
mp 204 17829 17867
subst 3327 5 1 17868 3344
subst 5964 1 5 17869 6030
refl 17370
law 17871
subst 17753 5 1 17870 17872
= 1 17762
refl 601
law 17875
subst 17874 601 252 2127 17876
subst 17750 601 17370 17873 17877
subst 17749 252 17370 17878 2127
mp 17737 17747 17879
mp 7911 2127 17880
intro 17881
gen 17882
mp 17736 2127 17883
intro 17884
dne 17885
mp 37 2127 17886
intro 17887
gen 17888
mp 620 2127 17889
intro 17890
dne 17891
intro 17892
mp 633 2127 2127
intro 17894
intro 17895
mp 635 2127 17896
intro 17897
dne 17898
mp 633 17893 17899
intro 17900
mp 635 2127 17447
intro 17902
dne 17903
mp 628 17901 17904
intro 17905
mp 636 17906 2127
intro 17907
mp 621 2127 2127
intro 17909
intro 17910
mp 623 2127 17911
intro 17912
dne 17913
mp 621 17908 17914
intro 17915
mp 615 2127 2127
intro 17917
intro 17918
mp 623 2127 17919
intro 17920
dne 17921
mp 615 17916 17922
intro 17923
mp 624 17924 2127
intro 17925
intro 17926
gen 17927
gen 17928
gen 17929
gen 17930
mp 642 17734 17931
intro 17932
s 17748
+ 17934 1
= 17935 17748
imp 17936 89
all 17937
imp 17938 89
spec 181 598 2127
+ 17762 1
= 17941 17748
imp 17942 89
all 17943
imp 17944 89
= 17935 17762
imp 17946 89
all 17947
imp 17948 89
+ 17040 252
s 17950
+ 17951 1
+ 16570 127
= 17952 17953
imp 17954 89
all 17955
imp 17956 89
+ 17953 1
= 17958 5
imp 17959 89
all 17960
imp 17961 89
= 17952 5
imp 17963 89
all 17964
imp 17965 89
imp 17962 17966
imp 17957 17967
* 1649 127
+ 17969 395
s 17970
+ 17971 1
= 17972 17
imp 17973 89
all 17974
imp 17975 89
= 17972 5
imp 17977 89
all 17978
imp 17979 89
imp 108 17980
imp 17976 17981
all 17982
s 598
spec 125 17984 2127
spec 17983 601 17985
spec 17968 598 17986
+ 14823 531
+ 17988 1
= 17989 17762
imp 17990 89
all 17991
imp 17992 89
= 17935 17988
imp 17994 89
all 17995
imp 17996 89
+ 17040 748
= 17952 17998
imp 17999 89
all 18000
imp 18001 89
+ 17998 1
= 18003 5
imp 18004 89
all 18005
imp 18006 89
imp 18007 17966
imp 18002 18008
spec 17983 17406 17985
spec 18009 601 18010
+ 14823 420
+ 18012 1
= 18013 17988
imp 18014 89
all 18015
imp 18016 89
= 17935 18012
imp 18018 89
all 18019
imp 18020 89
+ 17040 531
= 17952 18022
imp 18023 89
all 18024
imp 18025 89
+ 18022 1
= 18027 5
imp 18028 89
all 18029
imp 18030 89
imp 18031 17966
imp 18026 18032
+ 421 329
spec 17983 18034 17985
spec 18033 17406 18035
= 17984 18034
= 17934 1
imp 18038 17966
spec 110 17984 2127
spec 18039 18034 18040
= 1 18012
addS 421 112
law 18043
refl 18034
law 18045
subst 18042 18034 17984 18044 18046
mp 18037 18041 18047
mp 18021 18036 18048
+ 14823 1
= 18050 14823
imp 18051 89
all 18052
imp 18053 89
+ 17040 1
= 18055 17040
imp 18056 89
all 18057
imp 18058 89
+ 17040 5
= 18027 18060
imp 18061 89
all 18062
imp 18063 89
imp 5455 18064
imp 18059 18065
+ 17969 1
= 18067 17969
imp 18068 89
all 18069
imp 18070 89
+ 17969 17
+ 18072 1
+ 17969 5
= 18073 18074
imp 18075 89
all 18076
imp 18077 89
imp 108 18078
imp 18071 18079
all 18080
+ 9508 1
= 18082 112
imp 18083 89
all 18084
imp 18085 89
+ 9508 17
+ 18087 1
= 18088 135
imp 18089 89
all 18090
imp 18091 89
imp 108 18092
imp 18086 18093
all 18094
all 18095
spec 144 421 2127
spec 18096 421 18097
spec 18081 329 18098
spec 18066 420 18099
spec 92 421 2127
mp 18054 18100 18101
mp 597 18102 2127
mp 18017 18049 18103
mp 17997 18011 18104
+ 532 1
= 18106 17762
imp 18107 89
all 18108
imp 18109 89
= 17989 532
imp 18111 89
all 18112
imp 18113 89
= 18003 16570
imp 18115 89
all 18116
imp 18117 89
= 16571 5
imp 18119 89
all 18120
imp 18121 89
imp 18122 18007
imp 18118 18123
+ 17969 1649
+ 18125 1
= 18126 17
imp 18127 89
all 18128
imp 18129 89
= 18126 5
imp 18131 89
all 18132
imp 18133 89
imp 108 18134
imp 18130 18135
all 18136
spec 125 17406 2127
spec 18137 600 18138
spec 18124 601 18139
* 531 168
+ 18141 1
= 18142 532
imp 18143 89
all 18144
imp 18145 89
= 17989 18141
imp 18147 89
all 18148
imp 18149 89
* 748 329
= 18003 18151
imp 18152 89
all 18153
imp 18154 89
+ 18151 1
= 18156 5
imp 18157 89
all 18158
imp 18159 89
imp 18160 18007
imp 18155 18161
spec 18137 17402 18138
spec 18162 600 18163
= 17406 17402
= 17988 1
imp 18166 18007
spec 110 17406 2127
spec 18167 17402 18168
= 1 18141
mulS 420 5
law 18171
refl 17402
law 18173
subst 18170 17402 17406 18172 18174
mp 18165 18169 18175
mp 18150 18164 18176
= 18156 1449
imp 18178 89
all 18179
imp 18180 89
imp 5082 18181
imp 17039 18182
= 1995 1649
imp 18184 89
all 18185
imp 18186 89
= 16580 3562
imp 18188 89
all 18189
imp 18190 89
imp 108 18191
imp 18187 18192
all 18193
= 2092 112
imp 18195 89
all 18196
imp 18197 89
* 2091 17
+ 18199 1
= 18200 148
imp 18201 89
all 18202
imp 18203 89
imp 108 18204
imp 18198 18205
all 18206
all 18207
spec 157 420 2127
spec 18208 420 18209
spec 18194 6 18210
spec 18183 1 18211
mp 17035 18212 17073
mp 186 18213 2127
mp 18146 18177 18214
mp 18114 18140 18215
= 601 601
spec 18108 17 2127
mp 18217 18218 17876
intro 18219
mp 18110 18216 18220
mp 17993 18105 18221
mp 17949 17987 18222
= 601 598
= 17762 1
imp 18225 17962
spec 110 601 2127
spec 18226 598 18227
= 1 17748
refl 598
law 18230
subst 18229 598 252 2127 18231
subst 18225 252 598 18232 2127
mp 18224 18228 18233
mp 17945 18223 18234
mp 17939 17940 18235
intro 18236
imp 204 89
spec 486 1 2127
spec 485 5 18239
mp 18238 18240 2127
mp 186 18237 18241
intro 18242
dne 18243
intro 18244
intro 18245
intro 18246
gen 18247
gen 18248
gen 18249
gen 18250
gen 18251
gen 18252
mp 611 17933 18253
intro 18254
imp 4831 1253
imp 1500 18256
spec 8274 112 8275
spec 18257 51 18258
mp 495 18259 2127
mp 503 18260 2127
mp 1791 8269 18261
intro 18262
dne 18263
intro 18264
mp 504 2127 18265
= 113 0
imp 18267 89
all 18268
imp 18269 89
imp 1117 308
imp 945 18271
spec 4910 17 4911
spec 18272 0 18273
mp 499 18274 2127
imp 17478 1117
spec 110 17 2127
spec 18276 0 18277
mp 505 18278 2127
mp 18270 18275 18279
mp 1302 8296 18280
intro 18281
dne 18282
intro 18283
mp 506 2127 18284
spec 574 1 2127
mp 456 4929 2127
intro 18287
mp 459 4945 18288
intro 18289
mp 462 18286 18290
intro 18291
intro 18292
intro 18293
mp 578 18285 18294
intro 18295
mp 581 18266 18296
intro 18297
intro 18298
intro 18299
intro 18300
intro 18301
intro 18302
gen 18303
gen 18304
gen 18305
gen 18306
mp 593 18255 18307
intro 18308
mp 186 2127 18241
intro 18310
dne 18311
intro 18312
gen 18313
gen 18314
mp 491 18309 18315
intro 18316
imp 5964 89
spec 209 5 13492
imp 912 451
spec 206 5 2127
spec 18320 1 18321
mp 200 18322 2127
mp 204 18319 18323
spec 15966 1 15967
subst 5964 1 5 2127 6030
mp 104 18325 18326
mp 108 2127 18327
intro 18328
mp 18318 18324 18329
intro 18330
gen 18331
gen 18332
mp 487 18317 18333
intro 18334
imp 97 483
spec 175 0 2127
spec 18336 1 18337
mp 97 18338 8137
gen 18339
mp 484 18335 18340
intro 18341
mp 470 2127 2127
intro 18343
intro 18344
mp 472 2127 18345
intro 18346
dne 18347
mp 467 2127 2127
intro 18349
intro 18350
mp 469 18348 18351
intro 18352
dne 18353
mp 383 18354 2127
mp 387 18355 2127
intro 18356
intro 18357
intro 18358
gen 18359
gen 18360
gen 18361
mp 479 18342 18362
intro 18363
imp 709 276
imp 18365 89
imp 18366 89
imp 232 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
= 7 9008
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
imp 308 18380
imp 18381 89
imp 18382 89
imp 18375 18383
imp 18384 89
spec 366 51 2127
spec 287 5 2127
mp 18375 2127 18387
= 1 9008
refl 218
law 18390
subst 18389 218 5 13088 18391
subst 186 5 218 18392 2127
mp 18379 10370 18393
intro 18394
mp 18382 18388 18395
intro 18396
mp 18385 18386 18397
intro 18398
intro 18399
intro 18400
mp 370 8268 18401
intro 18402
mp 373 8267 18403
intro 18404
intro 18405
gen 18406
gen 18407
mp 379 18364 18408
intro 18409
= 51 225
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
imp 223 18415
imp 18416 89
= 51 244
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
imp 242 18422
imp 18423 89
s 452
+ 18425 1
= 18426 258
imp 18427 89
all 18428
imp 18429 89
+ 263 452
= 51 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
imp 18430 18436
imp 18437 89
imp 18424 18438
imp 236 18439
all 18440
all 18441
imp 18417 89
imp 18442 18443
imp 18444 89
imp 18445 89
imp 18417 18446
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
spec 285 51 2127
s 13780
= 217 18453
imp 18454 89
all 18455
imp 18456 89
* 1 18453
+ 18458 51
= 51 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 18457 18464
imp 18465 89
* 168 51
s 18467
= 7 18468
imp 18469 89
all 18470
imp 18471 89
* 1 18468
+ 18473 5
= 51 18474
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
imp 18472 18479
imp 18480 89
+ 16425 1
* 256 51
s 18483
= 18482 18484
imp 18485 89
all 18486
imp 18487 89
* 1 18484
+ 18489 355
= 51 18490
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
imp 18488 18495
imp 18496 89
imp 18481 18497
imp 236 18498
all 18499
all 18500
imp 18466 89
imp 18501 18502
imp 18503 89
imp 18504 89
imp 18466 18505
imp 18506 89
spec 18449 51 2127
+ 216 0
= 18509 18453
spec 18455 0 2127
= 18509 1
= 1 18453
= 18453 1
= 18453 193
refl 18453
law 18516
subst 18515 13780 51 13795 18517
subst 18514 216 3757 3801 18518
subst 18513 18453 3757 18519 18517
+ 3757 0
add0 3757
law 18522
= 18509 3186
refl 18509
law 18525
subst 18524 216 3757 3801 18526
subst 18512 18521 3757 18523 18527
subst 18512 3757 18453 18520 18528
mp 18510 18511 18529
intro 18530
mp 18457 2127 18531
* 0 18453
+ 18533 51
= 51 18534
spec 18461 0 2127
= 1 18534
= 18534 1
+ 0 51
spec 3 51 2127
= 18534 14223
= 18533 1
* 0 3757
spec 49 3757 2127
= 18533 48
refl 18533
law 18546
subst 18545 18453 3757 18519 18547
subst 18542 18543 0 18544 18548
refl 18534
law 18550
subst 18541 18533 0 18549 18551
subst 18538 18539 51 18540 18552
subst 18537 18534 51 18553 18551
mp 18535 18536 18554
intro 18555
mp 18463 18532 18556
intro 18557
mp 18466 2127 18558
mp 18501 2127 10462
mp 18466 18560 18558
intro 18561
mp 18504 18559 18562
intro 18563
mp 18507 18508 18564
intro 18565
mp 18451 18452 18566
intro 18567
gen 18568
mp 288 18410 18569
intro 18570
spec 5091 1 5093
spec 13268 5 18572
spec 9331 1 9332
mp 108 18574 2127
mp 187 18575 2127
mp 186 18573 18576
mp 204 18577 2127
mp 5062 5063 18578
intro 18579
dne 18580
intro 18581
intro 18582
gen 18583
gen 18584
mp 215 18571 18585
intro 18586
spec 838 1 2127
+ 420 5
= 18589 1
= 1 133
refl 135
law 18592
subst 18591 135 17 2127 18593
subst 2212 17 135 18594 2290
= 18589 128
+ 51 2023
+ 112 193
+ 127 6
= 1 18599
= 18599 1
+ 127 2298
= 18602 1
+ 51 7586
= 18604 304
spec 3911 1 3912
refl 7568
law 18607
subst 18605 113 2023 18606 18608
+ 127 304
+ 51 128
= 18610 18611
spec 12113 51 12114
spec 18612 1 18613
subst 18603 7568 18597 18609 18614
= 18599 128
refl 18598
law 18617
subst 18616 193 304 14239 18618
subst 18601 7567 18597 18615 18619
subst 18600 18598 18597 18620 18618
+ 3904 1
+ 7565 5
= 18623 1
+ 7565 1
= 18625 18611
spec 2307 112 2308
spec 18626 1 18627
subst 18624 7568 18597 18609 18628
= 18589 13
refl 330
law 18631
subst 18630 329 3904 3931 18632
subst 18590 18622 18597 18629 18633
subst 18590 18597 18598 18621 18634
subst 18596 193 5 8187 18635
subst 18590 135 17 18595 18636
mp 1579 18588 18637
intro 18638
mp 840 2127 18639
intro 18640
gen 18641
mp 196 8180 18642
intro 18643
dne 18644
mp 1582 2127 18645
intro 18646
= 112 113
subst 18648 0 1 6672 7296
subst 17478 25 5 2127 18649
mp 37 2127 18650
intro 18651
dne 18652
mp 1582 2127 18653
intro 18654
mp 192 18647 18655
intro 18656
dne 18657
mp 1582 2127 18658
intro 18659
gen 18660
mp 107 2127 18661
intro 18662
dne 18663
intro 18664
intro 18665
gen 18666
gen 18667
mp 211 18587 18668
intro 18669
= 8 168
imp 18671 89
all 18672
imp 18673 89
imp 488 18674
all 18675
imp 206 18676
all 18677
imp 97 89
imp 18679 1306
all 18680
ind 206
mp 97 2127 8137
intro 18683
dne 18684
intro 18685
gen 18686
mp 18681 18682 18687
= 25 329
imp 18689 89
all 18690
imp 18691 89
spec 175 1 2127
spec 174 17 18693
imp 5051 562
spec 18695 1 2127
= 563 6
imp 18697 89
all 18698
imp 18699 89
imp 1117 18700
spec 175 17 2127
spec 18701 1 18702
mp 121 18703 2127
subst 1586 193 5 8187 18704
mp 1582 2127 18705
intro 18706
mp 912 18696 18707
mp 451 18694 18708
subst 8463 193 5 8187 18709
mp 18692 2127 18710
intro 18711
gen 18712
mp 196 8180 18713
intro 18714
dne 18715
mp 18674 2127 18716
intro 18717
spec 97 6 2127
subst 1263 0 1 6672 18719
mp 18674 2127 18720
intro 18721
mp 192 18718 18722
intro 18723
dne 18724
intro 18725
gen 18726
intro 18727
gen 18728
mp 18678 18688 18729
mp 207 18670 18730
intro 18731
imp 1701 89
imp 2398 89
all 18734
imp 18735 89
imp 18733 18736
imp 198 18737
all 18738
imp 297 89
= 0 193
imp 18741 89
all 18742
imp 18743 89
imp 18740 18744
ind 198
mp 297 2127 2994
intro 18747
dne 18748
intro 18749
mp 18745 18746 18750
= 193 193
spec 18734 1 2127
mp 18752 18753 2950
intro 18754
intro 18755
intro 18756
gen 18757
mp 18739 18751 18758
mp 199 18732 18759
intro 18760
mp 186 18573 2127
spec 110 1 2127
spec 109 5 18763
subst 3327 5 1 2127 3344
mp 5964 18764 18765
mp 204 18762 18766
mp 5062 5063 18767
intro 18768
intro 18769
gen 18770
gen 18771
mp 190 18761 18772
intro 18773
nz 1
law 18775
+ 5 193
= 18777 2320
+ 1 6
= 18779 3186
imp 18780 1254
= 3099 13
= 168 5
imp 18782 18783
all 18784
spec 46 193 2127
spec 18785 0 18786
spec 18781 5 18787
+ 17 6
= 18789 1
= 1 2322
refl 2320
law 18792
subst 18791 2320 5 2326 18793
subst 14203 5 2320 18794 2127
+ 17 2298
= 18796 1
spec 2348 1 2354
subst 18797 2305 14200 14210 18798
= 18789 25
refl 18777
law 18801
subst 18800 193 304 14239 18802
subst 18790 13129 14200 18799 18803
subst 18790 14200 7 14218 18804
subst 18790 7 2320 18795 18805
mp 18778 18788 18806
mp 1701 18776 18807
mp 89 2127 18808
intro 18809
gen 18810
mp 179 2127 18811
intro 18812
dne 18813
intro 18814
gen 18815
mp 182 18774 18816
intro 18817
spec 16076 1 2127
+ 329 5
= 18820 193
= 1 135
refl 25
law 18823
subst 18822 25 5 2127 18824
subst 3327 5 25 18825 3344
= 18820 1
+ 51 42
s 25
s 135
= 1 18830
= 18830 1
+ 42 51
= 3937 1
+ 1 2300
spec 13130 17 13132
+ 1 2317
= 3940 8
refl 18837
law 18839
subst 18838 2317 2300 7543 18840
+ 3896 1
= 18842 2350
spec 22 17 11679
spec 18843 51 18844
subst 18834 18837 18835 18841 18845
subst 18834 18835 18828 18836 18846
s 42
= 1 3937
+ 42 0
s 18850
= 3955 193
add0 42
law 18853
refl 18851
law 18855
subst 18852 18850 42 18854 18856
addS 42 0
law 18858
subst 18834 18851 18848 18857 18859
refl 18833
law 18861
subst 18849 18833 18848 18860 18862
= 18830 193
spec 7541 1 7542
refl 18829
law 18866
subst 18864 25 42 18865 18867
subst 18832 18848 18833 18863 18868
subst 18832 18833 18828 18847 18869
subst 18831 18829 18828 18870 18867
+ 3904 5
= 18872 1
+ 51 135
= 18874 304
refl 2302
law 18876
subst 18875 25 42 18865 18877
= 18622 7568
spec 2307 17 2308
spec 18879 1 18880
subst 18873 2302 18828 18878 18881
= 18820 13
refl 169
law 18884
subst 18883 168 2300 7556 18885
subst 18827 2301 18828 18882 18886
subst 18827 18828 18829 18871 18887
subst 18821 25 5 18826 18888
mp 170 18819 18889
intro 18890
mp 16078 2127 18891
intro 18892
gen 18893
mp 107 2127 18894
intro 18895
dne 18896
intro 18897
gen 18898
gen 18899
mp 176 18818 18900
intro 18901
spec 130 1 2127
+ 113 5
= 18904 18
= 7587 113
= 7586 112
imp 18906 18907
= 9908 8
= 9907 5
imp 18909 18910
all 18911
spec 40 113 2127
spec 18912 17 18913
spec 18908 5 18914
+ 7586 17
= 18916 1
+ 1 3896
+ 133 5
= 1 18919
= 18919 1
+ 3898 5
= 18922 1
+ 5 2023
spec 32 112 11973
+ 17 7586
= 18926 25
refl 2350
law 18928
subst 18927 113 2023 18606 18929
spec 3948 1 3949
subst 18923 2350 18924 18930 18931
subst 18923 18924 18918 18925 18932
= 18919 13
spec 3911 5 3912
refl 159
law 18936
subst 18934 135 3896 18935 18937
subst 18921 18842 18918 18933 18938
subst 18920 159 18918 18939 18937
+ 2023 5
+ 2163 17
= 18942 1
+ 1 135
+ 5 133
= 18945 8
refl 18944
law 18947
subst 18946 135 3896 18935 18948
+ 2163 1
= 18950 7571
spec 22 112 11679
spec 18951 5 18952
subst 18943 18944 18918 18949 18953
= 18916 42
refl 18904
law 18956
subst 18955 113 2023 18606 18957
subst 18917 18941 18918 18954 18958
subst 18917 18918 159 18940 18959
subst 18917 159 18 2127 18960
mp 18905 18915 18961
mp 114 18903 18962
intro 18963
mp 132 2127 18964
intro 18965
gen 18966
mp 162 2127 18967
intro 18968
dne 18969
intro 18970
gen 18971
gen 18972
gen 18973
mp 167 18902 18974
intro 18975
= 16495 146
imp 18977 89
all 18978
imp 18979 89
= 16507 1403
imp 18981 89
all 18982
imp 18983 89
+ 355 3510
+ 1403 18985
= 18986 146
spec 18982 18985 2127
+ 5069 64
+ 1942 18989
= 18990 798
= 1 11532
refl 1037
law 18993
subst 18992 1037 127 2127 18994
subst 11071 127 1037 18995 11073
* 11532 5
+ 5069 18997
+ 1942 18998
* 11532 1
= 18999 19000
= 1 7586
refl 113
law 19003
subst 19002 113 17 2127 19004
subst 2212 17 113 19005 2290
= 18999 1
+ 355 1219
+ 3730 19008
+ 64 19009
* 1037 113
* 11532 7586
= 1 19012
= 19012 1
* 2206 2023
* 2208 2163
= 19016 1
+ 64 355
+ 3730 1219
+ 19018 19019
+ 1307 5069
+ 691 5213
+ 19021 19022
= 19023 1
+ 355 19019
+ 64 19025
+ 5069 19022
+ 1307 19027
= 19028 12358
+ 5069 6179
+ 691 5074
= 19030 19031
spec 14643 3730 14644
spec 19032 1219 19033
refl 19026
law 19035
subst 19029 19025 19009 19034 19036
+ 19021 1
+ 1307 5074
= 19038 19039
spec 12468 355 12469
spec 19040 19019 19041
subst 19024 19026 19010 19037 19042
* 5 2023
* 252 2023
+ 19044 19045
* 17 2163
* 395 2163
+ 19047 19048
= 19049 1
+ 19018 19045
+ 19021 19048
= 19052 19038
= 19048 1
+ 3518 1403
+ 3747 1942
= 19056 1
+ 3730 1403
+ 691 1942
= 19059 6179
spec 12183 112 12184
refl 19058
law 19062
subst 19060 1403 1219 19061 19063
+ 1 1942
= 19056 19065
refl 19055
law 19067
subst 19066 3518 3730 12185 19068
subst 19057 19058 19019 19064 19069
* 309 8
* 309 5
+ 19072 14787
= 19071 19073
all 19074
spec 74 252 2127
spec 19075 1 19076
spec 3750 112 19077
subst 19054 19055 19019 19070 19078
refl 19051
law 19080
subst 19053 19045 19019 19079 19081
+ 1 19048
= 19049 19083
= 19047 1
+ 59 355
+ 69 5069
= 19087 14484
refl 19086
law 19089
subst 19088 59 64 13700 19090
spec 11745 1 11746
spec 72 112 19092
subst 19085 19086 19018 19091 19093
refl 19046
law 19095
subst 19084 19044 19018 19094 19096
subst 19050 19051 19020 19082 19097
* 2208 1
+ 70 3748
= 19099 19100
* 135 1
+ 882 59
= 19102 19103
all 19104
spec 80 5 2127
spec 19105 252 19106
spec 19101 2023 19107
subst 19017 19046 19020 19098 19108
subst 19017 19020 19010 19043 19109
* 2206 113
* 2208 7586
= 19112 19099
refl 19111
law 19114
subst 19113 113 2023 18606 19115
* 1 7586
= 19012 19117
spec 2362 5 2363
refl 19011
law 19120
subst 19118 1037 2206 19119 19121
subst 19014 19111 19015 19116 19122
subst 19014 19015 19010 19110 19123
subst 19013 19011 19010 19124 19121
+ 3730 355
+ 64 19126
+ 1219 19127
+ 691 5069
+ 1307 19129
+ 5213 19130
= 19131 1
+ 1219 19126
+ 64 19133
+ 5213 19129
+ 1307 19135
= 19136 12358
= 19135 1
+ 1219 355
+ 3730 19139
+ 5213 5069
+ 691 19141
= 19142 6179
+ 5213 1
+ 1 5213
= 19144 19145
spec 15 1219 2127
spec 19146 355 19147
refl 19140
law 19149
subst 19143 19139 19008 19148 19150
+ 5213 6179
+ 691 19144
= 19152 19153
+ 8779 8
+ 8779 1
+ 5 19156
= 19155 19157
all 19158
spec 34 1219 2127
spec 19159 3730 19160
spec 19154 355 19161
subst 19138 19140 19009 19151 19162
refl 19134
law 19164
subst 19137 19133 19009 19163 19165
+ 5213 12358
+ 1307 19144
= 19167 19168
spec 19159 64 19160
spec 19169 19126 19170
subst 19132 19134 19010 19166 19171
* 1037 1
+ 355 19173
+ 1219 19174
+ 5213 18998
= 19176 19144
= 18998 1
+ 64 3730
+ 355 19179
+ 1307 691
+ 5069 19181
= 19182 1
+ 355 3730
+ 64 19184
+ 5069 691
+ 1307 19186
= 19187 12358
spec 14485 3730 14486
refl 19185
law 19190
subst 19188 19184 19126 19189 19191
+ 5069 12358
= 19193 19039
spec 14643 64 14644
spec 19194 3730 19195
subst 19183 19185 19127 19192 19196
= 18998 5074
= 18997 1
* 2206 1
* 2208 5
= 19201 1
+ 59 3518
+ 69 3747
= 19204 1
+ 64 3518
+ 1307 3747
= 19207 12358
refl 19206
law 19209
subst 19208 3518 3730 12185 19210
= 19204 12189
refl 19203
law 19213
subst 19212 59 64 13700 19214
subst 19205 19206 19179 19211 19215
spec 19101 1 19107
subst 19202 19203 19179 19216 19217
= 18997 64
refl 19173
law 19220
subst 19219 1037 2206 19119 19221
subst 19199 19200 19179 19218 19222
refl 19174
law 19224
subst 19198 19173 19179 19223 19225
subst 19178 19180 19127 19197 19226
refl 19175
law 19228
subst 19177 19174 19127 19227 19229
+ 1 18998
= 18999 19231
+ 1403 19174
refl 19233
law 19234
subst 19232 1403 1219 19061 19235
subst 19007 19175 19128 19230 19236
subst 19007 19128 19010 19172 19237
subst 19007 19010 19011 19125 19238
subst 19001 113 17 19006 19239
subst 18991 1037 127 18996 19240
mp 18987 18988 19241
intro 19242
mp 18984 2127 19243
intro 19244
gen 19245
mp 116 2127 19246
intro 19247
dne 19248
mp 18980 2127 19249
intro 19250
gen 19251
mp 131 2127 19252
intro 19253
dne 19254
intro 19255
intro 19256
gen 19257
gen 19258
gen 19259
gen 19260
mp 158 18976 19261
intro 19262
+ 7509 1
= 19264 133
imp 19265 89
all 19266
imp 19267 89
+ 1406 1
= 19269 7509
imp 19270 89
all 19271
imp 19272 89
+ 7509 8
= 19274 133
spec 19271 8 2127
+ 1406 18
= 19277 2023
+ 11532 1
= 19277 19279
= 19277 1
+ 5 7562
+ 1 19282
+ 1037 113
+ 11532 7586
= 1 19285
= 19285 1
+ 2206 2023
+ 2208 2163
= 19289 1
+ 1 7562
+ 5 19291
spec 32 7562 11973
+ 252 2023
+ 5 19294
+ 395 2163
+ 17 19296
= 19297 25
= 19296 1
+ 1 7509
+ 5 1406
= 19301 8
spec 2362 112 2363
refl 19300
law 19304
subst 19302 7509 7562 19303 19305
+ 309 8
+ 5 4685
= 19307 19308
all 19309
spec 34 252 2127
spec 19310 1 19311
spec 7533 112 19312
subst 19299 19300 19291 19306 19313
refl 19295
law 19315
subst 19298 19294 19291 19314 19316
spec 2370 2023 2374
subst 19290 19295 19292 19317 19318
subst 19290 19292 19283 19293 19319
+ 2206 113
+ 2208 7586
= 19322 2368
refl 19321
law 19324
subst 19323 113 2023 18606 19325
+ 1 7586
= 19285 19327
refl 19284
law 19329
subst 19328 1037 2206 19119 19330
subst 19287 19321 19288 19326 19331
subst 19287 19288 19283 19320 19332
subst 19286 19284 19283 19333 19330
+ 7562 13
+ 1849 11688
= 19336 1
+ 1 2206
+ 112 19338
+ 5 2208
+ 127 19340
= 19341 1
+ 112 2206
+ 1 19343
+ 127 2208
+ 5 19345
= 19346 8
+ 127 25
= 19348 3947
spec 12113 5 12114
spec 19349 252 19350
refl 19344
law 19352
subst 19347 19343 19282 19351 19353
spec 7572 2206 12121
subst 19342 19344 19283 19354 19355
+ 252 13
+ 112 19357
+ 395 11688
+ 127 19359
= 19360 128
= 19359 1
+ 1 1037
+ 5 11532
= 19364 8
refl 19363
law 19366
subst 19365 1037 2206 19119 19367
spec 7533 5 19312
subst 19362 19363 19338 19368 19369
refl 19358
law 19371
subst 19361 19357 19338 19370 19372
+ 1849 1
+ 127 2361
= 19374 19375
+ 1037 1
= 19377 12110
all 19378
spec 23 112 2127
spec 19379 252 19380
spec 19376 13 19381
subst 19337 19358 19339 19373 19382
subst 19337 19339 19283 19356 19383
+ 7562 8
+ 1849 18
= 19386 19374
refl 19385
law 19388
subst 19387 8 13 11919 19389
+ 1 18
= 19277 19391
refl 19274
law 19393
subst 19392 7509 7562 19303 19394
subst 19281 19385 19335 19390 19395
subst 19281 19335 19283 19384 19396
subst 19281 19283 19284 19334 19397
subst 19280 113 17 19006 19398
subst 19278 1037 127 18996 19399
mp 19275 19276 19400
intro 19401
mp 19273 2127 19402
intro 19403
gen 19404
mp 116 2127 19405
intro 19406
dne 19407
mp 19268 2127 19408
intro 19409
gen 19410
mp 131 2127 19411
intro 19412
dne 19413
intro 19414
intro 19415
gen 19416
gen 19417
gen 19418
gen 19419
mp 145 19263 19420
intro 19421
= 7570 17
spec 15989 8 2127
+ 252 18
= 19425 1
= 19425 13
= 1 9907
subst 19428 7586 112 2127 10041
refl 112
law 19430
subst 13452 112 7586 19429 19431
+ 1 2163
+ 9907 5
= 1 19434
= 19434 1
+ 2202 5
= 19437 1
+ 5 3910
spec 32 127 11973
+ 17 1037
= 19441 25
spec 7522 1 7523
refl 7571
law 19444
subst 19442 128 3910 19443 19445
+ 2202 1
+ 17 1501
= 19447 19448
spec 2372 127 2373
spec 19449 1 19450
subst 19438 7571 19439 19446 19451
subst 19438 19439 19433 19440 19452
= 19434 13
spec 7522 5 7523
refl 7587
law 19456
subst 19454 7586 2163 19455 19457
subst 19436 18950 19433 19453 19458
subst 19435 7587 19433 19459 19457
+ 127 13
+ 252 11688
= 19462 1
+ 5 9907
= 19464 8
refl 19327
law 19466
subst 19465 7586 2163 19455 19467
spec 7534 1 7535
spec 12112 5 19469
subst 19463 19327 19433 19468 19470
= 19425 1501
refl 7570
law 19473
subst 19472 8 13 11919 19474
subst 19426 19461 19433 19471 19475
subst 19426 19433 7587 19460 19476
subst 19427 7586 112 19432 19477
subst 19426 113 17 19006 19478
mp 19423 19424 19479
intro 19480
mp 15991 2127 19481
intro 19482
gen 19483
mp 116 2127 19484
intro 19485
dne 19486
mp 11205 2127 19487
intro 19488
gen 19489
mp 116 2127 19490
intro 19491
dne 19492
intro 19493
intro 19494
gen 19495
gen 19496
gen 19497
mp 126 19422 19498
intro 19499
= 2320 1
spec 106 0 2127
= 2322 1
subst 19503 5 1 2127 2326
mp 19501 19502 19504
intro 19505
intro 19506
gen 19507
gen 19508
mp 111 19500 19509
intro 19510
= 14223 193
spec 100 51 2127
= 1 6
subst 19514 193 304 14239 2950
subst 14227 304 193 19515 14225
mp 19512 19513 19516
intro 19517
gen 19518
mp 103 19511 19519
intro 19520
spec 95 1 2127
spec 3 1 2127
mp 3 19522 19523
intro 19524
gen 19525
mp 98 19521 19526
intro 19527
= 3186 1
spec 90 0 2127
mp 19529 19530 3356
intro 19531
gen 19532
mp 93 19528 19533
intro 19534
* 69 193
* 5 193
* 17 19537
= 19536 19538
imp 84 19539
all 19540
* 59 0
* 1 0
* 5 19543
= 19542 19544
ind 84
* 69 0
= 19547 1
* 5 0
= 8152 70
= 1 19549
mul0 1
law 19552
refl 19543
law 19554
subst 19551 19543 0 19553 19555
refl 19549
law 19557
subst 19550 0 19543 19556 19558
= 1 8152
mul0 5
law 19561
subst 19560 19549 0 19562 19558
subst 2968 19549 19544 19559 19563
mul0 59
law 19565
subst 19548 0 19544 19564 19566
mp 19545 19546 19567
* 934 6
= 19569 1
+ 82 69
* 934 5
+ 19572 934
= 19573 1
+ 83 69
+ 14894 934
= 19576 1
+ 59 5
* 17 19578
+ 69 17
* 112 19580
= 19581 882
* 17 6
= 1 19583
mulS 5 1
law 19585
refl 19537
law 19587
subst 19584 19537 19578 19586 19588
refl 19579
law 19590
subst 19582 19578 19537 19589 19591
= 1 19581
+ 69 1
* 112 19594
+ 14894 882
= 19595 19596
spec 12532 59 12533
spec 19597 5 19598
subst 19593 19579 19575 19599 19591
subst 19577 19579 19538 19592 19600
= 19573 14005
refl 19571
law 19603
subst 19602 82 83 2127 19604
subst 19574 19575 19538 19601 19605
mulS 69 1
law 19607
subst 19570 19571 19538 19606 19608
intro 19609
gen 19610
mp 19541 19568 19611
gen 19612
gen 19613
mp 87 19535 19614
intro 19615
+ 112 17
* 19617 5
= 19618 1
* 1 18
* 5 19617
= 19621 1
+ 5092 64
+ 355 1307
= 19624 1
+ 70 64
+ 148 1307
= 19627 8100
spec 66 1 2127
spec 65 5 19629
refl 19626
law 19631
subst 19628 64 59 19630 19632
+ 1 1307
= 19624 19634
spec 65 17 19629
refl 19623
law 19637
subst 19635 5092 70 19636 19638
subst 19625 19626 77 19633 19639
* 5 113
+ 355 59
= 19641 19642
spec 73 17 3781
spec 19643 5 19644
subst 19622 19623 77 19640 19645
* 19617 1
* 1 19617
= 19647 19648
spec 66 18 2127
spec 19649 1 19650
subst 19619 19620 77 19646 19651
gen 19652
gen 19653
gen 19654
mp 81 19616 19655
intro 19656
* 17 18777
* 17 193
+ 69 19659
= 19658 19660
imp 72 19661
all 19662
* 5 3186
+ 59 19549
= 19664 19665
ind 72
* 17 2320
= 19668 1
= 69 1
+ 59 0
+ 69 0
= 19672 19594
refl 19671
law 19674
subst 19673 0 19549 19563 19675
= 1 19672
add0 59
law 19678
subst 19677 19671 59 19679 19675
subst 19670 19671 19665 19676 19680
= 19668 70
refl 19664
law 19683
subst 19682 3186 1 3356 19684
subst 19669 59 19665 19681 19685
mp 19666 19667 19686
* 112 18789
= 19688 1
* 17 9
s 18
* 112 19691
= 19692 1
+ 68 17
* 112 18
+ 19695 112
= 19696 1
+ 71 17
+ 934 148
+ 19699 112
= 19700 1
+ 70 17
+ 69 19702
+ 148 112
+ 934 19704
= 19705 4845
* 112 6
= 1 19707
mulS 17 1
law 19709
refl 19659
law 19711
subst 19708 19659 19702 19710 19712
refl 19703
law 19714
subst 19706 19702 19659 19713 19715
+ 19699 1
+ 934 8100
= 19717 19718
+ 3232 5
+ 19720 1
+ 3232 8
= 19721 19722
all 19723
spec 23 69 2127
spec 19724 70 19725
spec 19719 17 19726
subst 19701 19703 19660 19716 19727
= 19696 2023
refl 19694
law 19730
subst 19729 68 71 2127 19731
subst 19697 19698 19660 19728 19732
mulS 17 8
law 19734
subst 19693 19694 19660 19733 19735
= 19688 882
addS 5 1
law 19738
refl 19658
law 19740
subst 19737 18777 9 19739 19741
subst 19689 19690 19660 19736 19742
intro 19743
gen 19744
mp 19663 19687 19745
gen 19746
gen 19747
mp 75 19657 19748
intro 19749
= 19537 17149
imp 65 19751
all 19752
= 19543 48
ind 65
= 19549 1
* 0 5
= 1 19757
spec 49 1 2127
refl 48
law 19760
subst 19758 48 0 19759 19761
subst 19756 0 48 19762 19553
mp 19754 19755 19763
= 19583 1
= 19580 1
+ 64 5
* 6 17
= 1 19768
spec 62 1 2127
spec 61 5 19770
refl 17149
law 19772
subst 19769 17149 19767 19771 19773
= 19580 42
refl 19578
law 19776
subst 19775 59 64 2127 19777
subst 19766 19767 17149 19774 19778
subst 19765 19578 17149 19779 19586
intro 19780
gen 19781
mp 19753 19764 19782
gen 19783
mp 67 19750 19784
intro 19785
* 6 193
+ 19537 193
= 19787 19788
imp 61 19789
all 19790
+ 19543 0
= 17290 19792
ind 61
= 17294 1
+ 19549 0
= 1 19796
add0 19543
law 19798
refl 19792
law 19800
subst 19797 19792 19543 19799 19801
subst 2968 19543 19792 19802 19556
subst 19795 0 19792 19803 17298
mp 19793 19794 19804
* 168 6
= 19806 1
+ 14449 168
= 19808 1
+ 60 6
+ 69 5
+ 19811 168
= 19812 1
+ 60 5
s 19814
+ 19811 17
s 19816
= 19817 1
+ 19578 1
s 19819
+ 19580 5
s 19821
= 19822 1
+ 19578 193
+ 19580 6
= 19825 18779
refl 19824
law 19827
subst 19826 19578 19537 19589 19828
= 1 19825
addS 19578 1
law 19831
subst 19830 19824 19820 19832 19828
subst 19823 19824 19788 19829 19833
= 19817 193
+ 19811 1
+ 19594 5
= 19836 19837
+ 1020 1
+ 4845 5
= 19839 19840
all 19841
spec 29 59 2127
spec 19842 1 19843
spec 19838 5 19844
refl 19815
law 19846
subst 19835 19814 19819 19845 19847
subst 19818 19820 19788 19834 19848
addS 60 5
law 19850
subst 19813 19815 19788 19849 19851
= 19808 3099
subst 19853 58 60 2127 17418
subst 19809 19810 19788 19852 19854
mulS 6 1
law 19856
subst 19807 17416 19788 19855 19857
intro 19858
gen 19859
mp 19791 19805 19860
gen 19861
mp 63 19786 19862
intro 19863
* 51 193
= 19865 193
imp 56 19866
all 19867
* 51 0
= 19869 0
ind 56
mul0 51
law 19872
mp 19870 19871 19873
* 51 6
= 19875 1
+ 55 51
+ 218 51
= 19878 1
+ 55 0
s 19880
+ 218 0
s 19882
= 19883 1
subst 16265 55 1 2127 16267
= 19883 193
add0 55
law 19887
refl 19881
law 19889
subst 19886 19880 55 19888 19890
subst 19884 16258 193 19885 19891
addS 55 0
law 19893
subst 19879 19881 193 19892 19894
mulS 51 1
law 19896
subst 19876 19877 193 19895 19897
intro 19898
gen 19899
mp 19868 19874 19900
mp 57 19864 19901
intro 19902
+ 19543 1
+ 19549 5
= 19905 1
= 19905 13
refl 19904
law 19908
subst 19907 19543 0 19553 19909
subst 19906 2 1 19523 19910
mulS 1 0
law 19912
subst 5193 19904 1 19911 19913
gen 19914
mp 54 19903 19915
intro 19916
* 0 193
= 19918 0
imp 49 19919
all 19920
* 0 0
= 19922 0
ind 49
mul0 0
law 19925
mp 19923 19924 19926
* 0 6
= 19928 1
+ 48 0
+ 19757 0
= 19931 1
add0 48
law 19933
subst 19932 48 0 2127 19934
mulS 0 1
law 19936
subst 19929 19930 0 19935 19937
intro 19938
gen 19939
mp 19921 19927 19940
mp 50 19917 19941
intro 19942
= 113 25
imp 19944 7911
= 128 8
= 127 5
imp 19946 19947
all 19948
spec 40 17 2127
spec 19949 5 19950
spec 19945 1 19951
= 135 1
= 3896 1
spec 14 5 14224
subst 19954 13 8 19955 2127
subst 19953 42 8 19956 18865
mp 36 19952 19957
intro 19958
gen 19959
gen 19960
gen 19961
mp 47 19943 19962
intro 19963
+ 17 193
= 19965 18777
imp 19966 37
imp 38 19967
all 19968
= 2320 3186
imp 19970 104
ind 38
subst 19503 3186 1 3356 2127
subst 5391 2320 1 19973 18794
intro 19974
mp 19971 19972 19975
= 18829 9
inj 25 8
law 19978
+ 112 6
= 19980 1
subst 19981 18777 9 19739 2127
= 1 19980
addS 17 1
law 19984
refl 19965
law 19986
subst 19983 19965 18829 19985 19987
subst 18832 19965 9 19982 19988
mp 19977 19979 19989
mp 36 2127 19990
intro 19991
intro 19992
gen 19993
mp 19969 19976 19994
gen 19995
gen 19996
mp 41 19964 19997
intro 19998
+ 112 18
= 20000 1
+ 19617 5
= 20002 1
+ 11688 1
+ 17 112
+ 20005 1
= 20006 12385
spec 2372 17 2373
spec 20007 1 20008
= 20002 13
spec 7541 5 7542
refl 19
law 20012
subst 20010 18 11688 20011 20013
subst 20003 20004 31 20009 20014
= 1 20002
+ 19617 1
= 20017 12384
spec 7589 5 7590
spec 20018 1 20019
subst 20016 19 20 20020 20013
subst 20001 19 31 20015 20021
gen 20022
gen 20023
gen 20024
mp 35 19999 20025
intro 20026
+ 17 13
+ 135 17
= 1 20029
spec 7589 1 7590
spec 2371 5 20031
refl 26
law 20033
subst 20030 26 20028 20032 20034
= 20000 113
refl 20
law 20037
subst 20036 8 13 11919 20038
subst 20001 20028 26 20035 20039
subst 20003 20 26 20040 20020
gen 20041
gen 20042
gen 20043
mp 30 20027 20044
intro 20045
+ 18 193
+ 17 18777
= 20047 20048
imp 21 20049
all 20050
+ 8 0
+ 5 3186
= 20052 20053
ind 21
+ 18 0
= 20056 1
= 18 25
refl 8
law 20059
subst 20058 1 3186 3359 20060
add0 8
law 20062
subst 20057 8 20053 20061 20063
mp 20054 20055 20064
+ 19617 6
= 20066 1
s 19
s 20002
= 20069 1
s 20
s 20000
= 20072 1
+ 17 9
+ 112 19691
= 20075 113
= 1 18789
subst 20077 18777 9 19739 18802
refl 20074
law 20079
subst 20076 9 18777 20078 20080
= 1 20075
addS 17 8
law 20083
subst 20082 20074 20071 20084 20080
subst 20073 20074 20048 20081 20085
= 20069 193
refl 20068
law 20088
subst 20087 19 20 2127 20089
subst 20070 20071 20048 20086 20090
addS 18 1
law 20092
subst 20067 20068 20048 20091 20093
intro 20094
gen 20095
mp 20051 20065 20096
gen 20097
gen 20098
mp 24 20046 20099
intro 20100
= 18777 14195
imp 14 20102
all 20103
= 3186 2
ind 14
+ 0 5
= 1 20107
refl 2
law 20109
subst 20108 2 1 19523 20110
subst 19501 1 2 20111 3356
mp 20105 20106 20112
= 19691 1
s 13
= 1 14198
spec 11 1 2127
spec 10 5 20117
subst 20116 14195 20115 20118 14241
= 19691 193
refl 9
law 20121
subst 20120 8 13 2127 20122
subst 20114 20115 14195 20119 20123
subst 18790 9 14195 20124 19739
intro 20125
gen 20126
mp 20104 20113 20127
gen 20128
mp 16 20101 20129
intro 20130
+ 6 193
s 18777
= 20132 20133
imp 10 20134
all 20135
+ 193 0
= 20137 14228
ind 10
+ 6 0
= 20140 1
subst 2398 1 3186 3359 2950
add0 193
law 20143
subst 20141 193 14228 20142 20144
mp 20138 20139 20145
+ 168 6
= 20147 1
s 7
s 14201
= 20150 1
s 9
s 19691
= 20153 193
refl 20152
law 20155
subst 20154 9 18777 20078 20156
= 20150 193
refl 20149
law 20159
subst 20158 7 9 2127 20160
subst 20151 20152 20133 20157 20161
addS 6 1
law 20163
subst 20148 20149 20133 20162 20164
intro 20165
gen 20166
mp 20136 20146 20167
gen 20168
mp 12 20131 20169
intro 20170
+ 0 193
= 20172 193
imp 3 20173
all 20174
+ 0 0
= 20176 0
ind 3
add0 0
law 20179
mp 20177 20178 20180
+ 0 6
= 20182 1
s 2
s 20107
= 20185 193
refl 20184
law 20187
subst 20186 2 1 2127 20188
addS 0 1
law 20190
subst 20183 20184 193 20189 20191
intro 20192
gen 20193
mp 20175 20181 20194
mp 4 20171 20195"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n0 * n2) = 0) → (n3 = 0)) → (((((n0 * n2) = 0) → False) → (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((n0 * n2) = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 * n2)) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (Nat.succ (Nat.succ 0)))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = (n0 * n2)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ (n0 * n2)) + n7) = (n6 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = (Nat.succ n5))))) → False)) → False) → (((((n0 = 0) → (n4 = 0)) → ((((n0 = 0) → False) → (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n0 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (Nat.succ (Nat.succ 0)))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n0) + n7) = (n6 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n4 = (Nat.succ n5))))) → False)) → False) → (n3 = (n4 + n1))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → (((((n0 * n2) = 0) → (n3 = 0)) ∧ ((((n0 * n2) = 0) → False) → (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ ((((n0 * n2) = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 * n2))) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (Nat.succ (Nat.succ 0)))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = (n0 * n2))) ∧ (∃ n7 : Nat, (((Nat.succ (n0 * n2)) + n7) = (n6 * (Nat.succ (Nat.succ 0)))))))))))) → (n3 = (Nat.succ n5)))))) → ((((n0 = 0) → (n4 = 0)) ∧ (((n0 = 0) → False) → (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n0 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (Nat.succ (Nat.succ 0)))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n0)) ∧ (∃ n7 : Nat, (((Nat.succ n0) + n7) = (n6 * (Nat.succ (Nat.succ 0)))))))))))) → (n4 = (Nat.succ n5)))))) → (n3 = (n4 + n1))))))))))) :=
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
