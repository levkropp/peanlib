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
  peanis_table% "v n2
z
= 0 1
v n1
= 3 1
imp 2 4
bot
imp 2 6
s 1
s 8
v n0
+ 9 10
= 11 8
imp 12 6
all 13
imp 14 6
= 10 1
imp 15 16
v n3
= 18 1
imp 19 16
= 11 9
imp 21 6
all 22
imp 23 6
+ 8 10
v n4
= 25 26
imp 27 6
all 28
imp 29 6
* 8 3
s 31
= 11 32
imp 33 6
all 34
imp 35 6
* 10 32
+ 37 8
= 0 38
imp 39 6
all 40
imp 41 6
imp 42 6
imp 36 43
imp 44 6
s 0
+ 46 10
v n6
= 47 48
imp 49 6
all 50
imp 51 6
s 3
+ 53 10
* 46 18
s 55
= 54 56
imp 57 6
all 58
imp 59 6
* 10 56
+ 61 3
= 26 62
imp 63 6
all 64
imp 65 6
imp 66 6
imp 60 67
imp 68 6
* 3 9
s 70
+ 71 10
s 46
* 73 18
s 74
= 72 75
imp 76 6
all 77
imp 78 6
* 10 75
+ 80 70
= 26 81
imp 82 6
all 83
imp 84 6
imp 85 6
imp 79 86
imp 87 6
imp 69 88
imp 52 89
all 90
all 91
s 18
+ 93 10
s 26
* 95 3
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 10 97
+ 102 18
= 0 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 110 6
imp 92 111
imp 112 6
imp 113 6
imp 45 114
imp 115 6
imp 116 6
all 117
imp 118 6
imp 119 6
all 120
imp 121 6
+ 3 10
v n5
= 123 124
imp 125 6
all 126
imp 127 6
s 124
+ 129 10
= 130 70
imp 131 6
all 132
imp 133 6
imp 134 6
imp 128 135
imp 136 6
imp 137 6
imp 122 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 30 143
imp 24 144
imp 145 6
imp 20 146
imp 147 6
imp 148 6
imp 17 149
imp 150 6
s 10
= 0 152
imp 151 153
all 154
imp 7 155
imp 156 6
imp 5 157
imp 158 6
= 94 3
imp 160 6
all 161
imp 162 6
imp 122 163
imp 159 164
all 165
all 166
all 167"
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
imp 562 956
imp 1394 1597
imp 1578 1598
imp 1500 1599
all 1600
all 1601
all 1602
all 1603
all 1604
imp 1500 1589
all 1606
all 1607
all 1608
all 1609
all 1610
imp 505 89
= 330 5
imp 1613 89
all 1614
imp 1615 89
hyp
= 217 51
imp 1618 89
all 1619
imp 1620 89
imp 1621 191
imp 1507 191
= 217 216
imp 1624 89
all 1625
imp 1626 89
* 5 216
s 1628
+ 1629 1
= 1630 258
imp 1631 89
all 1632
imp 1633 89
+ 263 1628
= 127 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 251 1642
imp 399 1643
all 1644
all 1645
imp 1646 436
imp 1647 89
imp 1648 89
imp 232 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
= 1557 1628
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1556 1662
imp 1663 89
imp 1664 89
imp 1657 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 945 1670
imp 1627 1671
imp 1672 89
imp 1623 1673
imp 1674 89
imp 1675 89
imp 1622 1676
imp 1677 89
imp 1678 89
all 1679
= 330 1628
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 451 1685
imp 1686 89
imp 1687 89
imp 1657 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 387 1693
imp 1627 1694
imp 1695 89
imp 394 1696
imp 1697 89
imp 1698 89
imp 1622 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
spec 1336 216 1617
spec 1704 17 1705
= 563 17
imp 1707 89
all 1708
imp 1709 89
imp 510 1643
all 1711
all 1712
imp 1713 1363
imp 1714 89
imp 1715 89
imp 232 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1621 393
= 127 0
imp 1726 393
imp 1713 547
imp 1728 89
imp 1729 89
imp 232 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
= 8 395
imp 1739 89
all 1740
imp 1741 89
+ 748 1
= 1743 1628
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1742 1748
imp 1749 89
imp 1750 89
imp 1738 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1487 1756
imp 1627 1757
imp 1758 89
imp 1727 1759
imp 1760 89
imp 1761 89
imp 1725 1762
imp 1763 89
= 169 127
imp 1765 89
all 1766
imp 1767 89
imp 1445 1643
all 1769
all 1770
imp 1771 1541
imp 1772 89
imp 1773 89
imp 232 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
= 1557 5
imp 1783 89
all 1784
imp 1785 89
imp 1782 1786
imp 1768 1787
imp 1764 1788
imp 1627 1789
imp 1621 505
= 252 0
imp 1792 505
= 304 395
imp 1794 89
all 1795
imp 1796 89
= 8 309
imp 1798 89
all 1799
imp 1800 89
s 309
+ 1802 1
= 1803 1628
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1801 1808
imp 1809 89
imp 1810 89
imp 1782 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1797 1816
imp 1627 1817
imp 1818 89
imp 1793 1819
imp 1820 89
imp 1821 89
imp 1791 1822
imp 1823 89
= 1743 5
imp 1825 89
all 1826
imp 1827 89
imp 1657 1828
imp 1582 1829
imp 1824 1830
imp 1627 1831
all 1832
= 395 0
imp 1834 505
= 304 309
imp 1836 89
all 1837
imp 1838 89
= 8 400
imp 1840 89
all 1841
imp 1842 89
s 400
+ 1844 1
= 1845 1628
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1843 1850
imp 1851 89
imp 1852 89
imp 1782 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1839 1858
imp 1627 1859
imp 1860 89
imp 1835 1861
imp 1862 89
imp 1863 89
imp 1791 1864
imp 1865 89
= 1803 5
imp 1867 89
all 1868
imp 1869 89
imp 1657 1870
imp 1582 1871
imp 1866 1872
imp 1627 1873
all 1874
all 1875
imp 1782 1665
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 945 1881
imp 1627 1882
imp 1883 89
imp 1508 1884
imp 1885 89
imp 1886 89
imp 1791 1887
imp 1888 89
imp 1657 1586
imp 1582 1890
imp 1889 1891
imp 1627 1892
all 1893
all 1894
all 1895
spec 1610 216 1617
spec 1896 112 1897
spec 1876 1 1898
spec 1833 17 1899
spec 1790 5 1900
spec 92 216 1617
mp 1627 1901 1902
mp 1678 1903 1617
= 1 112
imp 1726 191
imp 1657 1751
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1487 1911
imp 1627 1912
imp 1913 89
imp 1906 1914
imp 1915 89
imp 1916 89
imp 1622 1917
imp 1918 89
= 112 193
imp 1919 1920
imp 1507 89
all 1921
imp 1922 1923
imp 1924 89
imp 1508 1925
mp 1924 1617 1617
intro 1927
intro 1928
mp 1926 1617 1929
intro 1930
dne 1931
mp 1922 1932 1617
spec 1921 1 1933
mp 1678 1934 1617
refl 17
law 1936
subst 1905 17 193 1935 1937
spec 92 193 1617
subst 186 193 17 1938 1939
mp 1000 1904 1940
mp 1724 1941 1617
mp 1710 1617 1942
intro 1943
gen 1944
mp 1680 1706 1945
intro 1946
dne 1947
mp 1616 1617 1948
intro 1949
subst 1905 17 0 1617 1937
= 1 5
imp 236 1643
all 1953
all 1954
imp 1955 343
imp 1956 89
imp 1957 89
imp 232 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 721
spec 723 216 1617
spec 1967 1 1968
imp 1069 1643
all 1970
all 1971
* 329 5
s 1973
= 563 1974
imp 1975 89
all 1976
imp 1977 89
* 1 1974
+ 1979 127
= 17 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1978 1985
imp 1986 89
imp 1987 89
imp 1972 1988
imp 1989 89
imp 1990 89
imp 232 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
= 17 193
imp 1678 2000
all 2001
imp 1612 2002
imp 2003 89
imp 506 2004
mp 506 1617 1617
intro 2006
intro 2007
mp 2005 1617 2008
intro 2009
dne 2010
mp 505 2011 1617
subst 1999 5 0 2012 1617
mp 1966 1969 2013
refl 1
law 2015
subst 1952 1 51 2014 2016
spec 483 0 1617
subst 308 51 1 2017 2018
subst 292 0 17 1951 2019
mp 1616 1617 2020
intro 2021
mp 1612 1950 2022
intro 2023
dne 2024
intro 2025
intro 2026
gen 2027
gen 2028
gen 2029
intro 2030
imp 562 89
spec 486 1 1617
spec 485 112 2033
= 330 112
imp 2035 89
all 2036
imp 2037 89
spec 181 17 1617
imp 121 1586
imp 840 2040
= 1557 17
imp 2042 89
all 2043
imp 2044 89
imp 108 1786
imp 2045 2046
all 2047
spec 125 168 1617
spec 2048 5 2049
spec 2041 17 2050
mp 1582 2051 1617
= 217 395
imp 2053 89
all 2054
imp 2055 89
+ 395 1
= 2057 51
imp 2058 89
all 2059
imp 2060 89
imp 2061 1507
imp 1726 1507
= 169 511
imp 2064 89
all 2065
imp 2066 89
v n11
* 5 2068
s 2069
+ 2070 1
= 2071 258
imp 2072 89
all 2073
imp 2074 89
+ 263 2069
= 127 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 251 2083
imp 2067 2084
all 2085
all 2086
* 1802 5
s 2088
= 330 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 112
= 17 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
imp 2102 89
imp 2087 2103
imp 2104 89
imp 2105 89
imp 232 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
= 1743 310
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 1742 2119
imp 2120 89
imp 2121 89
imp 2114 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 1487 2127
imp 2056 2128
imp 2129 89
imp 2063 2130
imp 2131 89
imp 2132 89
imp 2062 2133
imp 2134 89
imp 510 1525
all 2136
all 2137
imp 2138 547
imp 2139 89
imp 2140 89
imp 232 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
= 113 127
imp 2150 89
all 2151
imp 2152 89
imp 1556 2153
imp 2149 2154
imp 2135 2155
imp 2056 2156
= 217 309
imp 2158 89
all 2159
imp 2160 89
+ 309 1
= 2162 51
imp 2163 89
all 2164
imp 2165 89
imp 2166 1726
imp 1792 1726
= 169 1509
imp 2169 89
all 2170
imp 2171 89
v n12
* 5 2173
s 2174
+ 2175 1
= 2176 258
imp 2177 89
all 2178
imp 2179 89
+ 263 2174
= 127 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 251 2188
imp 2172 2189
all 2190
all 2191
* 1844 5
s 2193
= 330 2194
imp 2195 89
all 2196
imp 2197 89
* 1 2194
+ 2199 112
= 17 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2198 2205
imp 2206 89
imp 2207 89
imp 2192 2208
imp 2209 89
imp 2210 89
imp 232 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
= 1803 401
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 1801 2224
imp 2225 89
imp 2226 89
imp 2219 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 1797 2232
imp 2161 2233
imp 2234 89
imp 2168 2235
imp 2236 89
imp 2237 89
imp 2167 2238
imp 2239 89
imp 399 2084
all 2241
all 2242
imp 2243 436
imp 2244 89
imp 2245 89
imp 232 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
= 25 252
imp 2255 89
all 2256
imp 2257 89
imp 1742 2258
imp 2254 2259
imp 2240 2260
imp 2161 2261
all 2262
= 217 400
imp 2264 89
all 2265
imp 2266 89
+ 400 1
= 2268 51
imp 2269 89
all 2270
imp 2271 89
imp 2272 505
v n13
* 5 2274
s 2275
+ 2276 1
= 2277 258
imp 2278 89
all 2279
imp 2280 89
+ 263 2275
= 127 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 251 2289
imp 1445 2290
all 2291
all 2292
imp 2293 1541
imp 2294 89
imp 2295 89
imp 232 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
= 1845 512
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 1843 2309
imp 2310 89
imp 2311 89
imp 2304 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 1839 2317
imp 2267 2318
imp 2319 89
imp 1835 2320
imp 2321 89
imp 2322 89
imp 2273 2323
imp 2324 89
imp 399 2189
all 2326
all 2327
imp 2328 436
imp 2329 89
imp 2330 89
imp 232 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 1801 956
imp 2339 2340
imp 2325 2341
imp 2267 2342
all 2343
all 2344
= 217 511
imp 2346 89
all 2347
imp 2348 89
+ 511 1
= 2350 51
imp 2351 89
all 2352
imp 2353 89
imp 2354 505
v n14
* 5 2356
s 2357
+ 2358 1
= 2359 258
imp 2360 89
all 2361
imp 2362 89
+ 263 2357
= 127 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 251 2371
imp 1445 2372
all 2373
all 2374
imp 2375 1541
imp 2376 89
imp 2377 89
imp 232 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
= 1557 1510
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 1556 2391
imp 2392 89
imp 2393 89
imp 2386 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 945 2399
imp 2349 2400
imp 2401 89
imp 1508 2402
imp 2403 89
imp 2404 89
imp 2355 2405
imp 2406 89
imp 399 2290
all 2408
all 2409
imp 2410 436
imp 2411 89
imp 2412 89
imp 232 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 1597
imp 2407 2422
imp 2349 2423
all 2424
all 2425
all 2426
spec 1604 127 1617
spec 2427 112 2428
spec 2345 17 2429
spec 2263 5 2430
spec 2157 1 2431
mp 1500 2432 1617
mp 1578 2433 1617
mp 1394 2434 1617
mp 562 2435 1617
mp 956 2052 2436
mp 2038 2039 2437
intro 2438
mp 2032 2034 2439
intro 2440
intro 2441
intro 2442
intro 2443
gen 2444
gen 2445
gen 2446
gen 2447
gen 2448
mp 1611 2031 2449
intro 2450
imp 1582 89
imp 1586 89
imp 2453 562
spec 490 17 1617
spec 2454 5 2455
= 563 127
imp 2457 89
all 2458
imp 2459 89
spec 181 112 1617
= 1743 17
imp 2462 89
all 2463
imp 2464 89
imp 108 1828
imp 2465 2466
all 2467
spec 125 329 1617
spec 2468 1 2469
spec 2047 112 2470
imp 2149 1786
imp 840 2472
imp 2135 2473
imp 1487 2474
imp 2056 2475
imp 2254 1828
imp 2045 2477
imp 2240 2478
imp 1797 2479
imp 2161 2480
all 2481
imp 2339 1870
imp 1582 2483
imp 2325 2484
imp 1839 2485
imp 2267 2486
all 2487
all 2488
imp 2421 1586
imp 1582 2490
imp 2407 2491
imp 945 2492
imp 2349 2493
all 2494
all 2495
all 2496
spec 1595 127 1617
spec 2497 112 2498
spec 2489 17 2499
spec 2482 5 2500
spec 2476 1 2501
mp 1500 2502 1617
imp 108 308
imp 387 2504
all 2505
spec 125 51 1617
spec 2506 1 2507
spec 2505 112 2508
imp 2149 308
imp 2254 308
all 2511
spec 835 127 1617
= 304 216
imp 2514 89
all 2515
imp 2516 89
imp 1253 308
imp 2517 2518
spec 2506 216 2507
spec 2519 127 2520
spec 102 51 1617
mp 2517 2521 2522
mp 1500 2523 1617
mp 1487 2513 2524
spec 2512 5 2525
spec 2510 1 2526
mp 1394 2527 1617
mp 308 2509 2528
mp 562 2529 1617
mp 945 2503 2530
mp 1578 2531 1617
mp 1582 2532 1617
mp 1394 2533 1617
mp 1586 2471 2534
mp 562 2535 1617
mp 2460 2461 2536
intro 2537
mp 2452 2456 2538
intro 2539
intro 2540
intro 2541
intro 2542
gen 2543
gen 2544
gen 2545
gen 2546
gen 2547
mp 1605 2451 2548
intro 2549
imp 2061 191
imp 2254 2122
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 1487 2556
imp 2056 2557
imp 2558 89
imp 1906 2559
imp 2560 89
imp 2561 89
imp 2551 2562
imp 2563 89
imp 2564 2556
imp 1487 2565
imp 2056 2566
imp 2166 191
= 330 401
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 451 2573
imp 2574 89
imp 2575 89
imp 2339 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 387 2581
imp 2161 2582
imp 2583 89
imp 394 2584
imp 2585 89
imp 2586 89
imp 2568 2587
imp 2588 89
imp 2589 2581
imp 387 2590
imp 2161 2591
all 2592
spec 478 127 1617
spec 2593 112 2594
spec 2567 17 2595
mp 1500 2596 1617
mp 945 2597 1617
mp 1578 2598 1617
+ 691 1
= 2600 17
imp 2601 89
all 2602
imp 2603 89
* 17 309
= 1743 2605
imp 2606 89
all 2607
imp 2608 89
+ 2605 1
= 2610 5
imp 2611 89
all 2612
imp 2613 89
imp 2614 1828
imp 2609 2615
= 1803 17
imp 2617 89
all 2618
imp 2619 89
imp 108 1870
imp 2620 2621
all 2622
* 1 252
spec 125 420 1617
spec 2623 2624 2625
spec 2616 5 2626
mp 1561 2627 1617
imp 2138 1363
imp 2629 89
imp 2630 89
imp 232 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
= 169 1844
imp 2640 89
all 2641
imp 2642 89
imp 2643 1525
all 2644
all 2645
* 112 400
s 2647
+ 2648 1
s 748
* 2650 5
s 2651
= 2649 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 2647
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 89
imp 2646 2666
imp 2667 89
imp 2668 89
imp 232 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
= 1557 127
imp 2678 89
all 2679
imp 2680 89
s 511
= 169 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 2084
all 2687
all 2688
* 127 511
s 2690
+ 2691 1
s 1802
* 2693 5
s 2694
= 2692 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 2690
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
imp 2708 89
imp 2689 2709
imp 2710 89
imp 2711 89
imp 232 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 1445 2084
all 2721
all 2722
imp 2723 1541
imp 2724 89
imp 2725 89
imp 232 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 2614
imp 2720 2735
imp 2681 2736
imp 1839 2737
= 304 400
imp 2739 89
all 2740
imp 2741 89
= 1743 252
imp 2743 89
all 2744
imp 2745 89
s 1509
= 169 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 2189
all 2752
all 2753
s 1844
* 2755 5
s 2756
= 563 2757
imp 2758 89
all 2759
imp 2760 89
* 1 2757
+ 2762 127
= 17 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2761 2768
imp 2769 89
imp 2770 89
imp 2754 2771
imp 2772 89
imp 2773 89
imp 232 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2067 2189
all 2783
all 2784
imp 2785 2103
imp 2786 89
imp 2787 89
imp 232 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 108
imp 2782 2797
imp 2746 2798
imp 2742 2799
all 2800
= 304 511
imp 2802 89
all 2803
imp 2804 89
= 1803 112
imp 2806 89
all 2807
imp 2808 89
s 2068
= 169 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 2290
all 2815
all 2816
s 2682
* 2818 5
s 2819
= 563 2820
imp 2821 89
all 2822
imp 2823 89
* 1 2820
+ 2825 127
= 17 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2824 2831
imp 2832 89
imp 2833 89
imp 2817 2834
imp 2835 89
imp 2836 89
imp 232 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 510 2290
all 2846
all 2847
imp 2848 547
imp 2849 89
imp 2850 89
imp 232 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 108
imp 2845 2860
imp 2809 2861
imp 2805 2862
all 2863
all 2864
= 304 1509
imp 2866 89
all 2867
imp 2868 89
imp 2375 1464
imp 2870 89
imp 2871 89
imp 232 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 510 2372
all 2881
all 2882
imp 2883 547
imp 2884 89
imp 2885 89
imp 232 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 108
imp 2880 2895
imp 132 2896
imp 2869 2897
all 2898
all 2899
all 2900
spec 1495 252 1617
spec 2901 329 2902
spec 2865 17 2903
spec 2801 2624 2904
spec 2738 5 2905
spec 2519 252 2520
mp 2517 2907 2522
mp 2056 2908 1617
mp 1797 2906 2909
mp 840 2910 1617
* 112 511
s 2912
+ 2913 1
= 2914 2695
imp 2915 89
all 2916
imp 2917 89
+ 2700 2912
= 17 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2918 2924
imp 2925 89
imp 2926 89
imp 2689 2927
imp 2928 89
imp 2929 89
imp 232 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2114 2938
imp 752 2189
all 2940
all 2941
* 112 1509
s 2943
+ 2944 1
= 2945 758
imp 2946 89
all 2947
imp 2948 89
+ 763 2943
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 2942 2958
imp 2959 89
imp 2960 89
imp 232 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2339 2969
all 2970
spec 1248 252 1617
spec 2971 112 2972
spec 2939 1 2973
mp 1552 2974 1617
mp 2677 2911 2975
mp 2639 2976 1617
mp 2604 2628 2977
intro 2978
mp 1561 1617 1617
intro 2980
intro 2981
mp 1563 1617 2982
intro 2983
dne 2984
mp 1561 2979 2985
intro 2986
mp 1556 1617 1617
intro 2988
intro 2989
mp 1563 1617 2990
intro 2991
dne 2992
mp 1556 2987 2993
intro 2994
mp 1564 1617 1617
intro 2996
intro 2997
mp 1566 1617 2998
intro 2999
dne 3000
mp 1564 2995 3001
intro 3002
mp 1552 1617 1617
intro 3004
intro 3005
mp 1566 1617 3006
intro 3007
dne 3008
mp 1552 3003 3009
intro 3010
mp 1567 3011 1617
mp 2045 1617 3012
intro 3013
gen 3014
mp 1569 2599 3015
intro 3016
dne 3017
intro 3018
intro 3019
intro 3020
intro 3021
intro 3022
gen 3023
gen 3024
gen 3025
gen 3026
gen 3027
mp 1596 2550 3028
intro 3029
= 882 5
imp 3031 89
all 3032
imp 3033 89
imp 192 121
imp 3034 3035
spec 1344 5 1617
spec 3036 1 3037
= 1501 127
imp 3039 89
all 3040
imp 3041 89
imp 2067 1525
all 3043
all 3044
= 1557 2089
imp 3046 89
all 3047
imp 3048 89
+ 2094 252
= 17 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3049 3055
imp 3056 89
imp 3057 89
imp 3045 3058
imp 3059 89
imp 3060 89
imp 232 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 1552 3034
imp 3069 3070
imp 3042 3071
= 2057 252
imp 3073 89
all 3074
imp 3075 89
imp 2172 2084
all 3077
all 3078
= 563 2194
imp 3080 89
all 3081
imp 3082 89
+ 2199 127
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 3079 3092
imp 3093 89
imp 3094 89
imp 232 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 2114 1341
imp 3103 3104
imp 3076 3105
all 3106
= 2162 112
imp 3108 89
all 3109
imp 3110 89
= 169 2068
imp 3112 89
all 3113
imp 3114 89
imp 3115 2189
all 3116
all 3117
* 2682 5
s 3119
= 563 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 127
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
imp 3133 89
imp 3118 3134
imp 3135 89
imp 3136 89
imp 232 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 510 2189
all 3146
all 3147
imp 3148 547
imp 3149 89
imp 3150 89
imp 232 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 1341
imp 3145 3160
imp 3111 3161
all 3162
all 3163
imp 2293 1464
imp 3165 89
imp 3166 89
imp 232 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 2859 1341
imp 3175 3176
imp 132 3177
all 3178
all 3179
all 3180
spec 1482 127 1617
spec 3181 112 3182
spec 3164 17 3183
spec 3107 5 3184
spec 3072 1 3185
mp 132 3186 1617
mp 1475 3187 1617
mp 558 3188 1617
mp 1341 3038 3189
= 0 1
imp 3191 89
imp 308 3192
spec 189 0 1617
spec 3193 1 3194
imp 1552 308
mp 1487 2513 1617
spec 2512 17 3197
spec 3196 1 3198
mp 558 3199 1617
mp 308 3195 3200
subst 1952 1 0 1617 2016
mp 3191 3201 3202
intro 3203
mp 192 3190 3204
intro 3205
intro 3206
intro 3207
intro 3208
gen 3209
gen 3210
gen 3211
gen 3212
gen 3213
mp 1496 3030 3214
intro 3215
imp 2254 89
all 3217
imp 2339 89
all 3219
imp 3220 89
spec 1349 252 1617
spec 3221 1 3222
* 127 1
= 3224 112
imp 3225 89
all 3226
imp 3227 89
* 252 1
= 3229 5
imp 3230 89
all 3231
imp 3232 89
imp 2087 3058
imp 3234 89
imp 3235 89
imp 232 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
* 395 112
s 3245
+ 3246 1
= 3247 2089
imp 3248 89
all 3249
imp 3250 89
+ 2094 3245
= 17 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3251 3257
imp 3258 89
imp 3259 89
imp 2087 3260
imp 3261 89
imp 3262 89
imp 232 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
* 309 127
s 3272
+ 3273 1
= 3274 2194
imp 3275 89
all 3276
imp 3277 89
+ 2199 3272
= 17 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3278 3284
imp 3285 89
imp 3286 89
imp 2192 3287
imp 3288 89
imp 3289 89
imp 232 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
* 127 5
= 3299 1
imp 2219 3300
imp 3298 3301
imp 3115 2290
all 3303
all 3304
imp 3305 3134
imp 3306 89
imp 3307 89
imp 232 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
= 330 3120
imp 3317 89
all 3318
imp 3319 89
+ 3125 112
= 17 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3320 3326
imp 3327 89
imp 3328 89
imp 3305 3329
imp 3330 89
imp 3331 89
imp 232 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 104
imp 3316 3341
all 3342
imp 2883 1363
imp 3344 89
imp 3345 89
imp 232 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 2894 104
imp 3354 3355
all 3356
all 3357
spec 1379 395 1617
spec 3358 127 3359
spec 3343 882 3360
spec 3302 17 3361
imp 1069 2189
all 3363
all 3364
= 3274 1974
imp 3366 89
all 3367
imp 3368 89
+ 1979 3272
= 17 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 3377 89
imp 3365 3378
imp 3379 89
imp 3380 89
imp 232 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
+ 2068 309
= 169 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 2189
all 3395
all 3396
* 309 112
s 3398
+ 3399 1
+ 511 252
s 3401
* 3402 5
s 3403
= 3400 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 3398
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
imp 3417 89
imp 3397 3418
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
imp 3159 3429
+ 2173 395
= 169 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 2290
all 3436
all 3437
* 400 112
s 3439
+ 3440 1
+ 1509 127
s 3442
* 3443 5
s 3444
= 3441 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 3439
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
imp 3458 89
imp 3438 3459
imp 3460 89
imp 3461 89
imp 232 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 2421 3470
all 3471
= 1743 2194
imp 3473 89
all 3474
imp 3475 89
+ 2199 395
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
imp 3484 89
imp 3079 3485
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
imp 3118 3329
imp 3497 89
imp 3498 89
imp 232 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 399 2372
all 3508
all 3509
imp 3510 436
imp 3511 89
imp 3512 89
imp 232 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
+ 2274 395
= 169 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 2372
all 3527
all 3528
+ 2068 127
s 3530
* 3531 5
s 3532
= 1405 3533
imp 3534 89
all 3535
imp 3536 89
* 1 3533
+ 3538 1403
= 17 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3537 3544
imp 3545 89
imp 3546 89
imp 3529 3547
imp 3548 89
imp 3549 89
imp 232 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3521 3558
all 3559
all 3560
imp 3507 3561
v n15
* 5 3563
s 3564
+ 3565 1
= 3566 258
imp 3567 89
all 3568
imp 3569 89
+ 263 3564
= 127 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3570 3576
imp 3577 89
imp 251 3578
imp 399 3579
all 3580
all 3581
imp 3582 436
imp 3583 89
imp 3584 89
imp 232 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 1399 3579
all 3594
all 3595
imp 3596 1423
imp 3597 89
imp 3598 89
imp 232 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3593 3607
all 3608
all 3609
imp 2421 3610
all 3611
spec 1440 395 1617
spec 3612 252 3613
spec 3562 112 3614
mp 3496 3615 1617
spec 3472 5 3616
spec 3430 1 3617
mp 2254 3618 1617
subst 3389 1037 127 1617 3619
mp 3271 3362 3620
mp 3244 3621 1617
= 882 882
= 3224 3299
imp 3624 89
spec 3625 1 1617
refl 882
law 3627
mp 3623 3626 3628
intro 3629
subst 3233 882 17 3622 3630
mp 3228 1617 3631
intro 3632
gen 3633
mp 3218 3223 3634
intro 3635
dne 3636
mp 886 1617 3637
intro 3638
gen 3639
mp 131 1617 3640
intro 3641
dne 3642
intro 3643
intro 3644
intro 3645
gen 3646
gen 3647
gen 3648
gen 3649
gen 3650
mp 1483 3216 3651
intro 3652
imp 752 527
all 3654
all 3655
imp 3656 772
imp 3657 89
imp 3658 89
imp 232 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
+ 400 748
= 169 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 527
all 3673
all 3674
+ 395 420
s 3676
* 3677 5
s 3678
= 1405 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 1403
= 17 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
imp 3692 89
imp 3675 3693
imp 3694 89
imp 3695 89
imp 232 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3667 3704
all 3705
imp 1436 3706
all 3707
imp 236 416
all 3709
all 3710
imp 3711 343
imp 3712 89
imp 3713 89
imp 232 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
+ 309 0
= 169 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 416
all 3728
all 3729
* 127 112
s 3731
+ 3732 1
+ 252 0
s 3734
* 3735 5
s 3736
= 3733 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 3731
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3750 89
imp 3730 3751
imp 3752 89
imp 3753 89
imp 232 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3722 3762
all 3763
ind 1436
+ 400 0
= 169 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 527
all 3771
all 3772
+ 395 0
s 3774
* 3775 5
s 3776
= 330 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 112
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
imp 3790 89
imp 3773 3791
imp 3792 89
imp 3793 89
imp 232 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
= 1 69
= 70 17
imp 236 527
all 3805
all 3806
imp 3807 343
imp 3808 89
imp 3809 89
imp 232 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 721
spec 723 112 1617
spec 3819 1 3820
mp 3722 3821 1617
subst 1952 1 51 3822 2016
spec 53 5 1617
subst 3804 51 1 3823 3824
refl 59
law 3826
subst 3803 59 5 3825 3827
imp 1069 527
all 3829
all 3830
= 1557 1974
imp 3832 89
all 3833
imp 3834 89
+ 1979 252
= 17 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
imp 3843 89
imp 3831 3844
imp 3845 89
imp 3846 89
imp 232 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
+ 17 0
+ 112 0
= 1 3857
add0 17
law 3859
refl 3856
law 3861
subst 3858 3856 17 3860 3862
subst 3855 17 3856 3863 1617
subst 3802 5 59 3828 3864
intro 3865
gen 3866
mp 3764 3765 3867
= 5 2624
imp 3869 89
imp 2149 3870
imp 3871 89
imp 3872 89
all 3873
= 169 1802
imp 3875 89
all 3876
imp 3877 89
imp 3878 1525
all 3879
all 3880
s 531
* 3882 5
s 3883
= 330 3884
imp 3885 89
all 3886
imp 3887 89
* 1 3884
+ 3889 112
= 17 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3888 3895
imp 3896 89
imp 3897 89
imp 3881 3898
imp 3899 89
imp 3900 89
imp 232 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
* 1 395
= 5 3910
imp 3911 89
imp 2734 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3909 3917
imp 752 2084
all 3919
all 3920
imp 3921 772
imp 3922 89
imp 3923 89
imp 232 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
* 1 309
= 5 3933
imp 3934 89
imp 3159 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3932 3940
all 3941
spec 808 127 1617
spec 3942 5 3943
spec 3918 1 3944
mp 3667 3945 1617
+ 511 1802
= 169 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 1525
all 3952
all 3953
* 395 127
s 3955
+ 3956 1
+ 309 531
s 3958
* 3959 5
s 3960
= 3957 3961
imp 3962 89
all 3963
imp 3964 89
* 1 3961
+ 3966 3955
= 17 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3965 3972
imp 3973 89
imp 3974 89
imp 3954 3975
imp 3976 89
imp 3977 89
imp 232 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
+ 1509 1844
= 169 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 2084
all 3992
all 3993
s 3668
* 3995 5
s 3996
= 330 3997
imp 3998 89
all 3999
imp 4000 89
* 1 3997
+ 4002 112
= 17 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4001 4008
imp 4009 89
imp 4010 89
imp 3994 4011
imp 4012 89
imp 4013 89
imp 232 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
* 882 252
* 3299 395
= 4024 1
* 112 2624
* 127 691
= 4027 3224
= 1 17
refl 5
law 4030
subst 4029 5 2624 1617 4031
refl 4026
law 4033
subst 4028 2624 5 4032 4034
* 1 1219
= 1 4027
= 4027 1
* 798 252
* 452 1
* 5 3224
= 4040 4041
spec 86 1 1617
spec 85 112 4043
spec 4042 252 4044
= 4024 3910
* 1 127
= 3224 4047
spec 66 112 1617
spec 4048 1 4049
refl 4023
law 4051
subst 4046 882 798 4050 4052
= 1 4024
* 3299 1
* 127 59
= 4055 4056
* 252 5
* 4058 1
* 252 59
= 4059 4060
all 4061
spec 86 112 1617
spec 4062 1 4063
spec 4057 252 4064
subst 4054 4023 4026 4065 4052
subst 4038 4023 4039 4053 4066
subst 4038 4039 4036 4045 4067
subst 4037 4026 4036 4068 4034
subst 4025 4039 4036 4045 4053
subst 4025 4036 4026 4069 4070
subst 4025 4026 148 4035 4071
imp 1069 2084
all 4073
all 4074
* 3272 511
s 4076
+ 4077 1
= 4078 1974
imp 4079 89
all 4080
imp 4081 89
+ 1979 4076
= 17 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 4090 89
imp 4075 4091
imp 4092 89
imp 4093 89
imp 232 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
s 133
+ 127 168
+ 252 112
s 4105
= 4106 1
+ 17 127
+ 51 4108
+ 252 329
= 1 4110
= 4110 1
+ 51 17
+ 127 4113
+ 51 112
+ 252 4115
= 4116 1
+ 51 133
+ 51 4105
= 4119 304
+ 1 252
= 1501 4121
spec 15 127 1617
spec 4122 17 4123
refl 4118
law 4125
subst 4120 133 4108 4124 4126
+ 252 304
+ 51 1501
= 4128 4129
+ 395 8
+ 5 2057
= 4131 4132
all 4133
spec 34 127 1617
spec 4134 51 4135
spec 4130 17 4136
subst 4117 4118 4109 4127 4137
= 4110 1501
= 329 1
+ 17 51
+ 1 112
= 113 4142
spec 15 17 1617
spec 4143 51 4144
+ 112 51
= 1 4146
= 4146 1
s 3856
s 3857
= 4150 193
refl 4149
law 4152
subst 4151 3856 17 3860 4153
addS 17 0
law 4155
subst 4148 4149 168 4154 4156
refl 4141
law 4158
subst 4147 4141 168 4157 4159
subst 4140 4141 4113 4145 4160
refl 4104
law 4162
subst 4139 168 4113 4161 4163
subst 4112 4114 4109 4138 4164
subst 4111 4104 4109 4165 4163
+ 4108 51
+ 112 252
+ 4168 51
= 4169 1
+ 51 127
+ 17 4171
+ 112 304
+ 51 113
= 4173 4174
+ 127 8
+ 5 128
= 4176 4177
all 4178
spec 34 17 1617
spec 4179 51 4180
spec 4175 127 4181
+ 127 51
+ 17 4183
+ 252 51
+ 112 4185
= 4186 113
spec 4122 51 4123
refl 4184
law 4189
subst 4187 4183 4171 4188 4190
+ 4168 1
+ 112 1501
= 4192 4193
+ 127 5
+ 4195 1
= 4196 4176
all 4197
spec 23 17 1617
spec 4198 127 4199
spec 4194 51 4200
subst 4170 4184 4172 4191 4201
subst 4170 4172 4109 4182 4202
s 4108
= 1 4169
+ 4108 0
s 4206
+ 4168 0
s 4208
= 4209 193
add0 4108
law 4211
refl 4207
law 4213
subst 4210 4206 4108 4212 4214
addS 4108 0
law 4216
subst 4170 4207 4204 4215 4217
refl 4167
law 4219
subst 4205 4167 4204 4218 4220
= 4106 193
refl 4103
law 4223
subst 4222 133 4108 4124 4224
subst 4107 4204 4167 4221 4225
subst 4107 4167 4109 4203 4226
subst 4107 4109 4104 4166 4227
+ 511 309
= 169 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 1525
all 4234
all 4235
+ 309 252
s 4237
* 4238 5
s 4239
= 3247 4240
imp 4241 89
all 4242
imp 4243 89
* 1 4240
+ 4245 3245
= 17 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4244 4251
imp 4252 89
imp 4253 89
imp 4236 4254
imp 4255 89
imp 4256 89
imp 232 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
+ 1509 400
= 169 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 2084
all 4271
all 4272
s 1395
* 4274 5
s 4275
= 330 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 112
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
imp 4289 89
imp 4273 4290
imp 4291 89
imp 4292 89
imp 232 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
s 4266
= 169 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 2084
all 4307
all 4308
s 4274
* 4310 5
s 4311
= 2914 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 2912
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
imp 4325 89
imp 4309 4326
imp 4327 89
imp 4328 89
imp 232 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4301 4337
spec 2971 133 2972
spec 4338 882 4339
= 3400 4276
imp 4341 89
all 4342
imp 4343 89
+ 4281 3398
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 89
imp 4273 4353
imp 4354 89
imp 4355 89
imp 232 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 2734 4364
spec 4365 1 1617
mp 2149 4366 1617
mp 4265 4340 4367
subst 4102 4103 4104 4228 4368
subst 4022 4023 148 4072 4369
intro 4370
mp 3869 1617 1617
intro 4372
intro 4373
mp 3871 1617 4374
intro 4375
dne 4376
mp 3869 4371 4377
intro 4378
mp 2149 1617 1617
intro 4380
intro 4381
mp 3871 1617 4382
intro 4383
dne 4384
mp 2149 4379 4385
intro 4386
mp 3872 4387 1617
mp 3986 1617 4388
intro 4389
gen 4390
mp 3874 3946 4391
intro 4392
dne 4393
intro 4394
gen 4395
intro 4396
gen 4397
mp 3708 3868 4398
intro 4399
gen 4400
gen 4401
gen 4402
mp 1441 3653 4403
intro 4404
imp 3878 416
all 4406
all 4407
= 563 3884
imp 4409 89
all 4410
imp 4411 89
+ 3889 127
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
imp 4408 4421
imp 4422 89
imp 4423 89
imp 232 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4408 3898
imp 4433 89
imp 4434 89
imp 232 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 104
imp 4432 4444
all 4445
all 4446
imp 1378 4447
all 4448
= 563 219
imp 4450 89
all 4451
imp 4452 89
+ 224 127
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4453 4459
imp 4460 89
imp 4461 89
imp 328 4462
imp 4463 89
imp 4464 89
imp 232 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 354 104
imp 4473 4474
all 4475
all 4476
ind 1378
= 17 1
imp 3722 721
spec 723 17 1617
spec 4480 1 4481
mp 354 4482 1617
subst 1952 1 51 4483 2016
spec 4480 5 4481
mp 4473 4485 1617
subst 4479 51 1 4484 4486
intro 4487
intro 4488
gen 4489
gen 4490
mp 4477 4478 4491
imp 1448 1541
imp 4493 89
imp 4494 89
imp 232 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
= 17 4047
imp 4504 89
imp 4503 4505
imp 4506 89
imp 4507 89
all 4508
imp 2643 527
all 4510
all 4511
= 330 2652
imp 4513 89
all 4514
imp 4515 89
+ 2657 112
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
imp 4524 89
imp 4512 4525
imp 4526 89
imp 4527 89
imp 232 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 3045 2103
imp 4537 89
imp 4538 89
imp 232 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 3870
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4536 4552
imp 752 1525
all 4554
all 4555
imp 4556 772
imp 4557 89
imp 4558 89
imp 232 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 510 2084
all 4568
all 4569
imp 4570 547
imp 4571 89
imp 4572 89
imp 232 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 3912
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4567 4586
all 4587
spec 808 112 1617
spec 4588 17 4589
spec 4553 5 4590
mp 4432 4591 1617
= 17 2624
imp 4593 89
imp 4547 4594
imp 4595 89
imp 4596 89
all 4597
= 563 2652
imp 4599 89
all 4600
imp 4601 89
+ 2657 127
= 17 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
imp 4610 89
imp 4512 4611
imp 4612 89
imp 4613 89
imp 232 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 2686 1525
all 4623
all 4624
= 330 2695
imp 4626 89
all 4627
imp 4628 89
+ 2700 112
= 17 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 4629 4635
imp 4636 89
imp 4637 89
imp 4625 4638
imp 4639 89
imp 4640 89
imp 232 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 3079 2208
imp 4650 89
imp 4651 89
imp 232 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 3912
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4649 4665
spec 3942 112 3943
spec 4666 5 4667
mp 4622 4668 1617
= 112 17
= 127 1
* 17 395
= 4672 1
mp 4593 1617 1617
intro 4674
intro 4675
mp 4595 1617 4676
intro 4677
dne 4678
subst 1905 17 2624 4679 1937
= 4672 3910
= 563 2089
imp 4682 89
all 4683
imp 4684 89
+ 2094 127
= 17 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4685 4691
imp 4692 89
imp 4693 89
imp 3045 4694
imp 4695 89
imp 4696 89
imp 232 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
= 1557 2194
imp 4706 89
all 4707
imp 4708 89
+ 2199 252
= 17 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4709 4715
imp 4716 89
imp 4717 89
imp 3079 4718
imp 4719 89
imp 4720 89
imp 232 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4660 4479
imp 4729 4730
imp 3507 104
imp 3145 4732
all 4733
spec 4734 5 1617
spec 4731 1 4735
= 112 253
imp 4737 89
imp 4705 4738
mp 4705 1617 1617
intro 4740
intro 4741
mp 4739 1617 4742
intro 4743
dne 4744
mp 4705 4736 4745
mp 4547 1617 1617
intro 4747
intro 4748
mp 4595 1617 4749
intro 4750
dne 4751
mp 4547 4746 4752
refl 253
law 4754
subst 4681 5 1 4753 4755
subst 4673 2624 17 4680 4756
mp 4737 1617 1617
intro 4758
intro 4759
mp 4739 1617 4760
intro 4761
dne 4762
subst 4671 253 17 4757 4763
mp 4670 1617 4764
intro 4765
gen 4766
mp 4598 4669 4767
intro 4768
dne 4769
mp 37 1617 4770
intro 4771
gen 4772
mp 4509 4592 4773
intro 4774
dne 4775
intro 4776
intro 4777
gen 4778
gen 4779
intro 4780
gen 4781
mp 4449 4492 4782
gen 4783
mp 1380 4405 4784
intro 4785
imp 783 89
all 4787
imp 4788 89
imp 1348 4789
all 4790
imp 720 89
all 4792
imp 4793 89
ind 1348
spec 4792 51 1617
spec 287 1 1617
mp 287 4796 4797
intro 4798
mp 4794 4795 4799
imp 4443 89
all 4801
imp 4802 89
* 1 17
spec 4801 4804 1617
* 112 395
s 4806
+ 4807 1
= 4808 3884
imp 4809 89
all 4810
imp 4811 89
+ 3889 4806
= 17 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4812 4818
imp 4819 89
imp 4820 89
imp 4408 4821
imp 4822 89
imp 4823 89
imp 232 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 797 4832
* 112 309
s 4834
+ 4835 1
= 4836 758
imp 4837 89
all 4838
imp 4839 89
+ 763 4834
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4840 4846
imp 4847 89
imp 4848 89
imp 3656 4849
imp 4850 89
imp 4851 89
imp 232 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 1394 4860
all 4861
spec 1248 17 1617
spec 4862 5 4863
spec 4833 1 4864
mp 831 4865 1617
mp 1245 4805 4866
intro 4867
mp 4803 1617 4868
intro 4869
gen 4870
mp 1347 1617 4871
intro 4872
dne 4873
intro 4874
gen 4875
mp 4791 4800 4876
gen 4877
mp 1350 4786 4878
intro 4879
+ 148 1
= 4881 17
imp 4882 89
all 4883
imp 4884 89
= 113 148
imp 4886 89
all 4887
imp 4888 89
= 128 146
imp 4890 89
all 4891
imp 4892 89
= 147 5
imp 4894 89
all 4895
imp 4896 89
imp 4897 1117
imp 4893 4898
= 1501 17
imp 4900 89
all 4901
imp 4902 89
= 1501 5
imp 4904 89
all 4905
imp 4906 89
imp 108 4907
imp 4903 4908
all 4909
spec 125 17 1617
spec 4910 70 4911
spec 4899 5 4912
= 128 3299
imp 4914 89
all 4915
imp 4916 89
imp 308 4917
spec 903 17 1617
spec 4918 1 4919
imp 3192 308
imp 97 4921
spec 210 0 1617
spec 4922 1 4923
spec 97 1 1617
mp 97 4924 4925
refl 0
law 4927
subst 191 0 1 1617 4928
mp 191 1617 4929
intro 4930
mp 3192 4926 4931
mp 308 4920 4932
mp 4889 4913 4933
= 148 1
imp 4935 4897
spec 110 70 1617
spec 4936 5 4937
mp 1338 4938 1617
mp 4885 4934 4939
intro 4940
* 17 0
mul0 17
law 4943
= 148 882
refl 70
law 4946
subst 4945 1 0 1617 4947
subst 4935 4942 0 4944 4948
= 1 148
subst 4950 70 5 1617 4947
subst 4479 70 0 4949 4951
mp 393 1617 4952
intro 4953
mp 192 4941 4954
mp 117 1617 4955
intro 4956
gen 4957
mp 1340 1617 4958
intro 4959
dne 4960
intro 4961
intro 4962
gen 4963
gen 4964
mp 1345 4880 4965
intro 4966
imp 296 89
spec 198 1 1617
mp 192 4969 1617
imp 503 191
imp 505 191
imp 1394 571
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 499 4977
imp 495 4978
imp 4979 89
imp 4972 4980
imp 4981 89
imp 4982 89
imp 4971 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 1505 191
imp 399 1525
all 4990
all 4991
imp 4992 436
imp 4993 89
imp 4994 89
imp 232 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
= 330 691
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 451 5008
imp 5009 89
imp 5010 89
imp 5003 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 387 5016
imp 1500 5017
imp 5018 89
imp 394 5019
imp 5020 89
imp 5021 89
imp 4989 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
subst 4029 5 193 1617 4031
= 1265 691
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 1263 5033
imp 5034 89
imp 5035 89
imp 5003 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 1259 5041
imp 1500 5042
imp 5043 89
imp 1255 5044
imp 5045 89
imp 5046 89
imp 4989 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
spec 1291 17 1617
imp 391 89
imp 1117 89
= 7 127
imp 5056 89
all 5057
imp 5058 89
imp 5055 5059
spec 486 17 1617
spec 5060 51 5061
mp 5054 5062 1617
mp 383 5053 5063
spec 5052 1 5064
subst 5027 193 5 5028 5065
mp 4988 1617 5066
intro 5067
gen 5068
mp 196 4970 5069
intro 5070
dne 5071
mp 1335 1617 5072
intro 5073
spec 1333 0 1617
imp 391 297
imp 3722 863
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 308 5081
imp 383 5082
imp 5083 89
imp 299 5084
imp 5085 89
imp 5086 89
imp 5076 5087
imp 5088 89
spec 1328 5 1617
subst 5089 0 1 3202 5090
mp 376 5075 5091
intro 5092
mp 1335 1617 5093
intro 5094
mp 192 5074 5095
intro 5096
dne 5097
mp 1335 1617 5098
intro 5099
imp 391 5089
spec 1331 5 1617
spec 5101 1 5102
mp 296 5103 1617
mp 376 5075 5104
intro 5105
mp 1335 1617 5106
intro 5107
mp 4968 5100 5108
intro 5109
dne 5110
gen 5111
gen 5112
mp 1337 4967 5113
intro 5114
intro 4928
mp 298 1617 5116
mp 299 1617 5116
spec 181 51 1617
imp 121 1253
imp 383 5120
imp 108 1253
imp 303 5122
all 5123
spec 125 216 1617
spec 5124 5 5125
spec 5121 51 5126
mp 303 5127 1617
mp 296 5128 1617
mp 1621 5119 5129
intro 5130
dne 5131
intro 5132
intro 5133
mp 370 5118 5134
intro 5135
mp 373 5117 5136
intro 5137
intro 5138
gen 5139
gen 5140
mp 1332 5115 5141
intro 5142
mp 1297 1617 5116
mp 1298 1617 5116
spec 181 0 1617
= 2 0
imp 5147 89
all 5148
imp 5149 89
imp 97 308
imp 1302 5151
spec 2506 0 2507
spec 5152 0 5153
mp 1302 5154 1617
spec 92 0 1617
mp 5150 5155 5156
mp 1302 5146 5157
intro 5158
dne 5159
intro 5160
intro 5161
mp 1322 5145 5162
intro 5163
mp 1325 5144 5164
intro 5165
gen 5166
mp 1329 5143 5167
intro 5168
s 6
= 5170 0
imp 5171 191
= 304 256
imp 5173 89
all 5174
imp 5175 89
= 8 1264
imp 5177 89
all 5178
imp 5179 89
s 1264
+ 5181 1
= 5182 452
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5180 5187
imp 5188 89
imp 5189 89
imp 447 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5176 5195
imp 383 5196
imp 5197 89
imp 5172 5198
imp 5199 89
imp 5200 89
imp 392 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 1289 5206
all 5207
imp 296 191
= 51 0
imp 5210 191
= 304 51
imp 5212 89
all 5213
imp 5214 89
= 217 355
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 1296 5220
imp 5221 89
imp 5222 89
imp 831 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5215 5228
imp 303 5229
imp 5230 89
imp 5211 5231
imp 5232 89
imp 5233 89
imp 5209 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
ind 1289
imp 5210 297
= 217 1307
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 1296 5246
imp 5247 89
imp 5248 89
imp 720 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5215 5254
imp 1253 5255
imp 5256 89
imp 5241 5257
imp 5258 89
imp 5259 89
imp 1297 5260
imp 5261 89
spec 5237 0 1617
spec 378 1 1617
spec 377 51 5264
mp 1253 5265 1617
mp 5262 5263 5266
intro 5267
mp 5239 5240 5268
= 256 0
imp 5270 191
= 304 1264
imp 5272 89
all 5273
imp 5274 89
= 8 756
imp 5276 89
all 5277
imp 5278 89
s 756
+ 5280 1
= 5281 253
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
imp 5288 89
imp 1394 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5275 5294
imp 495 5295
imp 5296 89
imp 5271 5297
imp 5298 89
imp 5299 89
imp 4971 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
= 304 329
imp 5306 89
all 5307
imp 5308 89
= 168 0
imp 5310 191
= 8 420
imp 5312 89
all 5313
imp 5314 89
+ 756 1
= 5316 253
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
imp 5323 89
imp 1394 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5309 5329
imp 495 5330
imp 5331 89
imp 5311 5332
imp 5333 89
imp 5334 89
imp 4971 5335
imp 5336 89
imp 5337 5329
imp 5309 5338
imp 495 5339
imp 5024 5016
imp 387 5341
imp 1500 5342
all 5343
spec 478 17 1617
spec 5344 6 5345
spec 5340 1 5346
mp 383 5347 1617
spec 483 5 1617
mp 1259 5348 5349
mp 1286 5350 1617
= 1264 0
imp 5352 191
= 304 756
imp 5354 89
all 5355
imp 5356 89
= 8 3882
imp 5358 89
all 5359
imp 5360 89
s 3882
+ 5362 1
= 5363 691
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5361 5368
imp 5369 89
imp 5370 89
imp 5003 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5357 5376
imp 1500 5377
imp 5378 89
imp 5353 5379
imp 5380 89
imp 5381 89
imp 4989 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 503 1254
imp 5270 1254
imp 3878 527
all 5390
all 5391
imp 5392 3898
imp 5393 89
imp 5394 89
imp 232 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 5289
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5275 5408
imp 495 5409
imp 5410 89
imp 5389 5411
imp 5412 89
imp 5413 89
imp 5388 5414
imp 5415 89
spec 5385 6 1617
imp 1505 5310
imp 191 5310
imp 2646 4525
imp 5420 89
imp 5421 89
imp 232 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
= 169 691
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 204 5435
imp 5436 89
imp 5437 89
imp 5430 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 308 5443
imp 1500 5444
imp 5445 89
imp 5419 5446
imp 5447 89
imp 5448 89
imp 5418 5449
imp 5450 89
+ 452 1
= 5452 1264
imp 5453 89
all 5454
imp 5455 89
* 17 252
+ 5457 1
= 5458 5
imp 5459 89
all 5460
imp 5461 89
= 8 5457
imp 5463 89
all 5464
imp 5465 89
= 452 1
imp 5466 5467
imp 5462 5468
spec 214 798 1617
spec 5469 256 5470
= 5281 5
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5476 5279
spec 490 256 1617
spec 5477 798 5478
mp 5187 5479 1617
mp 5456 5471 5480
mp 1269 5481 1617
imp 752 416
all 5483
all 5484
= 4808 758
imp 5486 89
all 5487
imp 5488 89
+ 763 4806
= 17 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
imp 5497 89
imp 5485 5498
imp 5499 89
imp 5500 89
imp 232 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5403 5451
imp 1500 5510
imp 2061 393
= 169 310
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 204 5517
imp 5518 89
imp 5519 89
imp 4581 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 308 5525
imp 2056 5526
imp 5527 89
imp 855 5528
imp 5529 89
imp 5530 89
imp 5512 5531
imp 5532 89
imp 5003 5533
imp 2056 5534
all 5535
spec 880 112 1617
spec 5536 6 5537
spec 5511 798 5538
mp 495 5539 1617
= 4836 3884
imp 5541 89
all 5542
imp 5543 89
+ 3889 4834
= 17 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5544 5550
imp 5551 89
imp 5552 89
imp 5392 5553
imp 5554 89
imp 5555 89
imp 232 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 558 5564
= 2649 758
imp 5566 89
all 5567
imp 5568 89
+ 763 2647
= 17 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 89
imp 4556 5578
imp 5579 89
imp 5580 89
imp 232 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5003 5589
all 5590
spec 1248 112 1617
spec 5591 5 5592
spec 5565 1 5593
mp 447 5594 1617
mp 5509 5540 5595
subst 5451 798 256 5482 5596
mp 5416 5417 5597
intro 5598
mp 5387 1617 5599
intro 5600
imp 5270 393
imp 558 5289
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5275 5607
imp 495 5608
imp 5609 89
imp 5602 5610
imp 5611 89
imp 5612 89
imp 504 5613
imp 5614 89
spec 5385 5 1617
imp 5352 505
imp 1552 5371
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5357 5622
imp 1500 5623
imp 5624 89
imp 5617 5625
imp 5626 89
imp 5627 89
imp 1506 5628
imp 5629 89
imp 5285 5630
imp 5279 5631
imp 558 5632
imp 5357 5633
imp 1500 5634
= 304 3882
imp 5636 89
all 5637
imp 5638 89
= 756 0
imp 5640 393
= 8 2650
imp 5642 89
all 5643
imp 5644 89
s 2650
+ 5646 1
= 5647 310
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5645 5652
imp 5653 89
imp 5654 89
imp 4581 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5639 5660
imp 2056 5661
imp 5662 89
imp 5641 5663
imp 5664 89
imp 5665 89
imp 5512 5666
imp 5667 89
imp 5367 5668
imp 5361 5669
imp 5003 5670
imp 5639 5671
imp 2056 5672
all 5673
= 330 310
imp 5675 89
all 5676
imp 5677 89
imp 2166 393
= 563 401
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 562 5684
imp 5685 89
imp 5686 89
imp 3159 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 499 5692
imp 2161 5693
imp 5694 89
imp 506 5695
imp 5696 89
imp 5697 89
imp 5679 5698
imp 5699 89
imp 5678 5700
imp 451 5701
imp 2254 5702
imp 499 5703
imp 2161 5704
all 5705
all 5706
spec 592 112 1617
spec 5707 256 5708
spec 5674 5 5709
spec 5635 1 5710
mp 495 5711 1617
spec 483 168 1617
mp 5275 5712 5713
mp 447 5714 1617
= 330 1264
imp 5716 89
all 5717
imp 5718 89
= 25 420
imp 5720 89
all 5721
imp 5722 89
imp 1586 108
imp 5723 5724
spec 125 1 1617
spec 124 168 5726
spec 5725 256 5727
mp 1263 5728 1617
spec 102 168 1617
mp 5719 5729 5730
mp 5180 5715 5731
mp 5186 5732 1617
mp 5615 5616 5733
intro 5734
mp 5387 1617 5735
intro 5736
mp 5187 5601 5737
intro 5738
dne 5739
intro 5740
mp 1269 1617 1617
intro 5742
intro 5743
mp 1271 1617 5744
intro 5745
dne 5746
mp 1269 5741 5747
intro 5748
mp 1263 1617 1617
intro 5750
intro 5751
mp 1271 1617 5752
intro 5753
dne 5754
mp 1263 5749 5755
intro 5756
mp 1272 1617 1617
intro 5758
intro 5759
mp 1274 1617 5760
intro 5761
dne 5762
mp 1272 5757 5763
intro 5764
mp 447 1617 1617
intro 5766
intro 5767
mp 1274 1617 5768
intro 5769
dne 5770
mp 447 5765 5771
intro 5772
mp 1275 5773 1617
mp 5387 1617 5774
intro 5775
gen 5776
mp 1277 5351 5777
intro 5778
dne 5779
mp 5305 1617 5780
intro 5781
gen 5782
mp 1288 1617 5783
intro 5784
dne 5785
intro 5786
gen 5787
mp 5208 5269 5788
intro 5789
gen 5790
mp 1292 5169 5791
intro 5792
* 127 395
s 5794
+ 5795 1
= 5796 3884
imp 5797 89
all 5798
imp 5799 89
+ 3889 5794
= 17 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5800 5806
imp 5807 89
imp 5808 89
imp 4408 5809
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
* 252 309
s 5821
+ 5822 1
= 5823 2652
imp 5824 89
all 5825
imp 5826 89
+ 2657 5821
= 17 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5827 5833
imp 5834 89
imp 5835 89
imp 4512 5836
imp 5837 89
imp 5838 89
imp 232 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
= 7 958
imp 5848 89
all 5849
imp 5850 89
* 1 958
+ 5852 5
= 395 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
imp 5860 251
imp 2643 5861
all 5862
all 5863
imp 5864 89
imp 5835 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 1084 251
imp 2686 5873
all 5874
all 5875
imp 5876 89
imp 4637 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
* 17 127
= 511 1154
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 1152 5891
imp 5892 89
imp 5893 251
imp 399 5894
all 5895
all 5896
imp 5897 89
imp 435 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
all 5906
all 5907
spec 1177 5 1617
spec 5908 1 5909
spec 1175 329 5910
spec 5885 5886 5911
* 395 400
s 5913
+ 5914 1
= 5915 2695
imp 5916 89
all 5917
imp 5918 89
+ 2700 5913
= 17 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
imp 5927 89
imp 4625 5928
imp 5929 89
imp 5930 89
imp 232 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 2751 2084
all 5940
all 5941
* 309 511
s 5943
+ 5944 1
= 5945 2757
imp 5946 89
all 5947
imp 5948 89
+ 2762 5943
= 17 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 5949 5955
imp 5956 89
imp 5957 89
imp 5942 5958
imp 5959 89
imp 5960 89
imp 232 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
= 112 225
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 223 5974
imp 5975 89
= 252 244
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 242 5981
imp 5982 89
= 252 1517
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 1516 5988
imp 5989 89
imp 5983 5990
imp 2686 5991
all 5992
all 5993
= 112 5920
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5919 5999
imp 6000 89
imp 6001 89
imp 5994 6002
imp 6003 89
imp 6004 89
imp 5976 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
spec 5967 5 1617
spec 6008 1 1617
* 51 112
s 6013
= 217 6014
imp 6015 89
all 6016
imp 6017 89
* 1 6014
+ 6019 51
= 127 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6018 6025
imp 6026 89
= 304 748
imp 6028 89
all 6029
imp 6030 89
= 304 1802
imp 6032 89
all 6033
imp 6034 89
* 51 127
s 6036
= 7 6037
imp 6038 89
all 6039
imp 6040 89
* 1 6037
+ 6042 5
= 252 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
* 51 17
s 6051
= 7 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 5
= 112 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
imp 6050 6065
imp 6035 6066
spec 5863 0 1617
spec 6067 51 6068
spec 483 252 1617
mp 6031 6069 6070
mp 6027 6071 1617
mp 232 1617 6072
= 5 309
imp 6074 89
* 256 252
s 6076
= 514 6077
imp 6078 89
all 6079
imp 6080 89
* 1 6077
+ 6082 512
= 395 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6081 6088
imp 6089 89
+ 256 1
= 6091 1844
imp 6092 89
all 6093
imp 6094 89
= 1265 2682
imp 6096 89
all 6097
imp 6098 89
* 1264 395
s 6100
= 7 6101
imp 6102 89
all 6103
imp 6104 89
* 1 6101
+ 6106 5
= 309 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6105 6112
imp 6113 89
* 1264 127
s 6115
= 7 6116
imp 6117 89
all 6118
imp 6119 89
* 1 6116
+ 6121 5
= 252 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6120 6127
imp 6128 89
imp 6114 6129
imp 6099 6130
* 1 400
imp 1161 5860
imp 2751 6133
all 6134
spec 6135 6 1617
spec 6131 6132 6136
= 1265 6
imp 6138 89
all 6139
imp 6140 89
imp 1616 6141
spec 175 6 1617
spec 6142 309 6143
mp 1445 6144 1617
mp 6095 6137 6145
= 330 511
imp 6147 89
all 6148
imp 6149 89
* 329 395
s 6151
= 7 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 5
= 309 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
= 1512 6101
imp 6166 89
all 6167
imp 6168 89
+ 6106 1510
= 309 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6169 6175
imp 6176 89
imp 6165 6177
imp 6150 6178
* 256 309
s 6180
= 2071 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 2069
= 400 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
imp 1161 6194
imp 2172 6195
all 6196
spec 6197 5 1617
spec 6179 1 6198
mp 1445 6199 1617
all 6135
imp 2814 1194
all 6202
all 6203
= 330 2682
imp 6205 89
all 6206
imp 6207 89
imp 683 6165
imp 6208 6209
imp 6204 6210
s 2173
= 169 6212
imp 6213 89
all 6214
imp 6215 89
* 168 511
s 6217
= 7 6218
imp 6219 89
all 6220
imp 6221 89
* 1 6218
+ 6223 5
= 1509 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6222 6229
imp 6230 89
imp 6231 1161
imp 6216 6232
all 6233
all 6234
imp 5860 1161
imp 2751 6236
imp 6235 6237
all 6238
* 168 1509
s 6240
= 7 6241
imp 6242 89
all 6243
imp 6244 89
* 1 6241
+ 6246 5
= 2068 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6245 6252
imp 6253 89
imp 6254 1193
imp 1069 6255
all 6256
all 6257
imp 1084 1193
imp 1201 6259
imp 6258 6260
all 6261
all 6262
* 168 2068
s 6264
= 7 6265
imp 6266 89
all 6267
imp 6268 89
* 1 6265
+ 6270 5
= 2173 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6269 6276
imp 6277 89
= 1509 1077
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 1075 6283
imp 6284 89
imp 6278 6285
imp 1069 6286
all 6287
all 6288
= 400 1125
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 1123 6294
imp 6295 89
imp 6296 6231
imp 1201 6297
imp 6289 6298
all 6299
all 6300
all 6301
* 168 2173
s 6303
= 7 6304
imp 6305 89
all 6306
imp 6307 89
* 1 6304
+ 6309 5
= 2274 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6308 6315
imp 6316 89
imp 6317 1084
imp 1069 6318
all 6319
all 6320
imp 1208 6254
imp 1201 6322
imp 6321 6323
all 6324
all 6325
all 6326
all 6327
= 2356 1186
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 1184 6333
imp 6334 89
imp 6335 1084
imp 1069 6336
all 6337
all 6338
= 2173 1077
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 1075 6344
imp 6345 89
imp 1208 6346
imp 1201 6347
imp 6339 6348
all 6349
all 6350
all 6351
all 6352
all 6353
spec 1217 252 1617
spec 6354 127 6355
spec 6328 112 6356
spec 6302 17 6357
spec 6263 1802 6358
spec 6239 5 6359
spec 6211 1 6360
mp 6201 6361 1617
mp 2643 6362 1617
mp 251 6363 1617
mp 5860 6200 6364
mp 6090 6146 6365
intro 6366
= 25 400
imp 6368 89
all 6369
imp 6370 89
imp 4479 89
imp 6372 1616
imp 121 6373
spec 210 5 1617
spec 6374 309 6375
= 330 6
imp 6377 89
all 6378
imp 6379 89
imp 6380 121
spec 896 5 1617
spec 6381 309 6382
mp 2643 6383 1617
mp 6371 6376 6384
mp 6075 6385 1617
mp 1445 6367 6386
mp 526 1617 6387
intro 6388
* 17 1509
s 6390
+ 6391 1
* 5170 127
s 6393
= 6392 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 6390
= 252 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
subst 4029 5 309 1617 4031
* 2818 127
s 6409
= 1512 6410
imp 6411 89
all 6412
imp 6413 89
* 1 6410
+ 6415 1510
= 252 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6414 6421
imp 6422 89
* 1844 112
s 6424
= 7 6425
imp 6426 89
all 6427
imp 6428 89
* 1 6425
+ 6430 5
= 127 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6429 6436
imp 6437 89
= 1803 6425
imp 6439 89
all 6440
imp 6441 89
+ 6430 309
= 127 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6442 6448
imp 6449 89
* 2682 127
s 6451
= 1845 6452
imp 6453 89
all 6454
imp 6455 89
* 1 6452
+ 6457 400
= 252 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6456 6463
imp 6464 89
= 7 6452
imp 6466 89
all 6467
imp 6468 89
+ 6457 5
= 252 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6469 6475
imp 6476 89
= 309 1
imp 6477 6478
imp 6465 6479
* 2747 252
s 6481
= 169 6482
imp 6483 89
all 6484
imp 6485 89
* 1 6482
+ 6487 17
= 395 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6486 6493
imp 6494 89
= 7 6482
imp 6496 89
all 6497
imp 6498 89
+ 6487 5
= 395 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6499 6505
imp 6506 89
imp 6507 104
imp 6495 6508
all 6509
= 169 6152
imp 6511 89
all 6512
imp 6513 89
+ 6157 17
= 309 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6514 6520
imp 6521 89
imp 6165 104
imp 6522 6523
all 6524
all 6525
= 400 664
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 662 6531
imp 6532 89
= 400 676
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 675 6538
imp 6539 89
imp 6540 104
imp 6533 6541
all 6542
all 6543
all 6544
spec 689 112 1617
spec 6545 17 6546
spec 6526 309 6547
spec 6510 395 6548
spec 6480 1 6549
* 1844 252
s 6551
= 1803 6552
imp 6553 89
all 6554
imp 6555 89
* 1 6552
+ 6557 309
= 395 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6556 6563
imp 6564 89
= 1845 1844
imp 6566 89
all 6567
imp 6568 89
+ 2682 1
= 6570 2682
imp 6571 89
all 6572
imp 6573 89
* 2682 395
s 6575
= 7 6576
imp 6577 89
all 6578
imp 6579 89
* 1 6576
+ 6581 5
= 309 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6580 6587
imp 6588 89
imp 6589 6477
imp 6574 6590
spec 6135 309 1617
spec 6591 395 6592
spec 92 1802 1617
mp 6569 6593 6594
mp 6565 6595 1617
mp 6450 6550 6596
= 169 1002
imp 6598 89
all 6599
imp 6600 89
* 1 1002
+ 6602 17
= 252 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6601 6608
imp 6609 89
subst 6610 5 309 1617 1617
mp 6438 6597 6611
subst 6423 395 1 6612 1617
subst 6407 309 5 6408 6613
mp 526 1617 6614
intro 6615
mp 6075 6389 6616
intro 6617
dne 6618
intro 6619
intro 6620
gen 6621
gen 6622
mp 4512 1617 6623
mp 5835 6624 1617
intro 6625
mp 5838 6073 6626
intro 6627
mp 5841 6012 6628
intro 6629
mp 6010 6011 6630
intro 6631
intro 6632
mp 5864 1617 1617
intro 6634
intro 6635
mp 5866 1617 6636
intro 6637
dne 6638
mp 5864 6633 6639
intro 6640
mp 5835 1617 1617
intro 6642
intro 6643
mp 5866 1617 6644
intro 6645
dne 6646
mp 5835 6641 6647
intro 6648
mp 5867 6649 1617
mp 5969 1617 6650
intro 6651
gen 6652
mp 5869 1617 6653
intro 6654
dne 6655
mp 5939 1617 6656
intro 6657
gen 6658
mp 5872 5912 6659
intro 6660
dne 6661
intro 6662
mp 435 1617 1617
intro 6664
intro 6665
mp 821 1617 6666
intro 6667
dne 6668
mp 435 6663 6669
intro 6670
mp 820 1617 1617
intro 6672
intro 6673
mp 821 1617 6674
intro 6675
dne 6676
mp 820 6671 6677
intro 6678
mp 822 1617 1617
intro 6680
intro 6681
mp 824 1617 6682
intro 6683
dne 6684
mp 822 6679 6685
intro 6686
mp 232 1617 1617
intro 6688
intro 6689
mp 824 1617 6690
intro 6691
dne 6692
mp 232 6687 6693
intro 6694
mp 825 6695 1617
mp 5847 1617 6696
intro 6697
gen 6698
mp 827 1617 6699
intro 6700
dne 6701
mp 5820 1617 6702
intro 6703
gen 6704
mp 830 1617 6705
intro 6706
dne 6707
intro 6708
gen 6709
gen 6710
gen 6711
mp 1249 5793 6712
intro 6713
* 329 309
s 6715
= 7 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 5
= 400 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
imp 6729 89
all 6730
imp 1193 89
all 6732
imp 6733 89
= 1509 244
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 242 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
all 6744
spec 746 395 1617
spec 6745 252 6746
spec 6734 5 6747
= 169 6716
imp 6749 89
all 6750
imp 6751 89
+ 6721 17
= 400 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6752 6758
imp 6759 89
* 420 400
s 6761
= 7 6762
imp 6763 89
all 6764
imp 6765 89
* 1 6762
+ 6767 5
= 511 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6766 6773
imp 6774 89
= 169 961
imp 6776 89
all 6777
imp 6778 89
* 1 961
+ 6780 17
= 395 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6779 6786
imp 6787 89
= 7 961
imp 6789 89
all 6790
imp 6791 89
+ 6780 5
= 395 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6792 6798
imp 6799 89
* 420 395
s 6801
= 169 6802
imp 6803 89
all 6804
imp 6805 89
* 1 6802
+ 6807 17
= 309 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6806 6813
imp 6814 89
= 7 6802
imp 6816 89
all 6817
imp 6818 89
+ 6807 5
= 309 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6819 6825
imp 6826 89
imp 6827 104
imp 6815 6828
* 531 309
s 6830
= 169 6831
imp 6832 89
all 6833
imp 6834 89
* 1 6831
+ 6836 17
= 400 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6835 6842
imp 6843 89
= 7 6831
imp 6845 89
all 6846
imp 6847 89
+ 6836 5
= 400 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6848 6854
imp 6855 89
imp 6856 104
imp 6844 6857
all 6858
* 329 400
s 6860
= 169 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 17
= 511 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
= 7 6861
imp 6875 89
all 6876
imp 6877 89
+ 6866 5
= 511 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6878 6884
imp 6885 89
imp 6886 104
imp 6874 6887
all 6888
all 6889
= 1509 664
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 662 6895
imp 6896 89
= 1509 676
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 675 6902
imp 6903 89
imp 6904 104
imp 6897 6905
all 6906
all 6907
all 6908
spec 689 252 1617
spec 6909 127 6910
spec 6890 17 6911
spec 6859 1 6912
spec 6829 5 6913
= 330 127
imp 6915 89
all 6916
imp 6917 89
= 563 252
imp 6919 89
all 6920
imp 6921 89
imp 6775 6827
imp 6922 6923
imp 399 6232
all 6925
spec 6926 17 1617
spec 6924 1 6927
mp 6918 6928 1617
mp 6729 6929 1617
mp 6800 6914 6930
mp 6788 6931 1617
subst 6775 1 5 6932 1617
mp 6760 1617 6933
intro 6934
gen 6935
mp 6731 6748 6936
intro 6937
dne 6938
intro 6939
intro 6940
intro 6941
gen 6942
gen 6943
gen 6944
gen 6945
gen 6946
gen 6947
gen 6948
mp 1218 6714 6949
intro 6950
imp 562 908
imp 308 6952
all 6953
+ 252 17
+ 6955 1
= 6956 5
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6954 6961
imp 6962 89
imp 6963 89
imp 308 6964
imp 6965 89
imp 6966 89
all 6967
+ 395 112
+ 6969 1
= 6970 5
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 911 6975
imp 6976 89
imp 6977 89
imp 308 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
spec 921 113 1617
spec 6983 5 6984
imp 1193 251
imp 510 6986
all 6987
all 6988
imp 6989 89
imp 1362 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 1161 1132
imp 399 6999
all 7000
all 7001
imp 7002 89
all 7003
imp 1556 908
imp 308 7005
all 7006
= 2057 5
imp 7008 89
all 7009
imp 7010 89
imp 1193 1132
imp 510 7012
all 7013
all 7014
imp 7015 89
all 7016
imp 7017 89
imp 7011 7018
imp 7007 7019
imp 308 7020
= 2162 5
imp 7022 89
all 7023
imp 7024 89
imp 6231 1132
imp 1069 7026
all 7027
all 7028
imp 7029 89
all 7030
imp 7031 89
imp 7025 7032
imp 911 7033
imp 308 7034
all 7035
= 2268 5
imp 7037 89
all 7038
imp 7039 89
= 2068 1077
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 1075 7045
imp 7046 89
imp 7047 1132
imp 1069 7048
all 7049
all 7050
imp 7051 89
all 7052
imp 7053 89
imp 7040 7054
imp 911 7055
imp 308 7056
all 7057
all 7058
spec 1145 127 1617
spec 7059 112 7060
spec 7036 17 7061
spec 7021 1 7062
mp 308 7063 1617
mp 6954 7064 1617
= 1501 6955
imp 7066 89
all 7067
imp 7068 89
= 2057 6969
imp 7070 89
all 7071
imp 7072 89
imp 6974 7011
imp 7073 7074
= 2162 17
imp 7076 89
all 7077
imp 7078 89
imp 108 7025
imp 7079 7080
all 7081
spec 125 127 1617
spec 7082 4195 7083
spec 7075 1 7084
= 4195 4195
spec 7067 5 1617
refl 4195
law 7088
mp 7086 7087 7089
intro 7090
mp 7069 7085 7091
mp 6960 7092 1617
mp 4907 7065 7093
= 1557 1450
imp 7095 89
all 7096
imp 7097 89
+ 1455 252
= 17 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 6231 251
imp 1445 7107
all 7108
all 7109
imp 7110 89
imp 7106 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
* 531 112
s 7120
= 563 7121
imp 7122 89
all 7123
imp 7124 89
* 1 7121
+ 7126 127
= 5 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7125 7132
imp 7133 89
= 127 5853
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 5851 7139
imp 7140 89
= 112 5853
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 5851 7146
imp 7147 89
imp 7141 7148
imp 510 7149
all 7150
all 7151
imp 7152 89
imp 7134 7153
imp 7154 89
imp 7155 89
all 7156
imp 1556 993
imp 308 7158
all 7159
imp 1742 1055
imp 308 7161
all 7162
* 748 127
s 7164
= 169 7165
imp 7166 89
all 7167
imp 7168 89
* 1 7165
+ 7170 17
= 5 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7169 7176
imp 7177 89
= 252 1077
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 1075 7183
imp 7184 89
imp 7185 1091
imp 1445 7186
all 7187
all 7188
imp 7189 89
imp 7178 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 451 7195
imp 7163 7196
imp 499 7197
imp 451 949
imp 308 7199
all 7200
= 5 6781
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 6779 7206
imp 7207 89
= 395 1154
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 1152 7213
imp 7214 89
= 112 1154
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 1152 7220
imp 7221 89
imp 7215 7222
imp 1069 7223
all 7224
all 7225
imp 7226 89
imp 7208 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 562 7232
imp 7201 7233
imp 945 7234
all 7235
spec 1107 1 1617
spec 1106 5 7237
spec 7236 112 7238
spec 7198 17 7239
mp 387 7240 1617
mp 7160 7241 1617
= 6970 17
imp 7243 89
all 7244
imp 7245 89
= 113 6969
imp 7247 89
all 7248
imp 7249 89
+ 309 127
= 128 7251
imp 7252 89
all 7253
imp 7254 89
+ 7251 1
= 7256 5
imp 7257 89
all 7258
imp 7259 89
imp 7260 1117
imp 7255 7261
spec 4910 6955 4911
spec 7262 5 7263
+ 17 252
= 7265 6955
spec 7248 252 1617
spec 4143 252 4144
mp 7266 7267 7268
intro 7269
mp 7250 7264 7270
mp 7246 7271 1617
mp 117 7242 7272
= 1743 2089
imp 7274 89
all 7275
imp 7276 89
+ 2094 395
= 17 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 6254 251
imp 2067 7286
all 7287
all 7288
imp 7289 89
imp 7285 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
spec 7296 1 1617
imp 1193 7148
imp 510 7300
all 7301
all 7302
imp 7303 89
imp 7134 7304
imp 7305 89
spec 7114 17 1617
mp 7134 1617 1617
= 330 400
imp 7309 89
all 7310
imp 7311 89
= 252 6158
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 6156 7317
imp 7318 89
= 127 6158
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 6156 7324
imp 7325 89
imp 7319 7326
imp 7312 7327
= 252 1154
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 1152 7333
imp 7334 89
imp 7215 7335
imp 2067 7336
all 7337
spec 7338 5 1617
spec 7328 1 7339
mp 510 7340 1617
* 329 511
s 7342
= 7 7343
imp 7344 89
all 7345
imp 7346 89
* 1 7343
+ 7348 5
= 1509 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7347 7354
imp 7355 89
imp 7356 7319
imp 7312 7357
imp 6254 7215
imp 2067 7359
all 7360
spec 7361 5 1617
spec 7358 1 7362
mp 510 7363 1617
mp 1193 7364 1617
mp 7141 7341 7365
intro 7366
intro 7367
gen 7368
gen 7369
mp 7303 7308 7370
intro 7371
mp 7306 7307 7372
intro 7373
mp 7116 7299 7374
intro 7375
intro 7376
mp 7152 1617 1617
intro 7378
intro 7379
mp 7154 1617 7380
intro 7381
dne 7382
mp 7152 7377 7383
intro 7384
intro 7308
intro 7386
mp 7154 1617 7387
intro 7388
dne 7389
mp 7134 7385 7390
intro 7391
mp 7155 7392 1617
mp 7298 1617 7393
intro 7394
gen 7395
mp 7157 7273 7396
intro 7397
dne 7398
mp 7119 1617 7399
intro 7400
gen 7401
mp 7004 7094 7402
intro 7403
dne 7404
intro 7405
mp 6960 1617 1617
intro 7407
intro 7408
mp 6962 1617 7409
intro 7410
dne 7411
mp 6960 7406 7412
intro 7413
mp 6954 1617 1617
intro 7415
intro 7416
mp 6962 1617 7417
intro 7418
dne 7419
mp 6954 7414 7420
intro 7421
mp 6963 1617 1617
intro 7423
intro 7424
mp 6965 1617 7425
intro 7426
dne 7427
mp 6963 7422 7428
intro 7429
mp 308 1617 1617
intro 7431
intro 7432
mp 6965 1617 7433
intro 7434
dne 7435
mp 308 7430 7436
intro 7437
mp 6966 7438 1617
mp 6998 1617 7439
intro 7440
gen 7441
mp 6968 6985 7442
intro 7443
dne 7444
gen 7445
gen 7446
gen 7447
gen 7448
mp 1178 6951 7449
intro 7450
imp 1161 7148
imp 1768 7452
all 7453
all 7454
imp 7455 89
all 7456
imp 7457 89
imp 451 7458
all 7459
= 25 17
imp 7461 89
all 7462
imp 7463 89
spec 7459 5 1617
spec 92 5 1617
mp 7464 7465 7466
intro 7467
= 169 420
imp 7469 89
all 7470
imp 7471 89
imp 7472 7452
all 7473
all 7474
imp 7475 89
all 7476
imp 7477 89
imp 1000 7478
imp 7459 7479
all 7480
= 2 17
imp 7482 89
all 7483
imp 7484 89
imp 236 1133
all 7486
all 7487
imp 7488 89
all 7489
imp 7490 89
imp 7485 7491
ind 7459
= 0 244
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 242 7498
imp 7499 89
imp 5860 7500
imp 236 7501
all 7502
all 7503
spec 7489 0 1617
= 169 17
imp 7506 89
all 7507
imp 7508 89
spec 181 5 1617
= 330 0
imp 7511 89
all 7512
imp 7513 89
imp 97 1616
imp 7514 7515
imp 108 1586
imp 1710 7517
all 7518
spec 125 6 1617
spec 7519 0 7520
spec 7516 5 7521
mp 236 7522 1617
spec 97 5 1617
mp 7485 7523 7524
mp 7509 7510 7525
intro 7526
dne 7527
intro 7528
intro 7529
gen 7530
gen 7531
mp 7504 7505 7532
intro 7533
intro 7534
mp 7492 7493 7535
mp 451 1617 1617
= 169 531
imp 7538 89
all 7539
imp 7540 89
imp 1193 1091
imp 7541 7542
all 7543
all 7544
imp 7545 89
all 7546
imp 7547 89
imp 6165 89
all 7549
imp 1161 89
all 7551
imp 7552 89
= 511 244
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 242 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
all 7563
spec 746 252 1617
spec 7564 127 7565
spec 7553 5 7566
imp 6231 7222
imp 752 7568
all 7569
all 7570
imp 7571 89
all 7572
imp 7573 89
* 420 252
s 7575
= 169 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 17
= 5 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
imp 7335 7222
imp 399 7590
all 7591
all 7592
imp 7593 89
imp 7589 7594
imp 7595 89
imp 7596 89
all 7597
= 59 395
imp 7599 89
all 7600
imp 7601 89
imp 1556 7602
imp 308 7603
all 7604
* 531 395
s 7606
= 169 7607
imp 7608 89
all 7609
imp 7610 89
* 1 7607
+ 7612 17
= 5 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7611 7618
imp 7619 89
= 395 1186
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 1184 7625
imp 7626 89
= 112 1186
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 1184 7632
imp 7633 89
imp 7627 7634
imp 510 7635
all 7636
all 7637
imp 7638 89
imp 7620 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 1556 7644
imp 7605 7645
imp 1487 7646
= 59 309
imp 7648 89
all 7649
imp 7650 89
imp 451 7651
imp 308 7652
all 7653
= 5 6753
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 6752 7659
imp 7660 89
= 309 6224
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 6222 7666
imp 7667 89
= 112 6224
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 6222 7673
imp 7674 89
imp 7668 7675
imp 1069 7676
all 7677
all 7678
imp 7679 89
imp 7661 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 1742 7685
imp 7654 7686
imp 1797 7687
all 7688
= 400 1077
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 1075 7694
imp 7695 89
imp 7696 1091
imp 1069 7697
all 7698
all 7699
imp 7700 89
imp 1065 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 451 7706
imp 1058 7707
imp 499 7708
all 7709
all 7710
spec 1107 5 1617
spec 7711 112 7712
spec 7689 17 7713
spec 7647 1 7714
mp 945 7715 1617
imp 1801 7602
imp 308 7717
spec 7718 1 1617
mp 308 7719 1617
= 128 395
imp 7721 89
all 7722
imp 7723 89
imp 4907 108
imp 2258 7725
spec 124 112 5726
spec 7726 252 7727
mp 562 7728 1617
mp 7724 7729 1617
mp 1742 7720 7730
intro 7731
intro 7732
gen 7733
mp 952 7716 7734
= 2162 127
imp 7736 89
all 7737
imp 7738 89
imp 7040 108
imp 6371 7740
spec 124 395 5726
spec 7741 112 7742
* 420 309
s 7744
= 7 7745
imp 7746 89
all 7747
imp 7748 89
* 1 7745
+ 7750 5
= 400 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7749 7756
imp 7757 89
imp 7758 1843
= 8 511
imp 7760 89
all 7761
imp 7762 89
imp 1193 7763
all 7764
= 8 1509
imp 7766 89
all 7767
imp 7768 89
imp 6741 7769
all 7770
all 7771
spec 1112 395 1617
spec 7772 252 7773
spec 7765 17 7774
spec 7759 1 7775
mp 6165 7776 1617
mp 1801 7743 7777
mp 7739 7778 1617
mp 562 7735 7779
imp 6254 7634
imp 3878 7781
all 7782
all 7783
imp 7784 89
all 7785
imp 7786 89
spec 7785 1 1617
= 5 252
imp 7789 89
= 330 309
imp 7791 89
all 7792
imp 7793 89
= 395 6879
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 6878 7799
imp 7800 89
= 127 6879
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 6878 7806
imp 7807 89
imp 7801 7808
imp 7794 7809
= 252 6224
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 6222 7815
imp 7816 89
imp 7668 7817
imp 1445 7818
all 7819
spec 7820 5 1617
spec 7810 1 7821
mp 399 7822 1617
* 329 1509
s 7824
= 7 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 5
= 2068 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
imp 7838 7801
imp 7794 7839
imp 6278 7668
imp 1445 7841
all 7842
spec 7843 5 1617
spec 7840 1 7844
mp 399 7845 1617
mp 6231 7846 1617
mp 7335 7823 7847
intro 7848
= 25 395
imp 7850 89
all 7851
imp 7852 89
spec 6374 252 6375
spec 6381 252 6382
mp 752 7855 1617
mp 7853 7854 7856
mp 7790 7857 1617
mp 399 7849 7858
mp 7222 1617 7859
intro 7860
* 6 400
s 7862
= 169 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 17
= 127 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
subst 4029 5 252 1617 4031
* 748 511
s 7878
= 7 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 5
= 1509 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
* 1802 400
s 7893
= 7 7894
imp 7895 89
all 7896
imp 7897 89
* 1 7894
+ 7899 5
= 127 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7898 7905
imp 7906 89
= 563 7879
imp 7908 89
all 7909
imp 7910 89
+ 7884 127
= 1509 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7911 7917
imp 7918 89
* 1802 1509
s 7920
= 1557 7921
imp 7922 89
all 7923
imp 7924 89
* 1 7921
+ 7926 252
= 2068 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7925 7932
imp 7933 89
= 7 7921
imp 7935 89
all 7936
imp 7937 89
+ 7926 5
= 2068 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7938 7944
imp 7945 89
imp 7946 4671
imp 7934 7947
* 1844 2068
s 7949
= 169 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 17
= 2173 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
= 7 7950
imp 7964 89
all 7965
imp 7966 89
+ 7955 5
= 2173 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7967 7973
imp 7974 89
imp 7975 104
imp 7963 7976
all 7977
* 329 2173
s 7979
= 169 7980
imp 7981 89
all 7982
imp 7983 89
* 1 7980
+ 7985 17
= 2274 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7984 7991
imp 7992 89
= 7 7980
imp 7994 89
all 7995
imp 7996 89
+ 7985 5
= 2274 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 7997 8003
imp 8004 89
imp 8005 104
imp 7993 8006
all 8007
all 8008
= 2356 664
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 662 8014
imp 8015 89
= 2356 676
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 675 8021
imp 8022 89
imp 8023 104
imp 8016 8024
all 8025
all 8026
all 8027
spec 689 511 1617
spec 8028 400 8029
spec 8009 252 8030
spec 7978 112 8031
spec 7948 1 8032
mp 7919 8033 1617
mp 7892 8034 1617
subst 7907 112 1 8035 1617
intro 8036
* 6 1509
s 8038
= 169 8039
imp 8040 89
all 8041
imp 8042 89
* 1 8039
+ 8044 17
= 2068 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8043 8050
imp 8051 89
= 1 395
refl 252
law 8054
subst 8053 252 5 7877 8055
subst 8052 5 252 8056 1617
mp 7892 8037 8057
subst 7876 252 5 7877 8058
mp 7222 1617 8059
intro 8060
mp 7790 7861 8061
intro 8062
dne 8063
intro 8064
intro 8065
gen 8066
gen 8067
mp 7571 7788 8068
intro 8069
intro 8070
mp 7593 1617 1617
intro 8072
intro 8073
mp 7595 1617 8074
intro 8075
dne 8076
mp 7593 8071 8077
intro 8078
mp 7589 1617 1617
intro 8080
intro 8081
mp 7595 1617 8082
intro 8083
dne 8084
mp 7589 8079 8085
intro 8086
mp 7596 8087 1617
mp 7787 1617 8088
intro 8089
gen 8090
mp 7598 7780 8091
intro 8092
dne 8093
mp 7574 1617 8094
intro 8095
gen 8096
mp 7550 7567 8097
intro 8098
dne 8099
mp 7548 1617 8100
intro 8101
gen 8102
mp 7457 7537 8103
intro 8104
dne 8105
intro 8106
= 25 168
imp 8108 89
all 8109
imp 8110 89
imp 186 108
imp 8111 8112
spec 124 193 5726
spec 8113 17 8114
spec 102 1 1617
mp 102 8115 8116
mp 1000 8117 1617
mp 451 8107 8118
intro 8119
intro 8120
gen 8121
mp 7481 7536 8122
mp 7460 7468 8123
intro 8124
intro 8125
intro 8126
gen 8127
gen 8128
gen 8129
gen 8130
mp 1146 7451 8131
intro 8132
mp 248 1617 1617
intro 8134
intro 8135
mp 250 1617 8136
intro 8137
dne 8138
+ 5 243
= 8140 127
spec 2256 243 1617
* 5 658
+ 17 8143
= 8144 1
= 1 252
refl 127
law 8147
subst 8146 127 244 1617 8148
= 25 42
spec 15 5 1617
spec 8150 243 8151
subst 8145 244 127 8149 8152
mp 8141 8142 8153
intro 8154
mp 2258 1617 8155
intro 8156
gen 8157
mp 247 8139 8158
intro 8159
dne 8160
intro 8161
gen 8162
gen 8163
gen 8164
gen 8165
mp 1113 8133 8166
intro 8167
* 6 252
s 8169
* 8170 1
* 7576 17
s 8172
= 8171 8173
imp 8174 89
all 8175
imp 8176 89
imp 5059 8177
all 8178
imp 8179 89
all 8180
imp 204 949
imp 308 8182
all 8183
* 6 395
s 8185
* 8186 1
* 6152 17
s 8188
= 8187 8189
imp 8190 89
all 8191
imp 8192 89
imp 1000 8193
all 8194
imp 8195 89
all 8196
imp 8197 89
imp 8184 8198
imp 945 8199
spec 1017 17 1617
spec 8200 5 8201
mp 499 8202 1617
mp 1058 8203 1617
= 330 7576
imp 8205 89
all 8206
imp 8207 89
+ 7581 112
= 5 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8208 8214
imp 8215 89
imp 1161 7222
imp 399 8217
all 8218
all 8219
imp 8220 89
imp 8216 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
* 658 5
s 8227
* 657 252
+ 8229 17
* 8228 8230
+ 252 8231
= 8232 664
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 662 8237
imp 8238 89
* 7607 112
s 8240
* 7606 309
+ 8242 127
* 8241 8243
+ 309 8244
= 8245 1077
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 1075 8250
imp 8251 89
imp 1084 8252
imp 1069 8253
all 8254
all 8255
imp 8256 89
imp 8239 8257
imp 8258 89
s 643
* 237 127
+ 8261 5
* 8260 8262
+ 127 8263
spec 8224 8264 1617
= 25 657
imp 8266 89
all 8267
imp 8268 89
imp 121 6380
spec 175 5 1617
spec 8270 237 8271
= 128 657
imp 8273 89
all 8274
imp 8275 89
= 25 127
imp 8277 89
all 8278
imp 8279 89
= 113 252
imp 8281 89
all 8282
imp 8283 89
imp 4907 121
imp 8284 8285
= 128 17
imp 8287 89
all 8288
imp 8289 89
imp 108 1117
imp 8290 8291
all 8292
spec 125 5 1617
spec 8293 112 8294
spec 8286 237 8295
mp 8280 8296 1617
+ 6036 1
= 8298 657
imp 8299 89
all 8300
imp 8301 89
= 128 6036
imp 8303 89
all 8304
imp 8305 89
* 51 252
= 1501 8307
imp 8308 89
all 8309
imp 8310 89
+ 8307 1
= 8312 5
imp 8313 89
all 8314
imp 8315 89
imp 8316 4907
imp 8311 8317
= 2057 17
imp 8319 89
all 8320
imp 8321 89
imp 108 7011
imp 8322 8323
all 8324
spec 125 112 1617
spec 8325 6013 8326
spec 8318 237 8327
= 112 6013
imp 4671 4907
spec 110 112 1617
spec 8330 6013 8331
= 1 6036
spec 56 112 1617
refl 6013
law 8335
subst 8333 6013 112 8334 8336
mp 8329 8332 8337
mp 8306 8328 8338
= 128 127
imp 8340 89
all 8341
imp 8342 89
= 304 420
imp 8344 89
all 8345
imp 8346 89
= 8312 421
imp 8348 89
all 8349
imp 8350 89
imp 4907 8351
imp 8347 8352
= 304 531
imp 8354 89
all 8355
imp 8356 89
+ 6051 1
= 8358 532
imp 8359 89
all 8360
imp 8361 89
imp 108 8362
imp 8357 8363
all 8364
= 8358 148
imp 8366 89
all 8367
imp 8368 89
imp 108 8369
imp 499 8370
all 8371
all 8372
spec 157 51 1617
spec 8373 168 8374
spec 8365 112 8375
spec 8353 112 8376
spec 483 17 1617
mp 5309 8377 8378
spec 92 112 1617
mp 8343 8379 8380
mp 8302 8339 8381
mp 8276 8297 8382
mp 8269 8272 8383
mp 662 1617 8384
* 1 8262
+ 8386 127
* 8387 238
+ 8388 5
= 8264 8389
spec 8234 8387 1617
s 1032
* 8392 8230
+ 252 8393
* 1 8230
+ 8395 252
* 8396 658
+ 8397 17
= 8394 8398
* 7576 1
s 8400
* 7575 395
+ 8402 5
* 8401 8403
+ 395 8404
* 1 8403
+ 8406 395
* 8407 7576
+ 8408 5
= 8405 8409
all 8410
* 7607 1
s 8412
* 7606 17
+ 8414 5
* 8413 8415
+ 17 8416
* 1 8415
+ 8418 17
* 8419 7607
+ 8420 5
= 8417 8421
all 8422
all 8423
spec 1030 237 1617
spec 8424 127 8425
spec 8411 5 8426
spec 8399 1 8427
mp 8390 8391 8428
intro 8429
mp 8236 8385 8430
intro 8431
mp 8239 1617 8432
* 1071 1
= 8434 8244
imp 8435 89
all 8436
imp 8437 89
* 6716 1
= 8439 5
imp 8440 89
all 8441
imp 8442 89
+ 400 5
= 8444 6753
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 6752 8449
imp 8450 89
imp 8443 8451
imp 6760 8452
+ 8402 112
* 8173 8454
= 169 6762
imp 8456 89
all 8457
imp 8458 89
+ 6767 17
= 511 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8459 8465
imp 8466 89
* 6762 1
= 8468 5
imp 8469 89
all 8470
imp 8471 89
+ 511 5
= 8473 8460
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8459 8478
imp 8479 89
imp 8472 8480
imp 8467 8481
all 8482
= 169 7343
imp 8484 89
all 8485
imp 8486 89
+ 7348 17
= 1509 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
* 7343 1
= 8496 5
imp 8497 89
all 8498
imp 8499 89
+ 1509 5
= 8501 8488
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8487 8506
imp 8507 89
imp 8500 8508
imp 8495 8509
all 8510
all 8511
= 2068 664
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 662 8517
imp 8518 89
+ 2068 5
= 8520 664
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 662 8525
imp 8526 89
imp 1036 8527
imp 8519 8528
all 8529
all 8530
all 8531
spec 1050 395 1617
spec 8532 252 8533
spec 8512 5 8534
spec 8483 1 8535
spec 8453 8455 8536
mp 1084 8537 1617
= 8434 8241
imp 8539 89
all 8540
imp 8541 89
* 748 309
s 8543
* 8544 127
s 8545
= 8439 8546
imp 8547 89
all 8548
imp 8549 89
* 8546 5
= 8439 8551
imp 8552 89
all 8553
imp 8554 89
imp 8550 8555
= 8468 17
imp 8557 89
all 8558
imp 8559 89
= 8468 69
imp 8561 89
all 8562
imp 8563 89
imp 8560 8564
all 8565
spec 893 8170 1617
spec 8566 8173 8567
spec 8556 8454 8568
= 7 395
imp 8570 89
all 8571
imp 8572 89
* 6 309
s 8574
* 8575 1
= 8576 8546
imp 8577 89
all 8578
imp 8579 89
imp 8573 8580
spec 8581 5 1617
mp 1069 8582 1617
mp 8542 8569 8583
mp 8438 8538 8584
intro 8585
intro 8586
gen 8587
gen 8588
mp 8256 8433 8589
intro 8590
mp 8259 8265 8591
intro 8592
mp 8226 1617 8593
intro 8594
gen 8595
mp 8181 8204 8596
intro 8597
dne 8598
intro 8599
intro 8600
intro 8601
gen 8602
gen 8603
gen 8604
gen 8605
mp 1108 8168 8606
intro 8607
mp 662 1617 1617
intro 8609
intro 8610
mp 670 1617 8611
intro 8612
dne 8613
mp 662 1617 8614
mp 668 1617 1617
intro 8616
intro 8617
mp 670 1617 8618
intro 8619
dne 8620
+ 395 17
= 8622 8209
imp 8623 89
all 8624
imp 8625 89
= 8400 17
imp 8627 89
all 8628
+ 309 112
+ 7612 127
= 8630 8631
imp 8632 89
all 8633
imp 8634 89
* 8 7576
+ 8636 112
= 8622 8637
spec 8633 8 1617
* 18 7607
+ 8640 127
= 4142 8641
* 5 7576
+ 8643 112
= 1 309
refl 395
law 8646
subst 8645 395 8644 1617 8647
* 17 7607
+ 8649 127
+ 8650 1
= 8651 8641
* 7607 5
= 1 8653
refl 8400
law 8655
subst 8654 8400 17 1617 8656
subst 1905 17 8400 8657 1937
+ 8650 8653
= 8659 1
* 127 252
* 1 8661
* 5 8661
+ 253 112
+ 8663 8664
+ 5 8665
+ 2624 8666
+ 8662 8667
+ 1 8668
= 1 8641
= 8641 1
+ 8663 253
+ 5 8672
+ 2624 8673
+ 8662 8674
+ 1 8675
+ 8676 112
* 252 395
* 5 8678
* 17 8678
+ 8680 4672
+ 17 8681
+ 691 8682
+ 8679 8683
+ 5 8684
+ 8685 127
= 8686 1
+ 8675 112
+ 1 8688
+ 8684 127
+ 5 8690
= 8691 8
= 8690 1
+ 8674 112
+ 8662 8694
+ 8683 127
+ 8679 8696
+ 8679 1
= 8697 8698
= 8696 1
+ 8673 112
+ 2624 8701
+ 8682 127
+ 691 8703
= 8704 2600
= 8703 1
+ 8672 112
+ 5 8707
+ 8681 127
+ 17 8709
= 8710 25
+ 8681 1
+ 4672 1
+ 8680 8713
= 8712 8714
* 395 309
* 112 8716
+ 8717 5
+ 8718 1
+ 8717 8
= 8719 8720
all 8721
spec 23 8663 1617
spec 8722 253 8723
spec 8715 112 8724
refl 8708
law 8726
subst 8711 8707 8665 8725 8727
+ 8682 1
+ 17 8712
= 8729 8730
+ 112 8
= 159 8732
all 8733
spec 23 5 1617
spec 8734 8672 8735
spec 8731 112 8736
subst 8706 8708 8666 8728 8737
refl 8702
law 8739
subst 8705 8701 8666 8738 8740
+ 8683 1
+ 691 8729
= 8742 8743
+ 2605 5
+ 8745 1
+ 2605 8
= 8746 8747
all 8748
spec 23 2624 1617
spec 8749 8673 8750
spec 8744 112 8751
subst 8700 8702 8667 8741 8752
refl 8695
law 8754
subst 8699 8694 8667 8753 8755
+ 8684 1
+ 8679 8742
= 8757 8758
* 17 8716
+ 8760 5
+ 8761 1
+ 8760 8
= 8762 8763
all 8764
spec 23 8662 1617
spec 8765 8674 8766
spec 8759 112 8767
subst 8693 8695 8668 8756 8768
refl 8689
law 8770
subst 8692 8688 8668 8769 8771
+ 8685 1
+ 5 8757
= 8773 8774
spec 23 1 1617
spec 22 8675 8776
spec 8775 112 8777
subst 8687 8689 8669 8772 8778
+ 1 127
= 8641 8780
= 8640 1
+ 8661 252
+ 51 8783
* 13 8784
+ 5 17
+ 8678 395
+ 51 8787
* 8786 8788
= 8789 1
+ 8662 2624
+ 1 8791
+ 8792 8673
+ 8679 691
+ 5 8794
+ 8795 8682
= 8796 1
+ 8791 8673
+ 1 8798
+ 8794 8682
+ 5 8800
= 8801 8
+ 8794 1
+ 8679 2600
= 8803 8804
spec 8765 2624 8766
spec 8805 8673 8806
refl 8799
law 8808
subst 8802 8798 8675 8807 8809
+ 8795 1
+ 5 8803
= 8811 8812
spec 22 8791 8776
spec 8813 8673 8814
subst 8797 8799 8676 8810 8815
* 1 8784
* 5 8784
+ 8817 8818
* 5 8788
* 17 8788
+ 8820 8821
= 8822 1
+ 8792 8818
+ 8795 8821
= 8825 8811
= 8821 1
* 5 51
* 5 8783
+ 8828 8829
* 17 51
* 17 8787
+ 8831 8832
= 8833 1
+ 5 8829
+ 17 8832
= 8836 25
+ 8678 1
* 17 8838
+ 8680 70
= 8839 8840
* 112 8
+ 148 882
= 8842 8843
all 8844
spec 74 5 1617
spec 8845 8661 8846
spec 8841 252 8847
refl 8835
law 8849
subst 8837 8829 8672 8848 8850
+ 1 8832
= 8833 8852
refl 8830
law 8854
subst 8853 8828 5 3824 8855
subst 8834 8835 8673 8851 8856
* 17 304
+ 8831 70
= 8858 8859
spec 8845 51 8846
spec 8860 8783 8861
subst 8827 8830 8673 8857 8862
refl 8824
law 8864
subst 8826 8818 8673 8863 8865
+ 1 8821
= 8822 8867
= 8820 1
* 1 8783
+ 52 8870
* 5 8787
+ 8828 8872
= 8873 1
+ 1 8870
+ 5 8872
= 8876 8
* 5 8838
+ 8679 59
= 8878 8879
spec 74 1 1617
spec 73 8661 8881
spec 8880 252 8882
refl 8875
law 8884
subst 8877 8870 8791 8883 8885
+ 1 8872
= 8873 8887
spec 53 1 1617
refl 8871
law 8890
subst 8888 52 1 8889 8891
subst 8874 8875 8792 8886 8892
* 5 304
+ 8828 59
= 8894 8895
spec 73 51 8881
spec 8896 8783 8897
subst 8869 8871 8792 8893 8898
refl 8819
law 8900
subst 8868 8817 8792 8899 8901
subst 8823 8824 8793 8866 8902
* 8786 1
+ 59 70
= 8904 8905
spec 80 1 1617
spec 79 5 8907
spec 8906 8784 8908
subst 8790 8819 8793 8903 8909
subst 8790 8793 8676 8816 8910
* 13 7576
* 8786 7607
= 8913 8904
= 7607 1
+ 8783 51
+ 8787 51
= 8917 1
+ 51 252
+ 8661 8919
+ 8678 304
+ 51 8838
= 8921 8922
+ 8716 8
+ 8716 1
+ 5 8925
= 8924 8926
all 8927
spec 34 8661 1617
spec 8928 51 8929
spec 8923 252 8930
+ 8661 4185
+ 395 51
+ 8678 8933
= 8934 8838
+ 1 395
= 2057 8936
spec 15 252 1617
spec 8937 51 8938
refl 8932
law 8940
subst 8935 4185 8919 8939 8941
+ 8787 1
+ 8678 2057
= 8943 8944
+ 8716 5
+ 8946 1
= 8947 8924
all 8948
spec 23 8661 1617
spec 8949 252 8950
spec 8945 51 8951
subst 8918 8932 8920 8942 8952
subst 8918 8920 8784 8931 8953
s 8783
= 1 8917
+ 8783 0
s 8957
+ 8787 0
s 8959
= 8960 193
add0 8783
law 8962
refl 8958
law 8964
subst 8961 8957 8783 8963 8965
addS 8783 0
law 8967
subst 8918 8958 8955 8966 8968
refl 8916
law 8970
subst 8956 8916 8955 8969 8971
= 7607 193
= 7606 1
* 4171 252
* 8919 395
= 8976 1
+ 252 8661
spec 8937 8661 8938
+ 8307 8661
* 51 395
+ 8981 8678
+ 1 8678
= 8982 8983
spec 56 252 1617
refl 8980
law 8986
subst 8984 8307 252 8985 8987
* 8919 1
+ 55 3229
= 8989 8990
+ 51 5
* 8992 1
+ 55 59
= 8993 8994
all 8995
spec 80 51 1617
spec 8996 127 8997
spec 8991 252 8998
subst 8977 8980 8978 8988 8999
subst 8977 8978 8783 8979 9000
= 7606 3910
= 531 1
= 1 4185
= 4185 1
+ 127 0
s 9006
= 3735 193
add0 127
law 9009
refl 9007
law 9011
subst 9008 9006 127 9010 9012
addS 127 0
law 9014
subst 9005 9007 420 9013 9015
refl 4183
law 9017
subst 9004 4183 420 9016 9018
subst 9003 4183 4171 4188 9019
refl 7575
law 9021
subst 9002 420 4171 9020 9022
subst 8974 8975 8783 9001 9023
refl 7576
law 9025
subst 8973 7575 8783 9024 9026
subst 8915 8955 8916 8972 9027
subst 8915 8916 8784 8954 9028
refl 8912
law 9030
subst 8914 7576 8784 9029 9031
= 8640 7612
spec 8150 1 8151
refl 8636
law 9035
subst 9033 8 13 9034 9036
subst 8782 8912 8785 9032 9037
subst 8782 8785 8676 8911 9038
refl 8637
law 9040
subst 8781 8636 8676 9039 9041
subst 8671 8677 8669 8779 9042
subst 8670 8637 8669 9043 9041
+ 8666 8792
+ 4672 127
+ 8680 9046
+ 17 9047
+ 9048 8795
= 9049 1
+ 2624 8665
+ 8662 9051
+ 1 9052
+ 5 9053
+ 691 9047
+ 8679 9055
+ 5 9056
+ 17 9057
= 9058 1
+ 5 9052
+ 1 9060
+ 17 9056
+ 5 9062
= 9063 8
= 9062 1
+ 5 9051
+ 8662 9066
+ 17 9055
+ 8679 9068
= 9069 8698
+ 17 2600
+ 691 25
= 9071 9072
+ 5 113
= 8732 9074
all 9075
spec 34 5 1617
spec 9076 2624 9077
spec 9073 8665 9078
refl 9067
law 9080
subst 9070 9066 8667 9079 9081
+ 17 8698
+ 8679 25
= 9083 9084
spec 9076 8662 9077
spec 9085 9051 9086
subst 9065 9067 8668 9082 9087
refl 9061
law 9089
subst 9064 9060 8668 9088 9090
spec 9076 1 9077
spec 32 9052 9092
subst 9059 9061 8669 9091 9093
+ 8665 8792
+ 5 9095
+ 9047 8795
+ 17 9097
= 9098 25
= 9097 1
+ 2624 8664
+ 8662 9101
+ 1 9102
+ 8663 9103
+ 691 9046
+ 8679 9105
+ 5 9106
+ 8680 9107
= 9108 1
+ 8663 9102
+ 1 9110
+ 8680 9106
+ 5 9112
= 9113 8
= 9112 1
+ 8663 9101
+ 8662 9116
+ 8680 9105
+ 8679 9118
= 9119 8698
+ 8680 2600
+ 8680 1
+ 691 9122
= 9121 9123
+ 8717 1
+ 5 9125
= 8720 9126
all 9127
spec 34 8663 1617
spec 9128 2624 9129
spec 9124 8664 9130
refl 9117
law 9132
subst 9120 9116 9051 9131 9133
+ 8680 8698
+ 8679 9122
= 9135 9136
spec 9128 8662 9129
spec 9137 9101 9138
subst 9115 9117 9052 9134 9139
refl 9111
law 9141
subst 9114 9110 9052 9140 9142
+ 8680 8
+ 5 9122
= 9144 9145
spec 9128 1 9129
spec 9146 9102 9147
subst 9109 9111 9053 9143 9148
+ 8664 8792
+ 8663 9150
+ 9046 8795
+ 8680 9152
= 9153 9122
= 9152 1
+ 2624 112
+ 8662 9156
+ 1 9157
+ 253 9158
+ 691 127
+ 8679 9160
+ 5 9161
+ 4672 9162
= 9163 1
+ 253 9157
+ 1 9165
+ 4672 9161
+ 5 9167
= 9168 8
= 9167 1
+ 253 9156
+ 8662 9171
+ 4672 9160
+ 8679 9173
= 9174 8698
+ 4672 2600
+ 691 8713
= 9176 9177
+ 4834 8
+ 4834 1
+ 5 9180
= 9179 9181
all 9182
spec 34 253 1617
spec 9183 2624 9184
spec 9178 112 9185
refl 9172
law 9187
subst 9175 9171 9101 9186 9188
+ 4672 8698
+ 8679 8713
= 9190 9191
spec 9183 8662 9184
spec 9192 9156 9193
subst 9170 9172 9102 9189 9194
refl 9166
law 9196
subst 9169 9165 9102 9195 9197
+ 4672 8
+ 5 8713
= 9199 9200
spec 9183 1 9184
spec 9201 9157 9202
subst 9164 9166 9103 9198 9203
+ 112 8792
+ 253 9205
+ 127 8795
+ 4672 9207
= 9208 8713
= 9207 1
+ 112 8791
+ 1 9211
+ 127 8794
+ 5 9213
= 9214 8
= 9213 1
+ 112 2624
+ 8662 9217
+ 127 691
+ 8679 9219
= 9220 8698
= 128 8780
spec 15 112 1617
spec 9222 2624 9223
refl 9218
law 9225
subst 9221 9217 9156 9224 9226
+ 127 8698
+ 8679 128
= 9228 9229
+ 252 8
+ 5 1501
= 9231 9232
all 9233
spec 34 112 1617
spec 9234 8662 9235
spec 9230 2624 9236
subst 9216 9218 9157 9227 9237
refl 9212
law 9239
subst 9215 9211 9157 9238 9240
spec 9234 1 9235
spec 4178 8791 9242
subst 9210 9212 9158 9241 9243
refl 9206
law 9245
subst 9209 9205 9158 9244 9246
+ 9046 1
+ 4672 128
= 9248 9249
+ 4834 5
+ 9251 1
= 9252 9179
all 9253
spec 23 253 1617
spec 9254 112 9255
spec 9250 8792 9256
subst 9155 9206 9159 9247 9257
subst 9155 9159 9103 9204 9258
refl 9151
law 9260
subst 9154 9150 9103 9259 9261
+ 9047 1
+ 8680 9248
= 9263 9264
spec 8722 8664 8723
spec 9265 8792 9266
subst 9100 9151 9104 9262 9267
subst 9100 9104 9053 9149 9268
refl 9096
law 9270
subst 9099 9095 9053 9269 9271
+ 9048 1
+ 17 9263
= 9273 9274
spec 8734 8665 8735
spec 9275 8792 9276
subst 9050 9096 9054 9272 9277
subst 9050 9054 8669 9094 9278
+ 8666 8400
+ 9048 8653
= 9281 9273
= 8653 1
* 8784 1
* 8788 5
= 9285 1
* 8783 1
+ 55 9287
* 8787 5
+ 218 9289
= 9290 1
+ 1 9287
+ 5 9289
= 9293 8
= 9289 1
* 8661 1
+ 9296 3229
* 8678 5
* 395 5
+ 9298 9299
= 9300 1
+ 8662 3229
+ 8679 9299
= 9303 8698
* 395 1
= 9305 3910
spec 66 252 1617
spec 9306 1 9307
refl 9302
law 9309
subst 9304 3229 2624 9308 9310
+ 1 9299
= 9300 9312
= 9298 1
* 127 2624
* 252 691
= 9316 1
* 4047 252
* 253 1
* 5 3229
= 9319 9320
spec 85 127 4043
spec 9321 252 9322
* 3224 252
* 4058 395
= 9325 3910
= 3229 2624
spec 66 127 1617
spec 9327 1 9328
refl 9324
law 9330
subst 9326 3224 4047 9329 9331
= 1 9325
* 9299 1
* 395 59
= 9334 9335
all 9336
spec 86 127 1617
spec 9337 1 9338
spec 4061 252 9339
subst 9333 9324 9315 9340 9331
subst 9317 9324 9318 9332 9341
subst 9317 9318 8662 9323 9342
* 127 3229
* 252 9299
= 9345 3229
refl 9344
law 9347
subst 9346 3229 2624 9308 9348
* 8678 1
* 252 9305
= 9350 9351
spec 9337 252 9338
spec 9352 1 9353
subst 9314 9344 9315 9349 9354
subst 9314 9315 8662 9343 9355
refl 9297
law 9357
subst 9313 9296 8662 9356 9358
subst 9301 9302 8791 9311 9359
* 8787 1
+ 9350 9305
= 9361 9362
* 8946 1
* 8716 1
+ 9365 59
= 9364 9366
all 9367
spec 80 8661 1617
spec 9368 252 9369
spec 9363 1 9370
subst 9295 9297 8791 9360 9371
refl 9292
law 9373
subst 9294 9287 8791 9372 9374
+ 1 9289
= 9290 9376
spec 56 1 1617
refl 9288
law 9379
subst 9377 55 1 9378 9380
subst 9291 9292 8792 9375 9381
* 8788 1
+ 55 9361
= 9383 9384
spec 8996 8783 8997
spec 9385 1 9386
subst 9286 9288 8792 9382 9387
= 8653 64
subst 9389 7576 8784 9029 8656
subst 9283 9284 8792 9388 9390
refl 9280
law 9392
subst 9282 8400 8792 9391 9393
+ 1 8653
= 8659 9395
= 8650 1
= 8650 8780
= 8649 1
= 8649 70
refl 8643
law 9401
subst 9400 7576 8784 9029 9402
subst 9399 8818 8673 8863 9403
refl 8644
law 9405
subst 9398 8643 8673 9404 9406
subst 9397 8701 8666 8738 9407
+ 8644 8400
refl 9409
law 9410
subst 9396 8644 8666 9408 9411
subst 8660 9280 9045 9394 9412
subst 8660 9045 8669 9279 9413
subst 8660 8669 8637 9044 9414
subst 8652 8400 17 8658 9415
subst 8642 8644 395 8648 9416
mp 8638 8639 9417
intro 9418
mp 8635 1617 9419
intro 9420
gen 9421
mp 8629 1617 9422
intro 9423
dne 9424
mp 8626 1617 9425
intro 9426
gen 9427
mp 667 8621 9428
intro 9429
dne 9430
mp 1041 8615 9431
intro 9432
intro 9433
intro 9434
gen 9435
gen 9436
gen 9437
gen 9438
gen 9439
mp 1051 8608 9440
intro 9441
+ 3731 17
* 422 9443
+ 112 9444
= 9445 1
* 1 355
* 17 112
* 1 9448
* 112 112
* 17 9450
* 1 9451
+ 17 9448
+ 5 9453
+ 9452 9454
+ 9449 9455
+ 9447 9456
+ 64 9457
* 5 9443
+ 9459 112
* 9460 420
+ 9461 17
= 1 9462
= 9462 1
+ 9452 9453
+ 9449 9465
+ 9447 9466
+ 64 9467
+ 9468 5
* 5 5886
* 112 127
* 5 9471
* 127 127
* 112 9473
* 5 9474
+ 112 9471
+ 9475 9476
+ 9472 9477
+ 9470 9478
+ 1307 9479
+ 9480 17
= 9481 1
+ 9467 5
+ 64 9483
+ 9479 17
+ 1307 9485
+ 1307 1
= 9486 9487
= 9485 1
+ 9466 5
+ 9447 9490
+ 9478 17
+ 9470 9492
+ 9470 1
= 9493 9494
= 9492 1
+ 9465 5
+ 9449 9497
+ 9477 17
+ 9472 9499
+ 9472 1
= 9500 9501
= 9499 1
+ 9453 5
+ 9452 9504
+ 9476 17
+ 9475 9506
+ 9475 1
= 9507 9508
= 9506 1
+ 5 9448
+ 17 9511
+ 112 25
+ 17 113
= 9513 9514
spec 4179 5 4180
spec 9515 9448 9516
+ 9448 5
+ 17 9518
+ 9471 17
+ 112 9520
= 9521 113
+ 9471 1
+ 1 9471
= 9523 9524
spec 15 9448 1617
spec 9525 5 9526
refl 9519
law 9528
subst 9522 9518 9511 9527 9529
+ 9476 1
+ 112 9523
= 9531 9532
spec 4198 9448 4199
spec 9533 5 9534
subst 9510 9519 9512 9530 9535
subst 9510 9512 9454 9517 9536
refl 9505
law 9538
subst 9509 9504 9454 9537 9539
+ 9477 1
+ 9475 9531
= 9541 9542
* 252 252
* 127 9544
* 17 9545
+ 9546 5
+ 9547 1
+ 9546 8
= 9548 9549
all 9550
spec 23 9452 1617
spec 9551 9453 9552
spec 9543 5 9553
subst 9503 9505 9455 9540 9554
refl 9498
law 9556
subst 9502 9497 9455 9555 9557
+ 9478 1
+ 9472 9541
= 9559 9560
* 17 8661
+ 9562 5
+ 9563 1
+ 9562 8
= 9564 9565
all 9566
spec 23 9449 1617
spec 9567 9465 9568
spec 9561 5 9569
subst 9496 9498 9456 9558 9570
refl 9491
law 9572
subst 9495 9490 9456 9571 9573
+ 9479 1
+ 9470 9559
= 9575 9576
* 17 1219
+ 9578 5
+ 9579 1
+ 9578 8
= 9580 9581
all 9582
spec 23 9447 1617
spec 9583 9466 9584
spec 9577 5 9585
subst 9489 9491 9457 9574 9586
refl 9484
law 9588
subst 9488 9483 9457 9587 9589
+ 9480 1
+ 1307 9575
= 9591 9592
+ 9518 1
+ 9448 8
= 9594 9595
all 9596
spec 23 64 1617
spec 9597 9467 9598
spec 9593 5 9599
subst 9482 9484 9458 9590 9600
= 9462 42
= 9461 1
+ 9449 17
+ 64 9604
* 9605 4115
+ 9472 112
+ 1307 9607
* 9608 4171
= 9609 1
+ 64 9447
+ 9611 9466
+ 1307 9470
+ 9613 1
+ 1307 9494
= 9614 9615
spec 9597 9447 9598
spec 9616 9466 9617
* 64 4115
* 9604 4115
+ 9619 9620
* 1307 4171
* 9607 4171
+ 9622 9623
= 9624 1
+ 9611 9620
+ 9613 9623
= 9627 9614
= 9623 1
+ 9449 9452
+ 9630 9453
+ 9472 9475
+ 9632 1
+ 9472 9508
= 9633 9634
spec 9567 9452 9568
spec 9635 9453 9636
* 9449 4115
* 17 4115
+ 9638 9639
* 9472 4171
* 112 4171
+ 9641 9642
= 9643 1
+ 9630 9639
+ 9632 9642
= 9646 9633
= 9642 1
+ 8831 9448
* 112 51
+ 9650 9471
= 9651 9524
spec 53 17 1617
refl 9649
law 9654
subst 9652 8831 17 9653 9655
* 112 304
+ 9650 882
= 9657 9658
* 127 8
+ 3299 3224
= 9660 9661
all 9662
spec 74 17 1617
spec 9663 51 9664
spec 9659 112 9665
subst 9648 9649 9453 9656 9666
refl 9645
law 9668
subst 9647 9639 9453 9667 9669
+ 1 9642
= 9643 9671
= 9641 1
* 9449 51
* 9449 112
+ 9674 9675
* 9472 51
* 9472 127
+ 9677 9678
= 9679 1
+ 9449 9675
+ 9472 9678
= 9682 9501
= 9678 1
* 9448 112
* 1 9685
* 9471 127
* 5 9687
= 9688 59
* 9471 1
* 112 3224
= 9690 9691
all 4057
spec 86 17 1617
spec 9693 112 9694
spec 9692 112 9695
refl 9686
law 9697
subst 9689 9685 9451 9696 9698
* 9472 1
* 5 9690
= 9700 9701
spec 85 9448 4043
spec 9702 112 9703
subst 9684 9686 9452 9699 9704
refl 9681
law 9706
subst 9683 9675 9452 9705 9707
+ 1 9678
= 9679 9709
spec 53 9449 1617
refl 9676
law 9712
subst 9710 9674 9449 9711 9713
subst 9680 9681 9630 9708 9714
* 9472 304
+ 9677 9700
= 9716 9717
* 9562 8
* 9562 5
* 9562 1
+ 9720 9721
= 9719 9722
all 9723
spec 74 9449 1617
spec 9724 51 9725
spec 9718 112 9726
subst 9673 9676 9630 9715 9727
refl 9640
law 9729
subst 9672 9638 9630 9728 9730
subst 9644 9645 9631 9670 9731
* 9607 1
+ 9700 882
= 9733 9734
* 9563 1
+ 9721 59
= 9736 9737
all 9738
spec 80 9449 1617
spec 9739 17 9740
spec 9735 4115 9741
subst 9629 9640 9631 9732 9742
subst 9629 9631 9466 9637 9743
refl 9626
law 9745
subst 9628 9620 9466 9744 9746
+ 1 9623
= 9624 9748
= 9622 1
* 64 51
* 64 112
+ 9751 9752
* 1307 51
* 1307 127
+ 9754 9755
= 9756 1
+ 64 9752
+ 1307 9755
= 9759 9487
* 1307 1
* 5 70
= 9761 9762
spec 85 5 4043
spec 9763 112 9764
refl 9758
law 9766
subst 9760 9752 9447 9765 9767
+ 1 9755
= 9756 9769
spec 53 64 1617
refl 9753
law 9772
subst 9770 9751 64 9771 9773
subst 9757 9758 9611 9768 9774
* 1307 304
+ 9754 9761
= 9776 9777
* 9448 8
* 9448 5
* 9448 1
+ 9780 9781
= 9779 9782
all 9783
spec 74 64 1617
spec 9784 51 9785
spec 9778 112 9786
subst 9750 9753 9611 9775 9787
refl 9621
law 9789
subst 9749 9619 9611 9788 9790
subst 9625 9626 9612 9747 9791
* 9608 1
+ 9761 9733
= 9793 9794
* 9518 1
+ 9781 59
= 9796 9797
all 9798
spec 80 64 1617
spec 9799 9604 9800
spec 9795 4115 9801
subst 9610 9621 9612 9792 9802
subst 9610 9612 9468 9618 9803
* 9605 329
* 9608 420
= 9806 9793
= 420 1
spec 9222 51 9223
= 1 4183
= 4183 1
= 9007 193
add0 112
law 9813
refl 4150
law 9815
subst 9812 3857 112 9814 9816
addS 112 0
law 9818
subst 9811 4150 329 9817 9819
refl 4146
law 9821
subst 9810 4146 329 9820 9822
subst 9808 4146 4115 9809 9823
refl 9805
law 9825
subst 9807 329 4115 9824 9826
* 1 420
= 9461 9828
= 9460 1
+ 64 9449
+ 9831 17
+ 1307 9472
+ 9833 1
+ 1307 9501
= 9834 9835
spec 9597 9449 9598
spec 9836 17 9837
= 9460 4142
= 9459 1
* 1 9511
* 5 25
+ 1307 59
= 9842 9843
spec 73 5 8881
spec 9844 9448 9845
= 9459 59
= 9443 1
= 9443 42
spec 4048 17 4049
refl 1020
law 9851
subst 9849 934 9448 9850 9852
subst 9848 9518 9511 9527 9853
refl 1023
law 9855
subst 9847 1020 9511 9854 9856
subst 9840 9841 9831 9846 9857
refl 1024
law 9859
subst 9839 1023 9831 9858 9860
subst 9830 9832 9605 9838 9861
refl 1025
law 9863
subst 9829 1024 9605 9862 9864
subst 9603 9805 9606 9827 9865
subst 9603 9606 9468 9804 9866
refl 1026
law 9868
subst 9602 1025 9468 9867 9869
subst 9464 9469 9458 9601 9870
subst 9463 1026 9458 9871 9869
+ 9452 9511
+ 9449 9873
+ 9447 9874
+ 64 9875
+ 17 9876
+ 17 9471
+ 9475 9878
+ 9472 9879
+ 9470 9880
+ 1307 9881
+ 112 9882
= 9883 1
+ 17 9875
+ 64 9885
+ 112 9881
+ 1307 9887
= 9888 9487
= 9887 1
+ 17 9874
+ 9447 9891
+ 112 9880
+ 9470 9893
= 9894 9494
= 9893 1
+ 17 9873
+ 9449 9897
+ 112 9879
+ 9472 9899
= 9900 9501
= 9899 1
+ 9452 9512
+ 112 9878
+ 9475 9904
= 9905 9508
refl 9903
law 9907
subst 9906 9512 9454 9517 9908
+ 112 9508
+ 9475 113
= 9910 9911
spec 4179 9452 4180
spec 9912 9511 9913
subst 9902 9903 9455 9909 9914
refl 9898
law 9916
subst 9901 9897 9455 9915 9917
+ 112 9501
+ 9472 113
= 9919 9920
spec 4179 9449 4180
spec 9921 9873 9922
subst 9896 9898 9456 9918 9923
refl 9892
law 9925
subst 9895 9891 9456 9924 9926
+ 112 9494
+ 9470 113
= 9928 9929
spec 4179 9447 4180
spec 9930 9874 9931
subst 9890 9892 9457 9927 9932
refl 9886
law 9934
subst 9889 9885 9457 9933 9935
+ 112 9487
+ 1307 113
= 9937 9938
spec 4179 64 4180
spec 9939 9875 9940
subst 9884 9886 9458 9936 9941
= 9445 113
= 9444 1
+ 1 798
+ 51 9945
* 9946 9511
+ 5 452
+ 51 9948
* 9949 9878
= 9950 1
+ 9447 9630
+ 64 9952
+ 9511 9953
+ 9470 9632
+ 1307 9955
+ 9878 9956
= 9957 1
+ 9452 9448
+ 9449 9959
+ 9447 9960
+ 64 9961
+ 5 9962
+ 9475 9471
+ 9472 9964
+ 9470 9965
+ 1307 9966
+ 17 9967
= 9968 1
+ 5 9961
+ 64 9970
+ 17 9966
+ 1307 9972
= 9973 9487
= 9972 1
+ 5 9960
+ 9447 9976
+ 17 9965
+ 9470 9978
= 9979 9494
= 9978 1
+ 5 9959
+ 9449 9982
+ 17 9964
+ 9472 9984
= 9985 9501
+ 17 9508
+ 9475 25
= 9987 9988
spec 9076 9452 9077
spec 9989 9448 9990
refl 9983
law 9992
subst 9986 9982 9873 9991 9993
+ 17 9501
+ 9472 25
= 9995 9996
spec 9076 9449 9077
spec 9997 9959 9998
subst 9981 9983 9874 9994 9999
refl 9977
law 10001
subst 9980 9976 9874 10000 10002
+ 17 9494
+ 9470 25
= 10004 10005
spec 9076 9447 9077
spec 10006 9960 10007
subst 9975 9977 9875 10003 10008
refl 9971
law 10010
subst 9974 9970 9875 10009 10011
+ 17 9487
+ 1307 25
= 10013 10014
spec 9076 64 9077
spec 10015 9961 10016
subst 9969 9971 9876 10012 10017
+ 9448 9953
+ 5 10019
+ 9471 9956
+ 17 10021
= 10022 25
= 10021 1
+ 9448 9952
+ 64 10025
+ 9471 9955
+ 1307 10027
= 10028 9487
= 10027 1
+ 9448 9630
+ 9447 10031
+ 9471 9632
+ 9470 10033
= 10034 9494
= 10033 1
+ 9448 9452
+ 9449 10037
+ 9471 9475
+ 9472 10039
= 10040 9501
spec 9525 9452 9526
refl 10038
law 10043
subst 10041 10037 9959 10042 10044
+ 9471 9501
+ 9472 9523
= 10046 10047
+ 8661 8
+ 8661 1
+ 5 10050
= 10049 10051
all 10052
spec 34 9448 1617
spec 10053 9449 10054
spec 10048 9452 10055
subst 10036 10038 9960 10045 10056
refl 10032
law 10058
subst 10035 10031 9960 10057 10059
+ 9471 9494
+ 9470 9523
= 10061 10062
spec 10053 9447 10054
spec 10063 9630 10064
subst 10030 10032 9961 10060 10065
refl 10026
law 10067
subst 10029 10025 9961 10066 10068
+ 9471 9487
+ 1307 9523
= 10070 10071
spec 10053 64 10054
spec 10072 9952 10073
subst 10024 10026 9962 10069 10074
refl 10020
law 10076
subst 10023 10019 9962 10075 10077
+ 9878 1
+ 17 9523
= 10079 10080
spec 8734 9448 8735
spec 10081 9953 10082
subst 9958 10020 9963 10078 10083
subst 9958 9963 9876 10018 10084
* 51 9511
* 9945 9511
+ 10086 10087
* 51 9878
* 9948 9878
+ 10089 10090
= 10091 1
+ 9511 10087
+ 9878 10090
= 10094 10079
= 10090 1
+ 9447 9452
+ 9831 10097
+ 9470 9475
+ 9833 10099
= 10100 1
+ 9449 10097
+ 64 10102
+ 9472 10099
+ 1307 10104
= 10105 9487
+ 9472 9494
+ 9470 9501
= 10107 10108
+ 9562 1
+ 5 10110
= 9565 10111
all 10112
spec 34 9449 1617
spec 10113 9447 10114
spec 10109 9452 10115
refl 10103
law 10117
subst 10106 10102 9952 10116 10118
spec 9836 10097 9837
subst 10101 10103 9953 10119 10120
* 798 9511
+ 9841 10122
* 5 9878
* 452 9878
+ 10124 10125
= 10126 1
+ 9831 10122
+ 9833 10125
= 10129 9834
= 10125 1
* 798 5
* 798 9448
+ 10132 10133
* 452 17
* 452 9471
+ 10135 10136
= 10137 1
+ 9447 10133
+ 9470 10136
= 10140 9494
= 10136 1
* 112 9448
* 1 10143
* 127 9471
* 5 10145
= 10146 59
= 10145 1
* 934 112
* 3731 127
= 10150 4047
refl 10149
law 10152
subst 10151 934 9448 9850 10153
= 1 10150
* 3731 1
* 127 882
= 10156 10157
spec 4062 17 4063
spec 10158 112 10159
subst 10155 10149 10143 10160 10153
subst 10148 10149 9685 10154 10161
subst 10148 9685 9451 9696 10162
refl 10144
law 10164
subst 10147 10143 9451 10163 10165
spec 4042 9448 4044
subst 10142 10144 9452 10166 10167
refl 10139
law 10169
subst 10141 10133 9452 10168 10170
+ 1 10136
= 10137 10172
= 10135 1
* 1 148
* 5 146
= 10176 59
spec 4048 5 4049
refl 10175
law 10179
subst 10177 148 355 10178 10180
spec 4042 5 4044
subst 10174 10175 9447 10181 10182
refl 10134
law 10184
subst 10173 10132 9447 10183 10185
subst 10138 10139 10097 10171 10186
* 452 25
+ 10135 4040
= 10188 10189
* 5457 8
* 5457 5
* 5457 1
+ 10192 10193
= 10191 10194
all 10195
spec 74 798 1617
spec 10196 5 10197
spec 10190 9448 10198
subst 10131 10134 10097 10187 10199
refl 10128
law 10201
subst 10130 10122 10097 10200 10202
+ 1 10125
= 10126 10204
refl 10123
law 10206
subst 10205 9841 9831 9846 10207
subst 10127 10128 10098 10203 10208
* 9948 1
+ 59 4040
= 10210 10211
spec 79 798 8907
spec 10212 9511 10213
subst 10096 10123 10098 10209 10214
subst 10096 10098 9953 10121 10215
refl 10093
law 10217
subst 10095 10087 9953 10216 10218
+ 1 10090
= 10091 10220
= 10089 1
* 51 9448
+ 218 10223
* 51 9471
+ 6051 10225
= 10226 1
+ 5 10223
+ 17 10225
= 10229 25
spec 56 9448 1617
refl 10228
law 10232
subst 10230 10223 9448 10231 10233
+ 1 10225
= 10226 10235
spec 56 5 1617
refl 10224
law 10238
subst 10236 218 5 10237 10239
subst 10227 10228 9511 10234 10240
* 51 25
+ 6051 55
= 10242 10243
* 51 8
+ 218 55
= 10245 10246
all 10247
spec 74 51 1617
spec 10248 5 10249
spec 10244 9448 10250
subst 10222 10224 9511 10241 10251
refl 10088
law 10253
subst 10221 10086 9511 10252 10254
subst 10092 10093 9954 10219 10255
* 9949 1
+ 55 10210
= 10257 10258
spec 8996 9945 8997
spec 10259 9511 10260
subst 9951 10088 9954 10256 10261
subst 9951 9954 9876 10085 10262
* 9946 1020
* 9949 9443
= 10265 10257
refl 10264
law 10267
subst 10266 1020 9511 9854 10268
* 1 9443
= 9444 10270
= 422 1
+ 9945 51
+ 9948 51
= 10274 1
+ 51 798
+ 1 10276
+ 5 304
+ 51 8
= 10278 10279
spec 34 1 1617
spec 33 51 10281
spec 10280 798 10282
+ 798 51
+ 1 10284
+ 452 51
+ 5 10286
= 10287 8
+ 1 452
= 5452 10289
spec 15 798 1617
spec 10290 51 10291
refl 10285
law 10293
subst 10288 10284 10276 10292 10294
+ 9948 1
+ 5 5452
= 10296 10297
spec 22 798 8776
spec 10298 51 10299
subst 10275 10285 10277 10295 10300
subst 10275 10277 9946 10283 10301
s 9945
= 1 10274
+ 9945 0
s 10305
+ 9948 0
s 10307
= 10308 193
add0 9945
law 10310
refl 10306
law 10312
subst 10309 10305 9945 10311 10313
addS 9945 0
law 10315
subst 10275 10306 10303 10314 10316
refl 10273
law 10318
subst 10304 10273 10303 10317 10319
= 422 193
= 421 1
* 4115 1
* 4171 5
= 10324 1
+ 55 882
+ 218 3299
= 10327 1
+ 1 882
+ 5 3299
= 10330 8
refl 10329
law 10332
subst 10331 882 798 4050 10333
+ 1 3299
= 10327 10335
refl 10326
law 10337
subst 10336 55 1 9378 10338
subst 10328 10329 9945 10334 10339
* 4171 1
+ 55 3224
= 10341 10342
spec 8996 112 8997
spec 10343 1 10344
subst 10325 10326 9945 10340 10345
= 421 64
refl 616
law 10348
subst 10347 329 4115 9824 10349
subst 10322 10323 9945 10346 10350
refl 1019
law 10352
subst 10321 616 9945 10351 10353
subst 10272 10303 10273 10320 10354
subst 10272 10273 9946 10302 10355
refl 1021
law 10357
subst 10271 1019 9946 10356 10358
subst 9944 10264 9947 10269 10359
subst 9944 9947 9876 10263 10360
refl 1022
law 10362
subst 9943 1021 9876 10361 10363
subst 9446 9877 9458 9942 10364
subst 9446 9458 1026 9872 10365
gen 10366
gen 10367
gen 10368
gen 10369
mp 1031 9442 10370
intro 10371
imp 1000 8177
all 10373
imp 10374 89
all 10375
imp 10376 89
imp 204 10377
all 10378
spec 10378 1 1617
spec 92 1 1617
mp 92 10380 10381
intro 10382
imp 628 8177
all 10384
imp 10385 89
all 10386
imp 10387 89
imp 292 10388
imp 10378 10389
all 10390
= 7 0
imp 10392 89
all 10393
imp 10394 89
imp 10395 1009
all 10396
imp 10397 89
all 10398
imp 10399 89
imp 97 10400
ind 10378
* 6 112
s 10403
* 10404 1
* 238 0
s 10406
= 10405 10407
imp 10408 89
all 10409
imp 10410 89
imp 10395 10411
all 10412
spec 10398 0 1617
spec 181 1 1617
imp 97 186
imp 236 10416
imp 108 1616
imp 1582 10418
all 10419
spec 125 193 1617
spec 10420 0 10421
spec 10417 1 10422
mp 10395 10423 1617
mp 97 10424 4925
mp 180 10415 10425
intro 10426
dne 10427
intro 10428
gen 10429
mp 10413 10414 10430
intro 10431
intro 10432
mp 10401 10402 10433
spec 8113 5 8114
mp 102 10435 8116
mp 292 10436 1617
mp 204 1617 10437
= 7 420
imp 10439 89
all 10440
imp 10441 89
* 7607 17
s 10443
= 8187 10444
imp 10445 89
all 10446
imp 10447 89
imp 10442 10448
all 10449
imp 10450 89
all 10451
imp 10452 89
* 961 5
= 10454 8401
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
= 113 112
imp 10461 89
all 10462
imp 10463 89
* 1071 5
= 10465 8413
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 5059 10472
imp 8343 10473
imp 7605 10474
imp 1487 10475
imp 1742 7651
imp 308 10477
all 10478
* 1148 5
s 8439
= 10480 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 292 10488
imp 2258 10489
imp 10479 10490
imp 1797 10491
all 10492
= 59 400
imp 10494 89
all 10495
imp 10496 89
imp 562 10497
imp 308 10498
all 10499
* 1180 5
* 6861 1
s 10502
= 10501 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 292 10510
imp 956 10511
imp 10500 10512
imp 1839 10513
all 10514
all 10515
spec 977 112 1617
spec 10516 17 10517
spec 10493 17 10518
spec 10476 5 10519
mp 945 10520 1617
mp 952 10521 1617
spec 92 17 1617
mp 10464 10522 10523
mp 1201 10524 1617
= 7 531
imp 10526 89
all 10527
imp 10528 89
* 8544 17
s 10530
= 8576 10531
imp 10532 89
all 10533
imp 10534 89
imp 10529 10535
all 10536
imp 10537 89
all 10538
imp 10539 89
= 7 748
imp 10541 89
all 10542
imp 10543 89
* 7863 1
* 7894 17
s 10546
= 10545 10547
imp 10548 89
all 10549
imp 10550 89
imp 10544 10551
all 10552
imp 10553 89
all 10554
imp 10555 89
* 127 10531
+ 10557 17
* 8544 10558
s 10559
= 8576 10560
imp 10561 89
all 10562
imp 10563 89
imp 10529 10564
all 10565
* 17 8401
+ 10567 1
spec 10554 10568 1617
* 1180 1
= 10570 5
imp 10571 89
all 10572
imp 10573 89
s 8653
* 8241 10575
* 112 10575
+ 10577 5
* 7607 10578
s 10579
= 1 10560
* 8544 1
s 10582
* 127 10583
+ 10584 1
* 8544 10585
s 10586
* 8546 10583
= 10587 10588
* 7894 1
s 10590
* 5 10591
+ 10592 1
* 7894 10593
s 10594
* 7894 5
s 10596
* 10597 10591
= 10595 10598
all 10599
spec 988 7607 1617
spec 10600 112 10601
spec 10589 5 10602
refl 10580
law 10604
subst 10581 10580 10576 10603 10605
= 1 127
imp 10607 89
* 8546 10531
= 8576 10609
imp 10610 89
all 10611
imp 10612 89
* 7894 252
s 10614
= 10570 10615
imp 10616 89
all 10617
imp 10618 89
* 10615 5
= 10570 10620
imp 10621 89
all 10622
imp 10623 89
imp 10619 10624
= 8496 17
imp 10626 89
all 10627
imp 10628 89
= 8496 69
imp 10630 89
all 10631
imp 10632 89
imp 10629 10633
all 10634
* 193 395
s 10636
spec 893 10637 1617
spec 10635 8241 10638
spec 10625 10575 10639
= 7 252
imp 10641 89
all 10642
imp 10643 89
= 10545 10615
imp 10645 89
all 10646
imp 10647 89
imp 8573 10648
spec 10649 1 1617
spec 210 1 1617
spec 209 127 10651
spec 896 1 1617
spec 895 127 10653
mp 10529 10654 1617
mp 1556 10652 10655
mp 10608 10656 1617
mp 10644 10650 10657
mp 8580 10640 10658
mp 10613 1617 10659
intro 10660
* 7894 112
s 10662
* 10615 10663
= 10545 10664
imp 10665 89
all 10666
imp 10667 89
subst 1952 1 127 1617 2016
* 748 400
s 10670
* 10671 1
= 10672 5
imp 10673 89
all 10674
imp 10675 89
* 10575 8241
= 1 10609
* 8546 1
* 1 8546
= 10679 10680
spec 66 8241 1617
spec 10681 10575 10682
refl 10576
law 10684
subst 10678 10576 10677 10683 10685
* 6831 1
= 10687 10531
imp 10688 89
all 10689
imp 10690 89
= 10672 10663
imp 10692 89
all 10693
imp 10694 89
* 10663 5
= 10672 10696
imp 10697 89
all 10698
imp 10699 89
imp 10695 10700
* 1802 511
s 10702
* 10703 1
= 10704 17
imp 10705 89
all 10706
imp 10707 89
= 10704 69
imp 10709 89
all 10710
imp 10711 89
imp 10708 10712
all 10713
spec 893 6802 1617
spec 10714 10575 10715
spec 10701 8241 10716
* 6802 17
= 10718 10575
spec 10689 17 1617
mp 10719 10720 1617
intro 10721
mp 10691 10717 10722
subst 10676 10677 10576 10686 10723
subst 10668 127 1 10669 10724
mp 10613 1617 10725
intro 10726
mp 10608 10661 10727
intro 10728
dne 10729
subst 10574 10576 10580 10606 10730
intro 10731
gen 10732
mp 10566 10569 10733
intro 10734
mp 10556 1617 10735
intro 10736
gen 10737
mp 10457 1617 10738
intro 10739
dne 10740
mp 10540 1617 10741
intro 10742
gen 10743
mp 10460 10525 10744
intro 10745
dne 10746
mp 10453 1617 10747
intro 10748
gen 10749
mp 10376 10438 10750
intro 10751
dne 10752
intro 10753
intro 10754
gen 10755
mp 10391 10434 10756
mp 10379 10383 10757
intro 10758
intro 10759
gen 10760
gen 10761
mp 1018 10372 10762
intro 10763
s 148
* 17 10765
+ 10766 5
* 112 10767
s 10768
= 10769 1
* 17 17
* 5 10771
* 1 10772
+ 4804 1307
+ 10773 10774
+ 51 10775
s 934
* 10777 10765
= 1 10778
= 10778 1
+ 51 1307
+ 51 4804
* 10781 10782
+ 51 9448
+ 51 355
* 10784 10785
= 10786 1
+ 10773 1307
+ 10782 10788
* 5 9451
+ 10790 9448
+ 10785 10791
= 10792 1
+ 4804 10788
+ 51 10794
+ 355 10791
+ 51 10796
= 10797 304
+ 10790 1
+ 355 10799
+ 355 1
+ 10790 10801
= 10800 10802
+ 5886 8
+ 5886 1
+ 5 10805
= 10804 10806
all 10807
spec 34 4804 1617
spec 10808 10773 10809
spec 10803 1307 10810
refl 10795
law 10812
subst 10798 10794 10775 10811 10813
+ 10785 1
+ 51 10801
= 10815 10816
+ 8992 1
= 10818 10279
all 10819
spec 23 51 1617
spec 10820 4804 10821
spec 10817 10788 10822
subst 10793 10795 10776 10814 10823
* 51 10782
* 1307 10782
+ 10825 10826
* 51 10785
* 9448 10785
+ 10828 10829
= 10830 1
+ 10782 10826
+ 10785 10829
= 10833 10815
= 10829 1
+ 1307 10773
+ 9448 1
+ 1 9448
= 10837 10838
spec 15 1307 1617
spec 10839 10773 10840
* 1307 4804
+ 9754 10842
* 9448 51
* 9448 355
+ 10844 10845
= 10846 1
+ 1307 10842
+ 9448 10845
= 10849 10837
= 10845 1
* 1 10771
* 5 10852
* 5 9450
* 17 10854
= 10855 1
* 64 10771
spec 9763 10771 9764
* 59 10771
* 69 9450
* 1 9450
= 10860 10861
= 70 4804
spec 66 5 1617
spec 10863 1 10864
refl 10859
law 10866
subst 10862 59 64 10865 10867
= 1 10860
* 148 1
* 112 59
= 10870 10871
all 10872
spec 86 5 1617
spec 10873 1 10874
spec 84 10771 10875
subst 10869 10859 10853 10876 10867
subst 10856 10859 10857 10868 10877
subst 10856 10857 10773 10858 10878
* 17 4804
* 5 10880
* 112 355
* 17 10882
= 10883 70
= 10882 1
* 4804 17
* 355 1
* 5 882
= 10887 10888
spec 85 17 4043
spec 10889 17 10890
* 70 17
* 148 112
= 10893 798
= 882 798
spec 66 17 1617
spec 10895 1 10896
refl 10892
law 10898
subst 10894 70 4804 10897 10899
= 1 10893
spec 9693 1 9694
spec 10872 17 10902
subst 10901 10892 10880 10903 10899
subst 10885 10892 10886 10900 10904
subst 10885 10886 10852 10891 10905
refl 10881
law 10907
subst 10884 10880 10852 10906 10908
* 17 882
= 9781 10910
spec 10873 17 10874
spec 10911 4804 10912
subst 10851 10881 10853 10909 10913
subst 10851 10853 10773 10879 10914
refl 10848
law 10916
subst 10850 10842 10773 10915 10917
+ 1 10845
= 10846 10919
spec 53 1307 1617
refl 10843
law 10922
subst 10920 9754 1307 10921 10923
subst 10847 10848 10836 10918 10924
* 9448 304
+ 10844 9781
= 10926 10927
* 9471 8
* 9471 5
+ 10930 9690
= 10929 10931
all 10932
spec 74 1307 1617
spec 10933 51 10934
spec 10928 4804 10935
subst 10835 10843 10836 10925 10936
subst 10835 10836 10788 10841 10937
refl 10832
law 10939
subst 10834 10826 10788 10938 10940
+ 1 10829
= 10830 10942
= 10828 1
* 51 51
* 51 4804
+ 10945 10946
* 51 355
+ 10945 10948
= 10949 1
+ 51 10946
+ 51 10948
= 10952 304
spec 56 4804 1617
refl 10951
law 10955
subst 10953 10946 4804 10954 10956
+ 1 10948
= 10949 10958
spec 56 51 1617
refl 10947
law 10961
subst 10959 10945 51 10960 10962
subst 10950 10951 10782 10957 10963
* 51 304
+ 10945 55
= 10965 10966
spec 10248 51 10249
spec 10967 4804 10968
subst 10944 10947 10782 10964 10969
refl 10827
law 10971
subst 10943 10825 10782 10970 10972
subst 10831 10832 10789 10941 10973
* 10784 1
+ 55 9781
= 10975 10976
spec 8996 1307 8997
spec 10977 10782 10978
subst 10787 10827 10789 10974 10979
subst 10787 10789 10776 10824 10980
* 10781 979
* 10784 10765
= 10983 10975
= 10765 1
+ 4804 51
+ 1 355
= 10801 10987
spec 15 4804 1617
spec 10988 51 10989
s 4804
+ 355 51
= 1 10992
= 10992 1
+ 4804 0
s 10995
+ 355 0
s 10997
= 10998 193
add0 4804
law 11000
refl 10996
law 11002
subst 10999 10995 4804 11001 11003
addS 4804 0
law 11005
subst 10994 10996 10991 11004 11006
refl 10986
law 11008
subst 10993 10986 10991 11007 11009
= 10765 193
refl 979
law 11012
subst 11011 70 4804 10897 11013
subst 10985 10991 10986 11010 11014
subst 10985 10986 10782 10990 11015
refl 10982
law 11017
subst 10984 979 10782 11016 11018
* 1 10765
= 10778 11020
= 10777 1
+ 1307 51
spec 10839 51 10840
s 1307
+ 9448 51
= 1 11026
= 11026 1
+ 1307 0
s 11029
+ 9448 0
s 11031
= 11032 193
add0 1307
law 11034
refl 11030
law 11036
subst 11033 11029 1307 11035 11037
addS 1307 0
law 11039
subst 11028 11030 11025 11038 11040
refl 11023
law 11042
subst 11027 11023 11025 11041 11043
= 10777 193
spec 10895 5 10896
refl 984
law 11047
subst 11045 69 1307 11046 11048
subst 11022 11025 11023 11044 11049
subst 11022 11023 10781 11024 11050
refl 985
law 11052
subst 11021 984 10781 11051 11053
subst 10780 10982 10783 11019 11054
subst 10780 10783 10776 10981 11055
subst 10779 985 10776 11056 11053
+ 10775 51
+ 355 9448
+ 10790 11059
+ 11060 51
= 11061 1
+ 51 10774
+ 10773 11063
+ 10790 304
+ 51 10799
= 11065 11066
* 17 9474
+ 11068 8
+ 11068 1
+ 5 11070
= 11069 11071
all 11072
spec 34 10773 1617
spec 11073 51 11074
spec 11067 10774 11075
+ 10774 51
+ 10773 11077
+ 11059 51
+ 10790 11079
= 11080 10799
= 11079 1
+ 4804 10781
+ 355 304
= 11084 10816
spec 10808 51 10809
spec 11085 1307 11086
+ 4804 11023
+ 355 11026
= 11089 10801
refl 11088
law 11091
subst 11090 11023 10781 11024 11092
+ 11059 1
+ 355 10837
= 11094 11095
+ 5886 5
+ 11097 1
= 11098 10804
all 11099
spec 23 4804 1617
spec 11100 1307 11101
spec 11096 51 11102
subst 11082 11088 11083 11093 11103
subst 11082 11083 11063 11087 11104
refl 11078
law 11106
subst 11081 11077 11063 11105 11107
+ 11060 1
+ 10790 11094
= 11109 11110
+ 11068 5
+ 11112 1
= 11113 11069
all 11114
spec 23 10773 1617
spec 11115 10774 11116
spec 11111 51 11117
subst 11062 11078 11064 11108 11118
subst 11062 11064 10776 11076 11119
s 10775
= 1 11061
+ 10775 0
s 11123
+ 11060 0
s 11125
= 11126 193
add0 10775
law 11128
refl 11124
law 11130
subst 11127 11123 10775 11129 11131
addS 10775 0
law 11133
subst 11062 11124 11121 11132 11134
refl 11058
law 11136
subst 11122 11058 11121 11135 11137
= 10769 193
= 10768 1
* 1 1307
+ 11141 5
+ 1 11142
* 17 11143
* 5 9448
+ 11145 17
+ 5 11146
* 112 11147
= 11148 1
* 17 11142
+ 70 11150
* 112 11146
+ 148 11152
= 11153 1
+ 4804 11150
+ 355 11152
= 11156 10801
= 11152 1
* 17 11141
+ 11159 69
* 112 11145
+ 11161 934
= 11162 1
+ 10773 69
+ 10790 934
= 11165 10799
refl 11164
law 11167
subst 11166 69 1307 11046 11168
+ 1 934
= 11162 11170
= 11161 1
* 17 1307
* 1 11173
* 5 10143
= 11175 59
= 10143 1
* 1307 17
spec 10911 17 10912
* 69 17
= 10149 798
refl 11180
law 11182
subst 11181 69 1307 11046 11183
= 1 10149
* 934 1
* 112 70
= 11186 11187
spec 9693 5 9694
spec 11188 17 11189
subst 11185 11180 11173 11190 11183
subst 11177 11180 11178 11184 11191
subst 11177 11178 10772 11179 11192
refl 11174
law 11194
subst 11176 11173 10772 11193 11195
* 4804 1307
spec 10889 1307 10890
* 70 1307
* 148 9448
= 11200 9449
refl 11199
law 11202
subst 11201 70 4804 10897 11203
= 1 11200
spec 10872 1307 10902
subst 11205 11199 11159 11206 11203
subst 11172 11199 11197 11204 11207
subst 11172 11197 11174 11198 11208
subst 11172 11174 10773 11196 11209
refl 11160
law 11211
subst 11171 11159 10773 11210 11212
subst 11163 11164 10788 11169 11213
+ 11145 1
* 112 11215
+ 11161 882
= 11216 11217
spec 9663 11141 9664
spec 11218 5 11219
subst 11158 11160 10788 11214 11220
refl 11155
law 11222
subst 11157 11150 10788 11221 11223
+ 1 11152
= 11153 11225
refl 11151
law 11227
subst 11226 70 4804 10897 11228
subst 11154 11155 10794 11224 11229
spec 9663 1 9664
spec 8844 11142 11231
subst 11149 11151 10794 11230 11232
subst 11149 10794 10775 10811 11233
= 10768 882
= 10767 1
+ 11142 1
+ 11146 5
= 11238 1
+ 11141 13
+ 11145 8
+ 5 11215
= 11241 11242
* 17 9471
+ 11244 8
+ 11244 1
+ 5 11246
= 11245 11247
all 11248
spec 34 11141 1617
spec 11249 1 11250
spec 11243 5 11251
+ 11141 8
+ 11145 18
= 11254 11215
refl 11253
law 11256
subst 11255 8 13 9034 11257
+ 11146 1
+ 11145 25
= 11259 11260
+ 11244 5
+ 11262 1
= 11263 11245
all 11264
spec 23 11141 1617
spec 11265 5 11266
spec 11261 1 11267
subst 11239 11253 11240 11258 11268
subst 11239 11240 11143 11252 11269
= 10767 13
= 10766 1
* 5 10782
* 17 10785
= 11274 1
+ 5 11141
spec 8150 11141 8151
* 5 4804
+ 8828 11278
* 17 355
+ 8831 11280
= 11281 1
+ 5 11278
+ 17 11280
= 11284 25
= 11280 1
* 64 17
spec 9763 17 9764
* 59 17
* 69 112
= 11290 798
refl 11289
law 11292
subst 11291 59 64 10865 11293
= 1 11290
spec 84 17 10875
subst 11295 11289 11278 11296 11293
subst 11286 11289 11287 11294 11297
subst 11286 11287 11141 11288 11298
refl 11283
law 11300
subst 11285 11278 11141 11299 11301
+ 1 11280
= 11281 11303
refl 11279
law 11305
subst 11304 8828 5 3824 11306
subst 11282 11283 11276 11302 11307
spec 8860 4804 8861
subst 11275 11279 11276 11308 11309
subst 11275 11276 11142 11277 11310
= 10766 70
refl 980
law 11313
subst 11312 979 10782 11016 11314
subst 11272 11273 11142 11311 11315
refl 981
law 11317
subst 11271 980 11142 11316 11318
subst 11236 11237 11143 11270 11319
refl 982
law 11321
subst 11235 981 11143 11320 11322
subst 11140 11144 10775 11234 11323
refl 983
law 11325
subst 11139 982 10775 11324 11326
subst 10770 11121 11058 11138 11327
subst 10770 11058 10776 11120 11328
subst 10770 10776 985 11057 11329
gen 11330
gen 11331
gen 11332
mp 989 10764 11333
intro 11334
* 6152 5
* 6802 1
s 11337
= 11336 11338
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
= 58 252
imp 11346 89
all 11347
spec 7604 193 1617
spec 483 1 1617
mp 483 11349 11350
imp 1117 186
imp 1768 11352
spec 10420 17 10421
spec 11353 112 11354
+ 193 5
= 11356 17
spec 998 5 1617
+ 6 17
= 11359 1
+ 51 13
+ 168 5
= 1 11362
= 11362 1
+ 4113 5
= 11365 1
+ 51 18
= 11367 304
refl 10279
law 11369
subst 11368 8 13 9034 11370
+ 4113 1
+ 51 25
= 11372 11373
spec 10820 5 10821
spec 11374 1 11375
subst 11366 10279 11361 11371 11376
= 11362 13
= 168 1
+ 5 51
spec 8150 51 8151
= 1 4141
= 4141 1
+ 5 0
s 11384
= 4149 193
add0 5
law 11387
refl 11385
law 11389
subst 11386 11384 5 11388 11390
addS 5 0
law 11392
subst 11383 11385 6 11391 11393
refl 11380
law 11395
subst 11382 11380 6 11394 11396
subst 11379 11380 8992 11381 11397
refl 7
law 11399
subst 11378 6 8992 11398 11400
subst 11364 10818 11361 11377 11401
subst 11363 7 11361 11402 11400
+ 304 5
spec 10820 1 10821
spec 10819 5 11405
= 11359 42
= 6 1
+ 1 51
spec 15 1 1617
spec 14 51 11410
= 1 11380
= 11380 1
+ 1 0
s 11414
= 11385 193
add0 1
law 11417
refl 11415
law 11419
subst 11416 11414 1 11418 11420
addS 1 0
law 11422
subst 11413 11415 193 11421 11423
refl 11409
law 11425
subst 11412 11409 193 11424 11426
subst 11408 11409 304 11411 11427
refl 11356
law 11429
subst 11407 193 304 11428 11430
subst 11360 11404 11361 11406 11431
subst 11360 11361 7 11403 11432
subst 11360 7 17 1617 11433
mp 11357 11358 11434
intro 11435
mp 1000 11355 11436
mp 2153 11437 1617
mp 5059 11351 11438
* 7745 5
s 10687
= 11440 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
* 6152 1
* 6151 6151
* 6151 11450
s 11451
= 11449 11452
imp 11453 89
all 11454
= 304 6151
imp 11456 89
all 11457
imp 11458 89
spec 932 957 1617
= 304 421
imp 11461 89
all 11462
imp 11463 89
imp 308 11464
imp 8347 11465
spec 816 168 1617
spec 11466 252 11467
mp 5309 11468 8378
mp 1797 11469 1617
mp 11459 11460 11470
* 531 400
s 11472
* 11473 5
s 10672
= 11474 11475
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
* 420 17
* 420 7744
* 11483 11484
+ 11485 5
* 7745 11486
= 11487 11441
imp 11488 89
all 11489
imp 11490 89
* 329 6151
* 1973 11492
+ 11493 1
spec 11480 11494 1617
* 6152 11494
* 6802 11493
s 11497
= 11496 11498
spec 11489 11493 1617
= 11487 1
* 6152 11493
+ 11502 11449
* 7745 11485
+ 11504 11440
= 11505 1
+ 11502 11452
* 7744 7744
* 7744 11508
s 11509
+ 11504 11510
= 11511 1
* 1070 11493
s 11513
+ 11502 11514
* 6715 11485
s 11516
+ 11504 11517
= 11518 1
+ 6152 1070
* 11520 11493
s 11521
+ 7745 6715
* 11523 11485
s 11524
* 1 11485
s 11526
= 11525 11527
= 1 6831
= 6831 1
+ 329 168
* 11531 395
s 11532
+ 420 329
* 11534 309
s 11535
= 11536 1
+ 6151 1070
s 11538
= 1 11523
+ 7745 1
+ 7744 1
s 11542
= 11541 11543
spec 11 6151 1617
spec 11544 1070 11545
refl 11520
law 11547
subst 11540 11520 11539 11546 11548
= 11536 193
* 11534 1
+ 600 616
= 11551 11552
+ 531 5
* 11554 1
* 531 1
+ 11556 59
= 11555 11557
all 11558
spec 80 329 1617
spec 11559 168 11560
spec 11553 395 11561
refl 11533
law 11563
subst 11550 11532 11538 11562 11564
subst 11537 11539 11520 11549 11565
s 3933
= 6831 11567
+ 329 17
s 11569
= 1 11534
addS 329 17
law 11572
refl 11531
law 11574
subst 11571 11531 11570 11573 11575
= 531 193
+ 420 112
= 1 11578
refl 11569
law 11580
subst 11579 11569 127 1617 11581
refl 420
law 11583
subst 11577 127 11569 11582 11584
subst 9003 11570 11531 11576 11585
refl 6802
law 11587
subst 11568 420 11531 11586 11588
subst 11530 11533 11520 11566 11589
subst 11529 6802 11520 11590 11588
refl 11522
law 11592
subst 11528 11520 6802 11591 11593
+ 11502 11513
s 11595
+ 11504 11516
s 11597
= 11598 193
= 1 11524
* 11523 1
* 7745 1
* 6715 1
+ 11602 11603
= 11601 11604
+ 11473 5
* 11606 1
* 11473 1
+ 11608 59
= 11607 11609
all 11610
spec 80 6152 1617
spec 11611 1070 11612
spec 11605 11493 11613
refl 11521
law 11615
subst 11600 11521 11595 11614 11616
refl 11596
law 11618
subst 11599 11595 11521 11617 11619
addS 11502 11513
law 11621
subst 11519 11596 11522 11620 11622
subst 11519 11522 11498 11594 11623
+ 11504 193
= 11511 11625
= 1 11516
= 11516 1
* 168 1973
* 395 11492
* 11629 11630
* 309 11484
* 1 11632
= 11633 11509
* 329 11483
= 1 11635
= 11635 1
* 168 5
* 329 11638
* 329 17
* 420 11640
= 11641 600
refl 11639
law 11643
subst 11642 11638 395 1617 11644
+ 11145 355
+ 1307 11646
+ 5 11647
= 1 11641
= 11641 1
+ 5 1307
* 4115 11651
* 4171 9453
= 11653 1
+ 11651 11646
+ 9453 1
+ 17 10837
= 11656 11657
spec 8734 1307 8735
spec 11658 11646 11659
* 51 11651
* 112 11651
+ 11661 11662
* 51 9453
* 127 9453
+ 11664 11665
= 11666 1
+ 11651 11662
+ 9453 11665
= 11669 11656
= 11665 1
+ 355 11145
+ 1 5886
= 10805 11673
spec 15 355 1617
spec 11674 11145 11675
* 112 1307
+ 148 11677
* 127 9448
+ 146 11679
= 11680 1
+ 355 11677
+ 5886 11679
= 11683 10805
= 11679 1
* 5 934
* 17 3731
= 11687 70
refl 11686
law 11689
subst 11688 934 9448 9850 11690
* 355 17
* 5886 1
* 17 3224
= 11693 11694
spec 10873 112 10874
spec 11695 17 11696
* 148 17
* 146 112
= 11699 798
refl 11698
law 11701
subst 11700 148 355 10178 11702
= 1 11699
* 146 1
* 127 70
= 11705 11706
spec 4062 5 4063
spec 11707 17 11708
subst 11704 11698 11677 11709 11702
subst 11685 11698 11692 11703 11710
subst 11685 11692 11686 11697 11711
subst 11685 11686 11145 11691 11712
refl 11682
law 11714
subst 11684 11677 11145 11713 11715
+ 1 11679
= 11680 11717
refl 11678
law 11719
subst 11718 148 355 10178 11720
subst 11681 11682 11672 11716 11721
* 127 25
+ 146 3224
= 11723 11724
* 252 8
+ 4058 3229
= 11726 11727
all 11728
spec 74 112 1617
spec 11729 5 11730
spec 11725 1307 11731
subst 11671 11678 11672 11722 11732
subst 11671 11672 11646 11676 11733
refl 11668
law 11735
subst 11670 11662 11646 11734 11736
+ 1 11665
= 11666 11738
= 11664 1
* 51 1307
+ 218 11741
+ 6051 10223
= 11743 1
+ 5 11741
+ 17 10223
= 11746 25
spec 56 1307 1617
refl 11745
law 11749
subst 11747 11741 1307 11748 11750
+ 1 10223
= 11743 11752
refl 11742
law 11754
subst 11753 218 5 10237 11755
subst 11744 11745 11651 11751 11756
spec 10244 1307 10250
subst 11740 11742 11651 11757 11758
refl 11663
law 11760
subst 11739 11661 11651 11759 11761
subst 11667 11668 11655 11737 11762
spec 10343 11651 10344
subst 11654 11663 11655 11763 11764
subst 11654 11655 11648 11660 11765
* 4115 11638
* 4171 11640
= 11768 10341
= 11640 1
* 4113 5
* 4115 17
= 11772 1
+ 218 69
+ 6051 934
= 11775 1
+ 5 69
+ 17 934
= 11778 25
refl 11777
law 11780
subst 11779 69 1307 11046 11781
= 11775 11170
refl 11774
law 11784
subst 11783 218 5 10237 11785
subst 11776 11777 11651 11782 11786
= 10323 10326
spec 8996 17 8997
spec 11788 5 11789
subst 11773 11774 11651 11787 11790
= 11640 4804
refl 11638
law 11793
subst 11792 168 4113 4161 11794
subst 11770 11771 11651 11791 11795
refl 11767
law 11797
subst 11769 11638 11651 11796 11798
* 1 11640
= 11641 11800
subst 11801 329 4115 9824 11644
subst 11650 11767 11652 11799 11802
subst 11650 11652 11648 11766 11803
subst 11649 11639 11648 11804 11644
+ 5 355
* 4113 11806
+ 17 5886
* 4115 11808
= 11809 1
+ 1307 11145
+ 11806 11811
+ 9448 11244
+ 11808 11813
= 11814 1
+ 355 11811
+ 5 11816
+ 5886 11813
+ 17 11818
= 11819 25
= 11818 1
+ 1307 11672
+ 5886 11244
+ 9448 11823
= 11824 10837
refl 11822
law 11826
subst 11825 11672 11646 11676 11827
+ 5886 10837
+ 9448 10805
= 11829 11830
+ 1219 8
+ 1219 1
+ 5 11833
= 11832 11834
all 11835
spec 34 355 1617
spec 11836 1307 11837
spec 11831 11145 11838
subst 11821 11822 11647 11828 11839
refl 11817
law 11841
subst 11820 11816 11647 11840 11842
+ 11808 1
+ 17 10805
= 11844 11845
spec 8734 355 8735
spec 11846 11811 11847
subst 11815 11817 11648 11843 11848
* 51 11806
* 17 11806
+ 11850 11851
* 51 11808
* 112 11808
+ 11853 11854
= 11855 1
+ 11806 11851
+ 11808 11854
= 11858 11844
= 11854 1
+ 69 11280
* 112 5886
+ 934 11862
= 11863 1
+ 1307 11280
+ 9448 11862
= 11866 10837
= 11862 1
* 1307 112
spec 10911 112 10912
* 934 127
= 11871 4047
refl 11290
law 11873
subst 11872 69 1307 11046 11874
= 1 11871
spec 11188 112 11189
subst 11876 11290 11280 11877 11874
subst 11868 11290 11869 11875 11878
subst 11868 11869 11145 11870 11879
refl 11865
law 11881
subst 11867 11280 11145 11880 11882
+ 1 11862
= 11863 11884
refl 11861
law 11886
subst 11885 69 1307 11046 11887
subst 11864 11865 11811 11883 11888
* 112 25
+ 934 882
= 11890 11891
spec 9663 5 9664
spec 11892 355 11893
subst 11860 11861 11811 11889 11894
refl 11857
law 11896
subst 11859 11851 11811 11895 11897
+ 1 11854
= 11855 11899
= 11853 1
+ 218 10948
* 51 5886
+ 6051 11903
= 11904 1
+ 5 10948
+ 17 11903
= 11907 25
spec 56 355 1617
refl 11906
law 11910
subst 11908 10948 355 11909 11911
+ 1 11903
= 11904 11913
refl 11902
law 11915
subst 11914 218 5 10237 11916
subst 11905 11906 11806 11912 11917
spec 10244 355 10250
subst 11901 11902 11806 11918 11919
refl 11852
law 11921
subst 11900 11850 11806 11920 11922
subst 11856 11857 11812 11898 11923
spec 11788 11806 11789
subst 11810 11852 11812 11924 11925
subst 11810 11812 11648 11849 11926
* 4113 1973
* 4115 11483
= 11929 10323
= 11483 1
* 4115 5
* 4171 17
= 11933 1
+ 218 148
+ 6051 146
= 11936 1
+ 5 148
+ 17 146
= 11939 25
refl 11938
law 11941
subst 11940 148 355 10178 11942
+ 1 146
= 11936 11944
refl 11935
law 11946
subst 11945 218 5 10237 11947
subst 11937 11938 11806 11943 11948
spec 10343 5 10344
subst 11934 11935 11806 11949 11950
= 11483 4804
refl 1973
law 11953
subst 11952 329 4115 9824 11954
subst 11931 11932 11806 11951 11955
refl 11928
law 11957
subst 11930 1973 11806 11956 11958
* 1 11483
= 11635 11960
refl 11629
law 11962
subst 11961 168 4113 4161 11963
subst 11637 11928 11807 11959 11964
subst 11637 11807 11648 11927 11965
subst 11637 11648 11639 11805 11966
subst 11637 11639 6151 11645 11967
subst 11636 11629 6151 11968 11963
* 7744 1
= 11970 11509
= 1 11632
= 11632 1
* 395 329
* 11974 6151
* 309 420
* 11976 7744
* 1 7744
= 11977 11978
* 309 1
= 11980 3933
spec 66 395 1617
spec 11981 329 11982
refl 11975
law 11984
subst 11979 11974 6151 11983 11985
= 1 11977
* 11976 1
* 309 600
= 11988 11989
* 400 5
* 11991 1
* 400 59
= 11992 11993
all 11994
spec 86 395 1617
spec 11995 329 11996
spec 11990 6151 11997
subst 11987 11975 11630 11998 11985
subst 11973 11975 11450 11986 11999
refl 11630
law 12001
subst 11972 11630 11450 12000 12002
refl 11451
law 12004
subst 11971 11450 11630 12003 12005
subst 11634 6151 11629 11969 12006
* 11483 1
* 6715 12008
* 11635 11980
= 12009 12010
* 6761 59
* 400 1
* 421 12013
= 12012 12014
all 12015
* 531 17
* 12017 59
* 532 70
= 12018 12019
all 12020
all 12021
spec 940 168 1617
spec 12022 395 12023
spec 12016 1973 12024
spec 12011 11492 12025
subst 11628 11631 11451 12007 12026
refl 11513
law 12028
subst 11627 11513 11451 12027 12029
refl 11507
law 12031
subst 11626 11451 11513 12030 12032
subst 11512 11515 11498 11624 12033
+ 11504 1
= 11505 12035
refl 11503
law 12037
subst 12036 11449 11452 1617 12038
subst 11506 11507 11498 12034 12039
+ 11485 1
* 7745 12041
+ 11504 11602
= 12042 12043
* 11473 8
+ 11474 11608
= 12045 12046
all 12047
spec 74 6152 1617
spec 12048 11493 12049
spec 12044 1 12050
subst 11501 11503 11498 12040 12051
mp 11499 11500 12052
intro 12053
mp 11491 11495 12054
intro 12055
mp 11482 1617 12056
intro 12057
gen 12058
mp 11455 11471 12059
intro 12060
dne 12061
mp 11448 1617 12062
intro 12063
gen 12064
mp 11348 11439 12065
intro 12066
dne 12067
mp 11345 1617 12068
intro 12069
gen 12070
mp 291 1617 12071
intro 12072
dne 12073
intro 12074
intro 12075
intro 12076
intro 12077
gen 12078
gen 12079
gen 12080
gen 12081
mp 978 11335 12082
intro 12083
* 3731 69
= 12085 1
* 112 83
* 112 69
* 127 12088
= 12089 1
* 112 9762
* 146 148
= 1 12092
spec 11707 70 11708
refl 936
law 12095
subst 12093 936 12091 12094 12096
= 12089 3224
= 12088 1
* 17 148
= 1 12100
= 12100 1
= 12100 70
refl 9762
law 12104
subst 12103 70 4804 10897 12105
subst 12102 11278 11141 11299 12106
subst 12101 9762 11141 12107 12105
* 17 64
= 11677 1
* 1 69
= 11686 59
refl 12111
law 12113
subst 12112 69 1307 11046 12114
* 4804 5
spec 10889 5 10890
* 70 5
= 11698 4804
refl 12118
law 12120
subst 12119 70 4804 10897 12121
= 1 11698
spec 10872 5 10902
subst 12123 12118 12109 12124 12121
subst 12110 12118 12116 12122 12125
subst 12110 12116 12111 12117 12126
subst 12110 12111 11141 12115 12127
= 12088 882
refl 83
law 12130
subst 12129 59 64 10865 12131
subst 12099 12109 11141 12128 12132
subst 12099 11141 9762 12108 12133
refl 12087
law 12135
subst 12098 83 9762 12134 12136
subst 12090 12091 936 12097 12137
spec 10158 59 10159
subst 12086 12087 936 12138 12139
gen 12140
gen 12141
gen 12142
gen 12143
mp 941 12084 12144
intro 12145
spec 923 1 1617
mp 308 12147 1617
* 168 1
* 17 10771
s 12150
= 12149 12151
imp 12152 89
all 12153
imp 12154 89
s 59
* 6 12156
= 12157 927
spec 12153 12156 1617
s 64
* 193 12160
* 1 1
* 1 12162
s 12163
= 12161 12164
* 6 5
s 12166
* 5170 12167
= 12168 1
+ 12162 12163
+ 12162 12170
+ 12162 12171
+ 1 12172
+ 1 12173
+ 1 12174
+ 51 12175
+ 51 12176
* 193 193
* 193 12178
s 12179
* 6 6
* 6 12181
s 12182
= 1 12183
= 12183 1
+ 12176 51
+ 925 926
+ 925 12187
+ 925 12188
+ 5 12189
+ 5 12190
+ 5 12191
+ 51 12192
+ 12193 51
= 12194 1
+ 12175 51
+ 51 12196
+ 12192 51
+ 51 12198
= 12199 304
= 12198 1
+ 51 12174
+ 1 12202
spec 10280 12174 10282
+ 12174 51
+ 1 12205
+ 12191 51
+ 5 12207
= 12208 8
= 12207 1
+ 51 12173
+ 1 12211
spec 10280 12173 10282
+ 12173 51
+ 1 12214
+ 12190 51
+ 5 12216
= 12217 8
= 12216 1
+ 51 12172
+ 1 12220
spec 10280 12172 10282
+ 12172 51
+ 1 12223
+ 12189 51
+ 5 12225
= 12226 8
= 12225 1
+ 51 12171
+ 12162 12229
+ 925 304
+ 925 1
+ 51 12232
= 12231 12233
+ 10771 8
+ 10771 1
+ 5 12236
= 12235 12237
all 12238
spec 34 12162 1617
spec 12239 51 12240
spec 12234 12171 12241
+ 12171 51
+ 12162 12243
+ 12188 51
+ 925 12245
= 12246 12232
= 12245 1
+ 51 12170
+ 12162 12249
spec 12234 12170 12241
+ 12170 51
+ 12162 12252
+ 12187 51
+ 925 12254
= 12255 12232
= 12254 1
+ 51 12163
+ 12162 12258
spec 12234 12163 12241
+ 12163 51
+ 12162 12261
+ 926 51
+ 925 12263
= 12264 12232
+ 926 1
+ 1 926
= 12266 12267
spec 15 12163 1617
spec 12268 51 12269
refl 12262
law 12271
subst 12265 12261 12258 12270 12272
+ 12187 1
+ 925 12266
= 12274 12275
+ 10771 5
+ 12277 1
= 12278 12235
all 12279
spec 23 12162 1617
spec 12280 12163 12281
spec 12276 51 12282
subst 12257 12262 12259 12273 12283
subst 12257 12259 12249 12260 12284
refl 12253
law 12286
subst 12256 12252 12249 12285 12287
+ 12188 1
+ 925 12274
= 12289 12290
spec 12280 12170 12281
spec 12291 51 12292
subst 12248 12253 12250 12288 12293
subst 12248 12250 12229 12251 12294
refl 12244
law 12296
subst 12247 12243 12229 12295 12297
+ 12189 1
+ 925 12289
= 12299 12300
spec 12280 12171 12281
spec 12301 51 12302
subst 12228 12244 12230 12298 12303
subst 12228 12230 12220 12242 12304
refl 12224
law 12306
subst 12227 12223 12220 12305 12307
+ 12190 1
+ 5 12299
= 12309 12310
spec 22 12172 8776
spec 12311 51 12312
subst 12219 12224 12221 12308 12313
subst 12219 12221 12211 12222 12314
refl 12215
law 12316
subst 12218 12214 12211 12315 12317
+ 12191 1
+ 5 12309
= 12319 12320
spec 22 12173 8776
spec 12321 51 12322
subst 12210 12215 12212 12318 12323
subst 12210 12212 12202 12213 12324
refl 12206
law 12326
subst 12209 12205 12202 12325 12327
+ 12192 1
+ 5 12319
= 12329 12330
spec 22 12174 8776
spec 12331 51 12332
subst 12201 12206 12203 12328 12333
subst 12201 12203 12176 12204 12334
refl 12197
law 12336
subst 12200 12196 12176 12335 12337
+ 12193 1
+ 51 12329
= 12339 12340
spec 10820 12175 10821
spec 12341 51 12342
subst 12195 12197 12177 12338 12343
s 12176
= 1 12194
+ 12176 0
s 12347
+ 12193 0
s 12349
= 12350 193
add0 12176
law 12352
refl 12348
law 12354
subst 12351 12347 12176 12353 12355
addS 12176 0
law 12357
subst 12195 12348 12345 12356 12358
refl 12186
law 12360
subst 12346 12186 12345 12359 12361
= 12183 193
= 12182 1
+ 1 12162
+ 1 12365
+ 51 12366
* 304 12367
+ 5 925
+ 5 12369
+ 51 12370
* 8992 12371
= 12372 1
+ 1 12171
+ 12367 12374
+ 5 12188
+ 12371 12376
= 12377 1
+ 12366 12374
+ 51 12379
+ 12370 12376
+ 51 12381
= 12382 304
= 12381 1
+ 12365 12374
+ 1 12385
+ 12369 12376
+ 5 12387
= 12388 8
= 12387 1
+ 12162 12374
+ 1 12391
+ 925 12376
+ 5 12393
= 12394 8
+ 925 8
+ 5 12232
= 12396 12397
spec 12239 1 12240
spec 12398 12171 12399
refl 12392
law 12401
subst 12395 12391 12173 12400 12402
+ 12369 1
= 12404 12397
spec 22 12162 8776
spec 12405 12374 12406
subst 12390 12392 12174 12403 12407
refl 12386
law 12409
subst 12389 12385 12174 12408 12410
+ 12370 1
+ 5 12404
= 12412 12413
spec 22 12365 8776
spec 12414 12374 12415
subst 12384 12386 12175 12411 12416
refl 12380
law 12418
subst 12383 12379 12175 12417 12419
+ 12371 1
+ 51 12412
= 12421 12422
spec 10820 12366 10821
spec 12423 12374 12424
subst 12378 12380 12176 12420 12425
* 51 12367
* 1 12367
+ 12427 12428
* 51 12371
* 5 12371
+ 12430 12431
= 12432 1
+ 12367 12428
+ 12371 12431
= 12435 12421
= 12431 1
* 1 12366
+ 52 12438
* 5 12370
+ 8828 12440
= 12441 1
+ 1 12438
+ 5 12440
= 12444 8
= 12440 1
* 1 12365
+ 12162 12447
* 5 12369
+ 925 12449
= 12450 12232
* 5 8
+ 925 59
= 12452 12453
spec 73 1 8881
spec 12454 12162 12455
refl 12448
law 12457
subst 12451 12447 12170 12456 12458
spec 12454 12365 12455
subst 12446 12448 12171 12459 12460
refl 12443
law 12462
subst 12445 12438 12171 12461 12463
+ 1 12440
= 12441 12465
refl 12439
law 12467
subst 12466 52 1 8889 12468
subst 12442 12443 12374 12464 12469
spec 8896 12366 8897
subst 12437 12439 12374 12470 12471
refl 12434
law 12473
subst 12436 12428 12374 12472 12474
+ 1 12431
= 12432 12476
= 12430 1
* 51 12366
+ 10945 12479
* 51 12370
+ 10945 12481
= 12482 1
+ 51 12479
+ 51 12481
= 12485 304
= 12481 1
* 51 12365
+ 55 12488
* 51 12369
+ 218 12490
= 12491 1
+ 1 12488
+ 5 12490
= 12494 8
= 12490 1
* 51 12162
+ 55 12497
* 51 925
+ 218 12499
= 12500 1
+ 1 12497
+ 5 12499
= 12503 8
spec 56 12162 1617
refl 12502
law 12506
subst 12504 12497 12162 12505 12507
+ 1 12499
= 12500 12509
refl 12498
law 12511
subst 12510 55 1 9378 12512
subst 12501 12502 12365 12508 12513
spec 10248 1 10249
spec 10247 12162 12515
subst 12496 12498 12365 12514 12516
refl 12493
law 12518
subst 12495 12488 12365 12517 12519
+ 1 12490
= 12491 12521
refl 12489
law 12523
subst 12522 55 1 9378 12524
subst 12492 12493 12366 12520 12525
spec 10247 12365 12515
subst 12487 12489 12366 12526 12527
refl 12484
law 12529
subst 12486 12479 12366 12528 12530
+ 1 12481
= 12482 12532
refl 12480
law 12534
subst 12533 10945 51 10960 12535
subst 12483 12484 12367 12531 12536
spec 10967 12366 10968
subst 12478 12480 12367 12537 12538
refl 12429
law 12540
subst 12477 12427 12367 12539 12541
subst 12433 12434 12375 12475 12542
spec 8996 1 8997
spec 8995 12367 12544
subst 12373 12429 12375 12543 12545
subst 12373 12375 12176 12426 12546
* 304 12178
* 8992 12181
= 12549 8993
= 12181 1
* 304 304
* 8992 8992
= 12553 1
+ 304 12365
spec 10819 12365 11405
* 1 304
+ 10965 12557
* 51 8992
* 5 8992
+ 12559 12560
= 12561 1
+ 304 12557
+ 8992 12560
= 12564 10818
= 12560 1
+ 52 12162
+ 8828 925
+ 1 925
= 12568 12569
refl 12567
law 12571
subst 12570 52 1 8889 12572
spec 8896 1 8897
subst 12566 12567 12365 12573 12574
refl 12563
law 12576
subst 12565 12557 12365 12575 12577
+ 1 12560
= 12561 12579
= 12559 1
+ 10945 218
= 12582 1
+ 51 55
+ 51 218
= 12585 304
refl 12584
law 12587
subst 12586 55 1 9378 12588
+ 1 218
= 12582 12590
refl 10966
law 12592
subst 12591 10945 51 10960 12593
subst 12583 12584 304 12589 12594
spec 10967 1 10968
subst 12581 10966 304 12595 12596
refl 12558
law 12598
subst 12580 10965 304 12597 12599
subst 12562 12563 12555 12578 12600
spec 8995 304 12544
subst 12554 12558 12555 12601 12602
subst 12554 12555 12367 12556 12603
* 304 193
* 8992 6
= 12606 8993
refl 12605
law 12608
subst 12607 193 304 11428 12609
* 1 6
= 12181 12611
refl 12178
law 12613
subst 12612 193 304 11428 12614
subst 12551 12605 12552 12610 12615
subst 12551 12552 12367 12604 12616
refl 12548
law 12618
subst 12550 12178 12367 12617 12619
* 1 12181
= 12182 12621
refl 12179
law 12623
subst 12622 193 304 11428 12624
subst 12364 12548 12368 12620 12625
subst 12364 12368 12176 12547 12626
refl 12180
law 12628
subst 12363 12179 12176 12627 12629
subst 12185 12345 12186 12362 12630
subst 12185 12186 12177 12344 12631
subst 12184 12180 12177 12632 12629
+ 51 304
+ 51 12365
* 12634 12635
+ 51 8992
+ 51 12369
* 12637 12638
= 12639 1
+ 1 12374
+ 51 12641
+ 12635 12642
+ 5 12376
+ 51 12644
+ 12638 12645
= 12646 1
+ 12365 12642
+ 51 12648
+ 12369 12645
+ 51 12650
= 12651 304
= 12650 1
+ 12162 12642
+ 1 12654
+ 925 12645
+ 5 12656
= 12657 8
= 12656 1
+ 12162 12641
+ 51 12660
+ 925 12644
+ 51 12662
= 12663 304
= 12662 1
spec 12398 12374 12399
subst 12665 12392 12174 12403 12666
refl 12661
law 12668
subst 12664 12660 12174 12667 12669
spec 12234 12641 12241
subst 12659 12661 12202 12670 12671
refl 12655
law 12673
subst 12658 12654 12202 12672 12674
spec 12405 12642 12406
subst 12653 12655 12203 12675 12676
subst 12653 12203 12176 12204 12677
refl 12649
law 12679
subst 12652 12648 12176 12678 12680
+ 12638 1
+ 51 12404
= 12682 12683
spec 10820 12365 10821
spec 12684 12642 12685
subst 12647 12649 12177 12681 12686
* 51 12635
* 304 12635
+ 12688 12689
* 51 12638
* 8992 12638
+ 12691 12692
= 12693 1
+ 12635 12689
+ 12638 12692
= 12696 12682
= 12692 1
+ 1 12170
+ 12635 12699
+ 5 12187
+ 12638 12701
= 12702 1
+ 12365 12699
+ 51 12704
+ 12369 12701
+ 51 12706
= 12707 304
= 12706 1
+ 12162 12699
+ 1 12710
+ 925 12701
+ 5 12712
= 12713 8
spec 12398 12170 12399
refl 12711
law 12716
subst 12714 12710 12374 12715 12717
spec 12405 12699 12406
subst 12709 12711 12641 12718 12719
refl 12705
law 12721
subst 12708 12704 12641 12720 12722
spec 12684 12699 12685
subst 12703 12705 12642 12723 12724
* 1 12635
+ 12688 12726
* 5 12638
+ 12691 12728
= 12729 1
+ 12635 12726
+ 12638 12728
= 12732 12682
= 12728 1
+ 52 12447
+ 8828 12449
= 12736 1
+ 1 12447
+ 5 12449
= 12739 8
refl 12738
law 12741
subst 12740 12447 12170 12456 12742
+ 1 12449
= 12736 12744
refl 12735
law 12746
subst 12745 52 1 8889 12747
subst 12737 12738 12699 12743 12748
spec 8896 12365 8897
subst 12734 12735 12699 12749 12750
refl 12731
law 12752
subst 12733 12726 12699 12751 12753
+ 1 12728
= 12729 12755
= 12691 1
+ 10945 12488
+ 10945 12490
= 12759 1
+ 51 12488
+ 51 12490
= 12762 304
refl 12761
law 12764
subst 12763 12488 12365 12517 12765
= 12759 12521
refl 12758
law 12768
subst 12767 10945 51 10960 12769
subst 12760 12761 12635 12766 12770
spec 10967 12365 10968
subst 12757 12758 12635 12771 12772
refl 12727
law 12774
subst 12756 12688 12635 12773 12775
subst 12730 12731 12700 12754 12776
spec 8995 12635 12544
subst 12698 12727 12700 12777 12778
subst 12698 12700 12642 12725 12779
refl 12695
law 12781
subst 12697 12689 12642 12780 12782
+ 1 12692
= 12693 12784
refl 12690
law 12786
subst 12785 12688 12635 12773 12787
subst 12694 12695 12643 12783 12788
* 12637 1
+ 55 8993
= 12790 12791
spec 8996 304 8997
spec 12792 12635 12793
subst 12640 12690 12643 12789 12794
subst 12640 12643 12177 12687 12795
* 193 1
s 12797
* 12634 12798
* 12637 12167
= 12800 12790
= 12167 1
+ 12365 51
+ 12369 51
= 12804 1
+ 51 12162
+ 1 12806
spec 10280 12162 10282
+ 12162 51
+ 1 12809
+ 925 51
+ 5 12811
= 12812 8
= 12232 12569
spec 15 12162 1617
spec 12814 51 12815
refl 12810
law 12817
subst 12813 12809 12806 12816 12818
spec 12405 51 12406
subst 12805 12810 12807 12819 12820
subst 12805 12807 12635 12808 12821
s 12365
= 1 12804
+ 12365 0
s 12825
+ 12369 0
s 12827
= 12828 193
add0 12365
law 12830
refl 12826
law 12832
subst 12829 12825 12365 12831 12833
addS 12365 0
law 12835
subst 12805 12826 12823 12834 12836
refl 12803
law 12838
subst 12824 12803 12823 12837 12839
= 12167 193
= 12166 1
* 304 1
* 8992 5
= 12844 1
+ 55 12162
+ 218 925
= 12847 12569
refl 12846
law 12849
subst 12848 55 1 9378 12850
spec 8995 1 12544
subst 12845 12846 12365 12851 12852
= 12166 64
refl 12797
law 12855
subst 12854 193 304 11428 12856
subst 12842 12843 12365 12853 12857
refl 12798
law 12859
subst 12841 12797 12365 12858 12860
subst 12802 12823 12803 12840 12861
subst 12802 12803 12635 12822 12862
refl 12799
law 12864
subst 12801 12798 12635 12863 12865
* 1 12167
= 12168 12867
s 193
= 5170 1
+ 304 51
+ 8992 51
= 12872 1
+ 51 11409
+ 51 11380
= 12875 304
refl 12874
law 12877
subst 12876 11409 304 11411 12878
spec 10819 51 11405
subst 12873 12874 12634 12879 12880
s 304
= 1 12872
+ 304 0
s 12884
+ 8992 0
s 12886
= 12887 193
add0 304
law 12889
refl 12885
law 12891
subst 12888 12884 304 12890 12892
addS 304 0
law 12894
subst 12873 12885 12882 12893 12895
refl 12871
law 12897
subst 12883 12871 12882 12896 12898
= 5170 193
refl 12869
law 12901
subst 12900 193 304 11428 12902
subst 12870 12882 12871 12899 12903
subst 12870 12871 12634 12881 12904
* 12869 12798
refl 12906
law 12907
subst 12868 12869 12634 12905 12908
subst 12169 12799 12636 12866 12909
subst 12169 12636 12177 12796 12910
subst 12169 12177 12180 12633 12911
subst 12165 193 5 5028 12912
mp 12158 12159 12913
intro 12914
mp 12155 1617 12915
intro 12916
gen 12917
mp 196 12148 12918
intro 12919
dne 12920
intro 12921
gen 12922
mp 933 12146 12923
intro 12924
mp 308 3195 1617
mp 3191 12926 3202
intro 12927
mp 192 4969 12928
intro 12929
gen 12930
mp 924 12925 12931
intro 12932
imp 1263 908
imp 308 12934
all 12935
imp 12936 912
imp 12937 89
imp 12938 89
imp 308 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 920 12944
all 12945
imp 1306 908
imp 308 12947
all 12948
imp 12949 200
imp 12950 89
imp 12951 89
imp 308 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
ind 920
= 59 168
imp 12959 89
all 12960
imp 12961 89
imp 1306 12962
imp 308 12963
all 12964
imp 102 89
imp 12965 12966
imp 12967 89
imp 12968 89
imp 483 12969
imp 12970 89
spec 12955 193 1617
mp 483 1617 11350
spec 2505 0 2508
mp 308 12974 1617
mp 1306 12975 1617
mp 1302 5146 12976
intro 12977
dne 12978
intro 12979
intro 12980
gen 12981
mp 12965 1617 12982
mp 102 12983 8116
intro 12984
mp 12968 12973 12985
intro 12986
mp 12971 12972 12987
intro 12988
mp 12957 12958 12989
imp 5315 908
imp 308 12991
all 12992
imp 12993 5055
imp 12994 89
imp 12995 89
imp 308 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
* 5 168
= 304 13002
imp 13003 89
all 13004
imp 13005 89
* 17 329
= 59 13007
imp 13008 89
all 13009
imp 13010 89
imp 1263 13011
imp 308 13012
all 13013
= 113 13002
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 13014 13019
imp 13020 89
imp 13021 89
imp 13006 13022
imp 13023 89
spec 12999 12611 1617
spec 816 1 1617
spec 815 6 13026
mp 308 13027 1617
mp 1259 13028 5349
mp 13006 1617 13029
= 1 168
imp 13031 89
= 70 112
imp 13033 89
all 13034
imp 13035 89
= 70 148
imp 13037 89
all 13038
imp 13039 89
imp 13036 13040
spec 893 1 1617
spec 892 5 13042
spec 13041 168 13043
imp 562 993
imp 308 13045
spec 13046 1 1617
mp 308 13047 1617
spec 895 17 10653
spec 209 168 10651
mp 1263 13050 1617
mp 13032 13051 1617
mp 628 13049 13052
mp 451 13048 13053
mp 908 13044 13054
mp 13011 1617 13055
intro 13056
= 64 13002
spec 13009 5 1617
= 4804 13007
subst 1952 1 168 1617 2016
* 1 329
= 616 13062
spec 66 168 1617
spec 13063 5 13064
subst 13060 168 1 13061 13065
mp 13058 13059 13066
intro 13067
mp 13011 1617 13068
intro 13069
mp 13032 13057 13070
intro 13071
dne 13072
intro 13073
intro 13074
gen 13075
mp 13014 1617 13076
= 8 13002
imp 13078 89
all 13079
imp 13080 89
spec 4910 1 4911
spec 8292 12611 13082
mp 121 13083 1617
spec 903 1 1617
spec 902 6 13085
mp 1259 13086 5349
mp 13081 13084 13087
mp 13018 13077 13088
intro 13089
mp 13021 13030 13090
intro 13091
mp 13024 13025 13092
intro 13093
intro 13094
mp 121 1617 1617
intro 13096
intro 13097
mp 913 1617 13098
intro 13099
dne 13100
mp 121 13095 13101
intro 13102
mp 911 1617 1617
intro 13104
intro 13105
mp 913 1617 13106
intro 13107
dne 13108
mp 911 13103 13109
intro 13110
mp 914 1617 1617
intro 13112
intro 13113
mp 916 1617 13114
intro 13115
dne 13116
mp 914 13111 13117
intro 13118
mp 916 1617 7433
intro 13120
dne 13121
mp 308 13119 13122
intro 13123
mp 917 13124 1617
mp 13001 1617 13125
intro 13126
gen 13127
mp 919 1617 13128
intro 13129
dne 13130
intro 13131
gen 13132
mp 12946 12990 13133
gen 13134
mp 922 12933 13135
intro 13136
+ 8831 1
= 13138 69
imp 13139 89
all 13140
imp 13141 89
= 25 8831
imp 13143 89
all 13144
imp 13145 89
= 113 9650
imp 13147 89
all 13148
imp 13149 89
+ 9650 1
= 13151 5
imp 13152 89
all 13153
imp 13154 89
imp 13155 121
imp 13150 13156
spec 8293 8828 8294
spec 13157 59 13158
= 5 8828
imp 4479 121
spec 110 5 1617
spec 13161 8828 13162
= 1 8831
refl 8828
law 13165
subst 13164 8828 5 3824 13166
mp 13160 13163 13167
mp 13146 13159 13168
= 13151 148
imp 13170 89
all 13171
imp 13172 89
imp 308 13173
imp 10464 13174
= 147 3299
imp 13176 89
all 13177
imp 13178 89
imp 108 13179
imp 8343 13180
all 13181
= 1501 112
imp 13183 89
all 13184
imp 13185 89
* 252 17
+ 13187 1
= 13188 148
imp 13189 89
all 13190
imp 13191 89
imp 108 13192
imp 13186 13193
all 13194
all 13195
spec 157 5 1617
spec 13196 5 13197
spec 13182 51 13198
spec 13175 1 13199
mp 7464 13200 7466
mp 308 13201 1617
mp 13142 13169 13202
intro 13203
gen 13204
gen 13205
mp 904 13137 13206
intro 13207
+ 4141 1
= 13209 11380
imp 13210 89
all 13211
imp 13212 89
= 4196 18
imp 13214 89
all 13215
imp 13216 89
imp 13217 8290
all 13218
spec 166 5 1617
spec 13219 1 13220
spec 164 51 13221
= 169 11380
imp 13223 89
all 13224
imp 13225 89
= 13209 168
imp 13227 89
all 13228
imp 13229 89
+ 4146 1
= 13231 329
imp 13232 89
all 13233
imp 13234 89
= 13231 5
imp 13236 89
all 13237
imp 13238 89
imp 1616 13239
imp 13235 13240
+ 4183 1
= 13242 17
imp 13243 89
all 13244
imp 13245 89
= 13242 5
imp 13247 89
all 13248
imp 13249 89
imp 108 13250
imp 13246 13251
all 13252
spec 125 11380 1617
spec 13253 6 13254
spec 13241 11409 13255
= 11380 6
imp 11383 13239
spec 110 11380 1617
spec 13258 6 13259
refl 6
law 13261
subst 13031 6 8992 11398 13262
subst 11383 8992 6 13263 11381
mp 13257 13260 13264
mp 13230 13256 13265
= 7 11380
imp 13267 89
all 13268
imp 13269 89
= 330 168
imp 13271 89
all 13272
imp 13273 89
imp 186 1616
imp 13274 13275
spec 7519 193 7520
spec 13276 11409 13277
mp 173 13278 1617
= 193 11409
imp 11408 186
spec 110 193 1617
spec 13281 11409 13282
subst 11412 11409 304 11411 11426
subst 11408 304 11409 13284 11428
mp 13280 13283 13285
mp 13270 13279 13286
mp 13226 13266 13287
mp 13213 13222 13288
intro 13289
gen 13290
gen 13291
mp 897 13208 13292
intro 13293
= 3224 934
imp 13295 89
all 13296
imp 13297 89
* 112 64
= 13299 69
spec 13296 64 1617
* 127 1307
= 13302 1
* 882 5
* 3299 17
= 13305 4804
refl 13304
law 13307
subst 13306 882 17 1617 13308
= 1 13305
spec 4057 5 4064
subst 13310 13304 13299 13311 13308
subst 13303 13304 69 13309 13312
mp 13300 13301 13313
intro 13314
mp 13298 1617 13315
intro 13316
gen 13317
mp 885 1617 13318
intro 13319
dne 13320
intro 13321
gen 13322
gen 13323
gen 13324
mp 894 13294 13325
intro 13326
= 7 355
imp 13328 89
all 13329
imp 13330 89
imp 503 505
imp 393 505
= 330 253
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
imp 451 13338
imp 13339 89
imp 13340 89
imp 4503 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 387 13346
imp 495 13347
imp 13348 89
imp 13333 13349
imp 13350 89
imp 13351 89
imp 13332 13352
imp 13353 89
imp 859 13354
imp 204 13355
imp 797 13356
imp 387 13357
imp 495 13358
imp 1505 393
= 563 691
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 562 13365
imp 13366 89
imp 13367 89
imp 2149 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 499 13373
imp 1500 13374
imp 13375 89
imp 506 13376
imp 13377 89
imp 13378 89
imp 13360 13379
imp 13380 89
imp 13337 13381
imp 451 13382
imp 1394 13383
imp 499 13384
imp 1500 13385
all 13386
= 563 310
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 562 13392
imp 13393 89
imp 13394 89
imp 4581 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 499 13400
imp 2056 13401
imp 13402 89
imp 506 13403
imp 13404 89
imp 13405 89
imp 5512 13406
imp 13407 89
imp 5007 13408
imp 451 13409
imp 5003 13410
imp 499 13411
imp 2056 13412
all 13413
all 13414
spec 592 17 1617
spec 13415 1 13416
spec 13387 5 13417
spec 13359 1 13418
mp 383 13419 1617
imp 797 308
imp 1394 308
all 13422
spec 835 17 1617
spec 2519 17 2520
mp 2517 13425 2522
mp 383 13426 1617
mp 499 13424 13427
spec 13423 5 13428
spec 13421 1 13429
mp 831 13430 1617
mp 308 13420 13431
mp 831 13432 1617
mp 92 13433 10381
+ 219 1
= 13435 355
imp 13436 89
all 13437
imp 13438 89
= 7 219
imp 13440 89
all 13441
imp 13442 89
= 169 6052
imp 13444 89
all 13445
imp 13446 89
+ 6052 1
= 13448 5
imp 13449 89
all 13450
imp 13451 89
imp 13452 186
imp 13447 13453
s 55
spec 10420 13455 10421
spec 13454 4804 13456
= 193 13455
spec 13281 13455 13282
= 1 219
= 219 1
= 219 193
refl 13455
law 13463
subst 13462 55 1 9378 13464
subst 13461 193 11409 11427 13465
subst 13461 11409 304 11411 13466
subst 13460 13455 304 13467 13464
subst 11408 304 13455 13468 11428
mp 13458 13459 13469
mp 13443 13457 13470
= 4881 355
imp 13472 89
all 13473
imp 13474 89
= 13435 148
imp 13476 89
all 13477
imp 13478 89
= 13448 146
imp 13480 89
all 13481
imp 13482 89
imp 4897 13452
imp 13483 13484
+ 6014 1
= 13486 17
imp 13487 89
all 13488
imp 13489 89
= 13486 5
imp 13491 89
all 13492
imp 13493 89
imp 108 13494
imp 13490 13495
all 13496
spec 125 13455 1617
spec 13497 70 13498
spec 13485 4804 13499
= 13448 3299
imp 13501 89
all 13502
imp 13503 89
imp 108 13504
imp 387 13505
imp 495 13506
= 13448 4058
imp 13508 89
all 13509
imp 13510 89
imp 108 13511
imp 387 13512
imp 1500 13513
all 13514
= 13448 148
imp 13516 89
all 13517
imp 13518 89
imp 108 13519
imp 387 13520
imp 383 13521
all 13522
all 13523
spec 852 51 1617
spec 13524 17 13525
spec 13515 1 13526
spec 13507 1 13527
mp 383 13528 1617
mp 308 13529 13431
mp 92 13530 10381
mp 13479 13500 13531
spec 4936 4804 4937
mp 10863 13533 10897
mp 13475 13532 13534
mp 13439 13471 13535
mp 13331 13434 13536
intro 13537
intro 13538
gen 13539
gen 13540
gen 13541
mp 881 13327 13542
intro 13543
+ 11483 1
= 13545 148
imp 13546 89
all 13547
imp 13548 89
= 842 11483
imp 13550 89
all 13551
imp 13552 89
= 1405 7120
imp 13554 89
all 13555
imp 13556 89
+ 7120 1
= 13558 5
imp 13559 89
all 13560
imp 13561 89
= 1405 5
imp 13563 89
all 13564
imp 13565 89
imp 13562 13566
imp 13557 13567
= 3957 17
imp 13569 89
all 13570
imp 13571 89
= 3957 5
imp 13573 89
all 13574
imp 13575 89
imp 108 13576
imp 13572 13577
all 13578
spec 125 10765 1617
spec 13579 1973 13580
spec 13568 70 13581
+ 146 51
+ 13583 1
= 13584 11483
imp 13585 89
all 13586
imp 13587 89
= 842 13583
imp 13589 89
all 13590
imp 13591 89
+ 1403 51
= 1405 13593
imp 13594 89
all 13595
imp 13596 89
+ 13593 1
= 13598 5
imp 13599 89
all 13600
imp 13601 89
imp 13602 13566
imp 13597 13603
+ 148 51
spec 13579 13605 13580
spec 13604 1973 13606
= 10765 13605
= 841 1
imp 13609 13566
spec 110 10765 1617
spec 13610 13605 13611
= 1 13583
= 13583 1
spec 11674 51 11675
= 13583 11409
refl 13605
law 13617
subst 13616 148 355 10178 13618
subst 13614 10992 10785 13615 13619
subst 13613 13605 10785 13620 13618
s 355
+ 5886 51
= 1 13623
= 13623 1
+ 5886 0
s 13626
= 13627 193
add0 355
law 13629
refl 10998
law 13631
subst 13628 10997 355 13630 13632
addS 355 0
law 13634
subst 13625 10998 13622 13633 13635
refl 10992
law 13637
subst 13624 10992 13622 13636 13638
= 841 193
refl 10765
law 13641
subst 13640 148 355 10178 13642
subst 13609 13622 10992 13639 13643
subst 13609 10992 10785 13615 13644
subst 13609 10785 13605 13621 13645
mp 13608 13612 13646
mp 13592 13607 13647
+ 146 17
+ 13649 1
= 13650 11483
imp 13651 89
all 13652
imp 13653 89
= 13584 13649
imp 13655 89
all 13656
imp 13657 89
+ 1403 112
= 13598 13659
imp 13660 89
all 13661
imp 13662 89
+ 13659 1
= 13664 5
imp 13665 89
all 13666
imp 13667 89
imp 13668 13602
imp 13663 13669
+ 3955 51
+ 13671 1
= 13672 17
imp 13673 89
all 13674
imp 13675 89
= 13672 5
imp 13677 89
all 13678
imp 13679 89
imp 108 13680
imp 13676 13681
all 13682
+ 148 5
spec 125 13605 1617
spec 13683 13684 13685
spec 13670 1973 13686
= 147 146
imp 13688 89
all 13689
imp 13690 89
+ 1403 1
= 13692 1403
imp 13693 89
all 13694
imp 13695 89
+ 1403 5
= 13598 13697
imp 13698 89
all 13699
imp 13700 89
imp 308 13701
imp 13696 13702
+ 3955 1
= 13704 3955
imp 13705 89
all 13706
imp 13707 89
+ 3955 17
+ 13709 1
+ 3955 5
= 13710 13711
imp 13712 89
all 13713
imp 13714 89
imp 108 13715
imp 13708 13716
all 13717
* 309 252
+ 13719 1
= 13720 112
imp 13721 89
all 13722
imp 13723 89
+ 13719 17
+ 13725 1
= 13726 135
imp 13727 89
all 13728
imp 13729 89
imp 108 13730
imp 13724 13731
all 13732
all 13733
spec 144 148 1617
spec 13734 148 13735
spec 13718 51 13736
spec 13703 5 13737
spec 92 148 1617
mp 13691 13738 13739
mp 387 13740 1617
mp 13658 13687 13741
= 13684 1973
= 13649 1
imp 13744 13668
spec 110 13684 1617
spec 13745 1973 13746
= 1 11483
subst 13748 1973 11806 11956 11954
+ 355 5
spec 11674 5 11675
= 13649 42
refl 13684
law 13753
subst 13752 148 355 10178 13754
subst 13744 13750 11806 13751 13755
subst 13744 11806 1973 13749 13756
mp 13743 13747 13757
mp 13654 13742 13758
mp 13588 13648 13759
mp 13553 13582 13760
= 13558 3299
imp 13762 89
all 13763
imp 13764 89
imp 121 13765
imp 2681 13766
* 748 17
+ 13768 1
= 13769 4058
imp 13770 89
all 13771
imp 13772 89
imp 108 13773
imp 2746 13774
all 13775
* 1802 17
+ 13777 1
= 13778 148
imp 13779 89
all 13780
imp 13781 89
imp 108 13782
imp 2809 13783
all 13784
all 13785
spec 157 329 1617
spec 13786 17 13787
spec 13776 5 13788
spec 13767 1 13789
mp 840 13790 1617
mp 108 13791 1617
mp 13549 13761 13792
intro 13793
intro 13794
intro 13795
gen 13796
gen 13797
gen 13798
gen 13799
mp 853 13544 13800
intro 13801
imp 783 308
all 13803
imp 833 13804
all 13805
imp 720 308
all 13807
ind 833
imp 354 721
spec 723 5 1617
spec 13810 1 13811
mp 720 13812 1617
subst 1952 1 51 13813 2016
spec 92 51 1617
subst 308 51 1 13814 13815
intro 13816
gen 13817
mp 13808 13809 13818
= 5 4047
imp 13820 89
imp 4503 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 4443 13826
imp 3874 89
imp 3667 13828
all 13829
spec 808 17 1617
spec 13830 5 13831
spec 13827 1 13832
mp 783 13833 1617
mp 799 1617 1617
intro 13835
intro 13836
mp 801 1617 13837
intro 13838
dne 13839
subst 4029 5 798 13840 4031
spec 815 112 13026
imp 4503 308
spec 13843 1 1617
mp 797 1617 1617
intro 13845
intro 13846
mp 801 1617 13847
intro 13848
dne 13849
mp 797 13844 13850
mp 308 13842 13851
mp 945 13852 1617
subst 308 798 5 13841 13853
mp 387 1617 13854
intro 13855
gen 13856
mp 804 13834 13857
intro 13858
dne 13859
intro 13860
gen 13861
intro 13862
gen 13863
mp 13806 13819 13864
intro 13865
gen 13866
mp 836 13802 13867
intro 13868
+ 10945 1
= 13870 69
imp 13871 89
all 13872
imp 13873 89
= 304 10945
imp 13875 89
all 13876
imp 13877 89
= 13870 5
imp 13879 89
all 13880
imp 13881 89
imp 13882 308
imp 13878 13883
spec 2506 10945 2507
spec 13884 59 13885
= 51 10945
= 51 1
imp 13888 308
spec 110 51 1617
spec 13889 10945 13890
= 1 10945
refl 10945
law 13893
subst 13892 10945 51 10960 13894
mp 13887 13891 13895
mp 13878 13886 13896
= 13870 148
imp 13898 89
all 13899
imp 13900 89
imp 308 13901
imp 499 13902
= 8358 3299
imp 13904 89
all 13905
imp 13906 89
imp 108 13907
imp 945 13908
all 13909
spec 8373 5 8374
spec 13910 51 13911
spec 13903 1 13912
mp 387 13913 1617
mp 308 13914 1617
mp 13874 13897 13915
intro 13916
intro 13917
gen 13918
gen 13919
mp 817 13869 13920
intro 13921
imp 4509 89
= 112 2624
imp 13924 89
imp 4547 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
s 12017
= 7 13931
imp 13932 89
all 13933
imp 13934 89
* 1 13931
+ 13936 5
= 112 13937
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
imp 13935 13942
imp 13943 89
imp 13944 89
all 13945
imp 5983 89
all 13947
imp 13948 89
all 13949
spec 746 5 1617
spec 13950 1 13951
spec 744 112 13952
= 127 3910
imp 13954 89
imp 4660 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
spec 13958 1 1617
= 127 225
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 223 13966
imp 13967 89
= 395 244
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
imp 242 13973
imp 13974 89
= 395 519
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 518 13980
imp 13981 89
imp 13975 13982
imp 1445 13983
all 13984
all 13985
= 169 1450
imp 13987 89
all 13988
imp 13989 89
+ 1455 17
= 127 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 13990 13996
imp 13997 89
imp 13998 89
imp 13986 13999
imp 14000 89
imp 14001 89
imp 13968 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
spec 4545 17 1617
= 217 6052
imp 14009 89
all 14010
imp 14011 89
+ 6057 51
= 112 14013
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 14012 14018
imp 14019 89
* 256 127
s 14021
= 403 14022
imp 14023 89
all 14024
imp 14025 89
* 1 14022
+ 14027 401
= 252 14028
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
imp 14026 14033
imp 14034 89
imp 1208 14035
imp 510 14036
all 14037
all 14038
imp 14039 13945
imp 14040 89
imp 14041 89
imp 14020 14042
imp 14043 89
spec 14005 5 1617
mp 14020 1617 1617
= 330 1844
imp 14047 89
all 14048
imp 14049 89
* 1264 252
s 14051
= 514 14052
imp 14053 89
all 14054
imp 14055 89
* 1 14052
+ 14057 512
= 395 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14056 14063
imp 14064 89
imp 6800 14065
imp 14050 14066
* 256 395
s 14068
= 1512 14069
imp 14070 89
all 14071
imp 14072 89
* 1 14069
+ 14074 1510
= 309 14075
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14073 14080
imp 14081 89
imp 1084 14082
imp 2686 14083
all 14084
spec 14085 5 1617
spec 14067 1 14086
= 2162 1802
imp 14088 89
all 14089
imp 14090 89
imp 7040 1616
imp 7312 14092
spec 7519 395 7520
spec 14093 748 14094
mp 510 14095 1617
spec 102 395 1617
mp 14091 14096 14097
mp 3878 14087 14098
mp 1208 14099 1617
intro 14100
intro 14101
gen 14102
gen 14103
mp 14039 1617 14104
mp 13944 14105 1617
intro 14106
mp 14041 14046 14107
intro 14108
mp 14044 14045 14109
intro 14110
mp 14007 14008 14111
intro 14112
mp 4547 1617 14113
* 3882 17
s 14115
= 693 14116
imp 14117 89
all 14118
imp 14119 89
* 1 14116
+ 14121 691
= 112 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14120 14127
imp 14128 89
= 563 14116
imp 14130 89
all 14131
imp 14132 89
+ 14121 127
= 112 14134
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 14133 14139
imp 14140 89
* 2650 112
s 14142
= 1557 14143
imp 14144 89
all 14145
imp 14146 89
* 1 14143
+ 14148 252
= 127 14149
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 14147 14154
imp 14155 89
= 7 14143
imp 14157 89
all 14158
imp 14159 89
+ 14148 5
= 127 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14160 14166
imp 14167 89
imp 14168 4671
imp 14156 14169
* 2693 127
s 14171
= 169 14172
imp 14173 89
all 14174
imp 14175 89
* 1 14172
+ 14177 17
= 252 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 14176 14183
imp 14184 89
= 7 14172
imp 14186 89
all 14187
imp 14188 89
+ 14177 5
= 252 14190
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 14189 14195
imp 14196 89
imp 14197 104
imp 14185 14198
all 14199
imp 6800 104
imp 6788 14201
all 14202
all 14203
= 309 664
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 662 14209
imp 14210 89
= 309 676
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
imp 675 14216
imp 14217 89
imp 14218 104
imp 14211 14219
all 14220
all 14221
all 14222
spec 689 17 1617
spec 14223 5 14224
spec 14204 420 14225
spec 14200 112 14226
spec 14170 2624 14227
mp 14141 14228 1617
= 1557 531
imp 14230 89
all 14231
imp 14232 89
= 1743 748
imp 14234 89
all 14235
imp 14236 89
* 748 112
s 14238
= 7 14239
imp 14240 89
all 14241
imp 14242 89
* 1 14239
+ 14244 5
= 127 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14243 14250
imp 14251 89
= 312 14143
imp 14253 89
all 14254
imp 14255 89
+ 14148 310
= 127 14257
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 14256 14262
imp 14263 89
imp 14252 14264
imp 14237 14265
imp 3878 14036
all 14267
spec 14268 127 1617
spec 14266 1 14269
spec 92 420 1617
mp 14233 14270 14271
mp 13944 14272 1617
mp 14129 14229 14273
mp 13924 14114 14274
intro 14275
mp 13927 13961 14276
intro 14277
mp 13960 1617 14278
intro 14279
gen 14280
mp 13946 13953 14281
intro 14282
dne 14283
intro 14284
mp 771 1617 1617
intro 14286
intro 14287
mp 773 1617 14288
intro 14289
dne 14290
mp 771 14285 14291
intro 14292
mp 755 1617 1617
intro 14294
intro 14295
mp 773 1617 14296
intro 14297
dne 14298
mp 755 14293 14299
intro 14300
mp 774 1617 1617
intro 14302
intro 14303
mp 776 1617 14304
intro 14305
dne 14306
mp 774 14301 14307
intro 14308
mp 776 1617 6690
intro 14310
dne 14311
mp 232 14309 14312
intro 14313
mp 777 14314 1617
mp 13930 1617 14315
intro 14316
gen 14317
mp 779 1617 14318
intro 14319
dne 14320
mp 13923 1617 14321
intro 14322
gen 14323
mp 782 1617 14324
intro 14325
dne 14326
intro 14327
gen 14328
gen 14329
gen 14330
mp 809 13922 14331
intro 14332
imp 651 89
all 14334
+ 1032 5
= 14336 17
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 675 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
* 193 5
spec 735 14347 1617
spec 14346 17 14348
imp 683 89
all 14350
imp 14351 89
spec 14350 1 1617
= 14336 252
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
imp 675 14358
imp 14359 89
imp 14360 683
* 958 1
+ 14362 5
= 14363 395
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
imp 5851 14368
imp 14369 89
imp 14370 5860
all 14371
= 644 309
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
imp 242 14377
imp 14378 89
= 309 244
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 242 14384
imp 14385 89
imp 14379 14386
all 14387
all 14388
spec 740 112 1617
spec 14389 17 14390
spec 14372 5 14391
spec 14361 1 14392
mp 651 14393 1617
mp 251 14353 14394
intro 14395
mp 14352 1617 14396
intro 14397
gen 14398
mp 14335 14349 14399
intro 14400
dne 14401
gen 14402
gen 14403
gen 14404
mp 747 14333 14405
intro 14406
mp 242 1617 1617
intro 14408
intro 14409
mp 650 1617 14410
intro 14411
dne 14412
mp 242 1617 14413
mp 648 1617 1617
intro 14415
intro 14416
mp 650 1617 14417
intro 14418
dne 14419
spec 666 1 1617
= 252 1
+ 8227 17
= 14423 42
= 1032 663
spec 66 238 1617
spec 14425 1 14426
refl 644
law 14428
subst 14424 643 243 14427 14429
= 1 14423
subst 14431 644 127 1617 14429
subst 14422 644 244 14430 14432
mp 245 14421 14433
intro 14434
mp 668 1617 14435
intro 14436
gen 14437
mp 647 14420 14438
intro 14439
dne 14440
mp 248 14414 14441
intro 14442
intro 14443
gen 14444
gen 14445
gen 14446
gen 14447
mp 741 14407 14448
intro 14449
= 629 168
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 628 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 734 14460
all 14461
= 7 168
imp 14463 89
all 14464
imp 14465 89
+ 12149 5
= 14467 0
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 14466 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
ind 734
+ 58 0
= 14479 0
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
imp 483 14484
imp 14485 89
spec 14475 0 1617
* 193 0
+ 14488 0
= 14489 0
spec 14481 0 1617
* 6 0
+ 14492 0
= 14493 1
mul0 193
law 14495
add0 14488
law 14497
subst 14494 14488 0 14496 14498
mp 14490 14491 14499
intro 14500
mp 14483 12973 14501
intro 14502
mp 14486 14487 14503
intro 14504
mp 14477 14478 14505
+ 600 5
= 14507 329
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 10442 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
mp 728 1617 1617
intro 14518
intro 14519
mp 730 1617 14520
intro 14521
dne 14522
+ 11556 5
= 14524 420
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
imp 10529 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
= 6 329
imp 14535 89
= 6091 420
imp 14537 89
all 14538
imp 14539 89
+ 600 168
= 14541 329
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 14540 14546
imp 14547 89
spec 14532 6 1617
imp 11379 89
= 1265 5
imp 14551 89
all 14552
imp 14553 89
imp 14550 14554
imp 1616 14555
spec 210 6 1617
spec 14556 329 14557
mp 7472 14558 1617
mp 14536 14559 1617
mp 14540 1617 14560
+ 616 6
= 14562 168
spec 14543 1 1617
+ 421 168
= 14565 1
s 629
+ 421 17
s 14568
= 14569 193
refl 14567
law 14571
subst 14570 629 17 1617 14572
addS 616 5
law 14574
subst 14566 14567 168 14573 14575
mp 14563 14564 14576
intro 14577
mp 14545 14561 14578
intro 14579
mp 14548 14549 14580
intro 14581
mp 14534 1617 14582
intro 14583
+ 600 0
= 14585 329
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 8347 14590
imp 14591 89
spec 14532 0 1617
spec 483 112 1617
mp 8347 1617 14594
* 329 193
+ 14596 0
= 14597 168
spec 14587 193 1617
* 420 6
+ 14600 0
= 14601 1
+ 616 329
+ 421 420
= 14604 1
+ 64 1
+ 64 168
= 14606 14607
= 1 420
subst 13031 6 329 1617 13262
refl 329
law 14611
subst 14609 329 6 14610 14612
+ 58 6
refl 14614
law 14615
subst 14608 6 329 14613 14616
subst 14605 14562 168 14576 14617
mulS 329 1
law 14619
add0 14596
law 14621
subst 14602 14596 14603 14620 14622
subst 14602 14603 168 14618 14623
mp 14598 14599 14624
intro 14625
mp 14589 14595 14626
intro 14627
mp 14592 14593 14628
intro 14629
mp 14534 1617 14630
intro 14631
mp 14536 14584 14632
intro 14633
dne 14634
mp 14534 1617 14635
intro 14636
gen 14637
mp 727 14523 14638
intro 14639
dne 14640
intro 14641
mp 628 1617 1617
intro 14643
intro 14644
mp 730 1617 14645
intro 14646
dne 14647
mp 628 14642 14648
mp 14517 1617 14649
intro 14650
gen 14651
mp 733 1617 14652
intro 14653
dne 14654
intro 14655
gen 14656
mp 14462 14506 14657
gen 14658
mp 736 14450 14659
intro 14660
= 5 51
= 17 51
= 563 6052
imp 14664 89
all 14665
imp 14666 89
+ 6057 127
= 112 14668
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
imp 14667 14673
imp 14674 89
= 112 1
imp 6065 14676
imp 14675 14677
= 169 6014
imp 14679 89
all 14680
imp 14681 89
+ 6019 17
= 127 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 14682 14688
imp 14689 89
= 7 6014
imp 14691 89
all 14692
imp 14693 89
+ 6019 5
= 127 14695
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 14694 14700
imp 14701 89
imp 14702 104
imp 14690 14703
all 14704
= 395 664
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 662 14710
imp 14711 89
= 395 676
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 675 14717
imp 14718 89
imp 14719 104
imp 14712 14720
all 14721
all 14722
all 14723
spec 689 5 1617
spec 14724 1 14725
spec 687 0 14726
spec 14705 17 14727
spec 14678 51 14728
mp 342 14729 1617
mp 232 14730 1617
intro 14731
mp 342 1617 1617
intro 14733
intro 14734
mp 710 1617 14735
intro 14736
dne 14737
mp 342 14732 14738
intro 14739
mp 709 1617 1617
intro 14741
intro 14742
mp 710 1617 14743
intro 14744
dne 14745
mp 709 14740 14746
intro 14747
mp 711 1617 1617
intro 14749
intro 14750
mp 713 1617 14751
intro 14752
dne 14753
mp 711 14748 14754
intro 14755
mp 713 1617 6690
intro 14757
dne 14758
mp 232 14756 14759
intro 14760
mp 714 14761 1617
mp 14663 1617 14762
intro 14763
gen 14764
mp 716 1617 14765
intro 14766
dne 14767
mp 14662 1617 14768
intro 14769
gen 14770
mp 719 1617 14771
intro 14772
dne 14773
intro 14774
gen 14775
gen 14776
mp 724 14661 14777
intro 14778
+ 1032 17
= 14780 252
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 662 14785
imp 14786 89
+ 8400 112
= 14788 395
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 8208 14793
imp 14794 89
= 7 7576
imp 14796 89
all 14797
imp 14798 89
+ 8400 5
= 14800 395
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14799 14805
imp 14806 89
imp 14807 4479
imp 14795 14808
+ 8412 17
= 14810 309
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 7611 14815
imp 14816 89
= 7 7607
imp 14818 89
all 14819
imp 14820 89
+ 8412 5
= 14822 309
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
imp 14821 14827
imp 14828 89
imp 14829 104
imp 14817 14830
all 14831
= 617 400
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
imp 615 14837
imp 14838 89
= 629 400
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 628 14844
imp 14845 89
imp 14846 104
imp 14839 14847
all 14848
all 14849
spec 641 127 1617
spec 14850 237 14851
spec 14832 5 14852
spec 14809 1 14853
+ 7581 5
= 395 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14799 14860
imp 14861 89
imp 14862 14807
+ 8434 5
= 14864 309
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 1075 14869
imp 14870 89
imp 1084 14871
all 14872
= 400 244
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
imp 242 14878
imp 14879 89
= 644 400
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 242 14885
imp 14886 89
imp 14880 14887
all 14888
all 14889
spec 655 127 1617
spec 14890 112 14891
spec 14873 17 14892
spec 14863 5 14893
mp 671 14894 1617
mp 14787 14854 14895
spec 14863 1 14893
mp 683 14897 1617
mp 14360 14896 14898
intro 14899
intro 14900
gen 14901
gen 14902
gen 14903
gen 14904
gen 14905
mp 690 14779 14906
intro 14907
mp 250 1617 14410
intro 14909
dne 14910
mp 242 1617 14911
spec 14782 1 1617
= 14423 1
subst 14914 244 127 8149 14430
mp 645 14913 14915
intro 14916
mp 14784 1617 14917
intro 14918
gen 14919
mp 247 8139 14920
intro 14921
dne 14922
mp 648 14912 14923
intro 14924
intro 14925
gen 14926
gen 14927
gen 14928
gen 14929
mp 656 14908 14930
intro 14931
imp 602 89
all 14933
= 598 14568
= 8780 4142
= 127 112
imp 14936 14937
= 4121 13
= 252 5
imp 14939 14940
all 14941
spec 46 112 1617
spec 14942 17 14943
spec 14938 421 14944
+ 12017 127
= 14946 1
= 395 1
+ 11556 112
+ 12017 112
= 14949 14950
imp 451 4479
imp 121 14952
spec 214 5 1617
spec 14953 1 14954
= 330 531
imp 14956 89
all 14957
imp 14958 89
= 563 748
imp 14960 89
all 14961
imp 14962 89
+ 532 112
= 14964 395
+ 11556 127
= 14966 395
imp 14967 204
imp 14965 14968
imp 14963 14969
= 1557 1802
imp 14971 89
all 14972
imp 14973 89
+ 1449 127
= 14975 309
* 748 1
+ 14977 252
= 14978 309
imp 14979 204
imp 14976 14980
imp 14974 14981
all 14982
= 1743 1844
imp 14984 89
all 14985
imp 14986 89
+ 2088 252
= 14988 400
* 1802 1
+ 14990 17
= 14991 400
imp 14992 204
imp 14989 14993
imp 14987 14994
all 14995
all 14996
= 563 2682
imp 14998 89
all 14999
imp 15000 89
+ 2193 112
= 15002 511
* 1844 1
+ 15004 17
= 15005 511
imp 15006 204
imp 15003 15007
imp 15001 15008
all 15009
all 15010
all 15011
= 598 1509
= 601 1509
imp 15014 204
imp 15013 15015
imp 597 15016
all 15017
all 15018
all 15019
all 15020
spec 610 252 1617
spec 15021 127 15022
spec 15012 17 15023
spec 14997 112 15024
spec 14983 1 15025
spec 14970 5 15026
mp 14959 15027 1617
mp 602 15028 1617
mp 599 15029 1617
mp 108 14955 15030
= 1557 748
imp 15032 89
all 15033
imp 15034 89
= 14946 395
= 14949 395
imp 15037 451
imp 15036 15038
imp 15035 15039
= 1743 1802
imp 15041 89
all 15042
imp 15043 89
+ 1449 252
= 15045 309
+ 14977 127
= 15047 309
imp 15048 204
imp 15046 15049
imp 15044 15050
all 15051
= 1803 1844
imp 15053 89
all 15054
imp 15055 89
+ 2088 395
= 15057 400
imp 15058 14993
imp 15056 15059
all 15060
all 15061
spec 15012 112 15023
spec 15062 17 15063
spec 15052 5 15064
spec 15040 1 15065
mp 597 15066 1617
mp 599 15067 1617
mp 602 15068 1617
mp 204 15031 15069
subst 4029 5 1 15070 4031
subst 1952 1 5 15071 2016
refl 14568
law 15073
subst 14951 5 1 15072 15074
= 1 14964
refl 601
law 15077
subst 15076 601 252 1617 15078
subst 14948 601 14568 15075 15079
subst 14947 252 14568 15080 1617
mp 14935 14945 15081
mp 4670 1617 15082
intro 15083
gen 15084
mp 14934 1617 15085
intro 15086
dne 15087
mp 37 1617 15088
intro 15089
gen 15090
mp 620 1617 15091
intro 15092
dne 15093
intro 15094
mp 633 1617 1617
intro 15096
intro 15097
mp 635 1617 15098
intro 15099
dne 15100
mp 633 15095 15101
intro 15102
mp 635 1617 14645
intro 15104
dne 15105
mp 628 15103 15106
intro 15107
mp 636 15108 1617
intro 15109
mp 621 1617 1617
intro 15111
intro 15112
mp 623 1617 15113
intro 15114
dne 15115
mp 621 15110 15116
intro 15117
mp 615 1617 1617
intro 15119
intro 15120
mp 623 1617 15121
intro 15122
dne 15123
mp 615 15118 15124
intro 15125
mp 624 15126 1617
intro 15127
intro 15128
gen 15129
gen 15130
gen 15131
gen 15132
mp 642 14932 15133
intro 15134
s 14946
+ 15136 1
= 15137 14946
imp 15138 89
all 15139
imp 15140 89
spec 181 598 1617
+ 14964 1
= 15143 14946
imp 15144 89
all 15145
imp 15146 89
= 15137 14964
imp 15148 89
all 15149
imp 15150 89
+ 14238 252
s 15152
+ 15153 1
+ 13768 127
= 15154 15155
imp 15156 89
all 15157
imp 15158 89
+ 15155 1
= 15160 5
imp 15161 89
all 15162
imp 15163 89
= 15154 5
imp 15165 89
all 15166
imp 15167 89
imp 15164 15168
imp 15159 15169
* 1802 127
+ 15171 395
s 15172
+ 15173 1
= 15174 17
imp 15175 89
all 15176
imp 15177 89
= 15174 5
imp 15179 89
all 15180
imp 15181 89
imp 108 15182
imp 15178 15183
all 15184
s 598
spec 125 15186 1617
spec 15185 601 15187
spec 15170 598 15188
+ 12017 531
+ 15190 1
= 15191 14964
imp 15192 89
all 15193
imp 15194 89
= 15137 15190
imp 15196 89
all 15197
imp 15198 89
+ 14238 748
= 15154 15200
imp 15201 89
all 15202
imp 15203 89
+ 15200 1
= 15205 5
imp 15206 89
all 15207
imp 15208 89
imp 15209 15168
imp 15204 15210
spec 15185 14604 15187
spec 15211 601 15212
+ 12017 420
+ 15214 1
= 15215 15190
imp 15216 89
all 15217
imp 15218 89
= 15137 15214
imp 15220 89
all 15221
imp 15222 89
+ 14238 531
= 15154 15224
imp 15225 89
all 15226
imp 15227 89
+ 15224 1
= 15229 5
imp 15230 89
all 15231
imp 15232 89
imp 15233 15168
imp 15228 15234
+ 421 329
spec 15185 15236 15187
spec 15235 14604 15237
= 15186 15236
= 15136 1
imp 15240 15168
spec 110 15186 1617
spec 15241 15236 15242
= 1 15214
addS 421 112
law 15245
refl 15236
law 15247
subst 15244 15236 15186 15246 15248
mp 15239 15243 15249
mp 15223 15238 15250
+ 12017 1
= 15252 12017
imp 15253 89
all 15254
imp 15255 89
+ 14238 1
= 15257 14238
imp 15258 89
all 15259
imp 15260 89
+ 14238 5
= 15229 15262
imp 15263 89
all 15264
imp 15265 89
imp 1786 15266
imp 15261 15267
+ 15171 1
= 15269 15171
imp 15270 89
all 15271
imp 15272 89
+ 15171 17
+ 15274 1
+ 15171 5
= 15275 15276
imp 15277 89
all 15278
imp 15279 89
imp 108 15280
imp 15273 15281
all 15282
+ 6551 1
= 15284 112
imp 15285 89
all 15286
imp 15287 89
+ 6551 17
+ 15289 1
= 15290 135
imp 15291 89
all 15292
imp 15293 89
imp 108 15294
imp 15288 15295
all 15296
all 15297
spec 144 421 1617
spec 15298 421 15299
spec 15283 329 15300
spec 15268 420 15301
spec 92 421 1617
mp 15256 15302 15303
mp 597 15304 1617
mp 15219 15251 15305
mp 15199 15213 15306
+ 532 1
= 15308 14964
imp 15309 89
all 15310
imp 15311 89
= 15191 532
imp 15313 89
all 15314
imp 15315 89
= 15205 13768
imp 15317 89
all 15318
imp 15319 89
= 13769 5
imp 15321 89
all 15322
imp 15323 89
imp 15324 15209
imp 15320 15325
+ 15171 1802
+ 15327 1
= 15328 17
imp 15329 89
all 15330
imp 15331 89
= 15328 5
imp 15333 89
all 15334
imp 15335 89
imp 108 15336
imp 15332 15337
all 15338
spec 125 14604 1617
spec 15339 600 15340
spec 15326 601 15341
* 531 168
+ 15343 1
= 15344 532
imp 15345 89
all 15346
imp 15347 89
= 15191 15343
imp 15349 89
all 15350
imp 15351 89
* 748 329
= 15205 15353
imp 15354 89
all 15355
imp 15356 89
+ 15353 1
= 15358 5
imp 15359 89
all 15360
imp 15361 89
imp 15362 15209
imp 15357 15363
spec 15339 14600 15340
spec 15364 600 15365
= 14604 14600
= 15190 1
imp 15368 15209
spec 110 14604 1617
spec 15369 14600 15370
= 1 15343
mulS 420 5
law 15373
refl 14600
law 15375
subst 15372 14600 14604 15374 15376
mp 15367 15371 15377
mp 15352 15366 15378
= 15358 1449
imp 15380 89
all 15381
imp 15382 89
imp 1616 15383
imp 14237 15384
= 1803 1802
imp 15386 89
all 15387
imp 15388 89
= 13778 2088
imp 15390 89
all 15391
imp 15392 89
imp 108 15393
imp 15389 15394
all 15395
= 1845 112
imp 15397 89
all 15398
imp 15399 89
* 1844 17
+ 15401 1
= 15402 148
imp 15403 89
all 15404
imp 15405 89
imp 108 15406
imp 15400 15407
all 15408
all 15409
spec 157 420 1617
spec 15410 420 15411
spec 15396 6 15412
spec 15385 1 15413
mp 14233 15414 14271
mp 186 15415 1617
mp 15348 15379 15416
mp 15316 15342 15417
= 601 601
spec 15310 17 1617
mp 15419 15420 15078
intro 15421
mp 15312 15418 15422
mp 15195 15307 15423
mp 15151 15189 15424
= 601 598
= 14964 1
imp 15427 15164
spec 110 601 1617
spec 15428 598 15429
= 1 14946
refl 598
law 15432
subst 15431 598 252 1617 15433
subst 15427 252 598 15434 1617
mp 15426 15430 15435
mp 15147 15425 15436
mp 15141 15142 15437
intro 15438
imp 204 89
spec 485 5 2033
mp 15440 15441 1617
mp 186 15439 15442
intro 15443
dne 15444
intro 15445
intro 15446
intro 15447
gen 15448
gen 15449
gen 15450
gen 15451
gen 15452
gen 15453
mp 611 15135 15454
intro 15455
imp 4907 1253
imp 1500 15457
spec 5124 112 5125
spec 15458 51 15459
mp 495 15460 1617
mp 503 15461 1617
mp 1621 5119 15462
intro 15463
dne 15464
intro 15465
mp 504 1617 15466
= 113 0
imp 15468 89
all 15469
imp 15470 89
imp 1117 308
imp 945 15472
spec 2506 17 2507
spec 15473 0 15474
mp 499 15475 1617
imp 14676 1117
spec 110 17 1617
spec 15477 0 15478
mp 505 15479 1617
mp 15471 15476 15480
mp 1302 5146 15481
intro 15482
dne 15483
intro 15484
mp 506 1617 15485
spec 574 1 1617
mp 456 7537 1617
intro 15488
mp 459 5766 15489
intro 15490
mp 462 15487 15491
intro 15492
intro 15493
intro 15494
mp 578 15486 15495
intro 15496
mp 581 15467 15497
intro 15498
intro 15499
intro 15500
intro 15501
intro 15502
intro 15503
gen 15504
gen 15505
gen 15506
gen 15507
mp 593 15456 15508
intro 15509
mp 186 1617 15442
intro 15511
dne 15512
intro 15513
gen 15514
gen 15515
mp 491 15510 15516
intro 15517
imp 1952 89
spec 209 5 10651
imp 912 451
spec 206 5 1617
spec 15521 1 15522
mp 200 15523 1617
mp 204 15520 15524
spec 13161 1 13162
subst 1952 1 5 1617 2016
mp 104 15526 15527
mp 108 1617 15528
intro 15529
mp 15519 15525 15530
intro 15531
gen 15532
gen 15533
mp 487 15518 15534
intro 15535
imp 97 483
spec 175 0 1617
spec 15537 1 15538
mp 97 15539 4925
gen 15540
mp 484 15536 15541
intro 15542
mp 470 1617 1617
intro 15544
intro 15545
mp 472 1617 15546
intro 15547
dne 15548
mp 467 1617 1617
intro 15550
intro 15551
mp 469 15549 15552
intro 15553
dne 15554
mp 383 15555 1617
mp 387 15556 1617
intro 15557
intro 15558
intro 15559
gen 15560
gen 15561
gen 15562
mp 479 15543 15563
intro 15564
imp 709 276
imp 15566 89
imp 15567 89
imp 232 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
= 7 6051
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 308 15581
imp 15582 89
imp 15583 89
imp 15576 15584
imp 15585 89
spec 366 51 1617
spec 287 5 1617
mp 15576 1617 15588
= 1 6051
refl 218
law 15591
subst 15590 218 5 10237 15592
subst 186 5 218 15593 1617
mp 15580 7431 15594
intro 15595
mp 15583 15589 15596
intro 15597
mp 15586 15587 15598
intro 15599
intro 15600
intro 15601
mp 370 5118 15602
intro 15603
mp 373 5117 15604
intro 15605
intro 15606
gen 15607
gen 15608
mp 379 15565 15609
intro 15610
= 51 225
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 223 15616
imp 15617 89
= 51 244
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 242 15623
imp 15624 89
s 452
+ 15626 1
= 15627 258
imp 15628 89
all 15629
imp 15630 89
+ 263 452
= 51 15632
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 15631 15637
imp 15638 89
imp 15625 15639
imp 236 15640
all 15641
all 15642
imp 15618 89
imp 15643 15644
imp 15645 89
imp 15646 89
imp 15618 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
spec 285 51 1617
s 10945
= 217 15654
imp 15655 89
all 15656
imp 15657 89
* 1 15654
+ 15659 51
= 51 15660
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 15658 15665
imp 15666 89
* 168 51
s 15668
= 7 15669
imp 15670 89
all 15671
imp 15672 89
* 1 15669
+ 15674 5
= 51 15675
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 15673 15680
imp 15681 89
+ 13622 1
* 256 51
s 15684
= 15683 15685
imp 15686 89
all 15687
imp 15688 89
* 1 15685
+ 15690 355
= 51 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15689 15696
imp 15697 89
imp 15682 15698
imp 236 15699
all 15700
all 15701
imp 15667 89
imp 15702 15703
imp 15704 89
imp 15705 89
imp 15667 15706
imp 15707 89
spec 15650 51 1617
+ 216 0
= 15710 15654
spec 15656 0 1617
= 15710 1
+ 51 51
= 1 15654
= 15654 1
= 1 15714
= 15714 1
+ 51 0
s 15719
= 15720 193
add0 51
law 15722
refl 15720
law 15724
subst 15721 15719 51 15723 15725
addS 51 0
law 15727
subst 15718 15720 216 15726 15728
refl 15714
law 15730
subst 15717 15714 216 15729 15731
= 15654 193
refl 15654
law 15734
subst 15733 10945 51 10960 15735
subst 15716 216 15714 15732 15736
subst 15715 15654 15714 15737 15735
+ 15714 0
add0 15714
law 15740
= 15710 11414
refl 15710
law 15743
subst 15742 216 15714 15732 15744
subst 15713 15739 15714 15741 15745
subst 15713 15714 15654 15738 15746
mp 15711 15712 15747
intro 15748
mp 15658 1617 15749
* 0 15654
+ 15751 51
= 51 15752
spec 15662 0 1617
= 1 15752
= 15752 1
+ 0 51
spec 3 51 1617
= 15752 11409
= 15751 1
* 0 15714
spec 49 15714 1617
= 15751 48
refl 15751
law 15764
subst 15763 15654 15714 15737 15765
subst 15760 15761 0 15762 15766
refl 15752
law 15768
subst 15759 15751 0 15767 15769
subst 15756 15757 51 15758 15770
subst 15755 15752 51 15771 15769
mp 15753 15754 15772
intro 15773
mp 15664 15750 15774
intro 15775
mp 15667 1617 15776
mp 15702 1617 7532
mp 15667 15778 15776
intro 15779
mp 15705 15777 15780
intro 15781
mp 15708 15709 15782
intro 15783
mp 15652 15653 15784
intro 15785
gen 15786
mp 288 15611 15787
intro 15788
spec 7519 1 7520
spec 10419 5 15790
spec 6374 1 6375
mp 108 15792 1617
mp 187 15793 1617
mp 186 15791 15794
mp 204 15795 1617
mp 7509 7510 15796
intro 15797
dne 15798
intro 15799
intro 15800
gen 15801
gen 15802
mp 215 15789 15803
intro 15804
spec 838 1 1617
+ 420 5
= 15807 1
= 1 133
refl 135
law 15810
subst 15809 135 17 1617 15811
subst 1905 17 135 15812 1937
= 15807 128
+ 51 4142
+ 112 193
+ 127 6
= 1 15817
= 15817 1
+ 127 8992
= 15820 1
+ 51 4195
= 15822 304
spec 9222 1 9223
refl 4174
law 15825
subst 15823 113 4142 15824 15826
+ 127 304
+ 51 128
= 15828 15829
spec 9234 51 9235
spec 15830 1 15831
subst 15821 4174 15815 15827 15832
= 15817 128
refl 15816
law 15835
subst 15834 193 304 11428 15836
subst 15819 4173 15815 15833 15837
subst 15818 15816 15815 15838 15836
+ 4115 1
+ 4171 5
= 15841 1
+ 4171 1
= 15843 15829
spec 10820 112 10821
spec 15844 1 15845
subst 15842 4174 15815 15827 15846
= 15807 13
refl 330
law 15849
subst 15848 329 4115 9824 15850
subst 15808 15840 15815 15847 15851
subst 15808 15815 15816 15839 15852
subst 15814 193 5 5028 15853
subst 15808 135 17 15813 15854
mp 1579 15806 15855
intro 15856
mp 840 1617 15857
intro 15858
gen 15859
mp 196 4970 15860
intro 15861
dne 15862
mp 1582 1617 15863
intro 15864
= 112 113
subst 15866 0 1 3202 3863
subst 14676 25 5 1617 15867
mp 37 1617 15868
intro 15869
dne 15870
mp 1582 1617 15871
intro 15872
mp 192 15865 15873
intro 15874
dne 15875
mp 1582 1617 15876
intro 15877
gen 15878
mp 107 1617 15879
intro 15880
dne 15881
intro 15882
intro 15883
gen 15884
gen 15885
mp 211 15805 15886
intro 15887
= 8 168
imp 15889 89
all 15890
imp 15891 89
imp 488 15892
all 15893
imp 206 15894
all 15895
imp 97 89
imp 15897 1306
all 15898
ind 206
mp 97 1617 4925
intro 15901
dne 15902
intro 15903
gen 15904
mp 15899 15900 15905
= 25 329
imp 15907 89
all 15908
imp 15909 89
spec 175 1 1617
spec 174 17 15911
imp 5055 562
spec 15913 1 1617
= 563 6
imp 15915 89
all 15916
imp 15917 89
imp 1117 15918
spec 175 17 1617
spec 15919 1 15920
mp 121 15921 1617
subst 1586 193 5 5028 15922
mp 1582 1617 15923
intro 15924
mp 912 15914 15925
mp 451 15912 15926
subst 5315 193 5 5028 15927
mp 15910 1617 15928
intro 15929
gen 15930
mp 196 4970 15931
intro 15932
dne 15933
mp 15892 1617 15934
intro 15935
spec 97 6 1617
subst 1263 0 1 3202 15937
mp 15892 1617 15938
intro 15939
mp 192 15936 15940
intro 15941
dne 15942
intro 15943
gen 15944
intro 15945
gen 15946
mp 15896 15906 15947
mp 207 15888 15948
intro 15949
= 193 0
imp 15951 89
= 6 193
imp 15953 89
all 15954
imp 15955 89
imp 15952 15956
imp 198 15957
all 15958
imp 297 89
= 0 193
imp 15961 89
all 15962
imp 15963 89
imp 15960 15964
ind 198
mp 297 1617 4928
intro 15967
dne 15968
intro 15969
mp 15965 15966 15970
= 193 193
spec 15954 1 1617
refl 193
law 15974
mp 15972 15973 15975
intro 15976
intro 15977
intro 15978
gen 15979
mp 15959 15971 15980
mp 199 15950 15981
intro 15982
mp 186 15791 1617
spec 110 1 1617
spec 109 5 15985
subst 4029 5 1 1617 4031
mp 1952 15986 15987
mp 204 15984 15988
mp 7509 7510 15989
intro 15990
intro 15991
gen 15992
gen 15993
mp 190 15983 15994
intro 15995
nz 1
law 15997
+ 5 193
= 15999 11384
+ 1 6
= 16001 11414
imp 16002 1254
+ 1 168
= 16004 13
= 168 5
imp 16005 16006
all 16007
spec 46 193 1617
spec 16008 0 16009
spec 16003 5 16010
+ 17 6
= 16012 1
= 1 3856
refl 11384
law 16015
subst 16014 11384 5 11388 16016
subst 11364 5 11384 16017 1617
+ 17 8992
= 16019 1
+ 17 304
= 16021 11373
spec 9076 51 9077
spec 16022 1 16023
subst 16020 10279 11361 11371 16024
= 16012 25
refl 15999
law 16027
subst 16026 193 304 11428 16028
subst 16013 10278 11361 16025 16029
subst 16013 11361 7 11403 16030
subst 16013 7 11384 16018 16031
mp 16000 16011 16032
mp 15951 15998 16033
mp 89 1617 16034
intro 16035
gen 16036
mp 179 1617 16037
intro 16038
dne 16039
intro 16040
gen 16041
mp 182 15996 16042
intro 16043
spec 13272 1 1617
+ 329 5
= 16046 193
= 1 135
refl 25
law 16049
subst 16048 25 5 1617 16050
subst 4029 5 25 16051 4031
= 16046 1
+ 51 42
s 25
s 135
= 1 16056
= 16056 1
+ 42 51
+ 5 112
+ 16060 51
= 16061 1
+ 1 4113
spec 10280 17 10282
+ 1 4141
+ 5 4146
= 16066 8
refl 16065
law 16068
subst 16067 4141 4113 4145 16069
+ 16060 1
= 16071 9074
spec 22 17 8776
spec 16072 51 16073
subst 16062 16065 16063 16070 16074
subst 16062 16063 16054 16064 16075
s 42
= 1 16061
+ 42 0
s 16079
+ 16060 0
s 16081
= 16082 193
add0 42
law 16084
refl 16080
law 16086
subst 16083 16079 42 16085 16087
addS 42 0
law 16089
subst 16062 16080 16077 16088 16090
refl 16059
law 16092
subst 16078 16059 16077 16091 16093
= 16056 193
spec 4143 1 4144
refl 16055
law 16097
subst 16095 25 42 16096 16098
subst 16058 16077 16059 16094 16099
subst 16058 16059 16054 16076 16100
subst 16057 16055 16054 16101 16098
+ 4115 5
= 16103 1
+ 51 135
= 16105 304
refl 11373
law 16107
subst 16106 25 42 16096 16108
= 15840 4174
spec 10820 17 10821
spec 16110 1 16111
subst 16104 11373 16054 16109 16112
= 16046 13
refl 169
law 16115
subst 16114 168 4113 4161 16116
subst 16053 11372 16054 16113 16117
subst 16053 16054 16055 16102 16118
subst 16047 25 5 16052 16119
mp 170 16045 16120
intro 16121
mp 13274 1617 16122
intro 16123
gen 16124
mp 107 1617 16125
intro 16126
dne 16127
intro 16128
gen 16129
gen 16130
mp 176 16044 16131
intro 16132
spec 130 1 1617
+ 113 5
= 16135 18
= 4196 113
= 4195 112
imp 16137 16138
= 6956 8
= 6955 5
imp 16140 16141
all 16142
spec 40 113 1617
spec 16143 17 16144
spec 16139 5 16145
+ 4195 17
= 16147 1
+ 1 16060
+ 133 5
= 1 16150
= 16150 1
+ 4108 5
= 16153 1
+ 5 4142
spec 32 112 9092
+ 17 4195
= 16157 25
refl 9074
law 16159
subst 16158 113 4142 15824 16160
+ 4108 1
+ 17 128
= 16162 16163
spec 8734 112 8735
spec 16164 1 16165
subst 16154 9074 16155 16161 16166
subst 16154 16155 16149 16156 16167
= 16150 13
spec 9222 5 9223
refl 159
law 16171
subst 16169 135 16060 16170 16172
subst 16152 16071 16149 16168 16173
subst 16151 159 16149 16174 16172
+ 4142 5
+ 5 127
+ 16177 17
= 16178 1
+ 1 135
+ 5 133
= 16181 8
refl 16180
law 16183
subst 16182 135 16060 16170 16184
+ 16177 1
= 16186 4177
spec 22 112 8776
spec 16187 5 16188
subst 16179 16180 16149 16185 16189
= 16147 42
refl 16135
law 16192
subst 16191 113 4142 15824 16193
subst 16148 16176 16149 16190 16194
subst 16148 16149 159 16175 16195
subst 16148 159 18 1617 16196
mp 16136 16146 16197
mp 114 16134 16198
intro 16199
mp 132 1617 16200
intro 16201
gen 16202
mp 162 1617 16203
intro 16204
dne 16205
intro 16206
gen 16207
gen 16208
gen 16209
mp 167 16133 16210
intro 16211
= 13692 146
imp 16213 89
all 16214
imp 16215 89
= 13704 1403
imp 16217 89
all 16218
imp 16219 89
+ 355 3224
+ 1403 16221
= 16222 146
spec 16218 16221 1617
+ 5886 64
+ 3955 16225
= 16226 798
= 1 8622
refl 1037
law 16229
subst 16228 1037 127 1617 16230
subst 8146 127 1037 16231 8148
* 8622 5
+ 5886 16233
+ 3955 16234
* 8622 1
= 16235 16236
= 1 4195
refl 113
law 16239
subst 16238 113 17 1617 16240
subst 1905 17 113 16241 1937
= 16235 1
+ 355 1219
+ 2624 16244
+ 64 16245
* 1037 113
* 8622 4195
= 1 16248
= 16248 1
+ 5 252
* 16251 4142
+ 17 395
* 16253 16177
= 16254 1
+ 64 355
+ 2624 1219
+ 16256 16257
+ 1307 5886
+ 691 5794
+ 16259 16260
= 16261 1
+ 355 16257
+ 64 16263
+ 5886 16260
+ 1307 16265
= 16266 9487
+ 5886 2600
+ 691 10805
= 16268 16269
spec 11836 2624 11837
spec 16270 1219 16271
refl 16264
law 16273
subst 16267 16263 16245 16272 16274
+ 16259 1
+ 1307 10805
= 16276 16277
spec 9597 355 9598
spec 16278 16257 16279
subst 16262 16264 16246 16275 16280
* 5 4142
* 252 4142
+ 16282 16283
* 17 16177
* 395 16177
+ 16285 16286
= 16287 1
+ 16256 16283
+ 16259 16286
= 16290 16276
= 16286 1
+ 3229 1403
+ 9299 3955
= 16294 1
+ 2624 1403
+ 691 3955
= 16297 2600
spec 9306 112 9307
refl 16296
law 16300
subst 16298 1403 1219 16299 16301
+ 1 3955
= 16294 16303
refl 16293
law 16305
subst 16304 3229 2624 9308 16306
subst 16295 16296 16257 16302 16307
* 395 8
+ 9299 9305
= 16309 16310
* 309 8
* 309 5
+ 16313 11980
= 16312 16314
all 16315
spec 74 252 1617
spec 16316 1 16317
spec 16311 112 16318
subst 16292 16293 16257 16308 16319
refl 16289
law 16321
subst 16291 16283 16257 16320 16322
+ 1 16286
= 16287 16324
= 16285 1
+ 59 355
+ 69 5886
= 16328 11673
refl 16327
law 16330
subst 16329 59 64 10865 16331
spec 8845 1 8846
spec 72 112 16333
subst 16326 16327 16256 16332 16334
refl 16284
law 16336
subst 16325 16282 16256 16335 16337
subst 16288 16289 16258 16323 16338
* 16253 1
+ 70 9305
= 16340 16341
* 135 1
+ 882 59
= 16343 16344
all 16345
spec 80 5 1617
spec 16346 252 16347
spec 16342 4142 16348
subst 16255 16284 16258 16339 16349
subst 16255 16258 16246 16281 16350
* 16251 113
* 16253 4195
= 16353 16340
refl 16352
law 16355
subst 16354 113 4142 15824 16356
* 1 4195
= 16248 16358
spec 8937 5 8938
refl 16247
law 16361
subst 16359 1037 16251 16360 16362
subst 16250 16352 16252 16357 16363
subst 16250 16252 16246 16351 16364
subst 16249 16247 16246 16365 16362
+ 2624 355
+ 64 16367
+ 1219 16368
+ 691 5886
+ 1307 16370
+ 5794 16371
= 16372 1
+ 1219 16367
+ 64 16374
+ 5794 16370
+ 1307 16376
= 16377 9487
= 16376 1
+ 1219 355
+ 2624 16380
+ 5794 5886
+ 691 16382
= 16383 2600
+ 5794 1
+ 1 5794
= 16385 16386
spec 15 1219 1617
spec 16387 355 16388
refl 16381
law 16390
subst 16384 16380 16244 16389 16391
+ 5794 2600
+ 691 16385
= 16393 16394
+ 5821 8
+ 5821 1
+ 5 16397
= 16396 16398
all 16399
spec 34 1219 1617
spec 16400 2624 16401
spec 16395 355 16402
subst 16379 16381 16245 16392 16403
refl 16375
law 16405
subst 16378 16374 16245 16404 16406
+ 5794 9487
+ 1307 16385
= 16408 16409
spec 16400 64 16401
spec 16410 16367 16411
subst 16373 16375 16246 16407 16412
* 1037 1
+ 355 16414
+ 1219 16415
+ 5794 16234
= 16417 16385
= 16234 1
+ 64 2624
+ 355 16420
+ 1307 691
+ 5886 16422
= 16423 1
+ 355 2624
+ 64 16425
+ 5886 691
+ 1307 16427
= 16428 9487
spec 11674 2624 11675
refl 16426
law 16431
subst 16429 16425 16367 16430 16432
+ 5886 9487
= 16434 16277
spec 11836 64 11837
spec 16435 2624 16436
subst 16424 16426 16368 16433 16437
= 16234 10805
= 16233 1
* 16251 1
* 16253 5
= 16442 1
+ 59 3229
+ 69 9299
= 16445 1
+ 64 3229
+ 1307 9299
= 16448 9487
refl 16447
law 16450
subst 16449 3229 2624 9308 16451
= 16445 9312
refl 16444
law 16454
subst 16453 59 64 10865 16455
subst 16446 16447 16420 16452 16456
spec 16342 1 16348
subst 16443 16444 16420 16457 16458
= 16233 64
refl 16414
law 16461
subst 16460 1037 16251 16360 16462
subst 16440 16441 16420 16459 16463
refl 16415
law 16465
subst 16439 16414 16420 16464 16466
subst 16419 16421 16368 16438 16467
refl 16416
law 16469
subst 16418 16415 16368 16468 16470
+ 1 16234
= 16235 16472
+ 1403 16415
refl 16474
law 16475
subst 16473 1403 1219 16299 16476
subst 16243 16416 16369 16471 16477
subst 16243 16369 16246 16413 16478
subst 16243 16246 16247 16366 16479
subst 16237 113 17 16242 16480
subst 16227 1037 127 16232 16481
mp 16223 16224 16482
intro 16483
mp 16220 1617 16484
intro 16485
gen 16486
mp 116 1617 16487
intro 16488
dne 16489
mp 16216 1617 16490
intro 16491
gen 16492
mp 131 1617 16493
intro 16494
dne 16495
intro 16496
intro 16497
gen 16498
gen 16499
gen 16500
gen 16501
mp 158 16212 16502
intro 16503
+ 4105 1
= 16505 133
imp 16506 89
all 16507
imp 16508 89
+ 1406 1
= 16510 4105
imp 16511 89
all 16512
imp 16513 89
+ 4105 8
= 16515 133
spec 16512 8 1617
+ 1406 18
= 16518 4142
+ 8622 1
= 16518 16520
= 16518 1
+ 5 4168
+ 1 16523
+ 1037 113
+ 8622 4195
= 1 16526
= 16526 1
+ 16251 4142
+ 16253 16177
= 16530 1
+ 1 4168
+ 5 16532
spec 32 4168 9092
+ 252 4142
+ 5 16535
+ 395 16177
+ 17 16537
= 16538 25
= 16537 1
+ 1 4105
+ 5 1406
= 16542 8
spec 8937 112 8938
refl 16541
law 16545
subst 16543 4105 4168 16544 16546
+ 309 8
+ 5 2162
= 16548 16549
all 16550
spec 34 252 1617
spec 16551 1 16552
spec 4133 112 16553
subst 16540 16541 16532 16547 16554
refl 16536
law 16556
subst 16539 16535 16532 16555 16557
+ 16253 1
+ 17 2057
= 16559 16560
spec 8734 252 8735
spec 16561 4142 16562
subst 16531 16536 16533 16558 16563
subst 16531 16533 16524 16534 16564
+ 16251 113
+ 16253 4195
= 16567 16559
refl 16566
law 16569
subst 16568 113 4142 15824 16570
+ 1 4195
= 16526 16572
refl 16525
law 16574
subst 16573 1037 16251 16360 16575
subst 16528 16566 16529 16571 16576
subst 16528 16529 16524 16565 16577
subst 16527 16525 16524 16578 16575
+ 4168 13
+ 127 395
+ 16581 8786
= 16582 1
+ 1 16251
+ 112 16584
+ 5 16253
+ 127 16586
= 16587 1
+ 112 16251
+ 1 16589
+ 127 16253
+ 5 16591
= 16592 8
+ 127 25
= 16594 16163
spec 9234 5 9235
spec 16595 252 16596
refl 16590
law 16598
subst 16593 16589 16523 16597 16599
spec 4178 16251 9242
subst 16588 16590 16524 16600 16601
+ 252 13
+ 112 16603
+ 395 8786
+ 127 16605
= 16606 128
= 16605 1
+ 1 1037
+ 5 8622
= 16610 8
refl 16609
law 16612
subst 16611 1037 16251 16360 16613
spec 4133 5 16553
subst 16608 16609 16584 16614 16615
refl 16604
law 16617
subst 16607 16603 16584 16616 16618
+ 16581 1
+ 127 2057
= 16620 16621
+ 1037 1
= 16623 9231
all 16624
spec 23 112 1617
spec 16625 252 16626
spec 16622 13 16627
subst 16583 16604 16585 16619 16628
subst 16583 16585 16524 16602 16629
+ 4168 8
+ 16581 18
= 16632 16620
refl 16631
law 16634
subst 16633 8 13 9034 16635
+ 1 18
= 16518 16637
refl 16515
law 16639
subst 16638 4105 4168 16544 16640
subst 16522 16631 16580 16636 16641
subst 16522 16580 16524 16630 16642
subst 16522 16524 16525 16579 16643
subst 16521 113 17 16242 16644
subst 16519 1037 127 16232 16645
mp 16516 16517 16646
intro 16647
mp 16514 1617 16648
intro 16649
gen 16650
mp 116 1617 16651
intro 16652
dne 16653
mp 16509 1617 16654
intro 16655
gen 16656
mp 131 1617 16657
intro 16658
dne 16659
intro 16660
intro 16661
gen 16662
gen 16663
gen 16664
gen 16665
mp 145 16504 16666
intro 16667
= 4176 17
spec 13184 8 1617
+ 252 18
= 16671 1
= 16671 13
= 1 6955
subst 16674 4195 112 1617 7089
refl 112
law 16676
subst 10607 112 4195 16675 16677
+ 1 16177
+ 6955 5
= 1 16680
= 16680 1
+ 7265 5
= 16683 1
+ 5 8780
spec 32 127 9092
+ 17 1037
= 16687 25
spec 4122 1 4123
refl 4177
law 16690
subst 16688 128 8780 16689 16691
+ 7265 1
+ 17 1501
= 16693 16694
spec 8734 127 8735
spec 16695 1 16696
subst 16684 4177 16685 16692 16697
subst 16684 16685 16679 16686 16698
= 16680 13
spec 4122 5 4123
refl 4196
law 16702
subst 16700 4195 16177 16701 16703
subst 16682 16186 16679 16699 16704
subst 16681 4196 16679 16705 16703
+ 127 13
+ 252 8786
= 16708 1
+ 5 6955
= 16710 8
refl 16572
law 16712
subst 16711 4195 16177 16701 16713
spec 4134 1 4135
spec 9233 5 16715
subst 16709 16572 16679 16714 16716
= 16671 1501
refl 4176
law 16719
subst 16718 8 13 9034 16720
subst 16672 16707 16679 16717 16721
subst 16672 16679 4196 16706 16722
subst 16673 4195 112 16678 16723
subst 16672 113 17 16242 16724
mp 16669 16670 16725
intro 16726
mp 13186 1617 16727
intro 16728
gen 16729
mp 116 1617 16730
intro 16731
dne 16732
mp 8290 1617 16733
intro 16734
gen 16735
mp 116 1617 16736
intro 16737
dne 16738
intro 16739
intro 16740
gen 16741
gen 16742
gen 16743
mp 126 16668 16744
intro 16745
= 11384 1
spec 106 0 1617
= 3856 1
subst 16749 5 1 1617 11388
mp 16747 16748 16750
intro 16751
intro 16752
gen 16753
gen 16754
mp 111 16746 16755
intro 16756
= 11409 193
spec 100 51 1617
= 1 6
subst 16760 193 304 11428 15975
subst 11413 304 193 16761 11411
mp 16758 16759 16762
intro 16763
gen 16764
mp 103 16757 16765
intro 16766
spec 95 1 1617
spec 3 1 1617
mp 3 16768 16769
intro 16770
gen 16771
mp 98 16767 16772
intro 16773
= 11414 1
spec 90 0 1617
mp 16775 16776 11418
intro 16777
gen 16778
mp 93 16774 16779
intro 16780
* 69 193
* 5 193
* 17 16783
= 16782 16784
imp 84 16785
all 16786
* 59 0
* 1 0
* 5 16789
= 16788 16790
ind 84
* 69 0
= 16793 1
* 5 0
= 4942 70
= 1 16795
mul0 1
law 16798
refl 16789
law 16800
subst 16797 16789 0 16799 16801
refl 16795
law 16803
subst 16796 0 16789 16802 16804
= 1 4942
mul0 5
law 16807
subst 16806 16795 0 16808 16804
subst 3191 16795 16790 16805 16809
mul0 59
law 16811
subst 16794 0 16790 16810 16812
mp 16791 16792 16813
* 934 6
= 16815 1
+ 82 69
* 934 5
+ 16818 934
= 16819 1
+ 83 69
+ 12088 934
= 16822 1
+ 59 5
* 17 16824
+ 69 17
* 112 16826
= 16827 882
* 17 6
= 1 16829
mulS 5 1
law 16831
refl 16783
law 16833
subst 16830 16783 16824 16832 16834
refl 16825
law 16836
subst 16828 16824 16783 16835 16837
= 1 16827
+ 69 1
* 112 16840
+ 12088 882
= 16841 16842
spec 9663 59 9664
spec 16843 5 16844
subst 16839 16825 16821 16845 16837
subst 16823 16825 16784 16838 16846
= 16819 11170
refl 16817
law 16849
subst 16848 82 83 1617 16850
subst 16820 16821 16784 16847 16851
mulS 69 1
law 16853
subst 16816 16817 16784 16852 16854
intro 16855
gen 16856
mp 16787 16814 16857
gen 16858
gen 16859
mp 87 16781 16860
intro 16861
+ 112 17
* 16863 5
= 16864 1
* 1 18
* 5 16863
= 16867 1
+ 4804 64
+ 355 1307
= 16870 1
+ 70 64
+ 148 1307
= 16873 4881
spec 66 1 1617
spec 65 5 16875
refl 16872
law 16877
subst 16874 64 59 16876 16878
+ 1 1307
= 16870 16880
spec 65 17 16875
refl 16869
law 16883
subst 16881 4804 70 16882 16884
subst 16871 16872 77 16879 16885
* 5 113
+ 355 59
= 16887 16888
spec 73 17 8881
spec 16889 5 16890
subst 16868 16869 77 16886 16891
* 16863 1
* 1 16863
= 16893 16894
spec 66 18 1617
spec 16895 1 16896
subst 16865 16866 77 16892 16897
gen 16898
gen 16899
gen 16900
mp 81 16862 16901
intro 16902
* 17 15999
* 17 193
+ 69 16905
= 16904 16906
imp 72 16907
all 16908
* 5 11414
+ 59 16795
= 16910 16911
ind 72
* 17 11384
= 16914 1
= 69 1
+ 59 0
+ 69 0
= 16918 16840
refl 16917
law 16920
subst 16919 0 16795 16809 16921
= 1 16918
add0 59
law 16924
subst 16923 16917 59 16925 16921
subst 16916 16917 16911 16922 16926
= 16914 70
refl 16910
law 16929
subst 16928 11414 1 11418 16930
subst 16915 59 16911 16927 16931
mp 16912 16913 16932
* 112 16012
= 16934 1
* 17 9
s 18
* 112 16937
= 16938 1
+ 68 17
* 112 18
+ 16941 112
= 16942 1
+ 71 17
+ 934 148
+ 16945 112
= 16946 1
+ 70 17
+ 69 16948
+ 148 112
+ 934 16950
+ 934 1
= 16951 16952
* 112 6
= 1 16954
mulS 17 1
law 16956
refl 16905
law 16958
subst 16955 16905 16948 16957 16959
refl 16949
law 16961
subst 16953 16948 16905 16960 16962
+ 16945 1
+ 934 4881
= 16964 16965
+ 3731 5
+ 16967 1
+ 3731 8
= 16968 16969
all 16970
spec 23 69 1617
spec 16971 70 16972
spec 16966 17 16973
subst 16947 16949 16906 16963 16974
= 16942 4142
refl 16940
law 16977
subst 16976 68 71 1617 16978
subst 16943 16944 16906 16975 16979
mulS 17 8
law 16981
subst 16939 16940 16906 16980 16982
= 16934 882
addS 5 1
law 16985
refl 16904
law 16987
subst 16984 15999 9 16986 16988
subst 16935 16936 16906 16983 16989
intro 16990
gen 16991
mp 16909 16933 16992
gen 16993
gen 16994
mp 75 16903 16995
intro 16996
= 16783 14347
imp 65 16998
all 16999
= 16789 48
ind 65
= 16795 1
* 0 5
= 1 17004
spec 49 1 1617
refl 48
law 17007
subst 17005 48 0 17006 17008
subst 17003 0 48 17009 16799
mp 17001 17002 17010
= 16829 1
= 16826 1
+ 64 5
* 6 17
= 1 17015
spec 62 1 1617
spec 61 5 17017
refl 14347
law 17019
subst 17016 14347 17014 17018 17020
= 16826 42
refl 16824
law 17023
subst 17022 59 64 1617 17024
subst 17013 17014 14347 17021 17025
subst 17012 16824 14347 17026 16832
intro 17027
gen 17028
mp 17000 17011 17029
gen 17030
mp 67 16997 17031
intro 17032
* 6 193
+ 16783 193
= 17034 17035
imp 61 17036
all 17037
+ 16789 0
= 14488 17039
ind 61
= 14492 1
+ 16795 0
= 1 17043
add0 16789
law 17045
refl 17039
law 17047
subst 17044 17039 16789 17046 17048
subst 3191 16789 17039 17049 16802
subst 17042 0 17039 17050 14496
mp 17040 17041 17051
* 168 6
= 17053 1
+ 11638 168
= 17055 1
+ 60 6
+ 69 5
+ 17058 168
= 17059 1
+ 60 5
s 17061
+ 17058 17
s 17063
= 17064 1
+ 16824 1
s 17066
+ 16826 5
s 17068
= 17069 1
+ 16824 193
+ 16826 6
= 17072 16001
refl 17071
law 17074
subst 17073 16824 16783 16835 17075
= 1 17072
addS 16824 1
law 17078
subst 17077 17071 17067 17079 17075
subst 17070 17071 17035 17076 17080
= 17064 193
+ 17058 1
+ 16840 5
= 17083 17084
+ 1020 1
+ 16952 5
= 17086 17087
all 17088
spec 29 59 1617
spec 17089 1 17090
spec 17085 5 17091
refl 17062
law 17093
subst 17082 17061 17066 17092 17094
subst 17065 17067 17035 17081 17095
addS 60 5
law 17097
subst 17060 17062 17035 17096 17098
= 17055 16004
subst 17100 58 60 1617 14616
subst 17056 17057 17035 17099 17101
mulS 6 1
law 17103
subst 17054 14614 17035 17102 17104
intro 17105
gen 17106
mp 17038 17052 17107
gen 17108
mp 63 17033 17109
intro 17110
* 51 193
= 17112 193
imp 56 17113
all 17114
* 51 0
= 17116 0
ind 56
mul0 51
law 17119
mp 17117 17118 17120
* 51 6
= 17122 1
+ 55 51
+ 218 51
= 17125 1
+ 55 0
s 17127
+ 218 0
s 17129
= 17130 1
subst 13462 55 1 1617 13464
= 17130 193
add0 55
law 17134
refl 17128
law 17136
subst 17133 17127 55 17135 17137
subst 17131 13455 193 17132 17138
addS 55 0
law 17140
subst 17126 17128 193 17139 17141
mulS 51 1
law 17143
subst 17123 17124 193 17142 17144
intro 17145
gen 17146
mp 17115 17121 17147
mp 57 17111 17148
intro 17149
= 8828 1
+ 16789 1
+ 16795 5
= 17153 1
= 17153 13
refl 17152
law 17156
subst 17155 16789 0 16799 17157
subst 17154 2 1 16769 17158
mulS 1 0
law 17160
subst 17151 17152 1 17159 17161
gen 17162
mp 54 17150 17163
intro 17164
* 0 193
= 17166 0
imp 49 17167
all 17168
* 0 0
= 17170 0
ind 49
mul0 0
law 17173
mp 17171 17172 17174
* 0 6
= 17176 1
+ 48 0
+ 17004 0
= 17179 1
add0 48
law 17181
subst 17180 48 0 1617 17182
mulS 0 1
law 17184
subst 17177 17178 0 17183 17185
intro 17186
gen 17187
mp 17169 17175 17188
mp 50 17165 17189
intro 17190
= 113 25
imp 17192 4670
= 128 8
= 127 5
imp 17194 17195
all 17196
spec 40 17 1617
spec 17197 5 17198
spec 17193 1 17199
= 135 1
= 16060 1
spec 14 5 11410
subst 17202 13 8 17203 1617
subst 17201 42 8 17204 16096
mp 36 17200 17205
intro 17206
gen 17207
gen 17208
gen 17209
mp 47 17191 17210
intro 17211
+ 17 193
= 17213 15999
imp 17214 37
imp 38 17215
all 17216
= 11384 11414
imp 17218 104
ind 38
subst 16749 11414 1 11418 1617
subst 4479 11384 1 17221 16017
intro 17222
mp 17219 17220 17223
= 16055 9
inj 25 8
law 17226
+ 112 6
= 17228 1
subst 17229 15999 9 16986 1617
= 1 17228
addS 17 1
law 17232
refl 17213
law 17234
subst 17231 17213 16055 17233 17235
subst 16058 17213 9 17230 17236
mp 17225 17227 17237
mp 36 1617 17238
intro 17239
intro 17240
gen 17241
mp 17217 17224 17242
gen 17243
gen 17244
mp 41 17212 17245
intro 17246
+ 112 18
= 17248 1
+ 16863 5
= 17250 1
+ 8786 1
+ 17 112
+ 17253 1
= 17254 9514
spec 8734 17 8735
spec 17255 1 17256
= 17250 13
spec 4143 5 4144
refl 19
law 17260
subst 17258 18 8786 17259 17261
subst 17251 17252 31 17257 17262
= 1 17250
+ 16863 1
= 17265 9513
spec 4198 5 4199
spec 17266 1 17267
subst 17264 19 20 17268 17261
subst 17249 19 31 17263 17269
gen 17270
gen 17271
gen 17272
mp 35 17247 17273
intro 17274
+ 17 13
+ 135 17
= 1 17277
spec 4198 1 4199
spec 8733 5 17279
refl 26
law 17281
subst 17278 26 17276 17280 17282
= 17248 113
refl 20
law 17285
subst 17284 8 13 9034 17286
subst 17249 17276 26 17283 17287
subst 17251 20 26 17288 17268
gen 17289
gen 17290
gen 17291
mp 30 17275 17292
intro 17293
+ 18 193
+ 17 15999
= 17295 17296
imp 21 17297
all 17298
+ 8 0
+ 5 11414
= 17300 17301
ind 21
+ 18 0
= 17304 1
= 18 25
= 1 11384
refl 11414
law 17308
subst 17307 11414 1 11418 17309
refl 8
law 17311
subst 17306 1 11414 17310 17312
add0 8
law 17314
subst 17305 8 17301 17313 17315
mp 17302 17303 17316
+ 16863 6
= 17318 1
s 19
s 17250
= 17321 1
s 20
s 17248
= 17324 1
+ 17 9
+ 112 16937
= 17327 113
= 1 16012
subst 17329 15999 9 16986 16028
refl 17326
law 17331
subst 17328 9 15999 17330 17332
= 1 17327
addS 17 8
law 17335
subst 17334 17326 17323 17336 17332
subst 17325 17326 17296 17333 17337
= 17321 193
refl 17320
law 17340
subst 17339 19 20 1617 17341
subst 17322 17323 17296 17338 17342
addS 18 1
law 17344
subst 17319 17320 17296 17343 17345
intro 17346
gen 17347
mp 17299 17317 17348
gen 17349
gen 17350
mp 24 17294 17351
intro 17352
= 15999 11356
imp 14 17354
all 17355
= 11414 2
ind 14
+ 0 5
= 1 17359
refl 2
law 17361
subst 17360 2 1 16769 17362
subst 16747 1 2 17363 11418
mp 17357 17358 17364
= 16937 1
s 13
= 1 11359
spec 11 1 1617
spec 10 5 17369
subst 17368 11356 17367 17370 11430
= 16937 193
refl 9
law 17373
subst 17372 8 13 1617 17374
subst 17366 17367 11356 17371 17375
subst 16013 9 11356 17376 16986
intro 17377
gen 17378
mp 17356 17365 17379
gen 17380
mp 16 17353 17381
intro 17382
+ 6 193
s 15999
= 17384 17385
imp 10 17386
all 17387
+ 193 0
= 17389 11415
ind 10
+ 6 0
= 17392 1
subst 15953 1 11414 17310 15975
add0 193
law 17395
subst 17393 193 11415 17394 17396
mp 17390 17391 17397
+ 168 6
= 17399 1
s 7
s 11362
= 17402 1
s 9
s 16937
= 17405 193
refl 17404
law 17407
subst 17406 9 15999 17330 17408
= 17402 193
refl 17401
law 17411
subst 17410 7 9 1617 17412
subst 17403 17404 17385 17409 17413
addS 6 1
law 17415
subst 17400 17401 17385 17414 17416
intro 17417
gen 17418
mp 17388 17398 17419
gen 17420
mp 12 17383 17421
intro 17422
+ 0 193
= 17424 193
imp 3 17425
all 17426
+ 0 0
= 17428 0
ind 3
add0 0
law 17431
mp 17429 17430 17432
+ 0 6
= 17434 1
s 2
s 17359
= 17437 193
refl 17436
law 17439
subst 17438 2 1 1617 17440
addS 0 1
law 17442
subst 17435 17436 193 17441 17443
intro 17444
gen 17445
mp 17427 17433 17446
mp 4 17423 17447"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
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
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (n4 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n1 = (Nat.succ n3))))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = (n4 * (Nat.succ (Nat.succ 0)))))))))))) → (n1 = (Nat.succ n3)))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) :=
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
