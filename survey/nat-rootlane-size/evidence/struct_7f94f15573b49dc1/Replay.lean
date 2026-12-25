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
v n3
= 16 1
imp 17 4
= 10 9
imp 19 6
all 20
imp 21 6
+ 8 3
v n4
= 23 24
imp 25 6
all 26
imp 27 6
v n1
* 8 29
s 30
= 10 31
imp 32 6
all 33
imp 34 6
* 3 31
+ 36 8
= 0 37
imp 38 6
all 39
imp 40 6
imp 41 6
imp 35 42
imp 43 6
s 0
+ 45 3
v n6
= 46 47
imp 48 6
all 49
imp 50 6
s 29
+ 52 3
* 45 16
s 54
= 53 55
imp 56 6
all 57
imp 58 6
* 3 55
+ 60 29
= 24 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 59 66
imp 67 6
* 29 9
s 69
+ 70 3
s 45
* 72 16
s 73
= 71 74
imp 75 6
all 76
imp 77 6
* 3 74
+ 79 69
= 24 80
imp 81 6
all 82
imp 83 6
imp 84 6
imp 78 85
imp 86 6
imp 68 87
imp 51 88
all 89
all 90
s 16
+ 92 3
s 24
* 94 29
s 95
= 93 96
imp 97 6
all 98
imp 99 6
* 3 96
+ 101 16
= 0 102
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
imp 44 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
+ 29 3
v n5
= 122 123
imp 124 6
all 125
imp 126 6
s 123
+ 128 3
= 129 69
imp 130 6
all 131
imp 132 6
imp 133 6
imp 127 134
imp 135 6
imp 136 6
imp 121 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 28 142
imp 22 143
imp 144 6
imp 18 145
imp 146 6
imp 147 6
imp 15 148
imp 149 6
s 3
= 29 151
imp 150 152
all 153
imp 7 154
imp 155 6
imp 5 156
imp 157 6
= 122 0
imp 159 6
all 160
imp 161 6
imp 158 162
all 163
= 93 29
imp 165 6
all 166
imp 167 6
imp 121 168
all 169
imp 164 170
imp 170 164
imp 172 6
imp 171 173
imp 174 6
all 175
all 176"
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
imp 562 956
imp 1394 1720
imp 1578 1721
imp 1500 1722
all 1723
all 1724
all 1725
all 1726
all 1727
imp 1500 1589
all 1729
all 1730
all 1731
all 1732
all 1733
imp 1394 562
imp 956 1735
imp 1578 1736
imp 945 1737
imp 1500 1738
all 1739
all 1740
all 1741
all 1742
all 1743
imp 1306 191
all 1745
all 1738
all 1747
all 1748
all 1749
all 1750
imp 1586 1582
imp 1394 1752
imp 1578 1753
imp 945 1754
all 1755
all 1756
all 1757
all 1758
all 1759
= 330 5
imp 1761 89
all 1762
imp 1763 89
imp 1688 1764
all 1765
imp 505 89
imp 1507 191
= 1557 1659
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1556 1773
imp 1774 89
imp 1775 89
imp 1688 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 945 1781
imp 1658 1782
imp 1783 89
imp 1768 1784
imp 1785 89
imp 1786 89
imp 1654 1787
imp 1788 89
imp 1789 194
all 1790
imp 1767 1791
imp 1792 89
imp 1629 1793
imp 1794 89
imp 1795 204
all 1796
imp 1766 1797
imp 1797 1766
hyp
imp 1789 89
all 1801
= 330 1659
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 451 1807
imp 1808 89
imp 1809 89
imp 1688 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 387 1815
imp 1658 1816
imp 1817 89
imp 394 1818
imp 1819 89
imp 1820 89
imp 1654 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
spec 1336 216 1800
spec 1826 17 1827
= 563 17
imp 1829 89
all 1830
imp 1831 89
= 127 0
imp 1833 191
imp 1833 89
= 252 0
imp 1836 191
= 304 395
imp 1838 89
all 1839
imp 1840 89
= 8 309
imp 1842 89
all 1843
imp 1844 89
s 309
+ 1846 1
= 1847 1659
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
imp 1854 89
imp 1688 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1841 1860
imp 1658 1861
imp 1862 89
imp 1837 1863
imp 1864 89
imp 1865 89
imp 1654 1866
imp 1867 89
imp 1868 194
all 1869
imp 1835 1870
imp 1871 89
imp 1834 1872
imp 1873 89
imp 1874 89
all 1875
spec 1718 112 1800
= 1557 112
imp 1878 89
all 1879
imp 1880 89
imp 1445 1674
all 1882
all 1883
= 1557 1450
imp 1885 89
all 1886
imp 1887 89
+ 1455 252
= 17 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
imp 1896 89
imp 1884 1897
imp 1898 89
imp 1899 89
imp 232 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
= 169 127
imp 1909 89
all 1910
imp 1911 89
imp 1653 393
imp 1833 393
imp 510 1674
all 1915
all 1916
imp 1917 547
imp 1918 89
imp 1919 89
imp 232 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
= 8 395
imp 1929 89
all 1930
imp 1931 89
+ 748 1
= 1933 1659
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
imp 1940 89
imp 1928 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1487 1946
imp 1658 1947
imp 1948 89
imp 1914 1949
imp 1950 89
imp 1951 89
imp 1913 1952
imp 1953 89
imp 1653 505
imp 1836 505
imp 1884 1541
imp 1957 89
imp 1958 89
imp 232 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 1855
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1841 1972
imp 1658 1973
imp 1974 89
imp 1956 1975
imp 1976 89
imp 1977 89
imp 1955 1978
imp 1979 89
= 330 252
imp 1981 89
all 1982
imp 1983 89
= 169 511
imp 1985 89
all 1986
imp 1987 89
imp 1988 1674
all 1989
all 1990
* 1846 5
s 1992
= 330 1993
imp 1994 89
all 1995
imp 1996 89
* 1 1993
+ 1998 112
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1997 2004
imp 2005 89
imp 2006 89
imp 1991 2007
imp 2008 89
imp 2009 89
imp 232 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
= 1933 5
imp 2019 89
all 2020
imp 2021 89
imp 2018 2022
imp 1984 2023
imp 1980 2024
imp 1658 2025
imp 1653 1507
= 395 0
imp 2028 1507
= 304 309
imp 2030 89
all 2031
imp 2032 89
= 8 400
imp 2034 89
all 2035
imp 2036 89
s 400
+ 2038 1
= 2039 1659
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2018 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2033 2052
imp 1658 2053
imp 2054 89
imp 2029 2055
imp 2056 89
imp 2057 89
imp 2027 2058
imp 2059 89
= 1847 5
imp 2061 89
all 2062
imp 2063 89
imp 1688 2064
imp 1832 2065
imp 2060 2066
imp 1658 2067
all 2068
= 309 0
imp 2070 505
= 304 400
imp 2072 89
all 2073
imp 2074 89
= 8 511
imp 2076 89
all 2077
imp 2078 89
s 511
+ 2080 1
= 2081 1659
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
imp 2088 89
imp 1967 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2075 2094
imp 1658 2095
imp 2096 89
imp 2071 2097
imp 2098 89
imp 2099 89
imp 1955 2100
imp 2101 89
= 2039 5
imp 2103 89
all 2104
imp 2105 89
imp 1688 2106
imp 1582 2107
imp 2102 2108
imp 1658 2109
all 2110
all 2111
imp 1967 1776
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 945 2117
imp 1658 2118
imp 2119 89
imp 1508 2120
imp 2121 89
imp 2122 89
imp 1955 2123
imp 2124 89
imp 1688 1586
imp 1582 2126
imp 2125 2127
imp 1658 2128
all 2129
all 2130
all 2131
spec 1733 216 1800
spec 2132 127 2133
spec 2112 5 2134
spec 2069 112 2135
spec 2026 17 2136
spec 92 216 1800
mp 1658 2137 2138
mp 1954 2139 1800
mp 1871 1800 1800
intro 2141
intro 2142
mp 1873 1800 2143
intro 2144
dne 2145
mp 1835 2146 1800
spec 1869 5 2147
mp 1954 2148 1800
imp 1836 89
imp 2028 191
imp 1688 2047
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2033 2156
imp 1658 2157
imp 2158 89
imp 2151 2159
imp 2160 89
imp 2161 89
imp 1654 2162
imp 2163 89
imp 2164 194
all 2165
imp 2150 2166
imp 2167 89
imp 1837 2168
imp 2169 89
imp 2170 1556
spec 2171 1 1800
mp 1874 2172 1800
subst 1556 1 6 2149 2173
mp 1912 2140 2174
mp 1908 2175 1800
mp 1881 1800 2176
intro 2177
gen 2178
mp 1876 1877 2179
intro 2180
dne 2181
mp 1832 1800 2182
intro 2183
gen 2184
mp 1802 1828 2185
intro 2186
dne 2187
mp 1764 1800 2188
intro 2189
= 1 112
refl 17
law 2192
subst 2191 17 0 1800 2193
imp 1928 308
imp 1688 308
all 2196
= 304 216
imp 2198 89
all 2199
imp 2200 89
spec 835 216 1800
spec 483 51 1800
mp 2201 2202 2203
spec 2197 5 2204
spec 2195 1 2205
mp 1688 2206 1800
subst 292 0 17 2194 2207
mp 1764 1800 2208
intro 2209
mp 1767 2190 2210
intro 2211
dne 2212
intro 2213
gen 2214
intro 2215
mp 1799 1800 2216
imp 1967 89
all 2218
imp 1688 89
all 2220
imp 2221 89
spec 1349 216 1800
spec 2222 17 2223
= 113 127
imp 2225 89
all 2226
imp 2227 89
= 112 193
imp 1868 2229
imp 1833 505
all 2230
imp 1835 2232
imp 2233 89
imp 2231 2234
mp 2233 1800 1800
intro 2236
intro 2237
mp 2235 1800 2238
intro 2239
dne 2240
mp 1835 2241 1800
spec 2230 5 2242
mp 1954 2243 1800
subst 2191 17 6 2244 2193
= 1557 5
imp 2246 89
all 2247
imp 2248 89
imp 2022 1984
imp 2018 2250
imp 1980 2251
imp 1841 2252
imp 2064 1832
imp 1688 2254
imp 2060 2255
imp 2033 2256
all 2257
imp 2106 1582
imp 1688 2259
imp 2102 2260
imp 2075 2261
all 2262
all 2263
imp 1688 1752
imp 2125 2265
imp 945 2266
all 2267
all 2268
all 2269
spec 1759 216 1800
spec 2270 127 2271
spec 2264 5 2272
spec 2258 112 2273
spec 2253 1 2274
= 0 127
imp 2276 89
= 2 252
imp 2278 89
all 2279
imp 2280 89
= 0 1
imp 2282 89
imp 2283 308
imp 97 2284
spec 210 0 1800
spec 2285 127 2286
spec 97 127 1800
mp 2281 2287 2288
refl 0
law 2290
subst 191 0 127 1800 2291
mp 1833 1800 2292
intro 2293
mp 2277 2289 2294
mp 1487 2275 2295
mp 1954 2296 1800
mp 1967 2297 1800
spec 2023 1 1800
mp 1967 2299 1800
mp 2249 2298 2300
subst 1556 6 17 2245 2301
mp 2228 1800 2302
intro 2303
gen 2304
mp 2219 2224 2305
intro 2306
dne 2307
mp 956 1800 2308
intro 2309
gen 2310
mp 1802 1828 2311
intro 2312
dne 2313
mp 204 1800 2314
intro 2315
= 1 5
mp 1629 1800 1800
intro 2318
intro 2319
mp 1794 1800 2320
intro 2321
dne 2322
mp 505 2323 1800
refl 1
law 2325
subst 2317 1 0 2324 2326
spec 97 5 1800
subst 451 0 1 2327 2328
mp 204 1800 2329
intro 2330
mp 1767 2316 2331
intro 2332
dne 2333
intro 2334
gen 2335
intro 2336
mp 1798 2217 2337
intro 2338
gen 2339
gen 2340
intro 2341
imp 956 89
imp 912 1000
spec 486 5 1800
spec 2344 17 2345
= 563 127
imp 2347 89
all 2348
imp 2349 89
spec 181 112 1800
= 1557 17
imp 2352 89
all 2353
imp 2354 89
imp 108 2249
imp 2355 2356
= 1933 17
imp 2358 89
all 2359
imp 2360 89
imp 108 2022
imp 2361 2362
all 2363
spec 125 329 1800
spec 2364 1 2365
spec 2357 112 2366
mp 1586 2367 1800
+ 395 1
= 2369 51
imp 2370 89
all 2371
imp 2372 89
imp 2373 1507
imp 1833 1507
= 217 395
imp 2376 89
all 2377
imp 2378 89
v n11
* 5 2380
s 2381
+ 2382 1
= 2383 258
imp 2384 89
all 2385
imp 2386 89
+ 263 2381
= 127 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2387 2393
imp 2394 89
imp 251 2395
imp 1988 2396
all 2397
all 2398
imp 2399 2007
imp 2400 89
imp 2401 89
imp 232 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
= 1933 310
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 1932 2415
imp 2416 89
imp 2417 89
imp 2410 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 1487 2423
imp 2379 2424
imp 2425 89
imp 2375 2426
imp 2427 89
imp 2428 89
imp 2374 2429
imp 2430 89
imp 510 1525
all 2432
all 2433
imp 2434 547
imp 2435 89
imp 2436 89
imp 232 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 1556
imp 2228 2446
imp 2431 2447
imp 1487 2448
+ 309 1
= 2450 51
imp 2451 89
all 2452
imp 2453 89
imp 2454 1833
imp 1836 1833
= 217 309
imp 2457 89
all 2458
imp 2459 89
= 169 1509
imp 2461 89
all 2462
imp 2463 89
v n12
* 5 2465
s 2466
+ 2467 1
= 2468 258
imp 2469 89
all 2470
imp 2471 89
+ 263 2466
= 127 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2472 2478
imp 2479 89
imp 251 2480
imp 2464 2481
all 2482
all 2483
* 2038 5
s 2485
= 330 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 112
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
imp 2499 89
imp 2484 2500
imp 2501 89
imp 2502 89
imp 232 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
= 1847 401
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 1845 2516
imp 2517 89
imp 2518 89
imp 2511 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 1841 2524
imp 2460 2525
imp 2526 89
imp 2456 2527
imp 2528 89
imp 2529 89
imp 2455 2530
imp 2531 89
= 25 252
imp 2533 89
all 2534
imp 2535 89
imp 399 2396
all 2537
all 2538
imp 2539 436
imp 2540 89
imp 2541 89
imp 232 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 1932
imp 2536 2551
imp 2532 2552
imp 1841 2553
all 2554
+ 400 1
= 2556 51
imp 2557 89
all 2558
imp 2559 89
imp 2560 505
imp 2028 505
= 217 400
imp 2563 89
all 2564
imp 2565 89
v n13
* 5 2567
s 2568
+ 2569 1
= 2570 258
imp 2571 89
all 2572
imp 2573 89
+ 263 2568
= 127 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2574 2580
imp 2581 89
imp 251 2582
imp 1445 2583
all 2584
all 2585
imp 2586 1541
imp 2587 89
imp 2588 89
imp 232 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
= 2039 512
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2037 2602
imp 2603 89
imp 2604 89
imp 2597 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2033 2610
imp 2566 2611
imp 2612 89
imp 2562 2613
imp 2614 89
imp 2615 89
imp 2561 2616
imp 2617 89
imp 399 2481
all 2619
all 2620
imp 2621 436
imp 2622 89
imp 2623 89
imp 232 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1845
imp 956 2633
imp 2618 2634
imp 2033 2635
all 2636
all 2637
+ 511 1
= 2639 51
imp 2640 89
all 2641
imp 2642 89
imp 2643 505
= 217 511
imp 2645 89
all 2646
imp 2647 89
v n14
* 5 2649
s 2650
+ 2651 1
= 2652 258
imp 2653 89
all 2654
imp 2655 89
+ 263 2650
= 127 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2656 2662
imp 2663 89
imp 251 2664
imp 1445 2665
all 2666
all 2667
imp 2668 1541
imp 2669 89
imp 2670 89
imp 232 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
= 1557 1510
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 1556 2684
imp 2685 89
imp 2686 89
imp 2679 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 945 2692
imp 2648 2693
imp 2694 89
imp 1508 2695
imp 2696 89
imp 2697 89
imp 2644 2698
imp 2699 89
imp 399 2583
all 2701
all 2702
imp 2703 436
imp 2704 89
imp 2705 89
imp 232 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 562
imp 956 2715
imp 2700 2716
imp 945 2717
all 2718
all 2719
all 2720
spec 1750 127 1800
spec 2721 112 2722
spec 2638 17 2723
spec 2555 5 2724
spec 2449 1 2725
mp 945 2726 1800
mp 1578 2727 1800
mp 956 2728 1800
mp 1394 2729 1800
mp 562 2368 2730
mp 2350 2351 2731
intro 2732
mp 2343 2346 2733
intro 2734
intro 2735
intro 2736
intro 2737
gen 2738
gen 2739
gen 2740
gen 2741
gen 2742
mp 1760 2342 2743
intro 2744
imp 1505 89
imp 2379 2449
imp 2460 2554
all 2748
imp 2566 2636
all 2750
all 2751
imp 2648 2718
all 2753
all 2754
all 2755
spec 1743 127 1800
spec 2756 112 2757
spec 2752 17 2758
spec 2749 5 2759
spec 2747 1 2760
= 2369 5
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
= 7 395
imp 2767 89
all 2768
imp 2769 89
imp 2766 2770
spec 486 127 1800
spec 2771 51 2772
mp 2746 2773 1800
mp 1500 2761 2774
mp 945 2775 1800
mp 1578 2776 1800
mp 956 2777 1800
mp 1394 2778 1800
mp 562 1800 2779
intro 2780
imp 236 527
all 2782
all 2783
imp 2784 343
imp 2785 89
imp 2786 89
imp 232 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 236 1525
all 2796
all 2797
imp 2798 343
imp 2799 89
imp 2800 89
imp 232 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 721
spec 723 127 1800
spec 2810 1 2811
imp 1069 1525
all 2813
all 2814
* 329 5
s 2816
= 563 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 127
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2815 2831
imp 2832 89
imp 2833 89
imp 232 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
= 25 0
imp 2843 89
all 2844
imp 2845 89
spec 1745 5 1800
imp 2373 191
imp 2550 2418
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 1487 2853
imp 2379 2854
imp 2855 89
imp 1834 2856
imp 2857 89
imp 2858 89
imp 2848 2859
imp 2860 89
imp 2861 191
imp 2373 2862
imp 2454 191
= 330 401
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 451 2869
imp 2870 89
imp 2871 89
imp 2632 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 387 2877
imp 2460 2878
imp 2879 89
imp 394 2880
imp 2881 89
imp 2882 89
imp 2864 2883
imp 2884 89
imp 2885 191
imp 2454 2886
all 2887
spec 1626 127 1800
spec 2888 112 2889
spec 2863 17 2890
mp 1505 2891 1800
mp 1578 2892 1800
subst 121 17 0 2893 1800
mp 2846 2847 2894
subst 2842 5 0 2895 1800
mp 2795 2812 2896
subst 2317 1 51 2897 2326
subst 1556 51 1 2898 1800
mp 562 1800 2899
intro 2900
mp 2746 2781 2901
intro 2902
dne 2903
intro 2904
intro 2905
intro 2906
intro 2907
gen 2908
gen 2909
gen 2910
gen 2911
gen 2912
mp 1751 2745 2913
intro 2914
spec 214 1 1800
spec 213 0 2916
mp 1306 2917 1800
spec 97 1 1800
mp 97 2918 2919
intro 2920
gen 2921
mp 1746 2915 2922
intro 2923
imp 2861 2853
imp 1487 2925
imp 2379 2926
imp 2885 2877
imp 387 2928
imp 2460 2929
all 2930
spec 478 127 1800
spec 2931 112 2932
spec 2927 17 2933
mp 1500 2934 1800
mp 945 2935 1800
mp 1578 2936 1800
= 128 17
imp 2938 89
all 2939
imp 2940 89
imp 108 1117
imp 2941 2942
all 2943
spec 125 5 1800
spec 2944 1 2945
spec 123 127 2946
imp 2434 1363
imp 2948 89
imp 2949 89
imp 232 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
= 128 252
imp 2959 89
all 2960
imp 2961 89
imp 1445 2396
all 2963
all 2964
imp 2965 1897
imp 2966 89
imp 2967 89
imp 232 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2410 121
imp 2976 2977
imp 2962 2978
imp 2033 2979
= 1501 395
imp 2981 89
all 2982
imp 2983 89
imp 1988 2481
all 2985
all 2986
= 563 1993
imp 2988 89
all 2989
imp 2990 89
+ 1998 127
= 17 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 89
imp 2987 3000
imp 3001 89
imp 3002 89
imp 232 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2511 108
imp 3011 3012
imp 2984 3013
imp 2075 3014
all 3015
= 304 511
imp 3017 89
all 3018
imp 3019 89
= 2369 112
imp 3021 89
all 3022
imp 3023 89
imp 2464 2583
all 3025
all 3026
= 563 2486
imp 3028 89
all 3029
imp 3030 89
+ 2491 127
= 17 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3031 3037
imp 3038 89
imp 3039 89
imp 3027 3040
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
imp 510 2583
all 3052
all 3053
imp 3054 547
imp 3055 89
imp 3056 89
imp 232 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 108
imp 3051 3066
imp 3024 3067
imp 3020 3068
all 3069
all 3070
= 304 1509
imp 3072 89
all 3073
imp 3074 89
imp 2668 1464
imp 3076 89
imp 3077 89
imp 232 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 510 2665
all 3087
all 3088
imp 3089 547
imp 3090 89
imp 3091 89
imp 232 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 108
imp 3086 3101
imp 132 3102
imp 3075 3103
all 3104
all 3105
all 3106
spec 1495 252 1800
spec 3107 17 3108
spec 3071 112 3109
spec 3016 5 3110
spec 2980 1 3111
imp 1253 308
imp 2201 3113
imp 108 308
imp 387 3115
all 3116
spec 125 51 1800
spec 3117 216 3118
spec 3114 252 3119
spec 102 51 1800
mp 2201 3120 3121
mp 2379 3122 1800
mp 1841 3112 3123
mp 2228 3124 1800
mp 2958 3125 1800
mp 1552 3126 1800
mp 108 2947 3127
mp 1556 3128 1800
intro 3129
mp 1561 1800 1800
intro 3131
intro 3132
mp 1563 1800 3133
intro 3134
dne 3135
mp 1561 3130 3136
intro 3137
mp 1556 1800 1800
intro 3139
intro 3140
mp 1563 1800 3141
intro 3142
dne 3143
mp 1556 3138 3144
intro 3145
mp 1564 1800 1800
intro 3147
intro 3148
mp 1566 1800 3149
intro 3150
dne 3151
mp 1564 3146 3152
intro 3153
mp 1552 1800 1800
intro 3155
intro 3156
mp 1566 1800 3157
intro 3158
dne 3159
mp 1552 3154 3160
intro 3161
mp 1567 3162 1800
mp 2536 1800 3163
intro 3164
gen 3165
mp 1569 2937 3166
intro 3167
dne 3168
intro 3169
intro 3170
intro 3171
intro 3172
intro 3173
gen 3174
gen 3175
gen 3176
gen 3177
gen 3178
mp 1744 2924 3179
intro 3180
imp 562 89
spec 486 1 1800
spec 485 112 3183
= 330 112
imp 3185 89
all 3186
imp 3187 89
spec 181 17 1800
imp 121 1586
imp 840 3190
all 2357
spec 125 168 1800
spec 3192 5 3193
spec 3191 17 3194
mp 1582 3195 1800
imp 1556 2228
imp 2445 3197
imp 2431 3198
imp 2379 3199
imp 1932 2536
imp 2550 3201
imp 2532 3202
imp 2460 3203
all 3204
imp 1845 956
imp 2632 3206
imp 2618 3207
imp 2566 3208
all 3209
all 3210
imp 2714 1720
imp 2700 3212
imp 2648 3213
all 3214
all 3215
all 3216
spec 1727 127 1800
spec 3217 112 3218
spec 3211 17 3219
spec 3205 5 3220
spec 3200 1 3221
mp 1500 3222 1800
mp 1578 3223 1800
mp 1394 3224 1800
mp 562 3225 1800
mp 956 3196 3226
mp 3188 3189 3227
intro 3228
mp 3182 3184 3229
intro 3230
intro 3231
intro 3232
intro 3233
gen 3234
gen 3235
gen 3236
gen 3237
gen 3238
mp 1734 3181 3239
intro 3240
imp 1582 89
imp 1586 89
imp 3243 562
spec 490 17 1800
spec 3244 5 3245
imp 2445 2249
imp 840 3247
imp 2431 3248
imp 1487 3249
imp 2379 3250
imp 2550 2022
imp 2355 3252
imp 2532 3253
imp 1841 3254
imp 2460 3255
all 3256
imp 2632 2064
imp 1582 3258
imp 2618 3259
imp 2033 3260
imp 2566 3261
all 3262
all 3263
imp 2714 1586
imp 1582 3265
imp 2700 3266
imp 945 3267
imp 2648 3268
all 3269
all 3270
all 3271
spec 1595 127 1800
spec 3272 112 3273
spec 3264 17 3274
spec 3257 5 3275
spec 3251 1 3276
mp 1500 3277 1800
spec 3117 1 3118
spec 3116 112 3279
imp 2445 308
imp 2550 308
all 3282
spec 835 127 1800
spec 3114 127 3119
mp 2201 3285 3121
mp 1500 3286 1800
mp 1487 3284 3287
spec 3283 5 3288
spec 3281 1 3289
mp 1394 3290 1800
mp 308 3280 3291
mp 562 3292 1800
mp 945 3278 3293
mp 1578 3294 1800
mp 1582 3295 1800
mp 1394 3296 1800
mp 1586 2367 3297
mp 562 3298 1800
mp 2350 2351 3299
intro 3300
mp 3242 3246 3301
intro 3302
intro 3303
intro 3304
intro 3305
gen 3306
gen 3307
gen 3308
gen 3309
gen 3310
mp 1728 3241 3311
intro 3312
spec 1826 1 1827
imp 1795 89
all 3315
imp 3316 89
= 193 0
imp 393 3318
= 6 193
imp 1709 3320
all 3321
imp 1649 3322
imp 3323 89
imp 3319 3324
imp 3325 89
spec 3315 193 1800
mp 393 1800 1800
intro 3328
dne 3329
intro 3330
mp 3319 1800 3331
= 168 193
imp 1928 1696
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 499 3338
imp 1658 3339
imp 3340 89
imp 506 3341
imp 3342 89
imp 3343 89
imp 1913 3344
imp 3345 89
= 17 1
imp 1789 3347
imp 2125 3348
imp 1688 1941
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 1487 3354
imp 1658 3355
imp 3356 89
imp 1834 3357
imp 3358 89
imp 3359 89
imp 1654 3360
imp 3361 89
imp 3362 104
imp 1954 3363
all 3364
imp 1709 104
imp 3346 3366
all 3367
all 3368
spec 1647 216 1800
spec 3369 17 3370
spec 3365 5 3371
spec 3349 1 3372
mp 3346 3373 1800
mp 1709 3374 1800
refl 6
law 3376
subst 3333 5 1 3375 3377
intro 3378
gen 3379
intro 3380
mp 3323 3332 3381
intro 3382
mp 3326 3327 3383
intro 3384
mp 3317 1800 3385
intro 3386
gen 3387
mp 1825 3314 3388
intro 3389
dne 3390
mp 1718 1800 3391
intro 3392
= 0 193
imp 1823 3394
all 3395
imp 192 3396
imp 3397 89
imp 299 3398
imp 3399 89
spec 1716 0 1800
intro 2291
mp 299 1800 3402
mp 191 1800 1800
intro 3404
dne 3405
intro 3406
mp 3397 3403 3407
intro 3408
mp 3400 3401 3409
intro 3410
mp 1718 1800 3411
intro 3412
mp 192 3393 3413
intro 3414
dne 3415
gen 3416
mp 1719 3313 3417
intro 3418
imp 503 89
imp 451 3347
imp 121 3421
spec 214 5 1800
spec 3422 1 3423
imp 292 89
spec 490 1 1800
spec 489 5 3426
imp 1505 191
imp 399 1525
all 3429
all 3430
imp 3431 436
imp 3432 89
imp 3433 89
imp 232 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 1565
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 945 3447
imp 1500 3448
imp 3449 89
imp 1768 3450
imp 3451 89
imp 3452 89
imp 3428 3453
imp 3454 89
imp 3455 3447
imp 945 3456
imp 1500 3457
= 330 310
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 451 3463
imp 3464 89
imp 3465 89
imp 2550 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 387 3471
imp 2379 3472
imp 3473 89
imp 394 3474
imp 3475 89
imp 3476 89
imp 2848 3477
imp 3478 89
imp 3479 3471
imp 387 3480
imp 2379 3481
all 3482
spec 478 112 1800
spec 3483 17 3484
spec 3458 5 3485
mp 495 3486 1800
mp 499 3487 1800
mp 584 3488 1800
imp 1505 393
imp 1507 393
imp 2445 1565
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 945 3496
imp 1500 3497
imp 3498 89
imp 3491 3499
imp 3500 89
imp 3501 89
imp 3490 3502
imp 3503 89
imp 2373 505
imp 2965 1541
imp 3506 89
imp 3507 89
imp 232 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 2418
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 1487 3521
imp 2379 3522
imp 3523 89
imp 2231 3524
imp 3525 89
imp 3526 89
imp 3505 3527
imp 3528 89
= 330 127
imp 3530 89
all 3531
imp 3532 89
imp 1552 2249
imp 3533 3534
imp 3529 3535
imp 1487 3536
imp 2379 3537
imp 2454 1507
imp 1836 1507
imp 2987 2007
imp 3541 89
imp 3542 89
imp 232 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 2519
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 1841 3556
imp 2460 3557
imp 3558 89
imp 3540 3559
imp 3560 89
imp 3561 89
imp 3539 3562
imp 3563 89
imp 1832 3252
imp 3564 3565
imp 1841 3566
imp 2460 3567
all 3568
spec 3264 5 3274
spec 3569 17 3570
spec 3538 1 3571
mp 1500 3572 1800
mp 945 3573 1800
mp 3504 3574 1800
mp 1201 3575 1800
mp 558 3576 1800
mp 1586 2367 3577
mp 562 3578 1800
mp 2350 2351 3579
intro 3580
mp 567 1800 1800
intro 3582
intro 3583
mp 569 1800 3584
intro 3585
dne 3586
mp 567 3581 3587
intro 3588
mp 562 1800 1800
intro 3590
intro 3591
mp 569 1800 3592
intro 3593
dne 3594
mp 562 3589 3595
intro 3596
mp 570 1800 1800
intro 3598
intro 3599
mp 572 1800 3600
intro 3601
dne 3602
mp 570 3597 3603
intro 3604
mp 558 1800 1800
intro 3606
intro 3607
mp 572 1800 3608
intro 3609
dne 3610
mp 558 3605 3611
intro 3612
mp 573 3613 1800
mp 89 1800 3614
intro 3615
gen 3616
mp 575 3489 3617
intro 3618
dne 3619
intro 3620
mp 3425 3427 3621
mp 108 3424 3622
imp 1764 89
imp 3624 451
spec 490 5 1800
spec 3625 1 3626
spec 3458 1 3485
mp 495 3628 1800
mp 499 3629 1800
mp 1642 3630 1800
mp 945 3278 1800
mp 1578 3632 1800
mp 1582 3633 1800
mp 1394 3634 1800
mp 1586 2367 3635
mp 562 3636 1800
mp 2350 2351 3637
intro 3638
mp 567 3639 3587
intro 3640
mp 562 3641 3595
intro 3642
mp 1630 1800 3600
intro 3644
dne 3645
mp 570 3643 3646
intro 3647
mp 1394 1800 1800
intro 3649
intro 3650
mp 1630 1800 3651
intro 3652
dne 3653
mp 1394 3648 3654
intro 3655
mp 1631 3656 1800
mp 89 1800 3657
intro 3658
gen 3659
mp 1633 3631 3660
intro 3661
dne 3662
intro 3663
mp 488 3627 3664
mp 204 3623 3665
intro 3666
= 0 17
imp 3668 89
= 2 112
imp 3670 89
all 3671
imp 3672 89
spec 2285 17 2286
spec 97 17 1800
mp 3673 3674 3675
subst 191 0 17 1800 2291
mp 505 1800 3677
intro 3678
mp 3669 3676 3679
mp 499 3667 3680
intro 3681
= 1501 5
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
= 7 252
imp 3688 89
all 3689
imp 3690 89
imp 3687 3691
spec 486 112 1800
spec 3692 51 3693
mp 3420 3694 1800
mp 495 3682 3695
mp 104 1800 3696
intro 3697
= 304 253
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 1306 3703
imp 3704 89
imp 3705 89
imp 1394 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 1302 3711
imp 495 3712
imp 3713 89
imp 1598 3714
imp 3715 89
imp 3716 89
imp 1628 3717
imp 3718 89
= 304 691
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 1306 3724
imp 3725 89
imp 3726 89
imp 3442 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 1302 3732
imp 1500 3733
imp 3734 89
imp 1598 3735
imp 3736 89
imp 3737 89
imp 3428 3738
imp 3739 89
imp 3740 191
spec 1621 112 1800
spec 3741 1 3742
= 169 691
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 204 3748
imp 3749 89
imp 3750 89
imp 2445 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 308 3756
imp 1500 3757
imp 3758 89
imp 855 3759
imp 3760 89
imp 3761 89
imp 3490 3762
imp 3763 89
subst 3764 17 0 1800 1800
mp 3719 3743 3765
subst 2317 1 0 3766 2326
imp 297 393
imp 558 3706
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 1302 3773
imp 495 3774
imp 3775 89
imp 3768 3776
imp 3777 89
imp 3778 89
imp 504 3779
imp 3780 89
spec 3741 5 3742
imp 191 505
imp 1552 3751
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 308 3788
imp 1500 3789
imp 3790 89
imp 3783 3791
imp 3792 89
imp 3793 89
imp 1506 3794
imp 3795 89
subst 3796 17 0 1800 1800
mp 3781 3782 3797
subst 3347 0 1 3767 3798
mp 104 1800 3799
intro 3800
mp 1767 3698 3801
intro 3802
dne 3803
mp 104 1800 3804
intro 3805
imp 3455 191
imp 1505 3807
imp 3479 191
imp 2373 3809
all 3810
spec 1626 112 1800
spec 3811 17 3812
spec 3808 1 3813
mp 503 3814 1800
mp 1642 3815 1800
subst 2317 1 0 3816 2326
spec 3808 5 3813
mp 503 3818 1800
mp 584 3819 1800
subst 3347 0 1 3817 3820
mp 104 1800 3821
intro 3822
mp 3420 3806 3823
intro 3824
dne 3825
intro 3826
intro 3827
gen 3828
gen 3829
gen 3830
gen 3831
mp 1648 3419 3832
intro 3833
mp 392 1800 1800
intro 3835
intro 3836
mp 472 1800 3837
intro 3838
dne 3839
mp 391 3840 1800
intro 3841
intro 3842
gen 3843
gen 3844
gen 3845
mp 1627 3834 3846
intro 3847
mp 1616 1800 1800
intro 3849
intro 3850
mp 1618 1800 3851
intro 3852
dne 3853
mp 1598 1800 1800
intro 3855
intro 3856
mp 1615 3854 3857
intro 3858
dne 3859
mp 297 3860 2291
intro 3861
gen 3862
gen 3863
mp 1622 3848 3864
intro 3865
+ 691 1
= 3867 17
imp 3868 89
all 3869
imp 3870 89
* 17 309
= 1933 3872
imp 3873 89
all 3874
imp 3875 89
+ 3872 1
= 3877 5
imp 3878 89
all 3879
imp 3880 89
imp 3881 2022
imp 3876 3882
= 1847 17
imp 3884 89
all 3885
imp 3886 89
imp 108 2064
imp 3887 3888
all 3889
* 1 252
spec 125 420 1800
spec 3890 3891 3892
spec 3883 5 3893
mp 1561 3894 1800
= 169 2038
imp 3896 89
all 3897
imp 3898 89
imp 3899 1525
all 3900
all 3901
* 112 400
s 3903
+ 3904 1
s 748
* 3906 5
s 3907
= 3905 3908
imp 3909 89
all 3910
imp 3911 89
* 1 3908
+ 3913 3903
= 17 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3912 3919
imp 3920 89
imp 3921 89
imp 3902 3922
imp 3923 89
imp 3924 89
imp 232 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
= 1557 127
imp 3934 89
all 3935
imp 3936 89
= 169 2080
imp 3938 89
all 3939
imp 3940 89
imp 3941 2396
all 3942
all 3943
* 127 511
s 3945
+ 3946 1
s 1846
* 3948 5
s 3949
= 3947 3950
imp 3951 89
all 3952
imp 3953 89
* 1 3950
+ 3955 3945
= 17 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3954 3961
imp 3962 89
imp 3963 89
imp 3944 3964
imp 3965 89
imp 3966 89
imp 232 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3516 3881
imp 3975 3976
imp 3937 3977
imp 2033 3978
= 1933 252
imp 3980 89
all 3981
imp 3982 89
s 1509
= 169 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 2481
all 3989
all 3990
s 2038
* 3992 5
s 3993
= 563 3994
imp 3995 89
all 3996
imp 3997 89
* 1 3994
+ 3999 127
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3998 4005
imp 4006 89
imp 4007 89
imp 3991 4008
imp 4009 89
imp 4010 89
imp 232 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 3551 108
imp 4019 4020
imp 3983 4021
imp 2075 4022
all 4023
= 1847 112
imp 4025 89
all 4026
imp 4027 89
s 2380
= 169 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 2583
all 4034
all 4035
s 2080
* 4037 5
s 4038
= 563 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 127
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 4052 89
imp 4036 4053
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
imp 4064 3066
imp 4028 4065
imp 3020 4066
all 4067
all 4068
spec 3107 329 3108
spec 4069 17 4070
spec 4024 3891 4071
spec 3979 5 4072
mp 1841 4073 3123
mp 840 4074 1800
* 112 511
s 4076
+ 4077 1
= 4078 3950
imp 4079 89
all 4080
imp 4081 89
+ 3955 4076
= 17 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 4090 89
imp 3944 4091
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
imp 2410 4102
imp 752 2481
all 4104
all 4105
* 112 1509
s 4107
+ 4108 1
= 4109 758
imp 4110 89
all 4111
imp 4112 89
+ 763 4107
= 17 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
imp 4121 89
imp 4106 4122
imp 4123 89
imp 4124 89
imp 232 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 2632 4133
all 4134
spec 1248 252 1800
spec 4135 112 4136
spec 4103 1 4137
mp 1552 4138 1800
mp 3933 4075 4139
mp 2958 4140 1800
mp 3871 3895 4141
intro 4142
mp 1561 4143 3136
intro 4144
mp 1556 4145 3144
intro 4146
mp 1564 4147 3152
intro 4148
mp 1552 4149 3160
intro 4150
mp 1567 4151 1800
mp 2355 1800 4152
intro 4153
gen 4154
mp 1569 2937 4155
intro 4156
dne 4157
intro 4158
intro 4159
intro 4160
intro 4161
intro 4162
gen 4163
gen 4164
gen 4165
gen 4166
gen 4167
mp 1596 3866 4168
intro 4169
= 882 5
imp 4171 89
all 4172
imp 4173 89
imp 192 121
imp 4174 4175
spec 1344 5 1800
spec 4176 1 4177
= 1501 127
imp 4179 89
all 4180
imp 4181 89
imp 1988 1525
all 4183
all 4184
= 1557 1993
imp 4186 89
all 4187
imp 4188 89
+ 1998 252
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
imp 4197 89
imp 4185 4198
imp 4199 89
imp 4200 89
imp 232 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 1552 4174
imp 4209 4210
imp 4182 4211
= 2369 252
imp 4213 89
all 4214
imp 4215 89
imp 2464 2396
all 4217
all 4218
imp 4219 3040
imp 4220 89
imp 4221 89
imp 232 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 2410 1341
imp 4230 4231
imp 4216 4232
all 4233
= 2450 112
imp 4235 89
all 4236
imp 4237 89
= 169 2380
imp 4239 89
all 4240
imp 4241 89
imp 4242 2481
all 4243
all 4244
* 2080 5
s 4246
= 563 4247
imp 4248 89
all 4249
imp 4250 89
* 1 4247
+ 4252 127
= 17 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4251 4258
imp 4259 89
imp 4260 89
imp 4245 4261
imp 4262 89
imp 4263 89
imp 232 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 510 2481
all 4273
all 4274
imp 4275 547
imp 4276 89
imp 4277 89
imp 232 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 1341
imp 4272 4287
imp 4238 4288
all 4289
all 4290
imp 2586 1464
imp 4292 89
imp 4293 89
imp 232 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 3065 1341
imp 4302 4303
imp 132 4304
all 4305
all 4306
all 4307
spec 1482 127 1800
spec 4308 112 4309
spec 4291 17 4310
spec 4234 5 4311
spec 4212 1 4312
mp 132 4313 1800
mp 1475 4314 1800
mp 558 4315 1800
mp 1341 4178 4316
imp 308 2283
spec 189 0 1800
spec 4318 1 4319
imp 1552 308
mp 1487 3284 1800
spec 3283 17 4322
spec 4321 1 4323
mp 558 4324 1800
mp 308 4320 4325
subst 2317 1 0 1800 2326
mp 2282 4326 4327
intro 4328
mp 192 4317 4329
intro 4330
intro 4331
intro 4332
intro 4333
gen 4334
gen 4335
gen 4336
gen 4337
gen 4338
mp 1496 4170 4339
intro 4340
imp 2550 89
all 4342
imp 2632 89
all 4344
imp 4345 89
spec 1349 252 1800
spec 4346 1 4347
* 127 1
= 4349 112
imp 4350 89
all 4351
imp 4352 89
* 252 1
= 4354 5
imp 4355 89
all 4356
imp 4357 89
imp 2399 4198
imp 4359 89
imp 4360 89
imp 232 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
* 395 112
s 4370
+ 4371 1
= 4372 1993
imp 4373 89
all 4374
imp 4375 89
+ 1998 4370
= 17 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
imp 4384 89
imp 2399 4385
imp 4386 89
imp 4387 89
imp 232 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
* 309 127
s 4397
+ 4398 1
= 4399 2486
imp 4400 89
all 4401
imp 4402 89
+ 2491 4397
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 4411 89
imp 2484 4412
imp 4413 89
imp 4414 89
imp 232 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
* 127 5
= 4424 1
imp 2511 4425
imp 4423 4426
imp 4242 2583
all 4428
all 4429
imp 4430 4261
imp 4431 89
imp 4432 89
imp 232 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
= 330 4247
imp 4442 89
all 4443
imp 4444 89
+ 4252 112
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 4430 4454
imp 4455 89
imp 4456 89
imp 232 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 104
imp 4441 4466
all 4467
imp 3089 1363
imp 4469 89
imp 4470 89
imp 232 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 3100 104
imp 4479 4480
all 4481
all 4482
spec 1379 395 1800
spec 4483 127 4484
spec 4468 882 4485
spec 4427 17 4486
imp 1069 2481
all 4488
all 4489
= 4399 2817
imp 4491 89
all 4492
imp 4493 89
+ 2822 4397
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 89
imp 4490 4503
imp 4504 89
imp 4505 89
imp 232 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
+ 2380 309
= 169 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 2481
all 4520
all 4521
* 309 112
s 4523
+ 4524 1
+ 511 252
s 4526
* 4527 5
s 4528
= 4525 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 4523
= 17 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
imp 4542 89
imp 4522 4543
imp 4544 89
imp 4545 89
imp 232 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4286 4554
+ 2465 395
= 169 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 2583
all 4561
all 4562
* 400 112
s 4564
+ 4565 1
+ 1509 127
s 4567
* 4568 5
s 4569
= 4566 4570
imp 4571 89
all 4572
imp 4573 89
* 1 4570
+ 4575 4564
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4574 4581
imp 4582 89
imp 4583 89
imp 4563 4584
imp 4585 89
imp 4586 89
imp 232 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 2714 4595
all 4596
= 1933 2486
imp 4598 89
all 4599
imp 4600 89
+ 2491 395
= 17 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 4601 4607
imp 4608 89
imp 4609 89
imp 4219 4610
imp 4611 89
imp 4612 89
imp 232 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4245 4454
imp 4622 89
imp 4623 89
imp 232 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 399 2665
all 4633
all 4634
imp 4635 436
imp 4636 89
imp 4637 89
imp 232 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
+ 2567 395
= 169 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 2665
all 4652
all 4653
+ 2380 127
s 4655
* 4656 5
s 4657
= 1405 4658
imp 4659 89
all 4660
imp 4661 89
* 1 4658
+ 4663 1403
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4662 4669
imp 4670 89
imp 4671 89
imp 4654 4672
imp 4673 89
imp 4674 89
imp 232 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4646 4683
all 4684
all 4685
imp 4632 4686
v n15
* 5 4688
s 4689
+ 4690 1
= 4691 258
imp 4692 89
all 4693
imp 4694 89
+ 263 4689
= 127 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 4695 4701
imp 4702 89
imp 251 4703
imp 399 4704
all 4705
all 4706
imp 4707 436
imp 4708 89
imp 4709 89
imp 232 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 1399 4704
all 4719
all 4720
imp 4721 1423
imp 4722 89
imp 4723 89
imp 232 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4718 4732
all 4733
all 4734
imp 2714 4735
all 4736
spec 1440 395 1800
spec 4737 252 4738
spec 4687 112 4739
mp 4621 4740 1800
spec 4597 5 4741
spec 4555 1 4742
mp 2550 4743 1800
subst 4514 1037 127 1800 4744
mp 4396 4487 4745
mp 4369 4746 1800
= 882 882
= 4349 4424
imp 4749 89
spec 4750 1 1800
refl 882
law 4752
mp 4748 4751 4753
intro 4754
subst 4358 882 17 4747 4755
mp 4353 1800 4756
intro 4757
gen 4758
mp 4343 4348 4759
intro 4760
dne 4761
mp 886 1800 4762
intro 4763
gen 4764
mp 131 1800 4765
intro 4766
dne 4767
intro 4768
intro 4769
intro 4770
gen 4771
gen 4772
gen 4773
gen 4774
gen 4775
mp 1483 4341 4776
intro 4777
imp 752 527
all 4779
all 4780
imp 4781 772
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
+ 400 748
= 169 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 527
all 4798
all 4799
+ 395 420
s 4801
* 4802 5
s 4803
= 1405 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 1403
= 17 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
imp 4817 89
imp 4800 4818
imp 4819 89
imp 4820 89
imp 232 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4792 4829
all 4830
imp 1436 4831
all 4832
imp 236 416
all 4834
all 4835
imp 4836 343
imp 4837 89
imp 4838 89
imp 232 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
+ 309 0
= 169 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 416
all 4853
all 4854
* 127 112
s 4856
+ 4857 1
+ 252 0
s 4859
* 4860 5
s 4861
= 4858 4862
imp 4863 89
all 4864
imp 4865 89
* 1 4862
+ 4867 4856
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4866 4873
imp 4874 89
imp 4875 89
imp 4855 4876
imp 4877 89
imp 4878 89
imp 232 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4847 4887
all 4888
ind 1436
+ 400 0
= 169 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 527
all 4896
all 4897
+ 395 0
s 4899
* 4900 5
s 4901
= 330 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 112
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
imp 4915 89
imp 4898 4916
imp 4917 89
imp 4918 89
imp 232 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
= 1 69
= 70 17
imp 2795 721
spec 723 112 1800
spec 4930 1 4931
mp 4847 4932 1800
subst 2317 1 51 4933 2326
spec 53 5 1800
subst 4929 51 1 4934 4935
refl 59
law 4937
subst 4928 59 5 4936 4938
imp 1069 527
all 4940
all 4941
= 1557 2817
imp 4943 89
all 4944
imp 4945 89
+ 2822 252
= 17 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4946 4952
imp 4953 89
imp 4954 89
imp 4942 4955
imp 4956 89
imp 4957 89
imp 232 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
+ 17 0
+ 112 0
= 1 4968
add0 17
law 4970
refl 4967
law 4972
subst 4969 4967 17 4971 4973
subst 4966 17 4967 4974 1800
subst 4927 5 59 4939 4975
intro 4976
gen 4977
mp 4889 4890 4978
= 5 3891
imp 4980 89
imp 2445 4981
imp 4982 89
imp 4983 89
all 4984
= 169 1846
imp 4986 89
all 4987
imp 4988 89
imp 4989 1525
all 4990
all 4991
s 531
* 4993 5
s 4994
= 330 4995
imp 4996 89
all 4997
imp 4998 89
* 1 4995
+ 5000 112
= 17 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 4999 5006
imp 5007 89
imp 5008 89
imp 4992 5009
imp 5010 89
imp 5011 89
imp 232 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
* 1 395
= 5 5021
imp 5022 89
imp 3516 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5020 5028
imp 752 2396
all 5030
all 5031
imp 5032 772
imp 5033 89
imp 5034 89
imp 232 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
* 1 309
= 5 5044
imp 5045 89
imp 4286 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5043 5051
all 5052
spec 808 127 1800
spec 5053 5 5054
spec 5029 1 5055
mp 4792 5056 1800
+ 511 1846
= 169 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 1525
all 5063
all 5064
* 395 127
s 5066
+ 5067 1
+ 309 531
s 5069
* 5070 5
s 5071
= 5068 5072
imp 5073 89
all 5074
imp 5075 89
* 1 5072
+ 5077 5066
= 17 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5076 5083
imp 5084 89
imp 5085 89
imp 5065 5086
imp 5087 89
imp 5088 89
imp 232 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
+ 1509 2038
= 169 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 2396
all 5103
all 5104
s 4793
* 5106 5
s 5107
= 330 5108
imp 5109 89
all 5110
imp 5111 89
* 1 5108
+ 5113 112
= 17 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5112 5119
imp 5120 89
imp 5121 89
imp 5105 5122
imp 5123 89
imp 5124 89
imp 232 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
* 882 252
* 4424 395
= 5135 1
* 112 3891
* 127 691
= 5138 4349
= 1 17
refl 5
law 5141
subst 5140 5 3891 1800 5142
refl 5137
law 5144
subst 5139 3891 5 5143 5145
* 1 1219
= 1 5138
= 5138 1
* 798 252
* 452 1
* 5 4349
= 5151 5152
spec 86 1 1800
spec 85 112 5154
spec 5153 252 5155
= 5135 5021
* 1 127
= 4349 5158
spec 66 112 1800
spec 5159 1 5160
refl 5134
law 5162
subst 5157 882 798 5161 5163
= 1 5135
* 4424 1
* 127 59
= 5166 5167
* 252 5
* 5169 1
* 252 59
= 5170 5171
all 5172
spec 86 112 1800
spec 5173 1 5174
spec 5168 252 5175
subst 5165 5134 5137 5176 5163
subst 5149 5134 5150 5164 5177
subst 5149 5150 5147 5156 5178
subst 5148 5137 5147 5179 5145
subst 5136 5150 5147 5156 5164
subst 5136 5147 5137 5180 5181
subst 5136 5137 148 5146 5182
imp 1069 2396
all 5184
all 5185
* 4397 511
s 5187
+ 5188 1
= 5189 2817
imp 5190 89
all 5191
imp 5192 89
+ 2822 5187
= 17 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5193 5199
imp 5200 89
imp 5201 89
imp 5186 5202
imp 5203 89
imp 5204 89
imp 232 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
s 133
+ 127 168
+ 252 112
s 5216
= 5217 1
+ 17 127
+ 51 5219
+ 252 329
= 1 5221
= 5221 1
+ 51 17
+ 127 5224
+ 51 112
+ 252 5226
= 5227 1
+ 51 133
+ 51 5216
= 5230 304
+ 1 252
= 1501 5232
spec 15 127 1800
spec 5233 17 5234
refl 5229
law 5236
subst 5231 133 5219 5235 5237
+ 252 304
+ 51 1501
= 5239 5240
+ 395 8
+ 5 2369
= 5242 5243
all 5244
spec 34 127 1800
spec 5245 51 5246
spec 5241 17 5247
subst 5228 5229 5220 5238 5248
= 5221 1501
= 329 1
+ 17 51
+ 1 112
= 113 5253
spec 15 17 1800
spec 5254 51 5255
+ 112 51
= 1 5257
= 5257 1
s 4967
s 4968
= 5261 193
refl 5260
law 5263
subst 5262 4967 17 4971 5264
addS 17 0
law 5266
subst 5259 5260 168 5265 5267
refl 5252
law 5269
subst 5258 5252 168 5268 5270
subst 5251 5252 5224 5256 5271
refl 5215
law 5273
subst 5250 168 5224 5272 5274
subst 5223 5225 5220 5249 5275
subst 5222 5215 5220 5276 5274
+ 5219 51
+ 112 252
+ 5279 51
= 5280 1
+ 51 127
+ 17 5282
+ 112 304
+ 51 113
= 5284 5285
+ 127 8
+ 5 128
= 5287 5288
all 5289
spec 34 17 1800
spec 5290 51 5291
spec 5286 127 5292
+ 127 51
+ 17 5294
+ 252 51
+ 112 5296
= 5297 113
spec 5233 51 5234
refl 5295
law 5300
subst 5298 5294 5282 5299 5301
+ 5279 1
+ 112 1501
= 5303 5304
+ 127 5
+ 5306 1
= 5307 5287
all 5308
spec 23 17 1800
spec 5309 127 5310
spec 5305 51 5311
subst 5281 5295 5283 5302 5312
subst 5281 5283 5220 5293 5313
s 5219
= 1 5280
+ 5219 0
s 5317
+ 5279 0
s 5319
= 5320 193
add0 5219
law 5322
refl 5318
law 5324
subst 5321 5317 5219 5323 5325
addS 5219 0
law 5327
subst 5281 5318 5315 5326 5328
refl 5278
law 5330
subst 5316 5278 5315 5329 5331
= 5217 193
refl 5214
law 5334
subst 5333 133 5219 5235 5335
subst 5218 5315 5278 5332 5336
subst 5218 5278 5220 5314 5337
subst 5218 5220 5215 5277 5338
+ 511 309
= 169 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 1525
all 5345
all 5346
+ 309 252
s 5348
* 5349 5
s 5350
= 4372 5351
imp 5352 89
all 5353
imp 5354 89
* 1 5351
+ 5356 4370
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5355 5362
imp 5363 89
imp 5364 89
imp 5347 5365
imp 5366 89
imp 5367 89
imp 232 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
+ 1509 400
= 169 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 2396
all 5382
all 5383
s 1395
* 5385 5
s 5386
= 330 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 112
= 17 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
imp 5400 89
imp 5384 5401
imp 5402 89
imp 5403 89
imp 232 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
s 5377
= 169 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 2396
all 5418
all 5419
s 5385
* 5421 5
s 5422
= 4078 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 4076
= 17 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
imp 5436 89
imp 5420 5437
imp 5438 89
imp 5439 89
imp 232 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5412 5448
spec 4135 133 4136
spec 5449 882 5450
= 4525 5387
imp 5452 89
all 5453
imp 5454 89
+ 5392 4523
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
imp 5463 89
imp 5384 5464
imp 5465 89
imp 5466 89
imp 232 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 3516 5475
spec 5476 1 1800
mp 2445 5477 1800
mp 5376 5451 5478
subst 5213 5214 5215 5339 5479
subst 5133 5134 148 5183 5480
intro 5481
mp 4980 1800 1800
intro 5483
intro 5484
mp 4982 1800 5485
intro 5486
dne 5487
mp 4980 5482 5488
intro 5489
mp 2445 1800 1800
intro 5491
intro 5492
mp 4982 1800 5493
intro 5494
dne 5495
mp 2445 5490 5496
intro 5497
mp 4983 5498 1800
mp 5097 1800 5499
intro 5500
gen 5501
mp 4985 5057 5502
intro 5503
dne 5504
intro 5505
gen 5506
intro 5507
gen 5508
mp 4833 4979 5509
intro 5510
gen 5511
gen 5512
gen 5513
mp 1441 4778 5514
intro 5515
imp 4989 416
all 5517
all 5518
= 563 4995
imp 5520 89
all 5521
imp 5522 89
+ 5000 127
= 17 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5523 5529
imp 5530 89
imp 5531 89
imp 5519 5532
imp 5533 89
imp 5534 89
imp 232 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5519 5009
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
imp 5554 104
imp 5543 5555
all 5556
all 5557
imp 1378 5558
all 5559
= 563 219
imp 5561 89
all 5562
imp 5563 89
+ 224 127
= 17 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5564 5570
imp 5571 89
imp 5572 89
imp 328 5573
imp 5574 89
imp 5575 89
imp 232 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 354 104
imp 5584 5585
all 5586
all 5587
ind 1378
imp 4847 721
spec 723 17 1800
spec 5590 1 5591
mp 354 5592 1800
subst 2317 1 51 5593 2326
spec 5590 5 5591
mp 5584 5595 1800
subst 3347 51 1 5594 5596
intro 5597
intro 5598
gen 5599
gen 5600
mp 5588 5589 5601
imp 1448 1541
imp 5603 89
imp 5604 89
imp 232 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
= 17 5158
imp 5614 89
imp 5613 5615
imp 5616 89
imp 5617 89
all 5618
imp 3899 527
all 5620
all 5621
= 330 3908
imp 5623 89
all 5624
imp 5625 89
+ 3913 112
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5626 5632
imp 5633 89
imp 5634 89
imp 5622 5635
imp 5636 89
imp 5637 89
imp 232 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 4185 2007
imp 5647 89
imp 5648 89
imp 232 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 4981
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5646 5662
imp 752 1525
all 5664
all 5665
imp 5666 772
imp 5667 89
imp 5668 89
imp 232 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 510 2396
all 5678
all 5679
imp 5680 547
imp 5681 89
imp 5682 89
imp 232 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 5023
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5677 5696
all 5697
spec 808 112 1800
spec 5698 17 5699
spec 5663 5 5700
mp 5543 5701 1800
= 17 3891
imp 5703 89
imp 5657 5704
imp 5705 89
imp 5706 89
all 5707
= 563 3908
imp 5709 89
all 5710
imp 5711 89
+ 3913 127
= 17 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5712 5718
imp 5719 89
imp 5720 89
imp 5622 5721
imp 5722 89
imp 5723 89
imp 232 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 3941 1525
all 5733
all 5734
= 330 3950
imp 5736 89
all 5737
imp 5738 89
+ 3955 112
= 17 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5739 5745
imp 5746 89
imp 5747 89
imp 5735 5748
imp 5749 89
imp 5750 89
imp 232 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 4219 2500
imp 5760 89
imp 5761 89
imp 232 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 5023
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5759 5775
spec 5053 112 5054
spec 5776 5 5777
mp 5732 5778 1800
= 112 17
= 127 1
* 17 395
= 5782 1
mp 5703 1800 1800
intro 5784
intro 5785
mp 5705 1800 5786
intro 5787
dne 5788
subst 2191 17 3891 5789 2193
= 5782 5021
imp 4185 3000
imp 5792 89
imp 5793 89
imp 232 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
= 1557 2486
imp 5803 89
all 5804
imp 5805 89
+ 2491 252
= 17 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5806 5812
imp 5813 89
imp 5814 89
imp 4219 5815
imp 5816 89
imp 5817 89
imp 232 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5770 3347
imp 5826 5827
imp 4632 104
imp 4272 5829
all 5830
spec 5831 5 1800
spec 5828 1 5832
= 112 253
imp 5834 89
imp 5802 5835
mp 5802 1800 1800
intro 5837
intro 5838
mp 5836 1800 5839
intro 5840
dne 5841
mp 5802 5833 5842
mp 5657 1800 1800
intro 5844
intro 5845
mp 5705 1800 5846
intro 5847
dne 5848
mp 5657 5843 5849
refl 253
law 5851
subst 5791 5 1 5850 5852
subst 5783 3891 17 5790 5853
mp 5834 1800 1800
intro 5855
intro 5856
mp 5836 1800 5857
intro 5858
dne 5859
subst 5781 253 17 5854 5860
mp 5780 1800 5861
intro 5862
gen 5863
mp 5708 5779 5864
intro 5865
dne 5866
mp 37 1800 5867
intro 5868
gen 5869
mp 5619 5702 5870
intro 5871
dne 5872
intro 5873
intro 5874
gen 5875
gen 5876
intro 5877
gen 5878
mp 5560 5602 5879
gen 5880
mp 1380 5516 5881
intro 5882
imp 783 89
all 5884
imp 5885 89
imp 1348 5886
all 5887
imp 720 89
all 5889
imp 5890 89
ind 1348
spec 5889 51 1800
spec 287 1 1800
mp 287 5893 5894
intro 5895
mp 5891 5892 5896
imp 5554 89
all 5898
imp 5899 89
* 1 17
spec 5898 5901 1800
* 112 395
s 5903
+ 5904 1
= 5905 4995
imp 5906 89
all 5907
imp 5908 89
+ 5000 5903
= 17 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5909 5915
imp 5916 89
imp 5917 89
imp 5519 5918
imp 5919 89
imp 5920 89
imp 232 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 797 5929
* 112 309
s 5931
+ 5932 1
= 5933 758
imp 5934 89
all 5935
imp 5936 89
+ 763 5931
= 17 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
imp 5945 89
imp 4781 5946
imp 5947 89
imp 5948 89
imp 232 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 1394 5957
all 5958
spec 1248 17 1800
spec 5959 5 5960
spec 5930 1 5961
mp 831 5962 1800
mp 1245 5902 5963
intro 5964
mp 5900 1800 5965
intro 5966
gen 5967
mp 1347 1800 5968
intro 5969
dne 5970
intro 5971
gen 5972
mp 5888 5897 5973
gen 5974
mp 1350 5883 5975
intro 5976
+ 148 1
= 5978 17
imp 5979 89
all 5980
imp 5981 89
= 113 148
imp 5983 89
all 5984
imp 5985 89
= 128 146
imp 5987 89
all 5988
imp 5989 89
= 147 5
imp 5991 89
all 5992
imp 5993 89
imp 5994 1117
imp 5990 5995
= 1501 17
imp 5997 89
all 5998
imp 5999 89
imp 108 3686
imp 6000 6001
all 6002
spec 125 17 1800
spec 6003 70 6004
spec 5996 5 6005
= 128 4424
imp 6007 89
all 6008
imp 6009 89
imp 308 6010
spec 903 17 1800
spec 6011 1 6012
spec 2285 1 2286
mp 97 6014 2919
subst 191 0 1 1800 2291
mp 191 1800 6016
intro 6017
mp 2283 6015 6018
mp 308 6013 6019
mp 5986 6006 6020
= 148 1
imp 6022 5994
spec 110 70 1800
spec 6023 5 6024
mp 1338 6025 1800
mp 5982 6021 6026
intro 6027
* 17 0
mul0 17
law 6030
= 148 882
refl 70
law 6033
subst 6032 1 0 1800 6034
subst 6022 6029 0 6031 6035
= 1 148
subst 6037 70 5 1800 6034
subst 3347 70 0 6036 6038
mp 393 1800 6039
intro 6040
mp 192 6028 6041
mp 117 1800 6042
intro 6043
gen 6044
mp 1340 1800 6045
intro 6046
dne 6047
intro 6048
intro 6049
gen 6050
gen 6051
mp 1345 5977 6052
intro 6053
imp 296 89
spec 198 1 1800
mp 192 6056 1800
imp 1642 89
all 6058
imp 6059 89
= 330 691
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 451 6065
imp 6066 89
imp 6067 89
imp 3442 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 387 6073
imp 1500 6074
imp 6075 89
imp 394 6076
imp 6077 89
imp 6078 89
imp 3428 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
subst 5140 5 193 1800 5142
= 1265 691
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 1263 6090
imp 6091 89
imp 6092 89
imp 3442 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 1259 6098
imp 1500 6099
imp 6100 89
imp 1255 6101
imp 6102 89
imp 6103 89
imp 3428 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
spec 1291 17 1800
imp 391 89
imp 1117 89
= 7 127
imp 6113 89
all 6114
imp 6115 89
imp 6112 6116
spec 486 17 1800
spec 6117 51 6118
mp 6111 6119 1800
mp 383 6110 6120
spec 6109 1 6121
subst 6084 193 5 6085 6122
mp 6060 1800 6123
intro 6124
gen 6125
mp 196 6057 6126
intro 6127
dne 6128
mp 1335 1800 6129
intro 6130
spec 1333 0 1800
imp 391 297
imp 4847 863
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 308 6138
imp 383 6139
imp 6140 89
imp 299 6141
imp 6142 89
imp 6143 89
imp 6133 6144
imp 6145 89
spec 1328 5 1800
subst 6146 0 1 4327 6147
mp 376 6132 6148
intro 6149
mp 1335 1800 6150
intro 6151
mp 192 6131 6152
intro 6153
dne 6154
mp 1335 1800 6155
intro 6156
imp 391 6146
spec 1331 5 1800
spec 6158 1 6159
mp 296 6160 1800
mp 376 6132 6161
intro 6162
mp 1335 1800 6163
intro 6164
mp 6055 6157 6165
intro 6166
dne 6167
gen 6168
gen 6169
mp 1337 6054 6170
intro 6171
mp 298 1800 3402
spec 181 51 1800
imp 121 1253
imp 383 6175
imp 108 1253
imp 303 6177
all 6178
spec 125 216 1800
spec 6179 5 6180
spec 6176 51 6181
mp 303 6182 1800
mp 296 6183 1800
mp 1653 6174 6184
intro 6185
dne 6186
intro 6187
intro 6188
mp 370 3403 6189
intro 6190
mp 373 6173 6191
intro 6192
intro 6193
gen 6194
gen 6195
mp 1332 6172 6196
intro 6197
mp 1297 1800 3402
mp 1298 1800 3402
spec 181 0 1800
= 2 0
imp 6202 89
all 6203
imp 6204 89
imp 97 308
imp 1302 6206
spec 3117 0 3118
spec 6207 0 6208
mp 1302 6209 1800
spec 92 0 1800
mp 6205 6210 6211
mp 1302 6201 6212
intro 6213
dne 6214
intro 6215
intro 6216
mp 1322 6200 6217
intro 6218
mp 1325 6199 6219
intro 6220
gen 6221
mp 1329 6198 6222
intro 6223
s 6
= 6225 0
imp 6226 191
= 304 256
imp 6228 89
all 6229
imp 6230 89
= 8 1264
imp 6232 89
all 6233
imp 6234 89
s 1264
+ 6236 1
= 6237 452
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
imp 6244 89
imp 447 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6231 6250
imp 383 6251
imp 6252 89
imp 6227 6253
imp 6254 89
imp 6255 89
imp 392 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 1289 6261
all 6262
= 51 0
imp 6264 191
= 304 51
imp 6266 89
all 6267
imp 6268 89
= 217 355
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 1296 6274
imp 6275 89
imp 6276 89
imp 831 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6269 6282
imp 303 6283
imp 6284 89
imp 6265 6285
imp 6286 89
imp 6287 89
imp 1597 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
ind 1289
imp 6264 297
= 217 1307
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 1296 6300
imp 6301 89
imp 6302 89
imp 720 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6269 6308
imp 1253 6309
imp 6310 89
imp 6295 6311
imp 6312 89
imp 6313 89
imp 1297 6314
imp 6315 89
spec 6291 0 1800
spec 378 1 1800
spec 377 51 6318
mp 1253 6319 1800
mp 6316 6317 6320
intro 6321
mp 6293 6294 6322
= 256 0
imp 6324 191
= 304 1264
imp 6326 89
all 6327
imp 6328 89
= 8 756
imp 6330 89
all 6331
imp 6332 89
s 756
+ 6334 1
= 6335 253
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
imp 6342 89
imp 1394 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6329 6348
imp 495 6349
imp 6350 89
imp 6325 6351
imp 6352 89
imp 6353 89
imp 1628 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
= 304 329
imp 6360 89
all 6361
imp 6362 89
= 168 0
imp 6364 191
= 8 420
imp 6366 89
all 6367
imp 6368 89
+ 756 1
= 6370 253
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
imp 6377 89
imp 1394 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6363 6383
imp 495 6384
imp 6385 89
imp 6365 6386
imp 6387 89
imp 6388 89
imp 1628 6389
imp 6390 89
imp 6391 6383
imp 6363 6392
imp 495 6393
imp 6081 6073
imp 387 6395
imp 1500 6396
all 6397
spec 478 17 1800
spec 6398 6 6399
spec 6394 1 6400
mp 383 6401 1800
spec 483 5 1800
mp 1259 6402 6403
mp 1286 6404 1800
= 1264 0
imp 6406 191
= 304 756
imp 6408 89
all 6409
imp 6410 89
= 8 4993
imp 6412 89
all 6413
imp 6414 89
s 4993
+ 6416 1
= 6417 691
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6415 6422
imp 6423 89
imp 6424 89
imp 3442 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6411 6430
imp 1500 6431
imp 6432 89
imp 6407 6433
imp 6434 89
imp 6435 89
imp 3428 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 503 1254
imp 6324 1254
imp 4989 527
all 6444
all 6445
imp 6446 5009
imp 6447 89
imp 6448 89
imp 232 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 6343
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6329 6462
imp 495 6463
imp 6464 89
imp 6443 6465
imp 6466 89
imp 6467 89
imp 6442 6468
imp 6469 89
spec 6439 6 1800
imp 1505 6364
imp 191 6364
imp 3902 5635
imp 6474 89
imp 6475 89
imp 232 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 3751
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 308 6489
imp 1500 6490
imp 6491 89
imp 6473 6492
imp 6493 89
imp 6494 89
imp 6472 6495
imp 6496 89
+ 452 1
= 6498 1264
imp 6499 89
all 6500
imp 6501 89
* 17 252
+ 6503 1
= 6504 5
imp 6505 89
all 6506
imp 6507 89
= 8 6503
imp 6509 89
all 6510
imp 6511 89
= 452 1
imp 6512 6513
imp 6508 6514
spec 214 798 1800
spec 6515 256 6516
= 6335 5
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6522 6333
spec 490 256 1800
spec 6523 798 6524
mp 6242 6525 1800
mp 6502 6517 6526
mp 1269 6527 1800
imp 752 416
all 6529
all 6530
= 5905 758
imp 6532 89
all 6533
imp 6534 89
+ 763 5903
= 17 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6535 6541
imp 6542 89
imp 6543 89
imp 6531 6544
imp 6545 89
imp 6546 89
imp 232 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6457 6497
imp 1500 6556
imp 2373 393
= 169 310
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 204 6563
imp 6564 89
imp 6565 89
imp 5691 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 308 6571
imp 2379 6572
imp 6573 89
imp 855 6574
imp 6575 89
imp 6576 89
imp 6558 6577
imp 6578 89
imp 3442 6579
imp 2379 6580
all 6581
spec 880 112 1800
spec 6582 6 6583
spec 6557 798 6584
mp 495 6585 1800
= 5933 4995
imp 6587 89
all 6588
imp 6589 89
+ 5000 5931
= 17 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6590 6596
imp 6597 89
imp 6598 89
imp 6446 6599
imp 6600 89
imp 6601 89
imp 232 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 558 6610
= 3905 758
imp 6612 89
all 6613
imp 6614 89
+ 763 3903
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
imp 6623 89
imp 5666 6624
imp 6625 89
imp 6626 89
imp 232 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 3442 6635
all 6636
spec 1248 112 1800
spec 6637 5 6638
spec 6611 1 6639
mp 447 6640 1800
mp 6555 6586 6641
subst 6497 798 256 6528 6642
mp 6470 6471 6643
intro 6644
mp 6441 1800 6645
intro 6646
imp 6324 393
imp 558 6343
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6329 6653
imp 495 6654
imp 6655 89
imp 6648 6656
imp 6657 89
imp 6658 89
imp 504 6659
imp 6660 89
spec 6439 5 1800
imp 6406 505
imp 1552 6425
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6411 6668
imp 1500 6669
imp 6670 89
imp 6663 6671
imp 6672 89
imp 6673 89
imp 1506 6674
imp 6675 89
imp 6339 6676
imp 6333 6677
imp 558 6678
imp 6411 6679
imp 1500 6680
= 304 4993
imp 6682 89
all 6683
imp 6684 89
= 756 0
imp 6686 393
= 8 3906
imp 6688 89
all 6689
imp 6690 89
s 3906
+ 6692 1
= 6693 310
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6691 6698
imp 6699 89
imp 6700 89
imp 5691 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6685 6706
imp 2379 6707
imp 6708 89
imp 6687 6709
imp 6710 89
imp 6711 89
imp 6558 6712
imp 6713 89
imp 6421 6714
imp 6415 6715
imp 3442 6716
imp 6685 6717
imp 2379 6718
all 6719
imp 2454 393
= 563 401
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 562 6726
imp 6727 89
imp 6728 89
imp 4286 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 499 6734
imp 2460 6735
imp 6736 89
imp 506 6737
imp 6738 89
imp 6739 89
imp 6721 6740
imp 6741 89
imp 3462 6742
imp 451 6743
imp 2550 6744
imp 499 6745
imp 2460 6746
all 6747
all 6748
spec 592 112 1800
spec 6749 256 6750
spec 6720 5 6751
spec 6681 1 6752
mp 495 6753 1800
spec 483 168 1800
mp 6329 6754 6755
mp 447 6756 1800
= 330 1264
imp 6758 89
all 6759
imp 6760 89
= 25 420
imp 6762 89
all 6763
imp 6764 89
imp 1586 108
imp 6765 6766
spec 125 1 1800
spec 124 168 6768
spec 6767 256 6769
mp 1263 6770 1800
spec 102 168 1800
mp 6761 6771 6772
mp 6235 6757 6773
mp 6241 6774 1800
mp 6661 6662 6775
intro 6776
mp 6441 1800 6777
intro 6778
mp 6242 6647 6779
intro 6780
dne 6781
intro 6782
mp 1269 1800 1800
intro 6784
intro 6785
mp 1271 1800 6786
intro 6787
dne 6788
mp 1269 6783 6789
intro 6790
mp 1263 1800 1800
intro 6792
intro 6793
mp 1271 1800 6794
intro 6795
dne 6796
mp 1263 6791 6797
intro 6798
mp 1272 1800 1800
intro 6800
intro 6801
mp 1274 1800 6802
intro 6803
dne 6804
mp 1272 6799 6805
intro 6806
mp 447 1800 1800
intro 6808
intro 6809
mp 1274 1800 6810
intro 6811
dne 6812
mp 447 6807 6813
intro 6814
mp 1275 6815 1800
mp 6441 1800 6816
intro 6817
gen 6818
mp 1277 6405 6819
intro 6820
dne 6821
mp 6359 1800 6822
intro 6823
gen 6824
mp 1288 1800 6825
intro 6826
dne 6827
intro 6828
gen 6829
mp 6263 6323 6830
intro 6831
gen 6832
mp 1292 6224 6833
intro 6834
* 127 395
s 6836
+ 6837 1
= 6838 4995
imp 6839 89
all 6840
imp 6841 89
+ 5000 6836
= 17 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6842 6848
imp 6849 89
imp 6850 89
imp 5519 6851
imp 6852 89
imp 6853 89
imp 232 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
* 252 309
s 6863
+ 6864 1
= 6865 3908
imp 6866 89
all 6867
imp 6868 89
+ 3913 6863
= 17 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 6877 89
imp 5622 6878
imp 6879 89
imp 6880 89
imp 232 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
= 7 958
imp 6890 89
all 6891
imp 6892 89
* 1 958
+ 6894 5
= 395 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
imp 6902 251
imp 3899 6903
all 6904
all 6905
imp 6906 89
imp 6877 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 1084 251
imp 3941 6915
all 6916
all 6917
imp 6918 89
imp 5747 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
* 17 127
= 511 1154
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 1152 6933
imp 6934 89
imp 6935 251
imp 399 6936
all 6937
all 6938
imp 6939 89
imp 435 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
all 6948
all 6949
spec 1177 5 1800
spec 6950 1 6951
spec 1175 329 6952
spec 6927 6928 6953
* 395 400
s 6955
+ 6956 1
= 6957 3950
imp 6958 89
all 6959
imp 6960 89
+ 3955 6955
= 17 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6961 6967
imp 6968 89
imp 6969 89
imp 5735 6970
imp 6971 89
imp 6972 89
imp 232 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 3988 2396
all 6982
all 6983
* 309 511
s 6985
+ 6986 1
= 6987 3994
imp 6988 89
all 6989
imp 6990 89
+ 3999 6985
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6999 89
imp 6984 7000
imp 7001 89
imp 7002 89
imp 232 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
= 112 225
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 223 7016
imp 7017 89
= 252 244
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 242 7023
imp 7024 89
= 252 1517
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 1516 7030
imp 7031 89
imp 7025 7032
imp 3941 7033
all 7034
all 7035
= 112 6962
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 6961 7041
imp 7042 89
imp 7043 89
imp 7036 7044
imp 7045 89
imp 7046 89
imp 7018 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
spec 7009 5 1800
spec 7050 1 1800
* 51 112
s 7055
= 217 7056
imp 7057 89
all 7058
imp 7059 89
* 1 7056
+ 7061 51
= 127 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7060 7067
imp 7068 89
= 304 748
imp 7070 89
all 7071
imp 7072 89
= 304 1846
imp 7074 89
all 7075
imp 7076 89
* 51 127
s 7078
= 7 7079
imp 7080 89
all 7081
imp 7082 89
* 1 7079
+ 7084 5
= 252 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7083 7090
imp 7091 89
* 51 17
s 7093
= 7 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 5
= 112 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
imp 7092 7107
imp 7077 7108
spec 6905 0 1800
spec 7109 51 7110
spec 483 252 1800
mp 7073 7111 7112
mp 7069 7113 1800
mp 232 1800 7114
= 5 309
imp 7116 89
* 256 252
s 7118
= 514 7119
imp 7120 89
all 7121
imp 7122 89
* 1 7119
+ 7124 512
= 395 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7123 7130
imp 7131 89
+ 256 1
= 7133 2038
imp 7134 89
all 7135
imp 7136 89
= 1265 2080
imp 7138 89
all 7139
imp 7140 89
* 1264 395
s 7142
= 7 7143
imp 7144 89
all 7145
imp 7146 89
* 1 7143
+ 7148 5
= 309 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7147 7154
imp 7155 89
* 1264 127
s 7157
= 7 7158
imp 7159 89
all 7160
imp 7161 89
* 1 7158
+ 7163 5
= 252 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7162 7169
imp 7170 89
imp 7156 7171
imp 7141 7172
* 1 400
imp 1161 6902
imp 3988 7175
all 7176
spec 7177 6 1800
spec 7173 7174 7178
= 1265 6
imp 7180 89
all 7181
imp 7182 89
imp 1764 7183
spec 175 6 1800
spec 7184 309 7185
mp 1445 7186 1800
mp 7137 7179 7187
= 330 511
imp 7189 89
all 7190
imp 7191 89
* 329 395
s 7193
= 7 7194
imp 7195 89
all 7196
imp 7197 89
* 1 7194
+ 7199 5
= 309 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 7198 7205
imp 7206 89
= 1512 7143
imp 7208 89
all 7209
imp 7210 89
+ 7148 1510
= 309 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7211 7217
imp 7218 89
imp 7207 7219
imp 7192 7220
* 256 309
s 7222
= 2383 7223
imp 7224 89
all 7225
imp 7226 89
* 1 7223
+ 7228 2381
= 400 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7227 7234
imp 7235 89
imp 1161 7236
imp 2464 7237
all 7238
spec 7239 5 1800
spec 7221 1 7240
mp 1445 7241 1800
all 7177
imp 4033 1194
all 7244
all 7245
= 330 2080
imp 7247 89
all 7248
imp 7249 89
imp 683 7207
imp 7250 7251
imp 7246 7252
s 2465
= 169 7254
imp 7255 89
all 7256
imp 7257 89
* 168 511
s 7259
= 7 7260
imp 7261 89
all 7262
imp 7263 89
* 1 7260
+ 7265 5
= 1509 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
imp 7273 1161
imp 7258 7274
all 7275
all 7276
imp 6902 1161
imp 3988 7278
imp 7277 7279
all 7280
* 168 1509
s 7282
= 7 7283
imp 7284 89
all 7285
imp 7286 89
* 1 7283
+ 7288 5
= 2380 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7287 7294
imp 7295 89
imp 7296 1193
imp 1069 7297
all 7298
all 7299
imp 1084 1193
imp 1201 7301
imp 7300 7302
all 7303
all 7304
* 168 2380
s 7306
= 7 7307
imp 7308 89
all 7309
imp 7310 89
* 1 7307
+ 7312 5
= 2465 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7311 7318
imp 7319 89
= 1509 1077
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 1075 7325
imp 7326 89
imp 7320 7327
imp 1069 7328
all 7329
all 7330
= 400 1125
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 1123 7336
imp 7337 89
imp 7338 7273
imp 1201 7339
imp 7331 7340
all 7341
all 7342
all 7343
* 168 2465
s 7345
= 7 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 5
= 2567 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
imp 7359 1084
imp 1069 7360
all 7361
all 7362
imp 1208 7296
imp 1201 7364
imp 7363 7365
all 7366
all 7367
all 7368
all 7369
= 2649 1186
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 1184 7375
imp 7376 89
imp 7377 1084
imp 1069 7378
all 7379
all 7380
= 2465 1077
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 1075 7386
imp 7387 89
imp 1208 7388
imp 1201 7389
imp 7381 7390
all 7391
all 7392
all 7393
all 7394
all 7395
spec 1217 252 1800
spec 7396 127 7397
spec 7370 112 7398
spec 7344 17 7399
spec 7305 1846 7400
spec 7281 5 7401
spec 7253 1 7402
mp 7243 7403 1800
mp 3899 7404 1800
mp 251 7405 1800
mp 6902 7242 7406
mp 7132 7188 7407
intro 7408
= 25 400
imp 7410 89
all 7411
imp 7412 89
imp 3347 89
imp 7414 1764
imp 121 7415
spec 210 5 1800
spec 7416 309 7417
= 330 6
imp 7419 89
all 7420
imp 7421 89
imp 7422 121
spec 896 5 1800
spec 7423 309 7424
mp 3899 7425 1800
mp 7413 7418 7426
mp 7117 7427 1800
mp 1445 7409 7428
mp 526 1800 7429
intro 7430
* 17 1509
s 7432
+ 7433 1
* 6225 127
s 7435
= 7434 7436
imp 7437 89
all 7438
imp 7439 89
* 1 7436
+ 7441 7432
= 252 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7440 7447
imp 7448 89
subst 5140 5 309 1800 5142
* 4037 127
s 7451
= 1512 7452
imp 7453 89
all 7454
imp 7455 89
* 1 7452
+ 7457 1510
= 252 7458
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7456 7463
imp 7464 89
* 2038 112
s 7466
= 7 7467
imp 7468 89
all 7469
imp 7470 89
* 1 7467
+ 7472 5
= 127 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7471 7478
imp 7479 89
= 1847 7467
imp 7481 89
all 7482
imp 7483 89
+ 7472 309
= 127 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7484 7490
imp 7491 89
* 2080 127
s 7493
= 2039 7494
imp 7495 89
all 7496
imp 7497 89
* 1 7494
+ 7499 400
= 252 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
= 7 7494
imp 7508 89
all 7509
imp 7510 89
+ 7499 5
= 252 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7511 7517
imp 7518 89
= 309 1
imp 7519 7520
imp 7507 7521
* 3984 252
s 7523
= 169 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 17
= 395 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
= 7 7524
imp 7538 89
all 7539
imp 7540 89
+ 7529 5
= 395 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 104
imp 7537 7550
all 7551
= 169 7194
imp 7553 89
all 7554
imp 7555 89
+ 7199 17
= 309 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
imp 7207 104
imp 7564 7565
all 7566
all 7567
= 400 664
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 662 7573
imp 7574 89
= 400 676
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 675 7580
imp 7581 89
imp 7582 104
imp 7575 7583
all 7584
all 7585
all 7586
spec 689 112 1800
spec 7587 17 7588
spec 7568 309 7589
spec 7552 395 7590
spec 7522 1 7591
* 2038 252
s 7593
= 1847 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 309
= 395 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
= 2039 2038
imp 7608 89
all 7609
imp 7610 89
= 2081 2080
imp 7612 89
all 7613
imp 7614 89
* 2080 395
s 7616
= 7 7617
imp 7618 89
all 7619
imp 7620 89
* 1 7617
+ 7622 5
= 309 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7621 7628
imp 7629 89
imp 7630 7519
imp 7615 7631
spec 7177 309 1800
spec 7632 395 7633
spec 92 1846 1800
mp 7611 7634 7635
mp 7607 7636 1800
mp 7492 7592 7637
= 169 1002
imp 7639 89
all 7640
imp 7641 89
* 1 1002
+ 7643 17
= 252 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
subst 7651 5 309 1800 1800
mp 7480 7638 7652
subst 7465 395 1 7653 1800
subst 7449 309 5 7450 7654
mp 526 1800 7655
intro 7656
mp 7117 7431 7657
intro 7658
dne 7659
intro 7660
intro 7661
gen 7662
gen 7663
mp 5622 1800 7664
mp 6877 7665 1800
intro 7666
mp 6880 7115 7667
intro 7668
mp 6883 7054 7669
intro 7670
mp 7052 7053 7671
intro 7672
intro 7673
mp 6906 1800 1800
intro 7675
intro 7676
mp 6908 1800 7677
intro 7678
dne 7679
mp 6906 7674 7680
intro 7681
mp 6877 1800 1800
intro 7683
intro 7684
mp 6908 1800 7685
intro 7686
dne 7687
mp 6877 7682 7688
intro 7689
mp 6909 7690 1800
mp 7011 1800 7691
intro 7692
gen 7693
mp 6911 1800 7694
intro 7695
dne 7696
mp 6981 1800 7697
intro 7698
gen 7699
mp 6914 6954 7700
intro 7701
dne 7702
intro 7703
mp 435 1800 1800
intro 7705
intro 7706
mp 821 1800 7707
intro 7708
dne 7709
mp 435 7704 7710
intro 7711
mp 820 1800 1800
intro 7713
intro 7714
mp 821 1800 7715
intro 7716
dne 7717
mp 820 7712 7718
intro 7719
mp 822 1800 1800
intro 7721
intro 7722
mp 824 1800 7723
intro 7724
dne 7725
mp 822 7720 7726
intro 7727
mp 232 1800 1800
intro 7729
intro 7730
mp 824 1800 7731
intro 7732
dne 7733
mp 232 7728 7734
intro 7735
mp 825 7736 1800
mp 6889 1800 7737
intro 7738
gen 7739
mp 827 1800 7740
intro 7741
dne 7742
mp 6862 1800 7743
intro 7744
gen 7745
mp 830 1800 7746
intro 7747
dne 7748
intro 7749
gen 7750
gen 7751
gen 7752
mp 1249 6835 7753
intro 7754
* 329 309
s 7756
= 7 7757
imp 7758 89
all 7759
imp 7760 89
* 1 7757
+ 7762 5
= 400 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7761 7768
imp 7769 89
imp 7770 89
all 7771
imp 1193 89
all 7773
imp 7774 89
= 1509 244
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 242 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
all 7785
spec 746 395 1800
spec 7786 252 7787
spec 7775 5 7788
= 169 7757
imp 7790 89
all 7791
imp 7792 89
+ 7762 17
= 400 7794
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 7793 7799
imp 7800 89
* 420 400
s 7802
= 7 7803
imp 7804 89
all 7805
imp 7806 89
* 1 7803
+ 7808 5
= 511 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7807 7814
imp 7815 89
= 169 961
imp 7817 89
all 7818
imp 7819 89
* 1 961
+ 7821 17
= 395 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7820 7827
imp 7828 89
= 7 961
imp 7830 89
all 7831
imp 7832 89
+ 7821 5
= 395 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7833 7839
imp 7840 89
* 420 395
s 7842
= 169 7843
imp 7844 89
all 7845
imp 7846 89
* 1 7843
+ 7848 17
= 309 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
= 7 7843
imp 7857 89
all 7858
imp 7859 89
+ 7848 5
= 309 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7860 7866
imp 7867 89
imp 7868 104
imp 7856 7869
* 531 309
s 7871
= 169 7872
imp 7873 89
all 7874
imp 7875 89
* 1 7872
+ 7877 17
= 400 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7876 7883
imp 7884 89
= 7 7872
imp 7886 89
all 7887
imp 7888 89
+ 7877 5
= 400 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7889 7895
imp 7896 89
imp 7897 104
imp 7885 7898
all 7899
* 329 400
s 7901
= 169 7902
imp 7903 89
all 7904
imp 7905 89
* 1 7902
+ 7907 17
= 511 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7906 7913
imp 7914 89
= 7 7902
imp 7916 89
all 7917
imp 7918 89
+ 7907 5
= 511 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7919 7925
imp 7926 89
imp 7927 104
imp 7915 7928
all 7929
all 7930
= 1509 664
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 662 7936
imp 7937 89
= 1509 676
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 675 7943
imp 7944 89
imp 7945 104
imp 7938 7946
all 7947
all 7948
all 7949
spec 689 252 1800
spec 7950 127 7951
spec 7931 17 7952
spec 7900 1 7953
spec 7870 5 7954
= 563 252
imp 7956 89
all 7957
imp 7958 89
imp 7816 7868
imp 7959 7960
imp 399 7274
all 7962
spec 7963 17 1800
spec 7961 1 7964
mp 3533 7965 1800
mp 7770 7966 1800
mp 7841 7955 7967
mp 7829 7968 1800
subst 7816 1 5 7969 1800
mp 7801 1800 7970
intro 7971
gen 7972
mp 7772 7789 7973
intro 7974
dne 7975
intro 7976
intro 7977
intro 7978
gen 7979
gen 7980
gen 7981
gen 7982
gen 7983
gen 7984
gen 7985
mp 1218 7755 7986
intro 7987
imp 562 908
imp 308 7989
all 7990
+ 252 17
+ 7992 1
= 7993 5
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7991 7998
imp 7999 89
imp 8000 89
imp 308 8001
imp 8002 89
imp 8003 89
all 8004
+ 395 112
+ 8006 1
= 8007 5
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 911 8012
imp 8013 89
imp 8014 89
imp 308 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
spec 921 113 1800
spec 8020 5 8021
imp 1193 251
imp 510 8023
all 8024
all 8025
imp 8026 89
imp 1362 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 1161 1132
imp 399 8036
all 8037
all 8038
imp 8039 89
all 8040
imp 1556 908
imp 308 8042
all 8043
imp 1193 1132
imp 510 8045
all 8046
all 8047
imp 8048 89
all 8049
imp 8050 89
imp 2765 8051
imp 8044 8052
imp 308 8053
= 2450 5
imp 8055 89
all 8056
imp 8057 89
imp 7273 1132
imp 1069 8059
all 8060
all 8061
imp 8062 89
all 8063
imp 8064 89
imp 8058 8065
imp 911 8066
imp 308 8067
all 8068
= 2556 5
imp 8070 89
all 8071
imp 8072 89
= 2380 1077
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 1075 8078
imp 8079 89
imp 8080 1132
imp 1069 8081
all 8082
all 8083
imp 8084 89
all 8085
imp 8086 89
imp 8073 8087
imp 911 8088
imp 308 8089
all 8090
all 8091
spec 1145 127 1800
spec 8092 112 8093
spec 8069 17 8094
spec 8054 1 8095
mp 308 8096 1800
mp 7991 8097 1800
= 1501 7992
imp 8099 89
all 8100
imp 8101 89
= 2369 8006
imp 8103 89
all 8104
imp 8105 89
imp 8011 2765
imp 8106 8107
= 2450 17
imp 8109 89
all 8110
imp 8111 89
imp 108 8058
imp 8112 8113
all 8114
spec 125 127 1800
spec 8115 5306 8116
spec 8108 1 8117
= 5306 5306
spec 8100 5 1800
refl 5306
law 8121
mp 8119 8120 8122
intro 8123
mp 8102 8118 8124
mp 7997 8125 1800
mp 3686 8098 8126
imp 7273 251
imp 1445 8128
all 8129
all 8130
imp 8131 89
imp 1896 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
* 531 112
s 8141
= 563 8142
imp 8143 89
all 8144
imp 8145 89
* 1 8142
+ 8147 127
= 5 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8146 8153
imp 8154 89
= 127 6895
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 6893 8160
imp 8161 89
= 112 6895
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 6893 8167
imp 8168 89
imp 8162 8169
imp 510 8170
all 8171
all 8172
imp 8173 89
imp 8155 8174
imp 8175 89
imp 8176 89
all 8177
imp 1556 993
imp 308 8179
all 8180
imp 1932 1055
imp 308 8182
all 8183
* 748 127
s 8185
= 169 8186
imp 8187 89
all 8188
imp 8189 89
* 1 8186
+ 8191 17
= 5 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8190 8197
imp 8198 89
= 252 1077
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 1075 8204
imp 8205 89
imp 8206 1091
imp 1445 8207
all 8208
all 8209
imp 8210 89
imp 8199 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 451 8216
imp 8184 8217
imp 499 8218
imp 451 949
imp 308 8220
all 8221
= 5 7822
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 7820 8227
imp 8228 89
= 395 1154
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 1152 8234
imp 8235 89
= 112 1154
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 1152 8241
imp 8242 89
imp 8236 8243
imp 1069 8244
all 8245
all 8246
imp 8247 89
imp 8229 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 562 8253
imp 8222 8254
imp 945 8255
all 8256
spec 1107 1 1800
spec 1106 5 8258
spec 8257 112 8259
spec 8219 17 8260
mp 387 8261 1800
mp 8181 8262 1800
= 8007 17
imp 8264 89
all 8265
imp 8266 89
= 113 8006
imp 8268 89
all 8269
imp 8270 89
+ 309 127
= 128 8272
imp 8273 89
all 8274
imp 8275 89
+ 8272 1
= 8277 5
imp 8278 89
all 8279
imp 8280 89
imp 8281 1117
imp 8276 8282
spec 6003 7992 6004
spec 8283 5 8284
+ 17 252
= 8286 7992
spec 8269 252 1800
spec 5254 252 5255
mp 8287 8288 8289
intro 8290
mp 8271 8285 8291
mp 8267 8292 1800
mp 117 8263 8293
= 1933 1993
imp 8295 89
all 8296
imp 8297 89
+ 1998 395
= 17 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 8298 8304
imp 8305 89
imp 7296 251
imp 1988 8307
all 8308
all 8309
imp 8310 89
imp 8306 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
spec 8317 1 1800
imp 1193 8169
imp 510 8321
all 8322
all 8323
imp 8324 89
imp 8155 8325
imp 8326 89
spec 8135 17 1800
mp 8155 1800 1800
= 330 400
imp 8330 89
all 8331
imp 8332 89
= 252 7200
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 7198 8338
imp 8339 89
= 127 7200
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 7198 8345
imp 8346 89
imp 8340 8347
imp 8333 8348
= 252 1154
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 1152 8354
imp 8355 89
imp 8236 8356
imp 1988 8357
all 8358
spec 8359 5 1800
spec 8349 1 8360
mp 510 8361 1800
* 329 511
s 8363
= 7 8364
imp 8365 89
all 8366
imp 8367 89
* 1 8364
+ 8369 5
= 1509 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8368 8375
imp 8376 89
imp 8377 8340
imp 8333 8378
imp 7296 8236
imp 1988 8380
all 8381
spec 8382 5 1800
spec 8379 1 8383
mp 510 8384 1800
mp 1193 8385 1800
mp 8162 8362 8386
intro 8387
intro 8388
gen 8389
gen 8390
mp 8324 8329 8391
intro 8392
mp 8327 8328 8393
intro 8394
mp 8137 8320 8395
intro 8396
intro 8397
mp 8173 1800 1800
intro 8399
intro 8400
mp 8175 1800 8401
intro 8402
dne 8403
mp 8173 8398 8404
intro 8405
intro 8329
intro 8407
mp 8175 1800 8408
intro 8409
dne 8410
mp 8155 8406 8411
intro 8412
mp 8176 8413 1800
mp 8319 1800 8414
intro 8415
gen 8416
mp 8178 8294 8417
intro 8418
dne 8419
mp 8140 1800 8420
intro 8421
gen 8422
mp 8041 8127 8423
intro 8424
dne 8425
intro 8426
mp 7997 1800 1800
intro 8428
intro 8429
mp 7999 1800 8430
intro 8431
dne 8432
mp 7997 8427 8433
intro 8434
mp 7991 1800 1800
intro 8436
intro 8437
mp 7999 1800 8438
intro 8439
dne 8440
mp 7991 8435 8441
intro 8442
mp 8000 1800 1800
intro 8444
intro 8445
mp 8002 1800 8446
intro 8447
dne 8448
mp 8000 8443 8449
intro 8450
mp 308 1800 1800
intro 8452
intro 8453
mp 8002 1800 8454
intro 8455
dne 8456
mp 308 8451 8457
intro 8458
mp 8003 8459 1800
mp 8035 1800 8460
intro 8461
gen 8462
mp 8005 8022 8463
intro 8464
dne 8465
gen 8466
gen 8467
gen 8468
gen 8469
mp 1178 7988 8470
intro 8471
imp 1161 8169
imp 1912 8473
all 8474
all 8475
imp 8476 89
all 8477
imp 8478 89
imp 451 8479
all 8480
= 25 17
imp 8482 89
all 8483
imp 8484 89
spec 8480 5 1800
spec 92 5 1800
mp 8485 8486 8487
intro 8488
= 169 420
imp 8490 89
all 8491
imp 8492 89
imp 8493 8473
all 8494
all 8495
imp 8496 89
all 8497
imp 8498 89
imp 1000 8499
imp 8480 8500
all 8501
= 2 17
imp 8503 89
all 8504
imp 8505 89
imp 236 1133
all 8507
all 8508
imp 8509 89
all 8510
imp 8511 89
imp 8506 8512
ind 8480
= 0 244
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 242 8519
imp 8520 89
imp 6902 8521
imp 236 8522
all 8523
all 8524
spec 8510 0 1800
= 169 17
imp 8527 89
all 8528
imp 8529 89
spec 181 5 1800
= 330 0
imp 8532 89
all 8533
imp 8534 89
imp 97 1764
imp 8535 8536
imp 108 1586
imp 1832 8538
all 8539
spec 125 6 1800
spec 8540 0 8541
spec 8537 5 8542
mp 236 8543 1800
mp 8506 8544 2328
mp 8530 8531 8545
intro 8546
dne 8547
intro 8548
intro 8549
gen 8550
gen 8551
mp 8525 8526 8552
intro 8553
intro 8554
mp 8513 8514 8555
mp 451 1800 1800
= 169 531
imp 8558 89
all 8559
imp 8560 89
imp 1193 1091
imp 8561 8562
all 8563
all 8564
imp 8565 89
all 8566
imp 8567 89
imp 7207 89
all 8569
imp 1161 89
all 8571
imp 8572 89
= 511 244
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 242 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
all 8583
spec 746 252 1800
spec 8584 127 8585
spec 8573 5 8586
imp 7273 8243
imp 752 8588
all 8589
all 8590
imp 8591 89
all 8592
imp 8593 89
* 420 252
s 8595
= 169 8596
imp 8597 89
all 8598
imp 8599 89
* 1 8596
+ 8601 17
= 5 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8600 8607
imp 8608 89
imp 8356 8243
imp 399 8610
all 8611
all 8612
imp 8613 89
imp 8609 8614
imp 8615 89
imp 8616 89
all 8617
= 59 395
imp 8619 89
all 8620
imp 8621 89
imp 1556 8622
imp 308 8623
all 8624
* 531 395
s 8626
= 169 8627
imp 8628 89
all 8629
imp 8630 89
* 1 8627
+ 8632 17
= 5 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8631 8638
imp 8639 89
= 395 1186
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 1184 8645
imp 8646 89
= 112 1186
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 1184 8652
imp 8653 89
imp 8647 8654
imp 510 8655
all 8656
all 8657
imp 8658 89
imp 8640 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 1556 8664
imp 8625 8665
imp 1487 8666
= 59 309
imp 8668 89
all 8669
imp 8670 89
imp 451 8671
imp 308 8672
all 8673
= 5 7794
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 7793 8679
imp 8680 89
= 309 7266
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 7264 8686
imp 8687 89
= 112 7266
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 7264 8693
imp 8694 89
imp 8688 8695
imp 1069 8696
all 8697
all 8698
imp 8699 89
imp 8681 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 1932 8705
imp 8674 8706
imp 1841 8707
all 8708
= 400 1077
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 1075 8714
imp 8715 89
imp 8716 1091
imp 1069 8717
all 8718
all 8719
imp 8720 89
imp 1065 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 451 8726
imp 1058 8727
imp 499 8728
all 8729
all 8730
spec 1107 5 1800
spec 8731 112 8732
spec 8709 17 8733
spec 8667 1 8734
mp 945 8735 1800
imp 1845 8622
imp 308 8737
spec 8738 1 1800
mp 308 8739 1800
= 128 395
imp 8741 89
all 8742
imp 8743 89
imp 3686 108
imp 2536 8745
spec 124 112 6768
spec 8746 252 8747
mp 562 8748 1800
mp 8744 8749 1800
mp 1932 8740 8750
intro 8751
intro 8752
gen 8753
mp 952 8736 8754
= 2450 127
imp 8756 89
all 8757
imp 8758 89
imp 8073 108
imp 7413 8760
spec 124 395 6768
spec 8761 112 8762
* 420 309
s 8764
= 7 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 5
= 400 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
imp 8778 2037
imp 1193 2079
all 8780
= 8 1509
imp 8782 89
all 8783
imp 8784 89
imp 7782 8785
all 8786
all 8787
spec 1112 395 1800
spec 8788 252 8789
spec 8781 17 8790
spec 8779 1 8791
mp 7207 8792 1800
mp 1845 8763 8793
mp 8759 8794 1800
mp 562 8755 8795
imp 7296 8654
imp 4989 8797
all 8798
all 8799
imp 8800 89
all 8801
imp 8802 89
spec 8801 1 1800
= 5 252
imp 8805 89
= 330 309
imp 8807 89
all 8808
imp 8809 89
= 395 7920
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 7919 8815
imp 8816 89
= 127 7920
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 7919 8822
imp 8823 89
imp 8817 8824
imp 8810 8825
= 252 7266
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 7264 8831
imp 8832 89
imp 8688 8833
imp 1445 8834
all 8835
spec 8836 5 1800
spec 8826 1 8837
mp 399 8838 1800
* 329 1509
s 8840
= 7 8841
imp 8842 89
all 8843
imp 8844 89
* 1 8841
+ 8846 5
= 2380 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8845 8852
imp 8853 89
imp 8854 8817
imp 8810 8855
imp 7320 8688
imp 1445 8857
all 8858
spec 8859 5 1800
spec 8856 1 8860
mp 399 8861 1800
mp 7273 8862 1800
mp 8356 8839 8863
intro 8864
= 25 395
imp 8866 89
all 8867
imp 8868 89
spec 7416 252 7417
spec 7423 252 7424
mp 752 8871 1800
mp 8869 8870 8872
mp 8806 8873 1800
mp 399 8865 8874
mp 8243 1800 8875
intro 8876
* 6 400
s 8878
= 169 8879
imp 8880 89
all 8881
imp 8882 89
* 1 8879
+ 8884 17
= 127 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8883 8890
imp 8891 89
subst 5140 5 252 1800 5142
* 748 511
s 8894
= 7 8895
imp 8896 89
all 8897
imp 8898 89
* 1 8895
+ 8900 5
= 1509 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8899 8906
imp 8907 89
* 1846 400
s 8909
= 7 8910
imp 8911 89
all 8912
imp 8913 89
* 1 8910
+ 8915 5
= 127 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 8914 8921
imp 8922 89
= 563 8895
imp 8924 89
all 8925
imp 8926 89
+ 8900 127
= 1509 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
imp 8927 8933
imp 8934 89
* 1846 1509
s 8936
= 1557 8937
imp 8938 89
all 8939
imp 8940 89
* 1 8937
+ 8942 252
= 2380 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
= 7 8937
imp 8951 89
all 8952
imp 8953 89
+ 8942 5
= 2380 8955
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 8954 8960
imp 8961 89
imp 8962 5781
imp 8950 8963
* 2038 2380
s 8965
= 169 8966
imp 8967 89
all 8968
imp 8969 89
* 1 8966
+ 8971 17
= 2465 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8970 8977
imp 8978 89
= 7 8966
imp 8980 89
all 8981
imp 8982 89
+ 8971 5
= 2465 8984
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 8983 8989
imp 8990 89
imp 8991 104
imp 8979 8992
all 8993
* 329 2465
s 8995
= 169 8996
imp 8997 89
all 8998
imp 8999 89
* 1 8996
+ 9001 17
= 2567 9002
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 9000 9007
imp 9008 89
= 7 8996
imp 9010 89
all 9011
imp 9012 89
+ 9001 5
= 2567 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9013 9019
imp 9020 89
imp 9021 104
imp 9009 9022
all 9023
all 9024
= 2649 664
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 662 9030
imp 9031 89
= 2649 676
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 675 9037
imp 9038 89
imp 9039 104
imp 9032 9040
all 9041
all 9042
all 9043
spec 689 511 1800
spec 9044 400 9045
spec 9025 252 9046
spec 8994 112 9047
spec 8964 1 9048
mp 8935 9049 1800
mp 8908 9050 1800
subst 8923 112 1 9051 1800
intro 9052
* 6 1509
s 9054
= 169 9055
imp 9056 89
all 9057
imp 9058 89
* 1 9055
+ 9060 17
= 2380 9061
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 9059 9066
imp 9067 89
= 1 395
refl 252
law 9070
subst 9069 252 5 8893 9071
subst 9068 5 252 9072 1800
mp 8908 9053 9073
subst 8892 252 5 8893 9074
mp 8243 1800 9075
intro 9076
mp 8806 8877 9077
intro 9078
dne 9079
intro 9080
intro 9081
gen 9082
gen 9083
mp 8591 8804 9084
intro 9085
intro 9086
mp 8613 1800 1800
intro 9088
intro 9089
mp 8615 1800 9090
intro 9091
dne 9092
mp 8613 9087 9093
intro 9094
mp 8609 1800 1800
intro 9096
intro 9097
mp 8615 1800 9098
intro 9099
dne 9100
mp 8609 9095 9101
intro 9102
mp 8616 9103 1800
mp 8803 1800 9104
intro 9105
gen 9106
mp 8618 8796 9107
intro 9108
dne 9109
mp 8594 1800 9110
intro 9111
gen 9112
mp 8570 8587 9113
intro 9114
dne 9115
mp 8568 1800 9116
intro 9117
gen 9118
mp 8478 8557 9119
intro 9120
dne 9121
intro 9122
= 25 168
imp 9124 89
all 9125
imp 9126 89
imp 186 108
imp 9127 9128
spec 124 193 6768
spec 9129 17 9130
spec 102 1 1800
mp 102 9131 9132
mp 1000 9133 1800
mp 451 9123 9134
intro 9135
intro 9136
gen 9137
mp 8502 8556 9138
mp 8481 8489 9139
intro 9140
intro 9141
intro 9142
gen 9143
gen 9144
gen 9145
gen 9146
mp 1146 8472 9147
intro 9148
mp 248 1800 1800
intro 9150
intro 9151
mp 250 1800 9152
intro 9153
dne 9154
+ 5 243
= 9156 127
spec 2534 243 1800
* 5 658
+ 17 9159
= 9160 1
= 1 252
refl 127
law 9163
subst 9162 127 244 1800 9164
= 25 42
spec 15 5 1800
spec 9166 243 9167
subst 9161 244 127 9165 9168
mp 9157 9158 9169
intro 9170
mp 2536 1800 9171
intro 9172
gen 9173
mp 247 9155 9174
intro 9175
dne 9176
intro 9177
gen 9178
gen 9179
gen 9180
gen 9181
mp 1113 9149 9182
intro 9183
* 6 252
s 9185
* 9186 1
* 8596 17
s 9188
= 9187 9189
imp 9190 89
all 9191
imp 9192 89
imp 6116 9193
all 9194
imp 9195 89
all 9196
imp 204 949
imp 308 9198
all 9199
* 6 395
s 9201
* 9202 1
* 7194 17
s 9204
= 9203 9205
imp 9206 89
all 9207
imp 9208 89
imp 1000 9209
all 9210
imp 9211 89
all 9212
imp 9213 89
imp 9200 9214
imp 945 9215
spec 1017 17 1800
spec 9216 5 9217
mp 499 9218 1800
mp 1058 9219 1800
= 330 8596
imp 9221 89
all 9222
imp 9223 89
+ 8601 112
= 5 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9224 9230
imp 9231 89
imp 1161 8243
imp 399 9233
all 9234
all 9235
imp 9236 89
imp 9232 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
* 658 5
s 9243
* 657 252
+ 9245 17
* 9244 9246
+ 252 9247
= 9248 664
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 662 9253
imp 9254 89
* 8627 112
s 9256
* 8626 309
+ 9258 127
* 9257 9259
+ 309 9260
= 9261 1077
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 1075 9266
imp 9267 89
imp 1084 9268
imp 1069 9269
all 9270
all 9271
imp 9272 89
imp 9255 9273
imp 9274 89
s 643
* 237 127
+ 9277 5
* 9276 9278
+ 127 9279
spec 9240 9280 1800
= 25 657
imp 9282 89
all 9283
imp 9284 89
imp 121 7422
spec 175 5 1800
spec 9286 237 9287
= 128 657
imp 9289 89
all 9290
imp 9291 89
= 25 127
imp 9293 89
all 9294
imp 9295 89
= 113 252
imp 9297 89
all 9298
imp 9299 89
imp 3686 121
imp 9300 9301
spec 2944 112 2945
spec 9302 237 9303
mp 9296 9304 1800
+ 7078 1
= 9306 657
imp 9307 89
all 9308
imp 9309 89
= 128 7078
imp 9311 89
all 9312
imp 9313 89
* 51 252
= 1501 9315
imp 9316 89
all 9317
imp 9318 89
+ 9315 1
= 9320 5
imp 9321 89
all 9322
imp 9323 89
imp 9324 3686
imp 9319 9325
= 2369 17
imp 9327 89
all 9328
imp 9329 89
imp 108 2765
imp 9330 9331
all 9332
spec 125 112 1800
spec 9333 7055 9334
spec 9326 237 9335
= 112 7055
imp 5781 3686
spec 110 112 1800
spec 9338 7055 9339
= 1 7078
spec 56 112 1800
refl 7055
law 9343
subst 9341 7055 112 9342 9344
mp 9337 9340 9345
mp 9314 9336 9346
= 128 127
imp 9348 89
all 9349
imp 9350 89
= 304 420
imp 9352 89
all 9353
imp 9354 89
= 9320 421
imp 9356 89
all 9357
imp 9358 89
imp 3686 9359
imp 9355 9360
= 304 531
imp 9362 89
all 9363
imp 9364 89
+ 7093 1
= 9366 532
imp 9367 89
all 9368
imp 9369 89
imp 108 9370
imp 9365 9371
all 9372
= 9366 148
imp 9374 89
all 9375
imp 9376 89
imp 108 9377
imp 499 9378
all 9379
all 9380
spec 157 51 1800
spec 9381 168 9382
spec 9373 112 9383
spec 9361 112 9384
spec 483 17 1800
mp 6363 9385 9386
spec 92 112 1800
mp 9351 9387 9388
mp 9310 9347 9389
mp 9292 9305 9390
mp 9285 9288 9391
mp 662 1800 9392
* 1 9278
+ 9394 127
* 9395 238
+ 9396 5
= 9280 9397
spec 9250 9395 1800
s 1032
* 9400 9246
+ 252 9401
* 1 9246
+ 9403 252
* 9404 658
+ 9405 17
= 9402 9406
* 8596 1
s 9408
* 8595 395
+ 9410 5
* 9409 9411
+ 395 9412
* 1 9411
+ 9414 395
* 9415 8596
+ 9416 5
= 9413 9417
all 9418
* 8627 1
s 9420
* 8626 17
+ 9422 5
* 9421 9423
+ 17 9424
* 1 9423
+ 9426 17
* 9427 8627
+ 9428 5
= 9425 9429
all 9430
all 9431
spec 1030 237 1800
spec 9432 127 9433
spec 9419 5 9434
spec 9407 1 9435
mp 9398 9399 9436
intro 9437
mp 9252 9393 9438
intro 9439
mp 9255 1800 9440
* 1071 1
= 9442 9260
imp 9443 89
all 9444
imp 9445 89
* 7757 1
= 9447 5
imp 9448 89
all 9449
imp 9450 89
+ 400 5
= 9452 7794
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 7793 9457
imp 9458 89
imp 9451 9459
imp 7801 9460
+ 9410 112
* 9189 9462
= 169 7803
imp 9464 89
all 9465
imp 9466 89
+ 7808 17
= 511 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9467 9473
imp 9474 89
* 7803 1
= 9476 5
imp 9477 89
all 9478
imp 9479 89
+ 511 5
= 9481 9468
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9467 9486
imp 9487 89
imp 9480 9488
imp 9475 9489
all 9490
= 169 8364
imp 9492 89
all 9493
imp 9494 89
+ 8369 17
= 1509 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9495 9501
imp 9502 89
* 8364 1
= 9504 5
imp 9505 89
all 9506
imp 9507 89
+ 1509 5
= 9509 9496
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9495 9514
imp 9515 89
imp 9508 9516
imp 9503 9517
all 9518
all 9519
= 2380 664
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 662 9525
imp 9526 89
+ 2380 5
= 9528 664
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 662 9533
imp 9534 89
imp 1036 9535
imp 9527 9536
all 9537
all 9538
all 9539
spec 1050 395 1800
spec 9540 252 9541
spec 9520 5 9542
spec 9491 1 9543
spec 9461 9463 9544
mp 1084 9545 1800
= 9442 9257
imp 9547 89
all 9548
imp 9549 89
* 748 309
s 9551
* 9552 127
s 9553
= 9447 9554
imp 9555 89
all 9556
imp 9557 89
* 9554 5
= 9447 9559
imp 9560 89
all 9561
imp 9562 89
imp 9558 9563
= 9476 17
imp 9565 89
all 9566
imp 9567 89
= 9476 69
imp 9569 89
all 9570
imp 9571 89
imp 9568 9572
all 9573
spec 893 9186 1800
spec 9574 9189 9575
spec 9564 9462 9576
* 6 309
s 9578
* 9579 1
= 9580 9554
imp 9581 89
all 9582
imp 9583 89
imp 2770 9584
spec 9585 5 1800
mp 1069 9586 1800
mp 9550 9577 9587
mp 9446 9546 9588
intro 9589
intro 9590
gen 9591
gen 9592
mp 9272 9441 9593
intro 9594
mp 9275 9281 9595
intro 9596
mp 9242 1800 9597
intro 9598
gen 9599
mp 9197 9220 9600
intro 9601
dne 9602
intro 9603
intro 9604
intro 9605
gen 9606
gen 9607
gen 9608
gen 9609
mp 1108 9184 9610
intro 9611
mp 662 1800 1800
intro 9613
intro 9614
mp 670 1800 9615
intro 9616
dne 9617
mp 662 1800 9618
mp 668 1800 1800
intro 9620
intro 9621
mp 670 1800 9622
intro 9623
dne 9624
+ 395 17
= 9626 9225
imp 9627 89
all 9628
imp 9629 89
= 9408 17
imp 9631 89
all 9632
+ 309 112
+ 8632 127
= 9634 9635
imp 9636 89
all 9637
imp 9638 89
* 8 8596
+ 9640 112
= 9626 9641
spec 9637 8 1800
* 18 8627
+ 9644 127
= 5253 9645
* 5 8596
+ 9647 112
= 1 309
refl 395
law 9650
subst 9649 395 9648 1800 9651
* 17 8627
+ 9653 127
+ 9654 1
= 9655 9645
* 8627 5
= 1 9657
refl 9408
law 9659
subst 9658 9408 17 1800 9660
subst 2191 17 9408 9661 2193
+ 9654 9657
= 9663 1
* 127 252
* 1 9665
* 5 9665
+ 253 112
+ 9667 9668
+ 5 9669
+ 3891 9670
+ 9666 9671
+ 1 9672
= 1 9645
= 9645 1
+ 9667 253
+ 5 9676
+ 3891 9677
+ 9666 9678
+ 1 9679
+ 9680 112
* 252 395
* 5 9682
* 17 9682
+ 9684 5782
+ 17 9685
+ 691 9686
+ 9683 9687
+ 5 9688
+ 9689 127
= 9690 1
+ 9679 112
+ 1 9692
+ 9688 127
+ 5 9694
= 9695 8
= 9694 1
+ 9678 112
+ 9666 9698
+ 9687 127
+ 9683 9700
+ 9683 1
= 9701 9702
= 9700 1
+ 9677 112
+ 3891 9705
+ 9686 127
+ 691 9707
= 9708 3867
= 9707 1
+ 9676 112
+ 5 9711
+ 9685 127
+ 17 9713
= 9714 25
+ 9685 1
+ 5782 1
+ 9684 9717
= 9716 9718
* 395 309
* 112 9720
+ 9721 5
+ 9722 1
+ 9721 8
= 9723 9724
all 9725
spec 23 9667 1800
spec 9726 253 9727
spec 9719 112 9728
refl 9712
law 9730
subst 9715 9711 9669 9729 9731
+ 9686 1
+ 17 9716
= 9733 9734
+ 112 8
= 159 9736
all 9737
spec 23 5 1800
spec 9738 9676 9739
spec 9735 112 9740
subst 9710 9712 9670 9732 9741
refl 9706
law 9743
subst 9709 9705 9670 9742 9744
+ 9687 1
+ 691 9733
= 9746 9747
+ 3872 5
+ 9749 1
+ 3872 8
= 9750 9751
all 9752
spec 23 3891 1800
spec 9753 9677 9754
spec 9748 112 9755
subst 9704 9706 9671 9745 9756
refl 9699
law 9758
subst 9703 9698 9671 9757 9759
+ 9688 1
+ 9683 9746
= 9761 9762
* 17 9720
+ 9764 5
+ 9765 1
+ 9764 8
= 9766 9767
all 9768
spec 23 9666 1800
spec 9769 9678 9770
spec 9763 112 9771
subst 9697 9699 9672 9760 9772
refl 9693
law 9774
subst 9696 9692 9672 9773 9775
+ 9689 1
+ 5 9761
= 9777 9778
spec 23 1 1800
spec 22 9679 9780
spec 9779 112 9781
subst 9691 9693 9673 9776 9782
+ 1 127
= 9645 9784
= 9644 1
+ 9665 252
+ 51 9787
* 13 9788
+ 5 17
+ 9682 395
+ 51 9791
* 9790 9792
= 9793 1
+ 9666 3891
+ 1 9795
+ 9796 9677
+ 9683 691
+ 5 9798
+ 9799 9686
= 9800 1
+ 9795 9677
+ 1 9802
+ 9798 9686
+ 5 9804
= 9805 8
+ 9798 1
+ 9683 3867
= 9807 9808
spec 9769 3891 9770
spec 9809 9677 9810
refl 9803
law 9812
subst 9806 9802 9679 9811 9813
+ 9799 1
+ 5 9807
= 9815 9816
spec 22 9795 9780
spec 9817 9677 9818
subst 9801 9803 9680 9814 9819
* 1 9788
* 5 9788
+ 9821 9822
* 5 9792
* 17 9792
+ 9824 9825
= 9826 1
+ 9796 9822
+ 9799 9825
= 9829 9815
= 9825 1
* 5 51
* 5 9787
+ 9832 9833
* 17 51
* 17 9791
+ 9835 9836
= 9837 1
+ 5 9833
+ 17 9836
= 9840 25
+ 9682 1
* 17 9842
+ 9684 70
= 9843 9844
* 112 8
+ 148 882
= 9846 9847
all 9848
spec 74 5 1800
spec 9849 9665 9850
spec 9845 252 9851
refl 9839
law 9853
subst 9841 9833 9676 9852 9854
+ 1 9836
= 9837 9856
refl 9834
law 9858
subst 9857 9832 5 4935 9859
subst 9838 9839 9677 9855 9860
* 17 304
+ 9835 70
= 9862 9863
spec 9849 51 9850
spec 9864 9787 9865
subst 9831 9834 9677 9861 9866
refl 9828
law 9868
subst 9830 9822 9677 9867 9869
+ 1 9825
= 9826 9871
= 9824 1
* 1 9787
+ 52 9874
* 5 9791
+ 9832 9876
= 9877 1
+ 1 9874
+ 5 9876
= 9880 8
* 5 9842
+ 9683 59
= 9882 9883
spec 74 1 1800
spec 73 9665 9885
spec 9884 252 9886
refl 9879
law 9888
subst 9881 9874 9795 9887 9889
+ 1 9876
= 9877 9891
spec 53 1 1800
refl 9875
law 9894
subst 9892 52 1 9893 9895
subst 9878 9879 9796 9890 9896
* 5 304
+ 9832 59
= 9898 9899
spec 73 51 9885
spec 9900 9787 9901
subst 9873 9875 9796 9897 9902
refl 9823
law 9904
subst 9872 9821 9796 9903 9905
subst 9827 9828 9797 9870 9906
* 9790 1
+ 59 70
= 9908 9909
spec 80 1 1800
spec 79 5 9911
spec 9910 9788 9912
subst 9794 9823 9797 9907 9913
subst 9794 9797 9680 9820 9914
* 13 8596
* 9790 8627
= 9917 9908
= 8627 1
+ 9787 51
+ 9791 51
= 9921 1
+ 51 252
+ 9665 9923
+ 9682 304
+ 51 9842
= 9925 9926
+ 9720 8
+ 9720 1
+ 5 9929
= 9928 9930
all 9931
spec 34 9665 1800
spec 9932 51 9933
spec 9927 252 9934
+ 9665 5296
+ 395 51
+ 9682 9937
= 9938 9842
+ 1 395
= 2369 9940
spec 15 252 1800
spec 9941 51 9942
refl 9936
law 9944
subst 9939 5296 9923 9943 9945
+ 9791 1
+ 9682 2369
= 9947 9948
+ 9720 5
+ 9950 1
= 9951 9928
all 9952
spec 23 9665 1800
spec 9953 252 9954
spec 9949 51 9955
subst 9922 9936 9924 9946 9956
subst 9922 9924 9788 9935 9957
s 9787
= 1 9921
+ 9787 0
s 9961
+ 9791 0
s 9963
= 9964 193
add0 9787
law 9966
refl 9962
law 9968
subst 9965 9961 9787 9967 9969
addS 9787 0
law 9971
subst 9922 9962 9959 9970 9972
refl 9920
law 9974
subst 9960 9920 9959 9973 9975
= 8627 193
= 8626 1
* 5282 252
* 9923 395
= 9980 1
+ 252 9665
spec 9941 9665 9942
+ 9315 9665
* 51 395
+ 9985 9682
+ 1 9682
= 9986 9987
spec 56 252 1800
refl 9984
law 9990
subst 9988 9315 252 9989 9991
* 9923 1
+ 55 4354
= 9993 9994
+ 51 5
* 9996 1
+ 55 59
= 9997 9998
all 9999
spec 80 51 1800
spec 10000 127 10001
spec 9995 252 10002
subst 9981 9984 9982 9992 10003
subst 9981 9982 9787 9983 10004
= 8626 5021
= 531 1
= 1 5296
= 5296 1
+ 127 0
s 10010
= 4860 193
add0 127
law 10013
refl 10011
law 10015
subst 10012 10010 127 10014 10016
addS 127 0
law 10018
subst 10009 10011 420 10017 10019
refl 5294
law 10021
subst 10008 5294 420 10020 10022
subst 10007 5294 5282 5299 10023
refl 8595
law 10025
subst 10006 420 5282 10024 10026
subst 9978 9979 9787 10005 10027
refl 8596
law 10029
subst 9977 8595 9787 10028 10030
subst 9919 9959 9920 9976 10031
subst 9919 9920 9788 9958 10032
refl 9916
law 10034
subst 9918 8596 9788 10033 10035
= 9644 8632
spec 9166 1 9167
refl 9640
law 10039
subst 10037 8 13 10038 10040
subst 9786 9916 9789 10036 10041
subst 9786 9789 9680 9915 10042
refl 9641
law 10044
subst 9785 9640 9680 10043 10045
subst 9675 9681 9673 9783 10046
subst 9674 9641 9673 10047 10045
+ 9670 9796
+ 5782 127
+ 9684 10050
+ 17 10051
+ 10052 9799
= 10053 1
+ 3891 9669
+ 9666 10055
+ 1 10056
+ 5 10057
+ 691 10051
+ 9683 10059
+ 5 10060
+ 17 10061
= 10062 1
+ 5 10056
+ 1 10064
+ 17 10060
+ 5 10066
= 10067 8
= 10066 1
+ 5 10055
+ 9666 10070
+ 17 10059
+ 9683 10072
= 10073 9702
+ 17 3867
+ 691 25
= 10075 10076
+ 5 113
= 9736 10078
all 10079
spec 34 5 1800
spec 10080 3891 10081
spec 10077 9669 10082
refl 10071
law 10084
subst 10074 10070 9671 10083 10085
+ 17 9702
+ 9683 25
= 10087 10088
spec 10080 9666 10081
spec 10089 10055 10090
subst 10069 10071 9672 10086 10091
refl 10065
law 10093
subst 10068 10064 9672 10092 10094
spec 10080 1 10081
spec 32 10056 10096
subst 10063 10065 9673 10095 10097
+ 9669 9796
+ 5 10099
+ 10051 9799
+ 17 10101
= 10102 25
= 10101 1
+ 3891 9668
+ 9666 10105
+ 1 10106
+ 9667 10107
+ 691 10050
+ 9683 10109
+ 5 10110
+ 9684 10111
= 10112 1
+ 9667 10106
+ 1 10114
+ 9684 10110
+ 5 10116
= 10117 8
= 10116 1
+ 9667 10105
+ 9666 10120
+ 9684 10109
+ 9683 10122
= 10123 9702
+ 9684 3867
+ 9684 1
+ 691 10126
= 10125 10127
+ 9721 1
+ 5 10129
= 9724 10130
all 10131
spec 34 9667 1800
spec 10132 3891 10133
spec 10128 9668 10134
refl 10121
law 10136
subst 10124 10120 10055 10135 10137
+ 9684 9702
+ 9683 10126
= 10139 10140
spec 10132 9666 10133
spec 10141 10105 10142
subst 10119 10121 10056 10138 10143
refl 10115
law 10145
subst 10118 10114 10056 10144 10146
+ 9684 8
+ 5 10126
= 10148 10149
spec 10132 1 10133
spec 10150 10106 10151
subst 10113 10115 10057 10147 10152
+ 9668 9796
+ 9667 10154
+ 10050 9799
+ 9684 10156
= 10157 10126
= 10156 1
+ 3891 112
+ 9666 10160
+ 1 10161
+ 253 10162
+ 691 127
+ 9683 10164
+ 5 10165
+ 5782 10166
= 10167 1
+ 253 10161
+ 1 10169
+ 5782 10165
+ 5 10171
= 10172 8
= 10171 1
+ 253 10160
+ 9666 10175
+ 5782 10164
+ 9683 10177
= 10178 9702
+ 5782 3867
+ 691 9717
= 10180 10181
+ 5931 8
+ 5931 1
+ 5 10184
= 10183 10185
all 10186
spec 34 253 1800
spec 10187 3891 10188
spec 10182 112 10189
refl 10176
law 10191
subst 10179 10175 10105 10190 10192
+ 5782 9702
+ 9683 9717
= 10194 10195
spec 10187 9666 10188
spec 10196 10160 10197
subst 10174 10176 10106 10193 10198
refl 10170
law 10200
subst 10173 10169 10106 10199 10201
+ 5782 8
+ 5 9717
= 10203 10204
spec 10187 1 10188
spec 10205 10161 10206
subst 10168 10170 10107 10202 10207
+ 112 9796
+ 253 10209
+ 127 9799
+ 5782 10211
= 10212 9717
= 10211 1
+ 112 9795
+ 1 10215
+ 127 9798
+ 5 10217
= 10218 8
= 10217 1
+ 112 3891
+ 9666 10221
+ 127 691
+ 9683 10223
= 10224 9702
= 128 9784
spec 15 112 1800
spec 10226 3891 10227
refl 10222
law 10229
subst 10225 10221 10160 10228 10230
+ 127 9702
+ 9683 128
= 10232 10233
+ 252 8
+ 5 1501
= 10235 10236
all 10237
spec 34 112 1800
spec 10238 9666 10239
spec 10234 3891 10240
subst 10220 10222 10161 10231 10241
refl 10216
law 10243
subst 10219 10215 10161 10242 10244
spec 10238 1 10239
spec 5289 9795 10246
subst 10214 10216 10162 10245 10247
refl 10210
law 10249
subst 10213 10209 10162 10248 10250
+ 10050 1
+ 5782 128
= 10252 10253
+ 5931 5
+ 10255 1
= 10256 10183
all 10257
spec 23 253 1800
spec 10258 112 10259
spec 10254 9796 10260
subst 10159 10210 10163 10251 10261
subst 10159 10163 10107 10208 10262
refl 10155
law 10264
subst 10158 10154 10107 10263 10265
+ 10051 1
+ 9684 10252
= 10267 10268
spec 9726 9668 9727
spec 10269 9796 10270
subst 10104 10155 10108 10266 10271
subst 10104 10108 10057 10153 10272
refl 10100
law 10274
subst 10103 10099 10057 10273 10275
+ 10052 1
+ 17 10267
= 10277 10278
spec 9738 9669 9739
spec 10279 9796 10280
subst 10054 10100 10058 10276 10281
subst 10054 10058 9673 10098 10282
+ 9670 9408
+ 10052 9657
= 10285 10277
= 9657 1
* 9788 1
* 9792 5
= 10289 1
* 9787 1
+ 55 10291
* 9791 5
+ 218 10293
= 10294 1
+ 1 10291
+ 5 10293
= 10297 8
= 10293 1
* 9665 1
+ 10300 4354
* 9682 5
* 395 5
+ 10302 10303
= 10304 1
+ 9666 4354
+ 9683 10303
= 10307 9702
* 395 1
= 10309 5021
spec 66 252 1800
spec 10310 1 10311
refl 10306
law 10313
subst 10308 4354 3891 10312 10314
+ 1 10303
= 10304 10316
= 10302 1
* 127 3891
* 252 691
= 10320 1
* 5158 252
* 253 1
* 5 4354
= 10323 10324
spec 85 127 5154
spec 10325 252 10326
* 4349 252
* 5169 395
= 10329 5021
= 4354 3891
spec 66 127 1800
spec 10331 1 10332
refl 10328
law 10334
subst 10330 4349 5158 10333 10335
= 1 10329
* 10303 1
* 395 59
= 10338 10339
all 10340
spec 86 127 1800
spec 10341 1 10342
spec 5172 252 10343
subst 10337 10328 10319 10344 10335
subst 10321 10328 10322 10336 10345
subst 10321 10322 9666 10327 10346
* 127 4354
* 252 10303
= 10349 4354
refl 10348
law 10351
subst 10350 4354 3891 10312 10352
* 9682 1
* 252 10309
= 10354 10355
spec 10341 252 10342
spec 10356 1 10357
subst 10318 10348 10319 10353 10358
subst 10318 10319 9666 10347 10359
refl 10301
law 10361
subst 10317 10300 9666 10360 10362
subst 10305 10306 9795 10315 10363
* 9791 1
+ 10354 10309
= 10365 10366
* 9950 1
* 9720 1
+ 10369 59
= 10368 10370
all 10371
spec 80 9665 1800
spec 10372 252 10373
spec 10367 1 10374
subst 10299 10301 9795 10364 10375
refl 10296
law 10377
subst 10298 10291 9795 10376 10378
+ 1 10293
= 10294 10380
spec 56 1 1800
refl 10292
law 10383
subst 10381 55 1 10382 10384
subst 10295 10296 9796 10379 10385
* 9792 1
+ 55 10365
= 10387 10388
spec 10000 9787 10001
spec 10389 1 10390
subst 10290 10292 9796 10386 10391
= 9657 64
subst 10393 8596 9788 10033 9660
subst 10287 10288 9796 10392 10394
refl 10284
law 10396
subst 10286 9408 9796 10395 10397
+ 1 9657
= 9663 10399
= 9654 1
= 9654 9784
= 9653 1
= 9653 70
refl 9647
law 10405
subst 10404 8596 9788 10033 10406
subst 10403 9822 9677 9867 10407
refl 9648
law 10409
subst 10402 9647 9677 10408 10410
subst 10401 9705 9670 9742 10411
+ 9648 9408
refl 10413
law 10414
subst 10400 9648 9670 10412 10415
subst 9664 10284 10049 10398 10416
subst 9664 10049 9673 10283 10417
subst 9664 9673 9641 10048 10418
subst 9656 9408 17 9662 10419
subst 9646 9648 395 9652 10420
mp 9642 9643 10421
intro 10422
mp 9639 1800 10423
intro 10424
gen 10425
mp 9633 1800 10426
intro 10427
dne 10428
mp 9630 1800 10429
intro 10430
gen 10431
mp 667 9625 10432
intro 10433
dne 10434
mp 1041 9619 10435
intro 10436
intro 10437
intro 10438
gen 10439
gen 10440
gen 10441
gen 10442
gen 10443
mp 1051 9612 10444
intro 10445
+ 4856 17
* 422 10447
+ 112 10448
= 10449 1
* 1 355
* 17 112
* 1 10452
* 112 112
* 17 10454
* 1 10455
+ 17 10452
+ 5 10457
+ 10456 10458
+ 10453 10459
+ 10451 10460
+ 64 10461
* 5 10447
+ 10463 112
* 10464 420
+ 10465 17
= 1 10466
= 10466 1
+ 10456 10457
+ 10453 10469
+ 10451 10470
+ 64 10471
+ 10472 5
* 5 6928
* 112 127
* 5 10475
* 127 127
* 112 10477
* 5 10478
+ 112 10475
+ 10479 10480
+ 10476 10481
+ 10474 10482
+ 1307 10483
+ 10484 17
= 10485 1
+ 10471 5
+ 64 10487
+ 10483 17
+ 1307 10489
+ 1307 1
= 10490 10491
= 10489 1
+ 10470 5
+ 10451 10494
+ 10482 17
+ 10474 10496
+ 10474 1
= 10497 10498
= 10496 1
+ 10469 5
+ 10453 10501
+ 10481 17
+ 10476 10503
+ 10476 1
= 10504 10505
= 10503 1
+ 10457 5
+ 10456 10508
+ 10480 17
+ 10479 10510
+ 10479 1
= 10511 10512
= 10510 1
+ 5 10452
+ 17 10515
+ 112 25
+ 17 113
= 10517 10518
spec 5290 5 5291
spec 10519 10452 10520
+ 10452 5
+ 17 10522
+ 10475 17
+ 112 10524
= 10525 113
+ 10475 1
+ 1 10475
= 10527 10528
spec 15 10452 1800
spec 10529 5 10530
refl 10523
law 10532
subst 10526 10522 10515 10531 10533
+ 10480 1
+ 112 10527
= 10535 10536
spec 5309 10452 5310
spec 10537 5 10538
subst 10514 10523 10516 10534 10539
subst 10514 10516 10458 10521 10540
refl 10509
law 10542
subst 10513 10508 10458 10541 10543
+ 10481 1
+ 10479 10535
= 10545 10546
* 252 252
* 127 10548
* 17 10549
+ 10550 5
+ 10551 1
+ 10550 8
= 10552 10553
all 10554
spec 23 10456 1800
spec 10555 10457 10556
spec 10547 5 10557
subst 10507 10509 10459 10544 10558
refl 10502
law 10560
subst 10506 10501 10459 10559 10561
+ 10482 1
+ 10476 10545
= 10563 10564
* 17 9665
+ 10566 5
+ 10567 1
+ 10566 8
= 10568 10569
all 10570
spec 23 10453 1800
spec 10571 10469 10572
spec 10565 5 10573
subst 10500 10502 10460 10562 10574
refl 10495
law 10576
subst 10499 10494 10460 10575 10577
+ 10483 1
+ 10474 10563
= 10579 10580
* 17 1219
+ 10582 5
+ 10583 1
+ 10582 8
= 10584 10585
all 10586
spec 23 10451 1800
spec 10587 10470 10588
spec 10581 5 10589
subst 10493 10495 10461 10578 10590
refl 10488
law 10592
subst 10492 10487 10461 10591 10593
+ 10484 1
+ 1307 10579
= 10595 10596
+ 10522 1
+ 10452 8
= 10598 10599
all 10600
spec 23 64 1800
spec 10601 10471 10602
spec 10597 5 10603
subst 10486 10488 10462 10594 10604
= 10466 42
= 10465 1
+ 10453 17
+ 64 10608
* 10609 5226
+ 10476 112
+ 1307 10611
* 10612 5282
= 10613 1
+ 64 10451
+ 10615 10470
+ 1307 10474
+ 10617 1
+ 1307 10498
= 10618 10619
spec 10601 10451 10602
spec 10620 10470 10621
* 64 5226
* 10608 5226
+ 10623 10624
* 1307 5282
* 10611 5282
+ 10626 10627
= 10628 1
+ 10615 10624
+ 10617 10627
= 10631 10618
= 10627 1
+ 10453 10456
+ 10634 10457
+ 10476 10479
+ 10636 1
+ 10476 10512
= 10637 10638
spec 10571 10456 10572
spec 10639 10457 10640
* 10453 5226
* 17 5226
+ 10642 10643
* 10476 5282
* 112 5282
+ 10645 10646
= 10647 1
+ 10634 10643
+ 10636 10646
= 10650 10637
= 10646 1
+ 9835 10452
* 112 51
+ 10654 10475
= 10655 10528
spec 53 17 1800
refl 10653
law 10658
subst 10656 9835 17 10657 10659
* 112 304
+ 10654 882
= 10661 10662
* 127 8
+ 4424 4349
= 10664 10665
all 10666
spec 74 17 1800
spec 10667 51 10668
spec 10663 112 10669
subst 10652 10653 10457 10660 10670
refl 10649
law 10672
subst 10651 10643 10457 10671 10673
+ 1 10646
= 10647 10675
= 10645 1
* 10453 51
* 10453 112
+ 10678 10679
* 10476 51
* 10476 127
+ 10681 10682
= 10683 1
+ 10453 10679
+ 10476 10682
= 10686 10505
= 10682 1
* 10452 112
* 1 10689
* 10475 127
* 5 10691
= 10692 59
* 10475 1
* 112 4349
= 10694 10695
all 5168
spec 86 17 1800
spec 10697 112 10698
spec 10696 112 10699
refl 10690
law 10701
subst 10693 10689 10455 10700 10702
* 10476 1
* 5 10694
= 10704 10705
spec 85 10452 5154
spec 10706 112 10707
subst 10688 10690 10456 10703 10708
refl 10685
law 10710
subst 10687 10679 10456 10709 10711
+ 1 10682
= 10683 10713
spec 53 10453 1800
refl 10680
law 10716
subst 10714 10678 10453 10715 10717
subst 10684 10685 10634 10712 10718
* 10476 304
+ 10681 10704
= 10720 10721
* 10566 8
* 10566 5
* 10566 1
+ 10724 10725
= 10723 10726
all 10727
spec 74 10453 1800
spec 10728 51 10729
spec 10722 112 10730
subst 10677 10680 10634 10719 10731
refl 10644
law 10733
subst 10676 10642 10634 10732 10734
subst 10648 10649 10635 10674 10735
* 10611 1
+ 10704 882
= 10737 10738
* 10567 1
+ 10725 59
= 10740 10741
all 10742
spec 80 10453 1800
spec 10743 17 10744
spec 10739 5226 10745
subst 10633 10644 10635 10736 10746
subst 10633 10635 10470 10641 10747
refl 10630
law 10749
subst 10632 10624 10470 10748 10750
+ 1 10627
= 10628 10752
= 10626 1
* 64 51
* 64 112
+ 10755 10756
* 1307 51
* 1307 127
+ 10758 10759
= 10760 1
+ 64 10756
+ 1307 10759
= 10763 10491
* 1307 1
* 5 70
= 10765 10766
spec 85 5 5154
spec 10767 112 10768
refl 10762
law 10770
subst 10764 10756 10451 10769 10771
+ 1 10759
= 10760 10773
spec 53 64 1800
refl 10757
law 10776
subst 10774 10755 64 10775 10777
subst 10761 10762 10615 10772 10778
* 1307 304
+ 10758 10765
= 10780 10781
* 10452 8
* 10452 5
* 10452 1
+ 10784 10785
= 10783 10786
all 10787
spec 74 64 1800
spec 10788 51 10789
spec 10782 112 10790
subst 10754 10757 10615 10779 10791
refl 10625
law 10793
subst 10753 10623 10615 10792 10794
subst 10629 10630 10616 10751 10795
* 10612 1
+ 10765 10737
= 10797 10798
* 10522 1
+ 10785 59
= 10800 10801
all 10802
spec 80 64 1800
spec 10803 10608 10804
spec 10799 5226 10805
subst 10614 10625 10616 10796 10806
subst 10614 10616 10472 10622 10807
* 10609 329
* 10612 420
= 10810 10797
= 420 1
spec 10226 51 10227
= 1 5294
= 5294 1
= 10011 193
add0 112
law 10817
refl 5261
law 10819
subst 10816 4968 112 10818 10820
addS 112 0
law 10822
subst 10815 5261 329 10821 10823
refl 5257
law 10825
subst 10814 5257 329 10824 10826
subst 10812 5257 5226 10813 10827
refl 10809
law 10829
subst 10811 329 5226 10828 10830
* 1 420
= 10465 10832
= 10464 1
+ 64 10453
+ 10835 17
+ 1307 10476
+ 10837 1
+ 1307 10505
= 10838 10839
spec 10601 10453 10602
spec 10840 17 10841
= 10464 5253
= 10463 1
* 1 10515
* 5 25
+ 1307 59
= 10846 10847
spec 73 5 9885
spec 10848 10452 10849
= 10463 59
= 10447 1
= 10447 42
spec 5159 17 5160
refl 1020
law 10855
subst 10853 934 10452 10854 10856
subst 10852 10522 10515 10531 10857
refl 1023
law 10859
subst 10851 1020 10515 10858 10860
subst 10844 10845 10835 10850 10861
refl 1024
law 10863
subst 10843 1023 10835 10862 10864
subst 10834 10836 10609 10842 10865
refl 1025
law 10867
subst 10833 1024 10609 10866 10868
subst 10607 10809 10610 10831 10869
subst 10607 10610 10472 10808 10870
refl 1026
law 10872
subst 10606 1025 10472 10871 10873
subst 10468 10473 10462 10605 10874
subst 10467 1026 10462 10875 10873
+ 10456 10515
+ 10453 10877
+ 10451 10878
+ 64 10879
+ 17 10880
+ 17 10475
+ 10479 10882
+ 10476 10883
+ 10474 10884
+ 1307 10885
+ 112 10886
= 10887 1
+ 17 10879
+ 64 10889
+ 112 10885
+ 1307 10891
= 10892 10491
= 10891 1
+ 17 10878
+ 10451 10895
+ 112 10884
+ 10474 10897
= 10898 10498
= 10897 1
+ 17 10877
+ 10453 10901
+ 112 10883
+ 10476 10903
= 10904 10505
= 10903 1
+ 10456 10516
+ 112 10882
+ 10479 10908
= 10909 10512
refl 10907
law 10911
subst 10910 10516 10458 10521 10912
+ 112 10512
+ 10479 113
= 10914 10915
spec 5290 10456 5291
spec 10916 10515 10917
subst 10906 10907 10459 10913 10918
refl 10902
law 10920
subst 10905 10901 10459 10919 10921
+ 112 10505
+ 10476 113
= 10923 10924
spec 5290 10453 5291
spec 10925 10877 10926
subst 10900 10902 10460 10922 10927
refl 10896
law 10929
subst 10899 10895 10460 10928 10930
+ 112 10498
+ 10474 113
= 10932 10933
spec 5290 10451 5291
spec 10934 10878 10935
subst 10894 10896 10461 10931 10936
refl 10890
law 10938
subst 10893 10889 10461 10937 10939
+ 112 10491
+ 1307 113
= 10941 10942
spec 5290 64 5291
spec 10943 10879 10944
subst 10888 10890 10462 10940 10945
= 10449 113
= 10448 1
+ 1 798
+ 51 10949
* 10950 10515
+ 5 452
+ 51 10952
* 10953 10882
= 10954 1
+ 10451 10634
+ 64 10956
+ 10515 10957
+ 10474 10636
+ 1307 10959
+ 10882 10960
= 10961 1
+ 10456 10452
+ 10453 10963
+ 10451 10964
+ 64 10965
+ 5 10966
+ 10479 10475
+ 10476 10968
+ 10474 10969
+ 1307 10970
+ 17 10971
= 10972 1
+ 5 10965
+ 64 10974
+ 17 10970
+ 1307 10976
= 10977 10491
= 10976 1
+ 5 10964
+ 10451 10980
+ 17 10969
+ 10474 10982
= 10983 10498
= 10982 1
+ 5 10963
+ 10453 10986
+ 17 10968
+ 10476 10988
= 10989 10505
+ 17 10512
+ 10479 25
= 10991 10992
spec 10080 10456 10081
spec 10993 10452 10994
refl 10987
law 10996
subst 10990 10986 10877 10995 10997
+ 17 10505
+ 10476 25
= 10999 11000
spec 10080 10453 10081
spec 11001 10963 11002
subst 10985 10987 10878 10998 11003
refl 10981
law 11005
subst 10984 10980 10878 11004 11006
+ 17 10498
+ 10474 25
= 11008 11009
spec 10080 10451 10081
spec 11010 10964 11011
subst 10979 10981 10879 11007 11012
refl 10975
law 11014
subst 10978 10974 10879 11013 11015
+ 17 10491
+ 1307 25
= 11017 11018
spec 10080 64 10081
spec 11019 10965 11020
subst 10973 10975 10880 11016 11021
+ 10452 10957
+ 5 11023
+ 10475 10960
+ 17 11025
= 11026 25
= 11025 1
+ 10452 10956
+ 64 11029
+ 10475 10959
+ 1307 11031
= 11032 10491
= 11031 1
+ 10452 10634
+ 10451 11035
+ 10475 10636
+ 10474 11037
= 11038 10498
= 11037 1
+ 10452 10456
+ 10453 11041
+ 10475 10479
+ 10476 11043
= 11044 10505
spec 10529 10456 10530
refl 11042
law 11047
subst 11045 11041 10963 11046 11048
+ 10475 10505
+ 10476 10527
= 11050 11051
+ 9665 8
+ 9665 1
+ 5 11054
= 11053 11055
all 11056
spec 34 10452 1800
spec 11057 10453 11058
spec 11052 10456 11059
subst 11040 11042 10964 11049 11060
refl 11036
law 11062
subst 11039 11035 10964 11061 11063
+ 10475 10498
+ 10474 10527
= 11065 11066
spec 11057 10451 11058
spec 11067 10634 11068
subst 11034 11036 10965 11064 11069
refl 11030
law 11071
subst 11033 11029 10965 11070 11072
+ 10475 10491
+ 1307 10527
= 11074 11075
spec 11057 64 11058
spec 11076 10956 11077
subst 11028 11030 10966 11073 11078
refl 11024
law 11080
subst 11027 11023 10966 11079 11081
+ 10882 1
+ 17 10527
= 11083 11084
spec 9738 10452 9739
spec 11085 10957 11086
subst 10962 11024 10967 11082 11087
subst 10962 10967 10880 11022 11088
* 51 10515
* 10949 10515
+ 11090 11091
* 51 10882
* 10952 10882
+ 11093 11094
= 11095 1
+ 10515 11091
+ 10882 11094
= 11098 11083
= 11094 1
+ 10451 10456
+ 10835 11101
+ 10474 10479
+ 10837 11103
= 11104 1
+ 10453 11101
+ 64 11106
+ 10476 11103
+ 1307 11108
= 11109 10491
+ 10476 10498
+ 10474 10505
= 11111 11112
+ 10566 1
+ 5 11114
= 10569 11115
all 11116
spec 34 10453 1800
spec 11117 10451 11118
spec 11113 10456 11119
refl 11107
law 11121
subst 11110 11106 10956 11120 11122
spec 10840 11101 10841
subst 11105 11107 10957 11123 11124
* 798 10515
+ 10845 11126
* 5 10882
* 452 10882
+ 11128 11129
= 11130 1
+ 10835 11126
+ 10837 11129
= 11133 10838
= 11129 1
* 798 5
* 798 10452
+ 11136 11137
* 452 17
* 452 10475
+ 11139 11140
= 11141 1
+ 10451 11137
+ 10474 11140
= 11144 10498
= 11140 1
* 112 10452
* 1 11147
* 127 10475
* 5 11149
= 11150 59
= 11149 1
* 934 112
* 4856 127
= 11154 5158
refl 11153
law 11156
subst 11155 934 10452 10854 11157
= 1 11154
* 4856 1
* 127 882
= 11160 11161
spec 5173 17 5174
spec 11162 112 11163
subst 11159 11153 11147 11164 11157
subst 11152 11153 10689 11158 11165
subst 11152 10689 10455 10700 11166
refl 11148
law 11168
subst 11151 11147 10455 11167 11169
spec 5153 10452 5155
subst 11146 11148 10456 11170 11171
refl 11143
law 11173
subst 11145 11137 10456 11172 11174
+ 1 11140
= 11141 11176
= 11139 1
* 1 148
* 5 146
= 11180 59
spec 5159 5 5160
refl 11179
law 11183
subst 11181 148 355 11182 11184
spec 5153 5 5155
subst 11178 11179 10451 11185 11186
refl 11138
law 11188
subst 11177 11136 10451 11187 11189
subst 11142 11143 11101 11175 11190
* 452 25
+ 11139 5151
= 11192 11193
* 6503 8
* 6503 5
* 6503 1
+ 11196 11197
= 11195 11198
all 11199
spec 74 798 1800
spec 11200 5 11201
spec 11194 10452 11202
subst 11135 11138 11101 11191 11203
refl 11132
law 11205
subst 11134 11126 11101 11204 11206
+ 1 11129
= 11130 11208
refl 11127
law 11210
subst 11209 10845 10835 10850 11211
subst 11131 11132 11102 11207 11212
* 10952 1
+ 59 5151
= 11214 11215
spec 79 798 9911
spec 11216 10515 11217
subst 11100 11127 11102 11213 11218
subst 11100 11102 10957 11125 11219
refl 11097
law 11221
subst 11099 11091 10957 11220 11222
+ 1 11094
= 11095 11224
= 11093 1
* 51 10452
+ 218 11227
* 51 10475
+ 7093 11229
= 11230 1
+ 5 11227
+ 17 11229
= 11233 25
spec 56 10452 1800
refl 11232
law 11236
subst 11234 11227 10452 11235 11237
+ 1 11229
= 11230 11239
spec 56 5 1800
refl 11228
law 11242
subst 11240 218 5 11241 11243
subst 11231 11232 10515 11238 11244
* 51 25
+ 7093 55
= 11246 11247
* 51 8
+ 218 55
= 11249 11250
all 11251
spec 74 51 1800
spec 11252 5 11253
spec 11248 10452 11254
subst 11226 11228 10515 11245 11255
refl 11092
law 11257
subst 11225 11090 10515 11256 11258
subst 11096 11097 10958 11223 11259
* 10953 1
+ 55 11214
= 11261 11262
spec 10000 10949 10001
spec 11263 10515 11264
subst 10955 11092 10958 11260 11265
subst 10955 10958 10880 11089 11266
* 10950 1020
* 10953 10447
= 11269 11261
refl 11268
law 11271
subst 11270 1020 10515 10858 11272
* 1 10447
= 10448 11274
= 422 1
+ 10949 51
+ 10952 51
= 11278 1
+ 51 798
+ 1 11280
+ 5 304
+ 51 8
= 11282 11283
spec 34 1 1800
spec 33 51 11285
spec 11284 798 11286
+ 798 51
+ 1 11288
+ 452 51
+ 5 11290
= 11291 8
+ 1 452
= 6498 11293
spec 15 798 1800
spec 11294 51 11295
refl 11289
law 11297
subst 11292 11288 11280 11296 11298
+ 10952 1
+ 5 6498
= 11300 11301
spec 22 798 9780
spec 11302 51 11303
subst 11279 11289 11281 11299 11304
subst 11279 11281 10950 11287 11305
s 10949
= 1 11278
+ 10949 0
s 11309
+ 10952 0
s 11311
= 11312 193
add0 10949
law 11314
refl 11310
law 11316
subst 11313 11309 10949 11315 11317
addS 10949 0
law 11319
subst 11279 11310 11307 11318 11320
refl 11277
law 11322
subst 11308 11277 11307 11321 11323
= 422 193
= 421 1
* 5226 1
* 5282 5
= 11328 1
+ 55 882
+ 218 4424
= 11331 1
+ 1 882
+ 5 4424
= 11334 8
refl 11333
law 11336
subst 11335 882 798 5161 11337
+ 1 4424
= 11331 11339
refl 11330
law 11341
subst 11340 55 1 10382 11342
subst 11332 11333 10949 11338 11343
* 5282 1
+ 55 4349
= 11345 11346
spec 10000 112 10001
spec 11347 1 11348
subst 11329 11330 10949 11344 11349
= 421 64
refl 616
law 11352
subst 11351 329 5226 10828 11353
subst 11326 11327 10949 11350 11354
refl 1019
law 11356
subst 11325 616 10949 11355 11357
subst 11276 11307 11277 11324 11358
subst 11276 11277 10950 11306 11359
refl 1021
law 11361
subst 11275 1019 10950 11360 11362
subst 10948 11268 10951 11273 11363
subst 10948 10951 10880 11267 11364
refl 1022
law 11366
subst 10947 1021 10880 11365 11367
subst 10450 10881 10462 10946 11368
subst 10450 10462 1026 10876 11369
gen 11370
gen 11371
gen 11372
gen 11373
mp 1031 10446 11374
intro 11375
imp 1000 9193
all 11377
imp 11378 89
all 11379
imp 11380 89
imp 204 11381
all 11382
spec 11382 1 1800
spec 92 1 1800
mp 92 11384 11385
intro 11386
imp 628 9193
all 11388
imp 11389 89
all 11390
imp 11391 89
imp 292 11392
imp 11382 11393
all 11394
= 7 0
imp 11396 89
all 11397
imp 11398 89
imp 11399 1009
all 11400
imp 11401 89
all 11402
imp 11403 89
imp 97 11404
ind 11382
* 6 112
s 11407
* 11408 1
* 238 0
s 11410
= 11409 11411
imp 11412 89
all 11413
imp 11414 89
imp 11399 11415
all 11416
spec 11402 0 1800
spec 181 1 1800
imp 97 186
imp 236 11420
imp 108 1764
imp 1582 11422
all 11423
spec 125 193 1800
spec 11424 0 11425
spec 11421 1 11426
mp 11399 11427 1800
mp 97 11428 2919
mp 180 11419 11429
intro 11430
dne 11431
intro 11432
gen 11433
mp 11417 11418 11434
intro 11435
intro 11436
mp 11405 11406 11437
spec 9129 5 9130
mp 102 11439 9132
mp 292 11440 1800
mp 204 1800 11441
= 7 420
imp 11443 89
all 11444
imp 11445 89
* 8627 17
s 11447
= 9203 11448
imp 11449 89
all 11450
imp 11451 89
imp 11446 11452
all 11453
imp 11454 89
all 11455
imp 11456 89
* 961 5
= 11458 9409
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
= 113 112
imp 11465 89
all 11466
imp 11467 89
* 1071 5
= 11469 9421
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 6116 11476
imp 9351 11477
imp 8625 11478
imp 1487 11479
imp 1932 8671
imp 308 11481
all 11482
* 1148 5
s 9447
= 11484 11485
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 292 11492
imp 2536 11493
imp 11483 11494
imp 1841 11495
all 11496
= 59 400
imp 11498 89
all 11499
imp 11500 89
imp 562 11501
imp 308 11502
all 11503
* 1180 5
* 7902 1
s 11506
= 11505 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 292 11514
imp 956 11515
imp 11504 11516
imp 2033 11517
all 11518
all 11519
spec 977 112 1800
spec 11520 17 11521
spec 11497 17 11522
spec 11480 5 11523
mp 945 11524 1800
mp 952 11525 1800
spec 92 17 1800
mp 11468 11526 11527
mp 1201 11528 1800
= 7 531
imp 11530 89
all 11531
imp 11532 89
* 9552 17
s 11534
= 9580 11535
imp 11536 89
all 11537
imp 11538 89
imp 11533 11539
all 11540
imp 11541 89
all 11542
imp 11543 89
= 7 748
imp 11545 89
all 11546
imp 11547 89
* 8879 1
* 8910 17
s 11550
= 11549 11551
imp 11552 89
all 11553
imp 11554 89
imp 11548 11555
all 11556
imp 11557 89
all 11558
imp 11559 89
* 127 11535
+ 11561 17
* 9552 11562
s 11563
= 9580 11564
imp 11565 89
all 11566
imp 11567 89
imp 11533 11568
all 11569
* 17 9409
+ 11571 1
spec 11558 11572 1800
* 1180 1
= 11574 5
imp 11575 89
all 11576
imp 11577 89
s 9657
* 9257 11579
* 112 11579
+ 11581 5
* 8627 11582
s 11583
= 1 11564
* 9552 1
s 11586
* 127 11587
+ 11588 1
* 9552 11589
s 11590
* 9554 11587
= 11591 11592
* 8910 1
s 11594
* 5 11595
+ 11596 1
* 8910 11597
s 11598
* 8910 5
s 11600
* 11601 11595
= 11599 11602
all 11603
spec 988 8627 1800
spec 11604 112 11605
spec 11593 5 11606
refl 11584
law 11608
subst 11585 11584 11580 11607 11609
= 1 127
imp 11611 89
* 9554 11535
= 9580 11613
imp 11614 89
all 11615
imp 11616 89
* 8910 252
s 11618
= 11574 11619
imp 11620 89
all 11621
imp 11622 89
* 11619 5
= 11574 11624
imp 11625 89
all 11626
imp 11627 89
imp 11623 11628
= 9504 17
imp 11630 89
all 11631
imp 11632 89
= 9504 69
imp 11634 89
all 11635
imp 11636 89
imp 11633 11637
all 11638
* 193 395
s 11640
spec 893 11641 1800
spec 11639 9257 11642
spec 11629 11579 11643
= 11549 11619
imp 11645 89
all 11646
imp 11647 89
imp 2770 11648
spec 11649 1 1800
spec 210 1 1800
spec 209 127 11651
spec 896 1 1800
spec 895 127 11653
mp 11533 11654 1800
mp 1556 11652 11655
mp 11612 11656 1800
mp 3691 11650 11657
mp 9584 11644 11658
mp 11617 1800 11659
intro 11660
* 8910 112
s 11662
* 11619 11663
= 11549 11664
imp 11665 89
all 11666
imp 11667 89
subst 2317 1 127 1800 2326
* 748 400
s 11670
* 11671 1
= 11672 5
imp 11673 89
all 11674
imp 11675 89
* 11579 9257
= 1 11613
* 9554 1
* 1 9554
= 11679 11680
spec 66 9257 1800
spec 11681 11579 11682
refl 11580
law 11684
subst 11678 11580 11677 11683 11685
* 7872 1
= 11687 11535
imp 11688 89
all 11689
imp 11690 89
= 11672 11663
imp 11692 89
all 11693
imp 11694 89
* 11663 5
= 11672 11696
imp 11697 89
all 11698
imp 11699 89
imp 11695 11700
* 1846 511
s 11702
* 11703 1
= 11704 17
imp 11705 89
all 11706
imp 11707 89
= 11704 69
imp 11709 89
all 11710
imp 11711 89
imp 11708 11712
all 11713
spec 893 7843 1800
spec 11714 11579 11715
spec 11701 9257 11716
* 7843 17
= 11718 11579
spec 11689 17 1800
mp 11719 11720 1800
intro 11721
mp 11691 11717 11722
subst 11676 11677 11580 11686 11723
subst 11668 127 1 11669 11724
mp 11617 1800 11725
intro 11726
mp 11612 11661 11727
intro 11728
dne 11729
subst 11578 11580 11584 11610 11730
intro 11731
gen 11732
mp 11570 11573 11733
intro 11734
mp 11560 1800 11735
intro 11736
gen 11737
mp 11461 1800 11738
intro 11739
dne 11740
mp 11544 1800 11741
intro 11742
gen 11743
mp 11464 11529 11744
intro 11745
dne 11746
mp 11457 1800 11747
intro 11748
gen 11749
mp 11380 11442 11750
intro 11751
dne 11752
intro 11753
intro 11754
gen 11755
mp 11395 11438 11756
mp 11383 11387 11757
intro 11758
intro 11759
gen 11760
gen 11761
mp 1018 11376 11762
intro 11763
s 148
* 17 11765
+ 11766 5
* 112 11767
s 11768
= 11769 1
* 17 17
* 5 11771
* 1 11772
+ 5901 1307
+ 11773 11774
+ 51 11775
s 934
* 11777 11765
= 1 11778
= 11778 1
+ 51 1307
+ 51 5901
* 11781 11782
+ 51 10452
+ 51 355
* 11784 11785
= 11786 1
+ 11773 1307
+ 11782 11788
* 5 10455
+ 11790 10452
+ 11785 11791
= 11792 1
+ 5901 11788
+ 51 11794
+ 355 11791
+ 51 11796
= 11797 304
+ 11790 1
+ 355 11799
+ 355 1
+ 11790 11801
= 11800 11802
+ 6928 8
+ 6928 1
+ 5 11805
= 11804 11806
all 11807
spec 34 5901 1800
spec 11808 11773 11809
spec 11803 1307 11810
refl 11795
law 11812
subst 11798 11794 11775 11811 11813
+ 11785 1
+ 51 11801
= 11815 11816
+ 9996 1
= 11818 11283
all 11819
spec 23 51 1800
spec 11820 5901 11821
spec 11817 11788 11822
subst 11793 11795 11776 11814 11823
* 51 11782
* 1307 11782
+ 11825 11826
* 51 11785
* 10452 11785
+ 11828 11829
= 11830 1
+ 11782 11826
+ 11785 11829
= 11833 11815
= 11829 1
+ 1307 11773
+ 10452 1
+ 1 10452
= 11837 11838
spec 15 1307 1800
spec 11839 11773 11840
* 1307 5901
+ 10758 11842
* 10452 51
* 10452 355
+ 11844 11845
= 11846 1
+ 1307 11842
+ 10452 11845
= 11849 11837
= 11845 1
* 1 11771
* 5 11852
* 5 10454
* 17 11854
= 11855 1
* 64 11771
spec 10767 11771 10768
* 59 11771
* 69 10454
* 1 10454
= 11860 11861
= 70 5901
spec 66 5 1800
spec 11863 1 11864
refl 11859
law 11866
subst 11862 59 64 11865 11867
= 1 11860
* 148 1
* 112 59
= 11870 11871
all 11872
spec 86 5 1800
spec 11873 1 11874
spec 84 11771 11875
subst 11869 11859 11853 11876 11867
subst 11856 11859 11857 11868 11877
subst 11856 11857 11773 11858 11878
* 17 5901
* 5 11880
* 112 355
* 17 11882
= 11883 70
= 11882 1
* 5901 17
* 355 1
* 5 882
= 11887 11888
spec 85 17 5154
spec 11889 17 11890
* 70 17
* 148 112
= 11893 798
= 882 798
spec 66 17 1800
spec 11895 1 11896
refl 11892
law 11898
subst 11894 70 5901 11897 11899
= 1 11893
spec 10697 1 10698
spec 11872 17 11902
subst 11901 11892 11880 11903 11899
subst 11885 11892 11886 11900 11904
subst 11885 11886 11852 11891 11905
refl 11881
law 11907
subst 11884 11880 11852 11906 11908
* 17 882
= 10785 11910
spec 11873 17 11874
spec 11911 5901 11912
subst 11851 11881 11853 11909 11913
subst 11851 11853 11773 11879 11914
refl 11848
law 11916
subst 11850 11842 11773 11915 11917
+ 1 11845
= 11846 11919
spec 53 1307 1800
refl 11843
law 11922
subst 11920 10758 1307 11921 11923
subst 11847 11848 11836 11918 11924
* 10452 304
+ 11844 10785
= 11926 11927
* 10475 8
* 10475 5
+ 11930 10694
= 11929 11931
all 11932
spec 74 1307 1800
spec 11933 51 11934
spec 11928 5901 11935
subst 11835 11843 11836 11925 11936
subst 11835 11836 11788 11841 11937
refl 11832
law 11939
subst 11834 11826 11788 11938 11940
+ 1 11829
= 11830 11942
= 11828 1
* 51 51
* 51 5901
+ 11945 11946
* 51 355
+ 11945 11948
= 11949 1
+ 51 11946
+ 51 11948
= 11952 304
spec 56 5901 1800
refl 11951
law 11955
subst 11953 11946 5901 11954 11956
+ 1 11948
= 11949 11958
spec 56 51 1800
refl 11947
law 11961
subst 11959 11945 51 11960 11962
subst 11950 11951 11782 11957 11963
* 51 304
+ 11945 55
= 11965 11966
spec 11252 51 11253
spec 11967 5901 11968
subst 11944 11947 11782 11964 11969
refl 11827
law 11971
subst 11943 11825 11782 11970 11972
subst 11831 11832 11789 11941 11973
* 11784 1
+ 55 10785
= 11975 11976
spec 10000 1307 10001
spec 11977 11782 11978
subst 11787 11827 11789 11974 11979
subst 11787 11789 11776 11824 11980
* 11781 979
* 11784 11765
= 11983 11975
= 11765 1
+ 5901 51
+ 1 355
= 11801 11987
spec 15 5901 1800
spec 11988 51 11989
s 5901
+ 355 51
= 1 11992
= 11992 1
+ 5901 0
s 11995
+ 355 0
s 11997
= 11998 193
add0 5901
law 12000
refl 11996
law 12002
subst 11999 11995 5901 12001 12003
addS 5901 0
law 12005
subst 11994 11996 11991 12004 12006
refl 11986
law 12008
subst 11993 11986 11991 12007 12009
= 11765 193
refl 979
law 12012
subst 12011 70 5901 11897 12013
subst 11985 11991 11986 12010 12014
subst 11985 11986 11782 11990 12015
refl 11982
law 12017
subst 11984 979 11782 12016 12018
* 1 11765
= 11778 12020
= 11777 1
+ 1307 51
spec 11839 51 11840
s 1307
+ 10452 51
= 1 12026
= 12026 1
+ 1307 0
s 12029
+ 10452 0
s 12031
= 12032 193
add0 1307
law 12034
refl 12030
law 12036
subst 12033 12029 1307 12035 12037
addS 1307 0
law 12039
subst 12028 12030 12025 12038 12040
refl 12023
law 12042
subst 12027 12023 12025 12041 12043
= 11777 193
spec 11895 5 11896
refl 984
law 12047
subst 12045 69 1307 12046 12048
subst 12022 12025 12023 12044 12049
subst 12022 12023 11781 12024 12050
refl 985
law 12052
subst 12021 984 11781 12051 12053
subst 11780 11982 11783 12019 12054
subst 11780 11783 11776 11981 12055
subst 11779 985 11776 12056 12053
+ 11775 51
+ 355 10452
+ 11790 12059
+ 12060 51
= 12061 1
+ 51 11774
+ 11773 12063
+ 11790 304
+ 51 11799
= 12065 12066
* 17 10478
+ 12068 8
+ 12068 1
+ 5 12070
= 12069 12071
all 12072
spec 34 11773 1800
spec 12073 51 12074
spec 12067 11774 12075
+ 11774 51
+ 11773 12077
+ 12059 51
+ 11790 12079
= 12080 11799
= 12079 1
+ 5901 11781
+ 355 304
= 12084 11816
spec 11808 51 11809
spec 12085 1307 12086
+ 5901 12023
+ 355 12026
= 12089 11801
refl 12088
law 12091
subst 12090 12023 11781 12024 12092
+ 12059 1
+ 355 11837
= 12094 12095
+ 6928 5
+ 12097 1
= 12098 11804
all 12099
spec 23 5901 1800
spec 12100 1307 12101
spec 12096 51 12102
subst 12082 12088 12083 12093 12103
subst 12082 12083 12063 12087 12104
refl 12078
law 12106
subst 12081 12077 12063 12105 12107
+ 12060 1
+ 11790 12094
= 12109 12110
+ 12068 5
+ 12112 1
= 12113 12069
all 12114
spec 23 11773 1800
spec 12115 11774 12116
spec 12111 51 12117
subst 12062 12078 12064 12108 12118
subst 12062 12064 11776 12076 12119
s 11775
= 1 12061
+ 11775 0
s 12123
+ 12060 0
s 12125
= 12126 193
add0 11775
law 12128
refl 12124
law 12130
subst 12127 12123 11775 12129 12131
addS 11775 0
law 12133
subst 12062 12124 12121 12132 12134
refl 12058
law 12136
subst 12122 12058 12121 12135 12137
= 11769 193
= 11768 1
* 1 1307
+ 12141 5
+ 1 12142
* 17 12143
* 5 10452
+ 12145 17
+ 5 12146
* 112 12147
= 12148 1
* 17 12142
+ 70 12150
* 112 12146
+ 148 12152
= 12153 1
+ 5901 12150
+ 355 12152
= 12156 11801
= 12152 1
* 17 12141
+ 12159 69
* 112 12145
+ 12161 934
= 12162 1
+ 11773 69
+ 11790 934
= 12165 11799
refl 12164
law 12167
subst 12166 69 1307 12046 12168
+ 1 934
= 12162 12170
= 12161 1
* 17 1307
* 1 12173
* 5 11147
= 12175 59
= 11147 1
* 1307 17
spec 11911 17 11912
* 69 17
= 11153 798
refl 12180
law 12182
subst 12181 69 1307 12046 12183
= 1 11153
* 934 1
* 112 70
= 12186 12187
spec 10697 5 10698
spec 12188 17 12189
subst 12185 12180 12173 12190 12183
subst 12177 12180 12178 12184 12191
subst 12177 12178 11772 12179 12192
refl 12174
law 12194
subst 12176 12173 11772 12193 12195
* 5901 1307
spec 11889 1307 11890
* 70 1307
* 148 10452
= 12200 10453
refl 12199
law 12202
subst 12201 70 5901 11897 12203
= 1 12200
spec 11872 1307 11902
subst 12205 12199 12159 12206 12203
subst 12172 12199 12197 12204 12207
subst 12172 12197 12174 12198 12208
subst 12172 12174 11773 12196 12209
refl 12160
law 12211
subst 12171 12159 11773 12210 12212
subst 12163 12164 11788 12169 12213
+ 12145 1
* 112 12215
+ 12161 882
= 12216 12217
spec 10667 12141 10668
spec 12218 5 12219
subst 12158 12160 11788 12214 12220
refl 12155
law 12222
subst 12157 12150 11788 12221 12223
+ 1 12152
= 12153 12225
refl 12151
law 12227
subst 12226 70 5901 11897 12228
subst 12154 12155 11794 12224 12229
spec 10667 1 10668
spec 9848 12142 12231
subst 12149 12151 11794 12230 12232
subst 12149 11794 11775 11811 12233
= 11768 882
= 11767 1
+ 12142 1
+ 12146 5
= 12238 1
+ 12141 13
+ 12145 8
+ 5 12215
= 12241 12242
* 17 10475
+ 12244 8
+ 12244 1
+ 5 12246
= 12245 12247
all 12248
spec 34 12141 1800
spec 12249 1 12250
spec 12243 5 12251
+ 12141 8
+ 12145 18
= 12254 12215
refl 12253
law 12256
subst 12255 8 13 10038 12257
+ 12146 1
+ 12145 25
= 12259 12260
+ 12244 5
+ 12262 1
= 12263 12245
all 12264
spec 23 12141 1800
spec 12265 5 12266
spec 12261 1 12267
subst 12239 12253 12240 12258 12268
subst 12239 12240 12143 12252 12269
= 11767 13
= 11766 1
* 5 11782
* 17 11785
= 12274 1
+ 5 12141
spec 9166 12141 9167
* 5 5901
+ 9832 12278
* 17 355
+ 9835 12280
= 12281 1
+ 5 12278
+ 17 12280
= 12284 25
= 12280 1
* 64 17
spec 10767 17 10768
* 59 17
* 69 112
= 12290 798
refl 12289
law 12292
subst 12291 59 64 11865 12293
= 1 12290
spec 84 17 11875
subst 12295 12289 12278 12296 12293
subst 12286 12289 12287 12294 12297
subst 12286 12287 12141 12288 12298
refl 12283
law 12300
subst 12285 12278 12141 12299 12301
+ 1 12280
= 12281 12303
refl 12279
law 12305
subst 12304 9832 5 4935 12306
subst 12282 12283 12276 12302 12307
spec 9864 5901 9865
subst 12275 12279 12276 12308 12309
subst 12275 12276 12142 12277 12310
= 11766 70
refl 980
law 12313
subst 12312 979 11782 12016 12314
subst 12272 12273 12142 12311 12315
refl 981
law 12317
subst 12271 980 12142 12316 12318
subst 12236 12237 12143 12270 12319
refl 982
law 12321
subst 12235 981 12143 12320 12322
subst 12140 12144 11775 12234 12323
refl 983
law 12325
subst 12139 982 11775 12324 12326
subst 11770 12121 12058 12138 12327
subst 11770 12058 11776 12120 12328
subst 11770 11776 985 12057 12329
gen 12330
gen 12331
gen 12332
mp 989 11764 12333
intro 12334
* 7194 5
* 7843 1
s 12337
= 12336 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
= 58 252
imp 12346 89
all 12347
spec 8624 193 1800
spec 483 1 1800
mp 483 12349 12350
imp 1117 186
imp 1912 12352
spec 11424 17 11425
spec 12353 112 12354
+ 193 5
= 12356 17
spec 998 5 1800
+ 6 17
= 12359 1
+ 51 13
+ 168 5
= 1 12362
= 12362 1
+ 5224 5
= 12365 1
+ 51 18
= 12367 304
refl 11283
law 12369
subst 12368 8 13 10038 12370
+ 5224 1
+ 51 25
= 12372 12373
spec 11820 5 11821
spec 12374 1 12375
subst 12366 11283 12361 12371 12376
= 12362 13
= 168 1
+ 5 51
spec 9166 51 9167
= 1 5252
= 5252 1
+ 5 0
s 12384
= 5260 193
add0 5
law 12387
refl 12385
law 12389
subst 12386 12384 5 12388 12390
addS 5 0
law 12392
subst 12383 12385 6 12391 12393
refl 12380
law 12395
subst 12382 12380 6 12394 12396
subst 12379 12380 9996 12381 12397
refl 7
law 12399
subst 12378 6 9996 12398 12400
subst 12364 11818 12361 12377 12401
subst 12363 7 12361 12402 12400
+ 304 5
spec 11820 1 11821
spec 11819 5 12405
= 12359 42
= 6 1
+ 1 51
spec 15 1 1800
spec 14 51 12410
= 1 12380
= 12380 1
+ 1 0
s 12414
= 12385 193
add0 1
law 12417
refl 12415
law 12419
subst 12416 12414 1 12418 12420
addS 1 0
law 12422
subst 12413 12415 193 12421 12423
refl 12409
law 12425
subst 12412 12409 193 12424 12426
subst 12408 12409 304 12411 12427
refl 12356
law 12429
subst 12407 193 304 12428 12430
subst 12360 12404 12361 12406 12431
subst 12360 12361 7 12403 12432
subst 12360 7 17 1800 12433
mp 12357 12358 12434
intro 12435
mp 1000 12355 12436
mp 2228 12437 1800
mp 6116 12351 12438
* 8765 5
s 11687
= 12440 12441
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
* 7194 1
* 7193 7193
* 7193 12450
s 12451
= 12449 12452
imp 12453 89
all 12454
= 304 7193
imp 12456 89
all 12457
imp 12458 89
spec 932 957 1800
= 304 421
imp 12461 89
all 12462
imp 12463 89
imp 308 12464
imp 9355 12465
spec 816 168 1800
spec 12466 252 12467
mp 6363 12468 9386
mp 1841 12469 1800
mp 12459 12460 12470
* 531 400
s 12472
* 12473 5
s 11672
= 12474 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
* 420 17
* 420 8764
* 12483 12484
+ 12485 5
* 8765 12486
= 12487 12441
imp 12488 89
all 12489
imp 12490 89
* 329 7193
* 2816 12492
+ 12493 1
spec 12480 12494 1800
* 7194 12494
* 7843 12493
s 12497
= 12496 12498
spec 12489 12493 1800
= 12487 1
* 7194 12493
+ 12502 12449
* 8765 12485
+ 12504 12440
= 12505 1
+ 12502 12452
* 8764 8764
* 8764 12508
s 12509
+ 12504 12510
= 12511 1
* 1070 12493
s 12513
+ 12502 12514
* 7756 12485
s 12516
+ 12504 12517
= 12518 1
+ 7194 1070
* 12520 12493
s 12521
+ 8765 7756
* 12523 12485
s 12524
* 1 12485
s 12526
= 12525 12527
= 1 7872
= 7872 1
+ 329 168
* 12531 395
s 12532
+ 420 329
* 12534 309
s 12535
= 12536 1
+ 7193 1070
s 12538
= 1 12523
+ 8765 1
+ 8764 1
s 12542
= 12541 12543
spec 11 7193 1800
spec 12544 1070 12545
refl 12520
law 12547
subst 12540 12520 12539 12546 12548
= 12536 193
* 12534 1
+ 600 616
= 12551 12552
+ 531 5
* 12554 1
* 531 1
+ 12556 59
= 12555 12557
all 12558
spec 80 329 1800
spec 12559 168 12560
spec 12553 395 12561
refl 12533
law 12563
subst 12550 12532 12538 12562 12564
subst 12537 12539 12520 12549 12565
s 5044
= 7872 12567
+ 329 17
s 12569
= 1 12534
addS 329 17
law 12572
refl 12531
law 12574
subst 12571 12531 12570 12573 12575
= 531 193
+ 420 112
= 1 12578
refl 12569
law 12580
subst 12579 12569 127 1800 12581
refl 420
law 12583
subst 12577 127 12569 12582 12584
subst 10007 12570 12531 12576 12585
refl 7843
law 12587
subst 12568 420 12531 12586 12588
subst 12530 12533 12520 12566 12589
subst 12529 7843 12520 12590 12588
refl 12522
law 12592
subst 12528 12520 7843 12591 12593
+ 12502 12513
s 12595
+ 12504 12516
s 12597
= 12598 193
= 1 12524
* 12523 1
* 8765 1
* 7756 1
+ 12602 12603
= 12601 12604
+ 12473 5
* 12606 1
* 12473 1
+ 12608 59
= 12607 12609
all 12610
spec 80 7194 1800
spec 12611 1070 12612
spec 12605 12493 12613
refl 12521
law 12615
subst 12600 12521 12595 12614 12616
refl 12596
law 12618
subst 12599 12595 12521 12617 12619
addS 12502 12513
law 12621
subst 12519 12596 12522 12620 12622
subst 12519 12522 12498 12594 12623
+ 12504 193
= 12511 12625
= 1 12516
= 12516 1
* 168 2816
* 395 12492
* 12629 12630
* 309 12484
* 1 12632
= 12633 12509
* 329 12483
= 1 12635
= 12635 1
* 168 5
* 329 12638
* 329 17
* 420 12640
= 12641 600
refl 12639
law 12643
subst 12642 12638 395 1800 12644
+ 12145 355
+ 1307 12646
+ 5 12647
= 1 12641
= 12641 1
+ 5 1307
* 5226 12651
* 5282 10457
= 12653 1
+ 12651 12646
+ 10457 1
+ 17 11837
= 12656 12657
spec 9738 1307 9739
spec 12658 12646 12659
* 51 12651
* 112 12651
+ 12661 12662
* 51 10457
* 127 10457
+ 12664 12665
= 12666 1
+ 12651 12662
+ 10457 12665
= 12669 12656
= 12665 1
+ 355 12145
+ 1 6928
= 11805 12673
spec 15 355 1800
spec 12674 12145 12675
* 112 1307
+ 148 12677
* 127 10452
+ 146 12679
= 12680 1
+ 355 12677
+ 6928 12679
= 12683 11805
= 12679 1
* 5 934
* 17 4856
= 12687 70
refl 12686
law 12689
subst 12688 934 10452 10854 12690
* 355 17
* 6928 1
* 17 4349
= 12693 12694
spec 11873 112 11874
spec 12695 17 12696
* 148 17
* 146 112
= 12699 798
refl 12698
law 12701
subst 12700 148 355 11182 12702
= 1 12699
* 146 1
* 127 70
= 12705 12706
spec 5173 5 5174
spec 12707 17 12708
subst 12704 12698 12677 12709 12702
subst 12685 12698 12692 12703 12710
subst 12685 12692 12686 12697 12711
subst 12685 12686 12145 12691 12712
refl 12682
law 12714
subst 12684 12677 12145 12713 12715
+ 1 12679
= 12680 12717
refl 12678
law 12719
subst 12718 148 355 11182 12720
subst 12681 12682 12672 12716 12721
* 127 25
+ 146 4349
= 12723 12724
* 252 8
+ 5169 4354
= 12726 12727
all 12728
spec 74 112 1800
spec 12729 5 12730
spec 12725 1307 12731
subst 12671 12678 12672 12722 12732
subst 12671 12672 12646 12676 12733
refl 12668
law 12735
subst 12670 12662 12646 12734 12736
+ 1 12665
= 12666 12738
= 12664 1
* 51 1307
+ 218 12741
+ 7093 11227
= 12743 1
+ 5 12741
+ 17 11227
= 12746 25
spec 56 1307 1800
refl 12745
law 12749
subst 12747 12741 1307 12748 12750
+ 1 11227
= 12743 12752
refl 12742
law 12754
subst 12753 218 5 11241 12755
subst 12744 12745 12651 12751 12756
spec 11248 1307 11254
subst 12740 12742 12651 12757 12758
refl 12663
law 12760
subst 12739 12661 12651 12759 12761
subst 12667 12668 12655 12737 12762
spec 11347 12651 11348
subst 12654 12663 12655 12763 12764
subst 12654 12655 12648 12660 12765
* 5226 12638
* 5282 12640
= 12768 11345
= 12640 1
* 5224 5
* 5226 17
= 12772 1
+ 218 69
+ 7093 934
= 12775 1
+ 5 69
+ 17 934
= 12778 25
refl 12777
law 12780
subst 12779 69 1307 12046 12781
= 12775 12170
refl 12774
law 12784
subst 12783 218 5 11241 12785
subst 12776 12777 12651 12782 12786
= 11327 11330
spec 10000 17 10001
spec 12788 5 12789
subst 12773 12774 12651 12787 12790
= 12640 5901
refl 12638
law 12793
subst 12792 168 5224 5272 12794
subst 12770 12771 12651 12791 12795
refl 12767
law 12797
subst 12769 12638 12651 12796 12798
* 1 12640
= 12641 12800
subst 12801 329 5226 10828 12644
subst 12650 12767 12652 12799 12802
subst 12650 12652 12648 12766 12803
subst 12649 12639 12648 12804 12644
+ 5 355
* 5224 12806
+ 17 6928
* 5226 12808
= 12809 1
+ 1307 12145
+ 12806 12811
+ 10452 12244
+ 12808 12813
= 12814 1
+ 355 12811
+ 5 12816
+ 6928 12813
+ 17 12818
= 12819 25
= 12818 1
+ 1307 12672
+ 6928 12244
+ 10452 12823
= 12824 11837
refl 12822
law 12826
subst 12825 12672 12646 12676 12827
+ 6928 11837
+ 10452 11805
= 12829 12830
+ 1219 8
+ 1219 1
+ 5 12833
= 12832 12834
all 12835
spec 34 355 1800
spec 12836 1307 12837
spec 12831 12145 12838
subst 12821 12822 12647 12828 12839
refl 12817
law 12841
subst 12820 12816 12647 12840 12842
+ 12808 1
+ 17 11805
= 12844 12845
spec 9738 355 9739
spec 12846 12811 12847
subst 12815 12817 12648 12843 12848
* 51 12806
* 17 12806
+ 12850 12851
* 51 12808
* 112 12808
+ 12853 12854
= 12855 1
+ 12806 12851
+ 12808 12854
= 12858 12844
= 12854 1
+ 69 12280
* 112 6928
+ 934 12862
= 12863 1
+ 1307 12280
+ 10452 12862
= 12866 11837
= 12862 1
* 1307 112
spec 11911 112 11912
* 934 127
= 12871 5158
refl 12290
law 12873
subst 12872 69 1307 12046 12874
= 1 12871
spec 12188 112 12189
subst 12876 12290 12280 12877 12874
subst 12868 12290 12869 12875 12878
subst 12868 12869 12145 12870 12879
refl 12865
law 12881
subst 12867 12280 12145 12880 12882
+ 1 12862
= 12863 12884
refl 12861
law 12886
subst 12885 69 1307 12046 12887
subst 12864 12865 12811 12883 12888
* 112 25
+ 934 882
= 12890 12891
spec 10667 5 10668
spec 12892 355 12893
subst 12860 12861 12811 12889 12894
refl 12857
law 12896
subst 12859 12851 12811 12895 12897
+ 1 12854
= 12855 12899
= 12853 1
+ 218 11948
* 51 6928
+ 7093 12903
= 12904 1
+ 5 11948
+ 17 12903
= 12907 25
spec 56 355 1800
refl 12906
law 12910
subst 12908 11948 355 12909 12911
+ 1 12903
= 12904 12913
refl 12902
law 12915
subst 12914 218 5 11241 12916
subst 12905 12906 12806 12912 12917
spec 11248 355 11254
subst 12901 12902 12806 12918 12919
refl 12852
law 12921
subst 12900 12850 12806 12920 12922
subst 12856 12857 12812 12898 12923
spec 12788 12806 12789
subst 12810 12852 12812 12924 12925
subst 12810 12812 12648 12849 12926
* 5224 2816
* 5226 12483
= 12929 11327
= 12483 1
* 5226 5
* 5282 17
= 12933 1
+ 218 148
+ 7093 146
= 12936 1
+ 5 148
+ 17 146
= 12939 25
refl 12938
law 12941
subst 12940 148 355 11182 12942
+ 1 146
= 12936 12944
refl 12935
law 12946
subst 12945 218 5 11241 12947
subst 12937 12938 12806 12943 12948
spec 11347 5 11348
subst 12934 12935 12806 12949 12950
= 12483 5901
refl 2816
law 12953
subst 12952 329 5226 10828 12954
subst 12931 12932 12806 12951 12955
refl 12928
law 12957
subst 12930 2816 12806 12956 12958
* 1 12483
= 12635 12960
refl 12629
law 12962
subst 12961 168 5224 5272 12963
subst 12637 12928 12807 12959 12964
subst 12637 12807 12648 12927 12965
subst 12637 12648 12639 12805 12966
subst 12637 12639 7193 12645 12967
subst 12636 12629 7193 12968 12963
* 8764 1
= 12970 12509
= 1 12632
= 12632 1
* 395 329
* 12974 7193
* 309 420
* 12976 8764
* 1 8764
= 12977 12978
* 309 1
= 12980 5044
spec 66 395 1800
spec 12981 329 12982
refl 12975
law 12984
subst 12979 12974 7193 12983 12985
= 1 12977
* 12976 1
* 309 600
= 12988 12989
* 400 5
* 12991 1
* 400 59
= 12992 12993
all 12994
spec 86 395 1800
spec 12995 329 12996
spec 12990 7193 12997
subst 12987 12975 12630 12998 12985
subst 12973 12975 12450 12986 12999
refl 12630
law 13001
subst 12972 12630 12450 13000 13002
refl 12451
law 13004
subst 12971 12450 12630 13003 13005
subst 12634 7193 12629 12969 13006
* 12483 1
* 7756 13008
* 12635 12980
= 13009 13010
* 7802 59
* 400 1
* 421 13013
= 13012 13014
all 13015
* 531 17
* 13017 59
* 532 70
= 13018 13019
all 13020
all 13021
spec 940 168 1800
spec 13022 395 13023
spec 13016 2816 13024
spec 13011 12492 13025
subst 12628 12631 12451 13007 13026
refl 12513
law 13028
subst 12627 12513 12451 13027 13029
refl 12507
law 13031
subst 12626 12451 12513 13030 13032
subst 12512 12515 12498 12624 13033
+ 12504 1
= 12505 13035
refl 12503
law 13037
subst 13036 12449 12452 1800 13038
subst 12506 12507 12498 13034 13039
+ 12485 1
* 8765 13041
+ 12504 12602
= 13042 13043
* 12473 8
+ 12474 12608
= 13045 13046
all 13047
spec 74 7194 1800
spec 13048 12493 13049
spec 13044 1 13050
subst 12501 12503 12498 13040 13051
mp 12499 12500 13052
intro 13053
mp 12491 12495 13054
intro 13055
mp 12482 1800 13056
intro 13057
gen 13058
mp 12455 12471 13059
intro 13060
dne 13061
mp 12448 1800 13062
intro 13063
gen 13064
mp 12348 12439 13065
intro 13066
dne 13067
mp 12345 1800 13068
intro 13069
gen 13070
mp 291 1800 13071
intro 13072
dne 13073
intro 13074
intro 13075
intro 13076
intro 13077
gen 13078
gen 13079
gen 13080
gen 13081
mp 978 12335 13082
intro 13083
* 4856 69
= 13085 1
* 112 83
* 112 69
* 127 13088
= 13089 1
* 112 10766
* 146 148
= 1 13092
spec 12707 70 12708
refl 936
law 13095
subst 13093 936 13091 13094 13096
= 13089 4349
= 13088 1
* 17 148
= 1 13100
= 13100 1
= 13100 70
refl 10766
law 13104
subst 13103 70 5901 11897 13105
subst 13102 12278 12141 12299 13106
subst 13101 10766 12141 13107 13105
* 17 64
= 12677 1
* 1 69
= 12686 59
refl 13111
law 13113
subst 13112 69 1307 12046 13114
* 5901 5
spec 11889 5 11890
* 70 5
= 12698 5901
refl 13118
law 13120
subst 13119 70 5901 11897 13121
= 1 12698
spec 11872 5 11902
subst 13123 13118 13109 13124 13121
subst 13110 13118 13116 13122 13125
subst 13110 13116 13111 13117 13126
subst 13110 13111 12141 13115 13127
= 13088 882
refl 83
law 13130
subst 13129 59 64 11865 13131
subst 13099 13109 12141 13128 13132
subst 13099 12141 10766 13108 13133
refl 13087
law 13135
subst 13098 83 10766 13134 13136
subst 13090 13091 936 13097 13137
spec 11162 59 11163
subst 13086 13087 936 13138 13139
gen 13140
gen 13141
gen 13142
gen 13143
mp 941 13084 13144
intro 13145
spec 923 1 1800
mp 308 13147 1800
* 168 1
* 17 11771
s 13150
= 13149 13151
imp 13152 89
all 13153
imp 13154 89
s 59
* 6 13156
= 13157 927
spec 13153 13156 1800
s 64
* 193 13160
* 1 1
* 1 13162
s 13163
= 13161 13164
* 6 5
s 13166
* 6225 13167
= 13168 1
+ 13162 13163
+ 13162 13170
+ 13162 13171
+ 1 13172
+ 1 13173
+ 1 13174
+ 51 13175
+ 51 13176
* 193 193
* 193 13178
s 13179
* 6 6
* 6 13181
s 13182
= 1 13183
= 13183 1
+ 13176 51
+ 925 926
+ 925 13187
+ 925 13188
+ 5 13189
+ 5 13190
+ 5 13191
+ 51 13192
+ 13193 51
= 13194 1
+ 13175 51
+ 51 13196
+ 13192 51
+ 51 13198
= 13199 304
= 13198 1
+ 51 13174
+ 1 13202
spec 11284 13174 11286
+ 13174 51
+ 1 13205
+ 13191 51
+ 5 13207
= 13208 8
= 13207 1
+ 51 13173
+ 1 13211
spec 11284 13173 11286
+ 13173 51
+ 1 13214
+ 13190 51
+ 5 13216
= 13217 8
= 13216 1
+ 51 13172
+ 1 13220
spec 11284 13172 11286
+ 13172 51
+ 1 13223
+ 13189 51
+ 5 13225
= 13226 8
= 13225 1
+ 51 13171
+ 13162 13229
+ 925 304
+ 925 1
+ 51 13232
= 13231 13233
+ 11771 8
+ 11771 1
+ 5 13236
= 13235 13237
all 13238
spec 34 13162 1800
spec 13239 51 13240
spec 13234 13171 13241
+ 13171 51
+ 13162 13243
+ 13188 51
+ 925 13245
= 13246 13232
= 13245 1
+ 51 13170
+ 13162 13249
spec 13234 13170 13241
+ 13170 51
+ 13162 13252
+ 13187 51
+ 925 13254
= 13255 13232
= 13254 1
+ 51 13163
+ 13162 13258
spec 13234 13163 13241
+ 13163 51
+ 13162 13261
+ 926 51
+ 925 13263
= 13264 13232
+ 926 1
+ 1 926
= 13266 13267
spec 15 13163 1800
spec 13268 51 13269
refl 13262
law 13271
subst 13265 13261 13258 13270 13272
+ 13187 1
+ 925 13266
= 13274 13275
+ 11771 5
+ 13277 1
= 13278 13235
all 13279
spec 23 13162 1800
spec 13280 13163 13281
spec 13276 51 13282
subst 13257 13262 13259 13273 13283
subst 13257 13259 13249 13260 13284
refl 13253
law 13286
subst 13256 13252 13249 13285 13287
+ 13188 1
+ 925 13274
= 13289 13290
spec 13280 13170 13281
spec 13291 51 13292
subst 13248 13253 13250 13288 13293
subst 13248 13250 13229 13251 13294
refl 13244
law 13296
subst 13247 13243 13229 13295 13297
+ 13189 1
+ 925 13289
= 13299 13300
spec 13280 13171 13281
spec 13301 51 13302
subst 13228 13244 13230 13298 13303
subst 13228 13230 13220 13242 13304
refl 13224
law 13306
subst 13227 13223 13220 13305 13307
+ 13190 1
+ 5 13299
= 13309 13310
spec 22 13172 9780
spec 13311 51 13312
subst 13219 13224 13221 13308 13313
subst 13219 13221 13211 13222 13314
refl 13215
law 13316
subst 13218 13214 13211 13315 13317
+ 13191 1
+ 5 13309
= 13319 13320
spec 22 13173 9780
spec 13321 51 13322
subst 13210 13215 13212 13318 13323
subst 13210 13212 13202 13213 13324
refl 13206
law 13326
subst 13209 13205 13202 13325 13327
+ 13192 1
+ 5 13319
= 13329 13330
spec 22 13174 9780
spec 13331 51 13332
subst 13201 13206 13203 13328 13333
subst 13201 13203 13176 13204 13334
refl 13197
law 13336
subst 13200 13196 13176 13335 13337
+ 13193 1
+ 51 13329
= 13339 13340
spec 11820 13175 11821
spec 13341 51 13342
subst 13195 13197 13177 13338 13343
s 13176
= 1 13194
+ 13176 0
s 13347
+ 13193 0
s 13349
= 13350 193
add0 13176
law 13352
refl 13348
law 13354
subst 13351 13347 13176 13353 13355
addS 13176 0
law 13357
subst 13195 13348 13345 13356 13358
refl 13186
law 13360
subst 13346 13186 13345 13359 13361
= 13183 193
= 13182 1
+ 1 13162
+ 1 13365
+ 51 13366
* 304 13367
+ 5 925
+ 5 13369
+ 51 13370
* 9996 13371
= 13372 1
+ 1 13171
+ 13367 13374
+ 5 13188
+ 13371 13376
= 13377 1
+ 13366 13374
+ 51 13379
+ 13370 13376
+ 51 13381
= 13382 304
= 13381 1
+ 13365 13374
+ 1 13385
+ 13369 13376
+ 5 13387
= 13388 8
= 13387 1
+ 13162 13374
+ 1 13391
+ 925 13376
+ 5 13393
= 13394 8
+ 925 8
+ 5 13232
= 13396 13397
spec 13239 1 13240
spec 13398 13171 13399
refl 13392
law 13401
subst 13395 13391 13173 13400 13402
+ 13369 1
= 13404 13397
spec 22 13162 9780
spec 13405 13374 13406
subst 13390 13392 13174 13403 13407
refl 13386
law 13409
subst 13389 13385 13174 13408 13410
+ 13370 1
+ 5 13404
= 13412 13413
spec 22 13365 9780
spec 13414 13374 13415
subst 13384 13386 13175 13411 13416
refl 13380
law 13418
subst 13383 13379 13175 13417 13419
+ 13371 1
+ 51 13412
= 13421 13422
spec 11820 13366 11821
spec 13423 13374 13424
subst 13378 13380 13176 13420 13425
* 51 13367
* 1 13367
+ 13427 13428
* 51 13371
* 5 13371
+ 13430 13431
= 13432 1
+ 13367 13428
+ 13371 13431
= 13435 13421
= 13431 1
* 1 13366
+ 52 13438
* 5 13370
+ 9832 13440
= 13441 1
+ 1 13438
+ 5 13440
= 13444 8
= 13440 1
* 1 13365
+ 13162 13447
* 5 13369
+ 925 13449
= 13450 13232
* 5 8
+ 925 59
= 13452 13453
spec 73 1 9885
spec 13454 13162 13455
refl 13448
law 13457
subst 13451 13447 13170 13456 13458
spec 13454 13365 13455
subst 13446 13448 13171 13459 13460
refl 13443
law 13462
subst 13445 13438 13171 13461 13463
+ 1 13440
= 13441 13465
refl 13439
law 13467
subst 13466 52 1 9893 13468
subst 13442 13443 13374 13464 13469
spec 9900 13366 9901
subst 13437 13439 13374 13470 13471
refl 13434
law 13473
subst 13436 13428 13374 13472 13474
+ 1 13431
= 13432 13476
= 13430 1
* 51 13366
+ 11945 13479
* 51 13370
+ 11945 13481
= 13482 1
+ 51 13479
+ 51 13481
= 13485 304
= 13481 1
* 51 13365
+ 55 13488
* 51 13369
+ 218 13490
= 13491 1
+ 1 13488
+ 5 13490
= 13494 8
= 13490 1
* 51 13162
+ 55 13497
* 51 925
+ 218 13499
= 13500 1
+ 1 13497
+ 5 13499
= 13503 8
spec 56 13162 1800
refl 13502
law 13506
subst 13504 13497 13162 13505 13507
+ 1 13499
= 13500 13509
refl 13498
law 13511
subst 13510 55 1 10382 13512
subst 13501 13502 13365 13508 13513
spec 11252 1 11253
spec 11251 13162 13515
subst 13496 13498 13365 13514 13516
refl 13493
law 13518
subst 13495 13488 13365 13517 13519
+ 1 13490
= 13491 13521
refl 13489
law 13523
subst 13522 55 1 10382 13524
subst 13492 13493 13366 13520 13525
spec 11251 13365 13515
subst 13487 13489 13366 13526 13527
refl 13484
law 13529
subst 13486 13479 13366 13528 13530
+ 1 13481
= 13482 13532
refl 13480
law 13534
subst 13533 11945 51 11960 13535
subst 13483 13484 13367 13531 13536
spec 11967 13366 11968
subst 13478 13480 13367 13537 13538
refl 13429
law 13540
subst 13477 13427 13367 13539 13541
subst 13433 13434 13375 13475 13542
spec 10000 1 10001
spec 9999 13367 13544
subst 13373 13429 13375 13543 13545
subst 13373 13375 13176 13426 13546
* 304 13178
* 9996 13181
= 13549 9997
= 13181 1
* 304 304
* 9996 9996
= 13553 1
+ 304 13365
spec 11819 13365 12405
* 1 304
+ 11965 13557
* 51 9996
* 5 9996
+ 13559 13560
= 13561 1
+ 304 13557
+ 9996 13560
= 13564 11818
= 13560 1
+ 52 13162
+ 9832 925
+ 1 925
= 13568 13569
refl 13567
law 13571
subst 13570 52 1 9893 13572
spec 9900 1 9901
subst 13566 13567 13365 13573 13574
refl 13563
law 13576
subst 13565 13557 13365 13575 13577
+ 1 13560
= 13561 13579
= 13559 1
+ 11945 218
= 13582 1
+ 51 55
+ 51 218
= 13585 304
refl 13584
law 13587
subst 13586 55 1 10382 13588
+ 1 218
= 13582 13590
refl 11966
law 13592
subst 13591 11945 51 11960 13593
subst 13583 13584 304 13589 13594
spec 11967 1 11968
subst 13581 11966 304 13595 13596
refl 13558
law 13598
subst 13580 11965 304 13597 13599
subst 13562 13563 13555 13578 13600
spec 9999 304 13544
subst 13554 13558 13555 13601 13602
subst 13554 13555 13367 13556 13603
* 304 193
* 9996 6
= 13606 9997
refl 13605
law 13608
subst 13607 193 304 12428 13609
* 1 6
= 13181 13611
refl 13178
law 13613
subst 13612 193 304 12428 13614
subst 13551 13605 13552 13610 13615
subst 13551 13552 13367 13604 13616
refl 13548
law 13618
subst 13550 13178 13367 13617 13619
* 1 13181
= 13182 13621
refl 13179
law 13623
subst 13622 193 304 12428 13624
subst 13364 13548 13368 13620 13625
subst 13364 13368 13176 13547 13626
refl 13180
law 13628
subst 13363 13179 13176 13627 13629
subst 13185 13345 13186 13362 13630
subst 13185 13186 13177 13344 13631
subst 13184 13180 13177 13632 13629
+ 51 304
+ 51 13365
* 13634 13635
+ 51 9996
+ 51 13369
* 13637 13638
= 13639 1
+ 1 13374
+ 51 13641
+ 13635 13642
+ 5 13376
+ 51 13644
+ 13638 13645
= 13646 1
+ 13365 13642
+ 51 13648
+ 13369 13645
+ 51 13650
= 13651 304
= 13650 1
+ 13162 13642
+ 1 13654
+ 925 13645
+ 5 13656
= 13657 8
= 13656 1
+ 13162 13641
+ 51 13660
+ 925 13644
+ 51 13662
= 13663 304
= 13662 1
spec 13398 13374 13399
subst 13665 13392 13174 13403 13666
refl 13661
law 13668
subst 13664 13660 13174 13667 13669
spec 13234 13641 13241
subst 13659 13661 13202 13670 13671
refl 13655
law 13673
subst 13658 13654 13202 13672 13674
spec 13405 13642 13406
subst 13653 13655 13203 13675 13676
subst 13653 13203 13176 13204 13677
refl 13649
law 13679
subst 13652 13648 13176 13678 13680
+ 13638 1
+ 51 13404
= 13682 13683
spec 11820 13365 11821
spec 13684 13642 13685
subst 13647 13649 13177 13681 13686
* 51 13635
* 304 13635
+ 13688 13689
* 51 13638
* 9996 13638
+ 13691 13692
= 13693 1
+ 13635 13689
+ 13638 13692
= 13696 13682
= 13692 1
+ 1 13170
+ 13635 13699
+ 5 13187
+ 13638 13701
= 13702 1
+ 13365 13699
+ 51 13704
+ 13369 13701
+ 51 13706
= 13707 304
= 13706 1
+ 13162 13699
+ 1 13710
+ 925 13701
+ 5 13712
= 13713 8
spec 13398 13170 13399
refl 13711
law 13716
subst 13714 13710 13374 13715 13717
spec 13405 13699 13406
subst 13709 13711 13641 13718 13719
refl 13705
law 13721
subst 13708 13704 13641 13720 13722
spec 13684 13699 13685
subst 13703 13705 13642 13723 13724
* 1 13635
+ 13688 13726
* 5 13638
+ 13691 13728
= 13729 1
+ 13635 13726
+ 13638 13728
= 13732 13682
= 13728 1
+ 52 13447
+ 9832 13449
= 13736 1
+ 1 13447
+ 5 13449
= 13739 8
refl 13738
law 13741
subst 13740 13447 13170 13456 13742
+ 1 13449
= 13736 13744
refl 13735
law 13746
subst 13745 52 1 9893 13747
subst 13737 13738 13699 13743 13748
spec 9900 13365 9901
subst 13734 13735 13699 13749 13750
refl 13731
law 13752
subst 13733 13726 13699 13751 13753
+ 1 13728
= 13729 13755
= 13691 1
+ 11945 13488
+ 11945 13490
= 13759 1
+ 51 13488
+ 51 13490
= 13762 304
refl 13761
law 13764
subst 13763 13488 13365 13517 13765
= 13759 13521
refl 13758
law 13768
subst 13767 11945 51 11960 13769
subst 13760 13761 13635 13766 13770
spec 11967 13365 11968
subst 13757 13758 13635 13771 13772
refl 13727
law 13774
subst 13756 13688 13635 13773 13775
subst 13730 13731 13700 13754 13776
spec 9999 13635 13544
subst 13698 13727 13700 13777 13778
subst 13698 13700 13642 13725 13779
refl 13695
law 13781
subst 13697 13689 13642 13780 13782
+ 1 13692
= 13693 13784
refl 13690
law 13786
subst 13785 13688 13635 13773 13787
subst 13694 13695 13643 13783 13788
* 13637 1
+ 55 9997
= 13790 13791
spec 10000 304 10001
spec 13792 13635 13793
subst 13640 13690 13643 13789 13794
subst 13640 13643 13177 13687 13795
* 193 1
s 13797
* 13634 13798
* 13637 13167
= 13800 13790
= 13167 1
+ 13365 51
+ 13369 51
= 13804 1
+ 51 13162
+ 1 13806
spec 11284 13162 11286
+ 13162 51
+ 1 13809
+ 925 51
+ 5 13811
= 13812 8
= 13232 13569
spec 15 13162 1800
spec 13814 51 13815
refl 13810
law 13817
subst 13813 13809 13806 13816 13818
spec 13405 51 13406
subst 13805 13810 13807 13819 13820
subst 13805 13807 13635 13808 13821
s 13365
= 1 13804
+ 13365 0
s 13825
+ 13369 0
s 13827
= 13828 193
add0 13365
law 13830
refl 13826
law 13832
subst 13829 13825 13365 13831 13833
addS 13365 0
law 13835
subst 13805 13826 13823 13834 13836
refl 13803
law 13838
subst 13824 13803 13823 13837 13839
= 13167 193
= 13166 1
* 304 1
* 9996 5
= 13844 1
+ 55 13162
+ 218 925
= 13847 13569
refl 13846
law 13849
subst 13848 55 1 10382 13850
spec 9999 1 13544
subst 13845 13846 13365 13851 13852
= 13166 64
refl 13797
law 13855
subst 13854 193 304 12428 13856
subst 13842 13843 13365 13853 13857
refl 13798
law 13859
subst 13841 13797 13365 13858 13860
subst 13802 13823 13803 13840 13861
subst 13802 13803 13635 13822 13862
refl 13799
law 13864
subst 13801 13798 13635 13863 13865
* 1 13167
= 13168 13867
s 193
= 6225 1
+ 304 51
+ 9996 51
= 13872 1
+ 51 12409
+ 51 12380
= 13875 304
refl 13874
law 13877
subst 13876 12409 304 12411 13878
spec 11819 51 12405
subst 13873 13874 13634 13879 13880
s 304
= 1 13872
+ 304 0
s 13884
+ 9996 0
s 13886
= 13887 193
add0 304
law 13889
refl 13885
law 13891
subst 13888 13884 304 13890 13892
addS 304 0
law 13894
subst 13873 13885 13882 13893 13895
refl 13871
law 13897
subst 13883 13871 13882 13896 13898
= 6225 193
refl 13869
law 13901
subst 13900 193 304 12428 13902
subst 13870 13882 13871 13899 13903
subst 13870 13871 13634 13881 13904
* 13869 13798
refl 13906
law 13907
subst 13868 13869 13634 13905 13908
subst 13169 13799 13636 13866 13909
subst 13169 13636 13177 13796 13910
subst 13169 13177 13180 13633 13911
subst 13165 193 5 6085 13912
mp 13158 13159 13913
intro 13914
mp 13155 1800 13915
intro 13916
gen 13917
mp 196 13148 13918
intro 13919
dne 13920
intro 13921
gen 13922
mp 933 13146 13923
intro 13924
mp 308 4320 1800
mp 2282 13926 4327
intro 13927
mp 192 6056 13928
intro 13929
gen 13930
mp 924 13925 13931
intro 13932
imp 1263 908
imp 308 13934
all 13935
imp 13936 912
imp 13937 89
imp 13938 89
imp 308 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
imp 920 13944
all 13945
imp 1306 908
imp 308 13947
all 13948
imp 13949 200
imp 13950 89
imp 13951 89
imp 308 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
ind 920
= 59 168
imp 13959 89
all 13960
imp 13961 89
imp 1306 13962
imp 308 13963
all 13964
imp 102 89
imp 13965 13966
imp 13967 89
imp 13968 89
imp 483 13969
imp 13970 89
spec 13955 193 1800
mp 483 1800 12350
spec 3116 0 3279
mp 308 13974 1800
mp 1306 13975 1800
mp 1302 6201 13976
intro 13977
dne 13978
intro 13979
intro 13980
gen 13981
mp 13965 1800 13982
mp 102 13983 9132
intro 13984
mp 13968 13973 13985
intro 13986
mp 13971 13972 13987
intro 13988
mp 13957 13958 13989
imp 6369 908
imp 308 13991
all 13992
imp 13993 6112
imp 13994 89
imp 13995 89
imp 308 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
* 5 168
= 304 14002
imp 14003 89
all 14004
imp 14005 89
* 17 329
= 59 14007
imp 14008 89
all 14009
imp 14010 89
imp 1263 14011
imp 308 14012
all 14013
= 113 14002
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 14014 14019
imp 14020 89
imp 14021 89
imp 14006 14022
imp 14023 89
spec 13999 13611 1800
spec 816 1 1800
spec 815 6 14026
mp 308 14027 1800
mp 1259 14028 6403
mp 14006 1800 14029
= 1 168
imp 14031 89
= 70 112
imp 14033 89
all 14034
imp 14035 89
= 70 148
imp 14037 89
all 14038
imp 14039 89
imp 14036 14040
spec 893 1 1800
spec 892 5 14042
spec 14041 168 14043
imp 562 993
imp 308 14045
spec 14046 1 1800
mp 308 14047 1800
spec 895 17 11653
spec 209 168 11651
mp 1263 14050 1800
mp 14032 14051 1800
mp 628 14049 14052
mp 451 14048 14053
mp 908 14044 14054
mp 14011 1800 14055
intro 14056
= 64 14002
spec 14009 5 1800
= 5901 14007
subst 2317 1 168 1800 2326
* 1 329
= 616 14062
spec 66 168 1800
spec 14063 5 14064
subst 14060 168 1 14061 14065
mp 14058 14059 14066
intro 14067
mp 14011 1800 14068
intro 14069
mp 14032 14057 14070
intro 14071
dne 14072
intro 14073
intro 14074
gen 14075
mp 14014 1800 14076
= 8 14002
imp 14078 89
all 14079
imp 14080 89
spec 6003 1 6004
spec 2943 13611 14082
mp 121 14083 1800
spec 903 1 1800
spec 902 6 14085
mp 1259 14086 6403
mp 14081 14084 14087
mp 14018 14077 14088
intro 14089
mp 14021 14030 14090
intro 14091
mp 14024 14025 14092
intro 14093
intro 14094
mp 121 1800 1800
intro 14096
intro 14097
mp 913 1800 14098
intro 14099
dne 14100
mp 121 14095 14101
intro 14102
mp 911 1800 1800
intro 14104
intro 14105
mp 913 1800 14106
intro 14107
dne 14108
mp 911 14103 14109
intro 14110
mp 914 1800 1800
intro 14112
intro 14113
mp 916 1800 14114
intro 14115
dne 14116
mp 914 14111 14117
intro 14118
mp 916 1800 8454
intro 14120
dne 14121
mp 308 14119 14122
intro 14123
mp 917 14124 1800
mp 14001 1800 14125
intro 14126
gen 14127
mp 919 1800 14128
intro 14129
dne 14130
intro 14131
gen 14132
mp 13946 13990 14133
gen 14134
mp 922 13933 14135
intro 14136
+ 9835 1
= 14138 69
imp 14139 89
all 14140
imp 14141 89
= 25 9835
imp 14143 89
all 14144
imp 14145 89
= 113 10654
imp 14147 89
all 14148
imp 14149 89
+ 10654 1
= 14151 5
imp 14152 89
all 14153
imp 14154 89
imp 14155 121
imp 14150 14156
spec 2944 9832 2945
spec 14157 59 14158
= 5 9832
imp 3347 121
spec 110 5 1800
spec 14161 9832 14162
= 1 9835
refl 9832
law 14165
subst 14164 9832 5 4935 14166
mp 14160 14163 14167
mp 14146 14159 14168
= 14151 148
imp 14170 89
all 14171
imp 14172 89
imp 308 14173
imp 11468 14174
= 147 4424
imp 14176 89
all 14177
imp 14178 89
imp 108 14179
imp 9351 14180
all 14181
= 1501 112
imp 14183 89
all 14184
imp 14185 89
* 252 17
+ 14187 1
= 14188 148
imp 14189 89
all 14190
imp 14191 89
imp 108 14192
imp 14186 14193
all 14194
all 14195
spec 157 5 1800
spec 14196 5 14197
spec 14182 51 14198
spec 14175 1 14199
mp 8485 14200 8487
mp 308 14201 1800
mp 14142 14169 14202
intro 14203
gen 14204
gen 14205
mp 904 14137 14206
intro 14207
+ 5252 1
= 14209 12380
imp 14210 89
all 14211
imp 14212 89
= 5307 18
imp 14214 89
all 14215
imp 14216 89
imp 14217 2941
all 14218
spec 166 5 1800
spec 14219 1 14220
spec 164 51 14221
= 169 12380
imp 14223 89
all 14224
imp 14225 89
= 14209 168
imp 14227 89
all 14228
imp 14229 89
+ 5257 1
= 14231 329
imp 14232 89
all 14233
imp 14234 89
= 14231 5
imp 14236 89
all 14237
imp 14238 89
imp 1764 14239
imp 14235 14240
+ 5294 1
= 14242 17
imp 14243 89
all 14244
imp 14245 89
= 14242 5
imp 14247 89
all 14248
imp 14249 89
imp 108 14250
imp 14246 14251
all 14252
spec 125 12380 1800
spec 14253 6 14254
spec 14241 12409 14255
= 12380 6
imp 12383 14239
spec 110 12380 1800
spec 14258 6 14259
subst 14031 6 9996 12398 3377
subst 12383 9996 6 14261 12381
mp 14257 14260 14262
mp 14230 14256 14263
= 7 12380
imp 14265 89
all 14266
imp 14267 89
= 330 168
imp 14269 89
all 14270
imp 14271 89
imp 186 1764
imp 14272 14273
spec 8540 193 8541
spec 14274 12409 14275
mp 173 14276 1800
= 193 12409
imp 12408 186
spec 110 193 1800
spec 14279 12409 14280
subst 12412 12409 304 12411 12426
subst 12408 304 12409 14282 12428
mp 14278 14281 14283
mp 14268 14277 14284
mp 14226 14264 14285
mp 14213 14222 14286
intro 14287
gen 14288
gen 14289
mp 897 14208 14290
intro 14291
= 4349 934
imp 14293 89
all 14294
imp 14295 89
* 112 64
= 14297 69
spec 14294 64 1800
* 127 1307
= 14300 1
* 882 5
* 4424 17
= 14303 5901
refl 14302
law 14305
subst 14304 882 17 1800 14306
= 1 14303
spec 5168 5 5175
subst 14308 14302 14297 14309 14306
subst 14301 14302 69 14307 14310
mp 14298 14299 14311
intro 14312
mp 14296 1800 14313
intro 14314
gen 14315
mp 885 1800 14316
intro 14317
dne 14318
intro 14319
gen 14320
gen 14321
gen 14322
mp 894 14292 14323
intro 14324
= 7 355
imp 14326 89
all 14327
imp 14328 89
imp 503 505
imp 393 505
= 330 253
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 451 14336
imp 14337 89
imp 14338 89
imp 5613 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 387 14344
imp 495 14345
imp 14346 89
imp 14331 14347
imp 14348 89
imp 14349 89
imp 14330 14350
imp 14351 89
imp 859 14352
imp 204 14353
imp 797 14354
imp 387 14355
imp 495 14356
= 563 691
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 562 14362
imp 14363 89
imp 14364 89
imp 2445 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 499 14370
imp 1500 14371
imp 14372 89
imp 506 14373
imp 14374 89
imp 14375 89
imp 3490 14376
imp 14377 89
imp 14335 14378
imp 451 14379
imp 1394 14380
imp 499 14381
imp 1500 14382
all 14383
= 563 310
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 562 14389
imp 14390 89
imp 14391 89
imp 5691 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 499 14397
imp 2379 14398
imp 14399 89
imp 506 14400
imp 14401 89
imp 14402 89
imp 6558 14403
imp 14404 89
imp 6064 14405
imp 451 14406
imp 3442 14407
imp 499 14408
imp 2379 14409
all 14410
all 14411
spec 592 17 1800
spec 14412 1 14413
spec 14384 5 14414
spec 14357 1 14415
mp 383 14416 1800
imp 797 308
imp 1394 308
all 14419
spec 835 17 1800
spec 3114 17 3119
mp 2201 14422 3121
mp 383 14423 1800
mp 499 14421 14424
spec 14420 5 14425
spec 14418 1 14426
mp 831 14427 1800
mp 308 14417 14428
mp 831 14429 1800
mp 92 14430 11385
+ 219 1
= 14432 355
imp 14433 89
all 14434
imp 14435 89
= 7 219
imp 14437 89
all 14438
imp 14439 89
= 169 7094
imp 14441 89
all 14442
imp 14443 89
+ 7094 1
= 14445 5
imp 14446 89
all 14447
imp 14448 89
imp 14449 186
imp 14444 14450
s 55
spec 11424 14452 11425
spec 14451 5901 14453
= 193 14452
spec 14279 14452 14280
= 1 219
= 219 1
= 219 193
refl 14452
law 14460
subst 14459 55 1 10382 14461
subst 14458 193 12409 12427 14462
subst 14458 12409 304 12411 14463
subst 14457 14452 304 14464 14461
subst 12408 304 14452 14465 12428
mp 14455 14456 14466
mp 14440 14454 14467
= 5978 355
imp 14469 89
all 14470
imp 14471 89
= 14432 148
imp 14473 89
all 14474
imp 14475 89
= 14445 146
imp 14477 89
all 14478
imp 14479 89
imp 5994 14449
imp 14480 14481
+ 7056 1
= 14483 17
imp 14484 89
all 14485
imp 14486 89
= 14483 5
imp 14488 89
all 14489
imp 14490 89
imp 108 14491
imp 14487 14492
all 14493
spec 125 14452 1800
spec 14494 70 14495
spec 14482 5901 14496
= 14445 4424
imp 14498 89
all 14499
imp 14500 89
imp 108 14501
imp 387 14502
imp 495 14503
= 14445 5169
imp 14505 89
all 14506
imp 14507 89
imp 108 14508
imp 387 14509
imp 1500 14510
all 14511
= 14445 148
imp 14513 89
all 14514
imp 14515 89
imp 108 14516
imp 387 14517
imp 383 14518
all 14519
all 14520
spec 852 51 1800
spec 14521 17 14522
spec 14512 1 14523
spec 14504 1 14524
mp 383 14525 1800
mp 308 14526 14428
mp 92 14527 11385
mp 14476 14497 14528
spec 6023 5901 6024
mp 11863 14530 11897
mp 14472 14529 14531
mp 14436 14468 14532
mp 14329 14431 14533
intro 14534
intro 14535
gen 14536
gen 14537
gen 14538
mp 881 14325 14539
intro 14540
+ 12483 1
= 14542 148
imp 14543 89
all 14544
imp 14545 89
= 842 12483
imp 14547 89
all 14548
imp 14549 89
= 1405 8141
imp 14551 89
all 14552
imp 14553 89
+ 8141 1
= 14555 5
imp 14556 89
all 14557
imp 14558 89
= 1405 5
imp 14560 89
all 14561
imp 14562 89
imp 14559 14563
imp 14554 14564
= 5068 17
imp 14566 89
all 14567
imp 14568 89
= 5068 5
imp 14570 89
all 14571
imp 14572 89
imp 108 14573
imp 14569 14574
all 14575
spec 125 11765 1800
spec 14576 2816 14577
spec 14565 70 14578
+ 146 51
+ 14580 1
= 14581 12483
imp 14582 89
all 14583
imp 14584 89
= 842 14580
imp 14586 89
all 14587
imp 14588 89
+ 1403 51
= 1405 14590
imp 14591 89
all 14592
imp 14593 89
+ 14590 1
= 14595 5
imp 14596 89
all 14597
imp 14598 89
imp 14599 14563
imp 14594 14600
+ 148 51
spec 14576 14602 14577
spec 14601 2816 14603
= 11765 14602
= 841 1
imp 14606 14563
spec 110 11765 1800
spec 14607 14602 14608
= 1 14580
= 14580 1
spec 12674 51 12675
= 14580 12409
refl 14602
law 14614
subst 14613 148 355 11182 14615
subst 14611 11992 11785 14612 14616
subst 14610 14602 11785 14617 14615
s 355
+ 6928 51
= 1 14620
= 14620 1
+ 6928 0
s 14623
= 14624 193
add0 355
law 14626
refl 11998
law 14628
subst 14625 11997 355 14627 14629
addS 355 0
law 14631
subst 14622 11998 14619 14630 14632
refl 11992
law 14634
subst 14621 11992 14619 14633 14635
= 841 193
refl 11765
law 14638
subst 14637 148 355 11182 14639
subst 14606 14619 11992 14636 14640
subst 14606 11992 11785 14612 14641
subst 14606 11785 14602 14618 14642
mp 14605 14609 14643
mp 14589 14604 14644
+ 146 17
+ 14646 1
= 14647 12483
imp 14648 89
all 14649
imp 14650 89
= 14581 14646
imp 14652 89
all 14653
imp 14654 89
+ 1403 112
= 14595 14656
imp 14657 89
all 14658
imp 14659 89
+ 14656 1
= 14661 5
imp 14662 89
all 14663
imp 14664 89
imp 14665 14599
imp 14660 14666
+ 5066 51
+ 14668 1
= 14669 17
imp 14670 89
all 14671
imp 14672 89
= 14669 5
imp 14674 89
all 14675
imp 14676 89
imp 108 14677
imp 14673 14678
all 14679
+ 148 5
spec 125 14602 1800
spec 14680 14681 14682
spec 14667 2816 14683
= 147 146
imp 14685 89
all 14686
imp 14687 89
+ 1403 1
= 14689 1403
imp 14690 89
all 14691
imp 14692 89
+ 1403 5
= 14595 14694
imp 14695 89
all 14696
imp 14697 89
imp 308 14698
imp 14693 14699
+ 5066 1
= 14701 5066
imp 14702 89
all 14703
imp 14704 89
+ 5066 17
+ 14706 1
+ 5066 5
= 14707 14708
imp 14709 89
all 14710
imp 14711 89
imp 108 14712
imp 14705 14713
all 14714
* 309 252
+ 14716 1
= 14717 112
imp 14718 89
all 14719
imp 14720 89
+ 14716 17
+ 14722 1
= 14723 135
imp 14724 89
all 14725
imp 14726 89
imp 108 14727
imp 14721 14728
all 14729
all 14730
spec 144 148 1800
spec 14731 148 14732
spec 14715 51 14733
spec 14700 5 14734
spec 92 148 1800
mp 14688 14735 14736
mp 387 14737 1800
mp 14655 14684 14738
= 14681 2816
= 14646 1
imp 14741 14665
spec 110 14681 1800
spec 14742 2816 14743
= 1 12483
subst 14745 2816 12806 12956 12954
+ 355 5
spec 12674 5 12675
= 14646 42
refl 14681
law 14750
subst 14749 148 355 11182 14751
subst 14741 14747 12806 14748 14752
subst 14741 12806 2816 14746 14753
mp 14740 14744 14754
mp 14651 14739 14755
mp 14585 14645 14756
mp 14550 14579 14757
= 14555 4424
imp 14759 89
all 14760
imp 14761 89
imp 121 14762
imp 3937 14763
* 748 17
+ 14765 1
= 14766 5169
imp 14767 89
all 14768
imp 14769 89
imp 108 14770
imp 3983 14771
all 14772
* 1846 17
+ 14774 1
= 14775 148
imp 14776 89
all 14777
imp 14778 89
imp 108 14779
imp 4028 14780
all 14781
all 14782
spec 157 329 1800
spec 14783 17 14784
spec 14773 5 14785
spec 14764 1 14786
mp 840 14787 1800
mp 108 14788 1800
mp 14546 14758 14789
intro 14790
intro 14791
intro 14792
gen 14793
gen 14794
gen 14795
gen 14796
mp 853 14541 14797
intro 14798
imp 783 308
all 14800
imp 833 14801
all 14802
imp 720 308
all 14804
ind 833
imp 354 721
spec 723 5 1800
spec 14807 1 14808
mp 720 14809 1800
subst 2317 1 51 14810 2326
spec 92 51 1800
subst 308 51 1 14811 14812
intro 14813
gen 14814
mp 14805 14806 14815
= 5 5158
imp 14817 89
imp 5613 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 5554 14823
imp 4985 89
imp 4792 14825
all 14826
spec 808 17 1800
spec 14827 5 14828
spec 14824 1 14829
mp 783 14830 1800
mp 799 1800 1800
intro 14832
intro 14833
mp 801 1800 14834
intro 14835
dne 14836
subst 5140 5 798 14837 5142
spec 815 112 14026
imp 5613 308
spec 14840 1 1800
mp 797 1800 1800
intro 14842
intro 14843
mp 801 1800 14844
intro 14845
dne 14846
mp 797 14841 14847
mp 308 14839 14848
mp 945 14849 1800
subst 308 798 5 14838 14850
mp 387 1800 14851
intro 14852
gen 14853
mp 804 14831 14854
intro 14855
dne 14856
intro 14857
gen 14858
intro 14859
gen 14860
mp 14803 14816 14861
intro 14862
gen 14863
mp 836 14799 14864
intro 14865
+ 11945 1
= 14867 69
imp 14868 89
all 14869
imp 14870 89
= 304 11945
imp 14872 89
all 14873
imp 14874 89
= 14867 5
imp 14876 89
all 14877
imp 14878 89
imp 14879 308
imp 14875 14880
spec 3117 11945 3118
spec 14881 59 14882
= 51 11945
= 51 1
imp 14885 308
spec 110 51 1800
spec 14886 11945 14887
= 1 11945
refl 11945
law 14890
subst 14889 11945 51 11960 14891
mp 14884 14888 14892
mp 14875 14883 14893
= 14867 148
imp 14895 89
all 14896
imp 14897 89
imp 308 14898
imp 499 14899
= 9366 4424
imp 14901 89
all 14902
imp 14903 89
imp 108 14904
imp 945 14905
all 14906
spec 9381 5 9382
spec 14907 51 14908
spec 14900 1 14909
mp 387 14910 1800
mp 308 14911 1800
mp 14871 14894 14912
intro 14913
intro 14914
gen 14915
gen 14916
mp 817 14866 14917
intro 14918
imp 5619 89
= 112 3891
imp 14921 89
imp 5657 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
s 13017
= 7 14928
imp 14929 89
all 14930
imp 14931 89
* 1 14928
+ 14933 5
= 112 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14932 14939
imp 14940 89
imp 14941 89
all 14942
imp 7025 89
all 14944
imp 14945 89
all 14946
spec 746 5 1800
spec 14947 1 14948
spec 744 112 14949
= 127 5021
imp 14951 89
imp 5770 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
spec 14955 1 1800
= 127 225
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 223 14963
imp 14964 89
= 395 244
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
imp 242 14970
imp 14971 89
= 395 519
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
imp 518 14977
imp 14978 89
imp 14972 14979
imp 1445 14980
all 14981
all 14982
= 169 1450
imp 14984 89
all 14985
imp 14986 89
+ 1455 17
= 127 14988
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 14987 14993
imp 14994 89
imp 14995 89
imp 14983 14996
imp 14997 89
imp 14998 89
imp 14965 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
spec 5655 17 1800
= 217 7094
imp 15006 89
all 15007
imp 15008 89
+ 7099 51
= 112 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15009 15015
imp 15016 89
* 256 127
s 15018
= 403 15019
imp 15020 89
all 15021
imp 15022 89
* 1 15019
+ 15024 401
= 252 15025
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 15023 15030
imp 15031 89
imp 1208 15032
imp 510 15033
all 15034
all 15035
imp 15036 14942
imp 15037 89
imp 15038 89
imp 15017 15039
imp 15040 89
spec 15002 5 1800
mp 15017 1800 1800
= 330 2038
imp 15044 89
all 15045
imp 15046 89
* 1264 252
s 15048
= 514 15049
imp 15050 89
all 15051
imp 15052 89
* 1 15049
+ 15054 512
= 395 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 15053 15060
imp 15061 89
imp 7841 15062
imp 15047 15063
* 256 395
s 15065
= 1512 15066
imp 15067 89
all 15068
imp 15069 89
* 1 15066
+ 15071 1510
= 309 15072
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 15070 15077
imp 15078 89
imp 1084 15079
imp 3941 15080
all 15081
spec 15082 5 1800
spec 15064 1 15083
= 2450 1846
imp 15085 89
all 15086
imp 15087 89
imp 8073 1764
imp 8333 15089
spec 8540 395 8541
spec 15090 748 15091
mp 510 15092 1800
spec 102 395 1800
mp 15088 15093 15094
mp 4989 15084 15095
mp 1208 15096 1800
intro 15097
intro 15098
gen 15099
gen 15100
mp 15036 1800 15101
mp 14941 15102 1800
intro 15103
mp 15038 15043 15104
intro 15105
mp 15041 15042 15106
intro 15107
mp 15004 15005 15108
intro 15109
mp 5657 1800 15110
* 4993 17
s 15112
= 693 15113
imp 15114 89
all 15115
imp 15116 89
* 1 15113
+ 15118 691
= 112 15119
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 15117 15124
imp 15125 89
= 563 15113
imp 15127 89
all 15128
imp 15129 89
+ 15118 127
= 112 15131
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 15130 15136
imp 15137 89
* 3906 112
s 15139
= 1557 15140
imp 15141 89
all 15142
imp 15143 89
* 1 15140
+ 15145 252
= 127 15146
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
imp 15144 15151
imp 15152 89
= 7 15140
imp 15154 89
all 15155
imp 15156 89
+ 15145 5
= 127 15158
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15157 15163
imp 15164 89
imp 15165 5781
imp 15153 15166
* 3948 127
s 15168
= 169 15169
imp 15170 89
all 15171
imp 15172 89
* 1 15169
+ 15174 17
= 252 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15173 15180
imp 15181 89
= 7 15169
imp 15183 89
all 15184
imp 15185 89
+ 15174 5
= 252 15187
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 15186 15192
imp 15193 89
imp 15194 104
imp 15182 15195
all 15196
imp 7841 104
imp 7829 15198
all 15199
all 15200
= 309 664
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 662 15206
imp 15207 89
= 309 676
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 675 15213
imp 15214 89
imp 15215 104
imp 15208 15216
all 15217
all 15218
all 15219
spec 689 17 1800
spec 15220 5 15221
spec 15201 420 15222
spec 15197 112 15223
spec 15167 3891 15224
mp 15138 15225 1800
= 1557 531
imp 15227 89
all 15228
imp 15229 89
= 1933 748
imp 15231 89
all 15232
imp 15233 89
* 748 112
s 15235
= 7 15236
imp 15237 89
all 15238
imp 15239 89
* 1 15236
+ 15241 5
= 127 15242
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 15240 15247
imp 15248 89
= 312 15140
imp 15250 89
all 15251
imp 15252 89
+ 15145 310
= 127 15254
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
imp 15253 15259
imp 15260 89
imp 15249 15261
imp 15234 15262
imp 4989 15033
all 15264
spec 15265 127 1800
spec 15263 1 15266
spec 92 420 1800
mp 15230 15267 15268
mp 14941 15269 1800
mp 15126 15226 15270
mp 14921 15111 15271
intro 15272
mp 14924 14958 15273
intro 15274
mp 14957 1800 15275
intro 15276
gen 15277
mp 14943 14950 15278
intro 15279
dne 15280
intro 15281
mp 771 1800 1800
intro 15283
intro 15284
mp 773 1800 15285
intro 15286
dne 15287
mp 771 15282 15288
intro 15289
mp 755 1800 1800
intro 15291
intro 15292
mp 773 1800 15293
intro 15294
dne 15295
mp 755 15290 15296
intro 15297
mp 774 1800 1800
intro 15299
intro 15300
mp 776 1800 15301
intro 15302
dne 15303
mp 774 15298 15304
intro 15305
mp 776 1800 7731
intro 15307
dne 15308
mp 232 15306 15309
intro 15310
mp 777 15311 1800
mp 14927 1800 15312
intro 15313
gen 15314
mp 779 1800 15315
intro 15316
dne 15317
mp 14920 1800 15318
intro 15319
gen 15320
mp 782 1800 15321
intro 15322
dne 15323
intro 15324
gen 15325
gen 15326
gen 15327
mp 809 14919 15328
intro 15329
imp 651 89
all 15331
+ 1032 5
= 15333 17
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 675 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
* 193 5
spec 735 15344 1800
spec 15343 17 15345
imp 683 89
all 15347
imp 15348 89
spec 15347 1 1800
= 15333 252
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 675 15355
imp 15356 89
imp 15357 683
* 958 1
+ 15359 5
= 15360 395
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
imp 6893 15365
imp 15366 89
imp 15367 6902
all 15368
= 644 309
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
imp 242 15374
imp 15375 89
= 309 244
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 242 15381
imp 15382 89
imp 15376 15383
all 15384
all 15385
spec 740 112 1800
spec 15386 17 15387
spec 15369 5 15388
spec 15358 1 15389
mp 651 15390 1800
mp 251 15350 15391
intro 15392
mp 15349 1800 15393
intro 15394
gen 15395
mp 15332 15346 15396
intro 15397
dne 15398
gen 15399
gen 15400
gen 15401
mp 747 15330 15402
intro 15403
mp 242 1800 1800
intro 15405
intro 15406
mp 650 1800 15407
intro 15408
dne 15409
mp 242 1800 15410
mp 648 1800 1800
intro 15412
intro 15413
mp 650 1800 15414
intro 15415
dne 15416
spec 666 1 1800
= 252 1
+ 9243 17
= 15420 42
= 1032 663
spec 66 238 1800
spec 15422 1 15423
refl 644
law 15425
subst 15421 643 243 15424 15426
= 1 15420
subst 15428 644 127 1800 15426
subst 15419 644 244 15427 15429
mp 245 15418 15430
intro 15431
mp 668 1800 15432
intro 15433
gen 15434
mp 647 15417 15435
intro 15436
dne 15437
mp 248 15411 15438
intro 15439
intro 15440
gen 15441
gen 15442
gen 15443
gen 15444
mp 741 15404 15445
intro 15446
= 629 168
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
imp 628 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 734 15457
all 15458
= 7 168
imp 15460 89
all 15461
imp 15462 89
+ 13149 5
= 15464 0
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
imp 15463 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
ind 734
+ 58 0
= 15476 0
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
imp 483 15481
imp 15482 89
spec 15472 0 1800
* 193 0
+ 15485 0
= 15486 0
spec 15478 0 1800
* 6 0
+ 15489 0
= 15490 1
mul0 193
law 15492
add0 15485
law 15494
subst 15491 15485 0 15493 15495
mp 15487 15488 15496
intro 15497
mp 15480 13973 15498
intro 15499
mp 15483 15484 15500
intro 15501
mp 15474 15475 15502
+ 600 5
= 15504 329
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 11446 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
mp 728 1800 1800
intro 15515
intro 15516
mp 730 1800 15517
intro 15518
dne 15519
+ 12556 5
= 15521 420
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 11533 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
= 6 329
imp 15532 89
= 7133 420
imp 15534 89
all 15535
imp 15536 89
+ 600 168
= 15538 329
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
imp 15537 15543
imp 15544 89
spec 15529 6 1800
imp 12379 89
= 1265 5
imp 15548 89
all 15549
imp 15550 89
imp 15547 15551
imp 1764 15552
spec 210 6 1800
spec 15553 329 15554
mp 8493 15555 1800
mp 15533 15556 1800
mp 15537 1800 15557
+ 616 6
= 15559 168
spec 15540 1 1800
+ 421 168
= 15562 1
s 629
+ 421 17
s 15565
= 15566 193
refl 15564
law 15568
subst 15567 629 17 1800 15569
addS 616 5
law 15571
subst 15563 15564 168 15570 15572
mp 15560 15561 15573
intro 15574
mp 15542 15558 15575
intro 15576
mp 15545 15546 15577
intro 15578
mp 15531 1800 15579
intro 15580
+ 600 0
= 15582 329
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 9355 15587
imp 15588 89
spec 15529 0 1800
spec 483 112 1800
mp 9355 1800 15591
* 329 193
+ 15593 0
= 15594 168
spec 15584 193 1800
* 420 6
+ 15597 0
= 15598 1
+ 616 329
+ 421 420
= 15601 1
+ 64 1
+ 64 168
= 15603 15604
= 1 420
subst 14031 6 329 1800 3377
refl 329
law 15608
subst 15606 329 6 15607 15609
+ 58 6
refl 15611
law 15612
subst 15605 6 329 15610 15613
subst 15602 15559 168 15573 15614
mulS 329 1
law 15616
add0 15593
law 15618
subst 15599 15593 15600 15617 15619
subst 15599 15600 168 15615 15620
mp 15595 15596 15621
intro 15622
mp 15586 15592 15623
intro 15624
mp 15589 15590 15625
intro 15626
mp 15531 1800 15627
intro 15628
mp 15533 15581 15629
intro 15630
dne 15631
mp 15531 1800 15632
intro 15633
gen 15634
mp 727 15520 15635
intro 15636
dne 15637
intro 15638
mp 628 1800 1800
intro 15640
intro 15641
mp 730 1800 15642
intro 15643
dne 15644
mp 628 15639 15645
mp 15514 1800 15646
intro 15647
gen 15648
mp 733 1800 15649
intro 15650
dne 15651
intro 15652
gen 15653
mp 15459 15503 15654
gen 15655
mp 736 15447 15656
intro 15657
= 5 51
= 17 51
= 563 7094
imp 15661 89
all 15662
imp 15663 89
+ 7099 127
= 112 15665
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 15664 15670
imp 15671 89
= 112 1
imp 7107 15673
imp 15672 15674
= 169 7056
imp 15676 89
all 15677
imp 15678 89
+ 7061 17
= 127 15680
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 15679 15685
imp 15686 89
= 7 7056
imp 15688 89
all 15689
imp 15690 89
+ 7061 5
= 127 15692
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
imp 15691 15697
imp 15698 89
imp 15699 104
imp 15687 15700
all 15701
= 395 664
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 662 15707
imp 15708 89
= 395 676
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
imp 675 15714
imp 15715 89
imp 15716 104
imp 15709 15717
all 15718
all 15719
all 15720
spec 689 5 1800
spec 15721 1 15722
spec 687 0 15723
spec 15702 17 15724
spec 15675 51 15725
mp 342 15726 1800
mp 232 15727 1800
intro 15728
mp 342 1800 1800
intro 15730
intro 15731
mp 710 1800 15732
intro 15733
dne 15734
mp 342 15729 15735
intro 15736
mp 709 1800 1800
intro 15738
intro 15739
mp 710 1800 15740
intro 15741
dne 15742
mp 709 15737 15743
intro 15744
mp 711 1800 1800
intro 15746
intro 15747
mp 713 1800 15748
intro 15749
dne 15750
mp 711 15745 15751
intro 15752
mp 713 1800 7731
intro 15754
dne 15755
mp 232 15753 15756
intro 15757
mp 714 15758 1800
mp 15660 1800 15759
intro 15760
gen 15761
mp 716 1800 15762
intro 15763
dne 15764
mp 15659 1800 15765
intro 15766
gen 15767
mp 719 1800 15768
intro 15769
dne 15770
intro 15771
gen 15772
gen 15773
mp 724 15658 15774
intro 15775
+ 1032 17
= 15777 252
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 662 15782
imp 15783 89
+ 9408 112
= 15785 395
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
imp 9224 15790
imp 15791 89
= 7 8596
imp 15793 89
all 15794
imp 15795 89
+ 9408 5
= 15797 395
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
imp 15796 15802
imp 15803 89
imp 15804 3347
imp 15792 15805
+ 9420 17
= 15807 309
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
imp 8631 15812
imp 15813 89
= 7 8627
imp 15815 89
all 15816
imp 15817 89
+ 9420 5
= 15819 309
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 15818 15824
imp 15825 89
imp 15826 104
imp 15814 15827
all 15828
= 617 400
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
imp 615 15834
imp 15835 89
= 629 400
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 628 15841
imp 15842 89
imp 15843 104
imp 15836 15844
all 15845
all 15846
spec 641 127 1800
spec 15847 237 15848
spec 15829 5 15849
spec 15806 1 15850
+ 8601 5
= 395 15852
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
imp 15796 15857
imp 15858 89
imp 15859 15804
+ 9442 5
= 15861 309
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 1075 15866
imp 15867 89
imp 1084 15868
all 15869
= 400 244
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 242 15875
imp 15876 89
= 644 400
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 242 15882
imp 15883 89
imp 15877 15884
all 15885
all 15886
spec 655 127 1800
spec 15887 112 15888
spec 15870 17 15889
spec 15860 5 15890
mp 671 15891 1800
mp 15784 15851 15892
spec 15860 1 15890
mp 683 15894 1800
mp 15357 15893 15895
intro 15896
intro 15897
gen 15898
gen 15899
gen 15900
gen 15901
gen 15902
mp 690 15776 15903
intro 15904
mp 250 1800 15407
intro 15906
dne 15907
mp 242 1800 15908
spec 15779 1 1800
= 15420 1
subst 15911 244 127 9165 15427
mp 645 15910 15912
intro 15913
mp 15781 1800 15914
intro 15915
gen 15916
mp 247 9155 15917
intro 15918
dne 15919
mp 648 15909 15920
intro 15921
intro 15922
gen 15923
gen 15924
gen 15925
gen 15926
mp 656 15905 15927
intro 15928
imp 602 89
all 15930
= 598 15565
= 9784 5253
= 127 112
imp 15933 15934
= 5232 13
= 252 5
imp 15936 15937
all 15938
spec 46 112 1800
spec 15939 17 15940
spec 15935 421 15941
+ 13017 127
= 15943 1
= 395 1
+ 12556 112
+ 13017 112
= 15946 15947
= 330 531
imp 15949 89
all 15950
imp 15951 89
= 563 748
imp 15953 89
all 15954
imp 15955 89
+ 532 112
= 15957 395
+ 12556 127
= 15959 395
imp 15960 204
imp 15958 15961
imp 15956 15962
= 1557 1846
imp 15964 89
all 15965
imp 15966 89
+ 1449 127
= 15968 309
* 748 1
+ 15970 252
= 15971 309
imp 15972 204
imp 15969 15973
imp 15967 15974
all 15975
= 1933 2038
imp 15977 89
all 15978
imp 15979 89
+ 1992 252
= 15981 400
* 1846 1
+ 15983 17
= 15984 400
imp 15985 204
imp 15982 15986
imp 15980 15987
all 15988
all 15989
= 563 2080
imp 15991 89
all 15992
imp 15993 89
+ 2485 112
= 15995 511
* 2038 1
+ 15997 17
= 15998 511
imp 15999 204
imp 15996 16000
imp 15994 16001
all 16002
all 16003
all 16004
= 598 1509
= 601 1509
imp 16007 204
imp 16006 16008
imp 597 16009
all 16010
all 16011
all 16012
all 16013
spec 610 252 1800
spec 16014 127 16015
spec 16005 17 16016
spec 15990 112 16017
spec 15976 1 16018
spec 15963 5 16019
mp 15952 16020 1800
mp 602 16021 1800
mp 599 16022 1800
mp 108 3424 16023
= 1557 748
imp 16025 89
all 16026
imp 16027 89
= 15943 395
= 15946 395
imp 16030 451
imp 16029 16031
imp 16028 16032
= 1933 1846
imp 16034 89
all 16035
imp 16036 89
+ 1449 252
= 16038 309
+ 15970 127
= 16040 309
imp 16041 204
imp 16039 16042
imp 16037 16043
all 16044
= 1847 2038
imp 16046 89
all 16047
imp 16048 89
+ 1992 395
= 16050 400
imp 16051 15986
imp 16049 16052
all 16053
all 16054
spec 16005 112 16016
spec 16055 17 16056
spec 16045 5 16057
spec 16033 1 16058
mp 597 16059 1800
mp 599 16060 1800
mp 602 16061 1800
mp 204 16024 16062
subst 5140 5 1 16063 5142
subst 2317 1 5 16064 2326
refl 15565
law 16066
subst 15948 5 1 16065 16067
= 1 15957
refl 601
law 16070
subst 16069 601 252 1800 16071
subst 15945 601 15565 16068 16072
subst 15944 252 15565 16073 1800
mp 15932 15942 16074
mp 5780 1800 16075
intro 16076
gen 16077
mp 15931 1800 16078
intro 16079
dne 16080
mp 37 1800 16081
intro 16082
gen 16083
mp 620 1800 16084
intro 16085
dne 16086
intro 16087
mp 633 1800 1800
intro 16089
intro 16090
mp 635 1800 16091
intro 16092
dne 16093
mp 633 16088 16094
intro 16095
mp 635 1800 15642
intro 16097
dne 16098
mp 628 16096 16099
intro 16100
mp 636 16101 1800
intro 16102
mp 621 1800 1800
intro 16104
intro 16105
mp 623 1800 16106
intro 16107
dne 16108
mp 621 16103 16109
intro 16110
mp 615 1800 1800
intro 16112
intro 16113
mp 623 1800 16114
intro 16115
dne 16116
mp 615 16111 16117
intro 16118
mp 624 16119 1800
intro 16120
intro 16121
gen 16122
gen 16123
gen 16124
gen 16125
mp 642 15929 16126
intro 16127
s 15943
+ 16129 1
= 16130 15943
imp 16131 89
all 16132
imp 16133 89
spec 181 598 1800
+ 15957 1
= 16136 15943
imp 16137 89
all 16138
imp 16139 89
= 16130 15957
imp 16141 89
all 16142
imp 16143 89
+ 15235 252
s 16145
+ 16146 1
+ 14765 127
= 16147 16148
imp 16149 89
all 16150
imp 16151 89
+ 16148 1
= 16153 5
imp 16154 89
all 16155
imp 16156 89
= 16147 5
imp 16158 89
all 16159
imp 16160 89
imp 16157 16161
imp 16152 16162
* 1846 127
+ 16164 395
s 16165
+ 16166 1
= 16167 17
imp 16168 89
all 16169
imp 16170 89
= 16167 5
imp 16172 89
all 16173
imp 16174 89
imp 108 16175
imp 16171 16176
all 16177
s 598
spec 125 16179 1800
spec 16178 601 16180
spec 16163 598 16181
+ 13017 531
+ 16183 1
= 16184 15957
imp 16185 89
all 16186
imp 16187 89
= 16130 16183
imp 16189 89
all 16190
imp 16191 89
+ 15235 748
= 16147 16193
imp 16194 89
all 16195
imp 16196 89
+ 16193 1
= 16198 5
imp 16199 89
all 16200
imp 16201 89
imp 16202 16161
imp 16197 16203
spec 16178 15601 16180
spec 16204 601 16205
+ 13017 420
+ 16207 1
= 16208 16183
imp 16209 89
all 16210
imp 16211 89
= 16130 16207
imp 16213 89
all 16214
imp 16215 89
+ 15235 531
= 16147 16217
imp 16218 89
all 16219
imp 16220 89
+ 16217 1
= 16222 5
imp 16223 89
all 16224
imp 16225 89
imp 16226 16161
imp 16221 16227
+ 421 329
spec 16178 16229 16180
spec 16228 15601 16230
= 16179 16229
= 16129 1
imp 16233 16161
spec 110 16179 1800
spec 16234 16229 16235
= 1 16207
addS 421 112
law 16238
refl 16229
law 16240
subst 16237 16229 16179 16239 16241
mp 16232 16236 16242
mp 16216 16231 16243
+ 13017 1
= 16245 13017
imp 16246 89
all 16247
imp 16248 89
+ 15235 1
= 16250 15235
imp 16251 89
all 16252
imp 16253 89
+ 15235 5
= 16222 16255
imp 16256 89
all 16257
imp 16258 89
imp 2249 16259
imp 16254 16260
+ 16164 1
= 16262 16164
imp 16263 89
all 16264
imp 16265 89
+ 16164 17
+ 16267 1
+ 16164 5
= 16268 16269
imp 16270 89
all 16271
imp 16272 89
imp 108 16273
imp 16266 16274
all 16275
+ 7593 1
= 16277 112
imp 16278 89
all 16279
imp 16280 89
+ 7593 17
+ 16282 1
= 16283 135
imp 16284 89
all 16285
imp 16286 89
imp 108 16287
imp 16281 16288
all 16289
all 16290
spec 144 421 1800
spec 16291 421 16292
spec 16276 329 16293
spec 16261 420 16294
spec 92 421 1800
mp 16249 16295 16296
mp 597 16297 1800
mp 16212 16244 16298
mp 16192 16206 16299
+ 532 1
= 16301 15957
imp 16302 89
all 16303
imp 16304 89
= 16184 532
imp 16306 89
all 16307
imp 16308 89
= 16198 14765
imp 16310 89
all 16311
imp 16312 89
= 14766 5
imp 16314 89
all 16315
imp 16316 89
imp 16317 16202
imp 16313 16318
+ 16164 1846
+ 16320 1
= 16321 17
imp 16322 89
all 16323
imp 16324 89
= 16321 5
imp 16326 89
all 16327
imp 16328 89
imp 108 16329
imp 16325 16330
all 16331
spec 125 15601 1800
spec 16332 600 16333
spec 16319 601 16334
* 531 168
+ 16336 1
= 16337 532
imp 16338 89
all 16339
imp 16340 89
= 16184 16336
imp 16342 89
all 16343
imp 16344 89
* 748 329
= 16198 16346
imp 16347 89
all 16348
imp 16349 89
+ 16346 1
= 16351 5
imp 16352 89
all 16353
imp 16354 89
imp 16355 16202
imp 16350 16356
spec 16332 15597 16333
spec 16357 600 16358
= 15601 15597
= 16183 1
imp 16361 16202
spec 110 15601 1800
spec 16362 15597 16363
= 1 16336
mulS 420 5
law 16366
refl 15597
law 16368
subst 16365 15597 15601 16367 16369
mp 16360 16364 16370
mp 16345 16359 16371
= 16351 1449
imp 16373 89
all 16374
imp 16375 89
imp 1764 16376
imp 15234 16377
= 1847 1846
imp 16379 89
all 16380
imp 16381 89
= 14775 1992
imp 16383 89
all 16384
imp 16385 89
imp 108 16386
imp 16382 16387
all 16388
= 2039 112
imp 16390 89
all 16391
imp 16392 89
* 2038 17
+ 16394 1
= 16395 148
imp 16396 89
all 16397
imp 16398 89
imp 108 16399
imp 16393 16400
all 16401
all 16402
spec 157 420 1800
spec 16403 420 16404
spec 16389 6 16405
spec 16378 1 16406
mp 15230 16407 15268
mp 186 16408 1800
mp 16341 16372 16409
mp 16309 16335 16410
= 601 601
spec 16303 17 1800
mp 16412 16413 16071
intro 16414
mp 16305 16411 16415
mp 16188 16300 16416
mp 16144 16182 16417
= 601 598
= 15957 1
imp 16420 16157
spec 110 601 1800
spec 16421 598 16422
= 1 15943
refl 598
law 16425
subst 16424 598 252 1800 16426
subst 16420 252 598 16427 1800
mp 16419 16423 16428
mp 16140 16418 16429
mp 16134 16135 16430
intro 16431
imp 204 89
spec 485 5 3183
mp 16433 16434 1800
mp 186 16432 16435
intro 16436
dne 16437
intro 16438
intro 16439
intro 16440
gen 16441
gen 16442
gen 16443
gen 16444
gen 16445
gen 16446
mp 611 16128 16447
intro 16448
imp 3686 1253
imp 1500 16450
spec 6179 112 6180
spec 16451 51 16452
mp 495 16453 1800
mp 503 16454 1800
mp 1653 6174 16455
intro 16456
dne 16457
intro 16458
mp 504 1800 16459
= 113 0
imp 16461 89
all 16462
imp 16463 89
imp 1117 308
imp 945 16465
spec 3117 17 3118
spec 16466 0 16467
mp 499 16468 1800
imp 15673 1117
spec 110 17 1800
spec 16470 0 16471
mp 505 16472 1800
mp 16464 16469 16473
mp 1302 6201 16474
intro 16475
dne 16476
intro 16477
mp 506 1800 16478
spec 574 1 1800
mp 456 8557 1800
intro 16481
mp 459 6808 16482
intro 16483
mp 462 16480 16484
intro 16485
intro 16486
intro 16487
mp 578 16479 16488
intro 16489
mp 581 16460 16490
intro 16491
intro 16492
intro 16493
intro 16494
intro 16495
intro 16496
gen 16497
gen 16498
gen 16499
gen 16500
mp 593 16449 16501
intro 16502
mp 186 1800 16435
intro 16504
dne 16505
intro 16506
gen 16507
gen 16508
mp 491 16503 16509
intro 16510
imp 2317 89
spec 209 5 11651
imp 912 451
spec 206 5 1800
spec 16514 1 16515
mp 200 16516 1800
mp 204 16513 16517
spec 14161 1 14162
subst 2317 1 5 1800 2326
mp 104 16519 16520
mp 108 1800 16521
intro 16522
mp 16512 16518 16523
intro 16524
gen 16525
gen 16526
mp 487 16511 16527
intro 16528
imp 97 483
spec 175 0 1800
spec 16530 1 16531
mp 97 16532 2919
gen 16533
mp 484 16529 16534
intro 16535
mp 470 1800 1800
intro 16537
intro 16538
mp 472 1800 16539
intro 16540
dne 16541
mp 467 1800 1800
intro 16543
intro 16544
mp 469 16542 16545
intro 16546
dne 16547
mp 383 16548 1800
mp 387 16549 1800
intro 16550
intro 16551
intro 16552
gen 16553
gen 16554
gen 16555
mp 479 16536 16556
intro 16557
imp 709 276
imp 16559 89
imp 16560 89
imp 232 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
= 7 7093
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
imp 308 16574
imp 16575 89
imp 16576 89
imp 16569 16577
imp 16578 89
spec 366 51 1800
spec 287 5 1800
mp 16569 1800 16581
= 1 7093
refl 218
law 16584
subst 16583 218 5 11241 16585
subst 186 5 218 16586 1800
mp 16573 8452 16587
intro 16588
mp 16576 16582 16589
intro 16590
mp 16579 16580 16591
intro 16592
intro 16593
intro 16594
mp 370 3403 16595
intro 16596
mp 373 6173 16597
intro 16598
intro 16599
gen 16600
gen 16601
mp 379 16558 16602
intro 16603
= 51 225
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
imp 223 16609
imp 16610 89
= 51 244
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 242 16616
imp 16617 89
s 452
+ 16619 1
= 16620 258
imp 16621 89
all 16622
imp 16623 89
+ 263 452
= 51 16625
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 16624 16630
imp 16631 89
imp 16618 16632
imp 236 16633
all 16634
all 16635
imp 16611 89
imp 16636 16637
imp 16638 89
imp 16639 89
imp 16611 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
spec 285 51 1800
s 11945
= 217 16647
imp 16648 89
all 16649
imp 16650 89
* 1 16647
+ 16652 51
= 51 16653
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
imp 16651 16658
imp 16659 89
* 168 51
s 16661
= 7 16662
imp 16663 89
all 16664
imp 16665 89
* 1 16662
+ 16667 5
= 51 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 16666 16673
imp 16674 89
+ 14619 1
* 256 51
s 16677
= 16676 16678
imp 16679 89
all 16680
imp 16681 89
* 1 16678
+ 16683 355
= 51 16684
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 16682 16689
imp 16690 89
imp 16675 16691
imp 236 16692
all 16693
all 16694
imp 16660 89
imp 16695 16696
imp 16697 89
imp 16698 89
imp 16660 16699
imp 16700 89
spec 16643 51 1800
+ 216 0
= 16703 16647
spec 16649 0 1800
= 16703 1
+ 51 51
= 1 16647
= 16647 1
= 1 16707
= 16707 1
+ 51 0
s 16712
= 16713 193
add0 51
law 16715
refl 16713
law 16717
subst 16714 16712 51 16716 16718
addS 51 0
law 16720
subst 16711 16713 216 16719 16721
refl 16707
law 16723
subst 16710 16707 216 16722 16724
= 16647 193
refl 16647
law 16727
subst 16726 11945 51 11960 16728
subst 16709 216 16707 16725 16729
subst 16708 16647 16707 16730 16728
+ 16707 0
add0 16707
law 16733
= 16703 12414
refl 16703
law 16736
subst 16735 216 16707 16725 16737
subst 16706 16732 16707 16734 16738
subst 16706 16707 16647 16731 16739
mp 16704 16705 16740
intro 16741
mp 16651 1800 16742
* 0 16647
+ 16744 51
= 51 16745
spec 16655 0 1800
= 1 16745
= 16745 1
+ 0 51
spec 3 51 1800
= 16745 12409
= 16744 1
* 0 16707
spec 49 16707 1800
= 16744 48
refl 16744
law 16757
subst 16756 16647 16707 16730 16758
subst 16753 16754 0 16755 16759
refl 16745
law 16761
subst 16752 16744 0 16760 16762
subst 16749 16750 51 16751 16763
subst 16748 16745 51 16764 16762
mp 16746 16747 16765
intro 16766
mp 16657 16743 16767
intro 16768
mp 16660 1800 16769
mp 16695 1800 8552
mp 16660 16771 16769
intro 16772
mp 16698 16770 16773
intro 16774
mp 16701 16702 16775
intro 16776
mp 16645 16646 16777
intro 16778
gen 16779
mp 288 16604 16780
intro 16781
spec 8540 1 8541
spec 11423 5 16783
spec 7416 1 7417
mp 108 16785 1800
mp 187 16786 1800
mp 186 16784 16787
mp 204 16788 1800
mp 8530 8531 16789
intro 16790
dne 16791
intro 16792
intro 16793
gen 16794
gen 16795
mp 215 16782 16796
intro 16797
spec 838 1 1800
+ 420 5
= 16800 1
= 1 133
refl 135
law 16803
subst 16802 135 17 1800 16804
subst 2191 17 135 16805 2193
= 16800 128
+ 51 5253
+ 112 193
+ 127 6
= 1 16810
= 16810 1
+ 127 9996
= 16813 1
+ 51 5306
= 16815 304
spec 10226 1 10227
refl 5285
law 16818
subst 16816 113 5253 16817 16819
+ 127 304
+ 51 128
= 16821 16822
spec 10238 51 10239
spec 16823 1 16824
subst 16814 5285 16808 16820 16825
= 16810 128
refl 16809
law 16828
subst 16827 193 304 12428 16829
subst 16812 5284 16808 16826 16830
subst 16811 16809 16808 16831 16829
+ 5226 1
+ 5282 5
= 16834 1
+ 5282 1
= 16836 16822
spec 11820 112 11821
spec 16837 1 16838
subst 16835 5285 16808 16820 16839
= 16800 13
refl 330
law 16842
subst 16841 329 5226 10828 16843
subst 16801 16833 16808 16840 16844
subst 16801 16808 16809 16832 16845
subst 16807 193 5 6085 16846
subst 16801 135 17 16806 16847
mp 1579 16799 16848
intro 16849
mp 840 1800 16850
intro 16851
gen 16852
mp 196 6057 16853
intro 16854
dne 16855
mp 1582 1800 16856
intro 16857
= 112 113
subst 16859 0 1 4327 4974
subst 15673 25 5 1800 16860
mp 37 1800 16861
intro 16862
dne 16863
mp 1582 1800 16864
intro 16865
mp 192 16858 16866
intro 16867
dne 16868
mp 1582 1800 16869
intro 16870
gen 16871
mp 107 1800 16872
intro 16873
dne 16874
intro 16875
intro 16876
gen 16877
gen 16878
mp 211 16798 16879
intro 16880
= 8 168
imp 16882 89
all 16883
imp 16884 89
imp 488 16885
all 16886
imp 206 16887
all 16888
imp 97 89
imp 16890 1306
all 16891
ind 206
mp 97 1800 2919
intro 16894
dne 16895
intro 16896
gen 16897
mp 16892 16893 16898
= 25 329
imp 16900 89
all 16901
imp 16902 89
spec 175 1 1800
spec 174 17 16904
imp 6112 562
spec 16906 1 1800
= 563 6
imp 16908 89
all 16909
imp 16910 89
imp 1117 16911
spec 175 17 1800
spec 16912 1 16913
mp 121 16914 1800
subst 1586 193 5 6085 16915
mp 1582 1800 16916
intro 16917
mp 912 16907 16918
mp 451 16905 16919
subst 6369 193 5 6085 16920
mp 16903 1800 16921
intro 16922
gen 16923
mp 196 6057 16924
intro 16925
dne 16926
mp 16885 1800 16927
intro 16928
spec 97 6 1800
subst 1263 0 1 4327 16930
mp 16885 1800 16931
intro 16932
mp 192 16929 16933
intro 16934
dne 16935
intro 16936
gen 16937
intro 16938
gen 16939
mp 16889 16899 16940
mp 207 16881 16941
intro 16942
imp 3318 89
imp 3320 89
all 16945
imp 16946 89
imp 16944 16947
imp 198 16948
all 16949
imp 297 89
imp 3394 89
all 16952
imp 16953 89
imp 16951 16954
ind 198
mp 297 1800 2291
intro 16957
dne 16958
intro 16959
mp 16955 16956 16960
= 193 193
spec 16945 1 1800
refl 193
law 16964
mp 16962 16963 16965
intro 16966
intro 16967
intro 16968
gen 16969
mp 16950 16961 16970
mp 199 16943 16971
intro 16972
mp 186 16784 1800
spec 110 1 1800
spec 109 5 16975
subst 5140 5 1 1800 5142
mp 2317 16976 16977
mp 204 16974 16978
mp 8530 8531 16979
intro 16980
intro 16981
gen 16982
gen 16983
mp 190 16973 16984
intro 16985
nz 1
law 16987
+ 5 193
= 16989 12384
+ 1 6
= 16991 12414
imp 16992 1254
+ 1 168
= 16994 13
= 168 5
imp 16995 16996
all 16997
spec 46 193 1800
spec 16998 0 16999
spec 16993 5 17000
+ 17 6
= 17002 1
= 1 4967
refl 12384
law 17005
subst 17004 12384 5 12388 17006
subst 12364 5 12384 17007 1800
+ 17 9996
= 17009 1
+ 17 304
= 17011 12373
spec 10080 51 10081
spec 17012 1 17013
subst 17010 11283 12361 12371 17014
= 17002 25
refl 16989
law 17017
subst 17016 193 304 12428 17018
subst 17003 11282 12361 17015 17019
subst 17003 12361 7 12403 17020
subst 17003 7 12384 17008 17021
mp 16990 17001 17022
mp 3318 16988 17023
mp 89 1800 17024
intro 17025
gen 17026
mp 179 1800 17027
intro 17028
dne 17029
intro 17030
gen 17031
mp 182 16986 17032
intro 17033
spec 14270 1 1800
+ 329 5
= 17036 193
= 1 135
refl 25
law 17039
subst 17038 25 5 1800 17040
subst 5140 5 25 17041 5142
= 17036 1
+ 51 42
s 25
s 135
= 1 17046
= 17046 1
+ 42 51
+ 5 112
+ 17050 51
= 17051 1
+ 1 5224
spec 11284 17 11286
+ 1 5252
+ 5 5257
= 17056 8
refl 17055
law 17058
subst 17057 5252 5224 5256 17059
+ 17050 1
= 17061 10078
spec 22 17 9780
spec 17062 51 17063
subst 17052 17055 17053 17060 17064
subst 17052 17053 17044 17054 17065
s 42
= 1 17051
+ 42 0
s 17069
+ 17050 0
s 17071
= 17072 193
add0 42
law 17074
refl 17070
law 17076
subst 17073 17069 42 17075 17077
addS 42 0
law 17079
subst 17052 17070 17067 17078 17080
refl 17049
law 17082
subst 17068 17049 17067 17081 17083
= 17046 193
spec 5254 1 5255
refl 17045
law 17087
subst 17085 25 42 17086 17088
subst 17048 17067 17049 17084 17089
subst 17048 17049 17044 17066 17090
subst 17047 17045 17044 17091 17088
+ 5226 5
= 17093 1
+ 51 135
= 17095 304
refl 12373
law 17097
subst 17096 25 42 17086 17098
= 16833 5285
spec 11820 17 11821
spec 17100 1 17101
subst 17094 12373 17044 17099 17102
= 17036 13
refl 169
law 17105
subst 17104 168 5224 5272 17106
subst 17043 12372 17044 17103 17107
subst 17043 17044 17045 17092 17108
subst 17037 25 5 17042 17109
mp 170 17035 17110
intro 17111
mp 14272 1800 17112
intro 17113
gen 17114
mp 107 1800 17115
intro 17116
dne 17117
intro 17118
gen 17119
gen 17120
mp 176 17034 17121
intro 17122
spec 130 1 1800
+ 113 5
= 17125 18
= 5307 113
= 5306 112
imp 17127 17128
= 7993 8
= 7992 5
imp 17130 17131
all 17132
spec 40 113 1800
spec 17133 17 17134
spec 17129 5 17135
+ 5306 17
= 17137 1
+ 1 17050
+ 133 5
= 1 17140
= 17140 1
+ 5219 5
= 17143 1
+ 5 5253
spec 32 112 10096
+ 17 5306
= 17147 25
refl 10078
law 17149
subst 17148 113 5253 16817 17150
+ 5219 1
+ 17 128
= 17152 17153
spec 9738 112 9739
spec 17154 1 17155
subst 17144 10078 17145 17151 17156
subst 17144 17145 17139 17146 17157
= 17140 13
spec 10226 5 10227
refl 159
law 17161
subst 17159 135 17050 17160 17162
subst 17142 17061 17139 17158 17163
subst 17141 159 17139 17164 17162
+ 5253 5
+ 5 127
+ 17167 17
= 17168 1
+ 1 135
+ 5 133
= 17171 8
refl 17170
law 17173
subst 17172 135 17050 17160 17174
+ 17167 1
= 17176 5288
spec 22 112 9780
spec 17177 5 17178
subst 17169 17170 17139 17175 17179
= 17137 42
refl 17125
law 17182
subst 17181 113 5253 16817 17183
subst 17138 17166 17139 17180 17184
subst 17138 17139 159 17165 17185
subst 17138 159 18 1800 17186
mp 17126 17136 17187
mp 114 17124 17188
intro 17189
mp 132 1800 17190
intro 17191
gen 17192
mp 162 1800 17193
intro 17194
dne 17195
intro 17196
gen 17197
gen 17198
gen 17199
mp 167 17123 17200
intro 17201
= 14689 146
imp 17203 89
all 17204
imp 17205 89
= 14701 1403
imp 17207 89
all 17208
imp 17209 89
+ 355 4349
+ 1403 17211
= 17212 146
spec 17208 17211 1800
+ 6928 64
+ 5066 17215
= 17216 798
= 1 9626
refl 1037
law 17219
subst 17218 1037 127 1800 17220
subst 9162 127 1037 17221 9164
* 9626 5
+ 6928 17223
+ 5066 17224
* 9626 1
= 17225 17226
= 1 5306
refl 113
law 17229
subst 17228 113 17 1800 17230
subst 2191 17 113 17231 2193
= 17225 1
+ 355 1219
+ 3891 17234
+ 64 17235
* 1037 113
* 9626 5306
= 1 17238
= 17238 1
+ 5 252
* 17241 5253
+ 17 395
* 17243 17167
= 17244 1
+ 64 355
+ 3891 1219
+ 17246 17247
+ 1307 6928
+ 691 6836
+ 17249 17250
= 17251 1
+ 355 17247
+ 64 17253
+ 6928 17250
+ 1307 17255
= 17256 10491
+ 6928 3867
+ 691 11805
= 17258 17259
spec 12836 3891 12837
spec 17260 1219 17261
refl 17254
law 17263
subst 17257 17253 17235 17262 17264
+ 17249 1
+ 1307 11805
= 17266 17267
spec 10601 355 10602
spec 17268 17247 17269
subst 17252 17254 17236 17265 17270
* 5 5253
* 252 5253
+ 17272 17273
* 17 17167
* 395 17167
+ 17275 17276
= 17277 1
+ 17246 17273
+ 17249 17276
= 17280 17266
= 17276 1
+ 4354 1403
+ 10303 5066
= 17284 1
+ 3891 1403
+ 691 5066
= 17287 3867
spec 10310 112 10311
refl 17286
law 17290
subst 17288 1403 1219 17289 17291
+ 1 5066
= 17284 17293
refl 17283
law 17295
subst 17294 4354 3891 10312 17296
subst 17285 17286 17247 17292 17297
* 395 8
+ 10303 10309
= 17299 17300
* 309 8
* 309 5
+ 17303 12980
= 17302 17304
all 17305
spec 74 252 1800
spec 17306 1 17307
spec 17301 112 17308
subst 17282 17283 17247 17298 17309
refl 17279
law 17311
subst 17281 17273 17247 17310 17312
+ 1 17276
= 17277 17314
= 17275 1
+ 59 355
+ 69 6928
= 17318 12673
refl 17317
law 17320
subst 17319 59 64 11865 17321
spec 9849 1 9850
spec 72 112 17323
subst 17316 17317 17246 17322 17324
refl 17274
law 17326
subst 17315 17272 17246 17325 17327
subst 17278 17279 17248 17313 17328
* 17243 1
+ 70 10309
= 17330 17331
* 135 1
+ 882 59
= 17333 17334
all 17335
spec 80 5 1800
spec 17336 252 17337
spec 17332 5253 17338
subst 17245 17274 17248 17329 17339
subst 17245 17248 17236 17271 17340
* 17241 113
* 17243 5306
= 17343 17330
refl 17342
law 17345
subst 17344 113 5253 16817 17346
* 1 5306
= 17238 17348
spec 9941 5 9942
refl 17237
law 17351
subst 17349 1037 17241 17350 17352
subst 17240 17342 17242 17347 17353
subst 17240 17242 17236 17341 17354
subst 17239 17237 17236 17355 17352
+ 3891 355
+ 64 17357
+ 1219 17358
+ 691 6928
+ 1307 17360
+ 6836 17361
= 17362 1
+ 1219 17357
+ 64 17364
+ 6836 17360
+ 1307 17366
= 17367 10491
= 17366 1
+ 1219 355
+ 3891 17370
+ 6836 6928
+ 691 17372
= 17373 3867
+ 6836 1
+ 1 6836
= 17375 17376
spec 15 1219 1800
spec 17377 355 17378
refl 17371
law 17380
subst 17374 17370 17234 17379 17381
+ 6836 3867
+ 691 17375
= 17383 17384
+ 6863 8
+ 6863 1
+ 5 17387
= 17386 17388
all 17389
spec 34 1219 1800
spec 17390 3891 17391
spec 17385 355 17392
subst 17369 17371 17235 17382 17393
refl 17365
law 17395
subst 17368 17364 17235 17394 17396
+ 6836 10491
+ 1307 17375
= 17398 17399
spec 17390 64 17391
spec 17400 17357 17401
subst 17363 17365 17236 17397 17402
* 1037 1
+ 355 17404
+ 1219 17405
+ 6836 17224
= 17407 17375
= 17224 1
+ 64 3891
+ 355 17410
+ 1307 691
+ 6928 17412
= 17413 1
+ 355 3891
+ 64 17415
+ 6928 691
+ 1307 17417
= 17418 10491
spec 12674 3891 12675
refl 17416
law 17421
subst 17419 17415 17357 17420 17422
+ 6928 10491
= 17424 17267
spec 12836 64 12837
spec 17425 3891 17426
subst 17414 17416 17358 17423 17427
= 17224 11805
= 17223 1
* 17241 1
* 17243 5
= 17432 1
+ 59 4354
+ 69 10303
= 17435 1
+ 64 4354
+ 1307 10303
= 17438 10491
refl 17437
law 17440
subst 17439 4354 3891 10312 17441
= 17435 10316
refl 17434
law 17444
subst 17443 59 64 11865 17445
subst 17436 17437 17410 17442 17446
spec 17332 1 17338
subst 17433 17434 17410 17447 17448
= 17223 64
refl 17404
law 17451
subst 17450 1037 17241 17350 17452
subst 17430 17431 17410 17449 17453
refl 17405
law 17455
subst 17429 17404 17410 17454 17456
subst 17409 17411 17358 17428 17457
refl 17406
law 17459
subst 17408 17405 17358 17458 17460
+ 1 17224
= 17225 17462
+ 1403 17405
refl 17464
law 17465
subst 17463 1403 1219 17289 17466
subst 17233 17406 17359 17461 17467
subst 17233 17359 17236 17403 17468
subst 17233 17236 17237 17356 17469
subst 17227 113 17 17232 17470
subst 17217 1037 127 17222 17471
mp 17213 17214 17472
intro 17473
mp 17210 1800 17474
intro 17475
gen 17476
mp 116 1800 17477
intro 17478
dne 17479
mp 17206 1800 17480
intro 17481
gen 17482
mp 131 1800 17483
intro 17484
dne 17485
intro 17486
intro 17487
gen 17488
gen 17489
gen 17490
gen 17491
mp 158 17202 17492
intro 17493
+ 5216 1
= 17495 133
imp 17496 89
all 17497
imp 17498 89
+ 1406 1
= 17500 5216
imp 17501 89
all 17502
imp 17503 89
+ 5216 8
= 17505 133
spec 17502 8 1800
+ 1406 18
= 17508 5253
+ 9626 1
= 17508 17510
= 17508 1
+ 5 5279
+ 1 17513
+ 1037 113
+ 9626 5306
= 1 17516
= 17516 1
+ 17241 5253
+ 17243 17167
= 17520 1
+ 1 5279
+ 5 17522
spec 32 5279 10096
+ 252 5253
+ 5 17525
+ 395 17167
+ 17 17527
= 17528 25
= 17527 1
+ 1 5216
+ 5 1406
= 17532 8
spec 9941 112 9942
refl 17531
law 17535
subst 17533 5216 5279 17534 17536
+ 309 8
+ 5 2450
= 17538 17539
all 17540
spec 34 252 1800
spec 17541 1 17542
spec 5244 112 17543
subst 17530 17531 17522 17537 17544
refl 17526
law 17546
subst 17529 17525 17522 17545 17547
+ 17243 1
+ 17 2369
= 17549 17550
spec 9738 252 9739
spec 17551 5253 17552
subst 17521 17526 17523 17548 17553
subst 17521 17523 17514 17524 17554
+ 17241 113
+ 17243 5306
= 17557 17549
refl 17556
law 17559
subst 17558 113 5253 16817 17560
+ 1 5306
= 17516 17562
refl 17515
law 17564
subst 17563 1037 17241 17350 17565
subst 17518 17556 17519 17561 17566
subst 17518 17519 17514 17555 17567
subst 17517 17515 17514 17568 17565
+ 5279 13
+ 127 395
+ 17571 9790
= 17572 1
+ 1 17241
+ 112 17574
+ 5 17243
+ 127 17576
= 17577 1
+ 112 17241
+ 1 17579
+ 127 17243
+ 5 17581
= 17582 8
+ 127 25
= 17584 17153
spec 10238 5 10239
spec 17585 252 17586
refl 17580
law 17588
subst 17583 17579 17513 17587 17589
spec 5289 17241 10246
subst 17578 17580 17514 17590 17591
+ 252 13
+ 112 17593
+ 395 9790
+ 127 17595
= 17596 128
= 17595 1
+ 1 1037
+ 5 9626
= 17600 8
refl 17599
law 17602
subst 17601 1037 17241 17350 17603
spec 5244 5 17543
subst 17598 17599 17574 17604 17605
refl 17594
law 17607
subst 17597 17593 17574 17606 17608
+ 17571 1
+ 127 2369
= 17610 17611
+ 1037 1
= 17613 10235
all 17614
spec 23 112 1800
spec 17615 252 17616
spec 17612 13 17617
subst 17573 17594 17575 17609 17618
subst 17573 17575 17514 17592 17619
+ 5279 8
+ 17571 18
= 17622 17610
refl 17621
law 17624
subst 17623 8 13 10038 17625
+ 1 18
= 17508 17627
refl 17505
law 17629
subst 17628 5216 5279 17534 17630
subst 17512 17621 17570 17626 17631
subst 17512 17570 17514 17620 17632
subst 17512 17514 17515 17569 17633
subst 17511 113 17 17232 17634
subst 17509 1037 127 17222 17635
mp 17506 17507 17636
intro 17637
mp 17504 1800 17638
intro 17639
gen 17640
mp 116 1800 17641
intro 17642
dne 17643
mp 17499 1800 17644
intro 17645
gen 17646
mp 131 1800 17647
intro 17648
dne 17649
intro 17650
intro 17651
gen 17652
gen 17653
gen 17654
gen 17655
mp 145 17494 17656
intro 17657
= 5287 17
spec 14184 8 1800
+ 252 18
= 17661 1
= 17661 13
= 1 7992
subst 17664 5306 112 1800 8122
refl 112
law 17666
subst 11611 112 5306 17665 17667
+ 1 17167
+ 7992 5
= 1 17670
= 17670 1
+ 8286 5
= 17673 1
+ 5 9784
spec 32 127 10096
+ 17 1037
= 17677 25
spec 5233 1 5234
refl 5288
law 17680
subst 17678 128 9784 17679 17681
+ 8286 1
+ 17 1501
= 17683 17684
spec 9738 127 9739
spec 17685 1 17686
subst 17674 5288 17675 17682 17687
subst 17674 17675 17669 17676 17688
= 17670 13
spec 5233 5 5234
refl 5307
law 17692
subst 17690 5306 17167 17691 17693
subst 17672 17176 17669 17689 17694
subst 17671 5307 17669 17695 17693
+ 127 13
+ 252 9790
= 17698 1
+ 5 7992
= 17700 8
refl 17562
law 17702
subst 17701 5306 17167 17691 17703
spec 5245 1 5246
spec 10237 5 17705
subst 17699 17562 17669 17704 17706
= 17661 1501
refl 5287
law 17709
subst 17708 8 13 10038 17710
subst 17662 17697 17669 17707 17711
subst 17662 17669 5307 17696 17712
subst 17663 5306 112 17668 17713
subst 17662 113 17 17232 17714
mp 17659 17660 17715
intro 17716
mp 14186 1800 17717
intro 17718
gen 17719
mp 116 1800 17720
intro 17721
dne 17722
mp 2941 1800 17723
intro 17724
gen 17725
mp 116 1800 17726
intro 17727
dne 17728
intro 17729
intro 17730
gen 17731
gen 17732
gen 17733
mp 126 17658 17734
intro 17735
= 12384 1
spec 106 0 1800
= 4967 1
subst 17739 5 1 1800 12388
mp 17737 17738 17740
intro 17741
intro 17742
gen 17743
gen 17744
mp 111 17736 17745
intro 17746
= 12409 193
spec 100 51 1800
= 1 6
subst 17750 193 304 12428 16965
subst 12413 304 193 17751 12411
mp 17748 17749 17752
intro 17753
gen 17754
mp 103 17747 17755
intro 17756
spec 95 1 1800
spec 3 1 1800
mp 3 17758 17759
intro 17760
gen 17761
mp 98 17757 17762
intro 17763
= 12414 1
spec 90 0 1800
mp 17765 17766 12418
intro 17767
gen 17768
mp 93 17764 17769
intro 17770
* 69 193
* 5 193
* 17 17773
= 17772 17774
imp 84 17775
all 17776
* 59 0
* 1 0
* 5 17779
= 17778 17780
ind 84
* 69 0
= 17783 1
* 5 0
= 6029 70
= 1 17785
mul0 1
law 17788
refl 17779
law 17790
subst 17787 17779 0 17789 17791
refl 17785
law 17793
subst 17786 0 17779 17792 17794
= 1 6029
mul0 5
law 17797
subst 17796 17785 0 17798 17794
subst 2282 17785 17780 17795 17799
mul0 59
law 17801
subst 17784 0 17780 17800 17802
mp 17781 17782 17803
* 934 6
= 17805 1
+ 82 69
* 934 5
+ 17808 934
= 17809 1
+ 83 69
+ 13088 934
= 17812 1
+ 59 5
* 17 17814
+ 69 17
* 112 17816
= 17817 882
* 17 6
= 1 17819
mulS 5 1
law 17821
refl 17773
law 17823
subst 17820 17773 17814 17822 17824
refl 17815
law 17826
subst 17818 17814 17773 17825 17827
= 1 17817
+ 69 1
* 112 17830
+ 13088 882
= 17831 17832
spec 10667 59 10668
spec 17833 5 17834
subst 17829 17815 17811 17835 17827
subst 17813 17815 17774 17828 17836
= 17809 12170
refl 17807
law 17839
subst 17838 82 83 1800 17840
subst 17810 17811 17774 17837 17841
mulS 69 1
law 17843
subst 17806 17807 17774 17842 17844
intro 17845
gen 17846
mp 17777 17804 17847
gen 17848
gen 17849
mp 87 17771 17850
intro 17851
+ 112 17
* 17853 5
= 17854 1
* 1 18
* 5 17853
= 17857 1
+ 5901 64
+ 355 1307
= 17860 1
+ 70 64
+ 148 1307
= 17863 5978
spec 66 1 1800
spec 65 5 17865
refl 17862
law 17867
subst 17864 64 59 17866 17868
+ 1 1307
= 17860 17870
spec 65 17 17865
refl 17859
law 17873
subst 17871 5901 70 17872 17874
subst 17861 17862 77 17869 17875
* 5 113
+ 355 59
= 17877 17878
spec 73 17 9885
spec 17879 5 17880
subst 17858 17859 77 17876 17881
* 17853 1
* 1 17853
= 17883 17884
spec 66 18 1800
spec 17885 1 17886
subst 17855 17856 77 17882 17887
gen 17888
gen 17889
gen 17890
mp 81 17852 17891
intro 17892
* 17 16989
* 17 193
+ 69 17895
= 17894 17896
imp 72 17897
all 17898
* 5 12414
+ 59 17785
= 17900 17901
ind 72
* 17 12384
= 17904 1
= 69 1
+ 59 0
+ 69 0
= 17908 17830
refl 17907
law 17910
subst 17909 0 17785 17799 17911
= 1 17908
add0 59
law 17914
subst 17913 17907 59 17915 17911
subst 17906 17907 17901 17912 17916
= 17904 70
refl 17900
law 17919
subst 17918 12414 1 12418 17920
subst 17905 59 17901 17917 17921
mp 17902 17903 17922
* 112 17002
= 17924 1
* 17 9
s 18
* 112 17927
= 17928 1
+ 68 17
* 112 18
+ 17931 112
= 17932 1
+ 71 17
+ 934 148
+ 17935 112
= 17936 1
+ 70 17
+ 69 17938
+ 148 112
+ 934 17940
+ 934 1
= 17941 17942
* 112 6
= 1 17944
mulS 17 1
law 17946
refl 17895
law 17948
subst 17945 17895 17938 17947 17949
refl 17939
law 17951
subst 17943 17938 17895 17950 17952
+ 17935 1
+ 934 5978
= 17954 17955
+ 4856 5
+ 17957 1
+ 4856 8
= 17958 17959
all 17960
spec 23 69 1800
spec 17961 70 17962
spec 17956 17 17963
subst 17937 17939 17896 17953 17964
= 17932 5253
refl 17930
law 17967
subst 17966 68 71 1800 17968
subst 17933 17934 17896 17965 17969
mulS 17 8
law 17971
subst 17929 17930 17896 17970 17972
= 17924 882
addS 5 1
law 17975
refl 17894
law 17977
subst 17974 16989 9 17976 17978
subst 17925 17926 17896 17973 17979
intro 17980
gen 17981
mp 17899 17923 17982
gen 17983
gen 17984
mp 75 17893 17985
intro 17986
= 17773 15344
imp 65 17988
all 17989
= 17779 48
ind 65
= 17785 1
* 0 5
= 1 17994
spec 49 1 1800
refl 48
law 17997
subst 17995 48 0 17996 17998
subst 17993 0 48 17999 17789
mp 17991 17992 18000
= 17819 1
= 17816 1
+ 64 5
* 6 17
= 1 18005
spec 62 1 1800
spec 61 5 18007
refl 15344
law 18009
subst 18006 15344 18004 18008 18010
= 17816 42
refl 17814
law 18013
subst 18012 59 64 1800 18014
subst 18003 18004 15344 18011 18015
subst 18002 17814 15344 18016 17822
intro 18017
gen 18018
mp 17990 18001 18019
gen 18020
mp 67 17987 18021
intro 18022
* 6 193
+ 17773 193
= 18024 18025
imp 61 18026
all 18027
+ 17779 0
= 15485 18029
ind 61
= 15489 1
+ 17785 0
= 1 18033
add0 17779
law 18035
refl 18029
law 18037
subst 18034 18029 17779 18036 18038
subst 2282 17779 18029 18039 17792
subst 18032 0 18029 18040 15493
mp 18030 18031 18041
* 168 6
= 18043 1
+ 12638 168
= 18045 1
+ 60 6
+ 69 5
+ 18048 168
= 18049 1
+ 60 5
s 18051
+ 18048 17
s 18053
= 18054 1
+ 17814 1
s 18056
+ 17816 5
s 18058
= 18059 1
+ 17814 193
+ 17816 6
= 18062 16991
refl 18061
law 18064
subst 18063 17814 17773 17825 18065
= 1 18062
addS 17814 1
law 18068
subst 18067 18061 18057 18069 18065
subst 18060 18061 18025 18066 18070
= 18054 193
+ 18048 1
+ 17830 5
= 18073 18074
+ 1020 1
+ 17942 5
= 18076 18077
all 18078
spec 29 59 1800
spec 18079 1 18080
spec 18075 5 18081
refl 18052
law 18083
subst 18072 18051 18056 18082 18084
subst 18055 18057 18025 18071 18085
addS 60 5
law 18087
subst 18050 18052 18025 18086 18088
= 18045 16994
subst 18090 58 60 1800 15613
subst 18046 18047 18025 18089 18091
mulS 6 1
law 18093
subst 18044 15611 18025 18092 18094
intro 18095
gen 18096
mp 18028 18042 18097
gen 18098
mp 63 18023 18099
intro 18100
* 51 193
= 18102 193
imp 56 18103
all 18104
* 51 0
= 18106 0
ind 56
mul0 51
law 18109
mp 18107 18108 18110
* 51 6
= 18112 1
+ 55 51
+ 218 51
= 18115 1
+ 55 0
s 18117
+ 218 0
s 18119
= 18120 1
subst 14459 55 1 1800 14461
= 18120 193
add0 55
law 18124
refl 18118
law 18126
subst 18123 18117 55 18125 18127
subst 18121 14452 193 18122 18128
addS 55 0
law 18130
subst 18116 18118 193 18129 18131
mulS 51 1
law 18133
subst 18113 18114 193 18132 18134
intro 18135
gen 18136
mp 18105 18111 18137
mp 57 18101 18138
intro 18139
= 9832 1
+ 17779 1
+ 17785 5
= 18143 1
= 18143 13
refl 18142
law 18146
subst 18145 17779 0 17789 18147
subst 18144 2 1 17759 18148
mulS 1 0
law 18150
subst 18141 18142 1 18149 18151
gen 18152
mp 54 18140 18153
intro 18154
* 0 193
= 18156 0
imp 49 18157
all 18158
* 0 0
= 18160 0
ind 49
mul0 0
law 18163
mp 18161 18162 18164
* 0 6
= 18166 1
+ 48 0
+ 17994 0
= 18169 1
add0 48
law 18171
subst 18170 48 0 1800 18172
mulS 0 1
law 18174
subst 18167 18168 0 18173 18175
intro 18176
gen 18177
mp 18159 18165 18178
mp 50 18155 18179
intro 18180
= 113 25
imp 18182 5780
= 128 8
= 127 5
imp 18184 18185
all 18186
spec 40 17 1800
spec 18187 5 18188
spec 18183 1 18189
= 135 1
= 17050 1
spec 14 5 12410
subst 18192 13 8 18193 1800
subst 18191 42 8 18194 17086
mp 36 18190 18195
intro 18196
gen 18197
gen 18198
gen 18199
mp 47 18181 18200
intro 18201
+ 17 193
= 18203 16989
imp 18204 37
imp 38 18205
all 18206
= 12384 12414
imp 18208 104
ind 38
subst 17739 12414 1 12418 1800
subst 3347 12384 1 18211 17007
intro 18212
mp 18209 18210 18213
= 17045 9
inj 25 8
law 18216
+ 112 6
= 18218 1
subst 18219 16989 9 17976 1800
= 1 18218
addS 17 1
law 18222
refl 18203
law 18224
subst 18221 18203 17045 18223 18225
subst 17048 18203 9 18220 18226
mp 18215 18217 18227
mp 36 1800 18228
intro 18229
intro 18230
gen 18231
mp 18207 18214 18232
gen 18233
gen 18234
mp 41 18202 18235
intro 18236
+ 112 18
= 18238 1
+ 17853 5
= 18240 1
+ 9790 1
+ 17 112
+ 18243 1
= 18244 10518
spec 9738 17 9739
spec 18245 1 18246
= 18240 13
spec 5254 5 5255
refl 19
law 18250
subst 18248 18 9790 18249 18251
subst 18241 18242 31 18247 18252
= 1 18240
+ 17853 1
= 18255 10517
spec 5309 5 5310
spec 18256 1 18257
subst 18254 19 20 18258 18251
subst 18239 19 31 18253 18259
gen 18260
gen 18261
gen 18262
mp 35 18237 18263
intro 18264
+ 17 13
+ 135 17
= 1 18267
spec 5309 1 5310
spec 9737 5 18269
refl 26
law 18271
subst 18268 26 18266 18270 18272
= 18238 113
refl 20
law 18275
subst 18274 8 13 10038 18276
subst 18239 18266 26 18273 18277
subst 18241 20 26 18278 18258
gen 18279
gen 18280
gen 18281
mp 30 18265 18282
intro 18283
+ 18 193
+ 17 16989
= 18285 18286
imp 21 18287
all 18288
+ 8 0
+ 5 12414
= 18290 18291
ind 21
+ 18 0
= 18294 1
= 18 25
= 1 12384
refl 12414
law 18298
subst 18297 12414 1 12418 18299
refl 8
law 18301
subst 18296 1 12414 18300 18302
add0 8
law 18304
subst 18295 8 18291 18303 18305
mp 18292 18293 18306
+ 17853 6
= 18308 1
s 19
s 18240
= 18311 1
s 20
s 18238
= 18314 1
+ 17 9
+ 112 17927
= 18317 113
= 1 17002
subst 18319 16989 9 17976 17018
refl 18316
law 18321
subst 18318 9 16989 18320 18322
= 1 18317
addS 17 8
law 18325
subst 18324 18316 18313 18326 18322
subst 18315 18316 18286 18323 18327
= 18311 193
refl 18310
law 18330
subst 18329 19 20 1800 18331
subst 18312 18313 18286 18328 18332
addS 18 1
law 18334
subst 18309 18310 18286 18333 18335
intro 18336
gen 18337
mp 18289 18307 18338
gen 18339
gen 18340
mp 24 18284 18341
intro 18342
= 16989 12356
imp 14 18344
all 18345
= 12414 2
ind 14
+ 0 5
= 1 18349
refl 2
law 18351
subst 18350 2 1 17759 18352
subst 17737 1 2 18353 12418
mp 18347 18348 18354
= 17927 1
s 13
= 1 12359
spec 11 1 1800
spec 10 5 18359
subst 18358 12356 18357 18360 12430
= 17927 193
refl 9
law 18363
subst 18362 8 13 1800 18364
subst 18356 18357 12356 18361 18365
subst 17003 9 12356 18366 17976
intro 18367
gen 18368
mp 18346 18355 18369
gen 18370
mp 16 18343 18371
intro 18372
+ 6 193
s 16989
= 18374 18375
imp 10 18376
all 18377
+ 193 0
= 18379 12415
ind 10
+ 6 0
= 18382 1
subst 3320 1 12414 18300 16965
add0 193
law 18385
subst 18383 193 12415 18384 18386
mp 18380 18381 18387
+ 168 6
= 18389 1
s 7
s 12362
= 18392 1
s 9
s 17927
= 18395 193
refl 18394
law 18397
subst 18396 9 16989 18320 18398
= 18392 193
refl 18391
law 18401
subst 18400 7 9 1800 18402
subst 18393 18394 18375 18399 18403
addS 6 1
law 18405
subst 18390 18391 18375 18404 18406
intro 18407
gen 18408
mp 18378 18388 18409
gen 18410
mp 12 18373 18411
intro 18412
+ 0 193
= 18414 193
imp 3 18415
all 18416
+ 0 0
= 18418 0
ind 3
add0 0
law 18421
mp 18419 18420 18422
+ 0 6
= 18424 1
s 2
s 18349
= 18427 193
refl 18426
law 18429
subst 18428 2 1 1800 18430
addS 0 1
law 18432
subst 18425 18426 193 18431 18433
intro 18434
gen 18435
mp 18417 18423 18436
mp 4 18413 18437"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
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
    (link Peanis.Theory.pa target part9.rest 11 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((n0 = 0) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (n4 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ n3))))) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((n0 = 0) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (n4 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ n3))))) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ (((n0 = 0) → False) → (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = (n4 * (Nat.succ (Nat.succ 0)))))))))))) → (n2 = (Nat.succ n3)))))) → (∃ n3 : Nat, ((n2 + n3) = n1)))) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)))) → (∀ n2 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ (((n0 = 0) → False) → (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = (n4 * (Nat.succ (Nat.succ 0)))))))))))) → (n2 = (Nat.succ n3)))))) → (∃ n3 : Nat, ((n2 + n3) = n1)))))))) :=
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
