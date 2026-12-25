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
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
z
= 9 10
= 3 10
imp 11 12
imp 11 5
s 10
s 15
+ 16 1
= 17 15
imp 18 5
all 19
imp 20 5
= 1 10
imp 21 22
v n4
= 24 10
imp 25 22
= 17 16
imp 27 5
all 28
imp 29 5
+ 15 1
v n5
= 31 32
imp 33 5
all 34
imp 35 5
* 15 3
s 37
= 17 38
imp 39 5
all 40
imp 41 5
* 1 38
+ 43 15
= 0 44
imp 45 5
all 46
imp 47 5
imp 48 5
imp 42 49
imp 50 5
s 0
+ 52 1
v n6
= 53 54
imp 55 5
all 56
imp 57 5
s 3
+ 59 1
* 52 9
s 61
= 60 62
imp 63 5
all 64
imp 65 5
* 1 62
+ 67 3
= 24 68
imp 69 5
all 70
imp 71 5
imp 72 5
imp 66 73
imp 74 5
* 3 16
s 76
+ 77 1
s 52
* 79 9
s 80
= 78 81
imp 82 5
all 83
imp 84 5
* 1 81
+ 86 76
= 24 87
imp 88 5
all 89
imp 90 5
imp 91 5
imp 85 92
imp 93 5
imp 75 94
imp 58 95
all 96
all 97
s 9
+ 99 1
s 24
* 101 3
s 102
= 100 103
imp 104 5
all 105
imp 106 5
* 1 103
+ 108 9
= 0 109
imp 110 5
all 111
imp 112 5
imp 113 5
imp 107 114
imp 115 5
imp 116 5
imp 98 117
imp 118 5
imp 119 5
imp 51 120
imp 121 5
imp 122 5
all 123
imp 124 5
imp 125 5
all 126
imp 127 5
+ 3 1
= 129 54
imp 130 5
all 131
imp 132 5
s 54
+ 134 1
= 135 76
imp 136 5
all 137
imp 138 5
imp 139 5
imp 133 140
imp 141 5
imp 142 5
imp 128 143
imp 144 5
imp 145 5
all 146
imp 147 5
imp 36 148
imp 30 149
imp 150 5
imp 26 151
imp 152 5
imp 153 5
imp 23 154
imp 155 5
s 1
= 0 157
imp 156 158
all 159
imp 14 160
imp 161 5
imp 13 162
imp 163 5
= 0 10
imp 165 22
imp 165 5
imp 11 22
= 31 24
imp 169 5
all 170
imp 171 5
= 129 32
imp 173 5
all 174
imp 175 5
s 32
+ 177 1
= 178 76
imp 179 5
all 180
imp 181 5
imp 182 5
imp 176 183
imp 184 5
imp 185 5
imp 128 186
imp 187 5
imp 188 5
all 189
imp 190 5
imp 172 191
imp 30 192
imp 193 5
imp 168 194
imp 195 5
imp 196 5
imp 23 197
imp 198 5
= 3 157
imp 199 200
all 201
imp 167 202
imp 203 5
imp 166 204
imp 205 5
imp 206 8
imp 164 207
all 208
all 209
imp 8 210
all 211
all 212"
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
imp 831 89
all 1338
imp 1339 89
all 1340
all 1341
= 70 5
imp 1343 89
all 1344
imp 1345 89
imp 192 108
imp 1346 1347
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
imp 558 1346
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
imp 1394 562
imp 956 1606
imp 1578 1607
imp 945 1608
imp 1500 1609
all 1610
all 1611
all 1612
all 1613
all 1614
imp 1306 191
all 1616
imp 473 191
imp 391 1618
all 1619
all 1620
all 1621
all 1609
all 1623
all 1624
all 1625
all 1626
imp 296 191
imp 297 191
= 304 355
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1306 1634
imp 1635 89
imp 1636 89
imp 831 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1302 1642
imp 303 1643
imp 1644 89
imp 1629 1645
imp 1646 89
imp 1647 89
imp 1628 1648
imp 1649 89
imp 1650 191
all 1651
all 1652
imp 1505 393
imp 1507 393
imp 510 1525
all 1656
all 1657
imp 1658 547
imp 1659 89
imp 1660 89
imp 232 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 1565
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 945 1674
imp 1500 1675
imp 1676 89
imp 1655 1677
imp 1678 89
imp 1679 89
imp 1654 1680
imp 1681 89
imp 1505 191
imp 505 191
imp 399 1525
all 1685
all 1686
imp 1687 436
imp 1688 89
imp 1689 89
imp 232 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
= 563 691
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 562 1703
imp 1704 89
imp 1705 89
imp 1698 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 499 1711
imp 1500 1712
imp 1713 89
imp 1684 1714
imp 1715 89
imp 1716 89
imp 1683 1717
imp 1718 89
imp 1719 108
imp 1682 1720
imp 132 1721
all 1722
all 1723
all 1724
all 1725
all 1726
imp 1507 89
hyp
= 217 51
imp 1730 89
all 1731
imp 1732 89
imp 1733 191
= 127 0
imp 1735 191
= 217 216
imp 1737 89
all 1738
imp 1739 89
* 5 216
s 1741
+ 1742 1
= 1743 258
imp 1744 89
all 1745
imp 1746 89
+ 263 1741
= 127 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1747 1753
imp 1754 89
imp 251 1755
imp 399 1756
all 1757
all 1758
imp 1759 436
imp 1760 89
imp 1761 89
imp 232 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
= 8 395
imp 1771 89
all 1772
imp 1773 89
+ 748 1
= 1775 1741
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 89
imp 1770 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1487 1788
imp 1740 1789
imp 1790 89
imp 1736 1791
imp 1792 89
imp 1793 89
imp 1734 1794
imp 1795 89
imp 1796 89
all 1797
= 330 1741
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 451 1803
imp 1804 89
imp 1805 89
imp 1770 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 387 1811
imp 1740 1812
imp 1813 89
imp 394 1814
imp 1815 89
imp 1816 89
imp 1734 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
spec 1336 216 1729
spec 1822 112 1823
= 128 168
imp 1825 89
all 1826
imp 1827 89
= 1501 329
imp 1829 89
all 1830
imp 1831 89
= 330 5
imp 1833 89
all 1834
imp 1835 89
= 1501 5
imp 1837 89
all 1838
imp 1839 89
imp 1836 1840
imp 1832 1841
+ 395 1
= 1843 17
imp 1844 89
all 1845
imp 1846 89
= 1843 5
imp 1848 89
all 1849
imp 1850 89
imp 108 1851
imp 1847 1852
all 1853
spec 125 112 1729
spec 1854 6 1855
spec 1842 17 1856
= 112 6
= 127 1
imp 1859 1840
spec 110 112 1729
spec 1860 6 1861
imp 1733 393
= 252 0
imp 1864 393
= 304 395
imp 1866 89
all 1867
imp 1868 89
imp 510 1756
all 1870
all 1871
imp 1872 547
imp 1873 89
imp 1874 89
imp 232 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 8 309
imp 1884 89
all 1885
imp 1886 89
s 309
+ 1888 1
= 1889 1741
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
imp 1896 89
imp 1883 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1869 1902
imp 1740 1903
imp 1904 89
imp 1865 1905
imp 1906 89
imp 1907 89
imp 1863 1908
imp 1909 89
= 395 0
imp 1911 191
= 304 309
imp 1913 89
all 1914
imp 1915 89
= 8 400
imp 1917 89
all 1918
imp 1919 89
s 400
+ 1921 1
= 1922 1741
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
imp 1929 89
imp 1770 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1916 1935
imp 1740 1936
imp 1937 89
imp 1912 1938
imp 1939 89
imp 1940 89
imp 1734 1941
imp 1942 89
= 127 193
imp 1943 1944
imp 1864 89
imp 1864 1507
all 1945
imp 1946 1948
imp 1949 89
imp 1947 1950
mp 1949 1729 1729
intro 1952
intro 1953
mp 1951 1729 1954
intro 1955
dne 1956
mp 1946 1957 1729
spec 1945 5 1958
mp 1910 1959 1729
mp 1858 1862 1960
mp 1828 1857 1961
= 330 168
imp 1963 89
all 1964
imp 1965 89
imp 186 1836
imp 1966 1967
= 563 17
imp 1969 89
all 1970
imp 1971 89
imp 108 1586
imp 1972 1973
all 1974
spec 125 6 1729
spec 1975 193 1976
spec 1968 17 1977
= 330 6
imp 1979 89
all 1980
imp 1981 89
imp 121 1982
spec 175 5 1729
spec 1983 1 1984
= 1843 252
imp 1986 89
all 1987
imp 1988 89
+ 309 1
= 1990 395
imp 1991 89
all 1992
imp 1993 89
imp 1733 505
imp 1911 505
imp 1445 1756
all 1997
all 1998
imp 1999 1541
imp 2000 89
imp 2001 89
imp 232 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 1930
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 1916 2015
imp 1740 2016
imp 2017 89
imp 1996 2018
imp 2019 89
imp 2020 89
imp 1995 2021
imp 2022 89
imp 1864 191
imp 1770 1897
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 1869 2029
imp 1740 2030
imp 2031 89
imp 2024 2032
imp 2033 89
imp 2034 89
imp 1734 2035
imp 2036 89
imp 2037 121
imp 2023 2038
imp 1994 2039
+ 400 1
= 2041 309
imp 2042 89
all 2043
imp 2044 89
= 309 0
imp 2046 393
= 304 400
imp 2048 89
all 2049
imp 2050 89
= 8 511
imp 2052 89
all 2053
imp 2054 89
s 511
+ 2056 1
= 2057 1741
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2055 2062
imp 2063 89
imp 2064 89
imp 1883 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2051 2070
imp 1740 2071
imp 2072 89
imp 2047 2073
imp 2074 89
imp 2075 89
imp 1863 2076
imp 2077 89
imp 1943 108
imp 2078 2079
imp 2045 2080
all 2081
+ 511 1
= 2083 112
imp 2084 89
all 2085
imp 2086 89
= 400 0
imp 2088 393
= 304 511
imp 2090 89
all 2091
imp 2092 89
= 8 1509
imp 2094 89
all 2095
imp 2096 89
s 1509
+ 2098 1
= 2099 1741
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2097 2104
imp 2105 89
imp 2106 89
imp 1883 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2093 2112
imp 1740 2113
imp 2114 89
imp 2089 2115
imp 2116 89
imp 2117 89
imp 1863 2118
imp 2119 89
= 563 1741
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 562 2125
imp 2126 89
imp 2127 89
imp 1770 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 499 2133
imp 1740 2134
imp 2135 89
imp 1684 2136
imp 2137 89
imp 2138 89
imp 1734 2139
imp 2140 89
imp 2141 108
imp 2120 2142
imp 2087 2143
all 2144
all 2145
= 1557 1741
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 1556 2151
imp 2152 89
imp 2153 89
imp 1883 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 945 2159
imp 1740 2160
imp 2161 89
imp 1655 2162
imp 2163 89
imp 2164 89
imp 1863 2165
imp 2166 89
imp 2167 2142
imp 132 2168
all 2169
all 2170
all 2171
spec 1726 216 1729
spec 2172 252 2173
spec 2146 127 2174
spec 2082 5 2175
spec 2040 1 2176
mp 1989 2177 1729
mp 1910 2178 1729
mp 1796 2179 1729
mp 108 1985 2180
mp 173 1978 2181
= 193 17
= 6 1
imp 2184 186
spec 110 193 1729
spec 2185 17 2186
= 1 112
= 112 193
imp 2037 2189
imp 1735 89
imp 1735 505
all 2190
imp 2191 2193
imp 2194 89
imp 2192 2195
mp 2194 1729 1729
intro 2197
intro 2198
mp 2196 1729 2199
intro 2200
dne 2201
= 0 127
= 0 1
imp 2204 89
imp 308 2205
spec 189 0 1729
spec 2206 127 2207
= 1990 5
imp 2209 89
all 2210
imp 2211 89
imp 2212 308
imp 1916 2213
imp 108 308
imp 387 2215
all 2216
spec 125 51 1729
spec 2217 252 2218
spec 2214 127 2219
= 0 252
imp 2221 89
= 2 395
imp 2223 89
all 2224
imp 2225 89
imp 2205 308
imp 97 2227
spec 210 0 1729
spec 2228 252 2229
spec 97 252 1729
mp 2226 2230 2231
refl 0
law 2233
subst 191 0 252 1729 2234
mp 1864 1729 2235
intro 2236
mp 2222 2232 2237
mp 1869 2220 2238
mp 1989 2239 1729
mp 1487 2208 2240
= 1 252
refl 127
law 2243
subst 2242 127 0 1729 2244
mp 2203 2241 2245
intro 2246
mp 2191 2202 2247
spec 2190 1 2248
mp 1796 2249 1729
refl 17
law 2251
subst 2188 17 193 2250 2252
mp 2183 2187 2253
mp 1000 2182 2254
mp 1201 1962 2255
mp 132 1729 2256
intro 2257
gen 2258
mp 1798 1824 2259
intro 2260
dne 2261
mp 117 1729 2262
intro 2263
gen 2264
mp 1798 1824 2265
intro 2266
dne 2267
mp 108 1729 2268
intro 2269
= 1 17
= 17 193
imp 1796 2272
all 2273
imp 1728 2274
imp 2275 89
imp 1655 2276
mp 1655 1729 1729
intro 2278
intro 2279
mp 2277 1729 2280
intro 2281
dne 2282
mp 1507 2283 1729
refl 5
law 2285
subst 2271 5 0 2284 2286
spec 97 1 1729
subst 204 0 5 2287 2288
mp 108 1729 2289
intro 2290
mp 1728 2270 2291
intro 2292
dne 2293
intro 2294
intro 2295
gen 2296
gen 2297
intro 2298
gen 2299
gen 2300
intro 2301
imp 1505 89
imp 1669 89
all 2304
v n11
* 5 2306
s 2307
+ 2308 1
= 2309 258
imp 2310 89
all 2311
imp 2312 89
+ 263 2307
= 127 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 251 2321
imp 399 2322
all 2323
all 2324
imp 2325 436
imp 2326 89
imp 2327 89
imp 232 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
spec 1341 127 1729
spec 2339 5 2340
= 1843 51
imp 2342 89
all 2343
imp 2344 89
imp 2345 393
= 217 395
imp 2347 89
all 2348
imp 2349 89
imp 510 2322
all 2351
all 2352
imp 2353 547
imp 2354 89
imp 2355 89
imp 232 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
= 1557 310
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 1556 2369
imp 2370 89
imp 2371 89
imp 2364 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 945 2377
imp 2350 2378
imp 2379 89
imp 1655 2380
imp 2381 89
imp 2382 89
imp 2346 2383
imp 2384 89
= 217 309
imp 2386 89
all 2387
imp 2388 89
= 1990 51
imp 2390 89
all 2391
imp 2392 89
imp 2393 505
v n12
* 5 2395
s 2396
+ 2397 1
= 2398 258
imp 2399 89
all 2400
imp 2401 89
+ 263 2396
= 127 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2402 2408
imp 2409 89
imp 251 2410
imp 1445 2411
all 2412
all 2413
imp 2414 1541
imp 2415 89
imp 2416 89
imp 232 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
= 1775 401
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 1774 2430
imp 2431 89
imp 2432 89
imp 2425 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 1487 2438
imp 2389 2439
imp 2440 89
imp 2192 2441
imp 2442 89
imp 2443 89
imp 2394 2444
imp 2445 89
imp 1445 2322
all 2447
all 2448
imp 2449 1541
imp 2450 89
imp 2451 89
imp 232 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 1556 132
imp 2460 2461
imp 2446 2462
imp 2389 2463
= 217 400
imp 2465 89
all 2466
imp 2467 89
= 2041 51
imp 2469 89
all 2470
imp 2471 89
imp 2472 1507
= 169 511
imp 2474 89
all 2475
imp 2476 89
v n13
* 5 2478
s 2479
+ 2480 1
= 2481 258
imp 2482 89
all 2483
imp 2484 89
+ 263 2479
= 127 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 251 2493
imp 2477 2494
all 2495
all 2496
* 1888 5
s 2498
= 330 2499
imp 2500 89
all 2501
imp 2502 89
* 1 2499
+ 2504 112
= 17 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2503 2510
imp 2511 89
imp 2512 89
imp 2497 2513
imp 2514 89
imp 2515 89
imp 232 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
= 1889 512
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 1887 2529
imp 2530 89
imp 2531 89
imp 2524 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 1869 2537
imp 2468 2538
imp 2539 89
imp 1947 2540
imp 2541 89
imp 2542 89
imp 2473 2543
imp 2544 89
imp 399 2411
all 2546
all 2547
imp 2548 436
imp 2549 89
imp 2550 89
imp 232 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
= 25 127
imp 2560 89
all 2561
imp 2562 89
imp 1774 2563
imp 2559 2564
imp 2545 2565
imp 2468 2566
all 2567
= 217 511
imp 2569 89
all 2570
imp 2571 89
= 2083 51
imp 2573 89
all 2574
imp 2575 89
imp 2576 505
v n14
* 5 2578
s 2579
+ 2580 1
= 2581 258
imp 2582 89
all 2583
imp 2584 89
+ 263 2579
= 127 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 251 2593
imp 1445 2594
all 2595
all 2596
imp 2597 1541
imp 2598 89
imp 2599 89
imp 232 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
= 1922 1510
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 1920 2613
imp 2614 89
imp 2615 89
imp 2608 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 1916 2621
imp 2572 2622
imp 2623 89
imp 1996 2624
imp 2625 89
imp 2626 89
imp 2577 2627
imp 2628 89
imp 399 2494
all 2630
all 2631
imp 2632 436
imp 2633 89
imp 2634 89
imp 232 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 1887 956
imp 2643 2644
imp 2629 2645
imp 2572 2646
all 2647
all 2648
= 217 1509
imp 2650 89
all 2651
imp 2652 89
+ 1509 1
= 2654 51
imp 2655 89
all 2656
imp 2657 89
imp 2658 505
v n15
* 5 2660
s 2661
+ 2662 1
= 2663 258
imp 2664 89
all 2665
imp 2666 89
+ 263 2661
= 127 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
imp 251 2675
imp 1445 2676
all 2677
all 2678
imp 2679 1541
imp 2680 89
imp 2681 89
imp 232 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
= 1557 2307
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 1556 2695
imp 2696 89
imp 2697 89
imp 2690 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 945 2703
imp 2653 2704
imp 2705 89
imp 1508 2706
imp 2707 89
imp 2708 89
imp 2659 2709
imp 2710 89
imp 399 2594
all 2712
all 2713
imp 2714 436
imp 2715 89
imp 2716 89
imp 232 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 1597
imp 2711 2726
imp 2653 2727
all 2728
all 2729
all 2730
spec 1604 252 1729
spec 2731 112 2732
spec 2649 5 2733
spec 2568 17 2734
spec 2464 1 2735
imp 2345 89
imp 2212 89
= 7 309
imp 2739 89
all 2740
imp 2741 89
imp 2738 2742
spec 486 252 1729
spec 2743 51 2744
mp 2737 2745 1729
mp 2350 2736 2746
mp 2385 2747 1729
mp 1669 2748 1729
= 1501 127
imp 2750 89
all 2751
imp 2752 89
= 25 395
imp 2754 89
all 2755
imp 2756 89
imp 1851 108
imp 2757 2758
spec 125 1 1729
spec 124 127 2760
spec 2759 112 2761
= 113 112
imp 2763 89
all 2764
imp 2765 89
imp 2345 505
= 1775 310
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 1774 2772
imp 2773 89
imp 2774 89
imp 2460 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 1487 2780
imp 2350 2781
imp 2782 89
imp 2192 2783
imp 2784 89
imp 2785 89
imp 2767 2786
imp 2787 89
imp 2393 1507
imp 2477 2411
all 2790
all 2791
imp 2792 2513
imp 2793 89
imp 2794 89
imp 232 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
= 1889 401
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 1887 2808
imp 2809 89
imp 2810 89
imp 2803 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 1869 2816
imp 2389 2817
imp 2818 89
imp 1947 2819
imp 2820 89
imp 2821 89
imp 2789 2822
imp 2823 89
= 128 127
imp 2825 89
all 2826
imp 2827 89
imp 2460 1774
imp 2828 2829
imp 2824 2830
imp 1869 2831
imp 2472 1735
imp 1911 1735
= 169 1509
imp 2835 89
all 2836
imp 2837 89
imp 2838 2494
all 2839
all 2840
* 1921 5
s 2842
= 330 2843
imp 2844 89
all 2845
imp 2846 89
* 1 2843
+ 2848 112
= 17 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2847 2854
imp 2855 89
imp 2856 89
imp 2841 2857
imp 2858 89
imp 2859 89
imp 232 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
= 1922 512
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 1920 2873
imp 2874 89
imp 2875 89
imp 2868 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 1916 2881
imp 2468 2882
imp 2883 89
imp 2834 2884
imp 2885 89
imp 2886 89
imp 2833 2887
imp 2888 89
= 25 252
imp 2890 89
all 2891
imp 2892 89
imp 2559 1887
imp 2893 2894
imp 2889 2895
imp 1916 2896
all 2897
imp 2046 505
= 2057 1510
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2055 2904
imp 2905 89
imp 2906 89
imp 2608 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2051 2912
imp 2572 2913
imp 2914 89
imp 2899 2915
imp 2916 89
imp 2917 89
imp 2577 2918
imp 2919 89
imp 2643 1920
imp 956 2921
imp 2920 2922
imp 2051 2923
all 2924
all 2925
imp 2725 562
imp 956 2927
imp 2711 2928
imp 945 2929
all 2930
all 2931
all 2932
spec 1626 252 1729
spec 2933 127 2934
spec 2926 17 2935
spec 2898 17 2936
spec 2832 1 2937
imp 2203 89
= 2 252
imp 2940 89
all 2941
imp 2942 89
spec 2228 127 2229
spec 97 127 1729
mp 2943 2944 2945
subst 191 0 127 1729 2234
mp 1735 1729 2947
intro 2948
mp 2939 2946 2949
mp 1487 2938 2950
mp 2788 2951 1729
spec 92 17 1729
mp 2766 2952 2953
mp 1669 2954 1729
mp 1556 2762 2955
mp 2753 2956 1729
mp 562 2749 2957
mp 117 1729 2958
intro 2959
gen 2960
mp 2305 2341 2961
intro 2962
dne 2963
mp 108 1729 2964
intro 2965
imp 2345 191
imp 2336 2775
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 1487 2972
imp 2350 2973
imp 2974 89
imp 1736 2975
imp 2976 89
imp 2977 89
imp 2967 2978
imp 2979 89
imp 2980 191
imp 2345 2981
imp 2393 191
= 330 401
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 451 2988
imp 2989 89
imp 2990 89
imp 2559 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 387 2996
imp 2389 2997
imp 2998 89
imp 394 2999
imp 3000 89
imp 3001 89
imp 2983 3002
imp 3003 89
imp 3004 191
imp 2393 3005
all 3006
spec 1621 127 1729
spec 3007 112 3008
spec 2982 5 3009
mp 1505 3010 1729
mp 1682 3011 1729
subst 2271 5 0 3012 2286
subst 204 0 5 3013 2288
mp 108 1729 3014
intro 3015
mp 2303 2966 3016
intro 3017
dne 3018
mp 108 1729 3019
intro 3020
imp 297 393
= 304 691
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 1306 3027
imp 3028 89
imp 3029 89
imp 1669 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 1302 3035
imp 1500 3036
imp 3037 89
imp 3022 3038
imp 3039 89
imp 3040 89
imp 1654 3041
imp 3042 89
= 304 310
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 1306 3048
imp 3049 89
imp 3050 89
imp 2336 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 1302 3056
imp 2350 3057
imp 3058 89
imp 1629 3059
imp 3060 89
imp 3061 89
imp 2967 3062
imp 3063 89
imp 3064 191
spec 1652 127 1729
spec 3065 5 3066
imp 191 505
= 169 310
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 204 3073
imp 3074 89
imp 3075 89
imp 2460 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 308 3081
imp 2350 3082
imp 3083 89
imp 3068 3084
imp 3085 89
imp 3086 89
imp 2767 3087
imp 3088 89
subst 3089 112 0 1729 1729
mp 3043 3067 3090
subst 2271 5 0 3091 2286
subst 204 0 5 3092 2288
mp 108 1729 3093
intro 3094
mp 1728 3021 3095
intro 3096
dne 3097
intro 3098
intro 3099
intro 3100
gen 3101
gen 3102
gen 3103
gen 3104
gen 3105
mp 1727 2302 3106
intro 3107
mp 1647 1729 1729
intro 3109
intro 3110
mp 1649 1729 3111
intro 3112
dne 3113
mp 1629 1729 1729
intro 3115
intro 3116
mp 1646 3114 3117
intro 3118
dne 3119
mp 297 3120 2234
intro 3121
gen 3122
gen 3123
mp 1653 3108 3124
intro 3125
imp 2345 1507
imp 1735 1507
imp 2477 2322
all 3129
all 3130
imp 3131 2513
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
imp 3142 2775
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 1487 3147
imp 2350 3148
imp 3149 89
imp 3128 3150
imp 3151 89
imp 3152 89
imp 3127 3153
imp 3154 89
= 113 127
imp 3156 89
all 3157
imp 3158 89
imp 1669 1556
imp 3159 3160
imp 3155 3161
imp 1487 3162
imp 2350 3163
imp 2393 1735
imp 1864 1735
imp 2838 2411
all 3167
all 3168
imp 3169 2857
imp 3170 89
imp 3171 89
imp 232 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 2811
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 1869 3185
imp 2389 3186
imp 3187 89
imp 3166 3188
imp 3189 89
imp 3190 89
imp 3165 3191
imp 3192 89
imp 2336 1774
imp 2893 3194
imp 3193 3195
imp 1869 3196
imp 2389 3197
all 3198
imp 2472 505
imp 1445 2494
all 3201
all 3202
imp 3203 1541
imp 3204 89
imp 3205 89
imp 232 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 2876
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 1916 3219
imp 2468 3220
imp 3221 89
imp 1996 3222
imp 3223 89
imp 3224 89
imp 3200 3225
imp 3226 89
imp 956 2894
imp 3227 3228
imp 1916 3229
imp 2468 3230
all 3231
all 3232
= 1557 1510
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 1556 3238
imp 3239 89
imp 3240 89
imp 2608 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 945 3246
imp 2572 3247
imp 3248 89
imp 1508 3249
imp 3250 89
imp 3251 89
imp 2577 3252
imp 3253 89
imp 2643 562
imp 956 3255
imp 3254 3256
imp 945 3257
imp 2572 3258
all 3259
all 3260
all 3261
spec 1614 127 1729
spec 3262 112 3263
spec 3233 17 3264
spec 3199 5 3265
spec 3164 1 3266
imp 1851 89
= 7 395
imp 3269 89
all 3270
imp 3271 89
imp 3268 3272
spec 486 127 1729
spec 3273 51 3274
mp 2303 3275 1729
mp 1500 3267 3276
mp 945 3277 1729
mp 1578 3278 1729
mp 956 3279 1729
mp 1394 3280 1729
mp 562 1729 3281
intro 3282
= 1 5
imp 236 527
all 3285
all 3286
imp 3287 343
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
imp 236 1525
all 3299
all 3300
imp 3301 343
imp 3302 89
imp 3303 89
imp 232 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 721
spec 723 127 1729
spec 3313 1 3314
imp 1069 1525
all 3316
all 3317
* 329 5
s 3319
= 563 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 127
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
imp 3333 89
imp 3318 3334
imp 3335 89
imp 3336 89
imp 232 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
= 25 0
imp 3346 89
all 3347
imp 3348 89
spec 1616 5 1729
spec 2982 17 3009
mp 1505 3351 1729
mp 1578 3352 1729
subst 121 17 0 3353 1729
mp 3349 3350 3354
subst 3345 5 0 3355 1729
mp 3298 3315 3356
refl 1
law 3358
subst 3284 1 51 3357 3359
subst 1556 51 1 3360 1729
mp 562 1729 3361
intro 3362
mp 2303 3283 3363
intro 3364
dne 3365
intro 3366
intro 3367
intro 3368
intro 3369
gen 3370
gen 3371
gen 3372
gen 3373
gen 3374
mp 1627 3126 3375
intro 3376
mp 392 1729 1729
intro 3378
intro 3379
mp 472 1729 3380
intro 3381
dne 3382
mp 391 3383 1729
intro 3384
intro 3385
gen 3386
gen 3387
gen 3388
mp 1622 3377 3389
intro 3390
spec 214 1 1729
spec 213 0 3392
mp 1306 3393 1729
mp 97 3394 2288
intro 3395
gen 3396
mp 1617 3391 3397
intro 3398
imp 2980 2972
imp 1487 3400
imp 2350 3401
imp 3004 2996
imp 387 3403
imp 2389 3404
all 3405
spec 478 127 1729
spec 3406 112 3407
spec 3402 17 3408
mp 1500 3409 1729
mp 945 3410 1729
mp 1578 3411 1729
= 128 17
imp 3413 89
all 3414
imp 3415 89
imp 108 1117
imp 3416 3417
all 3418
spec 125 5 1729
spec 3419 1 3420
spec 123 127 3421
imp 1658 1363
imp 3423 89
imp 3424 89
imp 232 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
= 128 252
imp 3434 89
all 3435
imp 3436 89
= 1557 1450
imp 3438 89
all 3439
imp 3440 89
+ 1455 252
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 3449 89
imp 2449 3450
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
imp 3142 121
imp 3461 3462
imp 3437 3463
imp 1916 3464
= 1501 395
imp 3466 89
all 3467
imp 3468 89
= 563 2499
imp 3470 89
all 3471
imp 3472 89
+ 2504 127
= 17 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3473 3479
imp 3480 89
imp 3481 89
imp 2792 3482
imp 3483 89
imp 3484 89
imp 232 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3180 108
imp 3493 3494
imp 3469 3495
imp 2051 3496
all 3497
= 1843 112
imp 3499 89
all 3500
imp 3501 89
= 563 2843
imp 3503 89
all 3504
imp 3505 89
+ 2848 127
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3506 3512
imp 3513 89
imp 3514 89
imp 2841 3515
imp 3516 89
imp 3517 89
imp 232 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 510 2494
all 3527
all 3528
imp 3529 547
imp 3530 89
imp 3531 89
imp 232 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 108
imp 3526 3541
imp 3502 3542
imp 2093 3543
all 3544
all 3545
= 304 1509
imp 3547 89
all 3548
imp 3549 89
imp 2597 1464
imp 3551 89
imp 3552 89
imp 232 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 510 2594
all 3562
all 3563
imp 3564 547
imp 3565 89
imp 3566 89
imp 232 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 108
imp 3561 3576
imp 132 3577
imp 3550 3578
all 3579
all 3580
all 3581
spec 1495 252 1729
spec 3582 17 3583
spec 3546 112 3584
spec 3498 5 3585
spec 3465 1 3586
= 304 216
imp 3588 89
all 3589
imp 3590 89
imp 1253 308
imp 3591 3592
spec 2217 216 2218
spec 3593 252 3594
spec 102 51 1729
mp 3591 3595 3596
mp 2350 3597 1729
mp 1869 3587 3598
mp 3159 3599 1729
mp 3433 3600 1729
mp 1552 3601 1729
mp 108 3422 3602
mp 1556 3603 1729
intro 3604
mp 1561 1729 1729
intro 3606
intro 3607
mp 1563 1729 3608
intro 3609
dne 3610
mp 1561 3605 3611
intro 3612
mp 1556 1729 1729
intro 3614
intro 3615
mp 1563 1729 3616
intro 3617
dne 3618
mp 1556 3613 3619
intro 3620
mp 1564 1729 1729
intro 3622
intro 3623
mp 1566 1729 3624
intro 3625
dne 3626
mp 1564 3621 3627
intro 3628
mp 1552 1729 1729
intro 3630
intro 3631
mp 1566 1729 3632
intro 3633
dne 3634
mp 1552 3629 3635
intro 3636
mp 1567 3637 1729
mp 2893 1729 3638
intro 3639
gen 3640
mp 1569 3412 3641
intro 3642
dne 3643
intro 3644
intro 3645
intro 3646
intro 3647
intro 3648
gen 3649
gen 3650
gen 3651
gen 3652
gen 3653
mp 1615 3399 3654
intro 3655
imp 1582 89
imp 1586 89
imp 3658 562
spec 490 17 1729
spec 3659 5 3660
= 563 127
imp 3662 89
all 3663
imp 3664 89
spec 181 112 1729
= 1557 17
imp 3667 89
all 3668
imp 3669 89
= 1557 5
imp 3671 89
all 3672
imp 3673 89
imp 108 3674
imp 3670 3675
= 1775 17
imp 3677 89
all 3678
imp 3679 89
= 1775 5
imp 3681 89
all 3682
imp 3683 89
imp 108 3684
imp 3680 3685
all 3686
spec 125 329 1729
spec 3687 1 3688
spec 3676 112 3689
imp 1669 3674
imp 840 3691
imp 3155 3692
imp 1487 3693
imp 2350 3694
imp 2336 3684
imp 3670 3696
imp 3193 3697
imp 1869 3698
imp 2389 3699
all 3700
= 1889 5
imp 3702 89
all 3703
imp 3704 89
imp 2559 3705
imp 1582 3706
imp 3227 3707
imp 1916 3708
imp 2468 3709
all 3710
all 3711
imp 2643 1586
imp 1582 3713
imp 3254 3714
imp 945 3715
imp 2572 3716
all 3717
all 3718
all 3719
spec 1595 127 1729
spec 3720 112 3721
spec 3712 17 3722
spec 3701 5 3723
spec 3695 1 3724
mp 1500 3725 1729
spec 2217 1 2218
spec 2216 112 3727
imp 1669 308
imp 2336 308
all 3730
spec 835 127 1729
spec 3593 127 3594
mp 3591 3733 3596
mp 1500 3734 1729
mp 1487 3732 3735
spec 3731 5 3736
spec 3729 1 3737
mp 1394 3738 1729
mp 308 3728 3739
mp 562 3740 1729
mp 945 3726 3741
mp 1578 3742 1729
mp 1582 3743 1729
mp 1394 3744 1729
mp 1586 3690 3745
mp 562 3746 1729
mp 3665 3666 3747
intro 3748
mp 3657 3661 3749
intro 3750
intro 3751
intro 3752
intro 3753
gen 3754
gen 3755
gen 3756
gen 3757
gen 3758
mp 1605 3656 3759
intro 3760
+ 691 1
= 3762 17
imp 3763 89
all 3764
imp 3765 89
* 17 309
= 1775 3767
imp 3768 89
all 3769
imp 3770 89
+ 3767 1
= 3772 5
imp 3773 89
all 3774
imp 3775 89
imp 3776 3684
imp 3771 3777
= 1889 17
imp 3779 89
all 3780
imp 3781 89
imp 108 3705
imp 3782 3783
all 3784
* 1 252
spec 125 420 1729
spec 3785 3786 3787
spec 3778 5 3788
mp 1561 3789 1729
= 169 1921
imp 3791 89
all 3792
imp 3793 89
imp 3794 1525
all 3795
all 3796
* 112 400
s 3798
+ 3799 1
s 748
* 3801 5
s 3802
= 3800 3803
imp 3804 89
all 3805
imp 3806 89
* 1 3803
+ 3808 3798
= 17 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3807 3814
imp 3815 89
imp 3816 89
imp 3797 3817
imp 3818 89
imp 3819 89
imp 232 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
= 1557 127
imp 3829 89
all 3830
imp 3831 89
= 169 2056
imp 3833 89
all 3834
imp 3835 89
imp 3836 2322
all 3837
all 3838
* 127 511
s 3840
+ 3841 1
s 1888
* 3843 5
s 3844
= 3842 3845
imp 3846 89
all 3847
imp 3848 89
* 1 3845
+ 3850 3840
= 17 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3849 3856
imp 3857 89
imp 3858 89
imp 3839 3859
imp 3860 89
imp 3861 89
imp 232 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 2460 3776
imp 3870 3871
imp 3832 3872
imp 1916 3873
= 1775 252
imp 3875 89
all 3876
imp 3877 89
= 169 2098
imp 3879 89
all 3880
imp 3881 89
imp 3882 2411
all 3883
all 3884
s 1921
* 3886 5
s 3887
= 563 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 127
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
imp 3901 89
imp 3885 3902
imp 3903 89
imp 3904 89
imp 232 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 2803 108
imp 3913 3914
imp 3878 3915
imp 2051 3916
all 3917
= 1889 112
imp 3919 89
all 3920
imp 3921 89
s 2306
= 169 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 2494
all 3928
all 3929
s 2056
* 3931 5
s 3932
= 563 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 127
= 17 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
imp 3946 89
imp 3930 3947
imp 3948 89
imp 3949 89
imp 232 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 3541
imp 3922 3959
imp 2093 3960
all 3961
all 3962
spec 3582 329 3583
spec 3963 17 3964
spec 3918 3786 3965
spec 3874 5 3966
mp 1869 3967 3598
mp 840 3968 1729
* 112 511
s 3970
+ 3971 1
= 3972 3845
imp 3973 89
all 3974
imp 3975 89
+ 3850 3970
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 3984 89
imp 3839 3985
imp 3986 89
imp 3987 89
imp 232 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3142 3996
imp 752 2411
all 3998
all 3999
* 112 1509
s 4001
+ 4002 1
= 4003 758
imp 4004 89
all 4005
imp 4006 89
+ 763 4001
= 17 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
imp 4015 89
imp 4000 4016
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
imp 2559 4027
all 4028
spec 1248 252 1729
spec 4029 112 4030
spec 3997 1 4031
mp 1552 4032 1729
mp 3828 3969 4033
mp 3433 4034 1729
mp 3766 3790 4035
intro 4036
mp 1561 4037 3611
intro 4038
mp 1556 4039 3619
intro 4040
mp 1564 4041 3627
intro 4042
mp 1552 4043 3635
intro 4044
mp 1567 4045 1729
mp 3670 1729 4046
intro 4047
gen 4048
mp 1569 3412 4049
intro 4050
dne 4051
intro 4052
intro 4053
intro 4054
intro 4055
intro 4056
gen 4057
gen 4058
gen 4059
gen 4060
gen 4061
mp 1596 3761 4062
intro 4063
= 882 5
imp 4065 89
all 4066
imp 4067 89
imp 192 121
imp 4068 4069
spec 1349 5 1729
spec 4070 1 4071
imp 2477 1525
all 4073
all 4074
= 1557 2499
imp 4076 89
all 4077
imp 4078 89
+ 2504 252
= 17 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4079 4085
imp 4086 89
imp 4087 89
imp 4075 4088
imp 4089 89
imp 4090 89
imp 232 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 1552 4068
imp 4099 4100
imp 2753 4101
imp 2838 2322
all 4103
all 4104
imp 4105 3515
imp 4106 89
imp 4107 89
imp 232 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 3142 1346
imp 4116 4117
imp 1989 4118
all 4119
= 1990 112
imp 4121 89
all 4122
imp 4123 89
= 169 2306
imp 4125 89
all 4126
imp 4127 89
imp 4128 2411
all 4129
all 4130
* 2056 5
s 4132
= 563 4133
imp 4134 89
all 4135
imp 4136 89
* 1 4133
+ 4138 127
= 17 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4137 4144
imp 4145 89
imp 4146 89
imp 4131 4147
imp 4148 89
imp 4149 89
imp 232 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 510 2411
all 4159
all 4160
imp 4161 547
imp 4162 89
imp 4163 89
imp 232 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 1346
imp 4158 4173
imp 4124 4174
all 4175
all 4176
imp 3203 1464
imp 4178 89
imp 4179 89
imp 232 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 3540 1346
imp 4188 4189
imp 132 4190
all 4191
all 4192
all 4193
spec 1482 127 1729
spec 4194 112 4195
spec 4177 17 4196
spec 4120 5 4197
spec 4102 1 4198
mp 132 4199 1729
mp 1475 4200 1729
mp 558 4201 1729
mp 1346 4072 4202
spec 2206 1 2207
imp 1552 308
mp 1487 3732 1729
spec 3731 17 4206
spec 4205 1 4207
mp 558 4208 1729
mp 308 4204 4209
subst 3284 1 0 1729 3359
mp 2204 4210 4211
intro 4212
mp 192 4203 4213
intro 4214
intro 4215
intro 4216
intro 4217
gen 4218
gen 4219
gen 4220
gen 4221
gen 4222
mp 1496 4064 4223
intro 4224
imp 2559 89
all 4226
imp 4227 89
spec 1341 252 1729
spec 4228 1 4229
* 127 1
= 4231 112
imp 4232 89
all 4233
imp 4234 89
* 252 1
= 4236 5
imp 4237 89
all 4238
imp 4239 89
imp 3131 4088
imp 4241 89
imp 4242 89
imp 232 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
* 395 112
s 4252
+ 4253 1
= 4254 2499
imp 4255 89
all 4256
imp 4257 89
+ 2504 4252
= 17 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 4266 89
imp 3131 4267
imp 4268 89
imp 4269 89
imp 232 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
* 309 127
s 4279
+ 4280 1
= 4281 2843
imp 4282 89
all 4283
imp 4284 89
+ 2848 4279
= 17 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 4293 89
imp 3169 4294
imp 4295 89
imp 4296 89
imp 232 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
* 127 5
= 4306 1
imp 3180 4307
imp 4305 4308
imp 4128 2494
all 4310
all 4311
imp 4312 4147
imp 4313 89
imp 4314 89
imp 232 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
= 330 4133
imp 4324 89
all 4325
imp 4326 89
+ 4138 112
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
imp 4335 89
imp 4312 4336
imp 4337 89
imp 4338 89
imp 232 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 104
imp 4323 4348
all 4349
imp 3564 1363
imp 4351 89
imp 4352 89
imp 232 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 3575 104
imp 4361 4362
all 4363
all 4364
spec 1379 395 1729
spec 4365 127 4366
spec 4350 882 4367
spec 4309 17 4368
imp 1069 2411
all 4370
all 4371
= 4281 3320
imp 4373 89
all 4374
imp 4375 89
+ 3325 4279
= 17 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
imp 4384 89
imp 4372 4385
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
+ 2306 309
= 169 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 2411
all 4402
all 4403
* 309 112
s 4405
+ 4406 1
+ 511 252
s 4408
* 4409 5
s 4410
= 4407 4411
imp 4412 89
all 4413
imp 4414 89
* 1 4411
+ 4416 4405
= 17 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
imp 4424 89
imp 4404 4425
imp 4426 89
imp 4427 89
imp 232 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4172 4436
+ 2395 395
= 169 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 2494
all 4443
all 4444
* 400 112
s 4446
+ 4447 1
+ 1509 127
s 4449
* 4450 5
s 4451
= 4448 4452
imp 4453 89
all 4454
imp 4455 89
* 1 4452
+ 4457 4446
= 17 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4456 4463
imp 4464 89
imp 4465 89
imp 4445 4466
imp 4467 89
imp 4468 89
imp 232 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 2643 4477
all 4478
= 1775 2843
imp 4480 89
all 4481
imp 4482 89
+ 2848 395
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4483 4489
imp 4490 89
imp 4491 89
imp 4105 4492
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
imp 4131 4336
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
+ 2478 395
= 169 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 2594
all 4520
all 4521
+ 2306 127
s 4523
* 4524 5
s 4525
= 1405 4526
imp 4527 89
all 4528
imp 4529 89
* 1 4526
+ 4531 1403
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4530 4537
imp 4538 89
imp 4539 89
imp 4522 4540
imp 4541 89
imp 4542 89
imp 232 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 2725 4551
all 4552
all 4553
imp 4514 4554
imp 399 2676
all 4556
all 4557
imp 4558 436
imp 4559 89
imp 4560 89
imp 232 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 1399 2676
all 4570
all 4571
imp 4572 1423
imp 4573 89
imp 4574 89
imp 232 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4569 4583
all 4584
all 4585
imp 2643 4586
all 4587
spec 1440 395 1729
spec 4588 252 4589
spec 4555 112 4590
mp 4503 4591 1729
spec 4479 5 4592
spec 4437 1 4593
mp 2336 4594 1729
subst 4396 1037 127 1729 4595
mp 4278 4369 4596
mp 4251 4597 1729
= 882 882
= 4231 4306
imp 4600 89
spec 4601 1 1729
refl 882
law 4603
mp 4599 4602 4604
intro 4605
subst 4240 882 17 4598 4606
mp 4235 1729 4607
intro 4608
gen 4609
mp 2338 4230 4610
intro 4611
dne 4612
mp 886 1729 4613
intro 4614
gen 4615
mp 131 1729 4616
intro 4617
dne 4618
intro 4619
intro 4620
intro 4621
gen 4622
gen 4623
gen 4624
gen 4625
gen 4626
mp 1483 4225 4627
intro 4628
imp 752 527
all 4630
all 4631
imp 4632 772
imp 4633 89
imp 4634 89
imp 232 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
+ 400 748
= 169 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 527
all 4649
all 4650
+ 395 420
s 4652
* 4653 5
s 4654
= 1405 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 1403
= 17 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
imp 4668 89
imp 4651 4669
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
imp 4643 4680
all 4681
imp 1436 4682
all 4683
imp 236 416
all 4685
all 4686
imp 4687 343
imp 4688 89
imp 4689 89
imp 232 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
+ 309 0
= 169 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 416
all 4704
all 4705
* 127 112
s 4707
+ 4708 1
+ 252 0
s 4710
* 4711 5
s 4712
= 4709 4713
imp 4714 89
all 4715
imp 4716 89
* 1 4713
+ 4718 4707
= 17 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4717 4724
imp 4725 89
imp 4726 89
imp 4706 4727
imp 4728 89
imp 4729 89
imp 232 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4698 4738
all 4739
ind 1436
+ 400 0
= 169 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 527
all 4747
all 4748
+ 395 0
s 4750
* 4751 5
s 4752
= 330 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 112
= 17 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
imp 4766 89
imp 4749 4767
imp 4768 89
imp 4769 89
imp 232 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
= 1 69
= 70 17
imp 3298 721
spec 723 112 1729
spec 4781 1 4782
mp 4698 4783 1729
subst 3284 1 51 4784 3359
spec 53 5 1729
subst 4780 51 1 4785 4786
refl 59
law 4788
subst 4779 59 5 4787 4789
imp 1069 527
all 4791
all 4792
= 1557 3320
imp 4794 89
all 4795
imp 4796 89
+ 3325 252
= 17 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4797 4803
imp 4804 89
imp 4805 89
imp 4793 4806
imp 4807 89
imp 4808 89
imp 232 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
+ 17 0
+ 112 0
= 1 4819
add0 17
law 4821
refl 4818
law 4823
subst 4820 4818 17 4822 4824
subst 4817 17 4818 4825 1729
subst 4778 5 59 4790 4826
intro 4827
gen 4828
mp 4740 4741 4829
= 5 3786
imp 4831 89
imp 1669 4832
imp 4833 89
imp 4834 89
all 4835
= 169 1888
imp 4837 89
all 4838
imp 4839 89
imp 4840 1525
all 4841
all 4842
s 531
* 4844 5
s 4845
= 330 4846
imp 4847 89
all 4848
imp 4849 89
* 1 4846
+ 4851 112
= 17 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4850 4857
imp 4858 89
imp 4859 89
imp 4843 4860
imp 4861 89
imp 4862 89
imp 232 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
* 1 395
= 5 4872
imp 4873 89
imp 2460 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4871 4879
imp 752 2322
all 4881
all 4882
imp 4883 772
imp 4884 89
imp 4885 89
imp 232 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
* 1 309
= 5 4895
imp 4896 89
imp 4172 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4894 4902
all 4903
spec 808 127 1729
spec 4904 5 4905
spec 4880 1 4906
mp 4643 4907 1729
+ 511 1888
= 169 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 1525
all 4914
all 4915
* 395 127
s 4917
+ 4918 1
+ 309 531
s 4920
* 4921 5
s 4922
= 4919 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 4917
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
imp 4936 89
imp 4916 4937
imp 4938 89
imp 4939 89
imp 232 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
+ 1509 1921
= 169 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 2322
all 4954
all 4955
s 4644
* 4957 5
s 4958
= 330 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 112
= 17 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
imp 4972 89
imp 4956 4973
imp 4974 89
imp 4975 89
imp 232 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
* 882 252
* 4306 395
= 4986 1
* 112 3786
* 127 691
= 4989 4231
subst 2271 5 3786 1729 2286
refl 4988
law 4992
subst 4990 3786 5 4991 4993
* 1 1219
= 1 4989
= 4989 1
* 798 252
* 452 1
* 5 4231
= 4999 5000
spec 86 1 1729
spec 85 112 5002
spec 5001 252 5003
= 4986 4872
* 1 127
= 4231 5006
spec 66 112 1729
spec 5007 1 5008
refl 4985
law 5010
subst 5005 882 798 5009 5011
= 1 4986
* 4306 1
* 127 59
= 5014 5015
* 252 5
* 5017 1
* 252 59
= 5018 5019
all 5020
spec 86 112 1729
spec 5021 1 5022
spec 5016 252 5023
subst 5013 4985 4988 5024 5011
subst 4997 4985 4998 5012 5025
subst 4997 4998 4995 5004 5026
subst 4996 4988 4995 5027 4993
subst 4987 4998 4995 5004 5012
subst 4987 4995 4988 5028 5029
subst 4987 4988 148 4994 5030
imp 1069 2322
all 5032
all 5033
* 4279 511
s 5035
+ 5036 1
= 5037 3320
imp 5038 89
all 5039
imp 5040 89
+ 3325 5035
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 5034 5050
imp 5051 89
imp 5052 89
imp 232 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
s 133
+ 127 168
+ 252 112
s 5064
= 5065 1
+ 17 127
+ 51 5067
+ 252 329
= 1 5069
= 5069 1
+ 51 17
+ 127 5072
+ 51 112
+ 252 5074
= 5075 1
+ 51 133
+ 51 5064
= 5078 304
+ 1 252
= 1501 5080
spec 15 127 1729
spec 5081 17 5082
refl 5077
law 5084
subst 5079 133 5067 5083 5085
+ 252 304
+ 51 1501
= 5087 5088
+ 395 8
+ 5 1843
= 5090 5091
all 5092
spec 34 127 1729
spec 5093 51 5094
spec 5089 17 5095
subst 5076 5077 5068 5086 5096
= 5069 1501
= 329 1
+ 17 51
+ 1 112
= 113 5101
spec 15 17 1729
spec 5102 51 5103
+ 112 51
= 1 5105
= 5105 1
s 4818
s 4819
= 5109 193
refl 5108
law 5111
subst 5110 4818 17 4822 5112
addS 17 0
law 5114
subst 5107 5108 168 5113 5115
refl 5100
law 5117
subst 5106 5100 168 5116 5118
subst 5099 5100 5072 5104 5119
refl 5063
law 5121
subst 5098 168 5072 5120 5122
subst 5071 5073 5068 5097 5123
subst 5070 5063 5068 5124 5122
+ 5067 51
+ 112 252
+ 5127 51
= 5128 1
+ 51 127
+ 17 5130
+ 112 304
+ 51 113
= 5132 5133
+ 127 8
+ 5 128
= 5135 5136
all 5137
spec 34 17 1729
spec 5138 51 5139
spec 5134 127 5140
+ 127 51
+ 17 5142
+ 252 51
+ 112 5144
= 5145 113
spec 5081 51 5082
refl 5143
law 5148
subst 5146 5142 5130 5147 5149
+ 5127 1
+ 112 1501
= 5151 5152
+ 127 5
+ 5154 1
= 5155 5135
all 5156
spec 23 17 1729
spec 5157 127 5158
spec 5153 51 5159
subst 5129 5143 5131 5150 5160
subst 5129 5131 5068 5141 5161
s 5067
= 1 5128
+ 5067 0
s 5165
+ 5127 0
s 5167
= 5168 193
add0 5067
law 5170
refl 5166
law 5172
subst 5169 5165 5067 5171 5173
addS 5067 0
law 5175
subst 5129 5166 5163 5174 5176
refl 5126
law 5178
subst 5164 5126 5163 5177 5179
= 5065 193
refl 5062
law 5182
subst 5181 133 5067 5083 5183
subst 5066 5163 5126 5180 5184
subst 5066 5126 5068 5162 5185
subst 5066 5068 5063 5125 5186
+ 511 309
= 169 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 1525
all 5193
all 5194
+ 309 252
s 5196
* 5197 5
s 5198
= 4254 5199
imp 5200 89
all 5201
imp 5202 89
* 1 5199
+ 5204 4252
= 17 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5203 5210
imp 5211 89
imp 5212 89
imp 5195 5213
imp 5214 89
imp 5215 89
imp 232 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
+ 1509 400
= 169 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 2322
all 5230
all 5231
s 1395
* 5233 5
s 5234
= 330 5235
imp 5236 89
all 5237
imp 5238 89
* 1 5235
+ 5240 112
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5239 5246
imp 5247 89
imp 5248 89
imp 5232 5249
imp 5250 89
imp 5251 89
imp 232 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
s 5225
= 169 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 2322
all 5266
all 5267
s 5233
* 5269 5
s 5270
= 3972 5271
imp 5272 89
all 5273
imp 5274 89
* 1 5271
+ 5276 3970
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5275 5282
imp 5283 89
imp 5284 89
imp 5268 5285
imp 5286 89
imp 5287 89
imp 232 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5260 5296
spec 4029 133 4030
spec 5297 882 5298
= 4407 5235
imp 5300 89
all 5301
imp 5302 89
+ 5240 4405
= 17 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
imp 5311 89
imp 5232 5312
imp 5313 89
imp 5314 89
imp 232 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 2460 5323
spec 5324 1 1729
mp 1669 5325 1729
mp 5224 5299 5326
subst 5061 5062 5063 5187 5327
subst 4984 4985 148 5031 5328
intro 5329
mp 4831 1729 1729
intro 5331
intro 5332
mp 4833 1729 5333
intro 5334
dne 5335
mp 4831 5330 5336
intro 5337
mp 1669 1729 1729
intro 5339
intro 5340
mp 4833 1729 5341
intro 5342
dne 5343
mp 1669 5338 5344
intro 5345
mp 4834 5346 1729
mp 4948 1729 5347
intro 5348
gen 5349
mp 4836 4908 5350
intro 5351
dne 5352
intro 5353
gen 5354
intro 5355
gen 5356
mp 4684 4830 5357
intro 5358
gen 5359
gen 5360
gen 5361
mp 1441 4629 5362
intro 5363
imp 4840 416
all 5365
all 5366
= 563 4846
imp 5368 89
all 5369
imp 5370 89
+ 4851 127
= 17 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
imp 5379 89
imp 5367 5380
imp 5381 89
imp 5382 89
imp 232 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5367 4860
imp 5392 89
imp 5393 89
imp 232 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 104
imp 5391 5403
all 5404
all 5405
imp 1378 5406
all 5407
= 563 219
imp 5409 89
all 5410
imp 5411 89
+ 224 127
= 17 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5412 5418
imp 5419 89
imp 5420 89
imp 328 5421
imp 5422 89
imp 5423 89
imp 232 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 354 104
imp 5432 5433
all 5434
all 5435
ind 1378
= 17 1
imp 4698 721
spec 723 17 1729
spec 5439 1 5440
mp 354 5441 1729
subst 3284 1 51 5442 3359
spec 5439 5 5440
mp 5432 5444 1729
subst 5438 51 1 5443 5445
intro 5446
intro 5447
gen 5448
gen 5449
mp 5436 5437 5450
imp 1448 1541
imp 5452 89
imp 5453 89
imp 232 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
= 17 5006
imp 5463 89
imp 5462 5464
imp 5465 89
imp 5466 89
all 5467
imp 3794 527
all 5469
all 5470
= 330 3803
imp 5472 89
all 5473
imp 5474 89
+ 3808 112
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 5483 89
imp 5471 5484
imp 5485 89
imp 5486 89
imp 232 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 4075 2513
imp 5496 89
imp 5497 89
imp 232 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 4832
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5495 5511
imp 752 1525
all 5513
all 5514
imp 5515 772
imp 5516 89
imp 5517 89
imp 232 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 2364 4874
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5526 5531
all 5532
spec 808 112 1729
spec 5533 17 5534
spec 5512 5 5535
mp 5391 5536 1729
= 17 3786
imp 5538 89
imp 5506 5539
imp 5540 89
imp 5541 89
all 5542
= 563 3803
imp 5544 89
all 5545
imp 5546 89
+ 3808 127
= 17 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5547 5553
imp 5554 89
imp 5555 89
imp 5471 5556
imp 5557 89
imp 5558 89
imp 232 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 3836 1525
all 5568
all 5569
= 330 3845
imp 5571 89
all 5572
imp 5573 89
+ 3850 112
= 17 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5574 5580
imp 5581 89
imp 5582 89
imp 5570 5583
imp 5584 89
imp 5585 89
imp 232 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 4105 2857
imp 5595 89
imp 5596 89
imp 232 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 4874
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5594 5610
spec 4904 112 4905
spec 5611 5 5612
mp 5567 5613 1729
= 112 17
* 17 395
= 5616 1
mp 5538 1729 1729
intro 5618
intro 5619
mp 5540 1729 5620
intro 5621
dne 5622
subst 2188 17 3786 5623 2252
= 5616 4872
imp 4075 3482
imp 5626 89
imp 5627 89
imp 232 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
= 1557 2843
imp 5637 89
all 5638
imp 5639 89
+ 2848 252
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
imp 5648 89
imp 4105 5649
imp 5650 89
imp 5651 89
imp 232 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5605 5438
imp 5660 5661
imp 4514 104
imp 4158 5663
all 5664
spec 5665 5 1729
spec 5662 1 5666
= 112 253
imp 5668 89
imp 5636 5669
mp 5636 1729 1729
intro 5671
intro 5672
mp 5670 1729 5673
intro 5674
dne 5675
mp 5636 5667 5676
mp 5506 1729 1729
intro 5678
intro 5679
mp 5540 1729 5680
intro 5681
dne 5682
mp 5506 5677 5683
refl 253
law 5685
subst 5625 5 1 5684 5686
subst 5617 3786 17 5624 5687
mp 5668 1729 1729
intro 5689
intro 5690
mp 5670 1729 5691
intro 5692
dne 5693
subst 1859 253 17 5688 5694
mp 5615 1729 5695
intro 5696
gen 5697
mp 5543 5614 5698
intro 5699
dne 5700
mp 37 1729 5701
intro 5702
gen 5703
mp 5468 5537 5704
intro 5705
dne 5706
intro 5707
intro 5708
gen 5709
gen 5710
intro 5711
gen 5712
mp 5408 5451 5713
gen 5714
mp 1380 5364 5715
intro 5716
+ 148 1
= 5718 17
imp 5719 89
all 5720
imp 5721 89
= 113 148
imp 5723 89
all 5724
imp 5725 89
= 128 146
imp 5727 89
all 5728
imp 5729 89
= 147 5
imp 5731 89
all 5732
imp 5733 89
imp 5734 1117
imp 5730 5735
= 1501 17
imp 5737 89
all 5738
imp 5739 89
imp 108 1840
imp 5740 5741
all 5742
spec 125 17 1729
spec 5743 70 5744
spec 5736 5 5745
= 128 4306
imp 5747 89
all 5748
imp 5749 89
imp 308 5750
spec 903 17 1729
spec 5751 1 5752
spec 2228 1 2229
mp 97 5754 2288
subst 191 0 1 1729 2234
mp 191 1729 5756
intro 5757
mp 2205 5755 5758
mp 308 5753 5759
mp 5726 5746 5760
= 148 1
imp 5762 5734
spec 110 70 1729
spec 5763 5 5764
mp 1343 5765 1729
mp 5722 5761 5766
intro 5767
* 17 0
mul0 17
law 5770
= 148 882
refl 70
law 5773
subst 5772 1 0 1729 5774
subst 5762 5769 0 5771 5775
= 1 148
subst 5777 70 5 1729 5774
subst 5438 70 0 5776 5778
mp 393 1729 5779
intro 5780
mp 192 5768 5781
mp 117 1729 5782
intro 5783
gen 5784
mp 1345 1729 5785
intro 5786
dne 5787
intro 5788
intro 5789
gen 5790
gen 5791
mp 1350 5717 5792
intro 5793
imp 783 89
all 5795
imp 5796 89
imp 1340 5797
all 5798
imp 720 89
all 5800
imp 5801 89
ind 1340
spec 5800 51 1729
spec 287 1 1729
mp 287 5804 5805
intro 5806
mp 5802 5803 5807
imp 5402 89
all 5809
imp 5810 89
* 1 17
spec 5809 5812 1729
* 112 395
s 5814
+ 5815 1
= 5816 4846
imp 5817 89
all 5818
imp 5819 89
+ 4851 5814
= 17 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5820 5826
imp 5827 89
imp 5828 89
imp 5367 5829
imp 5830 89
imp 5831 89
imp 232 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 797 5840
* 112 309
s 5842
+ 5843 1
= 5844 758
imp 5845 89
all 5846
imp 5847 89
+ 763 5842
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 4632 5857
imp 5858 89
imp 5859 89
imp 232 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 1394 5868
all 5869
spec 1248 17 1729
spec 5870 5 5871
spec 5841 1 5872
mp 831 5873 1729
mp 1245 5813 5874
intro 5875
mp 5811 1729 5876
intro 5877
gen 5878
mp 1339 1729 5879
intro 5880
dne 5881
intro 5882
gen 5883
mp 5799 5808 5884
gen 5885
mp 1342 5794 5886
intro 5887
imp 296 89
spec 198 1 1729
mp 192 5890 1729
imp 503 191
imp 1394 571
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 499 5897
imp 495 5898
imp 5899 89
imp 1684 5900
imp 5901 89
imp 5902 89
imp 5892 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
= 330 691
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 451 5913
imp 5914 89
imp 5915 89
imp 1698 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 387 5921
imp 1500 5922
imp 5923 89
imp 394 5924
imp 5925 89
imp 5926 89
imp 1683 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
subst 2271 5 193 1729 2286
= 1265 691
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 1263 5938
imp 5939 89
imp 5940 89
imp 1698 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 1259 5946
imp 1500 5947
imp 5948 89
imp 1255 5949
imp 5950 89
imp 5951 89
imp 1683 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
spec 1291 17 1729
imp 391 89
imp 1117 89
= 7 127
imp 5961 89
all 5962
imp 5963 89
imp 5960 5964
spec 486 17 1729
spec 5965 51 5966
mp 5959 5967 1729
mp 383 5958 5968
spec 5957 1 5969
subst 5932 193 5 5933 5970
mp 5908 1729 5971
intro 5972
gen 5973
mp 196 5891 5974
intro 5975
dne 5976
mp 1335 1729 5977
intro 5978
spec 1333 0 1729
imp 391 297
imp 4698 863
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 308 5986
imp 383 5987
imp 5988 89
imp 299 5989
imp 5990 89
imp 5991 89
imp 5981 5992
imp 5993 89
spec 1328 5 1729
subst 5994 0 1 4211 5995
mp 376 5980 5996
intro 5997
mp 1335 1729 5998
intro 5999
mp 192 5979 6000
intro 6001
dne 6002
mp 1335 1729 6003
intro 6004
imp 391 5994
spec 1331 5 1729
spec 6006 1 6007
mp 296 6008 1729
mp 376 5980 6009
intro 6010
mp 1335 1729 6011
intro 6012
mp 5889 6005 6013
intro 6014
dne 6015
gen 6016
gen 6017
mp 1337 5888 6018
intro 6019
intro 2234
mp 298 1729 6021
mp 299 1729 6021
spec 181 51 1729
imp 121 1253
imp 383 6025
imp 108 1253
imp 303 6027
all 6028
spec 125 216 1729
spec 6029 5 6030
spec 6026 51 6031
mp 303 6032 1729
mp 296 6033 1729
mp 1733 6024 6034
intro 6035
dne 6036
intro 6037
intro 6038
mp 370 6023 6039
intro 6040
mp 373 6022 6041
intro 6042
intro 6043
gen 6044
gen 6045
mp 1332 6020 6046
intro 6047
mp 1297 1729 6021
mp 1298 1729 6021
spec 181 0 1729
= 2 0
imp 6052 89
all 6053
imp 6054 89
imp 97 308
imp 1302 6056
spec 2217 0 2218
spec 6057 0 6058
mp 1302 6059 1729
spec 92 0 1729
mp 6055 6060 6061
mp 1302 6051 6062
intro 6063
dne 6064
intro 6065
intro 6066
mp 1322 6050 6067
intro 6068
mp 1325 6049 6069
intro 6070
gen 6071
mp 1329 6048 6072
intro 6073
s 6
= 6075 0
imp 6076 191
= 304 256
imp 6078 89
all 6079
imp 6080 89
= 8 1264
imp 6082 89
all 6083
imp 6084 89
s 1264
+ 6086 1
= 6087 452
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6085 6092
imp 6093 89
imp 6094 89
imp 447 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6081 6100
imp 383 6101
imp 6102 89
imp 6077 6103
imp 6104 89
imp 6105 89
imp 392 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 1289 6111
all 6112
= 51 0
imp 6114 191
= 304 51
imp 6116 89
all 6117
imp 6118 89
= 217 355
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 1296 6124
imp 6125 89
imp 6126 89
imp 831 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6119 6132
imp 303 6133
imp 6134 89
imp 6115 6135
imp 6136 89
imp 6137 89
imp 1628 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
ind 1289
imp 6114 297
= 217 1307
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 1296 6150
imp 6151 89
imp 6152 89
imp 720 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6119 6158
imp 1253 6159
imp 6160 89
imp 6145 6161
imp 6162 89
imp 6163 89
imp 1297 6164
imp 6165 89
spec 6141 0 1729
spec 378 1 1729
spec 377 51 6168
mp 1253 6169 1729
mp 6166 6167 6170
intro 6171
mp 6143 6144 6172
= 256 0
imp 6174 191
= 304 1264
imp 6176 89
all 6177
imp 6178 89
= 8 756
imp 6180 89
all 6181
imp 6182 89
s 756
+ 6184 1
= 6185 253
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
imp 6192 89
imp 1394 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6179 6198
imp 495 6199
imp 6200 89
imp 6175 6201
imp 6202 89
imp 6203 89
imp 5892 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
= 304 329
imp 6210 89
all 6211
imp 6212 89
= 168 0
imp 6214 191
= 8 420
imp 6216 89
all 6217
imp 6218 89
+ 756 1
= 6220 253
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6219 6225
imp 6226 89
imp 6227 89
imp 1394 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6213 6233
imp 495 6234
imp 6235 89
imp 6215 6236
imp 6237 89
imp 6238 89
imp 5892 6239
imp 6240 89
imp 6241 6233
imp 6213 6242
imp 495 6243
imp 5929 5921
imp 387 6245
imp 1500 6246
all 6247
spec 478 17 1729
spec 6248 6 6249
spec 6244 1 6250
mp 383 6251 1729
spec 483 5 1729
mp 1259 6252 6253
mp 1286 6254 1729
= 1264 0
imp 6256 191
= 304 756
imp 6258 89
all 6259
imp 6260 89
= 8 4844
imp 6262 89
all 6263
imp 6264 89
s 4844
+ 6266 1
= 6267 691
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6265 6272
imp 6273 89
imp 6274 89
imp 1698 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6261 6280
imp 1500 6281
imp 6282 89
imp 6257 6283
imp 6284 89
imp 6285 89
imp 1683 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 503 1254
imp 6174 1254
imp 4840 527
all 6294
all 6295
imp 6296 4860
imp 6297 89
imp 6298 89
imp 232 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 6193
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6179 6312
imp 495 6313
imp 6314 89
imp 6293 6315
imp 6316 89
imp 6317 89
imp 6292 6318
imp 6319 89
spec 6289 6 1729
imp 1505 6214
imp 191 6214
imp 3797 5484
imp 6324 89
imp 6325 89
imp 232 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
= 169 691
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 204 6339
imp 6340 89
imp 6341 89
imp 6334 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 308 6347
imp 1500 6348
imp 6349 89
imp 6323 6350
imp 6351 89
imp 6352 89
imp 6322 6353
imp 6354 89
+ 452 1
= 6356 1264
imp 6357 89
all 6358
imp 6359 89
* 17 252
+ 6361 1
= 6362 5
imp 6363 89
all 6364
imp 6365 89
= 8 6361
imp 6367 89
all 6368
imp 6369 89
= 452 1
imp 6370 6371
imp 6366 6372
spec 214 798 1729
spec 6373 256 6374
= 6185 5
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6380 6183
spec 490 256 1729
spec 6381 798 6382
mp 6092 6383 1729
mp 6360 6375 6384
mp 1269 6385 1729
imp 752 416
all 6387
all 6388
= 5816 758
imp 6390 89
all 6391
imp 6392 89
+ 763 5814
= 17 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6393 6399
imp 6400 89
imp 6401 89
imp 6389 6402
imp 6403 89
imp 6404 89
imp 232 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6307 6355
imp 1500 6414
imp 2364 3076
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 308 6420
imp 2350 6421
imp 6422 89
imp 855 6423
imp 6424 89
imp 6425 89
imp 2346 6426
imp 6427 89
imp 1698 6428
imp 2350 6429
all 6430
spec 880 112 1729
spec 6431 6 6432
spec 6415 798 6433
mp 495 6434 1729
= 5844 4846
imp 6436 89
all 6437
imp 6438 89
+ 4851 5842
= 17 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
imp 6447 89
imp 6296 6448
imp 6449 89
imp 6450 89
imp 232 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 558 6459
= 3800 758
imp 6461 89
all 6462
imp 6463 89
+ 763 3798
= 17 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
imp 6472 89
imp 5515 6473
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
imp 1698 6484
all 6485
spec 1248 112 1729
spec 6486 5 6487
spec 6460 1 6488
mp 447 6489 1729
mp 6413 6435 6490
subst 6355 798 256 6386 6491
mp 6320 6321 6492
intro 6493
mp 6291 1729 6494
intro 6495
imp 6174 393
imp 558 6193
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6179 6502
imp 495 6503
imp 6504 89
imp 6497 6505
imp 6506 89
imp 6507 89
imp 504 6508
imp 6509 89
spec 6289 5 1729
imp 6256 505
imp 1552 6275
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6261 6517
imp 1500 6518
imp 6519 89
imp 6512 6520
imp 6521 89
imp 6522 89
imp 1506 6523
imp 6524 89
imp 6189 6525
imp 6183 6526
imp 558 6527
imp 6261 6528
imp 1500 6529
= 304 4844
imp 6531 89
all 6532
imp 6533 89
= 756 0
imp 6535 393
= 8 3801
imp 6537 89
all 6538
imp 6539 89
s 3801
+ 6541 1
= 6542 310
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6540 6547
imp 6548 89
imp 6549 89
imp 2364 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6534 6555
imp 2350 6556
imp 6557 89
imp 6536 6558
imp 6559 89
imp 6560 89
imp 2346 6561
imp 6562 89
imp 6271 6563
imp 6265 6564
imp 1698 6565
imp 6534 6566
imp 2350 6567
all 6568
= 330 310
imp 6570 89
all 6571
imp 6572 89
imp 2393 393
= 563 401
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 562 6579
imp 6580 89
imp 6581 89
imp 4172 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 499 6587
imp 2389 6588
imp 6589 89
imp 506 6590
imp 6591 89
imp 6592 89
imp 6574 6593
imp 6594 89
imp 6573 6595
imp 451 6596
imp 2336 6597
imp 499 6598
imp 2389 6599
all 6600
all 6601
spec 592 112 1729
spec 6602 256 6603
spec 6569 5 6604
spec 6530 1 6605
mp 495 6606 1729
spec 483 168 1729
mp 6179 6607 6608
mp 447 6609 1729
= 330 1264
imp 6611 89
all 6612
imp 6613 89
= 25 420
imp 6615 89
all 6616
imp 6617 89
imp 1586 108
imp 6618 6619
spec 124 168 2760
spec 6620 256 6621
mp 1263 6622 1729
spec 102 168 1729
mp 6614 6623 6624
mp 6085 6610 6625
mp 6091 6626 1729
mp 6510 6511 6627
intro 6628
mp 6291 1729 6629
intro 6630
mp 6092 6496 6631
intro 6632
dne 6633
intro 6634
mp 1269 1729 1729
intro 6636
intro 6637
mp 1271 1729 6638
intro 6639
dne 6640
mp 1269 6635 6641
intro 6642
mp 1263 1729 1729
intro 6644
intro 6645
mp 1271 1729 6646
intro 6647
dne 6648
mp 1263 6643 6649
intro 6650
mp 1272 1729 1729
intro 6652
intro 6653
mp 1274 1729 6654
intro 6655
dne 6656
mp 1272 6651 6657
intro 6658
mp 447 1729 1729
intro 6660
intro 6661
mp 1274 1729 6662
intro 6663
dne 6664
mp 447 6659 6665
intro 6666
mp 1275 6667 1729
mp 6291 1729 6668
intro 6669
gen 6670
mp 1277 6255 6671
intro 6672
dne 6673
mp 6209 1729 6674
intro 6675
gen 6676
mp 1288 1729 6677
intro 6678
dne 6679
intro 6680
gen 6681
mp 6113 6173 6682
intro 6683
gen 6684
mp 1292 6074 6685
intro 6686
* 127 395
s 6688
+ 6689 1
= 6690 4846
imp 6691 89
all 6692
imp 6693 89
+ 4851 6688
= 17 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6694 6700
imp 6701 89
imp 6702 89
imp 5367 6703
imp 6704 89
imp 6705 89
imp 232 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
* 252 309
s 6715
+ 6716 1
= 6717 3803
imp 6718 89
all 6719
imp 6720 89
+ 3808 6715
= 17 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
imp 6729 89
imp 5471 6730
imp 6731 89
imp 6732 89
imp 232 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
= 7 958
imp 6742 89
all 6743
imp 6744 89
* 1 958
+ 6746 5
= 395 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6745 6752
imp 6753 89
imp 6754 251
imp 3794 6755
all 6756
all 6757
imp 6758 89
imp 6729 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 1084 251
imp 3836 6767
all 6768
all 6769
imp 6770 89
imp 5582 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
* 17 127
= 511 1154
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 1152 6785
imp 6786 89
imp 6787 251
imp 399 6788
all 6789
all 6790
imp 6791 89
imp 435 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
all 6800
all 6801
spec 1177 5 1729
spec 6802 1 6803
spec 1175 329 6804
spec 6779 6780 6805
* 395 400
s 6807
+ 6808 1
= 6809 3845
imp 6810 89
all 6811
imp 6812 89
+ 3850 6807
= 17 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 6813 6819
imp 6820 89
imp 6821 89
imp 5570 6822
imp 6823 89
imp 6824 89
imp 232 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 3882 2322
all 6834
all 6835
* 309 511
s 6837
+ 6838 1
= 6839 3888
imp 6840 89
all 6841
imp 6842 89
+ 3893 6837
= 17 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6843 6849
imp 6850 89
imp 6851 89
imp 6836 6852
imp 6853 89
imp 6854 89
imp 232 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
= 112 225
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 223 6868
imp 6869 89
= 252 244
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 242 6875
imp 6876 89
= 252 1517
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 1516 6882
imp 6883 89
imp 6877 6884
imp 3836 6885
all 6886
all 6887
= 112 6814
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6813 6893
imp 6894 89
imp 6895 89
imp 6888 6896
imp 6897 89
imp 6898 89
imp 6870 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
spec 6861 5 1729
spec 6902 1 1729
* 51 112
s 6907
= 217 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 51
= 127 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
= 304 748
imp 6922 89
all 6923
imp 6924 89
= 304 1888
imp 6926 89
all 6927
imp 6928 89
* 51 127
s 6930
= 7 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 5
= 252 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
* 51 17
s 6945
= 7 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 5
= 112 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
imp 6944 6959
imp 6929 6960
spec 6757 0 1729
spec 6961 51 6962
spec 483 252 1729
mp 6925 6963 6964
mp 6921 6965 1729
mp 232 1729 6966
= 5 309
imp 6968 89
* 256 252
s 6970
= 514 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 512
= 395 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
+ 256 1
= 6985 1921
imp 6986 89
all 6987
imp 6988 89
= 1265 2056
imp 6990 89
all 6991
imp 6992 89
* 1264 395
s 6994
= 7 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 5
= 309 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
* 1264 127
s 7009
= 7 7010
imp 7011 89
all 7012
imp 7013 89
* 1 7010
+ 7015 5
= 252 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7014 7021
imp 7022 89
imp 7008 7023
imp 6993 7024
* 1 400
imp 1161 6754
imp 3882 7027
all 7028
spec 7029 6 1729
spec 7025 7026 7030
= 1265 6
imp 7032 89
all 7033
imp 7034 89
imp 1836 7035
spec 175 6 1729
spec 7036 309 7037
mp 1445 7038 1729
mp 6989 7031 7039
= 330 511
imp 7041 89
all 7042
imp 7043 89
* 329 395
s 7045
= 7 7046
imp 7047 89
all 7048
imp 7049 89
* 1 7046
+ 7051 5
= 309 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7050 7057
imp 7058 89
= 1512 6995
imp 7060 89
all 7061
imp 7062 89
+ 7000 1510
= 309 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7063 7069
imp 7070 89
imp 7059 7071
imp 7044 7072
* 256 309
s 7074
= 2309 7075
imp 7076 89
all 7077
imp 7078 89
* 1 7075
+ 7080 2307
= 400 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 7079 7086
imp 7087 89
imp 1161 7088
imp 2838 7089
all 7090
spec 7091 5 1729
spec 7073 1 7092
mp 1445 7093 1729
all 7029
imp 3927 1194
all 7096
all 7097
= 330 2056
imp 7099 89
all 7100
imp 7101 89
imp 683 7059
imp 7102 7103
imp 7098 7104
s 2395
= 169 7106
imp 7107 89
all 7108
imp 7109 89
* 168 511
s 7111
= 7 7112
imp 7113 89
all 7114
imp 7115 89
* 1 7112
+ 7117 5
= 1509 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7116 7123
imp 7124 89
imp 7125 1161
imp 7110 7126
all 7127
all 7128
imp 6754 1161
imp 3882 7130
imp 7129 7131
all 7132
* 168 1509
s 7134
= 7 7135
imp 7136 89
all 7137
imp 7138 89
* 1 7135
+ 7140 5
= 2306 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
imp 7148 1193
imp 1069 7149
all 7150
all 7151
imp 1084 1193
imp 1201 7153
imp 7152 7154
all 7155
all 7156
* 168 2306
s 7158
= 7 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 5
= 2395 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
= 1509 1077
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 1075 7177
imp 7178 89
imp 7172 7179
imp 1069 7180
all 7181
all 7182
= 400 1125
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 1123 7188
imp 7189 89
imp 7190 7125
imp 1201 7191
imp 7183 7192
all 7193
all 7194
all 7195
* 168 2395
s 7197
= 7 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 5
= 2478 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
imp 7211 1084
imp 1069 7212
all 7213
all 7214
imp 1208 7148
imp 1201 7216
imp 7215 7217
all 7218
all 7219
all 7220
all 7221
= 2578 1186
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 1184 7227
imp 7228 89
imp 7229 1084
imp 1069 7230
all 7231
all 7232
= 2395 1077
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 1075 7238
imp 7239 89
imp 1208 7240
imp 1201 7241
imp 7233 7242
all 7243
all 7244
all 7245
all 7246
all 7247
spec 1217 252 1729
spec 7248 127 7249
spec 7222 112 7250
spec 7196 17 7251
spec 7157 1888 7252
spec 7133 5 7253
spec 7105 1 7254
mp 7095 7255 1729
mp 3794 7256 1729
mp 251 7257 1729
mp 6754 7094 7258
mp 6984 7040 7259
intro 7260
= 25 400
imp 7262 89
all 7263
imp 7264 89
imp 5438 89
imp 7266 1836
imp 121 7267
spec 210 5 1729
spec 7268 309 7269
imp 1982 121
spec 896 5 1729
spec 7271 309 7272
mp 3794 7273 1729
mp 7265 7270 7274
mp 6969 7275 1729
mp 1445 7261 7276
mp 526 1729 7277
intro 7278
* 17 1509
s 7280
+ 7281 1
* 6075 127
s 7283
= 7282 7284
imp 7285 89
all 7286
imp 7287 89
* 1 7284
+ 7289 7280
= 252 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7288 7295
imp 7296 89
subst 2271 5 309 1729 2286
* 3931 127
s 7299
= 1512 7300
imp 7301 89
all 7302
imp 7303 89
* 1 7300
+ 7305 1510
= 252 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7304 7311
imp 7312 89
* 1921 112
s 7314
= 7 7315
imp 7316 89
all 7317
imp 7318 89
* 1 7315
+ 7320 5
= 127 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7319 7326
imp 7327 89
= 1889 7315
imp 7329 89
all 7330
imp 7331 89
+ 7320 309
= 127 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
* 2056 127
s 7341
= 1922 7342
imp 7343 89
all 7344
imp 7345 89
* 1 7342
+ 7347 400
= 252 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7346 7353
imp 7354 89
= 7 7342
imp 7356 89
all 7357
imp 7358 89
+ 7347 5
= 252 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7359 7365
imp 7366 89
= 309 1
imp 7367 7368
imp 7355 7369
* 2098 252
s 7371
= 169 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 17
= 395 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
= 7 7372
imp 7386 89
all 7387
imp 7388 89
+ 7377 5
= 395 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7389 7395
imp 7396 89
imp 7397 104
imp 7385 7398
all 7399
= 169 7046
imp 7401 89
all 7402
imp 7403 89
+ 7051 17
= 309 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7404 7410
imp 7411 89
imp 7059 104
imp 7412 7413
all 7414
all 7415
= 400 664
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 662 7421
imp 7422 89
= 400 676
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 675 7428
imp 7429 89
imp 7430 104
imp 7423 7431
all 7432
all 7433
all 7434
spec 689 112 1729
spec 7435 17 7436
spec 7416 309 7437
spec 7400 395 7438
spec 7370 1 7439
* 1921 252
s 7441
= 1889 7442
imp 7443 89
all 7444
imp 7445 89
* 1 7442
+ 7447 309
= 395 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7446 7453
imp 7454 89
= 1922 1921
imp 7456 89
all 7457
imp 7458 89
= 2057 2056
imp 7460 89
all 7461
imp 7462 89
* 2056 395
s 7464
= 7 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 5
= 309 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
imp 7478 7367
imp 7463 7479
spec 7029 309 1729
spec 7480 395 7481
spec 92 1888 1729
mp 7459 7482 7483
mp 7455 7484 1729
mp 7340 7440 7485
= 169 1002
imp 7487 89
all 7488
imp 7489 89
* 1 1002
+ 7491 17
= 252 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 7490 7497
imp 7498 89
subst 7499 5 309 1729 1729
mp 7328 7486 7500
subst 7313 395 1 7501 1729
subst 7297 309 5 7298 7502
mp 526 1729 7503
intro 7504
mp 6969 7279 7505
intro 7506
dne 7507
intro 7508
intro 7509
gen 7510
gen 7511
mp 5471 1729 7512
mp 6729 7513 1729
intro 7514
mp 6732 6967 7515
intro 7516
mp 6735 6906 7517
intro 7518
mp 6904 6905 7519
intro 7520
intro 7521
mp 6758 1729 1729
intro 7523
intro 7524
mp 6760 1729 7525
intro 7526
dne 7527
mp 6758 7522 7528
intro 7529
mp 6729 1729 1729
intro 7531
intro 7532
mp 6760 1729 7533
intro 7534
dne 7535
mp 6729 7530 7536
intro 7537
mp 6761 7538 1729
mp 6863 1729 7539
intro 7540
gen 7541
mp 6763 1729 7542
intro 7543
dne 7544
mp 6833 1729 7545
intro 7546
gen 7547
mp 6766 6806 7548
intro 7549
dne 7550
intro 7551
mp 435 1729 1729
intro 7553
intro 7554
mp 821 1729 7555
intro 7556
dne 7557
mp 435 7552 7558
intro 7559
mp 820 1729 1729
intro 7561
intro 7562
mp 821 1729 7563
intro 7564
dne 7565
mp 820 7560 7566
intro 7567
mp 822 1729 1729
intro 7569
intro 7570
mp 824 1729 7571
intro 7572
dne 7573
mp 822 7568 7574
intro 7575
mp 232 1729 1729
intro 7577
intro 7578
mp 824 1729 7579
intro 7580
dne 7581
mp 232 7576 7582
intro 7583
mp 825 7584 1729
mp 6741 1729 7585
intro 7586
gen 7587
mp 827 1729 7588
intro 7589
dne 7590
mp 6714 1729 7591
intro 7592
gen 7593
mp 830 1729 7594
intro 7595
dne 7596
intro 7597
gen 7598
gen 7599
gen 7600
mp 1249 6687 7601
intro 7602
* 329 309
s 7604
= 7 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 5
= 400 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
imp 7618 89
all 7619
imp 1193 89
all 7621
imp 7622 89
= 1509 244
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 242 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
all 7633
spec 746 395 1729
spec 7634 252 7635
spec 7623 5 7636
= 169 7605
imp 7638 89
all 7639
imp 7640 89
+ 7610 17
= 400 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7641 7647
imp 7648 89
* 420 400
s 7650
= 7 7651
imp 7652 89
all 7653
imp 7654 89
* 1 7651
+ 7656 5
= 511 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7655 7662
imp 7663 89
= 169 961
imp 7665 89
all 7666
imp 7667 89
* 1 961
+ 7669 17
= 395 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7668 7675
imp 7676 89
= 7 961
imp 7678 89
all 7679
imp 7680 89
+ 7669 5
= 395 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7681 7687
imp 7688 89
* 420 395
s 7690
= 169 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 17
= 309 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
= 7 7691
imp 7705 89
all 7706
imp 7707 89
+ 7696 5
= 309 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7708 7714
imp 7715 89
imp 7716 104
imp 7704 7717
* 531 309
s 7719
= 169 7720
imp 7721 89
all 7722
imp 7723 89
* 1 7720
+ 7725 17
= 400 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7724 7731
imp 7732 89
= 7 7720
imp 7734 89
all 7735
imp 7736 89
+ 7725 5
= 400 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 7745 104
imp 7733 7746
all 7747
* 329 400
s 7749
= 169 7750
imp 7751 89
all 7752
imp 7753 89
* 1 7750
+ 7755 17
= 511 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7754 7761
imp 7762 89
= 7 7750
imp 7764 89
all 7765
imp 7766 89
+ 7755 5
= 511 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7767 7773
imp 7774 89
imp 7775 104
imp 7763 7776
all 7777
all 7778
= 1509 664
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 662 7784
imp 7785 89
= 1509 676
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 675 7791
imp 7792 89
imp 7793 104
imp 7786 7794
all 7795
all 7796
all 7797
spec 689 252 1729
spec 7798 127 7799
spec 7779 17 7800
spec 7748 1 7801
spec 7718 5 7802
= 330 127
imp 7804 89
all 7805
imp 7806 89
= 563 252
imp 7808 89
all 7809
imp 7810 89
imp 7664 7716
imp 7811 7812
imp 399 7126
all 7814
spec 7815 17 1729
spec 7813 1 7816
mp 7807 7817 1729
mp 7618 7818 1729
mp 7689 7803 7819
mp 7677 7820 1729
subst 7664 1 5 7821 1729
mp 7649 1729 7822
intro 7823
gen 7824
mp 7620 7637 7825
intro 7826
dne 7827
intro 7828
intro 7829
intro 7830
gen 7831
gen 7832
gen 7833
gen 7834
gen 7835
gen 7836
gen 7837
mp 1218 7603 7838
intro 7839
imp 562 908
imp 308 7841
all 7842
+ 252 17
+ 7844 1
= 7845 5
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
imp 7852 89
imp 308 7853
imp 7854 89
imp 7855 89
all 7856
+ 395 112
+ 7858 1
= 7859 5
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 911 7864
imp 7865 89
imp 7866 89
imp 308 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
spec 921 113 1729
spec 7872 5 7873
imp 1193 251
imp 510 7875
all 7876
all 7877
imp 7878 89
imp 1362 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 1161 1132
imp 399 7888
all 7889
all 7890
imp 7891 89
all 7892
imp 1556 908
imp 308 7894
all 7895
imp 1193 1132
imp 510 7897
all 7898
all 7899
imp 7900 89
all 7901
imp 7902 89
imp 1851 7903
imp 7896 7904
imp 308 7905
imp 7125 1132
imp 1069 7907
all 7908
all 7909
imp 7910 89
all 7911
imp 7912 89
imp 2212 7913
imp 911 7914
imp 308 7915
all 7916
= 2041 5
imp 7918 89
all 7919
imp 7920 89
= 2306 1077
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 1075 7926
imp 7927 89
imp 7928 1132
imp 1069 7929
all 7930
all 7931
imp 7932 89
all 7933
imp 7934 89
imp 7921 7935
imp 911 7936
imp 308 7937
all 7938
all 7939
spec 1145 127 1729
spec 7940 112 7941
spec 7917 17 7942
spec 7906 1 7943
mp 308 7944 1729
mp 7843 7945 1729
= 1501 7844
imp 7947 89
all 7948
imp 7949 89
= 1843 7858
imp 7951 89
all 7952
imp 7953 89
imp 7863 1851
imp 7954 7955
= 1990 17
imp 7957 89
all 7958
imp 7959 89
imp 108 2212
imp 7960 7961
all 7962
spec 125 127 1729
spec 7963 5154 7964
spec 7956 1 7965
= 5154 5154
spec 7948 5 1729
refl 5154
law 7969
mp 7967 7968 7970
intro 7971
mp 7950 7966 7972
mp 7849 7973 1729
mp 1840 7946 7974
imp 7125 251
imp 1445 7976
all 7977
all 7978
imp 7979 89
imp 3449 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
* 531 112
s 7989
= 563 7990
imp 7991 89
all 7992
imp 7993 89
* 1 7990
+ 7995 127
= 5 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7994 8001
imp 8002 89
= 127 6747
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 6745 8008
imp 8009 89
= 112 6747
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 6745 8015
imp 8016 89
imp 8010 8017
imp 510 8018
all 8019
all 8020
imp 8021 89
imp 8003 8022
imp 8023 89
imp 8024 89
all 8025
imp 1556 993
imp 308 8027
all 8028
imp 1774 1055
imp 308 8030
all 8031
* 748 127
s 8033
= 169 8034
imp 8035 89
all 8036
imp 8037 89
* 1 8034
+ 8039 17
= 5 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8038 8045
imp 8046 89
= 252 1077
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 1075 8052
imp 8053 89
imp 8054 1091
imp 1445 8055
all 8056
all 8057
imp 8058 89
imp 8047 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 451 8064
imp 8032 8065
imp 499 8066
imp 451 949
imp 308 8068
all 8069
= 5 7670
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 7668 8075
imp 8076 89
= 395 1154
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 1152 8082
imp 8083 89
= 112 1154
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 1152 8089
imp 8090 89
imp 8084 8091
imp 1069 8092
all 8093
all 8094
imp 8095 89
imp 8077 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 562 8101
imp 8070 8102
imp 945 8103
all 8104
spec 1107 1 1729
spec 1106 5 8106
spec 8105 112 8107
spec 8067 17 8108
mp 387 8109 1729
mp 8029 8110 1729
= 7859 17
imp 8112 89
all 8113
imp 8114 89
= 113 7858
imp 8116 89
all 8117
imp 8118 89
+ 309 127
= 128 8120
imp 8121 89
all 8122
imp 8123 89
+ 8120 1
= 8125 5
imp 8126 89
all 8127
imp 8128 89
imp 8129 1117
imp 8124 8130
spec 5743 7844 5744
spec 8131 5 8132
+ 17 252
= 8134 7844
spec 8117 252 1729
spec 5102 252 5103
mp 8135 8136 8137
intro 8138
mp 8119 8133 8139
mp 8115 8140 1729
mp 117 8111 8141
= 1775 2499
imp 8143 89
all 8144
imp 8145 89
+ 2504 395
= 17 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8146 8152
imp 8153 89
imp 7148 251
imp 2477 8155
all 8156
all 8157
imp 8158 89
imp 8154 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
spec 8165 1 1729
imp 1193 8017
imp 510 8169
all 8170
all 8171
imp 8172 89
imp 8003 8173
imp 8174 89
spec 7983 17 1729
mp 8003 1729 1729
= 330 400
imp 8178 89
all 8179
imp 8180 89
= 252 7052
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 7050 8186
imp 8187 89
= 127 7052
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 7050 8193
imp 8194 89
imp 8188 8195
imp 8181 8196
= 252 1154
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 1152 8202
imp 8203 89
imp 8084 8204
imp 2477 8205
all 8206
spec 8207 5 1729
spec 8197 1 8208
mp 510 8209 1729
* 329 511
s 8211
= 7 8212
imp 8213 89
all 8214
imp 8215 89
* 1 8212
+ 8217 5
= 1509 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8216 8223
imp 8224 89
imp 8225 8188
imp 8181 8226
imp 7148 8084
imp 2477 8228
all 8229
spec 8230 5 1729
spec 8227 1 8231
mp 510 8232 1729
mp 1193 8233 1729
mp 8010 8210 8234
intro 8235
intro 8236
gen 8237
gen 8238
mp 8172 8177 8239
intro 8240
mp 8175 8176 8241
intro 8242
mp 7985 8168 8243
intro 8244
intro 8245
mp 8021 1729 1729
intro 8247
intro 8248
mp 8023 1729 8249
intro 8250
dne 8251
mp 8021 8246 8252
intro 8253
intro 8177
intro 8255
mp 8023 1729 8256
intro 8257
dne 8258
mp 8003 8254 8259
intro 8260
mp 8024 8261 1729
mp 8167 1729 8262
intro 8263
gen 8264
mp 8026 8142 8265
intro 8266
dne 8267
mp 7988 1729 8268
intro 8269
gen 8270
mp 7893 7975 8271
intro 8272
dne 8273
intro 8274
mp 7849 1729 1729
intro 8276
intro 8277
mp 7851 1729 8278
intro 8279
dne 8280
mp 7849 8275 8281
intro 8282
mp 7843 1729 1729
intro 8284
intro 8285
mp 7851 1729 8286
intro 8287
dne 8288
mp 7843 8283 8289
intro 8290
mp 7852 1729 1729
intro 8292
intro 8293
mp 7854 1729 8294
intro 8295
dne 8296
mp 7852 8291 8297
intro 8298
mp 308 1729 1729
intro 8300
intro 8301
mp 7854 1729 8302
intro 8303
dne 8304
mp 308 8299 8305
intro 8306
mp 7855 8307 1729
mp 7887 1729 8308
intro 8309
gen 8310
mp 7857 7874 8311
intro 8312
dne 8313
gen 8314
gen 8315
gen 8316
gen 8317
mp 1178 7840 8318
intro 8319
= 169 127
imp 8321 89
all 8322
imp 8323 89
imp 1161 8017
imp 8324 8325
all 8326
all 8327
imp 8328 89
all 8329
imp 8330 89
imp 451 8331
all 8332
= 25 17
imp 8334 89
all 8335
imp 8336 89
spec 8332 5 1729
spec 92 5 1729
mp 8337 8338 8339
intro 8340
= 169 420
imp 8342 89
all 8343
imp 8344 89
imp 8345 8325
all 8346
all 8347
imp 8348 89
all 8349
imp 8350 89
imp 1000 8351
imp 8332 8352
all 8353
= 2 17
imp 8355 89
all 8356
imp 8357 89
imp 236 1133
all 8359
all 8360
imp 8361 89
all 8362
imp 8363 89
imp 8358 8364
ind 8332
= 0 244
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 242 8371
imp 8372 89
imp 6754 8373
imp 236 8374
all 8375
all 8376
spec 8362 0 1729
= 169 17
imp 8379 89
all 8380
imp 8381 89
spec 181 5 1729
= 330 0
imp 8384 89
all 8385
imp 8386 89
imp 97 1836
imp 8387 8388
spec 1975 0 1976
spec 8389 5 8390
mp 236 8391 1729
spec 97 5 1729
mp 8358 8392 8393
mp 8382 8383 8394
intro 8395
dne 8396
intro 8397
intro 8398
gen 8399
gen 8400
mp 8377 8378 8401
intro 8402
intro 8403
mp 8365 8366 8404
mp 451 1729 1729
= 169 531
imp 8407 89
all 8408
imp 8409 89
imp 1193 1091
imp 8410 8411
all 8412
all 8413
imp 8414 89
all 8415
imp 8416 89
imp 7059 89
all 8418
imp 1161 89
all 8420
imp 8421 89
= 511 244
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 242 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
all 8432
spec 746 252 1729
spec 8433 127 8434
spec 8422 5 8435
imp 7125 8091
imp 752 8437
all 8438
all 8439
imp 8440 89
all 8441
imp 8442 89
* 420 252
s 8444
= 169 8445
imp 8446 89
all 8447
imp 8448 89
* 1 8445
+ 8450 17
= 5 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8449 8456
imp 8457 89
imp 8204 8091
imp 399 8459
all 8460
all 8461
imp 8462 89
imp 8458 8463
imp 8464 89
imp 8465 89
all 8466
= 59 395
imp 8468 89
all 8469
imp 8470 89
imp 1556 8471
imp 308 8472
all 8473
* 531 395
s 8475
= 169 8476
imp 8477 89
all 8478
imp 8479 89
* 1 8476
+ 8481 17
= 5 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8480 8487
imp 8488 89
= 395 1186
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 1184 8494
imp 8495 89
= 112 1186
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 1184 8501
imp 8502 89
imp 8496 8503
imp 510 8504
all 8505
all 8506
imp 8507 89
imp 8489 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 1556 8513
imp 8474 8514
imp 1487 8515
= 59 309
imp 8517 89
all 8518
imp 8519 89
imp 451 8520
imp 308 8521
all 8522
= 5 7642
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 7641 8528
imp 8529 89
= 309 7118
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 7116 8535
imp 8536 89
= 112 7118
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 7116 8542
imp 8543 89
imp 8537 8544
imp 1069 8545
all 8546
all 8547
imp 8548 89
imp 8530 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 1774 8554
imp 8523 8555
imp 1869 8556
all 8557
= 400 1077
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 1075 8563
imp 8564 89
imp 8565 1091
imp 1069 8566
all 8567
all 8568
imp 8569 89
imp 1065 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 451 8575
imp 1058 8576
imp 499 8577
all 8578
all 8579
spec 1107 5 1729
spec 8580 112 8581
spec 8558 17 8582
spec 8516 1 8583
mp 945 8584 1729
imp 1887 8471
imp 308 8586
spec 8587 1 1729
mp 308 8588 1729
= 128 395
imp 8590 89
all 8591
imp 8592 89
imp 1840 108
imp 2893 8594
spec 124 112 2760
spec 8595 252 8596
mp 562 8597 1729
mp 8593 8598 1729
mp 1774 8589 8599
intro 8600
intro 8601
gen 8602
mp 952 8585 8603
= 1990 127
imp 8605 89
all 8606
imp 8607 89
imp 7921 108
imp 7265 8609
spec 124 395 2760
spec 8610 112 8611
* 420 309
s 8613
= 7 8614
imp 8615 89
all 8616
imp 8617 89
* 1 8614
+ 8619 5
= 400 8620
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
imp 8618 8625
imp 8626 89
imp 8627 1920
imp 1193 2055
all 8629
imp 7630 2097
all 8631
all 8632
spec 1112 395 1729
spec 8633 252 8634
spec 8630 17 8635
spec 8628 1 8636
mp 7059 8637 1729
mp 1887 8612 8638
mp 8608 8639 1729
mp 562 8604 8640
imp 7148 8503
imp 4840 8642
all 8643
all 8644
imp 8645 89
all 8646
imp 8647 89
spec 8646 1 1729
= 5 252
imp 8650 89
= 330 309
imp 8652 89
all 8653
imp 8654 89
= 395 7768
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 7767 8660
imp 8661 89
= 127 7768
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 7767 8667
imp 8668 89
imp 8662 8669
imp 8655 8670
= 252 7118
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 7116 8676
imp 8677 89
imp 8537 8678
imp 1445 8679
all 8680
spec 8681 5 1729
spec 8671 1 8682
mp 399 8683 1729
* 329 1509
s 8685
= 7 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 5
= 2306 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
imp 8699 8662
imp 8655 8700
imp 7172 8537
imp 1445 8702
all 8703
spec 8704 5 1729
spec 8701 1 8705
mp 399 8706 1729
mp 7125 8707 1729
mp 8204 8684 8708
intro 8709
spec 7268 252 7269
spec 7271 252 7272
mp 752 8712 1729
mp 2757 8711 8713
mp 8651 8714 1729
mp 399 8710 8715
mp 8091 1729 8716
intro 8717
* 6 400
s 8719
= 169 8720
imp 8721 89
all 8722
imp 8723 89
* 1 8720
+ 8725 17
= 127 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8724 8731
imp 8732 89
subst 2271 5 252 1729 2286
* 748 511
s 8735
= 7 8736
imp 8737 89
all 8738
imp 8739 89
* 1 8736
+ 8741 5
= 1509 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8740 8747
imp 8748 89
* 1888 400
s 8750
= 7 8751
imp 8752 89
all 8753
imp 8754 89
* 1 8751
+ 8756 5
= 127 8757
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 8755 8762
imp 8763 89
= 563 8736
imp 8765 89
all 8766
imp 8767 89
+ 8741 127
= 1509 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8768 8774
imp 8775 89
* 1888 1509
s 8777
= 1557 8778
imp 8779 89
all 8780
imp 8781 89
* 1 8778
+ 8783 252
= 2306 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8782 8789
imp 8790 89
= 7 8778
imp 8792 89
all 8793
imp 8794 89
+ 8783 5
= 2306 8796
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 8795 8801
imp 8802 89
imp 8803 1859
imp 8791 8804
* 1921 2306
s 8806
= 169 8807
imp 8808 89
all 8809
imp 8810 89
* 1 8807
+ 8812 17
= 2395 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8811 8818
imp 8819 89
= 7 8807
imp 8821 89
all 8822
imp 8823 89
+ 8812 5
= 2395 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8824 8830
imp 8831 89
imp 8832 104
imp 8820 8833
all 8834
* 329 2395
s 8836
= 169 8837
imp 8838 89
all 8839
imp 8840 89
* 1 8837
+ 8842 17
= 2478 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8841 8848
imp 8849 89
= 7 8837
imp 8851 89
all 8852
imp 8853 89
+ 8842 5
= 2478 8855
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8854 8860
imp 8861 89
imp 8862 104
imp 8850 8863
all 8864
all 8865
= 2578 664
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 662 8871
imp 8872 89
= 2578 676
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 675 8878
imp 8879 89
imp 8880 104
imp 8873 8881
all 8882
all 8883
all 8884
spec 689 511 1729
spec 8885 400 8886
spec 8866 252 8887
spec 8835 112 8888
spec 8805 1 8889
mp 8776 8890 1729
mp 8749 8891 1729
subst 8764 112 1 8892 1729
intro 8893
* 6 1509
s 8895
= 169 8896
imp 8897 89
all 8898
imp 8899 89
* 1 8896
+ 8901 17
= 2306 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8900 8907
imp 8908 89
= 1 395
refl 252
law 8911
subst 8910 252 5 8734 8912
subst 8909 5 252 8913 1729
mp 8749 8894 8914
subst 8733 252 5 8734 8915
mp 8091 1729 8916
intro 8917
mp 8651 8718 8918
intro 8919
dne 8920
intro 8921
intro 8922
gen 8923
gen 8924
mp 8440 8649 8925
intro 8926
intro 8927
mp 8462 1729 1729
intro 8929
intro 8930
mp 8464 1729 8931
intro 8932
dne 8933
mp 8462 8928 8934
intro 8935
mp 8458 1729 1729
intro 8937
intro 8938
mp 8464 1729 8939
intro 8940
dne 8941
mp 8458 8936 8942
intro 8943
mp 8465 8944 1729
mp 8648 1729 8945
intro 8946
gen 8947
mp 8467 8641 8948
intro 8949
dne 8950
mp 8443 1729 8951
intro 8952
gen 8953
mp 8419 8436 8954
intro 8955
dne 8956
mp 8417 1729 8957
intro 8958
gen 8959
mp 8330 8406 8960
intro 8961
dne 8962
intro 8963
= 25 168
imp 8965 89
all 8966
imp 8967 89
imp 186 108
imp 8968 8969
spec 124 193 2760
spec 8970 17 8971
spec 102 1 1729
mp 102 8972 8973
mp 1000 8974 1729
mp 451 8964 8975
intro 8976
intro 8977
gen 8978
mp 8354 8405 8979
mp 8333 8341 8980
intro 8981
intro 8982
intro 8983
gen 8984
gen 8985
gen 8986
gen 8987
mp 1146 8320 8988
intro 8989
mp 248 1729 1729
intro 8991
intro 8992
mp 250 1729 8993
intro 8994
dne 8995
+ 5 243
= 8997 127
spec 2891 243 1729
* 5 658
+ 17 9000
= 9001 1
subst 2242 127 244 1729 2244
= 25 42
spec 15 5 1729
spec 9004 243 9005
subst 9002 244 127 9003 9006
mp 8998 8999 9007
intro 9008
mp 2893 1729 9009
intro 9010
gen 9011
mp 247 8996 9012
intro 9013
dne 9014
intro 9015
gen 9016
gen 9017
gen 9018
gen 9019
mp 1113 8990 9020
intro 9021
* 6 252
s 9023
* 9024 1
* 8445 17
s 9026
= 9025 9027
imp 9028 89
all 9029
imp 9030 89
imp 5964 9031
all 9032
imp 9033 89
all 9034
imp 204 949
imp 308 9036
all 9037
* 6 395
s 9039
* 9040 1
* 7046 17
s 9042
= 9041 9043
imp 9044 89
all 9045
imp 9046 89
imp 1000 9047
all 9048
imp 9049 89
all 9050
imp 9051 89
imp 9038 9052
imp 945 9053
spec 1017 17 1729
spec 9054 5 9055
mp 499 9056 1729
mp 1058 9057 1729
= 330 8445
imp 9059 89
all 9060
imp 9061 89
+ 8450 112
= 5 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 9062 9068
imp 9069 89
imp 1161 8091
imp 399 9071
all 9072
all 9073
imp 9074 89
imp 9070 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
* 658 5
s 9081
* 657 252
+ 9083 17
* 9082 9084
+ 252 9085
= 9086 664
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 662 9091
imp 9092 89
* 8476 112
s 9094
* 8475 309
+ 9096 127
* 9095 9097
+ 309 9098
= 9099 1077
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 1075 9104
imp 9105 89
imp 1084 9106
imp 1069 9107
all 9108
all 9109
imp 9110 89
imp 9093 9111
imp 9112 89
s 643
* 237 127
+ 9115 5
* 9114 9116
+ 127 9117
spec 9078 9118 1729
= 25 657
imp 9120 89
all 9121
imp 9122 89
spec 1983 237 1984
= 128 657
imp 9125 89
all 9126
imp 9127 89
= 113 252
imp 9129 89
all 9130
imp 9131 89
imp 1840 121
imp 9132 9133
spec 3419 112 3420
spec 9134 237 9135
mp 2563 9136 1729
+ 6930 1
= 9138 657
imp 9139 89
all 9140
imp 9141 89
= 128 6930
imp 9143 89
all 9144
imp 9145 89
* 51 252
= 1501 9147
imp 9148 89
all 9149
imp 9150 89
+ 9147 1
= 9152 5
imp 9153 89
all 9154
imp 9155 89
imp 9156 1840
imp 9151 9157
spec 1854 6907 1855
spec 9158 237 9159
= 112 6907
spec 1860 6907 1861
= 1 6930
spec 56 112 1729
refl 6907
law 9165
subst 9163 6907 112 9164 9166
mp 9161 9162 9167
mp 9146 9160 9168
= 304 420
imp 9170 89
all 9171
imp 9172 89
= 9152 421
imp 9174 89
all 9175
imp 9176 89
imp 1840 9177
imp 9173 9178
= 304 531
imp 9180 89
all 9181
imp 9182 89
+ 6945 1
= 9184 532
imp 9185 89
all 9186
imp 9187 89
imp 108 9188
imp 9183 9189
all 9190
= 9184 148
imp 9192 89
all 9193
imp 9194 89
imp 108 9195
imp 499 9196
all 9197
all 9198
spec 157 51 1729
spec 9199 168 9200
spec 9191 112 9201
spec 9179 112 9202
spec 483 17 1729
mp 6213 9203 9204
spec 92 112 1729
mp 2828 9205 9206
mp 9142 9169 9207
mp 9128 9137 9208
mp 9123 9124 9209
mp 662 1729 9210
* 1 9116
+ 9212 127
* 9213 238
+ 9214 5
= 9118 9215
spec 9088 9213 1729
s 1032
* 9218 9084
+ 252 9219
* 1 9084
+ 9221 252
* 9222 658
+ 9223 17
= 9220 9224
* 8445 1
s 9226
* 8444 395
+ 9228 5
* 9227 9229
+ 395 9230
* 1 9229
+ 9232 395
* 9233 8445
+ 9234 5
= 9231 9235
all 9236
* 8476 1
s 9238
* 8475 17
+ 9240 5
* 9239 9241
+ 17 9242
* 1 9241
+ 9244 17
* 9245 8476
+ 9246 5
= 9243 9247
all 9248
all 9249
spec 1030 237 1729
spec 9250 127 9251
spec 9237 5 9252
spec 9225 1 9253
mp 9216 9217 9254
intro 9255
mp 9090 9211 9256
intro 9257
mp 9093 1729 9258
* 1071 1
= 9260 9098
imp 9261 89
all 9262
imp 9263 89
* 7605 1
= 9265 5
imp 9266 89
all 9267
imp 9268 89
+ 400 5
= 9270 7642
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 7641 9275
imp 9276 89
imp 9269 9277
imp 7649 9278
+ 9228 112
* 9027 9280
= 169 7651
imp 9282 89
all 9283
imp 9284 89
+ 7656 17
= 511 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9285 9291
imp 9292 89
* 7651 1
= 9294 5
imp 9295 89
all 9296
imp 9297 89
+ 511 5
= 9299 9286
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9285 9304
imp 9305 89
imp 9298 9306
imp 9293 9307
all 9308
= 169 8212
imp 9310 89
all 9311
imp 9312 89
+ 8217 17
= 1509 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9313 9319
imp 9320 89
* 8212 1
= 9322 5
imp 9323 89
all 9324
imp 9325 89
+ 1509 5
= 9327 9314
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9313 9332
imp 9333 89
imp 9326 9334
imp 9321 9335
all 9336
all 9337
= 2306 664
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 662 9343
imp 9344 89
+ 2306 5
= 9346 664
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 662 9351
imp 9352 89
imp 1036 9353
imp 9345 9354
all 9355
all 9356
all 9357
spec 1050 395 1729
spec 9358 252 9359
spec 9338 5 9360
spec 9309 1 9361
spec 9279 9281 9362
mp 1084 9363 1729
= 9260 9095
imp 9365 89
all 9366
imp 9367 89
* 748 309
s 9369
* 9370 127
s 9371
= 9265 9372
imp 9373 89
all 9374
imp 9375 89
* 9372 5
= 9265 9377
imp 9378 89
all 9379
imp 9380 89
imp 9376 9381
= 9294 17
imp 9383 89
all 9384
imp 9385 89
= 9294 69
imp 9387 89
all 9388
imp 9389 89
imp 9386 9390
all 9391
spec 893 9024 1729
spec 9392 9027 9393
spec 9382 9280 9394
* 6 309
s 9396
* 9397 1
= 9398 9372
imp 9399 89
all 9400
imp 9401 89
imp 3272 9402
spec 9403 5 1729
mp 1069 9404 1729
mp 9368 9395 9405
mp 9264 9364 9406
intro 9407
intro 9408
gen 9409
gen 9410
mp 9110 9259 9411
intro 9412
mp 9113 9119 9413
intro 9414
mp 9080 1729 9415
intro 9416
gen 9417
mp 9035 9058 9418
intro 9419
dne 9420
intro 9421
intro 9422
intro 9423
gen 9424
gen 9425
gen 9426
gen 9427
mp 1108 9022 9428
intro 9429
mp 662 1729 1729
intro 9431
intro 9432
mp 670 1729 9433
intro 9434
dne 9435
mp 662 1729 9436
mp 668 1729 1729
intro 9438
intro 9439
mp 670 1729 9440
intro 9441
dne 9442
+ 395 17
= 9444 9063
imp 9445 89
all 9446
imp 9447 89
= 9226 17
imp 9449 89
all 9450
+ 309 112
+ 8481 127
= 9452 9453
imp 9454 89
all 9455
imp 9456 89
* 8 8445
+ 9458 112
= 9444 9459
spec 9455 8 1729
* 18 8476
+ 9462 127
= 5101 9463
* 5 8445
+ 9465 112
= 1 309
refl 395
law 9468
subst 9467 395 9466 1729 9469
* 17 8476
+ 9471 127
+ 9472 1
= 9473 9463
* 8476 5
= 1 9475
refl 9226
law 9477
subst 9476 9226 17 1729 9478
subst 2188 17 9226 9479 2252
+ 9472 9475
= 9481 1
* 127 252
* 1 9483
* 5 9483
+ 253 112
+ 9485 9486
+ 5 9487
+ 3786 9488
+ 9484 9489
+ 1 9490
= 1 9463
= 9463 1
+ 9485 253
+ 5 9494
+ 3786 9495
+ 9484 9496
+ 1 9497
+ 9498 112
* 252 395
* 5 9500
* 17 9500
+ 9502 5616
+ 17 9503
+ 691 9504
+ 9501 9505
+ 5 9506
+ 9507 127
= 9508 1
+ 9497 112
+ 1 9510
+ 9506 127
+ 5 9512
= 9513 8
= 9512 1
+ 9496 112
+ 9484 9516
+ 9505 127
+ 9501 9518
+ 9501 1
= 9519 9520
= 9518 1
+ 9495 112
+ 3786 9523
+ 9504 127
+ 691 9525
= 9526 3762
= 9525 1
+ 9494 112
+ 5 9529
+ 9503 127
+ 17 9531
= 9532 25
+ 9503 1
+ 5616 1
+ 9502 9535
= 9534 9536
* 395 309
* 112 9538
+ 9539 5
+ 9540 1
+ 9539 8
= 9541 9542
all 9543
spec 23 9485 1729
spec 9544 253 9545
spec 9537 112 9546
refl 9530
law 9548
subst 9533 9529 9487 9547 9549
+ 9504 1
+ 17 9534
= 9551 9552
+ 112 8
= 159 9554
all 9555
spec 23 5 1729
spec 9556 9494 9557
spec 9553 112 9558
subst 9528 9530 9488 9550 9559
refl 9524
law 9561
subst 9527 9523 9488 9560 9562
+ 9505 1
+ 691 9551
= 9564 9565
+ 3767 5
+ 9567 1
+ 3767 8
= 9568 9569
all 9570
spec 23 3786 1729
spec 9571 9495 9572
spec 9566 112 9573
subst 9522 9524 9489 9563 9574
refl 9517
law 9576
subst 9521 9516 9489 9575 9577
+ 9506 1
+ 9501 9564
= 9579 9580
* 17 9538
+ 9582 5
+ 9583 1
+ 9582 8
= 9584 9585
all 9586
spec 23 9484 1729
spec 9587 9496 9588
spec 9581 112 9589
subst 9515 9517 9490 9578 9590
refl 9511
law 9592
subst 9514 9510 9490 9591 9593
+ 9507 1
+ 5 9579
= 9595 9596
spec 23 1 1729
spec 22 9497 9598
spec 9597 112 9599
subst 9509 9511 9491 9594 9600
+ 1 127
= 9463 9602
= 9462 1
+ 9483 252
+ 51 9605
* 13 9606
+ 5 17
+ 9500 395
+ 51 9609
* 9608 9610
= 9611 1
+ 9484 3786
+ 1 9613
+ 9614 9495
+ 9501 691
+ 5 9616
+ 9617 9504
= 9618 1
+ 9613 9495
+ 1 9620
+ 9616 9504
+ 5 9622
= 9623 8
+ 9616 1
+ 9501 3762
= 9625 9626
spec 9587 3786 9588
spec 9627 9495 9628
refl 9621
law 9630
subst 9624 9620 9497 9629 9631
+ 9617 1
+ 5 9625
= 9633 9634
spec 22 9613 9598
spec 9635 9495 9636
subst 9619 9621 9498 9632 9637
* 1 9606
* 5 9606
+ 9639 9640
* 5 9610
* 17 9610
+ 9642 9643
= 9644 1
+ 9614 9640
+ 9617 9643
= 9647 9633
= 9643 1
* 5 51
* 5 9605
+ 9650 9651
* 17 51
* 17 9609
+ 9653 9654
= 9655 1
+ 5 9651
+ 17 9654
= 9658 25
+ 9500 1
* 17 9660
+ 9502 70
= 9661 9662
* 112 8
+ 148 882
= 9664 9665
all 9666
spec 74 5 1729
spec 9667 9483 9668
spec 9663 252 9669
refl 9657
law 9671
subst 9659 9651 9494 9670 9672
+ 1 9654
= 9655 9674
refl 9652
law 9676
subst 9675 9650 5 4786 9677
subst 9656 9657 9495 9673 9678
* 17 304
+ 9653 70
= 9680 9681
spec 9667 51 9668
spec 9682 9605 9683
subst 9649 9652 9495 9679 9684
refl 9646
law 9686
subst 9648 9640 9495 9685 9687
+ 1 9643
= 9644 9689
= 9642 1
* 1 9605
+ 52 9692
* 5 9609
+ 9650 9694
= 9695 1
+ 1 9692
+ 5 9694
= 9698 8
* 5 9660
+ 9501 59
= 9700 9701
spec 74 1 1729
spec 73 9483 9703
spec 9702 252 9704
refl 9697
law 9706
subst 9699 9692 9613 9705 9707
+ 1 9694
= 9695 9709
spec 53 1 1729
refl 9693
law 9712
subst 9710 52 1 9711 9713
subst 9696 9697 9614 9708 9714
* 5 304
+ 9650 59
= 9716 9717
spec 73 51 9703
spec 9718 9605 9719
subst 9691 9693 9614 9715 9720
refl 9641
law 9722
subst 9690 9639 9614 9721 9723
subst 9645 9646 9615 9688 9724
* 9608 1
+ 59 70
= 9726 9727
spec 80 1 1729
spec 79 5 9729
spec 9728 9606 9730
subst 9612 9641 9615 9725 9731
subst 9612 9615 9498 9638 9732
* 13 8445
* 9608 8476
= 9735 9726
= 8476 1
+ 9605 51
+ 9609 51
= 9739 1
+ 51 252
+ 9483 9741
+ 9500 304
+ 51 9660
= 9743 9744
+ 9538 8
+ 9538 1
+ 5 9747
= 9746 9748
all 9749
spec 34 9483 1729
spec 9750 51 9751
spec 9745 252 9752
+ 9483 5144
+ 395 51
+ 9500 9755
= 9756 9660
+ 1 395
= 1843 9758
spec 15 252 1729
spec 9759 51 9760
refl 9754
law 9762
subst 9757 5144 9741 9761 9763
+ 9609 1
+ 9500 1843
= 9765 9766
+ 9538 5
+ 9768 1
= 9769 9746
all 9770
spec 23 9483 1729
spec 9771 252 9772
spec 9767 51 9773
subst 9740 9754 9742 9764 9774
subst 9740 9742 9606 9753 9775
s 9605
= 1 9739
+ 9605 0
s 9779
+ 9609 0
s 9781
= 9782 193
add0 9605
law 9784
refl 9780
law 9786
subst 9783 9779 9605 9785 9787
addS 9605 0
law 9789
subst 9740 9780 9777 9788 9790
refl 9738
law 9792
subst 9778 9738 9777 9791 9793
= 8476 193
= 8475 1
* 5130 252
* 9741 395
= 9798 1
+ 252 9483
spec 9759 9483 9760
+ 9147 9483
* 51 395
+ 9803 9500
+ 1 9500
= 9804 9805
spec 56 252 1729
refl 9802
law 9808
subst 9806 9147 252 9807 9809
* 9741 1
+ 55 4236
= 9811 9812
+ 51 5
* 9814 1
+ 55 59
= 9815 9816
all 9817
spec 80 51 1729
spec 9818 127 9819
spec 9813 252 9820
subst 9799 9802 9800 9810 9821
subst 9799 9800 9605 9801 9822
= 8475 4872
= 531 1
= 1 5144
= 5144 1
+ 127 0
s 9828
= 4711 193
add0 127
law 9831
refl 9829
law 9833
subst 9830 9828 127 9832 9834
addS 127 0
law 9836
subst 9827 9829 420 9835 9837
refl 5142
law 9839
subst 9826 5142 420 9838 9840
subst 9825 5142 5130 5147 9841
refl 8444
law 9843
subst 9824 420 5130 9842 9844
subst 9796 9797 9605 9823 9845
refl 8445
law 9847
subst 9795 8444 9605 9846 9848
subst 9737 9777 9738 9794 9849
subst 9737 9738 9606 9776 9850
refl 9734
law 9852
subst 9736 8445 9606 9851 9853
= 9462 8481
spec 9004 1 9005
refl 9458
law 9857
subst 9855 8 13 9856 9858
subst 9604 9734 9607 9854 9859
subst 9604 9607 9498 9733 9860
refl 9459
law 9862
subst 9603 9458 9498 9861 9863
subst 9493 9499 9491 9601 9864
subst 9492 9459 9491 9865 9863
+ 9488 9614
+ 5616 127
+ 9502 9868
+ 17 9869
+ 9870 9617
= 9871 1
+ 3786 9487
+ 9484 9873
+ 1 9874
+ 5 9875
+ 691 9869
+ 9501 9877
+ 5 9878
+ 17 9879
= 9880 1
+ 5 9874
+ 1 9882
+ 17 9878
+ 5 9884
= 9885 8
= 9884 1
+ 5 9873
+ 9484 9888
+ 17 9877
+ 9501 9890
= 9891 9520
+ 17 3762
+ 691 25
= 9893 9894
+ 5 113
= 9554 9896
all 9897
spec 34 5 1729
spec 9898 3786 9899
spec 9895 9487 9900
refl 9889
law 9902
subst 9892 9888 9489 9901 9903
+ 17 9520
+ 9501 25
= 9905 9906
spec 9898 9484 9899
spec 9907 9873 9908
subst 9887 9889 9490 9904 9909
refl 9883
law 9911
subst 9886 9882 9490 9910 9912
spec 9898 1 9899
spec 32 9874 9914
subst 9881 9883 9491 9913 9915
+ 9487 9614
+ 5 9917
+ 9869 9617
+ 17 9919
= 9920 25
= 9919 1
+ 3786 9486
+ 9484 9923
+ 1 9924
+ 9485 9925
+ 691 9868
+ 9501 9927
+ 5 9928
+ 9502 9929
= 9930 1
+ 9485 9924
+ 1 9932
+ 9502 9928
+ 5 9934
= 9935 8
= 9934 1
+ 9485 9923
+ 9484 9938
+ 9502 9927
+ 9501 9940
= 9941 9520
+ 9502 3762
+ 9502 1
+ 691 9944
= 9943 9945
+ 9539 1
+ 5 9947
= 9542 9948
all 9949
spec 34 9485 1729
spec 9950 3786 9951
spec 9946 9486 9952
refl 9939
law 9954
subst 9942 9938 9873 9953 9955
+ 9502 9520
+ 9501 9944
= 9957 9958
spec 9950 9484 9951
spec 9959 9923 9960
subst 9937 9939 9874 9956 9961
refl 9933
law 9963
subst 9936 9932 9874 9962 9964
+ 9502 8
+ 5 9944
= 9966 9967
spec 9950 1 9951
spec 9968 9924 9969
subst 9931 9933 9875 9965 9970
+ 9486 9614
+ 9485 9972
+ 9868 9617
+ 9502 9974
= 9975 9944
= 9974 1
+ 3786 112
+ 9484 9978
+ 1 9979
+ 253 9980
+ 691 127
+ 9501 9982
+ 5 9983
+ 5616 9984
= 9985 1
+ 253 9979
+ 1 9987
+ 5616 9983
+ 5 9989
= 9990 8
= 9989 1
+ 253 9978
+ 9484 9993
+ 5616 9982
+ 9501 9995
= 9996 9520
+ 5616 3762
+ 691 9535
= 9998 9999
+ 5842 8
+ 5842 1
+ 5 10002
= 10001 10003
all 10004
spec 34 253 1729
spec 10005 3786 10006
spec 10000 112 10007
refl 9994
law 10009
subst 9997 9993 9923 10008 10010
+ 5616 9520
+ 9501 9535
= 10012 10013
spec 10005 9484 10006
spec 10014 9978 10015
subst 9992 9994 9924 10011 10016
refl 9988
law 10018
subst 9991 9987 9924 10017 10019
+ 5616 8
+ 5 9535
= 10021 10022
spec 10005 1 10006
spec 10023 9979 10024
subst 9986 9988 9925 10020 10025
+ 112 9614
+ 253 10027
+ 127 9617
+ 5616 10029
= 10030 9535
= 10029 1
+ 112 9613
+ 1 10033
+ 127 9616
+ 5 10035
= 10036 8
= 10035 1
+ 112 3786
+ 9484 10039
+ 127 691
+ 9501 10041
= 10042 9520
= 128 9602
spec 15 112 1729
spec 10044 3786 10045
refl 10040
law 10047
subst 10043 10039 9978 10046 10048
+ 127 9520
+ 9501 128
= 10050 10051
+ 252 8
+ 5 1501
= 10053 10054
all 10055
spec 34 112 1729
spec 10056 9484 10057
spec 10052 3786 10058
subst 10038 10040 9979 10049 10059
refl 10034
law 10061
subst 10037 10033 9979 10060 10062
spec 10056 1 10057
spec 5137 9613 10064
subst 10032 10034 9980 10063 10065
refl 10028
law 10067
subst 10031 10027 9980 10066 10068
+ 9868 1
+ 5616 128
= 10070 10071
+ 5842 5
+ 10073 1
= 10074 10001
all 10075
spec 23 253 1729
spec 10076 112 10077
spec 10072 9614 10078
subst 9977 10028 9981 10069 10079
subst 9977 9981 9925 10026 10080
refl 9973
law 10082
subst 9976 9972 9925 10081 10083
+ 9869 1
+ 9502 10070
= 10085 10086
spec 9544 9486 9545
spec 10087 9614 10088
subst 9922 9973 9926 10084 10089
subst 9922 9926 9875 9971 10090
refl 9918
law 10092
subst 9921 9917 9875 10091 10093
+ 9870 1
+ 17 10085
= 10095 10096
spec 9556 9487 9557
spec 10097 9614 10098
subst 9872 9918 9876 10094 10099
subst 9872 9876 9491 9916 10100
+ 9488 9226
+ 9870 9475
= 10103 10095
= 9475 1
* 9606 1
* 9610 5
= 10107 1
* 9605 1
+ 55 10109
* 9609 5
+ 218 10111
= 10112 1
+ 1 10109
+ 5 10111
= 10115 8
= 10111 1
* 9483 1
+ 10118 4236
* 9500 5
* 395 5
+ 10120 10121
= 10122 1
+ 9484 4236
+ 9501 10121
= 10125 9520
* 395 1
= 10127 4872
spec 66 252 1729
spec 10128 1 10129
refl 10124
law 10131
subst 10126 4236 3786 10130 10132
+ 1 10121
= 10122 10134
= 10120 1
* 127 3786
* 252 691
= 10138 1
* 5006 252
* 253 1
* 5 4236
= 10141 10142
spec 85 127 5002
spec 10143 252 10144
* 4231 252
* 5017 395
= 10147 4872
= 4236 3786
spec 66 127 1729
spec 10149 1 10150
refl 10146
law 10152
subst 10148 4231 5006 10151 10153
= 1 10147
* 10121 1
* 395 59
= 10156 10157
all 10158
spec 86 127 1729
spec 10159 1 10160
spec 5020 252 10161
subst 10155 10146 10137 10162 10153
subst 10139 10146 10140 10154 10163
subst 10139 10140 9484 10145 10164
* 127 4236
* 252 10121
= 10167 4236
refl 10166
law 10169
subst 10168 4236 3786 10130 10170
* 9500 1
* 252 10127
= 10172 10173
spec 10159 252 10160
spec 10174 1 10175
subst 10136 10166 10137 10171 10176
subst 10136 10137 9484 10165 10177
refl 10119
law 10179
subst 10135 10118 9484 10178 10180
subst 10123 10124 9613 10133 10181
* 9609 1
+ 10172 10127
= 10183 10184
* 9768 1
* 9538 1
+ 10187 59
= 10186 10188
all 10189
spec 80 9483 1729
spec 10190 252 10191
spec 10185 1 10192
subst 10117 10119 9613 10182 10193
refl 10114
law 10195
subst 10116 10109 9613 10194 10196
+ 1 10111
= 10112 10198
spec 56 1 1729
refl 10110
law 10201
subst 10199 55 1 10200 10202
subst 10113 10114 9614 10197 10203
* 9610 1
+ 55 10183
= 10205 10206
spec 9818 9605 9819
spec 10207 1 10208
subst 10108 10110 9614 10204 10209
= 9475 64
subst 10211 8445 9606 9851 9478
subst 10105 10106 9614 10210 10212
refl 10102
law 10214
subst 10104 9226 9614 10213 10215
+ 1 9475
= 9481 10217
= 9472 1
= 9472 9602
= 9471 1
= 9471 70
refl 9465
law 10223
subst 10222 8445 9606 9851 10224
subst 10221 9640 9495 9685 10225
refl 9466
law 10227
subst 10220 9465 9495 10226 10228
subst 10219 9523 9488 9560 10229
+ 9466 9226
refl 10231
law 10232
subst 10218 9466 9488 10230 10233
subst 9482 10102 9867 10216 10234
subst 9482 9867 9491 10101 10235
subst 9482 9491 9459 9866 10236
subst 9474 9226 17 9480 10237
subst 9464 9466 395 9470 10238
mp 9460 9461 10239
intro 10240
mp 9457 1729 10241
intro 10242
gen 10243
mp 9451 1729 10244
intro 10245
dne 10246
mp 9448 1729 10247
intro 10248
gen 10249
mp 667 9443 10250
intro 10251
dne 10252
mp 1041 9437 10253
intro 10254
intro 10255
intro 10256
gen 10257
gen 10258
gen 10259
gen 10260
gen 10261
mp 1051 9430 10262
intro 10263
+ 4707 17
* 422 10265
+ 112 10266
= 10267 1
* 1 355
* 17 112
* 1 10270
* 112 112
* 17 10272
* 1 10273
+ 17 10270
+ 5 10275
+ 10274 10276
+ 10271 10277
+ 10269 10278
+ 64 10279
* 5 10265
+ 10281 112
* 10282 420
+ 10283 17
= 1 10284
= 10284 1
+ 10274 10275
+ 10271 10287
+ 10269 10288
+ 64 10289
+ 10290 5
* 5 6780
* 112 127
* 5 10293
* 127 127
* 112 10295
* 5 10296
+ 112 10293
+ 10297 10298
+ 10294 10299
+ 10292 10300
+ 1307 10301
+ 10302 17
= 10303 1
+ 10289 5
+ 64 10305
+ 10301 17
+ 1307 10307
+ 1307 1
= 10308 10309
= 10307 1
+ 10288 5
+ 10269 10312
+ 10300 17
+ 10292 10314
+ 10292 1
= 10315 10316
= 10314 1
+ 10287 5
+ 10271 10319
+ 10299 17
+ 10294 10321
+ 10294 1
= 10322 10323
= 10321 1
+ 10275 5
+ 10274 10326
+ 10298 17
+ 10297 10328
+ 10297 1
= 10329 10330
= 10328 1
+ 5 10270
+ 17 10333
+ 112 25
+ 17 113
= 10335 10336
spec 5138 5 5139
spec 10337 10270 10338
+ 10270 5
+ 17 10340
+ 10293 17
+ 112 10342
= 10343 113
+ 10293 1
+ 1 10293
= 10345 10346
spec 15 10270 1729
spec 10347 5 10348
refl 10341
law 10350
subst 10344 10340 10333 10349 10351
+ 10298 1
+ 112 10345
= 10353 10354
spec 5157 10270 5158
spec 10355 5 10356
subst 10332 10341 10334 10352 10357
subst 10332 10334 10276 10339 10358
refl 10327
law 10360
subst 10331 10326 10276 10359 10361
+ 10299 1
+ 10297 10353
= 10363 10364
* 252 252
* 127 10366
* 17 10367
+ 10368 5
+ 10369 1
+ 10368 8
= 10370 10371
all 10372
spec 23 10274 1729
spec 10373 10275 10374
spec 10365 5 10375
subst 10325 10327 10277 10362 10376
refl 10320
law 10378
subst 10324 10319 10277 10377 10379
+ 10300 1
+ 10294 10363
= 10381 10382
* 17 9483
+ 10384 5
+ 10385 1
+ 10384 8
= 10386 10387
all 10388
spec 23 10271 1729
spec 10389 10287 10390
spec 10383 5 10391
subst 10318 10320 10278 10380 10392
refl 10313
law 10394
subst 10317 10312 10278 10393 10395
+ 10301 1
+ 10292 10381
= 10397 10398
* 17 1219
+ 10400 5
+ 10401 1
+ 10400 8
= 10402 10403
all 10404
spec 23 10269 1729
spec 10405 10288 10406
spec 10399 5 10407
subst 10311 10313 10279 10396 10408
refl 10306
law 10410
subst 10310 10305 10279 10409 10411
+ 10302 1
+ 1307 10397
= 10413 10414
+ 10340 1
+ 10270 8
= 10416 10417
all 10418
spec 23 64 1729
spec 10419 10289 10420
spec 10415 5 10421
subst 10304 10306 10280 10412 10422
= 10284 42
= 10283 1
+ 10271 17
+ 64 10426
* 10427 5074
+ 10294 112
+ 1307 10429
* 10430 5130
= 10431 1
+ 64 10269
+ 10433 10288
+ 1307 10292
+ 10435 1
+ 1307 10316
= 10436 10437
spec 10419 10269 10420
spec 10438 10288 10439
* 64 5074
* 10426 5074
+ 10441 10442
* 1307 5130
* 10429 5130
+ 10444 10445
= 10446 1
+ 10433 10442
+ 10435 10445
= 10449 10436
= 10445 1
+ 10271 10274
+ 10452 10275
+ 10294 10297
+ 10454 1
+ 10294 10330
= 10455 10456
spec 10389 10274 10390
spec 10457 10275 10458
* 10271 5074
* 17 5074
+ 10460 10461
* 10294 5130
* 112 5130
+ 10463 10464
= 10465 1
+ 10452 10461
+ 10454 10464
= 10468 10455
= 10464 1
+ 9653 10270
* 112 51
+ 10472 10293
= 10473 10346
spec 53 17 1729
refl 10471
law 10476
subst 10474 9653 17 10475 10477
* 112 304
+ 10472 882
= 10479 10480
* 127 8
+ 4306 4231
= 10482 10483
all 10484
spec 74 17 1729
spec 10485 51 10486
spec 10481 112 10487
subst 10470 10471 10275 10478 10488
refl 10467
law 10490
subst 10469 10461 10275 10489 10491
+ 1 10464
= 10465 10493
= 10463 1
* 10271 51
* 10271 112
+ 10496 10497
* 10294 51
* 10294 127
+ 10499 10500
= 10501 1
+ 10271 10497
+ 10294 10500
= 10504 10323
= 10500 1
* 10270 112
* 1 10507
* 10293 127
* 5 10509
= 10510 59
* 10293 1
* 112 4231
= 10512 10513
all 5016
spec 86 17 1729
spec 10515 112 10516
spec 10514 112 10517
refl 10508
law 10519
subst 10511 10507 10273 10518 10520
* 10294 1
* 5 10512
= 10522 10523
spec 85 10270 5002
spec 10524 112 10525
subst 10506 10508 10274 10521 10526
refl 10503
law 10528
subst 10505 10497 10274 10527 10529
+ 1 10500
= 10501 10531
spec 53 10271 1729
refl 10498
law 10534
subst 10532 10496 10271 10533 10535
subst 10502 10503 10452 10530 10536
* 10294 304
+ 10499 10522
= 10538 10539
* 10384 8
* 10384 5
* 10384 1
+ 10542 10543
= 10541 10544
all 10545
spec 74 10271 1729
spec 10546 51 10547
spec 10540 112 10548
subst 10495 10498 10452 10537 10549
refl 10462
law 10551
subst 10494 10460 10452 10550 10552
subst 10466 10467 10453 10492 10553
* 10429 1
+ 10522 882
= 10555 10556
* 10385 1
+ 10543 59
= 10558 10559
all 10560
spec 80 10271 1729
spec 10561 17 10562
spec 10557 5074 10563
subst 10451 10462 10453 10554 10564
subst 10451 10453 10288 10459 10565
refl 10448
law 10567
subst 10450 10442 10288 10566 10568
+ 1 10445
= 10446 10570
= 10444 1
* 64 51
* 64 112
+ 10573 10574
* 1307 51
* 1307 127
+ 10576 10577
= 10578 1
+ 64 10574
+ 1307 10577
= 10581 10309
* 1307 1
* 5 70
= 10583 10584
spec 85 5 5002
spec 10585 112 10586
refl 10580
law 10588
subst 10582 10574 10269 10587 10589
+ 1 10577
= 10578 10591
spec 53 64 1729
refl 10575
law 10594
subst 10592 10573 64 10593 10595
subst 10579 10580 10433 10590 10596
* 1307 304
+ 10576 10583
= 10598 10599
* 10270 8
* 10270 5
* 10270 1
+ 10602 10603
= 10601 10604
all 10605
spec 74 64 1729
spec 10606 51 10607
spec 10600 112 10608
subst 10572 10575 10433 10597 10609
refl 10443
law 10611
subst 10571 10441 10433 10610 10612
subst 10447 10448 10434 10569 10613
* 10430 1
+ 10583 10555
= 10615 10616
* 10340 1
+ 10603 59
= 10618 10619
all 10620
spec 80 64 1729
spec 10621 10426 10622
spec 10617 5074 10623
subst 10432 10443 10434 10614 10624
subst 10432 10434 10290 10440 10625
* 10427 329
* 10430 420
= 10628 10615
= 420 1
spec 10044 51 10045
= 1 5142
= 5142 1
= 9829 193
add0 112
law 10635
refl 5109
law 10637
subst 10634 4819 112 10636 10638
addS 112 0
law 10640
subst 10633 5109 329 10639 10641
refl 5105
law 10643
subst 10632 5105 329 10642 10644
subst 10630 5105 5074 10631 10645
refl 10627
law 10647
subst 10629 329 5074 10646 10648
* 1 420
= 10283 10650
= 10282 1
+ 64 10271
+ 10653 17
+ 1307 10294
+ 10655 1
+ 1307 10323
= 10656 10657
spec 10419 10271 10420
spec 10658 17 10659
= 10282 5101
= 10281 1
* 1 10333
* 5 25
+ 1307 59
= 10664 10665
spec 73 5 9703
spec 10666 10270 10667
= 10281 59
= 10265 1
= 10265 42
spec 5007 17 5008
refl 1020
law 10673
subst 10671 934 10270 10672 10674
subst 10670 10340 10333 10349 10675
refl 1023
law 10677
subst 10669 1020 10333 10676 10678
subst 10662 10663 10653 10668 10679
refl 1024
law 10681
subst 10661 1023 10653 10680 10682
subst 10652 10654 10427 10660 10683
refl 1025
law 10685
subst 10651 1024 10427 10684 10686
subst 10425 10627 10428 10649 10687
subst 10425 10428 10290 10626 10688
refl 1026
law 10690
subst 10424 1025 10290 10689 10691
subst 10286 10291 10280 10423 10692
subst 10285 1026 10280 10693 10691
+ 10274 10333
+ 10271 10695
+ 10269 10696
+ 64 10697
+ 17 10698
+ 17 10293
+ 10297 10700
+ 10294 10701
+ 10292 10702
+ 1307 10703
+ 112 10704
= 10705 1
+ 17 10697
+ 64 10707
+ 112 10703
+ 1307 10709
= 10710 10309
= 10709 1
+ 17 10696
+ 10269 10713
+ 112 10702
+ 10292 10715
= 10716 10316
= 10715 1
+ 17 10695
+ 10271 10719
+ 112 10701
+ 10294 10721
= 10722 10323
= 10721 1
+ 10274 10334
+ 112 10700
+ 10297 10726
= 10727 10330
refl 10725
law 10729
subst 10728 10334 10276 10339 10730
+ 112 10330
+ 10297 113
= 10732 10733
spec 5138 10274 5139
spec 10734 10333 10735
subst 10724 10725 10277 10731 10736
refl 10720
law 10738
subst 10723 10719 10277 10737 10739
+ 112 10323
+ 10294 113
= 10741 10742
spec 5138 10271 5139
spec 10743 10695 10744
subst 10718 10720 10278 10740 10745
refl 10714
law 10747
subst 10717 10713 10278 10746 10748
+ 112 10316
+ 10292 113
= 10750 10751
spec 5138 10269 5139
spec 10752 10696 10753
subst 10712 10714 10279 10749 10754
refl 10708
law 10756
subst 10711 10707 10279 10755 10757
+ 112 10309
+ 1307 113
= 10759 10760
spec 5138 64 5139
spec 10761 10697 10762
subst 10706 10708 10280 10758 10763
= 10267 113
= 10266 1
+ 1 798
+ 51 10767
* 10768 10333
+ 5 452
+ 51 10770
* 10771 10700
= 10772 1
+ 10269 10452
+ 64 10774
+ 10333 10775
+ 10292 10454
+ 1307 10777
+ 10700 10778
= 10779 1
+ 10274 10270
+ 10271 10781
+ 10269 10782
+ 64 10783
+ 5 10784
+ 10297 10293
+ 10294 10786
+ 10292 10787
+ 1307 10788
+ 17 10789
= 10790 1
+ 5 10783
+ 64 10792
+ 17 10788
+ 1307 10794
= 10795 10309
= 10794 1
+ 5 10782
+ 10269 10798
+ 17 10787
+ 10292 10800
= 10801 10316
= 10800 1
+ 5 10781
+ 10271 10804
+ 17 10786
+ 10294 10806
= 10807 10323
+ 17 10330
+ 10297 25
= 10809 10810
spec 9898 10274 9899
spec 10811 10270 10812
refl 10805
law 10814
subst 10808 10804 10695 10813 10815
+ 17 10323
+ 10294 25
= 10817 10818
spec 9898 10271 9899
spec 10819 10781 10820
subst 10803 10805 10696 10816 10821
refl 10799
law 10823
subst 10802 10798 10696 10822 10824
+ 17 10316
+ 10292 25
= 10826 10827
spec 9898 10269 9899
spec 10828 10782 10829
subst 10797 10799 10697 10825 10830
refl 10793
law 10832
subst 10796 10792 10697 10831 10833
+ 17 10309
+ 1307 25
= 10835 10836
spec 9898 64 9899
spec 10837 10783 10838
subst 10791 10793 10698 10834 10839
+ 10270 10775
+ 5 10841
+ 10293 10778
+ 17 10843
= 10844 25
= 10843 1
+ 10270 10774
+ 64 10847
+ 10293 10777
+ 1307 10849
= 10850 10309
= 10849 1
+ 10270 10452
+ 10269 10853
+ 10293 10454
+ 10292 10855
= 10856 10316
= 10855 1
+ 10270 10274
+ 10271 10859
+ 10293 10297
+ 10294 10861
= 10862 10323
spec 10347 10274 10348
refl 10860
law 10865
subst 10863 10859 10781 10864 10866
+ 10293 10323
+ 10294 10345
= 10868 10869
+ 9483 8
+ 9483 1
+ 5 10872
= 10871 10873
all 10874
spec 34 10270 1729
spec 10875 10271 10876
spec 10870 10274 10877
subst 10858 10860 10782 10867 10878
refl 10854
law 10880
subst 10857 10853 10782 10879 10881
+ 10293 10316
+ 10292 10345
= 10883 10884
spec 10875 10269 10876
spec 10885 10452 10886
subst 10852 10854 10783 10882 10887
refl 10848
law 10889
subst 10851 10847 10783 10888 10890
+ 10293 10309
+ 1307 10345
= 10892 10893
spec 10875 64 10876
spec 10894 10774 10895
subst 10846 10848 10784 10891 10896
refl 10842
law 10898
subst 10845 10841 10784 10897 10899
+ 10700 1
+ 17 10345
= 10901 10902
spec 9556 10270 9557
spec 10903 10775 10904
subst 10780 10842 10785 10900 10905
subst 10780 10785 10698 10840 10906
* 51 10333
* 10767 10333
+ 10908 10909
* 51 10700
* 10770 10700
+ 10911 10912
= 10913 1
+ 10333 10909
+ 10700 10912
= 10916 10901
= 10912 1
+ 10269 10274
+ 10653 10919
+ 10292 10297
+ 10655 10921
= 10922 1
+ 10271 10919
+ 64 10924
+ 10294 10921
+ 1307 10926
= 10927 10309
+ 10294 10316
+ 10292 10323
= 10929 10930
+ 10384 1
+ 5 10932
= 10387 10933
all 10934
spec 34 10271 1729
spec 10935 10269 10936
spec 10931 10274 10937
refl 10925
law 10939
subst 10928 10924 10774 10938 10940
spec 10658 10919 10659
subst 10923 10925 10775 10941 10942
* 798 10333
+ 10663 10944
* 5 10700
* 452 10700
+ 10946 10947
= 10948 1
+ 10653 10944
+ 10655 10947
= 10951 10656
= 10947 1
* 798 5
* 798 10270
+ 10954 10955
* 452 17
* 452 10293
+ 10957 10958
= 10959 1
+ 10269 10955
+ 10292 10958
= 10962 10316
= 10958 1
* 112 10270
* 1 10965
* 127 10293
* 5 10967
= 10968 59
= 10967 1
* 934 112
* 4707 127
= 10972 5006
refl 10971
law 10974
subst 10973 934 10270 10672 10975
= 1 10972
* 4707 1
* 127 882
= 10978 10979
spec 5021 17 5022
spec 10980 112 10981
subst 10977 10971 10965 10982 10975
subst 10970 10971 10507 10976 10983
subst 10970 10507 10273 10518 10984
refl 10966
law 10986
subst 10969 10965 10273 10985 10987
spec 5001 10270 5003
subst 10964 10966 10274 10988 10989
refl 10961
law 10991
subst 10963 10955 10274 10990 10992
+ 1 10958
= 10959 10994
= 10957 1
* 1 148
* 5 146
= 10998 59
spec 5007 5 5008
refl 10997
law 11001
subst 10999 148 355 11000 11002
spec 5001 5 5003
subst 10996 10997 10269 11003 11004
refl 10956
law 11006
subst 10995 10954 10269 11005 11007
subst 10960 10961 10919 10993 11008
* 452 25
+ 10957 4999
= 11010 11011
* 6361 8
* 6361 5
* 6361 1
+ 11014 11015
= 11013 11016
all 11017
spec 74 798 1729
spec 11018 5 11019
spec 11012 10270 11020
subst 10953 10956 10919 11009 11021
refl 10950
law 11023
subst 10952 10944 10919 11022 11024
+ 1 10947
= 10948 11026
refl 10945
law 11028
subst 11027 10663 10653 10668 11029
subst 10949 10950 10920 11025 11030
* 10770 1
+ 59 4999
= 11032 11033
spec 79 798 9729
spec 11034 10333 11035
subst 10918 10945 10920 11031 11036
subst 10918 10920 10775 10943 11037
refl 10915
law 11039
subst 10917 10909 10775 11038 11040
+ 1 10912
= 10913 11042
= 10911 1
* 51 10270
+ 218 11045
* 51 10293
+ 6945 11047
= 11048 1
+ 5 11045
+ 17 11047
= 11051 25
spec 56 10270 1729
refl 11050
law 11054
subst 11052 11045 10270 11053 11055
+ 1 11047
= 11048 11057
spec 56 5 1729
refl 11046
law 11060
subst 11058 218 5 11059 11061
subst 11049 11050 10333 11056 11062
* 51 25
+ 6945 55
= 11064 11065
* 51 8
+ 218 55
= 11067 11068
all 11069
spec 74 51 1729
spec 11070 5 11071
spec 11066 10270 11072
subst 11044 11046 10333 11063 11073
refl 10910
law 11075
subst 11043 10908 10333 11074 11076
subst 10914 10915 10776 11041 11077
* 10771 1
+ 55 11032
= 11079 11080
spec 9818 10767 9819
spec 11081 10333 11082
subst 10773 10910 10776 11078 11083
subst 10773 10776 10698 10907 11084
* 10768 1020
* 10771 10265
= 11087 11079
refl 11086
law 11089
subst 11088 1020 10333 10676 11090
* 1 10265
= 10266 11092
= 422 1
+ 10767 51
+ 10770 51
= 11096 1
+ 51 798
+ 1 11098
+ 5 304
+ 51 8
= 11100 11101
spec 34 1 1729
spec 33 51 11103
spec 11102 798 11104
+ 798 51
+ 1 11106
+ 452 51
+ 5 11108
= 11109 8
+ 1 452
= 6356 11111
spec 15 798 1729
spec 11112 51 11113
refl 11107
law 11115
subst 11110 11106 11098 11114 11116
+ 10770 1
+ 5 6356
= 11118 11119
spec 22 798 9598
spec 11120 51 11121
subst 11097 11107 11099 11117 11122
subst 11097 11099 10768 11105 11123
s 10767
= 1 11096
+ 10767 0
s 11127
+ 10770 0
s 11129
= 11130 193
add0 10767
law 11132
refl 11128
law 11134
subst 11131 11127 10767 11133 11135
addS 10767 0
law 11137
subst 11097 11128 11125 11136 11138
refl 11095
law 11140
subst 11126 11095 11125 11139 11141
= 422 193
= 421 1
* 5074 1
* 5130 5
= 11146 1
+ 55 882
+ 218 4306
= 11149 1
+ 1 882
+ 5 4306
= 11152 8
refl 11151
law 11154
subst 11153 882 798 5009 11155
+ 1 4306
= 11149 11157
refl 11148
law 11159
subst 11158 55 1 10200 11160
subst 11150 11151 10767 11156 11161
* 5130 1
+ 55 4231
= 11163 11164
spec 9818 112 9819
spec 11165 1 11166
subst 11147 11148 10767 11162 11167
= 421 64
refl 616
law 11170
subst 11169 329 5074 10646 11171
subst 11144 11145 10767 11168 11172
refl 1019
law 11174
subst 11143 616 10767 11173 11175
subst 11094 11125 11095 11142 11176
subst 11094 11095 10768 11124 11177
refl 1021
law 11179
subst 11093 1019 10768 11178 11180
subst 10766 11086 10769 11091 11181
subst 10766 10769 10698 11085 11182
refl 1022
law 11184
subst 10765 1021 10698 11183 11185
subst 10268 10699 10280 10764 11186
subst 10268 10280 1026 10694 11187
gen 11188
gen 11189
gen 11190
gen 11191
mp 1031 10264 11192
intro 11193
imp 1000 9031
all 11195
imp 11196 89
all 11197
imp 11198 89
imp 204 11199
all 11200
spec 11200 1 1729
spec 92 1 1729
mp 92 11202 11203
intro 11204
imp 628 9031
all 11206
imp 11207 89
all 11208
imp 11209 89
imp 292 11210
imp 11200 11211
all 11212
= 7 0
imp 11214 89
all 11215
imp 11216 89
imp 11217 1009
all 11218
imp 11219 89
all 11220
imp 11221 89
imp 97 11222
ind 11200
* 6 112
s 11225
* 11226 1
* 238 0
s 11228
= 11227 11229
imp 11230 89
all 11231
imp 11232 89
imp 11217 11233
all 11234
spec 11220 0 1729
spec 181 1 1729
imp 97 186
imp 236 11238
imp 108 1836
imp 1582 11240
all 11241
spec 125 193 1729
spec 11242 0 11243
spec 11239 1 11244
mp 11217 11245 1729
mp 97 11246 2288
mp 180 11237 11247
intro 11248
dne 11249
intro 11250
gen 11251
mp 11235 11236 11252
intro 11253
intro 11254
mp 11223 11224 11255
spec 8970 5 8971
mp 102 11257 8973
mp 292 11258 1729
mp 204 1729 11259
= 7 420
imp 11261 89
all 11262
imp 11263 89
* 8476 17
s 11265
= 9041 11266
imp 11267 89
all 11268
imp 11269 89
imp 11264 11270
all 11271
imp 11272 89
all 11273
imp 11274 89
* 961 5
= 11276 9227
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
* 1071 5
= 11283 9239
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 5964 11290
imp 2828 11291
imp 8474 11292
imp 1487 11293
imp 1774 8520
imp 308 11295
all 11296
* 1148 5
s 9265
= 11298 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 292 11306
imp 2893 11307
imp 11297 11308
imp 1869 11309
all 11310
= 59 400
imp 11312 89
all 11313
imp 11314 89
imp 562 11315
imp 308 11316
all 11317
* 1180 5
* 7750 1
s 11320
= 11319 11321
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 292 11328
imp 956 11329
imp 11318 11330
imp 1916 11331
all 11332
all 11333
spec 977 112 1729
spec 11334 17 11335
spec 11311 17 11336
spec 11294 5 11337
mp 945 11338 1729
mp 952 11339 1729
mp 2766 11340 2953
mp 1201 11341 1729
= 7 531
imp 11343 89
all 11344
imp 11345 89
* 9370 17
s 11347
= 9398 11348
imp 11349 89
all 11350
imp 11351 89
imp 11346 11352
all 11353
imp 11354 89
all 11355
imp 11356 89
= 7 748
imp 11358 89
all 11359
imp 11360 89
* 8720 1
* 8751 17
s 11363
= 11362 11364
imp 11365 89
all 11366
imp 11367 89
imp 11361 11368
all 11369
imp 11370 89
all 11371
imp 11372 89
* 127 11348
+ 11374 17
* 9370 11375
s 11376
= 9398 11377
imp 11378 89
all 11379
imp 11380 89
imp 11346 11381
all 11382
* 17 9227
+ 11384 1
spec 11371 11385 1729
* 1180 1
= 11387 5
imp 11388 89
all 11389
imp 11390 89
s 9475
* 9095 11392
* 112 11392
+ 11394 5
* 8476 11395
s 11396
= 1 11377
* 9370 1
s 11399
* 127 11400
+ 11401 1
* 9370 11402
s 11403
* 9372 11400
= 11404 11405
* 8751 1
s 11407
* 5 11408
+ 11409 1
* 8751 11410
s 11411
* 8751 5
s 11413
* 11414 11408
= 11412 11415
all 11416
spec 988 8476 1729
spec 11417 112 11418
spec 11406 5 11419
refl 11397
law 11421
subst 11398 11397 11393 11420 11422
= 1 127
imp 11424 89
* 9372 11348
= 9398 11426
imp 11427 89
all 11428
imp 11429 89
* 8751 252
s 11431
= 11387 11432
imp 11433 89
all 11434
imp 11435 89
* 11432 5
= 11387 11437
imp 11438 89
all 11439
imp 11440 89
imp 11436 11441
= 9322 17
imp 11443 89
all 11444
imp 11445 89
= 9322 69
imp 11447 89
all 11448
imp 11449 89
imp 11446 11450
all 11451
* 193 395
s 11453
spec 893 11454 1729
spec 11452 9095 11455
spec 11442 11392 11456
= 7 252
imp 11458 89
all 11459
imp 11460 89
= 11362 11432
imp 11462 89
all 11463
imp 11464 89
imp 3272 11465
spec 11466 1 1729
spec 210 1 1729
spec 209 127 11468
spec 896 1 1729
spec 895 127 11470
mp 11346 11471 1729
mp 1556 11469 11472
mp 11425 11473 1729
mp 11461 11467 11474
mp 9402 11457 11475
mp 11430 1729 11476
intro 11477
* 8751 112
s 11479
* 11432 11480
= 11362 11481
imp 11482 89
all 11483
imp 11484 89
subst 3284 1 127 1729 3359
* 748 400
s 11487
* 11488 1
= 11489 5
imp 11490 89
all 11491
imp 11492 89
* 11392 9095
= 1 11426
* 9372 1
* 1 9372
= 11496 11497
spec 66 9095 1729
spec 11498 11392 11499
refl 11393
law 11501
subst 11495 11393 11494 11500 11502
* 7720 1
= 11504 11348
imp 11505 89
all 11506
imp 11507 89
= 11489 11480
imp 11509 89
all 11510
imp 11511 89
* 11480 5
= 11489 11513
imp 11514 89
all 11515
imp 11516 89
imp 11512 11517
* 1888 511
s 11519
* 11520 1
= 11521 17
imp 11522 89
all 11523
imp 11524 89
= 11521 69
imp 11526 89
all 11527
imp 11528 89
imp 11525 11529
all 11530
spec 893 7691 1729
spec 11531 11392 11532
spec 11518 9095 11533
* 7691 17
= 11535 11392
spec 11506 17 1729
mp 11536 11537 1729
intro 11538
mp 11508 11534 11539
subst 11493 11494 11393 11503 11540
subst 11485 127 1 11486 11541
mp 11430 1729 11542
intro 11543
mp 11425 11478 11544
intro 11545
dne 11546
subst 11391 11393 11397 11423 11547
intro 11548
gen 11549
mp 11383 11386 11550
intro 11551
mp 11373 1729 11552
intro 11553
gen 11554
mp 11279 1729 11555
intro 11556
dne 11557
mp 11357 1729 11558
intro 11559
gen 11560
mp 11282 11342 11561
intro 11562
dne 11563
mp 11275 1729 11564
intro 11565
gen 11566
mp 11198 11260 11567
intro 11568
dne 11569
intro 11570
intro 11571
gen 11572
mp 11213 11256 11573
mp 11201 11205 11574
intro 11575
intro 11576
gen 11577
gen 11578
mp 1018 11194 11579
intro 11580
s 148
* 17 11582
+ 11583 5
* 112 11584
s 11585
= 11586 1
* 17 17
* 5 11588
* 1 11589
+ 5812 1307
+ 11590 11591
+ 51 11592
s 934
* 11594 11582
= 1 11595
= 11595 1
+ 51 1307
+ 51 5812
* 11598 11599
+ 51 10270
+ 51 355
* 11601 11602
= 11603 1
+ 11590 1307
+ 11599 11605
* 5 10273
+ 11607 10270
+ 11602 11608
= 11609 1
+ 5812 11605
+ 51 11611
+ 355 11608
+ 51 11613
= 11614 304
+ 11607 1
+ 355 11616
+ 355 1
+ 11607 11618
= 11617 11619
+ 6780 8
+ 6780 1
+ 5 11622
= 11621 11623
all 11624
spec 34 5812 1729
spec 11625 11590 11626
spec 11620 1307 11627
refl 11612
law 11629
subst 11615 11611 11592 11628 11630
+ 11602 1
+ 51 11618
= 11632 11633
+ 9814 1
= 11635 11101
all 11636
spec 23 51 1729
spec 11637 5812 11638
spec 11634 11605 11639
subst 11610 11612 11593 11631 11640
* 51 11599
* 1307 11599
+ 11642 11643
* 51 11602
* 10270 11602
+ 11645 11646
= 11647 1
+ 11599 11643
+ 11602 11646
= 11650 11632
= 11646 1
+ 1307 11590
+ 10270 1
+ 1 10270
= 11654 11655
spec 15 1307 1729
spec 11656 11590 11657
* 1307 5812
+ 10576 11659
* 10270 51
* 10270 355
+ 11661 11662
= 11663 1
+ 1307 11659
+ 10270 11662
= 11666 11654
= 11662 1
* 1 11588
* 5 11669
* 5 10272
* 17 11671
= 11672 1
* 64 11588
spec 10585 11588 10586
* 59 11588
* 69 10272
* 1 10272
= 11677 11678
= 70 5812
spec 66 5 1729
spec 11680 1 11681
refl 11676
law 11683
subst 11679 59 64 11682 11684
= 1 11677
* 148 1
* 112 59
= 11687 11688
all 11689
spec 86 5 1729
spec 11690 1 11691
spec 84 11588 11692
subst 11686 11676 11670 11693 11684
subst 11673 11676 11674 11685 11694
subst 11673 11674 11590 11675 11695
* 17 5812
* 5 11697
* 112 355
* 17 11699
= 11700 70
= 11699 1
* 5812 17
* 355 1
* 5 882
= 11704 11705
spec 85 17 5002
spec 11706 17 11707
* 70 17
* 148 112
= 11710 798
= 882 798
spec 66 17 1729
spec 11712 1 11713
refl 11709
law 11715
subst 11711 70 5812 11714 11716
= 1 11710
spec 10515 1 10516
spec 11689 17 11719
subst 11718 11709 11697 11720 11716
subst 11702 11709 11703 11717 11721
subst 11702 11703 11669 11708 11722
refl 11698
law 11724
subst 11701 11697 11669 11723 11725
* 17 882
= 10603 11727
spec 11690 17 11691
spec 11728 5812 11729
subst 11668 11698 11670 11726 11730
subst 11668 11670 11590 11696 11731
refl 11665
law 11733
subst 11667 11659 11590 11732 11734
+ 1 11662
= 11663 11736
spec 53 1307 1729
refl 11660
law 11739
subst 11737 10576 1307 11738 11740
subst 11664 11665 11653 11735 11741
* 10270 304
+ 11661 10603
= 11743 11744
* 10293 8
* 10293 5
+ 11747 10512
= 11746 11748
all 11749
spec 74 1307 1729
spec 11750 51 11751
spec 11745 5812 11752
subst 11652 11660 11653 11742 11753
subst 11652 11653 11605 11658 11754
refl 11649
law 11756
subst 11651 11643 11605 11755 11757
+ 1 11646
= 11647 11759
= 11645 1
* 51 51
* 51 5812
+ 11762 11763
* 51 355
+ 11762 11765
= 11766 1
+ 51 11763
+ 51 11765
= 11769 304
spec 56 5812 1729
refl 11768
law 11772
subst 11770 11763 5812 11771 11773
+ 1 11765
= 11766 11775
spec 56 51 1729
refl 11764
law 11778
subst 11776 11762 51 11777 11779
subst 11767 11768 11599 11774 11780
* 51 304
+ 11762 55
= 11782 11783
spec 11070 51 11071
spec 11784 5812 11785
subst 11761 11764 11599 11781 11786
refl 11644
law 11788
subst 11760 11642 11599 11787 11789
subst 11648 11649 11606 11758 11790
* 11601 1
+ 55 10603
= 11792 11793
spec 9818 1307 9819
spec 11794 11599 11795
subst 11604 11644 11606 11791 11796
subst 11604 11606 11593 11641 11797
* 11598 979
* 11601 11582
= 11800 11792
= 11582 1
+ 5812 51
+ 1 355
= 11618 11804
spec 15 5812 1729
spec 11805 51 11806
s 5812
+ 355 51
= 1 11809
= 11809 1
+ 5812 0
s 11812
+ 355 0
s 11814
= 11815 193
add0 5812
law 11817
refl 11813
law 11819
subst 11816 11812 5812 11818 11820
addS 5812 0
law 11822
subst 11811 11813 11808 11821 11823
refl 11803
law 11825
subst 11810 11803 11808 11824 11826
= 11582 193
refl 979
law 11829
subst 11828 70 5812 11714 11830
subst 11802 11808 11803 11827 11831
subst 11802 11803 11599 11807 11832
refl 11799
law 11834
subst 11801 979 11599 11833 11835
* 1 11582
= 11595 11837
= 11594 1
+ 1307 51
spec 11656 51 11657
s 1307
+ 10270 51
= 1 11843
= 11843 1
+ 1307 0
s 11846
+ 10270 0
s 11848
= 11849 193
add0 1307
law 11851
refl 11847
law 11853
subst 11850 11846 1307 11852 11854
addS 1307 0
law 11856
subst 11845 11847 11842 11855 11857
refl 11840
law 11859
subst 11844 11840 11842 11858 11860
= 11594 193
spec 11712 5 11713
refl 984
law 11864
subst 11862 69 1307 11863 11865
subst 11839 11842 11840 11861 11866
subst 11839 11840 11598 11841 11867
refl 985
law 11869
subst 11838 984 11598 11868 11870
subst 11597 11799 11600 11836 11871
subst 11597 11600 11593 11798 11872
subst 11596 985 11593 11873 11870
+ 11592 51
+ 355 10270
+ 11607 11876
+ 11877 51
= 11878 1
+ 51 11591
+ 11590 11880
+ 11607 304
+ 51 11616
= 11882 11883
* 17 10296
+ 11885 8
+ 11885 1
+ 5 11887
= 11886 11888
all 11889
spec 34 11590 1729
spec 11890 51 11891
spec 11884 11591 11892
+ 11591 51
+ 11590 11894
+ 11876 51
+ 11607 11896
= 11897 11616
= 11896 1
+ 5812 11598
+ 355 304
= 11901 11633
spec 11625 51 11626
spec 11902 1307 11903
+ 5812 11840
+ 355 11843
= 11906 11618
refl 11905
law 11908
subst 11907 11840 11598 11841 11909
+ 11876 1
+ 355 11654
= 11911 11912
+ 6780 5
+ 11914 1
= 11915 11621
all 11916
spec 23 5812 1729
spec 11917 1307 11918
spec 11913 51 11919
subst 11899 11905 11900 11910 11920
subst 11899 11900 11880 11904 11921
refl 11895
law 11923
subst 11898 11894 11880 11922 11924
+ 11877 1
+ 11607 11911
= 11926 11927
+ 11885 5
+ 11929 1
= 11930 11886
all 11931
spec 23 11590 1729
spec 11932 11591 11933
spec 11928 51 11934
subst 11879 11895 11881 11925 11935
subst 11879 11881 11593 11893 11936
s 11592
= 1 11878
+ 11592 0
s 11940
+ 11877 0
s 11942
= 11943 193
add0 11592
law 11945
refl 11941
law 11947
subst 11944 11940 11592 11946 11948
addS 11592 0
law 11950
subst 11879 11941 11938 11949 11951
refl 11875
law 11953
subst 11939 11875 11938 11952 11954
= 11586 193
= 11585 1
* 1 1307
+ 11958 5
+ 1 11959
* 17 11960
* 5 10270
+ 11962 17
+ 5 11963
* 112 11964
= 11965 1
* 17 11959
+ 70 11967
* 112 11963
+ 148 11969
= 11970 1
+ 5812 11967
+ 355 11969
= 11973 11618
= 11969 1
* 17 11958
+ 11976 69
* 112 11962
+ 11978 934
= 11979 1
+ 11590 69
+ 11607 934
= 11982 11616
refl 11981
law 11984
subst 11983 69 1307 11863 11985
+ 1 934
= 11979 11987
= 11978 1
* 17 1307
* 1 11990
* 5 10965
= 11992 59
= 10965 1
* 1307 17
spec 11728 17 11729
* 69 17
= 10971 798
refl 11997
law 11999
subst 11998 69 1307 11863 12000
= 1 10971
* 934 1
* 112 70
= 12003 12004
spec 10515 5 10516
spec 12005 17 12006
subst 12002 11997 11990 12007 12000
subst 11994 11997 11995 12001 12008
subst 11994 11995 11589 11996 12009
refl 11991
law 12011
subst 11993 11990 11589 12010 12012
* 5812 1307
spec 11706 1307 11707
* 70 1307
* 148 10270
= 12017 10271
refl 12016
law 12019
subst 12018 70 5812 11714 12020
= 1 12017
spec 11689 1307 11719
subst 12022 12016 11976 12023 12020
subst 11989 12016 12014 12021 12024
subst 11989 12014 11991 12015 12025
subst 11989 11991 11590 12013 12026
refl 11977
law 12028
subst 11988 11976 11590 12027 12029
subst 11980 11981 11605 11986 12030
+ 11962 1
* 112 12032
+ 11978 882
= 12033 12034
spec 10485 11958 10486
spec 12035 5 12036
subst 11975 11977 11605 12031 12037
refl 11972
law 12039
subst 11974 11967 11605 12038 12040
+ 1 11969
= 11970 12042
refl 11968
law 12044
subst 12043 70 5812 11714 12045
subst 11971 11972 11611 12041 12046
spec 10485 1 10486
spec 9666 11959 12048
subst 11966 11968 11611 12047 12049
subst 11966 11611 11592 11628 12050
= 11585 882
= 11584 1
+ 11959 1
+ 11963 5
= 12055 1
+ 11958 13
+ 11962 8
+ 5 12032
= 12058 12059
* 17 10293
+ 12061 8
+ 12061 1
+ 5 12063
= 12062 12064
all 12065
spec 34 11958 1729
spec 12066 1 12067
spec 12060 5 12068
+ 11958 8
+ 11962 18
= 12071 12032
refl 12070
law 12073
subst 12072 8 13 9856 12074
+ 11963 1
+ 11962 25
= 12076 12077
+ 12061 5
+ 12079 1
= 12080 12062
all 12081
spec 23 11958 1729
spec 12082 5 12083
spec 12078 1 12084
subst 12056 12070 12057 12075 12085
subst 12056 12057 11960 12069 12086
= 11584 13
= 11583 1
* 5 11599
* 17 11602
= 12091 1
+ 5 11958
spec 9004 11958 9005
* 5 5812
+ 9650 12095
* 17 355
+ 9653 12097
= 12098 1
+ 5 12095
+ 17 12097
= 12101 25
= 12097 1
* 64 17
spec 10585 17 10586
* 59 17
* 69 112
= 12107 798
refl 12106
law 12109
subst 12108 59 64 11682 12110
= 1 12107
spec 84 17 11692
subst 12112 12106 12095 12113 12110
subst 12103 12106 12104 12111 12114
subst 12103 12104 11958 12105 12115
refl 12100
law 12117
subst 12102 12095 11958 12116 12118
+ 1 12097
= 12098 12120
refl 12096
law 12122
subst 12121 9650 5 4786 12123
subst 12099 12100 12093 12119 12124
spec 9682 5812 9683
subst 12092 12096 12093 12125 12126
subst 12092 12093 11959 12094 12127
= 11583 70
refl 980
law 12130
subst 12129 979 11599 11833 12131
subst 12089 12090 11959 12128 12132
refl 981
law 12134
subst 12088 980 11959 12133 12135
subst 12053 12054 11960 12087 12136
refl 982
law 12138
subst 12052 981 11960 12137 12139
subst 11957 11961 11592 12051 12140
refl 983
law 12142
subst 11956 982 11592 12141 12143
subst 11587 11938 11875 11955 12144
subst 11587 11875 11593 11937 12145
subst 11587 11593 985 11874 12146
gen 12147
gen 12148
gen 12149
mp 989 11581 12150
intro 12151
* 7046 5
* 7691 1
s 12154
= 12153 12155
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
= 58 252
imp 12163 89
all 12164
spec 8473 193 1729
spec 483 1 1729
mp 483 12166 12167
imp 1117 186
imp 8324 12169
spec 11242 17 11243
spec 12170 112 12171
+ 193 5
= 12173 17
spec 998 5 1729
+ 6 17
= 12176 1
+ 51 13
+ 168 5
= 1 12179
= 12179 1
+ 5072 5
= 12182 1
+ 51 18
= 12184 304
refl 11101
law 12186
subst 12185 8 13 9856 12187
+ 5072 1
+ 51 25
= 12189 12190
spec 11637 5 11638
spec 12191 1 12192
subst 12183 11101 12178 12188 12193
= 12179 13
= 168 1
+ 5 51
spec 9004 51 9005
= 1 5100
= 5100 1
+ 5 0
s 12201
= 5108 193
add0 5
law 12204
refl 12202
law 12206
subst 12203 12201 5 12205 12207
addS 5 0
law 12209
subst 12200 12202 6 12208 12210
refl 12197
law 12212
subst 12199 12197 6 12211 12213
subst 12196 12197 9814 12198 12214
refl 7
law 12216
subst 12195 6 9814 12215 12217
subst 12181 11635 12178 12194 12218
subst 12180 7 12178 12219 12217
+ 304 5
spec 11637 1 11638
spec 11636 5 12222
= 12176 42
+ 1 51
spec 15 1 1729
spec 14 51 12226
= 1 12197
= 12197 1
+ 1 0
s 12230
= 12202 193
add0 1
law 12233
refl 12231
law 12235
subst 12232 12230 1 12234 12236
addS 1 0
law 12238
subst 12229 12231 193 12237 12239
refl 12225
law 12241
subst 12228 12225 193 12240 12242
subst 2184 12225 304 12227 12243
refl 12173
law 12245
subst 12224 193 304 12244 12246
subst 12177 12221 12178 12223 12247
subst 12177 12178 7 12220 12248
subst 12177 7 17 1729 12249
mp 12174 12175 12250
intro 12251
mp 1000 12172 12252
mp 3159 12253 1729
mp 5964 12168 12254
* 8614 5
s 11504
= 12256 12257
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
* 7046 1
* 7045 7045
* 7045 12266
s 12267
= 12265 12268
imp 12269 89
all 12270
= 304 7045
imp 12272 89
all 12273
imp 12274 89
spec 932 957 1729
= 304 421
imp 12277 89
all 12278
imp 12279 89
imp 308 12280
imp 9173 12281
spec 816 168 1729
spec 12282 252 12283
mp 6213 12284 9204
mp 1869 12285 1729
mp 12275 12276 12286
* 531 400
s 12288
* 12289 5
s 11489
= 12290 12291
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
* 420 17
* 420 8613
* 12299 12300
+ 12301 5
* 8614 12302
= 12303 12257
imp 12304 89
all 12305
imp 12306 89
* 329 7045
* 3319 12308
+ 12309 1
spec 12296 12310 1729
* 7046 12310
* 7691 12309
s 12313
= 12312 12314
spec 12305 12309 1729
= 12303 1
* 7046 12309
+ 12318 12265
* 8614 12301
+ 12320 12256
= 12321 1
+ 12318 12268
* 8613 8613
* 8613 12324
s 12325
+ 12320 12326
= 12327 1
* 1070 12309
s 12329
+ 12318 12330
* 7604 12301
s 12332
+ 12320 12333
= 12334 1
+ 7046 1070
* 12336 12309
s 12337
+ 8614 7604
* 12339 12301
s 12340
* 1 12301
s 12342
= 12341 12343
= 1 7720
= 7720 1
+ 329 168
* 12347 395
s 12348
+ 420 329
* 12350 309
s 12351
= 12352 1
+ 7045 1070
s 12354
= 1 12339
+ 8614 1
+ 8613 1
s 12358
= 12357 12359
spec 11 7045 1729
spec 12360 1070 12361
refl 12336
law 12363
subst 12356 12336 12355 12362 12364
= 12352 193
* 12350 1
+ 600 616
= 12367 12368
+ 531 5
* 12370 1
* 531 1
+ 12372 59
= 12371 12373
all 12374
spec 80 329 1729
spec 12375 168 12376
spec 12369 395 12377
refl 12349
law 12379
subst 12366 12348 12354 12378 12380
subst 12353 12355 12336 12365 12381
s 4895
= 7720 12383
+ 329 17
s 12385
= 1 12350
addS 329 17
law 12388
refl 12347
law 12390
subst 12387 12347 12386 12389 12391
= 531 193
+ 420 112
= 1 12394
refl 12385
law 12396
subst 12395 12385 127 1729 12397
refl 420
law 12399
subst 12393 127 12385 12398 12400
subst 9825 12386 12347 12392 12401
refl 7691
law 12403
subst 12384 420 12347 12402 12404
subst 12346 12349 12336 12382 12405
subst 12345 7691 12336 12406 12404
refl 12338
law 12408
subst 12344 12336 7691 12407 12409
+ 12318 12329
s 12411
+ 12320 12332
s 12413
= 12414 193
= 1 12340
* 12339 1
* 8614 1
* 7604 1
+ 12418 12419
= 12417 12420
+ 12289 5
* 12422 1
* 12289 1
+ 12424 59
= 12423 12425
all 12426
spec 80 7046 1729
spec 12427 1070 12428
spec 12421 12309 12429
refl 12337
law 12431
subst 12416 12337 12411 12430 12432
refl 12412
law 12434
subst 12415 12411 12337 12433 12435
addS 12318 12329
law 12437
subst 12335 12412 12338 12436 12438
subst 12335 12338 12314 12410 12439
+ 12320 193
= 12327 12441
= 1 12332
= 12332 1
* 168 3319
* 395 12308
* 12445 12446
* 309 12300
* 1 12448
= 12449 12325
* 329 12299
= 1 12451
= 12451 1
* 168 5
* 329 12454
* 329 17
* 420 12456
= 12457 600
refl 12455
law 12459
subst 12458 12454 395 1729 12460
+ 11962 355
+ 1307 12462
+ 5 12463
= 1 12457
= 12457 1
+ 5 1307
* 5074 12467
* 5130 10275
= 12469 1
+ 12467 12462
+ 10275 1
+ 17 11654
= 12472 12473
spec 9556 1307 9557
spec 12474 12462 12475
* 51 12467
* 112 12467
+ 12477 12478
* 51 10275
* 127 10275
+ 12480 12481
= 12482 1
+ 12467 12478
+ 10275 12481
= 12485 12472
= 12481 1
+ 355 11962
+ 1 6780
= 11622 12489
spec 15 355 1729
spec 12490 11962 12491
* 112 1307
+ 148 12493
* 127 10270
+ 146 12495
= 12496 1
+ 355 12493
+ 6780 12495
= 12499 11622
= 12495 1
* 5 934
* 17 4707
= 12503 70
refl 12502
law 12505
subst 12504 934 10270 10672 12506
* 355 17
* 6780 1
* 17 4231
= 12509 12510
spec 11690 112 11691
spec 12511 17 12512
* 148 17
* 146 112
= 12515 798
refl 12514
law 12517
subst 12516 148 355 11000 12518
= 1 12515
* 146 1
* 127 70
= 12521 12522
spec 5021 5 5022
spec 12523 17 12524
subst 12520 12514 12493 12525 12518
subst 12501 12514 12508 12519 12526
subst 12501 12508 12502 12513 12527
subst 12501 12502 11962 12507 12528
refl 12498
law 12530
subst 12500 12493 11962 12529 12531
+ 1 12495
= 12496 12533
refl 12494
law 12535
subst 12534 148 355 11000 12536
subst 12497 12498 12488 12532 12537
* 127 25
+ 146 4231
= 12539 12540
* 252 8
+ 5017 4236
= 12542 12543
all 12544
spec 74 112 1729
spec 12545 5 12546
spec 12541 1307 12547
subst 12487 12494 12488 12538 12548
subst 12487 12488 12462 12492 12549
refl 12484
law 12551
subst 12486 12478 12462 12550 12552
+ 1 12481
= 12482 12554
= 12480 1
* 51 1307
+ 218 12557
+ 6945 11045
= 12559 1
+ 5 12557
+ 17 11045
= 12562 25
spec 56 1307 1729
refl 12561
law 12565
subst 12563 12557 1307 12564 12566
+ 1 11045
= 12559 12568
refl 12558
law 12570
subst 12569 218 5 11059 12571
subst 12560 12561 12467 12567 12572
spec 11066 1307 11072
subst 12556 12558 12467 12573 12574
refl 12479
law 12576
subst 12555 12477 12467 12575 12577
subst 12483 12484 12471 12553 12578
spec 11165 12467 11166
subst 12470 12479 12471 12579 12580
subst 12470 12471 12464 12476 12581
* 5074 12454
* 5130 12456
= 12584 11163
= 12456 1
* 5072 5
* 5074 17
= 12588 1
+ 218 69
+ 6945 934
= 12591 1
+ 5 69
+ 17 934
= 12594 25
refl 12593
law 12596
subst 12595 69 1307 11863 12597
= 12591 11987
refl 12590
law 12600
subst 12599 218 5 11059 12601
subst 12592 12593 12467 12598 12602
= 11145 11148
spec 9818 17 9819
spec 12604 5 12605
subst 12589 12590 12467 12603 12606
= 12456 5812
refl 12454
law 12609
subst 12608 168 5072 5120 12610
subst 12586 12587 12467 12607 12611
refl 12583
law 12613
subst 12585 12454 12467 12612 12614
* 1 12456
= 12457 12616
subst 12617 329 5074 10646 12460
subst 12466 12583 12468 12615 12618
subst 12466 12468 12464 12582 12619
subst 12465 12455 12464 12620 12460
+ 5 355
* 5072 12622
+ 17 6780
* 5074 12624
= 12625 1
+ 1307 11962
+ 12622 12627
+ 10270 12061
+ 12624 12629
= 12630 1
+ 355 12627
+ 5 12632
+ 6780 12629
+ 17 12634
= 12635 25
= 12634 1
+ 1307 12488
+ 6780 12061
+ 10270 12639
= 12640 11654
refl 12638
law 12642
subst 12641 12488 12462 12492 12643
+ 6780 11654
+ 10270 11622
= 12645 12646
+ 1219 8
+ 1219 1
+ 5 12649
= 12648 12650
all 12651
spec 34 355 1729
spec 12652 1307 12653
spec 12647 11962 12654
subst 12637 12638 12463 12644 12655
refl 12633
law 12657
subst 12636 12632 12463 12656 12658
+ 12624 1
+ 17 11622
= 12660 12661
spec 9556 355 9557
spec 12662 12627 12663
subst 12631 12633 12464 12659 12664
* 51 12622
* 17 12622
+ 12666 12667
* 51 12624
* 112 12624
+ 12669 12670
= 12671 1
+ 12622 12667
+ 12624 12670
= 12674 12660
= 12670 1
+ 69 12097
* 112 6780
+ 934 12678
= 12679 1
+ 1307 12097
+ 10270 12678
= 12682 11654
= 12678 1
* 1307 112
spec 11728 112 11729
* 934 127
= 12687 5006
refl 12107
law 12689
subst 12688 69 1307 11863 12690
= 1 12687
spec 12005 112 12006
subst 12692 12107 12097 12693 12690
subst 12684 12107 12685 12691 12694
subst 12684 12685 11962 12686 12695
refl 12681
law 12697
subst 12683 12097 11962 12696 12698
+ 1 12678
= 12679 12700
refl 12677
law 12702
subst 12701 69 1307 11863 12703
subst 12680 12681 12627 12699 12704
* 112 25
+ 934 882
= 12706 12707
spec 10485 5 10486
spec 12708 355 12709
subst 12676 12677 12627 12705 12710
refl 12673
law 12712
subst 12675 12667 12627 12711 12713
+ 1 12670
= 12671 12715
= 12669 1
+ 218 11765
* 51 6780
+ 6945 12719
= 12720 1
+ 5 11765
+ 17 12719
= 12723 25
spec 56 355 1729
refl 12722
law 12726
subst 12724 11765 355 12725 12727
+ 1 12719
= 12720 12729
refl 12718
law 12731
subst 12730 218 5 11059 12732
subst 12721 12722 12622 12728 12733
spec 11066 355 11072
subst 12717 12718 12622 12734 12735
refl 12668
law 12737
subst 12716 12666 12622 12736 12738
subst 12672 12673 12628 12714 12739
spec 12604 12622 12605
subst 12626 12668 12628 12740 12741
subst 12626 12628 12464 12665 12742
* 5072 3319
* 5074 12299
= 12745 11145
= 12299 1
* 5074 5
* 5130 17
= 12749 1
+ 218 148
+ 6945 146
= 12752 1
+ 5 148
+ 17 146
= 12755 25
refl 12754
law 12757
subst 12756 148 355 11000 12758
+ 1 146
= 12752 12760
refl 12751
law 12762
subst 12761 218 5 11059 12763
subst 12753 12754 12622 12759 12764
spec 11165 5 11166
subst 12750 12751 12622 12765 12766
= 12299 5812
refl 3319
law 12769
subst 12768 329 5074 10646 12770
subst 12747 12748 12622 12767 12771
refl 12744
law 12773
subst 12746 3319 12622 12772 12774
* 1 12299
= 12451 12776
refl 12445
law 12778
subst 12777 168 5072 5120 12779
subst 12453 12744 12623 12775 12780
subst 12453 12623 12464 12743 12781
subst 12453 12464 12455 12621 12782
subst 12453 12455 7045 12461 12783
subst 12452 12445 7045 12784 12779
* 8613 1
= 12786 12325
= 1 12448
= 12448 1
* 395 329
* 12790 7045
* 309 420
* 12792 8613
* 1 8613
= 12793 12794
* 309 1
= 12796 4895
spec 66 395 1729
spec 12797 329 12798
refl 12791
law 12800
subst 12795 12790 7045 12799 12801
= 1 12793
* 12792 1
* 309 600
= 12804 12805
* 400 5
* 12807 1
* 400 59
= 12808 12809
all 12810
spec 86 395 1729
spec 12811 329 12812
spec 12806 7045 12813
subst 12803 12791 12446 12814 12801
subst 12789 12791 12266 12802 12815
refl 12446
law 12817
subst 12788 12446 12266 12816 12818
refl 12267
law 12820
subst 12787 12266 12446 12819 12821
subst 12450 7045 12445 12785 12822
* 12299 1
* 7604 12824
* 12451 12796
= 12825 12826
* 7650 59
* 400 1
* 421 12829
= 12828 12830
all 12831
* 531 17
* 12833 59
* 532 70
= 12834 12835
all 12836
all 12837
spec 940 168 1729
spec 12838 395 12839
spec 12832 3319 12840
spec 12827 12308 12841
subst 12444 12447 12267 12823 12842
refl 12329
law 12844
subst 12443 12329 12267 12843 12845
refl 12323
law 12847
subst 12442 12267 12329 12846 12848
subst 12328 12331 12314 12440 12849
+ 12320 1
= 12321 12851
refl 12319
law 12853
subst 12852 12265 12268 1729 12854
subst 12322 12323 12314 12850 12855
+ 12301 1
* 8614 12857
+ 12320 12418
= 12858 12859
* 12289 8
+ 12290 12424
= 12861 12862
all 12863
spec 74 7046 1729
spec 12864 12309 12865
spec 12860 1 12866
subst 12317 12319 12314 12856 12867
mp 12315 12316 12868
intro 12869
mp 12307 12311 12870
intro 12871
mp 12298 1729 12872
intro 12873
gen 12874
mp 12271 12287 12875
intro 12876
dne 12877
mp 12264 1729 12878
intro 12879
gen 12880
mp 12165 12255 12881
intro 12882
dne 12883
mp 12162 1729 12884
intro 12885
gen 12886
mp 291 1729 12887
intro 12888
dne 12889
intro 12890
intro 12891
intro 12892
intro 12893
gen 12894
gen 12895
gen 12896
gen 12897
mp 978 12152 12898
intro 12899
* 4707 69
= 12901 1
* 112 83
* 112 69
* 127 12904
= 12905 1
* 112 10584
* 146 148
= 1 12908
spec 12523 70 12524
refl 936
law 12911
subst 12909 936 12907 12910 12912
= 12905 4231
= 12904 1
* 17 148
= 1 12916
= 12916 1
= 12916 70
refl 10584
law 12920
subst 12919 70 5812 11714 12921
subst 12918 12095 11958 12116 12922
subst 12917 10584 11958 12923 12921
* 17 64
= 12493 1
* 1 69
= 12502 59
refl 12927
law 12929
subst 12928 69 1307 11863 12930
* 5812 5
spec 11706 5 11707
* 70 5
= 12514 5812
refl 12934
law 12936
subst 12935 70 5812 11714 12937
= 1 12514
spec 11689 5 11719
subst 12939 12934 12925 12940 12937
subst 12926 12934 12932 12938 12941
subst 12926 12932 12927 12933 12942
subst 12926 12927 11958 12931 12943
= 12904 882
refl 83
law 12946
subst 12945 59 64 11682 12947
subst 12915 12925 11958 12944 12948
subst 12915 11958 10584 12924 12949
refl 12903
law 12951
subst 12914 83 10584 12950 12952
subst 12906 12907 936 12913 12953
spec 10980 59 10981
subst 12902 12903 936 12954 12955
gen 12956
gen 12957
gen 12958
gen 12959
mp 941 12900 12960
intro 12961
spec 923 1 1729
mp 308 12963 1729
* 168 1
* 17 11588
s 12966
= 12965 12967
imp 12968 89
all 12969
imp 12970 89
s 59
* 6 12972
= 12973 927
spec 12969 12972 1729
s 64
* 193 12976
* 1 1
* 1 12978
s 12979
= 12977 12980
* 6 5
s 12982
* 6075 12983
= 12984 1
+ 12978 12979
+ 12978 12986
+ 12978 12987
+ 1 12988
+ 1 12989
+ 1 12990
+ 51 12991
+ 51 12992
* 193 193
* 193 12994
s 12995
* 6 6
* 6 12997
s 12998
= 1 12999
= 12999 1
+ 12992 51
+ 925 926
+ 925 13003
+ 925 13004
+ 5 13005
+ 5 13006
+ 5 13007
+ 51 13008
+ 13009 51
= 13010 1
+ 12991 51
+ 51 13012
+ 13008 51
+ 51 13014
= 13015 304
= 13014 1
+ 51 12990
+ 1 13018
spec 11102 12990 11104
+ 12990 51
+ 1 13021
+ 13007 51
+ 5 13023
= 13024 8
= 13023 1
+ 51 12989
+ 1 13027
spec 11102 12989 11104
+ 12989 51
+ 1 13030
+ 13006 51
+ 5 13032
= 13033 8
= 13032 1
+ 51 12988
+ 1 13036
spec 11102 12988 11104
+ 12988 51
+ 1 13039
+ 13005 51
+ 5 13041
= 13042 8
= 13041 1
+ 51 12987
+ 12978 13045
+ 925 304
+ 925 1
+ 51 13048
= 13047 13049
+ 11588 8
+ 11588 1
+ 5 13052
= 13051 13053
all 13054
spec 34 12978 1729
spec 13055 51 13056
spec 13050 12987 13057
+ 12987 51
+ 12978 13059
+ 13004 51
+ 925 13061
= 13062 13048
= 13061 1
+ 51 12986
+ 12978 13065
spec 13050 12986 13057
+ 12986 51
+ 12978 13068
+ 13003 51
+ 925 13070
= 13071 13048
= 13070 1
+ 51 12979
+ 12978 13074
spec 13050 12979 13057
+ 12979 51
+ 12978 13077
+ 926 51
+ 925 13079
= 13080 13048
+ 926 1
+ 1 926
= 13082 13083
spec 15 12979 1729
spec 13084 51 13085
refl 13078
law 13087
subst 13081 13077 13074 13086 13088
+ 13003 1
+ 925 13082
= 13090 13091
+ 11588 5
+ 13093 1
= 13094 13051
all 13095
spec 23 12978 1729
spec 13096 12979 13097
spec 13092 51 13098
subst 13073 13078 13075 13089 13099
subst 13073 13075 13065 13076 13100
refl 13069
law 13102
subst 13072 13068 13065 13101 13103
+ 13004 1
+ 925 13090
= 13105 13106
spec 13096 12986 13097
spec 13107 51 13108
subst 13064 13069 13066 13104 13109
subst 13064 13066 13045 13067 13110
refl 13060
law 13112
subst 13063 13059 13045 13111 13113
+ 13005 1
+ 925 13105
= 13115 13116
spec 13096 12987 13097
spec 13117 51 13118
subst 13044 13060 13046 13114 13119
subst 13044 13046 13036 13058 13120
refl 13040
law 13122
subst 13043 13039 13036 13121 13123
+ 13006 1
+ 5 13115
= 13125 13126
spec 22 12988 9598
spec 13127 51 13128
subst 13035 13040 13037 13124 13129
subst 13035 13037 13027 13038 13130
refl 13031
law 13132
subst 13034 13030 13027 13131 13133
+ 13007 1
+ 5 13125
= 13135 13136
spec 22 12989 9598
spec 13137 51 13138
subst 13026 13031 13028 13134 13139
subst 13026 13028 13018 13029 13140
refl 13022
law 13142
subst 13025 13021 13018 13141 13143
+ 13008 1
+ 5 13135
= 13145 13146
spec 22 12990 9598
spec 13147 51 13148
subst 13017 13022 13019 13144 13149
subst 13017 13019 12992 13020 13150
refl 13013
law 13152
subst 13016 13012 12992 13151 13153
+ 13009 1
+ 51 13145
= 13155 13156
spec 11637 12991 11638
spec 13157 51 13158
subst 13011 13013 12993 13154 13159
s 12992
= 1 13010
+ 12992 0
s 13163
+ 13009 0
s 13165
= 13166 193
add0 12992
law 13168
refl 13164
law 13170
subst 13167 13163 12992 13169 13171
addS 12992 0
law 13173
subst 13011 13164 13161 13172 13174
refl 13002
law 13176
subst 13162 13002 13161 13175 13177
= 12999 193
= 12998 1
+ 1 12978
+ 1 13181
+ 51 13182
* 304 13183
+ 5 925
+ 5 13185
+ 51 13186
* 9814 13187
= 13188 1
+ 1 12987
+ 13183 13190
+ 5 13004
+ 13187 13192
= 13193 1
+ 13182 13190
+ 51 13195
+ 13186 13192
+ 51 13197
= 13198 304
= 13197 1
+ 13181 13190
+ 1 13201
+ 13185 13192
+ 5 13203
= 13204 8
= 13203 1
+ 12978 13190
+ 1 13207
+ 925 13192
+ 5 13209
= 13210 8
+ 925 8
+ 5 13048
= 13212 13213
spec 13055 1 13056
spec 13214 12987 13215
refl 13208
law 13217
subst 13211 13207 12989 13216 13218
+ 13185 1
= 13220 13213
spec 22 12978 9598
spec 13221 13190 13222
subst 13206 13208 12990 13219 13223
refl 13202
law 13225
subst 13205 13201 12990 13224 13226
+ 13186 1
+ 5 13220
= 13228 13229
spec 22 13181 9598
spec 13230 13190 13231
subst 13200 13202 12991 13227 13232
refl 13196
law 13234
subst 13199 13195 12991 13233 13235
+ 13187 1
+ 51 13228
= 13237 13238
spec 11637 13182 11638
spec 13239 13190 13240
subst 13194 13196 12992 13236 13241
* 51 13183
* 1 13183
+ 13243 13244
* 51 13187
* 5 13187
+ 13246 13247
= 13248 1
+ 13183 13244
+ 13187 13247
= 13251 13237
= 13247 1
* 1 13182
+ 52 13254
* 5 13186
+ 9650 13256
= 13257 1
+ 1 13254
+ 5 13256
= 13260 8
= 13256 1
* 1 13181
+ 12978 13263
* 5 13185
+ 925 13265
= 13266 13048
* 5 8
+ 925 59
= 13268 13269
spec 73 1 9703
spec 13270 12978 13271
refl 13264
law 13273
subst 13267 13263 12986 13272 13274
spec 13270 13181 13271
subst 13262 13264 12987 13275 13276
refl 13259
law 13278
subst 13261 13254 12987 13277 13279
+ 1 13256
= 13257 13281
refl 13255
law 13283
subst 13282 52 1 9711 13284
subst 13258 13259 13190 13280 13285
spec 9718 13182 9719
subst 13253 13255 13190 13286 13287
refl 13250
law 13289
subst 13252 13244 13190 13288 13290
+ 1 13247
= 13248 13292
= 13246 1
* 51 13182
+ 11762 13295
* 51 13186
+ 11762 13297
= 13298 1
+ 51 13295
+ 51 13297
= 13301 304
= 13297 1
* 51 13181
+ 55 13304
* 51 13185
+ 218 13306
= 13307 1
+ 1 13304
+ 5 13306
= 13310 8
= 13306 1
* 51 12978
+ 55 13313
* 51 925
+ 218 13315
= 13316 1
+ 1 13313
+ 5 13315
= 13319 8
spec 56 12978 1729
refl 13318
law 13322
subst 13320 13313 12978 13321 13323
+ 1 13315
= 13316 13325
refl 13314
law 13327
subst 13326 55 1 10200 13328
subst 13317 13318 13181 13324 13329
spec 11070 1 11071
spec 11069 12978 13331
subst 13312 13314 13181 13330 13332
refl 13309
law 13334
subst 13311 13304 13181 13333 13335
+ 1 13306
= 13307 13337
refl 13305
law 13339
subst 13338 55 1 10200 13340
subst 13308 13309 13182 13336 13341
spec 11069 13181 13331
subst 13303 13305 13182 13342 13343
refl 13300
law 13345
subst 13302 13295 13182 13344 13346
+ 1 13297
= 13298 13348
refl 13296
law 13350
subst 13349 11762 51 11777 13351
subst 13299 13300 13183 13347 13352
spec 11784 13182 11785
subst 13294 13296 13183 13353 13354
refl 13245
law 13356
subst 13293 13243 13183 13355 13357
subst 13249 13250 13191 13291 13358
spec 9818 1 9819
spec 9817 13183 13360
subst 13189 13245 13191 13359 13361
subst 13189 13191 12992 13242 13362
* 304 12994
* 9814 12997
= 13365 9815
= 12997 1
* 304 304
* 9814 9814
= 13369 1
+ 304 13181
spec 11636 13181 12222
* 1 304
+ 11782 13373
* 51 9814
* 5 9814
+ 13375 13376
= 13377 1
+ 304 13373
+ 9814 13376
= 13380 11635
= 13376 1
+ 52 12978
+ 9650 925
+ 1 925
= 13384 13385
refl 13383
law 13387
subst 13386 52 1 9711 13388
spec 9718 1 9719
subst 13382 13383 13181 13389 13390
refl 13379
law 13392
subst 13381 13373 13181 13391 13393
+ 1 13376
= 13377 13395
= 13375 1
+ 11762 218
= 13398 1
+ 51 55
+ 51 218
= 13401 304
refl 13400
law 13403
subst 13402 55 1 10200 13404
+ 1 218
= 13398 13406
refl 11783
law 13408
subst 13407 11762 51 11777 13409
subst 13399 13400 304 13405 13410
spec 11784 1 11785
subst 13397 11783 304 13411 13412
refl 13374
law 13414
subst 13396 11782 304 13413 13415
subst 13378 13379 13371 13394 13416
spec 9817 304 13360
subst 13370 13374 13371 13417 13418
subst 13370 13371 13183 13372 13419
* 304 193
* 9814 6
= 13422 9815
refl 13421
law 13424
subst 13423 193 304 12244 13425
* 1 6
= 12997 13427
refl 12994
law 13429
subst 13428 193 304 12244 13430
subst 13367 13421 13368 13426 13431
subst 13367 13368 13183 13420 13432
refl 13364
law 13434
subst 13366 12994 13183 13433 13435
* 1 12997
= 12998 13437
refl 12995
law 13439
subst 13438 193 304 12244 13440
subst 13180 13364 13184 13436 13441
subst 13180 13184 12992 13363 13442
refl 12996
law 13444
subst 13179 12995 12992 13443 13445
subst 13001 13161 13002 13178 13446
subst 13001 13002 12993 13160 13447
subst 13000 12996 12993 13448 13445
+ 51 304
+ 51 13181
* 13450 13451
+ 51 9814
+ 51 13185
* 13453 13454
= 13455 1
+ 1 13190
+ 51 13457
+ 13451 13458
+ 5 13192
+ 51 13460
+ 13454 13461
= 13462 1
+ 13181 13458
+ 51 13464
+ 13185 13461
+ 51 13466
= 13467 304
= 13466 1
+ 12978 13458
+ 1 13470
+ 925 13461
+ 5 13472
= 13473 8
= 13472 1
+ 12978 13457
+ 51 13476
+ 925 13460
+ 51 13478
= 13479 304
= 13478 1
spec 13214 13190 13215
subst 13481 13208 12990 13219 13482
refl 13477
law 13484
subst 13480 13476 12990 13483 13485
spec 13050 13457 13057
subst 13475 13477 13018 13486 13487
refl 13471
law 13489
subst 13474 13470 13018 13488 13490
spec 13221 13458 13222
subst 13469 13471 13019 13491 13492
subst 13469 13019 12992 13020 13493
refl 13465
law 13495
subst 13468 13464 12992 13494 13496
+ 13454 1
+ 51 13220
= 13498 13499
spec 11637 13181 11638
spec 13500 13458 13501
subst 13463 13465 12993 13497 13502
* 51 13451
* 304 13451
+ 13504 13505
* 51 13454
* 9814 13454
+ 13507 13508
= 13509 1
+ 13451 13505
+ 13454 13508
= 13512 13498
= 13508 1
+ 1 12986
+ 13451 13515
+ 5 13003
+ 13454 13517
= 13518 1
+ 13181 13515
+ 51 13520
+ 13185 13517
+ 51 13522
= 13523 304
= 13522 1
+ 12978 13515
+ 1 13526
+ 925 13517
+ 5 13528
= 13529 8
spec 13214 12986 13215
refl 13527
law 13532
subst 13530 13526 13190 13531 13533
spec 13221 13515 13222
subst 13525 13527 13457 13534 13535
refl 13521
law 13537
subst 13524 13520 13457 13536 13538
spec 13500 13515 13501
subst 13519 13521 13458 13539 13540
* 1 13451
+ 13504 13542
* 5 13454
+ 13507 13544
= 13545 1
+ 13451 13542
+ 13454 13544
= 13548 13498
= 13544 1
+ 52 13263
+ 9650 13265
= 13552 1
+ 1 13263
+ 5 13265
= 13555 8
refl 13554
law 13557
subst 13556 13263 12986 13272 13558
+ 1 13265
= 13552 13560
refl 13551
law 13562
subst 13561 52 1 9711 13563
subst 13553 13554 13515 13559 13564
spec 9718 13181 9719
subst 13550 13551 13515 13565 13566
refl 13547
law 13568
subst 13549 13542 13515 13567 13569
+ 1 13544
= 13545 13571
= 13507 1
+ 11762 13304
+ 11762 13306
= 13575 1
+ 51 13304
+ 51 13306
= 13578 304
refl 13577
law 13580
subst 13579 13304 13181 13333 13581
= 13575 13337
refl 13574
law 13584
subst 13583 11762 51 11777 13585
subst 13576 13577 13451 13582 13586
spec 11784 13181 11785
subst 13573 13574 13451 13587 13588
refl 13543
law 13590
subst 13572 13504 13451 13589 13591
subst 13546 13547 13516 13570 13592
spec 9817 13451 13360
subst 13514 13543 13516 13593 13594
subst 13514 13516 13458 13541 13595
refl 13511
law 13597
subst 13513 13505 13458 13596 13598
+ 1 13508
= 13509 13600
refl 13506
law 13602
subst 13601 13504 13451 13589 13603
subst 13510 13511 13459 13599 13604
* 13453 1
+ 55 9815
= 13606 13607
spec 9818 304 9819
spec 13608 13451 13609
subst 13456 13506 13459 13605 13610
subst 13456 13459 12993 13503 13611
* 193 1
s 13613
* 13450 13614
* 13453 12983
= 13616 13606
= 12983 1
+ 13181 51
+ 13185 51
= 13620 1
+ 51 12978
+ 1 13622
spec 11102 12978 11104
+ 12978 51
+ 1 13625
+ 925 51
+ 5 13627
= 13628 8
= 13048 13385
spec 15 12978 1729
spec 13630 51 13631
refl 13626
law 13633
subst 13629 13625 13622 13632 13634
spec 13221 51 13222
subst 13621 13626 13623 13635 13636
subst 13621 13623 13451 13624 13637
s 13181
= 1 13620
+ 13181 0
s 13641
+ 13185 0
s 13643
= 13644 193
add0 13181
law 13646
refl 13642
law 13648
subst 13645 13641 13181 13647 13649
addS 13181 0
law 13651
subst 13621 13642 13639 13650 13652
refl 13619
law 13654
subst 13640 13619 13639 13653 13655
= 12983 193
= 12982 1
* 304 1
* 9814 5
= 13660 1
+ 55 12978
+ 218 925
= 13663 13385
refl 13662
law 13665
subst 13664 55 1 10200 13666
spec 9817 1 13360
subst 13661 13662 13181 13667 13668
= 12982 64
refl 13613
law 13671
subst 13670 193 304 12244 13672
subst 13658 13659 13181 13669 13673
refl 13614
law 13675
subst 13657 13613 13181 13674 13676
subst 13618 13639 13619 13656 13677
subst 13618 13619 13451 13638 13678
refl 13615
law 13680
subst 13617 13614 13451 13679 13681
* 1 12983
= 12984 13683
s 193
= 6075 1
+ 304 51
+ 9814 51
= 13688 1
+ 51 12225
+ 51 12197
= 13691 304
refl 13690
law 13693
subst 13692 12225 304 12227 13694
spec 11636 51 12222
subst 13689 13690 13450 13695 13696
s 304
= 1 13688
+ 304 0
s 13700
+ 9814 0
s 13702
= 13703 193
add0 304
law 13705
refl 13701
law 13707
subst 13704 13700 304 13706 13708
addS 304 0
law 13710
subst 13689 13701 13698 13709 13711
refl 13687
law 13713
subst 13699 13687 13698 13712 13714
= 6075 193
refl 13685
law 13717
subst 13716 193 304 12244 13718
subst 13686 13698 13687 13715 13719
subst 13686 13687 13450 13697 13720
* 13685 13614
refl 13722
law 13723
subst 13684 13685 13450 13721 13724
subst 12985 13615 13452 13682 13725
subst 12985 13452 12993 13612 13726
subst 12985 12993 12996 13449 13727
subst 12981 193 5 5933 13728
mp 12974 12975 13729
intro 13730
mp 12971 1729 13731
intro 13732
gen 13733
mp 196 12964 13734
intro 13735
dne 13736
intro 13737
gen 13738
mp 933 12962 13739
intro 13740
mp 308 4204 1729
mp 2204 13742 4211
intro 13743
mp 192 5890 13744
intro 13745
gen 13746
mp 924 13741 13747
intro 13748
imp 1263 908
imp 308 13750
all 13751
imp 13752 912
imp 13753 89
imp 13754 89
imp 308 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 920 13760
all 13761
imp 1306 908
imp 308 13763
all 13764
imp 13765 200
imp 13766 89
imp 13767 89
imp 308 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
ind 920
= 59 168
imp 13775 89
all 13776
imp 13777 89
imp 1306 13778
imp 308 13779
all 13780
imp 102 89
imp 13781 13782
imp 13783 89
imp 13784 89
imp 483 13785
imp 13786 89
spec 13771 193 1729
mp 483 1729 12167
spec 2216 0 3727
mp 308 13790 1729
mp 1306 13791 1729
mp 1302 6051 13792
intro 13793
dne 13794
intro 13795
intro 13796
gen 13797
mp 13781 1729 13798
mp 102 13799 8973
intro 13800
mp 13784 13789 13801
intro 13802
mp 13787 13788 13803
intro 13804
mp 13773 13774 13805
imp 6219 908
imp 308 13807
all 13808
imp 13809 5960
imp 13810 89
imp 13811 89
imp 308 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
* 5 168
= 304 13818
imp 13819 89
all 13820
imp 13821 89
* 17 329
= 59 13823
imp 13824 89
all 13825
imp 13826 89
imp 1263 13827
imp 308 13828
all 13829
= 113 13818
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 13830 13835
imp 13836 89
imp 13837 89
imp 13822 13838
imp 13839 89
spec 13815 13427 1729
spec 816 1 1729
spec 815 6 13842
mp 308 13843 1729
mp 1259 13844 6253
mp 13822 1729 13845
= 1 168
imp 13847 89
= 70 112
imp 13849 89
all 13850
imp 13851 89
= 70 148
imp 13853 89
all 13854
imp 13855 89
imp 13852 13856
spec 893 1 1729
spec 892 5 13858
spec 13857 168 13859
imp 562 993
imp 308 13861
spec 13862 1 1729
mp 308 13863 1729
spec 895 17 11470
spec 209 168 11468
mp 1263 13866 1729
mp 13848 13867 1729
mp 628 13865 13868
mp 451 13864 13869
mp 908 13860 13870
mp 13827 1729 13871
intro 13872
= 64 13818
spec 13825 5 1729
= 5812 13823
subst 3284 1 168 1729 3359
* 1 329
= 616 13878
spec 66 168 1729
spec 13879 5 13880
subst 13876 168 1 13877 13881
mp 13874 13875 13882
intro 13883
mp 13827 1729 13884
intro 13885
mp 13848 13873 13886
intro 13887
dne 13888
intro 13889
intro 13890
gen 13891
mp 13830 1729 13892
= 8 13818
imp 13894 89
all 13895
imp 13896 89
spec 5743 1 5744
spec 3418 13427 13898
mp 121 13899 1729
spec 903 1 1729
spec 902 6 13901
mp 1259 13902 6253
mp 13897 13900 13903
mp 13834 13893 13904
intro 13905
mp 13837 13846 13906
intro 13907
mp 13840 13841 13908
intro 13909
intro 13910
mp 121 1729 1729
intro 13912
intro 13913
mp 913 1729 13914
intro 13915
dne 13916
mp 121 13911 13917
intro 13918
mp 911 1729 1729
intro 13920
intro 13921
mp 913 1729 13922
intro 13923
dne 13924
mp 911 13919 13925
intro 13926
mp 914 1729 1729
intro 13928
intro 13929
mp 916 1729 13930
intro 13931
dne 13932
mp 914 13927 13933
intro 13934
mp 916 1729 8302
intro 13936
dne 13937
mp 308 13935 13938
intro 13939
mp 917 13940 1729
mp 13817 1729 13941
intro 13942
gen 13943
mp 919 1729 13944
intro 13945
dne 13946
intro 13947
gen 13948
mp 13762 13806 13949
gen 13950
mp 922 13749 13951
intro 13952
+ 9653 1
= 13954 69
imp 13955 89
all 13956
imp 13957 89
= 25 9653
imp 13959 89
all 13960
imp 13961 89
= 113 10472
imp 13963 89
all 13964
imp 13965 89
+ 10472 1
= 13967 5
imp 13968 89
all 13969
imp 13970 89
imp 13971 121
imp 13966 13972
spec 3419 9650 3420
spec 13973 59 13974
= 5 9650
imp 5438 121
spec 110 5 1729
spec 13977 9650 13978
= 1 9653
refl 9650
law 13981
subst 13980 9650 5 4786 13982
mp 13976 13979 13983
mp 13962 13975 13984
= 13967 148
imp 13986 89
all 13987
imp 13988 89
imp 308 13989
imp 2766 13990
= 147 4306
imp 13992 89
all 13993
imp 13994 89
imp 108 13995
imp 2828 13996
all 13997
= 1501 112
imp 13999 89
all 14000
imp 14001 89
* 252 17
+ 14003 1
= 14004 148
imp 14005 89
all 14006
imp 14007 89
imp 108 14008
imp 14002 14009
all 14010
all 14011
spec 157 5 1729
spec 14012 5 14013
spec 13998 51 14014
spec 13991 1 14015
mp 8337 14016 8339
mp 308 14017 1729
mp 13958 13985 14018
intro 14019
gen 14020
gen 14021
mp 904 13953 14022
intro 14023
+ 5100 1
= 14025 12197
imp 14026 89
all 14027
imp 14028 89
= 5155 18
imp 14030 89
all 14031
imp 14032 89
imp 14033 3416
all 14034
spec 166 5 1729
spec 14035 1 14036
spec 164 51 14037
= 169 12197
imp 14039 89
all 14040
imp 14041 89
= 14025 168
imp 14043 89
all 14044
imp 14045 89
+ 5105 1
= 14047 329
imp 14048 89
all 14049
imp 14050 89
= 14047 5
imp 14052 89
all 14053
imp 14054 89
imp 1836 14055
imp 14051 14056
+ 5142 1
= 14058 17
imp 14059 89
all 14060
imp 14061 89
= 14058 5
imp 14063 89
all 14064
imp 14065 89
imp 108 14066
imp 14062 14067
all 14068
spec 125 12197 1729
spec 14069 6 14070
spec 14057 12225 14071
= 12197 6
imp 12200 14055
spec 110 12197 1729
spec 14074 6 14075
refl 6
law 14077
subst 13847 6 9814 12215 14078
subst 12200 9814 6 14079 12198
mp 14073 14076 14080
mp 14046 14072 14081
= 7 12197
imp 14083 89
all 14084
imp 14085 89
spec 1968 12225 1977
mp 173 14087 1729
= 193 12225
spec 2185 12225 2186
subst 12228 12225 304 12227 12242
subst 2184 304 12225 14091 12244
mp 14089 14090 14092
mp 14086 14088 14093
mp 14042 14082 14094
mp 14029 14038 14095
intro 14096
gen 14097
gen 14098
mp 897 14024 14099
intro 14100
= 4231 934
imp 14102 89
all 14103
imp 14104 89
* 112 64
= 14106 69
spec 14103 64 1729
* 127 1307
= 14109 1
* 882 5
* 4306 17
= 14112 5812
refl 14111
law 14114
subst 14113 882 17 1729 14115
= 1 14112
spec 5016 5 5023
subst 14117 14111 14106 14118 14115
subst 14110 14111 69 14116 14119
mp 14107 14108 14120
intro 14121
mp 14105 1729 14122
intro 14123
gen 14124
mp 885 1729 14125
intro 14126
dne 14127
intro 14128
gen 14129
gen 14130
gen 14131
mp 894 14101 14132
intro 14133
= 7 355
imp 14135 89
all 14136
imp 14137 89
imp 503 505
imp 393 505
= 330 253
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
imp 451 14145
imp 14146 89
imp 14147 89
imp 5462 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 387 14153
imp 495 14154
imp 14155 89
imp 14140 14156
imp 14157 89
imp 14158 89
imp 14139 14159
imp 14160 89
imp 859 14161
imp 204 14162
imp 797 14163
imp 387 14164
imp 495 14165
imp 1669 1706
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
imp 499 14171
imp 1500 14172
imp 14173 89
imp 506 14174
imp 14175 89
imp 14176 89
imp 1654 14177
imp 14178 89
imp 14144 14179
imp 451 14180
imp 1394 14181
imp 499 14182
imp 1500 14183
all 14184
= 563 310
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
imp 562 14190
imp 14191 89
imp 14192 89
imp 2364 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 499 14198
imp 2350 14199
imp 14200 89
imp 506 14201
imp 14202 89
imp 14203 89
imp 2346 14204
imp 14205 89
imp 5912 14206
imp 451 14207
imp 1698 14208
imp 499 14209
imp 2350 14210
all 14211
all 14212
spec 592 17 1729
spec 14213 1 14214
spec 14185 5 14215
spec 14166 1 14216
mp 383 14217 1729
imp 797 308
imp 1394 308
all 14220
spec 835 17 1729
spec 3593 17 3594
mp 3591 14223 3596
mp 383 14224 1729
mp 499 14222 14225
spec 14221 5 14226
spec 14219 1 14227
mp 831 14228 1729
mp 308 14218 14229
mp 831 14230 1729
mp 92 14231 11203
+ 219 1
= 14233 355
imp 14234 89
all 14235
imp 14236 89
= 7 219
imp 14238 89
all 14239
imp 14240 89
= 169 6946
imp 14242 89
all 14243
imp 14244 89
+ 6946 1
= 14246 5
imp 14247 89
all 14248
imp 14249 89
imp 14250 186
imp 14245 14251
s 55
spec 11242 14253 11243
spec 14252 5812 14254
= 193 14253
spec 2185 14253 2186
= 1 219
= 219 1
= 219 193
refl 14253
law 14261
subst 14260 55 1 10200 14262
subst 14259 193 12225 12243 14263
subst 14259 12225 304 12227 14264
subst 14258 14253 304 14265 14262
subst 2184 304 14253 14266 12244
mp 14256 14257 14267
mp 14241 14255 14268
= 5718 355
imp 14270 89
all 14271
imp 14272 89
= 14233 148
imp 14274 89
all 14275
imp 14276 89
= 14246 146
imp 14278 89
all 14279
imp 14280 89
imp 5734 14250
imp 14281 14282
+ 6908 1
= 14284 17
imp 14285 89
all 14286
imp 14287 89
= 14284 5
imp 14289 89
all 14290
imp 14291 89
imp 108 14292
imp 14288 14293
all 14294
spec 125 14253 1729
spec 14295 70 14296
spec 14283 5812 14297
= 14246 4306
imp 14299 89
all 14300
imp 14301 89
imp 108 14302
imp 387 14303
imp 495 14304
= 14246 5017
imp 14306 89
all 14307
imp 14308 89
imp 108 14309
imp 387 14310
imp 1500 14311
all 14312
= 14246 148
imp 14314 89
all 14315
imp 14316 89
imp 108 14317
imp 387 14318
imp 383 14319
all 14320
all 14321
spec 852 51 1729
spec 14322 17 14323
spec 14313 1 14324
spec 14305 1 14325
mp 383 14326 1729
mp 308 14327 14229
mp 92 14328 11203
mp 14277 14298 14329
spec 5763 5812 5764
mp 11680 14331 11714
mp 14273 14330 14332
mp 14237 14269 14333
mp 14138 14232 14334
intro 14335
intro 14336
gen 14337
gen 14338
gen 14339
mp 881 14134 14340
intro 14341
+ 12299 1
= 14343 148
imp 14344 89
all 14345
imp 14346 89
= 842 12299
imp 14348 89
all 14349
imp 14350 89
= 1405 7989
imp 14352 89
all 14353
imp 14354 89
+ 7989 1
= 14356 5
imp 14357 89
all 14358
imp 14359 89
= 1405 5
imp 14361 89
all 14362
imp 14363 89
imp 14360 14364
imp 14355 14365
= 4919 17
imp 14367 89
all 14368
imp 14369 89
= 4919 5
imp 14371 89
all 14372
imp 14373 89
imp 108 14374
imp 14370 14375
all 14376
spec 125 11582 1729
spec 14377 3319 14378
spec 14366 70 14379
+ 146 51
+ 14381 1
= 14382 12299
imp 14383 89
all 14384
imp 14385 89
= 842 14381
imp 14387 89
all 14388
imp 14389 89
+ 1403 51
= 1405 14391
imp 14392 89
all 14393
imp 14394 89
+ 14391 1
= 14396 5
imp 14397 89
all 14398
imp 14399 89
imp 14400 14364
imp 14395 14401
+ 148 51
spec 14377 14403 14378
spec 14402 3319 14404
= 11582 14403
= 841 1
imp 14407 14364
spec 110 11582 1729
spec 14408 14403 14409
= 1 14381
= 14381 1
spec 12490 51 12491
= 14381 12225
refl 14403
law 14415
subst 14414 148 355 11000 14416
subst 14412 11809 11602 14413 14417
subst 14411 14403 11602 14418 14416
s 355
+ 6780 51
= 1 14421
= 14421 1
+ 6780 0
s 14424
= 14425 193
add0 355
law 14427
refl 11815
law 14429
subst 14426 11814 355 14428 14430
addS 355 0
law 14432
subst 14423 11815 14420 14431 14433
refl 11809
law 14435
subst 14422 11809 14420 14434 14436
= 841 193
refl 11582
law 14439
subst 14438 148 355 11000 14440
subst 14407 14420 11809 14437 14441
subst 14407 11809 11602 14413 14442
subst 14407 11602 14403 14419 14443
mp 14406 14410 14444
mp 14390 14405 14445
+ 146 17
+ 14447 1
= 14448 12299
imp 14449 89
all 14450
imp 14451 89
= 14382 14447
imp 14453 89
all 14454
imp 14455 89
+ 1403 112
= 14396 14457
imp 14458 89
all 14459
imp 14460 89
+ 14457 1
= 14462 5
imp 14463 89
all 14464
imp 14465 89
imp 14466 14400
imp 14461 14467
+ 4917 51
+ 14469 1
= 14470 17
imp 14471 89
all 14472
imp 14473 89
= 14470 5
imp 14475 89
all 14476
imp 14477 89
imp 108 14478
imp 14474 14479
all 14480
+ 148 5
spec 125 14403 1729
spec 14481 14482 14483
spec 14468 3319 14484
= 147 146
imp 14486 89
all 14487
imp 14488 89
+ 1403 1
= 14490 1403
imp 14491 89
all 14492
imp 14493 89
+ 1403 5
= 14396 14495
imp 14496 89
all 14497
imp 14498 89
imp 308 14499
imp 14494 14500
+ 4917 1
= 14502 4917
imp 14503 89
all 14504
imp 14505 89
+ 4917 17
+ 14507 1
+ 4917 5
= 14508 14509
imp 14510 89
all 14511
imp 14512 89
imp 108 14513
imp 14506 14514
all 14515
* 309 252
+ 14517 1
= 14518 112
imp 14519 89
all 14520
imp 14521 89
+ 14517 17
+ 14523 1
= 14524 135
imp 14525 89
all 14526
imp 14527 89
imp 108 14528
imp 14522 14529
all 14530
all 14531
spec 144 148 1729
spec 14532 148 14533
spec 14516 51 14534
spec 14501 5 14535
spec 92 148 1729
mp 14489 14536 14537
mp 387 14538 1729
mp 14456 14485 14539
= 14482 3319
= 14447 1
imp 14542 14466
spec 110 14482 1729
spec 14543 3319 14544
= 1 12299
subst 14546 3319 12622 12772 12770
+ 355 5
spec 12490 5 12491
= 14447 42
refl 14482
law 14551
subst 14550 148 355 11000 14552
subst 14542 14548 12622 14549 14553
subst 14542 12622 3319 14547 14554
mp 14541 14545 14555
mp 14452 14540 14556
mp 14386 14446 14557
mp 14351 14380 14558
= 14356 4306
imp 14560 89
all 14561
imp 14562 89
imp 121 14563
imp 3832 14564
* 748 17
+ 14566 1
= 14567 5017
imp 14568 89
all 14569
imp 14570 89
imp 108 14571
imp 3878 14572
all 14573
* 1888 17
+ 14575 1
= 14576 148
imp 14577 89
all 14578
imp 14579 89
imp 108 14580
imp 3922 14581
all 14582
all 14583
spec 157 329 1729
spec 14584 17 14585
spec 14574 5 14586
spec 14565 1 14587
mp 840 14588 1729
mp 108 14589 1729
mp 14347 14559 14590
intro 14591
intro 14592
intro 14593
gen 14594
gen 14595
gen 14596
gen 14597
mp 853 14342 14598
intro 14599
imp 783 308
all 14601
imp 833 14602
all 14603
imp 720 308
all 14605
ind 833
imp 354 721
spec 723 5 1729
spec 14608 1 14609
mp 720 14610 1729
subst 3284 1 51 14611 3359
spec 92 51 1729
subst 308 51 1 14612 14613
intro 14614
gen 14615
mp 14606 14607 14616
= 5 5006
imp 14618 89
imp 5462 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 5402 14624
imp 4836 89
imp 4643 14626
all 14627
spec 808 17 1729
spec 14628 5 14629
spec 14625 1 14630
mp 783 14631 1729
mp 799 1729 1729
intro 14633
intro 14634
mp 801 1729 14635
intro 14636
dne 14637
subst 2271 5 798 14638 2286
spec 815 112 13842
imp 5462 308
spec 14641 1 1729
mp 797 1729 1729
intro 14643
intro 14644
mp 801 1729 14645
intro 14646
dne 14647
mp 797 14642 14648
mp 308 14640 14649
mp 945 14650 1729
subst 308 798 5 14639 14651
mp 387 1729 14652
intro 14653
gen 14654
mp 804 14632 14655
intro 14656
dne 14657
intro 14658
gen 14659
intro 14660
gen 14661
mp 14604 14617 14662
intro 14663
gen 14664
mp 836 14600 14665
intro 14666
+ 11762 1
= 14668 69
imp 14669 89
all 14670
imp 14671 89
= 304 11762
imp 14673 89
all 14674
imp 14675 89
= 14668 5
imp 14677 89
all 14678
imp 14679 89
imp 14680 308
imp 14676 14681
spec 2217 11762 2218
spec 14682 59 14683
= 51 11762
= 51 1
imp 14686 308
spec 110 51 1729
spec 14687 11762 14688
= 1 11762
refl 11762
law 14691
subst 14690 11762 51 11777 14692
mp 14685 14689 14693
mp 14676 14684 14694
= 14668 148
imp 14696 89
all 14697
imp 14698 89
imp 308 14699
imp 499 14700
= 9184 4306
imp 14702 89
all 14703
imp 14704 89
imp 108 14705
imp 945 14706
all 14707
spec 9199 5 9200
spec 14708 51 14709
spec 14701 1 14710
mp 387 14711 1729
mp 308 14712 1729
mp 14672 14695 14713
intro 14714
intro 14715
gen 14716
gen 14717
mp 817 14667 14718
intro 14719
imp 5468 89
= 112 3786
imp 14722 89
imp 5506 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
s 12833
= 7 14729
imp 14730 89
all 14731
imp 14732 89
* 1 14729
+ 14734 5
= 112 14735
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
imp 14733 14740
imp 14741 89
imp 14742 89
all 14743
imp 6877 89
all 14745
imp 14746 89
all 14747
spec 746 5 1729
spec 14748 1 14749
spec 744 112 14750
= 127 4872
imp 14752 89
imp 5605 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
spec 14756 1 1729
= 127 225
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 223 14764
imp 14765 89
= 395 244
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 242 14771
imp 14772 89
= 395 519
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 518 14778
imp 14779 89
imp 14773 14780
imp 1445 14781
all 14782
all 14783
= 169 1450
imp 14785 89
all 14786
imp 14787 89
+ 1455 17
= 127 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14788 14794
imp 14795 89
imp 14796 89
imp 14784 14797
imp 14798 89
imp 14799 89
imp 14766 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
spec 5504 17 1729
= 217 6946
imp 14807 89
all 14808
imp 14809 89
+ 6951 51
= 112 14811
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 14810 14816
imp 14817 89
* 256 127
s 14819
= 403 14820
imp 14821 89
all 14822
imp 14823 89
* 1 14820
+ 14825 401
= 252 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14824 14831
imp 14832 89
imp 1208 14833
imp 510 14834
all 14835
all 14836
imp 14837 14743
imp 14838 89
imp 14839 89
imp 14818 14840
imp 14841 89
spec 14803 5 1729
mp 14818 1729 1729
= 330 1921
imp 14845 89
all 14846
imp 14847 89
* 1264 252
s 14849
= 514 14850
imp 14851 89
all 14852
imp 14853 89
* 1 14850
+ 14855 512
= 395 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14854 14861
imp 14862 89
imp 7689 14863
imp 14848 14864
* 256 395
s 14866
= 1512 14867
imp 14868 89
all 14869
imp 14870 89
* 1 14867
+ 14872 1510
= 309 14873
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
imp 14871 14878
imp 14879 89
imp 1084 14880
imp 3836 14881
all 14882
spec 14883 5 1729
spec 14865 1 14884
= 1990 1888
imp 14886 89
all 14887
imp 14888 89
imp 7921 1836
imp 8181 14890
spec 1975 395 1976
spec 14891 748 14892
mp 510 14893 1729
spec 102 395 1729
mp 14889 14894 14895
mp 4840 14885 14896
mp 1208 14897 1729
intro 14898
intro 14899
gen 14900
gen 14901
mp 14837 1729 14902
mp 14742 14903 1729
intro 14904
mp 14839 14844 14905
intro 14906
mp 14842 14843 14907
intro 14908
mp 14805 14806 14909
intro 14910
mp 5506 1729 14911
* 4844 17
s 14913
= 693 14914
imp 14915 89
all 14916
imp 14917 89
* 1 14914
+ 14919 691
= 112 14920
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 14918 14925
imp 14926 89
= 563 14914
imp 14928 89
all 14929
imp 14930 89
+ 14919 127
= 112 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14931 14937
imp 14938 89
* 3801 112
s 14940
= 1557 14941
imp 14942 89
all 14943
imp 14944 89
* 1 14941
+ 14946 252
= 127 14947
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
imp 14945 14952
imp 14953 89
= 7 14941
imp 14955 89
all 14956
imp 14957 89
+ 14946 5
= 127 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14958 14964
imp 14965 89
imp 14966 1859
imp 14954 14967
* 3843 127
s 14969
= 169 14970
imp 14971 89
all 14972
imp 14973 89
* 1 14970
+ 14975 17
= 252 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14974 14981
imp 14982 89
= 7 14970
imp 14984 89
all 14985
imp 14986 89
+ 14975 5
= 252 14988
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 14987 14993
imp 14994 89
imp 14995 104
imp 14983 14996
all 14997
imp 7689 104
imp 7677 14999
all 15000
all 15001
= 309 664
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
imp 662 15007
imp 15008 89
= 309 676
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 675 15014
imp 15015 89
imp 15016 104
imp 15009 15017
all 15018
all 15019
all 15020
spec 689 17 1729
spec 15021 5 15022
spec 15002 420 15023
spec 14998 112 15024
spec 14968 3786 15025
mp 14939 15026 1729
= 1557 531
imp 15028 89
all 15029
imp 15030 89
= 1775 748
imp 15032 89
all 15033
imp 15034 89
* 748 112
s 15036
= 7 15037
imp 15038 89
all 15039
imp 15040 89
* 1 15037
+ 15042 5
= 127 15043
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 15041 15048
imp 15049 89
= 312 14941
imp 15051 89
all 15052
imp 15053 89
+ 14946 310
= 127 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 15054 15060
imp 15061 89
imp 15050 15062
imp 15035 15063
imp 4840 14834
all 15065
spec 15066 127 1729
spec 15064 1 15067
spec 92 420 1729
mp 15031 15068 15069
mp 14742 15070 1729
mp 14927 15027 15071
mp 14722 14912 15072
intro 15073
mp 14725 14759 15074
intro 15075
mp 14758 1729 15076
intro 15077
gen 15078
mp 14744 14751 15079
intro 15080
dne 15081
intro 15082
mp 771 1729 1729
intro 15084
intro 15085
mp 773 1729 15086
intro 15087
dne 15088
mp 771 15083 15089
intro 15090
mp 755 1729 1729
intro 15092
intro 15093
mp 773 1729 15094
intro 15095
dne 15096
mp 755 15091 15097
intro 15098
mp 774 1729 1729
intro 15100
intro 15101
mp 776 1729 15102
intro 15103
dne 15104
mp 774 15099 15105
intro 15106
mp 776 1729 7579
intro 15108
dne 15109
mp 232 15107 15110
intro 15111
mp 777 15112 1729
mp 14728 1729 15113
intro 15114
gen 15115
mp 779 1729 15116
intro 15117
dne 15118
mp 14721 1729 15119
intro 15120
gen 15121
mp 782 1729 15122
intro 15123
dne 15124
intro 15125
gen 15126
gen 15127
gen 15128
mp 809 14720 15129
intro 15130
imp 651 89
all 15132
+ 1032 5
= 15134 17
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 675 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
* 193 5
spec 735 15145 1729
spec 15144 17 15146
imp 683 89
all 15148
imp 15149 89
spec 15148 1 1729
= 15134 252
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 675 15156
imp 15157 89
imp 15158 683
* 958 1
+ 15160 5
= 15161 395
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 6745 15166
imp 15167 89
imp 15168 6754
all 15169
= 644 309
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 242 15175
imp 15176 89
= 309 244
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 242 15182
imp 15183 89
imp 15177 15184
all 15185
all 15186
spec 740 112 1729
spec 15187 17 15188
spec 15170 5 15189
spec 15159 1 15190
mp 651 15191 1729
mp 251 15151 15192
intro 15193
mp 15150 1729 15194
intro 15195
gen 15196
mp 15133 15147 15197
intro 15198
dne 15199
gen 15200
gen 15201
gen 15202
mp 747 15131 15203
intro 15204
mp 242 1729 1729
intro 15206
intro 15207
mp 650 1729 15208
intro 15209
dne 15210
mp 242 1729 15211
mp 648 1729 1729
intro 15213
intro 15214
mp 650 1729 15215
intro 15216
dne 15217
spec 666 1 1729
= 252 1
+ 9081 17
= 15221 42
= 1032 663
spec 66 238 1729
spec 15223 1 15224
refl 644
law 15226
subst 15222 643 243 15225 15227
= 1 15221
subst 15229 644 127 1729 15227
subst 15220 644 244 15228 15230
mp 245 15219 15231
intro 15232
mp 668 1729 15233
intro 15234
gen 15235
mp 647 15218 15236
intro 15237
dne 15238
mp 248 15212 15239
intro 15240
intro 15241
gen 15242
gen 15243
gen 15244
gen 15245
mp 741 15205 15246
intro 15247
= 629 168
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 628 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 734 15258
all 15259
= 7 168
imp 15261 89
all 15262
imp 15263 89
+ 12965 5
= 15265 0
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 15264 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
ind 734
+ 58 0
= 15277 0
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
imp 483 15282
imp 15283 89
spec 15273 0 1729
* 193 0
+ 15286 0
= 15287 0
spec 15279 0 1729
* 6 0
+ 15290 0
= 15291 1
mul0 193
law 15293
add0 15286
law 15295
subst 15292 15286 0 15294 15296
mp 15288 15289 15297
intro 15298
mp 15281 13789 15299
intro 15300
mp 15284 15285 15301
intro 15302
mp 15275 15276 15303
+ 600 5
= 15305 329
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 11264 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
mp 728 1729 1729
intro 15316
intro 15317
mp 730 1729 15318
intro 15319
dne 15320
+ 12372 5
= 15322 420
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
imp 11346 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
= 6 329
imp 15333 89
= 6985 420
imp 15335 89
all 15336
imp 15337 89
+ 600 168
= 15339 329
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
imp 15338 15344
imp 15345 89
spec 15330 6 1729
imp 12196 89
= 1265 5
imp 15349 89
all 15350
imp 15351 89
imp 15348 15352
imp 1836 15353
spec 210 6 1729
spec 15354 329 15355
mp 8345 15356 1729
mp 15334 15357 1729
mp 15338 1729 15358
+ 616 6
= 15360 168
spec 15341 1 1729
+ 421 168
= 15363 1
s 629
+ 421 17
s 15366
= 15367 193
refl 15365
law 15369
subst 15368 629 17 1729 15370
addS 616 5
law 15372
subst 15364 15365 168 15371 15373
mp 15361 15362 15374
intro 15375
mp 15343 15359 15376
intro 15377
mp 15346 15347 15378
intro 15379
mp 15332 1729 15380
intro 15381
+ 600 0
= 15383 329
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
imp 9173 15388
imp 15389 89
spec 15330 0 1729
spec 483 112 1729
mp 9173 1729 15392
* 329 193
+ 15394 0
= 15395 168
spec 15385 193 1729
* 420 6
+ 15398 0
= 15399 1
+ 616 329
+ 421 420
= 15402 1
+ 64 1
+ 64 168
= 15404 15405
= 1 420
subst 13847 6 329 1729 14078
refl 329
law 15409
subst 15407 329 6 15408 15410
+ 58 6
refl 15412
law 15413
subst 15406 6 329 15411 15414
subst 15403 15360 168 15374 15415
mulS 329 1
law 15417
add0 15394
law 15419
subst 15400 15394 15401 15418 15420
subst 15400 15401 168 15416 15421
mp 15396 15397 15422
intro 15423
mp 15387 15393 15424
intro 15425
mp 15390 15391 15426
intro 15427
mp 15332 1729 15428
intro 15429
mp 15334 15382 15430
intro 15431
dne 15432
mp 15332 1729 15433
intro 15434
gen 15435
mp 727 15321 15436
intro 15437
dne 15438
intro 15439
mp 628 1729 1729
intro 15441
intro 15442
mp 730 1729 15443
intro 15444
dne 15445
mp 628 15440 15446
mp 15315 1729 15447
intro 15448
gen 15449
mp 733 1729 15450
intro 15451
dne 15452
intro 15453
gen 15454
mp 15260 15304 15455
gen 15456
mp 736 15248 15457
intro 15458
= 5 51
= 17 51
= 563 6946
imp 15462 89
all 15463
imp 15464 89
+ 6951 127
= 112 15466
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 15465 15471
imp 15472 89
= 112 1
imp 6959 15474
imp 15473 15475
= 169 6908
imp 15477 89
all 15478
imp 15479 89
+ 6913 17
= 127 15481
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 15480 15486
imp 15487 89
= 7 6908
imp 15489 89
all 15490
imp 15491 89
+ 6913 5
= 127 15493
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 15492 15498
imp 15499 89
imp 15500 104
imp 15488 15501
all 15502
= 395 664
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 662 15508
imp 15509 89
= 395 676
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
imp 675 15515
imp 15516 89
imp 15517 104
imp 15510 15518
all 15519
all 15520
all 15521
spec 689 5 1729
spec 15522 1 15523
spec 687 0 15524
spec 15503 17 15525
spec 15476 51 15526
mp 342 15527 1729
mp 232 15528 1729
intro 15529
mp 342 1729 1729
intro 15531
intro 15532
mp 710 1729 15533
intro 15534
dne 15535
mp 342 15530 15536
intro 15537
mp 709 1729 1729
intro 15539
intro 15540
mp 710 1729 15541
intro 15542
dne 15543
mp 709 15538 15544
intro 15545
mp 711 1729 1729
intro 15547
intro 15548
mp 713 1729 15549
intro 15550
dne 15551
mp 711 15546 15552
intro 15553
mp 713 1729 7579
intro 15555
dne 15556
mp 232 15554 15557
intro 15558
mp 714 15559 1729
mp 15461 1729 15560
intro 15561
gen 15562
mp 716 1729 15563
intro 15564
dne 15565
mp 15460 1729 15566
intro 15567
gen 15568
mp 719 1729 15569
intro 15570
dne 15571
intro 15572
gen 15573
gen 15574
mp 724 15459 15575
intro 15576
+ 1032 17
= 15578 252
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
imp 662 15583
imp 15584 89
+ 9226 112
= 15586 395
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 9062 15591
imp 15592 89
= 7 8445
imp 15594 89
all 15595
imp 15596 89
+ 9226 5
= 15598 395
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15597 15603
imp 15604 89
imp 15605 5438
imp 15593 15606
+ 9238 17
= 15608 309
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 8480 15613
imp 15614 89
= 7 8476
imp 15616 89
all 15617
imp 15618 89
+ 9238 5
= 15620 309
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 15619 15625
imp 15626 89
imp 15627 104
imp 15615 15628
all 15629
= 617 400
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 615 15635
imp 15636 89
= 629 400
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
imp 628 15642
imp 15643 89
imp 15644 104
imp 15637 15645
all 15646
all 15647
spec 641 127 1729
spec 15648 237 15649
spec 15630 5 15650
spec 15607 1 15651
+ 8450 5
= 395 15653
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 15597 15658
imp 15659 89
imp 15660 15605
+ 9260 5
= 15662 309
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 1075 15667
imp 15668 89
imp 1084 15669
all 15670
= 400 244
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 242 15676
imp 15677 89
= 644 400
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 242 15683
imp 15684 89
imp 15678 15685
all 15686
all 15687
spec 655 127 1729
spec 15688 112 15689
spec 15671 17 15690
spec 15661 5 15691
mp 671 15692 1729
mp 15585 15652 15693
spec 15661 1 15691
mp 683 15695 1729
mp 15158 15694 15696
intro 15697
intro 15698
gen 15699
gen 15700
gen 15701
gen 15702
gen 15703
mp 690 15577 15704
intro 15705
mp 250 1729 15208
intro 15707
dne 15708
mp 242 1729 15709
spec 15580 1 1729
= 15221 1
subst 15712 244 127 9003 15228
mp 645 15711 15713
intro 15714
mp 15582 1729 15715
intro 15716
gen 15717
mp 247 8996 15718
intro 15719
dne 15720
mp 648 15710 15721
intro 15722
intro 15723
gen 15724
gen 15725
gen 15726
gen 15727
mp 656 15706 15728
intro 15729
imp 602 89
all 15731
= 598 15366
= 9602 5101
= 127 112
imp 15734 15735
= 5080 13
= 252 5
imp 15737 15738
all 15739
spec 46 112 1729
spec 15740 17 15741
spec 15736 421 15742
+ 12833 127
= 15744 1
= 395 1
+ 12372 112
+ 12833 112
= 15747 15748
imp 451 5438
imp 121 15750
spec 214 5 1729
spec 15751 1 15752
= 330 531
imp 15754 89
all 15755
imp 15756 89
= 563 748
imp 15758 89
all 15759
imp 15760 89
+ 532 112
= 15762 395
+ 12372 127
= 15764 395
imp 15765 204
imp 15763 15766
imp 15761 15767
= 1557 1888
imp 15769 89
all 15770
imp 15771 89
+ 1449 127
= 15773 309
* 748 1
+ 15775 252
= 15776 309
imp 15777 204
imp 15774 15778
imp 15772 15779
all 15780
= 1775 1921
imp 15782 89
all 15783
imp 15784 89
+ 2498 252
= 15786 400
* 1888 1
+ 15788 17
= 15789 400
imp 15790 204
imp 15787 15791
imp 15785 15792
all 15793
all 15794
= 563 2056
imp 15796 89
all 15797
imp 15798 89
+ 2842 112
= 15800 511
* 1921 1
+ 15802 17
= 15803 511
imp 15804 204
imp 15801 15805
imp 15799 15806
all 15807
all 15808
all 15809
= 598 1509
= 601 1509
imp 15812 204
imp 15811 15813
imp 597 15814
all 15815
all 15816
all 15817
all 15818
spec 610 252 1729
spec 15819 127 15820
spec 15810 17 15821
spec 15795 112 15822
spec 15781 1 15823
spec 15768 5 15824
mp 15757 15825 1729
mp 602 15826 1729
mp 599 15827 1729
mp 108 15753 15828
= 1557 748
imp 15830 89
all 15831
imp 15832 89
= 15744 395
= 15747 395
imp 15835 451
imp 15834 15836
imp 15833 15837
= 1775 1888
imp 15839 89
all 15840
imp 15841 89
+ 1449 252
= 15843 309
+ 15775 127
= 15845 309
imp 15846 204
imp 15844 15847
imp 15842 15848
all 15849
= 1889 1921
imp 15851 89
all 15852
imp 15853 89
+ 2498 395
= 15855 400
imp 15856 15791
imp 15854 15857
all 15858
all 15859
spec 15810 112 15821
spec 15860 17 15861
spec 15850 5 15862
spec 15838 1 15863
mp 597 15864 1729
mp 599 15865 1729
mp 602 15866 1729
mp 204 15829 15867
subst 2271 5 1 15868 2286
subst 3284 1 5 15869 3359
refl 15366
law 15871
subst 15749 5 1 15870 15872
= 1 15762
refl 601
law 15875
subst 15874 601 252 1729 15876
subst 15746 601 15366 15873 15877
subst 15745 252 15366 15878 1729
mp 15733 15743 15879
mp 5615 1729 15880
intro 15881
gen 15882
mp 15732 1729 15883
intro 15884
dne 15885
mp 37 1729 15886
intro 15887
gen 15888
mp 620 1729 15889
intro 15890
dne 15891
intro 15892
mp 633 1729 1729
intro 15894
intro 15895
mp 635 1729 15896
intro 15897
dne 15898
mp 633 15893 15899
intro 15900
mp 635 1729 15443
intro 15902
dne 15903
mp 628 15901 15904
intro 15905
mp 636 15906 1729
intro 15907
mp 621 1729 1729
intro 15909
intro 15910
mp 623 1729 15911
intro 15912
dne 15913
mp 621 15908 15914
intro 15915
mp 615 1729 1729
intro 15917
intro 15918
mp 623 1729 15919
intro 15920
dne 15921
mp 615 15916 15922
intro 15923
mp 624 15924 1729
intro 15925
intro 15926
gen 15927
gen 15928
gen 15929
gen 15930
mp 642 15730 15931
intro 15932
s 15744
+ 15934 1
= 15935 15744
imp 15936 89
all 15937
imp 15938 89
spec 181 598 1729
+ 15762 1
= 15941 15744
imp 15942 89
all 15943
imp 15944 89
= 15935 15762
imp 15946 89
all 15947
imp 15948 89
+ 15036 252
s 15950
+ 15951 1
+ 14566 127
= 15952 15953
imp 15954 89
all 15955
imp 15956 89
+ 15953 1
= 15958 5
imp 15959 89
all 15960
imp 15961 89
= 15952 5
imp 15963 89
all 15964
imp 15965 89
imp 15962 15966
imp 15957 15967
* 1888 127
+ 15969 395
s 15970
+ 15971 1
= 15972 17
imp 15973 89
all 15974
imp 15975 89
= 15972 5
imp 15977 89
all 15978
imp 15979 89
imp 108 15980
imp 15976 15981
all 15982
s 598
spec 125 15984 1729
spec 15983 601 15985
spec 15968 598 15986
+ 12833 531
+ 15988 1
= 15989 15762
imp 15990 89
all 15991
imp 15992 89
= 15935 15988
imp 15994 89
all 15995
imp 15996 89
+ 15036 748
= 15952 15998
imp 15999 89
all 16000
imp 16001 89
+ 15998 1
= 16003 5
imp 16004 89
all 16005
imp 16006 89
imp 16007 15966
imp 16002 16008
spec 15983 15402 15985
spec 16009 601 16010
+ 12833 420
+ 16012 1
= 16013 15988
imp 16014 89
all 16015
imp 16016 89
= 15935 16012
imp 16018 89
all 16019
imp 16020 89
+ 15036 531
= 15952 16022
imp 16023 89
all 16024
imp 16025 89
+ 16022 1
= 16027 5
imp 16028 89
all 16029
imp 16030 89
imp 16031 15966
imp 16026 16032
+ 421 329
spec 15983 16034 15985
spec 16033 15402 16035
= 15984 16034
= 15934 1
imp 16038 15966
spec 110 15984 1729
spec 16039 16034 16040
= 1 16012
addS 421 112
law 16043
refl 16034
law 16045
subst 16042 16034 15984 16044 16046
mp 16037 16041 16047
mp 16021 16036 16048
+ 12833 1
= 16050 12833
imp 16051 89
all 16052
imp 16053 89
+ 15036 1
= 16055 15036
imp 16056 89
all 16057
imp 16058 89
+ 15036 5
= 16027 16060
imp 16061 89
all 16062
imp 16063 89
imp 3674 16064
imp 16059 16065
+ 15969 1
= 16067 15969
imp 16068 89
all 16069
imp 16070 89
+ 15969 17
+ 16072 1
+ 15969 5
= 16073 16074
imp 16075 89
all 16076
imp 16077 89
imp 108 16078
imp 16071 16079
all 16080
+ 7441 1
= 16082 112
imp 16083 89
all 16084
imp 16085 89
+ 7441 17
+ 16087 1
= 16088 135
imp 16089 89
all 16090
imp 16091 89
imp 108 16092
imp 16086 16093
all 16094
all 16095
spec 144 421 1729
spec 16096 421 16097
spec 16081 329 16098
spec 16066 420 16099
spec 92 421 1729
mp 16054 16100 16101
mp 597 16102 1729
mp 16017 16049 16103
mp 15997 16011 16104
+ 532 1
= 16106 15762
imp 16107 89
all 16108
imp 16109 89
= 15989 532
imp 16111 89
all 16112
imp 16113 89
= 16003 14566
imp 16115 89
all 16116
imp 16117 89
= 14567 5
imp 16119 89
all 16120
imp 16121 89
imp 16122 16007
imp 16118 16123
+ 15969 1888
+ 16125 1
= 16126 17
imp 16127 89
all 16128
imp 16129 89
= 16126 5
imp 16131 89
all 16132
imp 16133 89
imp 108 16134
imp 16130 16135
all 16136
spec 125 15402 1729
spec 16137 600 16138
spec 16124 601 16139
* 531 168
+ 16141 1
= 16142 532
imp 16143 89
all 16144
imp 16145 89
= 15989 16141
imp 16147 89
all 16148
imp 16149 89
* 748 329
= 16003 16151
imp 16152 89
all 16153
imp 16154 89
+ 16151 1
= 16156 5
imp 16157 89
all 16158
imp 16159 89
imp 16160 16007
imp 16155 16161
spec 16137 15398 16138
spec 16162 600 16163
= 15402 15398
= 15988 1
imp 16166 16007
spec 110 15402 1729
spec 16167 15398 16168
= 1 16141
mulS 420 5
law 16171
refl 15398
law 16173
subst 16170 15398 15402 16172 16174
mp 16165 16169 16175
mp 16150 16164 16176
= 16156 1449
imp 16178 89
all 16179
imp 16180 89
imp 1836 16181
imp 15035 16182
= 1889 1888
imp 16184 89
all 16185
imp 16186 89
= 14576 2498
imp 16188 89
all 16189
imp 16190 89
imp 108 16191
imp 16187 16192
all 16193
= 1922 112
imp 16195 89
all 16196
imp 16197 89
* 1921 17
+ 16199 1
= 16200 148
imp 16201 89
all 16202
imp 16203 89
imp 108 16204
imp 16198 16205
all 16206
all 16207
spec 157 420 1729
spec 16208 420 16209
spec 16194 6 16210
spec 16183 1 16211
mp 15031 16212 15069
mp 186 16213 1729
mp 16146 16177 16214
mp 16114 16140 16215
= 601 601
spec 16108 17 1729
mp 16217 16218 15876
intro 16219
mp 16110 16216 16220
mp 15993 16105 16221
mp 15949 15987 16222
= 601 598
= 15762 1
imp 16225 15962
spec 110 601 1729
spec 16226 598 16227
= 1 15744
refl 598
law 16230
subst 16229 598 252 1729 16231
subst 16225 252 598 16232 1729
mp 16224 16228 16233
mp 15945 16223 16234
mp 15939 15940 16235
intro 16236
imp 204 89
spec 486 1 1729
spec 485 5 16239
mp 16238 16240 1729
mp 186 16237 16241
intro 16242
dne 16243
intro 16244
intro 16245
intro 16246
gen 16247
gen 16248
gen 16249
gen 16250
gen 16251
gen 16252
mp 611 15933 16253
intro 16254
imp 1840 1253
imp 1500 16256
spec 6029 112 6030
spec 16257 51 16258
mp 495 16259 1729
mp 503 16260 1729
mp 1733 6024 16261
intro 16262
dne 16263
intro 16264
mp 504 1729 16265
= 113 0
imp 16267 89
all 16268
imp 16269 89
imp 1117 308
imp 945 16271
spec 2217 17 2218
spec 16272 0 16273
mp 499 16274 1729
imp 15474 1117
spec 110 17 1729
spec 16276 0 16277
mp 505 16278 1729
mp 16270 16275 16279
mp 1302 6051 16280
intro 16281
dne 16282
intro 16283
mp 506 1729 16284
spec 574 1 1729
mp 456 8406 1729
intro 16287
mp 459 6660 16288
intro 16289
mp 462 16286 16290
intro 16291
intro 16292
intro 16293
mp 578 16285 16294
intro 16295
mp 581 16266 16296
intro 16297
intro 16298
intro 16299
intro 16300
intro 16301
intro 16302
gen 16303
gen 16304
gen 16305
gen 16306
mp 593 16255 16307
intro 16308
mp 186 1729 16241
intro 16310
dne 16311
intro 16312
gen 16313
gen 16314
mp 491 16309 16315
intro 16316
imp 3284 89
spec 209 5 11468
imp 912 451
spec 206 5 1729
spec 16320 1 16321
mp 200 16322 1729
mp 204 16319 16323
spec 13977 1 13978
subst 3284 1 5 1729 3359
mp 104 16325 16326
mp 108 1729 16327
intro 16328
mp 16318 16324 16329
intro 16330
gen 16331
gen 16332
mp 487 16317 16333
intro 16334
imp 97 483
spec 175 0 1729
spec 16336 1 16337
mp 97 16338 2288
gen 16339
mp 484 16335 16340
intro 16341
mp 470 1729 1729
intro 16343
intro 16344
mp 472 1729 16345
intro 16346
dne 16347
mp 467 1729 1729
intro 16349
intro 16350
mp 469 16348 16351
intro 16352
dne 16353
mp 383 16354 1729
mp 387 16355 1729
intro 16356
intro 16357
intro 16358
gen 16359
gen 16360
gen 16361
mp 479 16342 16362
intro 16363
imp 709 276
imp 16365 89
imp 16366 89
imp 232 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
= 7 6945
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
imp 308 16380
imp 16381 89
imp 16382 89
imp 16375 16383
imp 16384 89
spec 366 51 1729
spec 287 5 1729
mp 16375 1729 16387
= 1 6945
refl 218
law 16390
subst 16389 218 5 11059 16391
subst 186 5 218 16392 1729
mp 16379 8300 16393
intro 16394
mp 16382 16388 16395
intro 16396
mp 16385 16386 16397
intro 16398
intro 16399
intro 16400
mp 370 6023 16401
intro 16402
mp 373 6022 16403
intro 16404
intro 16405
gen 16406
gen 16407
mp 379 16364 16408
intro 16409
= 51 225
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 223 16415
imp 16416 89
= 51 244
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 242 16422
imp 16423 89
s 452
+ 16425 1
= 16426 258
imp 16427 89
all 16428
imp 16429 89
+ 263 452
= 51 16431
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
imp 16430 16436
imp 16437 89
imp 16424 16438
imp 236 16439
all 16440
all 16441
imp 16417 89
imp 16442 16443
imp 16444 89
imp 16445 89
imp 16417 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
spec 285 51 1729
s 11762
= 217 16453
imp 16454 89
all 16455
imp 16456 89
* 1 16453
+ 16458 51
= 51 16459
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 16457 16464
imp 16465 89
* 168 51
s 16467
= 7 16468
imp 16469 89
all 16470
imp 16471 89
* 1 16468
+ 16473 5
= 51 16474
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 16472 16479
imp 16480 89
+ 14420 1
* 256 51
s 16483
= 16482 16484
imp 16485 89
all 16486
imp 16487 89
* 1 16484
+ 16489 355
= 51 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 16488 16495
imp 16496 89
imp 16481 16497
imp 236 16498
all 16499
all 16500
imp 16466 89
imp 16501 16502
imp 16503 89
imp 16504 89
imp 16466 16505
imp 16506 89
spec 16449 51 1729
+ 216 0
= 16509 16453
spec 16455 0 1729
= 16509 1
+ 51 51
= 1 16453
= 16453 1
= 1 16513
= 16513 1
+ 51 0
s 16518
= 16519 193
add0 51
law 16521
refl 16519
law 16523
subst 16520 16518 51 16522 16524
addS 51 0
law 16526
subst 16517 16519 216 16525 16527
refl 16513
law 16529
subst 16516 16513 216 16528 16530
= 16453 193
refl 16453
law 16533
subst 16532 11762 51 11777 16534
subst 16515 216 16513 16531 16535
subst 16514 16453 16513 16536 16534
+ 16513 0
add0 16513
law 16539
= 16509 12230
refl 16509
law 16542
subst 16541 216 16513 16531 16543
subst 16512 16538 16513 16540 16544
subst 16512 16513 16453 16537 16545
mp 16510 16511 16546
intro 16547
mp 16457 1729 16548
* 0 16453
+ 16550 51
= 51 16551
spec 16461 0 1729
= 1 16551
= 16551 1
+ 0 51
spec 3 51 1729
= 16551 12225
= 16550 1
* 0 16513
spec 49 16513 1729
= 16550 48
refl 16550
law 16563
subst 16562 16453 16513 16536 16564
subst 16559 16560 0 16561 16565
refl 16551
law 16567
subst 16558 16550 0 16566 16568
subst 16555 16556 51 16557 16569
subst 16554 16551 51 16570 16568
mp 16552 16553 16571
intro 16572
mp 16463 16549 16573
intro 16574
mp 16466 1729 16575
mp 16501 1729 8401
mp 16466 16577 16575
intro 16578
mp 16504 16576 16579
intro 16580
mp 16507 16508 16581
intro 16582
mp 16451 16452 16583
intro 16584
gen 16585
mp 288 16410 16586
intro 16587
spec 1975 1 1976
spec 11241 5 16589
spec 7268 1 7269
mp 108 16591 1729
mp 187 16592 1729
mp 186 16590 16593
mp 204 16594 1729
mp 8382 8383 16595
intro 16596
dne 16597
intro 16598
intro 16599
gen 16600
gen 16601
mp 215 16588 16602
intro 16603
spec 838 1 1729
+ 420 5
= 16606 1
= 1 133
refl 135
law 16609
subst 16608 135 17 1729 16610
subst 2188 17 135 16611 2252
= 16606 128
+ 51 5101
+ 112 193
+ 127 6
= 1 16616
= 16616 1
+ 127 9814
= 16619 1
+ 51 5154
= 16621 304
spec 10044 1 10045
refl 5133
law 16624
subst 16622 113 5101 16623 16625
+ 127 304
+ 51 128
= 16627 16628
spec 10056 51 10057
spec 16629 1 16630
subst 16620 5133 16614 16626 16631
= 16616 128
refl 16615
law 16634
subst 16633 193 304 12244 16635
subst 16618 5132 16614 16632 16636
subst 16617 16615 16614 16637 16635
+ 5074 1
+ 5130 5
= 16640 1
+ 5130 1
= 16642 16628
spec 11637 112 11638
spec 16643 1 16644
subst 16641 5133 16614 16626 16645
= 16606 13
refl 330
law 16648
subst 16647 329 5074 10646 16649
subst 16607 16639 16614 16646 16650
subst 16607 16614 16615 16638 16651
subst 16613 193 5 5933 16652
subst 16607 135 17 16612 16653
mp 1579 16605 16654
intro 16655
mp 840 1729 16656
intro 16657
gen 16658
mp 196 5891 16659
intro 16660
dne 16661
mp 1582 1729 16662
intro 16663
= 112 113
subst 16665 0 1 4211 4825
subst 15474 25 5 1729 16666
mp 37 1729 16667
intro 16668
dne 16669
mp 1582 1729 16670
intro 16671
mp 192 16664 16672
intro 16673
dne 16674
mp 1582 1729 16675
intro 16676
gen 16677
mp 107 1729 16678
intro 16679
dne 16680
intro 16681
intro 16682
gen 16683
gen 16684
mp 211 16604 16685
intro 16686
= 8 168
imp 16688 89
all 16689
imp 16690 89
imp 488 16691
all 16692
imp 206 16693
all 16694
imp 97 89
imp 16696 1306
all 16697
ind 206
mp 97 1729 2288
intro 16700
dne 16701
intro 16702
gen 16703
mp 16698 16699 16704
= 25 329
imp 16706 89
all 16707
imp 16708 89
spec 175 1 1729
spec 174 17 16710
imp 5960 562
spec 16712 1 1729
= 563 6
imp 16714 89
all 16715
imp 16716 89
imp 1117 16717
spec 175 17 1729
spec 16718 1 16719
mp 121 16720 1729
subst 1586 193 5 5933 16721
mp 1582 1729 16722
intro 16723
mp 912 16713 16724
mp 451 16711 16725
subst 6219 193 5 5933 16726
mp 16709 1729 16727
intro 16728
gen 16729
mp 196 5891 16730
intro 16731
dne 16732
mp 16691 1729 16733
intro 16734
spec 97 6 1729
subst 1263 0 1 4211 16736
mp 16691 1729 16737
intro 16738
mp 192 16735 16739
intro 16740
dne 16741
intro 16742
gen 16743
intro 16744
gen 16745
mp 16695 16705 16746
mp 207 16687 16747
intro 16748
= 193 0
imp 16750 89
= 6 193
imp 16752 89
all 16753
imp 16754 89
imp 16751 16755
imp 198 16756
all 16757
imp 297 89
= 0 193
imp 16760 89
all 16761
imp 16762 89
imp 16759 16763
ind 198
mp 297 1729 2234
intro 16766
dne 16767
intro 16768
mp 16764 16765 16769
= 193 193
spec 16753 1 1729
refl 193
law 16773
mp 16771 16772 16774
intro 16775
intro 16776
intro 16777
gen 16778
mp 16758 16770 16779
mp 199 16749 16780
intro 16781
mp 186 16590 1729
spec 110 1 1729
spec 109 5 16784
subst 2271 5 1 1729 2286
mp 3284 16785 16786
mp 204 16783 16787
mp 8382 8383 16788
intro 16789
intro 16790
gen 16791
gen 16792
mp 190 16782 16793
intro 16794
nz 1
law 16796
+ 5 193
= 16798 12201
+ 1 6
= 16800 12230
imp 16801 1254
+ 1 168
= 16803 13
= 168 5
imp 16804 16805
all 16806
spec 46 193 1729
spec 16807 0 16808
spec 16802 5 16809
+ 17 6
= 16811 1
= 1 4818
refl 12201
law 16814
subst 16813 12201 5 12205 16815
subst 12181 5 12201 16816 1729
+ 17 9814
= 16818 1
+ 17 304
= 16820 12190
spec 9898 51 9899
spec 16821 1 16822
subst 16819 11101 12178 12188 16823
= 16811 25
refl 16798
law 16826
subst 16825 193 304 12244 16827
subst 16812 11100 12178 16824 16828
subst 16812 12178 7 12220 16829
subst 16812 7 12201 16817 16830
mp 16799 16810 16831
mp 16750 16797 16832
mp 89 1729 16833
intro 16834
gen 16835
mp 179 1729 16836
intro 16837
dne 16838
intro 16839
gen 16840
mp 182 16795 16841
intro 16842
spec 1964 1 1729
+ 329 5
= 16845 193
= 1 135
refl 25
law 16848
subst 16847 25 5 1729 16849
subst 2271 5 25 16850 2286
= 16845 1
+ 51 42
s 25
s 135
= 1 16855
= 16855 1
+ 42 51
+ 5 112
+ 16859 51
= 16860 1
+ 1 5072
spec 11102 17 11104
+ 1 5100
+ 5 5105
= 16865 8
refl 16864
law 16867
subst 16866 5100 5072 5104 16868
+ 16859 1
= 16870 9896
spec 22 17 9598
spec 16871 51 16872
subst 16861 16864 16862 16869 16873
subst 16861 16862 16853 16863 16874
s 42
= 1 16860
+ 42 0
s 16878
+ 16859 0
s 16880
= 16881 193
add0 42
law 16883
refl 16879
law 16885
subst 16882 16878 42 16884 16886
addS 42 0
law 16888
subst 16861 16879 16876 16887 16889
refl 16858
law 16891
subst 16877 16858 16876 16890 16892
= 16855 193
spec 5102 1 5103
refl 16854
law 16896
subst 16894 25 42 16895 16897
subst 16857 16876 16858 16893 16898
subst 16857 16858 16853 16875 16899
subst 16856 16854 16853 16900 16897
+ 5074 5
= 16902 1
+ 51 135
= 16904 304
refl 12190
law 16906
subst 16905 25 42 16895 16907
= 16639 5133
spec 11637 17 11638
spec 16909 1 16910
subst 16903 12190 16853 16908 16911
= 16845 13
refl 169
law 16914
subst 16913 168 5072 5120 16915
subst 16852 12189 16853 16912 16916
subst 16852 16853 16854 16901 16917
subst 16846 25 5 16851 16918
mp 170 16844 16919
intro 16920
mp 1966 1729 16921
intro 16922
gen 16923
mp 107 1729 16924
intro 16925
dne 16926
intro 16927
gen 16928
gen 16929
mp 176 16843 16930
intro 16931
spec 130 1 1729
+ 113 5
= 16934 18
= 5155 113
= 5154 112
imp 16936 16937
= 7845 8
= 7844 5
imp 16939 16940
all 16941
spec 40 113 1729
spec 16942 17 16943
spec 16938 5 16944
+ 5154 17
= 16946 1
+ 1 16859
+ 133 5
= 1 16949
= 16949 1
+ 5067 5
= 16952 1
+ 5 5101
spec 32 112 9914
+ 17 5154
= 16956 25
refl 9896
law 16958
subst 16957 113 5101 16623 16959
+ 5067 1
+ 17 128
= 16961 16962
spec 9556 112 9557
spec 16963 1 16964
subst 16953 9896 16954 16960 16965
subst 16953 16954 16948 16955 16966
= 16949 13
spec 10044 5 10045
refl 159
law 16970
subst 16968 135 16859 16969 16971
subst 16951 16870 16948 16967 16972
subst 16950 159 16948 16973 16971
+ 5101 5
+ 5 127
+ 16976 17
= 16977 1
+ 1 135
+ 5 133
= 16980 8
refl 16979
law 16982
subst 16981 135 16859 16969 16983
+ 16976 1
= 16985 5136
spec 22 112 9598
spec 16986 5 16987
subst 16978 16979 16948 16984 16988
= 16946 42
refl 16934
law 16991
subst 16990 113 5101 16623 16992
subst 16947 16975 16948 16989 16993
subst 16947 16948 159 16974 16994
subst 16947 159 18 1729 16995
mp 16935 16945 16996
mp 114 16933 16997
intro 16998
mp 132 1729 16999
intro 17000
gen 17001
mp 162 1729 17002
intro 17003
dne 17004
intro 17005
gen 17006
gen 17007
gen 17008
mp 167 16932 17009
intro 17010
= 14490 146
imp 17012 89
all 17013
imp 17014 89
= 14502 1403
imp 17016 89
all 17017
imp 17018 89
+ 355 4231
+ 1403 17020
= 17021 146
spec 17017 17020 1729
+ 6780 64
+ 4917 17024
= 17025 798
= 1 9444
refl 1037
law 17028
subst 17027 1037 127 1729 17029
subst 2242 127 1037 17030 2244
* 9444 5
+ 6780 17032
+ 4917 17033
* 9444 1
= 17034 17035
= 1 5154
refl 113
law 17038
subst 17037 113 17 1729 17039
subst 2188 17 113 17040 2252
= 17034 1
+ 355 1219
+ 3786 17043
+ 64 17044
* 1037 113
* 9444 5154
= 1 17047
= 17047 1
+ 5 252
* 17050 5101
+ 17 395
* 17052 16976
= 17053 1
+ 64 355
+ 3786 1219
+ 17055 17056
+ 1307 6780
+ 691 6688
+ 17058 17059
= 17060 1
+ 355 17056
+ 64 17062
+ 6780 17059
+ 1307 17064
= 17065 10309
+ 6780 3762
+ 691 11622
= 17067 17068
spec 12652 3786 12653
spec 17069 1219 17070
refl 17063
law 17072
subst 17066 17062 17044 17071 17073
+ 17058 1
+ 1307 11622
= 17075 17076
spec 10419 355 10420
spec 17077 17056 17078
subst 17061 17063 17045 17074 17079
* 5 5101
* 252 5101
+ 17081 17082
* 17 16976
* 395 16976
+ 17084 17085
= 17086 1
+ 17055 17082
+ 17058 17085
= 17089 17075
= 17085 1
+ 4236 1403
+ 10121 4917
= 17093 1
+ 3786 1403
+ 691 4917
= 17096 3762
spec 10128 112 10129
refl 17095
law 17099
subst 17097 1403 1219 17098 17100
+ 1 4917
= 17093 17102
refl 17092
law 17104
subst 17103 4236 3786 10130 17105
subst 17094 17095 17056 17101 17106
* 395 8
+ 10121 10127
= 17108 17109
* 309 8
* 309 5
+ 17112 12796
= 17111 17113
all 17114
spec 74 252 1729
spec 17115 1 17116
spec 17110 112 17117
subst 17091 17092 17056 17107 17118
refl 17088
law 17120
subst 17090 17082 17056 17119 17121
+ 1 17085
= 17086 17123
= 17084 1
+ 59 355
+ 69 6780
= 17127 12489
refl 17126
law 17129
subst 17128 59 64 11682 17130
spec 9667 1 9668
spec 72 112 17132
subst 17125 17126 17055 17131 17133
refl 17083
law 17135
subst 17124 17081 17055 17134 17136
subst 17087 17088 17057 17122 17137
* 17052 1
+ 70 10127
= 17139 17140
* 135 1
+ 882 59
= 17142 17143
all 17144
spec 80 5 1729
spec 17145 252 17146
spec 17141 5101 17147
subst 17054 17083 17057 17138 17148
subst 17054 17057 17045 17080 17149
* 17050 113
* 17052 5154
= 17152 17139
refl 17151
law 17154
subst 17153 113 5101 16623 17155
* 1 5154
= 17047 17157
spec 9759 5 9760
refl 17046
law 17160
subst 17158 1037 17050 17159 17161
subst 17049 17151 17051 17156 17162
subst 17049 17051 17045 17150 17163
subst 17048 17046 17045 17164 17161
+ 3786 355
+ 64 17166
+ 1219 17167
+ 691 6780
+ 1307 17169
+ 6688 17170
= 17171 1
+ 1219 17166
+ 64 17173
+ 6688 17169
+ 1307 17175
= 17176 10309
= 17175 1
+ 1219 355
+ 3786 17179
+ 6688 6780
+ 691 17181
= 17182 3762
+ 6688 1
+ 1 6688
= 17184 17185
spec 15 1219 1729
spec 17186 355 17187
refl 17180
law 17189
subst 17183 17179 17043 17188 17190
+ 6688 3762
+ 691 17184
= 17192 17193
+ 6715 8
+ 6715 1
+ 5 17196
= 17195 17197
all 17198
spec 34 1219 1729
spec 17199 3786 17200
spec 17194 355 17201
subst 17178 17180 17044 17191 17202
refl 17174
law 17204
subst 17177 17173 17044 17203 17205
+ 6688 10309
+ 1307 17184
= 17207 17208
spec 17199 64 17200
spec 17209 17166 17210
subst 17172 17174 17045 17206 17211
* 1037 1
+ 355 17213
+ 1219 17214
+ 6688 17033
= 17216 17184
= 17033 1
+ 64 3786
+ 355 17219
+ 1307 691
+ 6780 17221
= 17222 1
+ 355 3786
+ 64 17224
+ 6780 691
+ 1307 17226
= 17227 10309
spec 12490 3786 12491
refl 17225
law 17230
subst 17228 17224 17166 17229 17231
+ 6780 10309
= 17233 17076
spec 12652 64 12653
spec 17234 3786 17235
subst 17223 17225 17167 17232 17236
= 17033 11622
= 17032 1
* 17050 1
* 17052 5
= 17241 1
+ 59 4236
+ 69 10121
= 17244 1
+ 64 4236
+ 1307 10121
= 17247 10309
refl 17246
law 17249
subst 17248 4236 3786 10130 17250
= 17244 10134
refl 17243
law 17253
subst 17252 59 64 11682 17254
subst 17245 17246 17219 17251 17255
spec 17141 1 17147
subst 17242 17243 17219 17256 17257
= 17032 64
refl 17213
law 17260
subst 17259 1037 17050 17159 17261
subst 17239 17240 17219 17258 17262
refl 17214
law 17264
subst 17238 17213 17219 17263 17265
subst 17218 17220 17167 17237 17266
refl 17215
law 17268
subst 17217 17214 17167 17267 17269
+ 1 17033
= 17034 17271
+ 1403 17214
refl 17273
law 17274
subst 17272 1403 1219 17098 17275
subst 17042 17215 17168 17270 17276
subst 17042 17168 17045 17212 17277
subst 17042 17045 17046 17165 17278
subst 17036 113 17 17041 17279
subst 17026 1037 127 17031 17280
mp 17022 17023 17281
intro 17282
mp 17019 1729 17283
intro 17284
gen 17285
mp 116 1729 17286
intro 17287
dne 17288
mp 17015 1729 17289
intro 17290
gen 17291
mp 131 1729 17292
intro 17293
dne 17294
intro 17295
intro 17296
gen 17297
gen 17298
gen 17299
gen 17300
mp 158 17011 17301
intro 17302
+ 5064 1
= 17304 133
imp 17305 89
all 17306
imp 17307 89
+ 1406 1
= 17309 5064
imp 17310 89
all 17311
imp 17312 89
+ 5064 8
= 17314 133
spec 17311 8 1729
+ 1406 18
= 17317 5101
+ 9444 1
= 17317 17319
= 17317 1
+ 5 5127
+ 1 17322
+ 1037 113
+ 9444 5154
= 1 17325
= 17325 1
+ 17050 5101
+ 17052 16976
= 17329 1
+ 1 5127
+ 5 17331
spec 32 5127 9914
+ 252 5101
+ 5 17334
+ 395 16976
+ 17 17336
= 17337 25
= 17336 1
+ 1 5064
+ 5 1406
= 17341 8
spec 9759 112 9760
refl 17340
law 17344
subst 17342 5064 5127 17343 17345
+ 309 8
+ 5 1990
= 17347 17348
all 17349
spec 34 252 1729
spec 17350 1 17351
spec 5092 112 17352
subst 17339 17340 17331 17346 17353
refl 17335
law 17355
subst 17338 17334 17331 17354 17356
+ 17052 1
+ 17 1843
= 17358 17359
spec 9556 252 9557
spec 17360 5101 17361
subst 17330 17335 17332 17357 17362
subst 17330 17332 17323 17333 17363
+ 17050 113
+ 17052 5154
= 17366 17358
refl 17365
law 17368
subst 17367 113 5101 16623 17369
+ 1 5154
= 17325 17371
refl 17324
law 17373
subst 17372 1037 17050 17159 17374
subst 17327 17365 17328 17370 17375
subst 17327 17328 17323 17364 17376
subst 17326 17324 17323 17377 17374
+ 5127 13
+ 127 395
+ 17380 9608
= 17381 1
+ 1 17050
+ 112 17383
+ 5 17052
+ 127 17385
= 17386 1
+ 112 17050
+ 1 17388
+ 127 17052
+ 5 17390
= 17391 8
+ 127 25
= 17393 16962
spec 10056 5 10057
spec 17394 252 17395
refl 17389
law 17397
subst 17392 17388 17322 17396 17398
spec 5137 17050 10064
subst 17387 17389 17323 17399 17400
+ 252 13
+ 112 17402
+ 395 9608
+ 127 17404
= 17405 128
= 17404 1
+ 1 1037
+ 5 9444
= 17409 8
refl 17408
law 17411
subst 17410 1037 17050 17159 17412
spec 5092 5 17352
subst 17407 17408 17383 17413 17414
refl 17403
law 17416
subst 17406 17402 17383 17415 17417
+ 17380 1
+ 127 1843
= 17419 17420
+ 1037 1
= 17422 10053
all 17423
spec 23 112 1729
spec 17424 252 17425
spec 17421 13 17426
subst 17382 17403 17384 17418 17427
subst 17382 17384 17323 17401 17428
+ 5127 8
+ 17380 18
= 17431 17419
refl 17430
law 17433
subst 17432 8 13 9856 17434
+ 1 18
= 17317 17436
refl 17314
law 17438
subst 17437 5064 5127 17343 17439
subst 17321 17430 17379 17435 17440
subst 17321 17379 17323 17429 17441
subst 17321 17323 17324 17378 17442
subst 17320 113 17 17041 17443
subst 17318 1037 127 17031 17444
mp 17315 17316 17445
intro 17446
mp 17313 1729 17447
intro 17448
gen 17449
mp 116 1729 17450
intro 17451
dne 17452
mp 17308 1729 17453
intro 17454
gen 17455
mp 131 1729 17456
intro 17457
dne 17458
intro 17459
intro 17460
gen 17461
gen 17462
gen 17463
gen 17464
mp 145 17303 17465
intro 17466
= 5135 17
spec 14000 8 1729
+ 252 18
= 17470 1
= 17470 13
= 1 7844
subst 17473 5154 112 1729 7970
refl 112
law 17475
subst 11424 112 5154 17474 17476
+ 1 16976
+ 7844 5
= 1 17479
= 17479 1
+ 8134 5
= 17482 1
+ 5 9602
spec 32 127 9914
+ 17 1037
= 17486 25
spec 5081 1 5082
refl 5136
law 17489
subst 17487 128 9602 17488 17490
+ 8134 1
+ 17 1501
= 17492 17493
spec 9556 127 9557
spec 17494 1 17495
subst 17483 5136 17484 17491 17496
subst 17483 17484 17478 17485 17497
= 17479 13
spec 5081 5 5082
refl 5155
law 17501
subst 17499 5154 16976 17500 17502
subst 17481 16985 17478 17498 17503
subst 17480 5155 17478 17504 17502
+ 127 13
+ 252 9608
= 17507 1
+ 5 7844
= 17509 8
refl 17371
law 17511
subst 17510 5154 16976 17500 17512
spec 5093 1 5094
spec 10055 5 17514
subst 17508 17371 17478 17513 17515
= 17470 1501
refl 5135
law 17518
subst 17517 8 13 9856 17519
subst 17471 17506 17478 17516 17520
subst 17471 17478 5155 17505 17521
subst 17472 5154 112 17477 17522
subst 17471 113 17 17041 17523
mp 17468 17469 17524
intro 17525
mp 14002 1729 17526
intro 17527
gen 17528
mp 116 1729 17529
intro 17530
dne 17531
mp 3416 1729 17532
intro 17533
gen 17534
mp 116 1729 17535
intro 17536
dne 17537
intro 17538
intro 17539
gen 17540
gen 17541
gen 17542
mp 126 17467 17543
intro 17544
= 12201 1
spec 106 0 1729
= 4818 1
subst 17548 5 1 1729 12205
mp 17546 17547 17549
intro 17550
intro 17551
gen 17552
gen 17553
mp 111 17545 17554
intro 17555
= 12225 193
spec 100 51 1729
= 1 6
subst 17559 193 304 12244 16774
subst 12229 304 193 17560 12227
mp 17557 17558 17561
intro 17562
gen 17563
mp 103 17556 17564
intro 17565
spec 95 1 1729
spec 3 1 1729
mp 3 17567 17568
intro 17569
gen 17570
mp 98 17566 17571
intro 17572
= 12230 1
spec 90 0 1729
mp 17574 17575 12234
intro 17576
gen 17577
mp 93 17573 17578
intro 17579
* 69 193
* 5 193
* 17 17582
= 17581 17583
imp 84 17584
all 17585
* 59 0
* 1 0
* 5 17588
= 17587 17589
ind 84
* 69 0
= 17592 1
* 5 0
= 5769 70
= 1 17594
mul0 1
law 17597
refl 17588
law 17599
subst 17596 17588 0 17598 17600
refl 17594
law 17602
subst 17595 0 17588 17601 17603
= 1 5769
mul0 5
law 17606
subst 17605 17594 0 17607 17603
subst 2204 17594 17589 17604 17608
mul0 59
law 17610
subst 17593 0 17589 17609 17611
mp 17590 17591 17612
* 934 6
= 17614 1
+ 82 69
* 934 5
+ 17617 934
= 17618 1
+ 83 69
+ 12904 934
= 17621 1
+ 59 5
* 17 17623
+ 69 17
* 112 17625
= 17626 882
* 17 6
= 1 17628
mulS 5 1
law 17630
refl 17582
law 17632
subst 17629 17582 17623 17631 17633
refl 17624
law 17635
subst 17627 17623 17582 17634 17636
= 1 17626
+ 69 1
* 112 17639
+ 12904 882
= 17640 17641
spec 10485 59 10486
spec 17642 5 17643
subst 17638 17624 17620 17644 17636
subst 17622 17624 17583 17637 17645
= 17618 11987
refl 17616
law 17648
subst 17647 82 83 1729 17649
subst 17619 17620 17583 17646 17650
mulS 69 1
law 17652
subst 17615 17616 17583 17651 17653
intro 17654
gen 17655
mp 17586 17613 17656
gen 17657
gen 17658
mp 87 17580 17659
intro 17660
+ 112 17
* 17662 5
= 17663 1
* 1 18
* 5 17662
= 17666 1
+ 5812 64
+ 355 1307
= 17669 1
+ 70 64
+ 148 1307
= 17672 5718
spec 66 1 1729
spec 65 5 17674
refl 17671
law 17676
subst 17673 64 59 17675 17677
+ 1 1307
= 17669 17679
spec 65 17 17674
refl 17668
law 17682
subst 17680 5812 70 17681 17683
subst 17670 17671 77 17678 17684
* 5 113
+ 355 59
= 17686 17687
spec 73 17 9703
spec 17688 5 17689
subst 17667 17668 77 17685 17690
* 17662 1
* 1 17662
= 17692 17693
spec 66 18 1729
spec 17694 1 17695
subst 17664 17665 77 17691 17696
gen 17697
gen 17698
gen 17699
mp 81 17661 17700
intro 17701
* 17 16798
* 17 193
+ 69 17704
= 17703 17705
imp 72 17706
all 17707
* 5 12230
+ 59 17594
= 17709 17710
ind 72
* 17 12201
= 17713 1
= 69 1
+ 59 0
+ 69 0
= 17717 17639
refl 17716
law 17719
subst 17718 0 17594 17608 17720
= 1 17717
add0 59
law 17723
subst 17722 17716 59 17724 17720
subst 17715 17716 17710 17721 17725
= 17713 70
refl 17709
law 17728
subst 17727 12230 1 12234 17729
subst 17714 59 17710 17726 17730
mp 17711 17712 17731
* 112 16811
= 17733 1
* 17 9
s 18
* 112 17736
= 17737 1
+ 68 17
* 112 18
+ 17740 112
= 17741 1
+ 71 17
+ 934 148
+ 17744 112
= 17745 1
+ 70 17
+ 69 17747
+ 148 112
+ 934 17749
+ 934 1
= 17750 17751
* 112 6
= 1 17753
mulS 17 1
law 17755
refl 17704
law 17757
subst 17754 17704 17747 17756 17758
refl 17748
law 17760
subst 17752 17747 17704 17759 17761
+ 17744 1
+ 934 5718
= 17763 17764
+ 4707 5
+ 17766 1
+ 4707 8
= 17767 17768
all 17769
spec 23 69 1729
spec 17770 70 17771
spec 17765 17 17772
subst 17746 17748 17705 17762 17773
= 17741 5101
refl 17739
law 17776
subst 17775 68 71 1729 17777
subst 17742 17743 17705 17774 17778
mulS 17 8
law 17780
subst 17738 17739 17705 17779 17781
= 17733 882
addS 5 1
law 17784
refl 17703
law 17786
subst 17783 16798 9 17785 17787
subst 17734 17735 17705 17782 17788
intro 17789
gen 17790
mp 17708 17732 17791
gen 17792
gen 17793
mp 75 17702 17794
intro 17795
= 17582 15145
imp 65 17797
all 17798
= 17588 48
ind 65
= 17594 1
* 0 5
= 1 17803
spec 49 1 1729
refl 48
law 17806
subst 17804 48 0 17805 17807
subst 17802 0 48 17808 17598
mp 17800 17801 17809
= 17628 1
= 17625 1
+ 64 5
* 6 17
= 1 17814
spec 62 1 1729
spec 61 5 17816
refl 15145
law 17818
subst 17815 15145 17813 17817 17819
= 17625 42
refl 17623
law 17822
subst 17821 59 64 1729 17823
subst 17812 17813 15145 17820 17824
subst 17811 17623 15145 17825 17631
intro 17826
gen 17827
mp 17799 17810 17828
gen 17829
mp 67 17796 17830
intro 17831
* 6 193
+ 17582 193
= 17833 17834
imp 61 17835
all 17836
+ 17588 0
= 15286 17838
ind 61
= 15290 1
+ 17594 0
= 1 17842
add0 17588
law 17844
refl 17838
law 17846
subst 17843 17838 17588 17845 17847
subst 2204 17588 17838 17848 17601
subst 17841 0 17838 17849 15294
mp 17839 17840 17850
* 168 6
= 17852 1
+ 12454 168
= 17854 1
+ 60 6
+ 69 5
+ 17857 168
= 17858 1
+ 60 5
s 17860
+ 17857 17
s 17862
= 17863 1
+ 17623 1
s 17865
+ 17625 5
s 17867
= 17868 1
+ 17623 193
+ 17625 6
= 17871 16800
refl 17870
law 17873
subst 17872 17623 17582 17634 17874
= 1 17871
addS 17623 1
law 17877
subst 17876 17870 17866 17878 17874
subst 17869 17870 17834 17875 17879
= 17863 193
+ 17857 1
+ 17639 5
= 17882 17883
+ 1020 1
+ 17751 5
= 17885 17886
all 17887
spec 29 59 1729
spec 17888 1 17889
spec 17884 5 17890
refl 17861
law 17892
subst 17881 17860 17865 17891 17893
subst 17864 17866 17834 17880 17894
addS 60 5
law 17896
subst 17859 17861 17834 17895 17897
= 17854 16803
subst 17899 58 60 1729 15414
subst 17855 17856 17834 17898 17900
mulS 6 1
law 17902
subst 17853 15412 17834 17901 17903
intro 17904
gen 17905
mp 17837 17851 17906
gen 17907
mp 63 17832 17908
intro 17909
* 51 193
= 17911 193
imp 56 17912
all 17913
* 51 0
= 17915 0
ind 56
mul0 51
law 17918
mp 17916 17917 17919
* 51 6
= 17921 1
+ 55 51
+ 218 51
= 17924 1
+ 55 0
s 17926
+ 218 0
s 17928
= 17929 1
subst 14260 55 1 1729 14262
= 17929 193
add0 55
law 17933
refl 17927
law 17935
subst 17932 17926 55 17934 17936
subst 17930 14253 193 17931 17937
addS 55 0
law 17939
subst 17925 17927 193 17938 17940
mulS 51 1
law 17942
subst 17922 17923 193 17941 17943
intro 17944
gen 17945
mp 17914 17920 17946
mp 57 17910 17947
intro 17948
= 9650 1
+ 17588 1
+ 17594 5
= 17952 1
= 17952 13
refl 17951
law 17955
subst 17954 17588 0 17598 17956
subst 17953 2 1 17568 17957
mulS 1 0
law 17959
subst 17950 17951 1 17958 17960
gen 17961
mp 54 17949 17962
intro 17963
* 0 193
= 17965 0
imp 49 17966
all 17967
* 0 0
= 17969 0
ind 49
mul0 0
law 17972
mp 17970 17971 17973
* 0 6
= 17975 1
+ 48 0
+ 17803 0
= 17978 1
add0 48
law 17980
subst 17979 48 0 1729 17981
mulS 0 1
law 17983
subst 17976 17977 0 17982 17984
intro 17985
gen 17986
mp 17968 17974 17987
mp 50 17964 17988
intro 17989
= 113 25
imp 17991 5615
= 128 8
= 127 5
imp 17993 17994
all 17995
spec 40 17 1729
spec 17996 5 17997
spec 17992 1 17998
= 135 1
= 16859 1
spec 14 5 12226
subst 18001 13 8 18002 1729
subst 18000 42 8 18003 16895
mp 36 17999 18004
intro 18005
gen 18006
gen 18007
gen 18008
mp 47 17990 18009
intro 18010
+ 17 193
= 18012 16798
imp 18013 37
imp 38 18014
all 18015
= 12201 12230
imp 18017 104
ind 38
subst 17548 12230 1 12234 1729
subst 5438 12201 1 18020 16816
intro 18021
mp 18018 18019 18022
= 16854 9
inj 25 8
law 18025
+ 112 6
= 18027 1
subst 18028 16798 9 17785 1729
= 1 18027
addS 17 1
law 18031
refl 18012
law 18033
subst 18030 18012 16854 18032 18034
subst 16857 18012 9 18029 18035
mp 18024 18026 18036
mp 36 1729 18037
intro 18038
intro 18039
gen 18040
mp 18016 18023 18041
gen 18042
gen 18043
mp 41 18011 18044
intro 18045
+ 112 18
= 18047 1
+ 17662 5
= 18049 1
+ 9608 1
+ 17 112
+ 18052 1
= 18053 10336
spec 9556 17 9557
spec 18054 1 18055
= 18049 13
spec 5102 5 5103
refl 19
law 18059
subst 18057 18 9608 18058 18060
subst 18050 18051 31 18056 18061
= 1 18049
+ 17662 1
= 18064 10335
spec 5157 5 5158
spec 18065 1 18066
subst 18063 19 20 18067 18060
subst 18048 19 31 18062 18068
gen 18069
gen 18070
gen 18071
mp 35 18046 18072
intro 18073
+ 17 13
+ 135 17
= 1 18076
spec 5157 1 5158
spec 9555 5 18078
refl 26
law 18080
subst 18077 26 18075 18079 18081
= 18047 113
refl 20
law 18084
subst 18083 8 13 9856 18085
subst 18048 18075 26 18082 18086
subst 18050 20 26 18087 18067
gen 18088
gen 18089
gen 18090
mp 30 18074 18091
intro 18092
+ 18 193
+ 17 16798
= 18094 18095
imp 21 18096
all 18097
+ 8 0
+ 5 12230
= 18099 18100
ind 21
+ 18 0
= 18103 1
= 18 25
= 1 12201
refl 12230
law 18107
subst 18106 12230 1 12234 18108
refl 8
law 18110
subst 18105 1 12230 18109 18111
add0 8
law 18113
subst 18104 8 18100 18112 18114
mp 18101 18102 18115
+ 17662 6
= 18117 1
s 19
s 18049
= 18120 1
s 20
s 18047
= 18123 1
+ 17 9
+ 112 17736
= 18126 113
= 1 16811
subst 18128 16798 9 17785 16827
refl 18125
law 18130
subst 18127 9 16798 18129 18131
= 1 18126
addS 17 8
law 18134
subst 18133 18125 18122 18135 18131
subst 18124 18125 18095 18132 18136
= 18120 193
refl 18119
law 18139
subst 18138 19 20 1729 18140
subst 18121 18122 18095 18137 18141
addS 18 1
law 18143
subst 18118 18119 18095 18142 18144
intro 18145
gen 18146
mp 18098 18116 18147
gen 18148
gen 18149
mp 24 18093 18150
intro 18151
= 16798 12173
imp 14 18153
all 18154
= 12230 2
ind 14
+ 0 5
= 1 18158
refl 2
law 18160
subst 18159 2 1 17568 18161
subst 17546 1 2 18162 12234
mp 18156 18157 18163
= 17736 1
s 13
= 1 12176
spec 11 1 1729
spec 10 5 18168
subst 18167 12173 18166 18169 12246
= 17736 193
refl 9
law 18172
subst 18171 8 13 1729 18173
subst 18165 18166 12173 18170 18174
subst 16812 9 12173 18175 17785
intro 18176
gen 18177
mp 18155 18164 18178
gen 18179
mp 16 18152 18180
intro 18181
+ 6 193
s 16798
= 18183 18184
imp 10 18185
all 18186
+ 193 0
= 18188 12231
ind 10
+ 6 0
= 18191 1
subst 16752 1 12230 18109 16774
add0 193
law 18194
subst 18192 193 12231 18193 18195
mp 18189 18190 18196
+ 168 6
= 18198 1
s 7
s 12179
= 18201 1
s 9
s 17736
= 18204 193
refl 18203
law 18206
subst 18205 9 16798 18129 18207
= 18201 193
refl 18200
law 18210
subst 18209 7 9 1729 18211
subst 18202 18203 18184 18208 18212
addS 6 1
law 18214
subst 18199 18200 18184 18213 18215
intro 18216
gen 18217
mp 18187 18197 18218
gen 18219
mp 12 18182 18220
intro 18221
+ 0 193
= 18223 193
imp 3 18224
all 18225
+ 0 0
= 18227 0
ind 3
add0 0
law 18230
mp 18228 18229 18231
+ 0 6
= 18233 1
s 2
s 18158
= 18236 193
refl 18235
law 18238
subst 18237 2 1 1729 18239
addS 0 1
law 18241
subst 18234 18235 193 18240 18242
intro 18243
gen 18244
mp 18226 18232 18245
mp 4 18222 18246"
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
    (link Peanis.Theory.pa target part9.rest 8 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((n0 = 0) → False) → (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (n5 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ n4))))) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((n1 = 0) → False) → (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = (Nat.succ n4))))) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ (((n0 = 0) → False) → (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n0) + n6) = (n5 * (Nat.succ (Nat.succ 0)))))))))))) → (n2 = (Nat.succ n4)))))) → ((((n1 = 0) → (n3 = 0)) ∧ (((n1 = 0) → False) → (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * (Nat.succ (Nat.succ 0)))))))))))) → (n3 = (Nat.succ n4)))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
