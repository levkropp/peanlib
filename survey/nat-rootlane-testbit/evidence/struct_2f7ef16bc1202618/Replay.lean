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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n8
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n5
s 72
+ 73 3
v n6
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
= 13 0
= 5 0
imp 104 105
+ 1 3
= 107 32
imp 108 9
all 109
imp 110 9
= 31 39
imp 112 9
all 113
imp 114 9
* 32 13
+ 116 3
= 117 72
imp 118 9
imp 115 119
imp 120 9
imp 121 9
all 122
imp 123 9
imp 111 124
imp 125 9
imp 106 126
imp 127 9
= 2 0
= 3 5
imp 129 130
= 107 2
imp 132 9
all 133
imp 134 9
= 31 2
imp 136 9
all 137
imp 138 9
* 2 3
+ 140 5
= 141 13
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 135 148
imp 149 9
imp 131 150
imp 151 9
= 3 0
imp 152 153
imp 128 154
imp 103 155
all 156
all 157
all 158
all 159
imp 160 153
all 161"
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
+ 69 1
= 1343 112
imp 1344 89
imp 1000 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 308 1353
all 1354
all 1355
= 7 127
imp 1357 89
all 1358
imp 1359 89
+ 934 1
= 1361 127
imp 1362 89
imp 1360 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 499 1368
imp 1369 89
imp 506 1370
imp 1371 89
imp 1347 1372
all 1373
all 1374
all 1375
all 1376
imp 387 1350
imp 1378 89
imp 394 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
all 1384
all 1385
= 1 112
imp 505 1387
+ 882 5
= 1389 127
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1000 1394
imp 1395 89
imp 499 1396
imp 1397 89
imp 1388 1398
imp 1399 89
imp 1347 1400
all 1401
all 1402
all 1403
all 1404
= 1 17
imp 393 1406
+ 70 5
= 1408 112
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 292 1413
imp 1414 89
imp 387 1415
imp 1416 89
imp 1407 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
all 1422
all 1423
= 330 252
imp 1425 89
all 1426
imp 1427 89
* 127 112
+ 1429 17
= 1430 252
imp 1431 89
imp 1428 1432
imp 1433 89
= 7 252
imp 1435 89
all 1436
imp 1437 89
* 127 5
+ 1439 1
= 1440 252
imp 1441 89
imp 1438 1442
imp 1443 89
= 112 5
= 17 1
imp 1446 89
imp 1445 1447
imp 1448 89
imp 1444 1449
imp 1434 1450
all 1451
all 1452
all 1453
all 1454
all 1455
all 1456
= 5 112
imp 505 1458
+ 882 17
= 1460 127
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1201 1465
imp 1466 89
imp 499 1467
imp 1468 89
imp 1459 1469
imp 1470 89
imp 1400 104
imp 1471 1472
all 1473
all 1474
all 1475
all 1476
= 216 0
imp 1478 721
= 304 216
imp 1480 89
all 1481
imp 1482 89
= 7 216
imp 1484 89
all 1485
imp 1486 89
* 216 1
+ 1488 5
= 1489 51
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
imp 1483 1496
imp 1497 89
imp 1479 1498
imp 1499 89
imp 1500 721
all 1501
= 70 5
imp 1503 89
all 1504
imp 1505 89
imp 192 108
imp 1506 1507
all 1508
all 1509
= 563 533
imp 1511 89
all 1512
imp 1513 89
+ 538 127
= 17 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1514 1520
imp 1521 89
imp 1522 89
imp 786 1523
imp 1524 89
imp 1525 89
imp 232 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 797 104
imp 1534 1535
all 1536
all 1537
all 1538
all 1539
imp 399 527
all 1541
all 1542
imp 1543 436
imp 1544 89
imp 1545 89
imp 232 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
+ 400 395
= 169 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 527
all 1560
all 1561
* 252 112
s 1563
+ 1564 1
+ 395 127
s 1566
* 1567 5
s 1568
= 1565 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 1563
= 17 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
imp 1582 89
imp 1562 1583
imp 1584 89
imp 1585 89
imp 232 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1554 1594
all 1595
all 1596
imp 831 1597
all 1598
all 1599
all 1600
= 169 400
imp 1602 89
all 1603
imp 1604 89
imp 1605 527
all 1606
all 1607
* 748 5
s 1609
= 563 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 127
= 17 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
imp 1623 89
imp 1608 1624
imp 1625 89
imp 1626 89
imp 232 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 558 1506
imp 1635 1636
imp 132 1637
all 1638
all 1639
all 1640
all 1641
all 1642
= 304 252
imp 1644 89
all 1645
imp 1646 89
imp 558 108
imp 1635 1648
imp 132 1649
imp 1647 1650
all 1651
all 1652
all 1653
all 1654
all 1655
= 217 252
imp 1657 89
all 1658
imp 1659 89
+ 252 1
= 1661 51
imp 1662 89
all 1663
imp 1664 89
imp 1665 505
= 112 0
imp 1667 505
v n10
* 5 1669
s 1670
+ 1671 1
= 1672 258
imp 1673 89
all 1674
imp 1675 89
+ 263 1670
= 127 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 251 1684
imp 1605 1685
all 1686
all 1687
= 330 1610
imp 1689 89
all 1690
imp 1691 89
+ 1615 112
= 17 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 1700 89
imp 1688 1701
imp 1702 89
imp 1703 89
imp 232 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
= 8 252
imp 1713 89
all 1714
imp 1715 89
+ 531 1
= 1717 691
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1712 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 945 1730
imp 1660 1731
imp 1732 89
imp 1668 1733
imp 1734 89
imp 1735 89
imp 1666 1736
imp 1737 89
= 330 17
imp 1739 89
all 1740
imp 1741 89
= 563 5
imp 1743 89
all 1744
imp 1745 89
imp 1554 1746
imp 1742 1747
imp 1738 1748
imp 945 1749
imp 1660 1750
all 1751
all 1752
all 1753
all 1754
all 1755
imp 562 956
imp 1554 1757
imp 1738 1758
imp 1660 1759
all 1760
all 1761
all 1762
all 1763
all 1764
imp 1660 1749
all 1766
all 1767
all 1768
all 1769
all 1770
imp 1400 1347
imp 1372 1772
imp 499 1773
all 1774
all 1775
all 1776
all 1777
imp 1400 1344
imp 1372 1779
all 1780
all 1781
all 1782
all 1783
all 1345
imp 1785 89
imp 1381 1786
all 1787
all 1788
all 1789
s 133
+ 1791 1
= 1792 135
imp 1793 89
all 1794
imp 1795 89
imp 108 1796
imp 840 1797
all 1798
all 1799
all 1800
all 1801
* 17 6
= 330 1803
imp 1804 89
all 1805
imp 1806 89
imp 1381 1807
imp 387 1808
all 1809
all 1810
all 1811
+ 148 1
= 1813 127
imp 1814 89
all 1815
imp 1816 89
imp 204 1817
imp 1817 204
imp 1819 89
imp 1818 1820
imp 1821 89
imp 1372 1822
imp 499 1823
all 1824
all 1825
all 1826
all 1827
imp 1554 562
imp 956 1829
imp 1738 1830
imp 945 1831
imp 1660 1832
all 1833
all 1834
all 1835
all 1836
all 1837
imp 1306 191
all 1839
imp 473 191
imp 391 1841
all 1842
all 1843
all 1844
all 1832
all 1846
all 1847
all 1848
all 1849
imp 393 89
= 217 51
imp 1852 89
all 1853
imp 1854 89
imp 1855 191
= 217 216
imp 1857 89
all 1858
imp 1859 89
* 5 216
s 1861
+ 1862 1
= 1863 258
imp 1864 89
all 1865
imp 1866 89
+ 263 1861
= 127 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1867 1873
imp 1874 89
imp 251 1875
imp 399 1876
all 1877
all 1878
imp 1879 436
imp 1880 89
imp 1881 89
imp 232 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
= 330 1861
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 451 1895
imp 1896 89
imp 1897 89
imp 1890 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 387 1903
imp 1860 1904
imp 1905 89
imp 394 1906
imp 1907 89
imp 1908 89
imp 1856 1909
imp 1910 89
imp 1605 1876
all 1912
all 1913
= 1717 1610
imp 1915 89
all 1916
imp 1917 89
+ 1615 252
= 17 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 1926 89
imp 1914 1927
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
= 1361 252
imp 1939 89
imp 1360 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 499 1945
imp 1946 89
imp 506 1947
imp 1948 89
= 1 5
imp 1478 1950
= 1489 17
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1487 1956
imp 1957 89
imp 1483 1958
imp 1959 89
imp 1951 1960
imp 1961 89
imp 1962 721
imp 1949 1963
imp 1938 1964
all 1965
all 1966
all 1967
imp 1911 1968
imp 1851 1969
all 1970
all 1971
imp 1911 89
all 1973
imp 1974 89
hyp
spec 1336 216 1976
spec 1975 1 1977
imp 1890 89
all 1979
imp 1980 89
spec 1341 216 1976
spec 1981 1 1982
= 1343 127
imp 1984 89
imp 1000 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 387 1990
imp 1991 89
imp 394 1992
imp 1993 89
imp 1994 89
all 1995
= 1343 252
imp 1997 89
imp 1000 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 387 2003
imp 2004 89
imp 394 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
spec 1385 17 1976
spec 2010 1 2011
imp 1962 89
all 2013
spec 1423 1 1976
spec 1422 216 2015
= 0 51
= 304 51
imp 2018 89
all 2019
imp 2020 89
= 0 1
imp 2022 89
imp 308 2023
spec 189 0 1976
spec 2024 51 2025
spec 483 0 1976
mp 2021 2026 2027
= 169 511
imp 2029 89
all 2030
imp 2031 89
imp 2032 1876
all 2033
all 2034
+ 748 1
s 309
* 2037 5
s 2038
= 2036 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 395
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
imp 2052 89
imp 2035 2053
imp 2054 89
imp 2055 89
imp 232 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
+ 1429 1
= 2065 395
imp 2066 89
imp 1438 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 945 2072
imp 2073 89
imp 1668 2074
imp 2075 89
imp 1478 1406
= 1489 112
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 1487 2082
imp 2083 89
imp 1483 2084
imp 2085 89
imp 2077 2086
imp 2087 89
imp 2088 721
imp 2076 2089
imp 2064 2090
= 169 1669
imp 2092 89
all 2093
imp 2094 89
imp 2095 1876
all 2096
all 2097
+ 2037 1
s 400
* 2100 5
s 2101
= 2099 2102
imp 2103 89
all 2104
imp 2105 89
* 1 2102
+ 2107 309
= 17 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2106 2113
imp 2114 89
imp 2115 89
imp 2098 2116
imp 2117 89
imp 2118 89
imp 232 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
= 127 0
imp 2128 393
= 7 395
imp 2130 89
all 2131
imp 2132 89
* 252 17
+ 2134 1
= 2135 309
imp 2136 89
imp 2133 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 1647 2142
imp 2143 89
imp 2129 2144
imp 2145 89
imp 2146 1963
imp 2127 2147
all 2148
v n11
= 169 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 1876
all 2155
all 2156
s 511
* 2158 5
s 2159
= 1717 2160
imp 2161 89
all 2162
imp 2163 89
* 1 2160
+ 2165 252
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2164 2171
imp 2172 89
imp 2173 89
imp 2157 2174
imp 2175 89
imp 2176 89
imp 232 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
= 1361 400
imp 2186 89
imp 1360 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 499 2192
imp 2193 89
imp 506 2194
imp 2195 89
imp 2196 1963
imp 2185 2197
all 2198
all 2199
imp 1855 1667
imp 2128 1667
= 330 2039
imp 2203 89
all 2204
imp 2205 89
+ 2044 112
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 2035 2215
imp 2216 89
imp 2217 89
imp 232 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
= 8 395
imp 2227 89
all 2228
imp 2229 89
= 2036 1861
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2230 2235
imp 2236 89
imp 2237 89
imp 2226 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 1647 2243
imp 1860 2244
imp 2245 89
imp 2202 2246
imp 2247 89
imp 2248 89
imp 2201 2249
imp 2250 89
imp 2128 89
= 252 0
imp 2253 89
imp 2253 191
= 304 395
imp 2256 89
all 2257
imp 2258 89
= 8 309
imp 2260 89
all 2261
imp 2262 89
= 2099 1861
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2263 2268
imp 2269 89
imp 2270 89
imp 1890 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2259 2276
imp 1860 2277
imp 2278 89
imp 2255 2279
imp 2280 89
imp 2281 89
imp 1856 2282
imp 2283 89
= 1361 511
imp 2285 89
imp 1360 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 499 2291
imp 2292 89
imp 506 2293
imp 2294 89
imp 2295 1963
imp 1938 2296
all 2297
all 2298
all 2299
imp 2284 2300
imp 2254 2301
spec 1971 127 1976
spec 2302 112 2303
mp 2252 2304 1976
mp 2251 2305 1976
spec 2200 17 2306
spec 2149 5 2307
spec 2091 1 2308
mp 1938 2309 1976
mp 1949 2310 1976
mp 1962 2311 1976
imp 2088 191
imp 2076 2313
imp 2064 2314
imp 1962 191
imp 2146 2316
imp 2127 2317
all 2318
imp 2196 2316
imp 2185 2320
all 2321
all 2322
imp 2295 2316
imp 1938 2324
all 2325
all 2326
all 2327
spec 2328 112 1976
spec 2323 17 2329
spec 2319 5 2330
spec 2315 1 2331
mp 1938 2332 1976
mp 1949 2333 1976
mp 1962 2334 1976
refl 1
law 2336
subst 1950 1 0 2335 2337
subst 2022 1 51 2312 2338
mp 2017 2028 2339
mp 89 1976 2340
intro 2341
gen 2342
mp 2014 2016 2343
intro 2344
dne 2345
mp 89 1976 2346
intro 2347
gen 2348
mp 1996 2012 2349
intro 2350
dne 2351
mp 89 1976 2352
intro 2353
gen 2354
mp 1980 1983 2355
intro 2356
dne 2357
mp 89 1976 2358
intro 2359
gen 2360
mp 1974 1978 2361
intro 2362
dne 2363
intro 2364
dne 2365
intro 2366
gen 2367
intro 2368
spec 1501 1 1976
imp 1478 104
= 169 216
imp 2372 89
all 2373
imp 2374 89
+ 1488 17
= 2376 5
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2375 2381
imp 2382 89
imp 1483 2383
imp 2384 89
imp 2371 2385
imp 2386 89
imp 451 1446
imp 121 2388
spec 214 5 1976
spec 2389 51 2390
imp 303 89
imp 1253 89
imp 2393 1296
spec 490 51 1976
spec 2394 5 2395
= 1717 252
imp 2397 89
all 2398
imp 2399 89
spec 181 127 1976
* 112 216
+ 2402 1
= 2403 252
imp 2404 89
all 2405
imp 2406 89
= 1717 2402
imp 2408 89
all 2409
imp 2410 89
* 127 216
= 2036 2412
imp 2413 89
all 2414
imp 2415 89
+ 2412 1
= 2417 5
imp 2418 89
all 2419
imp 2420 89
= 2036 5
imp 2422 89
all 2423
imp 2424 89
imp 2421 2425
imp 2416 2426
= 2099 17
imp 2428 89
all 2429
imp 2430 89
= 2099 5
imp 2432 89
all 2433
imp 2434 89
imp 108 2435
imp 2431 2436
all 2437
* 17 216
spec 125 420 1976
spec 2438 2439 2440
spec 2427 127 2441
* 216 17
* 216 112
= 2444 1
+ 17 17
= 1 2402
= 2402 1
+ 51 51
* 17 2449
* 112 2449
= 2451 1
* 17 51
+ 2453 2453
* 112 51
+ 2455 2455
= 2456 1
+ 17 2453
+ 112 2455
= 2459 113
spec 53 17 1976
refl 2458
law 2462
subst 2460 2453 17 2461 2463
+ 1 2455
= 2456 2465
refl 2454
law 2467
subst 2466 2453 17 2461 2468
subst 2457 2458 2446 2464 2469
* 112 304
+ 2455 882
= 2471 2472
* 127 8
* 127 1
+ 1439 2475
= 2474 2476
all 2477
spec 74 17 1976
spec 2478 51 2479
spec 2473 51 2480
subst 2452 2454 2446 2470 2481
= 2402 882
= 1 2449
= 2449 1
+ 51 0
s 2486
= 2487 193
add0 51
law 2489
refl 2487
law 2491
subst 2488 2486 51 2490 2492
addS 51 0
law 2494
subst 2485 2487 216 2493 2495
refl 2449
law 2497
subst 2484 2449 216 2496 2498
refl 2439
law 2500
subst 2483 216 2449 2499 2501
subst 2448 2450 2446 2482 2502
subst 2447 2439 2446 2503 2501
* 2449 17
* 2449 112
= 2506 1
* 51 17
+ 2508 2508
* 51 112
+ 2510 2510
= 2511 1
+ 17 2508
+ 112 2510
= 2514 113
spec 56 17 1976
refl 2513
law 2517
subst 2515 2508 17 2516 2518
+ 1 2510
= 2511 2520
refl 2509
law 2522
subst 2521 2508 17 2516 2523
subst 2512 2513 2446 2519 2524
* 2449 1
+ 55 55
= 2526 2527
+ 51 5
* 2529 1
+ 55 59
= 2530 2531
all 2532
spec 80 51 1976
spec 2533 51 2534
spec 2528 17 2535
subst 2507 2509 2446 2525 2536
= 2444 798
refl 2443
law 2539
subst 2538 216 2449 2499 2540
subst 2445 2505 2446 2537 2541
subst 2445 2446 2439 2504 2542
= 1 2444
subst 2544 2443 2446 2542 2540
subst 2448 2446 2443 2545 2503
= 169 2100
imp 2547 89
all 2548
imp 2549 89
imp 2550 1876
all 2551
all 2552
* 252 216
s 2554
+ 2555 1
s 748
* 2557 5
s 2558
= 2556 2559
imp 2560 89
all 2561
imp 2562 89
* 1 2559
+ 2564 2554
= 17 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2563 2570
imp 2571 89
imp 2572 89
imp 2553 2573
imp 2574 89
imp 2575 89
imp 232 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
= 563 420
imp 2585 89
all 2586
imp 2587 89
imp 1855 2128
imp 2253 2128
= 330 2102
imp 2591 89
all 2592
imp 2593 89
+ 2107 112
= 17 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2594 2600
imp 2601 89
imp 2602 89
imp 2098 2603
imp 2604 89
imp 2605 89
imp 232 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 2271
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2259 2619
imp 1860 2620
imp 2621 89
imp 2590 2622
imp 2623 89
imp 2624 89
imp 2589 2625
imp 2626 89
= 1717 531
imp 2628 89
all 2629
imp 2630 89
= 169 2158
imp 2632 89
all 2633
imp 2634 89
imp 2635 1876
all 2636
all 2637
s 2037
* 2639 5
s 2640
= 330 2641
imp 2642 89
all 2643
imp 2644 89
* 1 2641
+ 2646 112
= 17 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2645 2652
imp 2653 89
imp 2654 89
imp 2638 2655
imp 2656 89
imp 2657 89
imp 232 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 2425
imp 2631 2667
imp 2627 2668
imp 1860 2669
imp 1855 2253
= 395 0
imp 2672 2253
= 304 309
imp 2674 89
all 2675
imp 2676 89
= 330 2160
imp 2678 89
all 2679
imp 2680 89
+ 2165 112
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2681 2687
imp 2688 89
imp 2689 89
imp 2157 2690
imp 2691 89
imp 2692 89
imp 232 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
= 8 400
imp 2702 89
all 2703
imp 2704 89
+ 2100 1
= 2706 1861
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 2713 89
imp 2701 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2677 2719
imp 1860 2720
imp 2721 89
imp 2673 2722
imp 2723 89
imp 2724 89
imp 2671 2725
imp 2726 89
= 2036 17
imp 2728 89
all 2729
imp 2730 89
imp 1890 2435
imp 2731 2732
imp 2727 2733
imp 1860 2734
all 2735
imp 1855 505
= 309 0
imp 2738 505
= 304 400
imp 2740 89
all 2741
imp 2742 89
imp 1914 1701
imp 2744 89
imp 2745 89
imp 232 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 8 511
imp 2755 89
all 2756
imp 2757 89
+ 2158 1
= 2759 1861
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 2754 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2743 2772
imp 1860 2773
imp 2774 89
imp 2739 2775
imp 2776 89
imp 2777 89
imp 2737 2778
imp 2779 89
= 2706 5
imp 2781 89
all 2782
imp 2783 89
imp 1890 2784
imp 1742 2785
imp 2780 2786
imp 1860 2787
all 2788
all 2789
= 1717 1861
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 1716 2795
imp 2796 89
imp 2797 89
imp 2754 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 945 2803
imp 1860 2804
imp 2805 89
imp 1668 2806
imp 2807 89
imp 2808 89
imp 2737 2809
imp 2810 89
imp 1890 1746
imp 1742 2812
imp 2811 2813
imp 1860 2814
all 2815
all 2816
all 2817
spec 1770 216 1976
spec 2818 127 2819
spec 2790 112 2820
spec 2736 329 2821
spec 2670 2439 2822
spec 92 216 1976
mp 1860 2823 2824
mp 2251 2825 1976
spec 92 329 1976
mp 2588 2826 2827
s 2402
+ 2829 1
= 2830 2641
imp 2831 89
all 2832
imp 2833 89
+ 2646 2402
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
imp 2842 89
imp 2638 2843
imp 2844 89
imp 2845 89
imp 232 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2226 2854
imp 752 1876
all 2856
all 2857
= 2830 758
imp 2859 89
all 2860
imp 2861 89
+ 763 2402
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
imp 2870 89
imp 2858 2871
imp 2872 89
imp 2873 89
imp 232 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 1890 2882
all 2883
spec 1248 216 1976
spec 2884 112 2885
spec 2855 17 2886
mp 1938 2887 1976
mp 2584 2828 2888
subst 2425 2439 2443 2546 2889
subst 2425 2443 2439 2543 2890
mp 2411 2442 2891
imp 303 2407
imp 2407 303
imp 2894 89
imp 2893 2895
= 1440 395
imp 2897 89
all 2898
imp 2899 89
imp 451 2900
imp 2900 451
imp 2902 89
imp 2901 2903
imp 2904 89
imp 2076 2905
imp 945 2906
* 252 5
+ 2908 1
= 2909 309
imp 2910 89
all 2911
imp 2912 89
imp 204 2913
imp 2913 204
imp 2915 89
imp 2914 2916
imp 2917 89
imp 2146 2918
imp 1647 2919
all 2920
= 1813 400
imp 2922 89
all 2923
imp 2924 89
imp 204 2925
imp 2925 204
imp 2927 89
imp 2926 2928
imp 2929 89
imp 2196 2930
imp 499 2931
all 2932
all 2933
spec 1827 127 1976
spec 2934 17 2935
spec 2921 5 2936
spec 2907 216 2937
imp 2226 308
imp 1890 308
all 2940
spec 835 216 1976
spec 483 51 1976
mp 1483 2942 2943
spec 2941 112 2944
spec 2939 17 2945
mp 1938 2946 1976
mp 499 2938 2947
mp 1949 2948 1976
mp 2893 1976 1976
intro 2950
intro 2951
mp 2896 2949 2952
intro 2953
dne 2954
mp 303 2955 1976
mp 2407 2892 2956
mp 2400 2401 2957
intro 2958
mp 2392 2396 2959
mp 296 2391 2960
+ 2455 1
= 2962 252
imp 2963 89
all 2964
imp 2965 89
imp 387 2966
imp 2966 387
imp 2968 89
imp 2967 2969
spec 2907 51 2937
mp 499 2971 2947
mp 1949 2972 1976
mp 2968 1976 1976
intro 2974
intro 2975
mp 2970 2973 2976
intro 2977
dne 2978
= 113 252
imp 2980 89
all 2981
imp 2982 89
= 2962 112
imp 2984 89
all 2985
imp 2986 89
* 127 51
+ 2988 1
= 2989 127
imp 2990 89
all 2991
imp 2992 89
= 2989 5
imp 2994 89
all 2995
imp 2996 89
imp 1117 2997
imp 2993 2998
* 252 51
+ 3000 1
= 3001 17
imp 3002 89
all 3003
imp 3004 89
= 3001 5
imp 3006 89
all 3007
imp 3008 89
imp 108 3009
imp 3005 3010
all 3011
spec 125 2453 1976
spec 3012 17 3013
spec 2999 127 3014
= 2453 17
= 2455 1
imp 3017 2997
spec 110 2453 1976
spec 3018 17 3019
mp 3016 3020 2461
mp 2987 3015 3021
= 1661 252
imp 3023 89
all 3024
imp 3025 89
= 128 395
imp 3027 89
all 3028
imp 3029 89
+ 395 1
= 3031 5
imp 3032 89
all 3033
imp 3034 89
imp 3035 1117
imp 3030 3036
= 1661 17
imp 3038 89
all 3039
imp 3040 89
= 1661 5
imp 3042 89
all 3043
imp 3044 89
imp 108 3045
imp 3041 3046
all 3047
spec 125 17 1976
spec 3048 127 3049
spec 3037 127 3050
= 128 127
imp 3052 89
all 3053
imp 3054 89
imp 2226 2230
imp 3026 3056
imp 2627 3057
imp 2259 3058
= 25 395
imp 3060 89
all 3061
imp 3062 89
imp 1890 2263
imp 3063 3064
imp 2727 3065
imp 2677 3066
all 3067
imp 1890 2705
imp 956 3069
imp 2780 3070
imp 2743 3071
all 3072
all 3073
imp 1890 562
imp 956 3075
imp 2811 3076
imp 945 3077
all 3078
all 3079
all 3080
spec 1849 216 1976
spec 3081 127 3082
spec 3074 112 3083
spec 3068 112 3084
spec 3059 17 3085
= 0 127
imp 3087 89
= 2 252
imp 3089 89
all 3090
imp 3091 89
imp 2023 308
imp 97 3093
spec 210 0 1976
spec 3094 127 3095
spec 97 127 1976
mp 3092 3096 3097
refl 0
law 3099
subst 191 0 127 1976 3100
mp 2128 1976 3101
intro 3102
mp 3088 3098 3103
mp 1647 3086 3104
mp 2251 3105 1976
spec 92 112 1976
mp 3055 3106 3107
mp 1938 3108 1976
mp 2983 3051 3109
= 127 127
= 252 1
imp 3112 3035
spec 110 127 1976
spec 3113 127 3114
refl 127
law 3116
mp 3111 3115 3117
mp 3026 3110 3118
mp 2983 3022 3119
mp 2966 2979 3120
mp 387 2961 3121
subst 2387 5 51 3122 1976
mp 1500 2370 3123
intro 3124
intro 3125
intro 3126
gen 3127
gen 3128
gen 3129
intro 3130
intro 3131
gen 3132
gen 3133
mp 1972 2369 3134
intro 3135
imp 1665 89
= 217 395
imp 3138 89
all 3139
imp 3140 89
= 3031 51
imp 3142 89
all 3143
imp 3144 89
imp 3145 1667
* 5 2150
s 3147
+ 3148 1
= 3149 258
imp 3150 89
all 3151
imp 3152 89
+ 263 3147
= 127 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3153 3159
imp 3160 89
imp 251 3161
imp 2032 3162
all 3163
all 3164
imp 3165 2215
imp 3166 89
imp 3167 89
imp 232 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
= 2036 310
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 2230 3181
imp 3182 89
imp 3183 89
imp 3176 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 1647 3189
imp 3141 3190
imp 3191 89
imp 2202 3192
imp 3193 89
imp 3194 89
imp 3146 3195
imp 3196 89
= 113 127
imp 3198 89
all 3199
imp 3200 89
imp 510 1685
all 3202
all 3203
imp 3204 547
imp 3205 89
imp 3206 89
imp 232 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 1716
imp 3201 3216
imp 3197 3217
imp 1647 3218
imp 3141 3219
= 217 309
imp 3221 89
all 3222
imp 3223 89
+ 309 1
= 3225 51
imp 3226 89
all 3227
imp 3228 89
imp 3229 2128
v n12
* 5 3231
s 3232
+ 3233 1
= 3234 258
imp 3235 89
all 3236
imp 3237 89
+ 263 3232
= 127 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3238 3244
imp 3245 89
imp 251 3246
imp 2095 3247
all 3248
all 3249
imp 3250 2603
imp 3251 89
imp 3252 89
imp 232 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
= 2099 401
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 2263 3266
imp 3267 89
imp 3268 89
imp 3261 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 2259 3274
imp 3224 3275
imp 3276 89
imp 2590 3277
imp 3278 89
imp 3279 89
imp 3230 3280
imp 3281 89
= 25 252
imp 3283 89
all 3284
imp 3285 89
imp 399 3162
all 3287
all 3288
imp 3289 436
imp 3290 89
imp 3291 89
imp 232 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 2230
imp 3286 3301
imp 3282 3302
imp 2259 3303
imp 3224 3304
all 3305
= 217 400
imp 3307 89
all 3308
imp 3309 89
+ 400 1
= 3311 51
imp 3312 89
all 3313
imp 3314 89
imp 3315 505
imp 2672 505
v n13
* 5 3318
s 3319
+ 3320 1
= 3321 258
imp 3322 89
all 3323
imp 3324 89
+ 263 3319
= 127 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
imp 251 3333
imp 1605 3334
all 3335
all 3336
imp 3337 1701
imp 3338 89
imp 3339 89
imp 232 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
= 2706 512
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 2705 3353
imp 3354 89
imp 3355 89
imp 3348 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 2677 3361
imp 3310 3362
imp 3363 89
imp 3317 3364
imp 3365 89
imp 3366 89
imp 3316 3367
imp 3368 89
imp 399 3247
all 3370
all 3371
imp 3372 436
imp 3373 89
imp 3374 89
imp 232 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 2263
imp 956 3384
imp 3369 3385
imp 2677 3386
imp 3310 3387
all 3388
all 3389
= 217 511
imp 3391 89
all 3392
imp 3393 89
+ 511 1
= 3395 51
imp 3396 89
all 3397
imp 3398 89
imp 3399 505
v n14
* 5 3401
s 3402
+ 3403 1
= 3404 258
imp 3405 89
all 3406
imp 3407 89
+ 263 3402
= 127 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
imp 251 3416
imp 1605 3417
all 3418
all 3419
imp 3420 1701
imp 3421 89
imp 3422 89
imp 232 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
= 1717 1670
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 1716 3436
imp 3437 89
imp 3438 89
imp 3431 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 945 3444
imp 3394 3445
imp 3446 89
imp 1668 3447
imp 3448 89
imp 3449 89
imp 3400 3450
imp 3451 89
imp 399 3334
all 3453
all 3454
imp 3455 436
imp 3456 89
imp 3457 89
imp 232 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 562
imp 956 3467
imp 3452 3468
imp 945 3469
imp 3394 3470
all 3471
all 3472
all 3473
spec 1837 127 1976
spec 3474 112 3475
spec 3390 17 3476
spec 3306 5 3477
spec 3220 1 3478
imp 3035 89
imp 3480 2133
spec 486 127 1976
spec 3481 51 3482
mp 3137 3483 1976
mp 1660 3479 3484
mp 945 3485 1976
mp 1738 3486 1976
mp 956 3487 1976
mp 1554 3488 1976
mp 562 1976 3489
intro 3490
imp 236 527
all 3492
all 3493
imp 3494 343
imp 3495 89
imp 3496 89
imp 232 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 236 1685
all 3506
all 3507
imp 3508 343
imp 3509 89
imp 3510 89
imp 232 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 721
spec 723 127 1976
spec 3520 1 3521
imp 1069 1685
all 3523
all 3524
* 329 5
s 3526
= 563 3527
imp 3528 89
all 3529
imp 3530 89
* 1 3527
+ 3532 127
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3531 3538
imp 3539 89
imp 3540 89
imp 3525 3541
imp 3542 89
imp 3543 89
imp 232 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
= 25 0
imp 3553 89
all 3554
imp 3555 89
spec 1839 5 1976
imp 3145 191
imp 2128 191
imp 3300 3184
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 1647 3564
imp 3141 3565
imp 3566 89
imp 3559 3567
imp 3568 89
imp 3569 89
imp 3558 3570
imp 3571 89
imp 3572 191
imp 3145 3573
imp 3229 191
= 330 401
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 451 3580
imp 3581 89
imp 3582 89
imp 3383 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 387 3588
imp 3224 3589
imp 3590 89
imp 394 3591
imp 3592 89
imp 3593 89
imp 3575 3594
imp 3595 89
imp 3596 191
imp 3229 3597
all 3598
spec 1844 127 1976
spec 3599 112 3600
spec 3574 17 3601
mp 1665 3602 1976
mp 1738 3603 1976
subst 121 17 0 3604 1976
mp 3556 3557 3605
subst 3552 5 0 3606 1976
mp 3505 3522 3607
subst 1950 1 51 3608 2337
subst 1716 51 1 3609 1976
mp 562 1976 3610
intro 3611
mp 3137 3491 3612
intro 3613
dne 3614
intro 3615
intro 3616
intro 3617
intro 3618
gen 3619
gen 3620
gen 3621
gen 3622
gen 3623
mp 1850 3136 3624
intro 3625
mp 392 1976 1976
intro 3627
intro 3628
mp 472 1976 3629
intro 3630
dne 3631
mp 391 3632 1976
intro 3633
intro 3634
gen 3635
gen 3636
gen 3637
mp 1845 3626 3638
intro 3639
spec 214 1 1976
spec 213 0 3641
mp 1306 3642 1976
spec 97 1 1976
mp 97 3643 3644
intro 3645
gen 3646
mp 1840 3640 3647
intro 3648
imp 3572 3564
imp 1647 3650
imp 3141 3651
imp 3596 3588
imp 387 3653
imp 3224 3654
all 3655
spec 478 127 1976
spec 3656 112 3657
spec 3652 17 3658
mp 1660 3659 1976
mp 945 3660 1976
mp 1738 3661 1976
= 128 17
imp 3663 89
all 3664
imp 3665 89
imp 108 1117
imp 3666 3667
all 3668
spec 125 5 1976
spec 3669 1 3670
spec 123 127 3671
imp 3204 1523
imp 3673 89
imp 3674 89
imp 232 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
= 128 252
imp 3684 89
all 3685
imp 3686 89
imp 1605 3162
all 3688
all 3689
imp 3690 1927
imp 3691 89
imp 3692 89
imp 232 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3176 121
imp 3701 3702
imp 3687 3703
imp 2677 3704
= 1661 395
imp 3706 89
all 3707
imp 3708 89
imp 2032 3247
all 3710
all 3711
= 563 2039
imp 3713 89
all 3714
imp 3715 89
+ 2044 127
= 17 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3716 3722
imp 3723 89
imp 3724 89
imp 3712 3725
imp 3726 89
imp 3727 89
imp 232 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3261 108
imp 3736 3737
imp 3709 3738
imp 2743 3739
all 3740
= 304 511
imp 3742 89
all 3743
imp 3744 89
= 3031 112
imp 3746 89
all 3747
imp 3748 89
imp 2095 3334
all 3750
all 3751
= 563 2102
imp 3753 89
all 3754
imp 3755 89
+ 2107 127
= 17 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3756 3762
imp 3763 89
imp 3764 89
imp 3752 3765
imp 3766 89
imp 3767 89
imp 232 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 510 3334
all 3777
all 3778
imp 3779 547
imp 3780 89
imp 3781 89
imp 232 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 108
imp 3776 3791
imp 3749 3792
imp 3745 3793
all 3794
all 3795
= 304 1669
imp 3797 89
all 3798
imp 3799 89
imp 3420 1624
imp 3801 89
imp 3802 89
imp 232 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 510 3417
all 3812
all 3813
imp 3814 547
imp 3815 89
imp 3816 89
imp 232 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 108
imp 3811 3826
imp 132 3827
imp 3800 3828
all 3829
all 3830
all 3831
spec 1655 252 1976
spec 3832 17 3833
spec 3796 112 3834
spec 3741 5 3835
spec 3705 1 3836
imp 1253 308
imp 1483 3838
imp 108 308
imp 387 3840
all 3841
spec 125 51 1976
spec 3842 216 3843
spec 3839 252 3844
spec 102 51 1976
mp 1483 3845 3846
mp 3141 3847 1976
mp 2259 3837 3848
mp 3201 3849 1976
mp 3683 3850 1976
mp 1712 3851 1976
mp 108 3672 3852
mp 1716 3853 1976
intro 3854
mp 1721 1976 1976
intro 3856
intro 3857
mp 1723 1976 3858
intro 3859
dne 3860
mp 1721 3855 3861
intro 3862
mp 1716 1976 1976
intro 3864
intro 3865
mp 1723 1976 3866
intro 3867
dne 3868
mp 1716 3863 3869
intro 3870
mp 1724 1976 1976
intro 3872
intro 3873
mp 1726 1976 3874
intro 3875
dne 3876
mp 1724 3871 3877
intro 3878
mp 1712 1976 1976
intro 3880
intro 3881
mp 1726 1976 3882
intro 3883
dne 3884
mp 1712 3879 3885
intro 3886
mp 1727 3887 1976
mp 3286 1976 3888
intro 3889
gen 3890
mp 1729 3662 3891
intro 3892
dne 3893
intro 3894
intro 3895
intro 3896
intro 3897
intro 3898
gen 3899
gen 3900
gen 3901
gen 3902
gen 3903
mp 1838 3649 3904
intro 3905
all 1363
imp 3907 89
= 1813 934
imp 3909 89
all 3910
imp 3911 89
= 147 1429
imp 3913 89
all 3914
imp 3915 89
= 2065 5
imp 3917 89
all 3918
imp 3919 89
= 147 5
imp 3921 89
all 3922
imp 3923 89
imp 3920 3924
imp 3916 3925
+ 1563 1
= 3927 17
imp 3928 89
all 3929
imp 3930 89
= 3927 5
imp 3932 89
all 3933
imp 3934 89
imp 108 3935
imp 3931 3936
all 3937
spec 125 70 1976
spec 3938 69 3939
spec 3926 112 3940
= 113 112
imp 3942 89
all 3943
imp 3944 89
= 147 1439
imp 3946 89
all 3947
imp 3948 89
imp 108 3949
imp 3055 3950
= 2135 2908
imp 3952 89
all 3953
imp 3954 89
imp 108 3955
imp 3026 3956
all 3957
* 395 17
+ 3959 1
= 3960 148
imp 3961 89
all 3962
imp 3963 89
imp 108 3964
imp 3749 3965
all 3966
all 3967
spec 157 17 1976
spec 3968 17 3969
spec 3958 1 3970
spec 3951 5 3971
spec 92 17 1976
mp 3945 3972 3973
mp 204 3974 1976
mp 3912 3941 3975
imp 1667 191
imp 1444 89
all 3978
imp 3979 89
imp 945 3980
imp 3981 89
imp 3977 3982
imp 3983 89
all 1442
imp 3985 89
imp 3984 3986
= 1343 395
imp 3988 89
imp 1000 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 387 3994
imp 3995 89
imp 394 3996
imp 3997 89
all 3989
imp 3999 89
imp 3998 4000
all 4001
spec 1789 112 1976
spec 4002 17 4003
spec 3987 5 4004
mp 1372 4005 1976
mp 3908 3976 4006
intro 4007
mp 1818 1976 4008
= 563 127
imp 4010 89
all 4011
imp 4012 89
spec 181 112 1976
= 563 148
imp 4015 89
all 4016
imp 4017 89
= 1717 146
imp 4019 89
all 4020
imp 4021 89
= 1717 5
imp 4023 89
all 4024
imp 4025 89
imp 3924 4026
imp 4022 4027
imp 108 2425
imp 2731 4029
all 4030
spec 125 329 1976
spec 4031 70 4032
spec 4028 112 4033
* 112 168
+ 4035 1
= 4036 148
imp 4037 89
all 4038
imp 4039 89
= 563 4035
imp 4041 89
all 4042
imp 4043 89
* 127 329
= 1717 4045
imp 4046 89
all 4047
imp 4048 89
+ 4045 1
= 4050 5
imp 4051 89
all 4052
imp 4053 89
imp 4054 4026
imp 4049 4055
spec 4031 1803 4032
spec 4056 70 4057
* 127 6
= 1717 4059
imp 4060 89
all 4061
imp 4062 89
imp 3984 4063
imp 945 4064
= 2036 1803
imp 4066 89
all 4067
imp 4068 89
imp 3998 4069
imp 387 4070
all 4071
spec 1811 112 1976
spec 4072 17 4073
spec 4065 5 4074
mp 499 4075 1976
mp 1372 4076 1976
mp 4044 4058 4077
= 330 5
imp 4079 89
all 4080
imp 4081 89
= 4050 1439
imp 4083 89
all 4084
imp 4085 89
imp 4082 4086
imp 3055 4087
spec 3958 6 3970
spec 4088 1 4089
mp 3945 4090 3973
imp 204 89
spec 486 1 1976
spec 485 5 4093
mp 4092 4094 1976
mp 186 4091 4095
mp 4040 4078 4096
mp 4018 4034 4097
mp 1817 4098 1976
mp 4013 4014 4099
intro 4100
dne 4101
intro 4102
mp 1819 4009 4103
intro 4104
intro 4105
intro 4106
gen 4107
gen 4108
gen 4109
gen 4110
mp 1828 3906 4111
intro 4112
mp 1378 1976 1976
intro 4114
intro 4115
mp 1380 1976 4116
intro 4117
dne 4118
mp 387 4119 1976
+ 5 934
s 4121
+ 4122 1
= 4123 4035
imp 4124 89
all 4125
imp 4126 89
= 563 4122
imp 4128 89
all 4129
imp 4130 89
+ 17 1429
s 4132
= 1717 4133
imp 4134 89
all 4135
imp 4136 89
+ 4133 1
= 4138 5
imp 4139 89
all 4140
imp 4141 89
imp 4142 4026
imp 4137 4143
+ 1 69
s 4145
spec 4031 4146 4032
spec 4144 1803 4147
= 329 4146
= 420 1
imp 4150 4026
spec 110 329 1976
spec 4151 4146 4152
= 420 193
= 127 1
= 1020 1
+ 1 1307
= 1 4121
= 4121 8
= 882 798
spec 66 17 1976
spec 4160 5 4161
refl 4145
law 4163
subst 4159 69 1307 4162 4164
subst 4158 4145 4157 4165 4164
+ 1307 1
* 17 112
+ 4168 1
+ 1 4168
= 4169 4170
spec 15 1307 1976
spec 4171 1 4172
= 1020 13
refl 1343
law 4175
subst 4174 69 1307 4162 4176
subst 4156 4167 4157 4173 4177
subst 4156 4157 4145 4166 4178
= 1 1020
subst 4180 1343 112 1976 4176
subst 4155 1343 4145 4179 4181
refl 329
law 4183
subst 4154 112 4145 4182 4184
mp 4149 4153 4185
mp 4131 4148 4186
+ 112 934
+ 4188 1
= 4189 4035
imp 4190 89
all 4191
imp 4192 89
= 4123 4188
imp 4194 89
all 4195
imp 4196 89
+ 127 1429
= 4138 4198
imp 4199 89
all 4200
imp 4201 89
+ 4198 1
= 4203 5
imp 4204 89
all 4205
imp 4206 89
imp 4207 4142
imp 4202 4208
* 252 127
+ 112 4210
s 4211
+ 4212 1
= 4213 17
imp 4214 89
all 4215
imp 4216 89
= 4213 5
imp 4218 89
all 4219
imp 4220 89
imp 108 4221
imp 4217 4222
all 4223
+ 17 69
spec 125 4146 1976
spec 4224 4225 4226
spec 4209 1803 4227
= 1361 934
imp 4229 89
all 4230
imp 4231 89
= 169 127
imp 4233 89
all 4234
imp 4235 89
+ 127 5
= 4138 4237
imp 4238 89
all 4239
imp 4240 89
imp 3920 4241
imp 4236 4242
+ 112 17
s 4244
+ 4245 1
= 4246 1037
imp 4247 89
all 4248
imp 4249 89
imp 108 4250
imp 1428 4251
all 4252
spec 1801 1 1976
spec 1800 17 4254
spec 4253 69 4255
spec 4243 69 4256
mp 1000 4257 1976
spec 92 69 1976
mp 4232 4258 4259
mp 4197 4228 4260
= 4225 1803
= 4188 1
imp 4263 4207
spec 110 4225 1976
spec 4264 1803 4265
+ 1307 17
= 1 4035
= 4035 1
* 17 2529
+ 51 17
* 112 4271
= 4272 1
+ 17 1307
+ 1 112
= 113 4275
spec 15 17 1976
spec 4276 1307 4277
+ 2453 69
+ 2455 934
= 4280 1
= 4188 113
refl 4225
law 4283
subst 4282 69 1307 4162 4284
+ 1 934
= 4280 4286
refl 4279
law 4288
subst 4287 2453 17 2461 4289
subst 4281 4225 4274 4285 4290
spec 2473 5 2480
subst 4273 4279 4274 4291 4292
subst 4273 4274 4267 4278 4293
= 4035 882
= 168 1
+ 5 51
= 25 42
spec 15 5 1976
spec 4298 51 4299
+ 17 51
= 1 4301
= 4301 1
+ 5 0
s 4304
+ 17 0
s 4306
= 4307 193
add0 5
law 4309
refl 4305
law 4311
subst 4308 4304 5 4310 4312
addS 5 0
law 4314
subst 4303 4305 6 4313 4315
refl 4297
law 4317
subst 4302 4297 6 4316 4318
subst 4296 4297 2529 4300 4319
refl 1803
law 4321
subst 4295 6 2529 4320 4322
subst 4269 4270 4267 4294 4323
subst 4268 1803 4267 4324 4322
subst 4263 4274 4267 4278 4285
subst 4263 4267 1803 4325 4326
mp 4262 4266 4327
mp 4193 4261 4328
mp 4127 4187 4329
intro 4330
mp 1344 1976 1976
intro 4332
intro 4333
mp 1346 1976 4334
intro 4335
dne 4336
mp 1344 4331 4337
intro 4338
mp 1000 1976 1976
intro 4340
intro 4341
mp 1346 1976 4342
intro 4343
dne 4344
mp 1000 4339 4345
intro 4346
mp 1347 4347 1976
mp 4044 1976 4348
intro 4349
gen 4350
mp 1349 4120 4351
intro 4352
dne 4353
intro 4354
intro 4355
gen 4356
gen 4357
gen 4358
mp 1812 4113 4359
intro 4360
+ 420 17
+ 4362 1
= 4363 135
imp 4364 89
all 4365
imp 4366 89
= 1792 4362
imp 4368 89
all 4369
imp 4370 89
+ 252 112
s 4372
+ 4373 1
+ 531 112
= 4374 4375
imp 4376 89
all 4377
imp 4378 89
+ 4375 1
= 4380 5
imp 4381 89
all 4382
imp 4383 89
= 4374 5
imp 4385 89
all 4386
imp 4387 89
imp 4384 4388
imp 4379 4389
+ 1567 1
= 4391 17
imp 4392 89
all 4393
imp 4394 89
= 4391 5
imp 4396 89
all 4397
imp 4398 89
imp 108 4399
imp 4395 4400
all 4401
+ 329 5
s 135
spec 125 4404 1976
spec 4402 4403 4405
spec 4390 25 4406
= 4404 4403
= 1791 1
imp 4409 4388
spec 110 4404 1976
spec 4410 4403 4411
= 1 4362
s 128
= 563 4414
spec 11 112 1976
spec 4415 5 4416
refl 4403
law 4418
subst 4413 4403 4404 4417 4419
mp 4408 4412 4420
mp 4371 4407 4421
= 1717 127
imp 4423 89
all 4424
imp 4425 89
= 4380 4237
imp 4427 89
all 4428
imp 4429 89
imp 121 4430
imp 4426 4431
= 2036 252
imp 4433 89
all 4434
imp 4435 89
+ 748 17
+ 4437 1
= 4438 1037
imp 4439 89
all 4440
imp 4441 89
imp 108 4442
imp 4436 4443
all 4444
= 2099 112
imp 4446 89
all 4447
imp 4448 89
+ 2037 17
+ 4450 1
= 4451 135
imp 4452 89
all 4453
imp 4454 89
imp 108 4455
imp 4449 4456
all 4457
all 4458
spec 144 329 1976
spec 4459 17 4460
spec 4445 5 4461
spec 4432 1 4462
mp 840 4463 1976
mp 108 4464 1976
mp 4367 4422 4465
intro 4466
intro 4467
gen 4468
gen 4469
gen 4470
gen 4471
mp 1802 4361 4472
intro 4473
imp 1400 89
all 4475
= 1 127
imp 393 4477
= 1408 252
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 292 4483
imp 4484 89
imp 387 4485
imp 4486 89
imp 4478 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
spec 1423 17 1976
spec 4492 5 4493
spec 1363 1 1976
= 2065 252
imp 4496 89
imp 1438 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 945 4502
imp 4503 89
imp 1668 4504
imp 4505 89
imp 1667 4477
+ 2475 5
= 4508 252
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 1360 4513
imp 4514 89
imp 945 4515
imp 4516 89
imp 4507 4517
imp 4518 89
imp 4519 1362
imp 4506 4520
= 2135 395
imp 4522 89
imp 2133 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 1647 4528
imp 4529 89
imp 2129 4530
imp 4531 89
= 1 252
imp 2128 4533
* 252 1
+ 4535 5
= 4536 395
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 1438 4541
imp 4542 89
imp 1647 4543
imp 4544 89
imp 4534 4545
imp 4546 89
imp 4547 1441
imp 4532 4548
all 4549
= 1361 309
imp 4551 89
imp 1360 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 499 4557
imp 4558 89
imp 506 4559
imp 4560 89
= 1 395
imp 505 4562
= 1389 309
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 1000 4568
imp 4569 89
imp 499 4570
imp 4571 89
imp 4563 4572
imp 4573 89
imp 4574 3988
imp 4561 4575
all 4576
all 4577
spec 1783 112 1976
spec 4578 17 4579
spec 4550 5 4580
spec 4521 1 4581
mp 1372 4582 1976
mp 1400 4583 1976
mp 1344 4495 4584
intro 4585
mp 3908 1976 4586
intro 4587
gen 4588
mp 4476 4494 4589
intro 4590
dne 4591
intro 4592
gen 4593
gen 4594
gen 4595
mp 1790 4474 4596
intro 4597
imp 505 89
imp 4519 1365
imp 4506 4600
imp 945 4601
imp 4547 1444
imp 4532 4603
imp 1647 4604
all 4605
imp 4574 3991
imp 4561 4607
imp 499 4608
all 4609
all 4610
spec 1777 112 1976
spec 4611 17 4612
spec 4606 5 4613
spec 4602 1 4614
= 0 17
imp 4616 89
= 2 112
imp 4618 89
all 4619
imp 4620 89
spec 3094 17 3095
spec 97 17 1976
mp 4621 4622 4623
subst 191 0 17 1976 3100
mp 505 1976 4625
intro 4626
mp 4617 4624 4627
mp 499 4615 4628
mp 1372 4629 1976
mp 1400 4630 1976
mp 1346 4631 4334
intro 4632
dne 4633
mp 1344 1976 4634
intro 4635
mp 1388 1976 1976
intro 4637
intro 4638
mp 1399 1976 4639
intro 4640
dne 4641
mp 505 4642 1976
spec 3 1 1976
= 934 1
* 0 5
spec 49 5 1976
* 1 17
= 934 4648
refl 69
law 4650
subst 4649 17 0 1976 4651
subst 4645 4646 0 4647 4652
subst 4174 69 0 4653 4176
subst 4156 2 1 4644 4654
subst 4156 1 112 4643 4655
mp 1344 1976 4656
intro 4657
mp 4599 4636 4658
intro 4659
dne 4660
intro 4661
intro 4662
gen 4663
gen 4664
gen 4665
gen 4666
mp 1784 4598 4667
intro 4668
mp 1369 1976 1976
intro 4670
intro 4671
mp 1371 1976 4672
intro 4673
dne 4674
mp 499 4675 1976
= 1020 127
imp 4677 89
imp 4236 4678
imp 4679 89
+ 2475 17
= 4681 252
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4236 4686
imp 4687 89
imp 1428 4683
imp 4689 89
+ 4210 1
= 4691 395
imp 4692 89
imp 2133 4693
imp 4694 89
= 112 1
= 5 17
imp 4697 89
imp 4696 4698
+ 1429 5
= 4700 252
imp 4701 89
imp 1069 4702
imp 4703 89
= 330 395
imp 4705 89
all 4706
imp 4707 89
+ 4210 17
= 4709 395
imp 4710 89
imp 4708 4711
imp 4712 89
= 2909 395
imp 4714 89
imp 2133 4715
imp 4716 89
= 127 5
imp 4718 1447
imp 4719 89
imp 4717 4720
imp 4713 4721
= 563 309
imp 4723 89
all 4724
imp 4725 89
* 395 252
+ 4727 112
= 4728 309
imp 4729 89
imp 4726 4730
imp 4731 89
= 7 309
imp 4733 89
all 4734
imp 4735 89
* 395 5
+ 4737 1
= 4738 309
imp 4739 89
imp 4736 4740
imp 4741 89
= 252 5
imp 4696 89
imp 4743 4744
imp 4745 89
imp 4742 4746
imp 4732 4747
all 4748
= 330 400
imp 4750 89
all 4751
imp 4752 89
* 309 395
+ 4754 17
= 4755 400
imp 4756 89
imp 4753 4757
imp 4758 89
= 7 400
imp 4760 89
all 4761
imp 4762 89
* 309 5
+ 4764 1
= 4765 400
imp 4766 89
imp 4763 4767
imp 4768 89
= 395 5
imp 4770 1447
imp 4771 89
imp 4769 4772
imp 4759 4773
all 4774
all 4775
= 330 511
imp 4777 89
all 4778
imp 4779 89
* 400 112
+ 4781 17
= 4782 511
imp 4783 89
imp 4780 4784
imp 4785 89
= 7 511
imp 4787 89
all 4788
imp 4789 89
* 400 5
+ 4791 1
= 4792 511
imp 4793 89
imp 4790 4794
imp 4795 89
imp 4796 1449
imp 4786 4797
all 4798
all 4799
all 4800
= 1430 1669
imp 4802 89
imp 1428 4803
imp 4804 89
= 1440 1669
imp 4806 89
imp 1438 4807
imp 4808 89
imp 4809 1449
imp 4805 4810
all 4811
all 4812
all 4813
all 4814
spec 1456 252 1976
spec 4815 127 4816
spec 4801 112 4817
spec 4776 5 4818
spec 4749 1 4819
spec 4722 17 4820
mp 4704 4821 1976
mp 4690 4822 1976
mp 4697 1976 1976
intro 4824
intro 4825
mp 4699 4823 4826
intro 4827
dne 4828
subst 4695 5 17 4829 1976
intro 4830
mp 1428 1976 1976
mp 4682 4832 1976
intro 4833
mp 4690 4831 4834
mp 1434 1976 4835
intro 4836
gen 4837
mp 4684 1976 4838
intro 4839
dne 4840
intro 4841
mp 4685 1976 1976
intro 4843
intro 4844
mp 4687 1976 4845
intro 4846
dne 4847
mp 4685 4842 4848
intro 4849
mp 4236 1976 1976
intro 4851
intro 4852
mp 4687 1976 4853
intro 4854
dne 4855
mp 4236 4850 4856
intro 4857
= 5 127
imp 1667 4859
imp 945 4688
imp 4861 89
imp 4860 4862
mp 4861 1976 1976
intro 4864
intro 4865
mp 4863 1976 4866
intro 4867
dne 4868
mp 945 4869 1976
mp 4688 4858 4870
intro 4871
mp 1362 1976 1976
intro 4873
intro 4874
mp 1364 1976 4875
intro 4876
dne 4877
mp 1362 4872 4878
intro 4879
mp 1360 1976 1976
intro 4881
intro 4882
mp 1364 1976 4883
intro 4884
dne 4885
mp 1360 4880 4886
intro 4887
mp 1365 4888 1976
mp 4680 1976 4889
intro 4890
gen 4891
mp 1367 4676 4892
intro 4893
dne 4894
intro 4895
intro 4896
intro 4897
gen 4898
gen 4899
gen 4900
gen 4901
mp 1778 4669 4902
intro 4903
imp 562 89
spec 485 112 4093
= 330 112
imp 4907 89
all 4908
imp 4909 89
spec 181 17 1976
imp 121 1746
imp 840 4912
= 1717 17
imp 4914 89
all 4915
imp 4916 89
imp 108 4026
imp 4917 4918
all 4919
spec 125 168 1976
spec 4920 5 4921
spec 4913 17 4922
mp 1742 4923 1976
imp 1716 3201
imp 3215 4925
imp 3197 4926
imp 3141 4927
imp 2230 3286
imp 3300 4929
imp 3282 4930
imp 3224 4931
all 4932
imp 2263 956
imp 3383 4934
imp 3369 4935
imp 3310 4936
all 4937
all 4938
imp 3466 1757
imp 3452 4940
imp 3394 4941
all 4942
all 4943
all 4944
spec 1764 127 1976
spec 4945 112 4946
spec 4939 17 4947
spec 4933 5 4948
spec 4928 1 4949
mp 1660 4950 1976
mp 1738 4951 1976
mp 1554 4952 1976
mp 562 4953 1976
mp 956 4924 4954
mp 4910 4911 4955
intro 4956
mp 4905 4906 4957
intro 4958
intro 4959
intro 4960
intro 4961
gen 4962
gen 4963
gen 4964
gen 4965
gen 4966
mp 1771 4904 4967
intro 4968
imp 1742 89
imp 1746 89
imp 4971 562
spec 490 17 1976
spec 4972 5 4973
spec 4031 1 4032
spec 4919 112 4975
imp 3215 4026
imp 840 4977
imp 3197 4978
imp 1647 4979
imp 3141 4980
imp 3300 2425
imp 4917 4982
imp 3282 4983
imp 2259 4984
imp 3224 4985
all 4986
imp 3383 2435
imp 1742 4988
imp 3369 4989
imp 2677 4990
imp 3310 4991
all 4992
all 4993
imp 3466 1746
imp 1742 4995
imp 3452 4996
imp 945 4997
imp 3394 4998
all 4999
all 5000
all 5001
spec 1755 127 1976
spec 5002 112 5003
spec 4994 17 5004
spec 4987 5 5005
spec 4981 1 5006
mp 1660 5007 1976
spec 3842 1 3843
spec 3841 112 5009
imp 3215 308
imp 3300 308
all 5012
spec 835 127 1976
spec 3839 127 3844
mp 1483 5015 3846
mp 1660 5016 1976
mp 1647 5014 5017
spec 5013 5 5018
spec 5011 1 5019
mp 1554 5020 1976
mp 308 5010 5021
mp 562 5022 1976
mp 945 5008 5023
mp 1738 5024 1976
mp 1742 5025 1976
mp 1554 5026 1976
mp 1746 4976 5027
mp 562 5028 1976
mp 4013 4014 5029
intro 5030
mp 4970 4974 5031
intro 5032
intro 5033
intro 5034
intro 5035
gen 5036
gen 5037
gen 5038
gen 5039
gen 5040
mp 1765 4969 5041
intro 5042
+ 691 1
= 5044 17
imp 5045 89
all 5046
imp 5047 89
* 17 309
= 2036 5049
imp 5050 89
all 5051
imp 5052 89
+ 5049 1
= 5054 5
imp 5055 89
all 5056
imp 5057 89
imp 5058 2425
imp 5053 5059
* 1 252
spec 2438 5061 2440
spec 5060 5 5062
mp 1721 5063 1976
imp 2550 1685
all 5065
all 5066
* 112 400
s 5068
+ 5069 1
= 5070 2559
imp 5071 89
all 5072
imp 5073 89
+ 2564 5068
= 17 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
imp 5082 89
imp 5067 5083
imp 5084 89
imp 5085 89
imp 232 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 2635 3162
all 5095
all 5096
* 127 511
s 5098
+ 5099 1
= 5100 2641
imp 5101 89
all 5102
imp 5103 89
+ 2646 5098
= 17 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5104 5110
imp 5111 89
imp 5112 89
imp 5097 5113
imp 5114 89
imp 5115 89
imp 232 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 3690 1701
imp 5125 89
imp 5126 89
imp 232 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 5058
imp 5124 5136
imp 4426 5137
imp 2677 5138
s 1669
= 169 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 3247
all 5145
all 5146
s 2100
* 5148 5
s 5149
= 563 5150
imp 5151 89
all 5152
imp 5153 89
* 1 5150
+ 5155 127
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5154 5161
imp 5162 89
imp 5163 89
imp 5147 5164
imp 5165 89
imp 5166 89
imp 232 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 3712 2215
imp 5176 89
imp 5177 89
imp 232 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 108
imp 5175 5187
imp 4436 5188
imp 2743 5189
all 5190
s 2150
= 169 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 3334
all 5197
all 5198
s 2158
* 5200 5
s 5201
= 563 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 127
= 17 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
imp 5215 89
imp 5199 5216
imp 5217 89
imp 5218 89
imp 232 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 3791
imp 4449 5228
imp 3745 5229
all 5230
all 5231
spec 3832 329 3833
spec 5232 17 5233
spec 5191 5061 5234
spec 5139 5 5235
mp 2259 5236 3848
mp 840 5237 1976
* 112 511
s 5239
+ 5240 1
= 5241 2641
imp 5242 89
all 5243
imp 5244 89
+ 2646 5239
= 17 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5245 5251
imp 5252 89
imp 5253 89
imp 5097 5254
imp 5255 89
imp 5256 89
imp 232 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 3176 5265
imp 752 3247
all 5267
all 5268
* 112 1669
s 5270
+ 5271 1
= 5272 758
imp 5273 89
all 5274
imp 5275 89
+ 763 5270
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
imp 5284 89
imp 5269 5285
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
imp 3383 5296
all 5297
spec 1248 252 1976
spec 5298 112 5299
spec 5266 1 5300
mp 1712 5301 1976
mp 5094 5238 5302
mp 3683 5303 1976
mp 5048 5064 5304
intro 5305
mp 1721 5306 3861
intro 5307
mp 1716 5308 3869
intro 5309
mp 1724 5310 3877
intro 5311
mp 1712 5312 3885
intro 5313
mp 1727 5314 1976
mp 4917 1976 5315
intro 5316
gen 5317
mp 1729 3662 5318
intro 5319
dne 5320
intro 5321
intro 5322
intro 5323
intro 5324
intro 5325
gen 5326
gen 5327
gen 5328
gen 5329
gen 5330
mp 1756 5043 5331
intro 5332
= 882 5
imp 5334 89
all 5335
imp 5336 89
imp 192 121
imp 5337 5338
spec 1509 5 1976
spec 5339 1 5340
= 1661 127
imp 5342 89
all 5343
imp 5344 89
imp 2032 1685
all 5346
all 5347
= 1717 2039
imp 5349 89
all 5350
imp 5351 89
+ 2044 252
= 17 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 89
imp 5348 5361
imp 5362 89
imp 5363 89
imp 232 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 1712 5337
imp 5372 5373
imp 5345 5374
= 3031 252
imp 5376 89
all 5377
imp 5378 89
imp 2095 3162
all 5380
all 5381
imp 5382 3765
imp 5383 89
imp 5384 89
imp 232 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 3176 1506
imp 5393 5394
imp 5379 5395
all 5396
= 3225 112
imp 5398 89
all 5399
imp 5400 89
imp 2154 3247
all 5402
all 5403
= 563 2160
imp 5405 89
all 5406
imp 5407 89
+ 2165 127
= 17 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5408 5414
imp 5415 89
imp 5416 89
imp 5404 5417
imp 5418 89
imp 5419 89
imp 232 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 510 3247
all 5429
all 5430
imp 5431 547
imp 5432 89
imp 5433 89
imp 232 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 1506
imp 5428 5443
imp 5401 5444
all 5445
all 5446
imp 3337 1624
imp 5448 89
imp 5449 89
imp 232 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 3790 1506
imp 5458 5459
imp 132 5460
all 5461
all 5462
all 5463
spec 1642 127 1976
spec 5464 112 5465
spec 5447 17 5466
spec 5397 5 5467
spec 5375 1 5468
mp 132 5469 1976
mp 1635 5470 1976
mp 558 5471 1976
mp 1506 5341 5472
spec 2024 1 2025
imp 1712 308
mp 1647 5014 1976
spec 5013 17 5476
spec 5475 1 5477
mp 558 5478 1976
mp 308 5474 5479
subst 1950 1 0 1976 2337
mp 2022 5480 5481
intro 5482
mp 192 5473 5483
intro 5484
intro 5485
intro 5486
intro 5487
gen 5488
gen 5489
gen 5490
gen 5491
gen 5492
mp 1656 5333 5493
intro 5494
imp 3300 89
all 5496
imp 3383 89
all 5498
imp 5499 89
spec 1341 252 1976
spec 5500 1 5501
= 2475 112
imp 5503 89
all 5504
imp 5505 89
= 4535 5
imp 5507 89
all 5508
imp 5509 89
imp 3165 5361
imp 5511 89
imp 5512 89
imp 232 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
* 395 112
s 5522
+ 5523 1
= 5524 2039
imp 5525 89
all 5526
imp 5527 89
+ 2044 5522
= 17 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5528 5534
imp 5535 89
imp 5536 89
imp 3165 5537
imp 5538 89
imp 5539 89
imp 232 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
* 309 127
s 5549
+ 5550 1
= 5551 2102
imp 5552 89
all 5553
imp 5554 89
+ 2107 5549
= 17 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5555 5561
imp 5562 89
imp 5563 89
imp 3250 5564
imp 5565 89
imp 5566 89
imp 232 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
= 1439 1
imp 3261 5576
imp 5575 5577
imp 2154 3334
all 5579
all 5580
imp 5581 5417
imp 5582 89
imp 5583 89
imp 232 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5581 2690
imp 5593 89
imp 5594 89
imp 232 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 104
imp 5592 5604
all 5605
imp 3814 1523
imp 5607 89
imp 5608 89
imp 232 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 3825 104
imp 5617 5618
all 5619
all 5620
spec 1539 395 1976
spec 5621 127 5622
spec 5606 882 5623
spec 5578 17 5624
imp 1069 3247
all 5626
all 5627
= 5551 3527
imp 5629 89
all 5630
imp 5631 89
+ 3532 5549
= 17 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
imp 5640 89
imp 5628 5641
imp 5642 89
imp 5643 89
imp 232 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
+ 2150 309
= 169 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 3247
all 5658
all 5659
* 309 112
s 5661
+ 5662 1
+ 511 252
s 5664
* 5665 5
s 5666
= 5663 5667
imp 5668 89
all 5669
imp 5670 89
* 1 5667
+ 5672 5661
= 17 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5671 5678
imp 5679 89
imp 5680 89
imp 5660 5681
imp 5682 89
imp 5683 89
imp 232 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5442 5692
+ 3231 395
= 169 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 3334
all 5699
all 5700
s 4781
+ 5702 1
+ 1669 127
s 5704
* 5705 5
s 5706
= 5703 5707
imp 5708 89
all 5709
imp 5710 89
* 1 5707
+ 5712 4781
= 17 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5711 5718
imp 5719 89
imp 5720 89
imp 5701 5721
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
imp 3466 5732
all 5733
= 2036 2102
imp 5735 89
all 5736
imp 5737 89
+ 2107 395
= 17 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5738 5744
imp 5745 89
imp 5746 89
imp 5382 5747
imp 5748 89
imp 5749 89
imp 232 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5404 2690
imp 5759 89
imp 5760 89
imp 232 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 399 3417
all 5770
all 5771
imp 5772 436
imp 5773 89
imp 5774 89
imp 232 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
+ 3318 395
= 169 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 3417
all 5789
all 5790
+ 2150 127
s 5792
* 5793 5
s 5794
= 1565 5795
imp 5796 89
all 5797
imp 5798 89
* 1 5795
+ 5800 1563
= 17 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
imp 5808 89
imp 5791 5809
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
imp 5783 5820
all 5821
all 5822
imp 5769 5823
v n15
* 5 5825
s 5826
+ 5827 1
= 5828 258
imp 5829 89
all 5830
imp 5831 89
+ 263 5826
= 127 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5832 5838
imp 5839 89
imp 251 5840
imp 399 5841
all 5842
all 5843
imp 5844 436
imp 5845 89
imp 5846 89
imp 232 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 1559 5841
all 5856
all 5857
imp 5858 1583
imp 5859 89
imp 5860 89
imp 232 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5855 5869
all 5870
all 5871
imp 3466 5872
all 5873
spec 1600 395 1976
spec 5874 252 5875
spec 5824 112 5876
mp 5758 5877 1976
spec 5734 5 5878
spec 5693 1 5879
mp 3300 5880 1976
subst 5652 1037 127 1976 5881
mp 5548 5625 5882
mp 5521 5883 1976
= 882 882
= 2475 1439
imp 5886 89
spec 5887 1 1976
refl 882
law 5889
mp 5885 5888 5890
intro 5891
subst 5510 882 17 5884 5892
mp 5506 1976 5893
intro 5894
gen 5895
mp 5497 5502 5896
intro 5897
dne 5898
mp 886 1976 5899
intro 5900
gen 5901
mp 131 1976 5902
intro 5903
dne 5904
intro 5905
intro 5906
intro 5907
gen 5908
gen 5909
gen 5910
gen 5911
gen 5912
mp 1643 5495 5913
intro 5914
imp 752 527
all 5916
all 5917
imp 5918 772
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
+ 400 748
= 169 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 527
all 5935
all 5936
+ 395 420
s 5938
* 5939 5
s 5940
= 1565 5941
imp 5942 89
all 5943
imp 5944 89
* 1 5941
+ 5946 1563
= 17 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5945 5952
imp 5953 89
imp 5954 89
imp 5937 5955
imp 5956 89
imp 5957 89
imp 232 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5929 5966
all 5967
imp 1596 5968
all 5969
imp 236 416
all 5971
all 5972
imp 5973 343
imp 5974 89
imp 5975 89
imp 232 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
+ 309 0
= 169 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 416
all 5990
all 5991
s 1429
+ 5993 1
+ 252 0
s 5995
* 5996 5
s 5997
= 5994 5998
imp 5999 89
all 6000
imp 6001 89
* 1 5998
+ 6003 1429
= 17 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6002 6009
imp 6010 89
imp 6011 89
imp 5992 6012
imp 6013 89
imp 6014 89
imp 232 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 5984 6023
all 6024
ind 1596
+ 400 0
= 169 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 527
all 6032
all 6033
+ 395 0
s 6035
* 6036 5
s 6037
= 330 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 112
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
imp 6051 89
imp 6034 6052
imp 6053 89
imp 6054 89
imp 232 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
= 1 69
= 70 17
imp 3505 721
spec 723 112 1976
spec 6066 1 6067
mp 5984 6068 1976
subst 1950 1 51 6069 2337
spec 53 5 1976
subst 6065 51 1 6070 6071
refl 59
law 6073
subst 6064 59 5 6072 6074
imp 1069 527
all 6076
all 6077
= 1717 3527
imp 6079 89
all 6080
imp 6081 89
+ 3532 252
= 17 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6082 6088
imp 6089 89
imp 6090 89
imp 6078 6091
imp 6092 89
imp 6093 89
imp 232 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
+ 112 0
= 1 6103
add0 17
law 6105
refl 4306
law 6107
subst 6104 4306 17 6106 6108
subst 6102 17 4306 6109 1976
subst 6063 5 59 6075 6110
intro 6111
gen 6112
mp 6025 6026 6113
= 5 5061
imp 6115 89
imp 3215 6116
imp 6117 89
imp 6118 89
all 6119
= 169 2037
imp 6121 89
all 6122
imp 6123 89
imp 6124 1685
all 6125
all 6126
s 531
* 6128 5
s 6129
= 330 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 112
= 17 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
imp 6143 89
imp 6127 6144
imp 6145 89
imp 6146 89
imp 232 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
* 1 395
= 5 6156
imp 6157 89
imp 5135 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6155 6163
imp 752 3162
all 6165
all 6166
imp 6167 772
imp 6168 89
imp 6169 89
imp 232 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
* 1 309
= 5 6179
imp 6180 89
imp 5442 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6178 6186
all 6187
spec 808 127 1976
spec 6188 5 6189
spec 6164 1 6190
mp 5929 6191 1976
+ 511 2037
= 169 6193
imp 6194 89
all 6195
imp 6196 89
imp 6197 1685
all 6198
all 6199
* 395 127
s 6201
+ 6202 1
+ 309 531
s 6204
* 6205 5
s 6206
= 6203 6207
imp 6208 89
all 6209
imp 6210 89
* 1 6207
+ 6212 6201
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6211 6218
imp 6219 89
imp 6220 89
imp 6200 6221
imp 6222 89
imp 6223 89
imp 232 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
+ 1669 2100
= 169 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 3162
all 6238
all 6239
s 5930
* 6241 5
s 6242
= 330 6243
imp 6244 89
all 6245
imp 6246 89
* 1 6243
+ 6248 112
= 17 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6247 6254
imp 6255 89
imp 6256 89
imp 6240 6257
imp 6258 89
imp 6259 89
imp 232 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
* 882 252
* 1439 395
= 6270 1
* 112 5061
* 127 691
= 6273 2475
refl 5
law 6275
subst 1406 5 5061 1976 6276
refl 6272
law 6278
subst 6274 5061 5 6277 6279
* 1 1219
= 1 6273
= 6273 1
* 798 252
* 452 1
* 5 2475
= 6285 6286
spec 86 1 1976
spec 85 112 6288
spec 6287 252 6289
= 6270 6156
* 1 127
= 2475 6292
spec 66 112 1976
spec 6293 1 6294
refl 6269
law 6296
subst 6291 882 798 6295 6297
= 1 6270
* 1439 1
* 127 59
= 6300 6301
* 2908 1
* 252 59
= 6303 6304
all 6305
spec 86 112 1976
spec 6306 1 6307
spec 6302 252 6308
subst 6299 6269 6272 6309 6297
subst 6283 6269 6284 6298 6310
subst 6283 6284 6281 6290 6311
subst 6282 6272 6281 6312 6279
subst 6271 6284 6281 6290 6298
subst 6271 6281 6272 6313 6314
subst 6271 6272 148 6280 6315
imp 1069 3162
all 6317
all 6318
* 5549 511
s 6320
+ 6321 1
= 6322 3527
imp 6323 89
all 6324
imp 6325 89
+ 3532 6320
= 17 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6326 6332
imp 6333 89
imp 6334 89
imp 6319 6335
imp 6336 89
imp 6337 89
imp 232 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
+ 127 168
= 4373 1
+ 17 127
+ 51 6349
+ 252 329
= 1 6351
= 6351 1
+ 127 4271
+ 51 112
+ 252 6355
= 6356 1
+ 51 133
+ 51 4372
= 6359 304
+ 1 252
= 1661 6361
spec 15 127 1976
spec 6362 17 6363
refl 6358
law 6365
subst 6360 133 6349 6364 6366
+ 252 304
+ 51 1661
= 6368 6369
+ 395 8
+ 5 3031
= 6371 6372
all 6373
spec 34 127 1976
spec 6374 51 6375
spec 6370 17 6376
subst 6357 6358 6350 6367 6377
= 6351 1661
= 329 1
spec 4276 51 4277
+ 112 51
= 1 6382
= 6382 1
s 6103
= 6385 193
refl 4307
law 6387
subst 6386 4306 17 6106 6388
addS 17 0
law 6390
subst 6384 4307 168 6389 6391
refl 4301
law 6393
subst 6383 4301 168 6392 6394
subst 6380 4301 4271 6381 6395
refl 6347
law 6397
subst 6379 168 4271 6396 6398
subst 6353 6354 6350 6378 6399
subst 6352 6347 6350 6400 6398
+ 6349 51
+ 112 252
+ 6403 51
= 6404 1
+ 51 127
+ 17 6406
+ 112 304
+ 51 113
= 6408 6409
+ 127 8
+ 5 128
= 6411 6412
all 6413
spec 34 17 1976
spec 6414 51 6415
spec 6410 127 6416
+ 127 51
+ 17 6418
+ 252 51
+ 112 6420
= 6421 113
spec 6362 51 6363
refl 6419
law 6424
subst 6422 6418 6406 6423 6425
+ 6403 1
+ 112 1661
= 6427 6428
+ 4237 1
= 6430 6411
all 6431
spec 23 17 1976
spec 6432 127 6433
spec 6429 51 6434
subst 6405 6419 6407 6426 6435
subst 6405 6407 6350 6417 6436
s 6349
= 1 6404
+ 6349 0
s 6440
+ 6403 0
s 6442
= 6443 193
add0 6349
law 6445
refl 6441
law 6447
subst 6444 6440 6349 6446 6448
addS 6349 0
law 6450
subst 6405 6441 6438 6449 6451
refl 6402
law 6453
subst 6439 6402 6438 6452 6454
= 4373 193
refl 1791
law 6457
subst 6456 133 6349 6364 6458
subst 6348 6438 6402 6455 6459
subst 6348 6402 6350 6437 6460
subst 6348 6350 6347 6401 6461
+ 511 309
= 169 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 1685
all 6468
all 6469
+ 309 252
s 6471
* 6472 5
s 6473
= 5524 6474
imp 6475 89
all 6476
imp 6477 89
* 1 6474
+ 6479 5522
= 17 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6478 6485
imp 6486 89
imp 6487 89
imp 6470 6488
imp 6489 89
imp 6490 89
imp 232 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
+ 1669 400
= 169 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 3162
all 6505
all 6506
s 1555
* 6508 5
s 6509
= 330 6510
imp 6511 89
all 6512
imp 6513 89
* 1 6510
+ 6515 112
= 17 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6514 6521
imp 6522 89
imp 6523 89
imp 6507 6524
imp 6525 89
imp 6526 89
imp 232 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
s 6500
= 169 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 3162
all 6541
all 6542
s 6508
* 6544 5
s 6545
= 5241 6546
imp 6547 89
all 6548
imp 6549 89
* 1 6546
+ 6551 5239
= 17 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6550 6557
imp 6558 89
imp 6559 89
imp 6543 6560
imp 6561 89
imp 6562 89
imp 232 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6535 6571
spec 5298 133 5299
spec 6572 882 6573
= 5663 6510
imp 6575 89
all 6576
imp 6577 89
+ 6515 5661
= 17 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6586 89
imp 6507 6587
imp 6588 89
imp 6589 89
imp 232 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 5135 6598
spec 6599 1 1976
mp 3215 6600 1976
mp 6499 6574 6601
subst 6346 1791 6347 6462 6602
subst 6268 6269 148 6316 6603
intro 6604
mp 6115 1976 1976
intro 6606
intro 6607
mp 6117 1976 6608
intro 6609
dne 6610
mp 6115 6605 6611
intro 6612
mp 3215 1976 1976
intro 6614
intro 6615
mp 6117 1976 6616
intro 6617
dne 6618
mp 3215 6613 6619
intro 6620
mp 6118 6621 1976
mp 6232 1976 6622
intro 6623
gen 6624
mp 6120 6192 6625
intro 6626
dne 6627
intro 6628
gen 6629
intro 6630
gen 6631
mp 5970 6114 6632
intro 6633
gen 6634
gen 6635
gen 6636
mp 1601 5915 6637
intro 6638
imp 6124 416
all 6640
all 6641
= 563 6130
imp 6643 89
all 6644
imp 6645 89
+ 6135 127
= 17 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6646 6652
imp 6653 89
imp 6654 89
imp 6642 6655
imp 6656 89
imp 6657 89
imp 232 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6642 6144
imp 6667 89
imp 6668 89
imp 232 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 104
imp 6666 6678
all 6679
all 6680
imp 1538 6681
all 6682
= 563 219
imp 6684 89
all 6685
imp 6686 89
+ 224 127
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
imp 6695 89
imp 328 6696
imp 6697 89
imp 6698 89
imp 232 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 354 104
imp 6707 6708
all 6709
all 6710
ind 1538
imp 5984 721
spec 723 17 1976
spec 6713 1 6714
mp 354 6715 1976
subst 1950 1 51 6716 2337
spec 6713 5 6714
mp 6707 6718 1976
subst 1446 51 1 6717 6719
intro 6720
intro 6721
gen 6722
gen 6723
mp 6711 6712 6724
imp 1608 1701
imp 6726 89
imp 6727 89
imp 232 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
= 17 6292
imp 6737 89
imp 6736 6738
imp 6739 89
imp 6740 89
all 6741
imp 2550 527
all 6743
all 6744
= 330 2559
imp 6746 89
all 6747
imp 6748 89
+ 2564 112
= 17 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
imp 6757 89
imp 6745 6758
imp 6759 89
imp 6760 89
imp 232 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 5348 2215
imp 6770 89
imp 6771 89
imp 232 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 6116
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6769 6785
imp 752 1685
all 6787
all 6788
imp 6789 772
imp 6790 89
imp 6791 89
imp 232 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 510 3162
all 6801
all 6802
imp 6803 547
imp 6804 89
imp 6805 89
imp 232 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 6158
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6800 6819
all 6820
spec 808 112 1976
spec 6821 17 6822
spec 6786 5 6823
mp 6666 6824 1976
= 17 5061
imp 6826 89
imp 6780 6827
imp 6828 89
imp 6829 89
all 6830
= 563 2559
imp 6832 89
all 6833
imp 6834 89
+ 2564 127
= 17 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6835 6841
imp 6842 89
imp 6843 89
imp 6745 6844
imp 6845 89
imp 6846 89
imp 232 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 2635 1685
all 6856
all 6857
imp 6858 2655
imp 6859 89
imp 6860 89
imp 232 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 5382 2603
imp 6870 89
imp 6871 89
imp 232 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 6158
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6869 6885
spec 6188 112 6189
spec 6886 5 6887
mp 6855 6888 1976
= 112 17
* 17 395
= 6891 1
mp 6826 1976 1976
intro 6893
intro 6894
mp 6828 1976 6895
intro 6896
dne 6897
refl 17
law 6899
subst 1387 17 5061 6898 6900
= 6891 6156
imp 5348 3725
imp 6903 89
imp 6904 89
imp 232 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
= 1717 2102
imp 6914 89
all 6915
imp 6916 89
+ 2107 252
= 17 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 6925 89
imp 5382 6926
imp 6927 89
imp 6928 89
imp 232 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6880 1446
imp 6937 6938
imp 5769 104
imp 5428 6940
all 6941
spec 6942 5 1976
spec 6939 1 6943
= 112 253
imp 6945 89
imp 6913 6946
mp 6913 1976 1976
intro 6948
intro 6949
mp 6947 1976 6950
intro 6951
dne 6952
mp 6913 6944 6953
mp 6780 1976 1976
intro 6955
intro 6956
mp 6828 1976 6957
intro 6958
dne 6959
mp 6780 6954 6960
refl 253
law 6962
subst 6902 5 1 6961 6963
subst 6892 5061 17 6901 6964
mp 6945 1976 1976
intro 6966
intro 6967
mp 6947 1976 6968
intro 6969
dne 6970
subst 4155 253 17 6965 6971
mp 6890 1976 6972
intro 6973
gen 6974
mp 6831 6889 6975
intro 6976
dne 6977
mp 37 1976 6978
intro 6979
gen 6980
mp 6742 6825 6981
intro 6982
dne 6983
intro 6984
intro 6985
gen 6986
gen 6987
intro 6988
gen 6989
mp 6683 6725 6990
gen 6991
mp 1540 6639 6992
intro 6993
= 1813 17
imp 6995 89
all 6996
imp 6997 89
= 113 148
imp 6999 89
all 7000
imp 7001 89
= 128 146
imp 7003 89
all 7004
imp 7005 89
imp 3924 1117
imp 7006 7007
spec 3048 70 3049
spec 7008 5 7009
= 128 1439
imp 7011 89
all 7012
imp 7013 89
imp 308 7014
spec 903 17 1976
spec 7015 1 7016
spec 3094 1 3095
mp 97 7018 3644
subst 191 0 1 1976 3100
mp 191 1976 7020
intro 7021
mp 2023 7019 7022
mp 308 7017 7023
mp 7002 7010 7024
= 148 1
imp 7026 3924
spec 110 70 1976
spec 7027 5 7028
mp 1503 7029 1976
mp 6998 7025 7030
intro 7031
* 17 0
mul0 17
law 7034
= 148 882
refl 70
law 7037
subst 7036 1 0 1976 7038
subst 7026 7033 0 7035 7039
= 1 148
subst 7041 70 5 1976 7038
subst 1446 70 0 7040 7042
mp 393 1976 7043
intro 7044
mp 192 7032 7045
mp 117 1976 7046
intro 7047
gen 7048
mp 1505 1976 7049
intro 7050
dne 7051
intro 7052
intro 7053
gen 7054
gen 7055
mp 1510 6994 7056
intro 7057
= 51 51
imp 1478 7059
+ 1488 51
= 7061 51
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 1860 7066
imp 7067 89
imp 1483 7068
imp 7069 89
imp 7060 7070
imp 7071 89
= 5 51
imp 1478 7073
= 2376 51
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 2375 7079
imp 7080 89
imp 1483 7081
imp 7082 89
imp 7074 7083
imp 7084 89
imp 1500 104
imp 7085 7086
all 7087
imp 505 7073
= 1460 51
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 1201 7094
imp 7095 89
imp 499 7096
imp 7097 89
imp 7089 7098
imp 7099 89
imp 505 721
= 1389 51
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 1000 7106
imp 7107 89
imp 499 7108
imp 7109 89
imp 7101 7110
imp 7111 89
imp 7112 104
imp 7100 7113
all 7114
all 7115
spec 1476 51 1976
spec 7116 216 7117
spec 7088 1 7118
spec 7087 51 7119
mp 1500 7120 1976
* 216 0
+ 7122 51
= 7123 51
imp 7124 89
imp 1860 7125
imp 7126 89
+ 7122 1
= 7128 51
imp 7129 89
imp 1487 7130
imp 7131 89
imp 7132 1500
* 216 5
+ 7134 1
= 7135 51
imp 7136 89
imp 1487 7137
imp 7138 89
imp 7139 1500
all 7140
= 1343 51
imp 7142 89
imp 1000 7143
imp 7144 89
imp 7145 7112
all 7146
all 7147
spec 1404 51 1976
spec 7148 216 7149
spec 7141 0 7150
spec 7133 51 7151
= 217 6
imp 7153 89
all 7154
imp 7155 89
imp 308 7156
spec 175 51 1976
spec 7157 51 7158
spec 92 51 1976
mp 2021 7159 7160
mp 1860 1976 7161
= 7123 1
+ 0 51
spec 3 51 1976
+ 1 51
= 7123 7166
= 7122 1
* 2449 0
mul0 2449
law 7170
* 1 0
= 7122 7172
refl 7122
law 7174
subst 7173 216 2449 2499 7175
subst 7168 7169 0 7171 7176
refl 7123
law 7178
subst 7167 7122 0 7177 7179
subst 7163 7164 51 7165 7180
mp 7124 7162 7181
intro 7182
mp 7127 7152 7183
mp 7072 7121 7184
intro 7185
gen 7186
mp 1502 7058 7187
intro 7188
= 330 127
imp 7190 89
all 7191
imp 7192 89
imp 7193 1462
imp 7194 89
imp 6890 89
imp 104 7196
= 563 252
imp 7198 89
all 7199
imp 7200 89
+ 1439 112
= 7202 252
imp 7203 89
imp 7201 7204
imp 7205 89
= 1717 395
imp 7207 89
all 7208
imp 7209 89
+ 2134 127
= 7211 395
imp 7212 89
imp 7210 7213
imp 7214 89
imp 4155 89
imp 37 7216
imp 7217 89
imp 4717 7218
imp 7215 7219
= 2036 309
imp 7221 89
all 7222
imp 7223 89
+ 5522 252
= 7225 309
imp 7226 89
imp 7224 7227
imp 7228 89
imp 3112 89
imp 1445 7230
imp 7231 89
imp 4742 7232
imp 7229 7233
all 7234
+ 5549 17
= 7236 400
imp 7237 89
imp 4753 7238
imp 7239 89
imp 4769 4720
imp 7240 7241
all 7242
all 7243
spec 4801 5 4817
spec 7244 112 7245
spec 7235 1 7246
spec 7220 17 7247
mp 7206 7248 1976
mp 4690 7249 1976
mp 6890 1976 1976
intro 7251
intro 7252
mp 7197 7250 7253
intro 7254
dne 7255
intro 7256
mp 4690 7257 4834
mp 6890 1976 7258
intro 7259
gen 7260
mp 4684 1976 7261
intro 7262
dne 7263
intro 7264
mp 4685 7265 4848
intro 7266
mp 4236 7267 4856
intro 7268
= 0 112
imp 7270 89
= 2 127
imp 7272 89
all 7273
imp 7274 89
spec 3094 112 3095
spec 97 112 1976
mp 7275 7276 7277
subst 191 0 112 1976 3100
mp 1667 1976 7279
intro 7280
mp 7271 7278 7281
mp 945 4869 7282
mp 4688 7269 7283
intro 7284
mp 7193 1976 1976
mp 1461 7286 1976
intro 7287
mp 7195 7285 7288
mp 37 1976 7289
intro 7290
gen 7291
mp 1463 1976 7292
intro 7293
dne 7294
intro 7295
mp 1464 1976 1976
intro 7297
intro 7298
mp 1466 1976 7299
intro 7300
dne 7301
mp 1464 7296 7302
intro 7303
mp 1201 1976 1976
intro 7305
intro 7306
mp 1466 1976 7307
intro 7308
dne 7309
mp 1201 7304 7310
intro 7311
mp 1468 1976 1976
intro 7313
intro 7314
mp 1470 1976 7315
intro 7316
dne 7317
mp 499 7318 4628
mp 1467 7312 7319
mp 104 1976 7320
intro 7321
subst 1950 1 112 4643 2337
mp 1459 1976 1976
intro 7324
intro 7325
mp 1470 1976 7326
intro 7327
dne 7328
mp 505 7329 1976
subst 1446 112 1 7323 7330
mp 104 1976 7331
intro 7332
mp 4599 7322 7333
intro 7334
dne 7335
intro 7336
intro 7337
gen 7338
gen 7339
gen 7340
gen 7341
mp 1477 7189 7342
intro 7343
= 252 193
imp 7345 89
all 7346
spec 923 127 1976
= 304 329
imp 7349 89
all 7350
imp 7351 89
= 304 420
imp 7353 89
all 7354
imp 7355 89
imp 1746 308
imp 7356 7357
spec 3842 168 3843
spec 7358 127 7359
imp 97 483
spec 175 0 1976
spec 7361 17 7362
mp 4621 7363 4623
mp 7352 7360 7364
intro 4832
intro 7366
mp 1433 1976 7367
intro 7368
dne 7369
mp 1428 7365 7370
mp 1647 7348 7371
= 127 17
imp 1445 89
imp 7373 7374
imp 7375 89
= 563 6
imp 7377 89
all 7378
imp 7379 89
* 193 127
+ 7381 112
= 7382 395
imp 7383 89
imp 7380 7384
imp 7385 89
* 193 17
+ 7387 5
= 7388 395
imp 7389 89
imp 173 7390
imp 7391 89
= 1661 112
imp 7393 89
all 7394
imp 7395 89
imp 2230 3112
imp 3035 7397
spec 214 127 1976
spec 7398 17 7399
= 330 168
imp 7401 89
all 7402
imp 7403 89
* 6 112
+ 7405 17
= 7406 309
+ 58 127
= 7408 309
imp 7409 562
imp 7407 7410
imp 7404 7411
= 563 329
imp 7413 89
all 7414
imp 7415 89
* 168 5
+ 7417 112
= 7418 400
* 168 1
+ 7420 252
= 7421 400
imp 7422 204
imp 7419 7423
imp 7416 7424
all 7425
= 1717 420
imp 7427 89
all 7428
imp 7429 89
+ 3526 127
= 7431 511
= 617 511
imp 7433 204
imp 7432 7434
imp 7430 7435
all 7436
all 7437
= 598 1669
= 601 1669
imp 7440 204
imp 7439 7441
imp 597 7442
all 7443
all 7444
all 7445
= 598 2150
= 601 2150
imp 7448 204
imp 7447 7449
imp 597 7450
all 7451
all 7452
all 7453
all 7454
spec 610 395 1976
spec 7455 1 7456
spec 7446 5 7457
spec 7438 112 7458
spec 7426 17 7459
spec 7412 127 7460
mp 173 7461 1976
mp 7389 7462 1976
mp 7383 7463 1976
mp 7396 7400 7464
= 1717 168
imp 7466 89
all 7467
imp 7468 89
* 6 252
+ 7470 127
= 7471 309
+ 58 17
= 7473 309
imp 7474 2230
imp 7472 7475
imp 7469 7476
= 2036 329
imp 7478 89
all 7479
imp 7480 89
+ 7417 252
= 7482 400
+ 7420 112
= 7484 400
imp 7485 204
imp 7483 7486
imp 7481 7487
all 7488
= 2099 420
imp 7490 89
all 7491
imp 7492 89
+ 3526 395
= 7494 511
imp 7495 7434
imp 7493 7496
all 7497
all 7498
spec 7446 112 7457
spec 7499 5 7500
spec 7489 127 7501
spec 7477 17 7502
mp 7380 7503 1976
mp 7383 7504 1976
mp 7389 7505 1976
mp 2983 7465 7506
mp 7373 1976 7507
+ 7381 5
= 7382 7509
+ 1 127
= 7511 42
imp 7512 7373
= 6361 13
imp 7514 4743
all 7515
spec 46 112 1976
spec 7516 5 7517
spec 7513 7381 7518
= 7471 1
= 309 1
= 7406 7473
subst 4533 127 17 7507 3117
refl 7388
law 7524
subst 7522 17 127 7523 7525
= 1 7406
subst 7527 7388 395 1976 7525
subst 7521 7388 7509 7526 7528
subst 7520 395 7509 7529 1976
mp 7510 7519 7530
mp 1445 7508 7531
intro 7532
intro 7533
mp 7389 1976 1976
intro 7535
intro 7536
mp 7391 1976 7537
intro 7538
dne 7539
mp 7389 7534 7540
intro 7541
mp 173 1976 1976
intro 7543
intro 7544
mp 7391 1976 7545
intro 7546
dne 7547
mp 173 7542 7548
intro 7549
+ 798 17
= 7551 309
imp 7552 89
imp 4082 7553
imp 7554 89
subst 7555 252 193 1976 1976
mp 7392 7550 7556
intro 7557
mp 7383 1976 1976
intro 7559
intro 7560
mp 7385 1976 7561
intro 7562
dne 7563
mp 7383 7558 7564
intro 7565
mp 7380 1976 1976
intro 7567
intro 7568
mp 7385 1976 7569
intro 7570
dne 7571
mp 7380 7566 7572
intro 7573
+ 5061 127
= 7575 309
imp 7576 89
imp 4026 7577
imp 7578 89
subst 7579 252 193 1976 1976
mp 7386 7574 7580
mp 7376 1976 7581
intro 7582
gen 7583
mp 7347 7372 7584
intro 7585
dne 7586
intro 7587
intro 7588
gen 7589
gen 7590
gen 7591
gen 7592
gen 7593
gen 7594
mp 1457 7344 7595
intro 7596
imp 1990 89
all 7598
imp 7599 89
imp 308 7600
spec 1355 5 1976
spec 7601 1 7602
mp 308 7603 7023
imp 4476 89
imp 4519 89
all 7606
imp 7607 89
spec 7606 1 1976
imp 1365 4519
imp 1444 4547
all 7611
imp 3991 4574
all 7613
all 7614
spec 1404 112 1976
spec 7615 17 7616
spec 7612 5 7617
spec 7610 1 7618
mp 1347 7619 1976
mp 1400 7609 7620
intro 7621
mp 7608 1976 7622
intro 7623
gen 7624
mp 1349 1976 7625
intro 7626
dne 7627
mp 7605 1976 7628
intro 7629
gen 7630
mp 1352 7604 7631
intro 7632
dne 7633
mp 1422 1976 7634
intro 7635
= 5 5
imp 191 7637
+ 59 17
= 7639 17
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 186 7644
imp 7645 89
imp 308 7646
imp 7647 89
imp 7638 7648
imp 7649 89
spec 1420 5 1976
intro 6276
mp 7638 1976 7652
mp 308 5474 1976
mp 2022 7654 5481
intro 7655
dne 7656
intro 7657
mp 7647 7653 7658
intro 7659
mp 7650 7651 7660
intro 7661
mp 1422 1976 7662
intro 7663
mp 192 7636 7664
intro 7665
dne 7666
gen 7667
gen 7668
mp 1424 7597 7669
intro 7670
spec 2024 17 2025
imp 186 308
imp 1259 7673
spec 3842 193 3843
spec 7674 17 7675
spec 7361 1 7362
mp 97 7677 3644
mp 483 7676 7678
mp 1000 7679 4345
mp 499 7672 7680
subst 1387 17 0 1976 6900
mp 4616 7681 7682
intro 7683
dne 7684
intro 7685
mp 1388 1976 7686
mp 1000 1976 4345
spec 1391 5 1976
mp 1344 7689 4337
intro 7690
mp 1393 7688 7691
intro 7692
intro 7693
mp 1397 7687 7694
intro 7695
intro 7696
gen 7697
gen 7698
gen 7699
gen 7700
mp 1405 7671 7701
intro 7702
imp 505 191
imp 1360 1815
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 499 7709
imp 7710 89
imp 7704 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 3984 89
all 7717
imp 7718 89
spec 7717 5 1976
imp 1365 4506
imp 1444 4532
all 7722
imp 3991 4561
all 7724
all 7725
spec 1376 112 1976
spec 7726 17 7727
spec 7723 5 7728
spec 7721 1 7729
mp 1347 7730 1976
mp 1372 7720 7731
intro 7732
mp 7719 1976 7733
intro 7734
gen 7735
mp 1349 1976 7736
intro 7737
dne 7738
mp 7716 1976 7739
intro 7740
gen 7741
mp 1352 7604 7742
intro 7743
dne 7744
mp 1384 1976 7745
intro 7746
* 5 0
+ 7748 1
= 7749 17
imp 7750 89
imp 292 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 308 7756
imp 7757 89
imp 299 7758
imp 7759 89
spec 1382 0 1976
intro 3100
mp 299 1976 7762
mp 7757 7763 7658
intro 7764
mp 7760 7761 7765
intro 7766
mp 1384 1976 7767
intro 7768
mp 192 7747 7769
intro 7770
dne 7771
gen 7772
gen 7773
mp 1386 7703 7774
intro 7775
mp 506 1976 7686
spec 1366 1 1976
mp 1347 7778 1976
intro 7779
intro 7780
mp 1369 7777 7781
intro 7782
intro 7783
gen 7784
gen 7785
gen 7786
gen 7787
mp 1377 7776 7788
intro 7789
spec 923 1 1976
mp 308 7791 1976
imp 7709 89
all 7793
imp 7794 89
imp 2003 89
all 7796
imp 7797 89
subst 1406 5 193 1976 6276
= 7 168
imp 7800 89
all 7801
imp 7802 89
+ 7420 5
= 7804 127
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7803 7809
imp 7810 89
imp 7811 89
all 7812
spec 735 1 1976
spec 734 17 7814
= 7 420
imp 7816 89
all 7817
imp 7818 89
+ 3526 1
= 7820 252
imp 7821 89
imp 7819 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
= 7 531
imp 7831 89
all 7832
imp 7833 89
+ 421 1
= 7835 395
imp 7836 89
imp 7834 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
spec 7843 1 1976
imp 615 7806
imp 7847 89
spec 7825 5 1976
mp 615 1976 1976
mp 7805 7850 1976
intro 7851
mp 7848 7849 7852
intro 7853
mp 7827 7846 7854
intro 7855
mp 7845 1976 7856
intro 7857
gen 7858
mp 7807 1976 7859
intro 7860
dne 7861
intro 7862
mp 7808 1976 1976
intro 7864
intro 7865
mp 7810 1976 7866
intro 7867
dne 7868
mp 7808 7863 7869
intro 7870
mp 7803 1976 1976
intro 7872
intro 7873
mp 7810 1976 7874
intro 7875
dne 7876
mp 7803 7871 7877
intro 7878
mp 7811 7879 1976
mp 7830 1976 7880
intro 7881
gen 7882
mp 7813 7815 7883
intro 7884
dne 7885
subst 7798 193 5 7799 7886
mp 7795 1976 7887
intro 7888
gen 7889
mp 196 7792 7890
intro 7891
dne 7892
intro 7893
gen 7894
gen 7895
mp 1356 7790 7896
intro 7897
imp 783 89
all 7899
imp 7900 89
imp 1340 7901
all 7902
imp 720 89
all 7904
imp 7905 89
ind 1340
spec 7904 51 1976
spec 287 1 1976
mp 287 7908 7909
intro 7910
mp 7906 7907 7911
imp 6677 89
all 7913
imp 7914 89
spec 7913 4648 1976
* 112 395
s 7917
+ 7918 1
= 7919 6130
imp 7920 89
all 7921
imp 7922 89
+ 6135 7917
= 17 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7923 7929
imp 7930 89
imp 7931 89
imp 6642 7932
imp 7933 89
imp 7934 89
imp 232 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 797 7943
* 112 309
s 7945
+ 7946 1
= 7947 758
imp 7948 89
all 7949
imp 7950 89
+ 763 7945
= 17 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7951 7957
imp 7958 89
imp 7959 89
imp 5918 7960
imp 7961 89
imp 7962 89
imp 232 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 1554 7971
all 7972
spec 1248 17 1976
spec 7973 5 7974
spec 7944 1 7975
mp 831 7976 1976
mp 1245 7916 7977
intro 7978
mp 7915 1976 7979
intro 7980
gen 7981
mp 1339 1976 7982
intro 7983
dne 7984
intro 7985
gen 7986
mp 7903 7912 7987
gen 7988
mp 1342 7898 7989
intro 7990
imp 296 89
spec 198 1 1976
mp 192 7993 1976
imp 503 191
imp 1554 571
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 499 8000
imp 495 8001
imp 8002 89
imp 7704 8003
imp 8004 89
imp 8005 89
imp 7995 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 1665 191
imp 399 1685
all 8013
all 8014
imp 8015 436
imp 8016 89
imp 8017 89
imp 232 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
= 330 691
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 451 8031
imp 8032 89
imp 8033 89
imp 8026 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 387 8039
imp 1660 8040
imp 8041 89
imp 394 8042
imp 8043 89
imp 8044 89
imp 8012 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
= 1265 691
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 1263 8055
imp 8056 89
imp 8057 89
imp 8026 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 1259 8063
imp 1660 8064
imp 8065 89
imp 1255 8066
imp 8067 89
imp 8068 89
imp 8012 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
spec 1291 17 1976
imp 391 89
imp 1117 89
imp 8077 1360
spec 486 17 1976
spec 8078 51 8079
mp 8076 8080 1976
mp 383 8075 8081
spec 8074 1 8082
subst 8050 193 5 7799 8083
mp 8011 1976 8084
intro 8085
gen 8086
mp 196 7994 8087
intro 8088
dne 8089
mp 1335 1976 8090
intro 8091
spec 1333 0 1976
imp 391 297
imp 5984 863
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 308 8099
imp 383 8100
imp 8101 89
imp 299 8102
imp 8103 89
imp 8104 89
imp 8094 8105
imp 8106 89
spec 1328 5 1976
subst 8107 0 1 5481 8108
mp 376 8093 8109
intro 8110
mp 1335 1976 8111
intro 8112
mp 192 8092 8113
intro 8114
dne 8115
mp 1335 1976 8116
intro 8117
imp 391 8107
spec 1331 5 1976
spec 8119 1 8120
mp 296 8121 1976
mp 376 8093 8122
intro 8123
mp 1335 1976 8124
intro 8125
mp 7992 8118 8126
intro 8127
dne 8128
gen 8129
gen 8130
mp 1337 7991 8131
intro 8132
mp 298 1976 7762
spec 181 51 1976
imp 121 1253
imp 383 8136
imp 108 1253
imp 303 8138
all 8139
spec 125 216 1976
spec 8140 5 8141
spec 8137 51 8142
mp 303 8143 1976
mp 296 8144 1976
mp 1855 8135 8145
intro 8146
dne 8147
intro 8148
intro 8149
mp 370 7763 8150
intro 8151
mp 373 8134 8152
intro 8153
intro 8154
gen 8155
gen 8156
mp 1332 8133 8157
intro 8158
mp 1297 1976 7762
mp 1298 1976 7762
spec 181 0 1976
= 2 0
imp 8163 89
all 8164
imp 8165 89
imp 97 308
imp 1302 8167
spec 3842 0 3843
spec 8168 0 8169
mp 1302 8170 1976
spec 92 0 1976
mp 8166 8171 8172
mp 1302 8162 8173
intro 8174
dne 8175
intro 8176
intro 8177
mp 1322 8161 8178
intro 8179
mp 1325 8160 8180
intro 8181
gen 8182
mp 1329 8159 8183
intro 8184
s 6
= 8186 0
imp 8187 191
= 304 256
imp 8189 89
all 8190
imp 8191 89
= 8 1264
imp 8193 89
all 8194
imp 8195 89
s 1264
+ 8197 1
= 8198 452
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
imp 8205 89
imp 447 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8192 8211
imp 383 8212
imp 8213 89
imp 8188 8214
imp 8215 89
imp 8216 89
imp 392 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 1289 8222
all 8223
imp 296 191
= 51 0
imp 8226 191
= 217 355
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 1296 8232
imp 8233 89
imp 8234 89
imp 831 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 2021 8240
imp 303 8241
imp 8242 89
imp 8227 8243
imp 8244 89
imp 8245 89
imp 8225 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
ind 1289
imp 8226 297
= 217 1307
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 1296 8258
imp 8259 89
imp 8260 89
imp 720 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 2021 8266
imp 1253 8267
imp 8268 89
imp 8253 8269
imp 8270 89
imp 8271 89
imp 1297 8272
imp 8273 89
spec 8249 0 1976
spec 378 1 1976
spec 377 51 8276
mp 1253 8277 1976
mp 8274 8275 8278
intro 8279
mp 8251 8252 8280
= 256 0
imp 8282 191
= 304 1264
imp 8284 89
all 8285
imp 8286 89
= 8 756
imp 8288 89
all 8289
imp 8290 89
s 756
+ 8292 1
= 8293 253
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 8291 8298
imp 8299 89
imp 8300 89
imp 1554 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8287 8306
imp 495 8307
imp 8308 89
imp 8283 8309
imp 8310 89
imp 8311 89
imp 7995 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
= 168 0
imp 8318 191
= 8 420
imp 8320 89
all 8321
imp 8322 89
+ 756 1
= 8324 253
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8323 8329
imp 8330 89
imp 8331 89
imp 1554 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 7352 8337
imp 495 8338
imp 8339 89
imp 8319 8340
imp 8341 89
imp 8342 89
imp 7995 8343
imp 8344 89
imp 8345 8337
imp 7352 8346
imp 495 8347
imp 8047 8039
imp 387 8349
imp 1660 8350
all 8351
spec 478 17 1976
spec 8352 6 8353
spec 8348 1 8354
mp 383 8355 1976
spec 483 5 1976
mp 1259 8356 8357
mp 1286 8358 1976
= 1264 0
imp 8360 191
= 304 756
imp 8362 89
all 8363
imp 8364 89
= 8 6128
imp 8366 89
all 8367
imp 8368 89
s 6128
+ 8370 1
= 8371 691
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 8369 8376
imp 8377 89
imp 8378 89
imp 8026 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8365 8384
imp 1660 8385
imp 8386 89
imp 8361 8387
imp 8388 89
imp 8389 89
imp 8012 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 503 1254
imp 8282 1254
imp 6124 527
all 8398
all 8399
imp 8400 6144
imp 8401 89
imp 8402 89
imp 232 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 8301
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8287 8416
imp 495 8417
imp 8418 89
imp 8397 8419
imp 8420 89
imp 8421 89
imp 8396 8422
imp 8423 89
spec 8393 6 1976
imp 1665 8318
imp 191 8318
imp 5067 6758
imp 8428 89
imp 8429 89
imp 232 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
= 169 691
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 204 8443
imp 8444 89
imp 8445 89
imp 8438 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 308 8451
imp 1660 8452
imp 8453 89
imp 8427 8454
imp 8455 89
imp 8456 89
imp 8426 8457
imp 8458 89
+ 452 1
= 8460 1264
imp 8461 89
all 8462
imp 8463 89
* 17 252
+ 8465 1
= 8466 5
imp 8467 89
all 8468
imp 8469 89
= 8 8465
imp 8471 89
all 8472
imp 8473 89
= 452 1
imp 8474 8475
imp 8470 8476
spec 214 798 1976
spec 8477 256 8478
= 8293 5
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8484 8291
spec 490 256 1976
spec 8485 798 8486
mp 8203 8487 1976
mp 8464 8479 8488
mp 1269 8489 1976
imp 752 416
all 8491
all 8492
= 7919 758
imp 8494 89
all 8495
imp 8496 89
+ 763 7917
= 17 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8497 8503
imp 8504 89
imp 8505 89
imp 8493 8506
imp 8507 89
imp 8508 89
imp 232 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8411 8459
imp 1660 8518
imp 3145 393
= 169 310
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 204 8525
imp 8526 89
imp 8527 89
imp 6814 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 308 8533
imp 3141 8534
imp 8535 89
imp 855 8536
imp 8537 89
imp 8538 89
imp 8520 8539
imp 8540 89
imp 8026 8541
imp 3141 8542
all 8543
spec 880 112 1976
spec 8544 6 8545
spec 8519 798 8546
mp 495 8547 1976
= 7947 6130
imp 8549 89
all 8550
imp 8551 89
+ 6135 7945
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8552 8558
imp 8559 89
imp 8560 89
imp 8400 8561
imp 8562 89
imp 8563 89
imp 232 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 558 8572
= 5070 758
imp 8574 89
all 8575
imp 8576 89
+ 763 5068
= 17 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8577 8583
imp 8584 89
imp 8585 89
imp 6789 8586
imp 8587 89
imp 8588 89
imp 232 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8026 8597
all 8598
spec 1248 112 1976
spec 8599 5 8600
spec 8573 1 8601
mp 447 8602 1976
mp 8517 8548 8603
subst 8459 798 256 8490 8604
mp 8424 8425 8605
intro 8606
mp 8395 1976 8607
intro 8608
imp 8282 393
imp 558 8301
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8287 8615
imp 495 8616
imp 8617 89
imp 8610 8618
imp 8619 89
imp 8620 89
imp 504 8621
imp 8622 89
spec 8393 5 1976
imp 8360 505
imp 1712 8379
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8365 8630
imp 1660 8631
imp 8632 89
imp 8625 8633
imp 8634 89
imp 8635 89
imp 1666 8636
imp 8637 89
imp 8297 8638
imp 8291 8639
imp 558 8640
imp 8365 8641
imp 1660 8642
= 304 6128
imp 8644 89
all 8645
imp 8646 89
= 756 0
imp 8648 393
= 8 2557
imp 8650 89
all 8651
imp 8652 89
s 2557
+ 8654 1
= 8655 310
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8653 8660
imp 8661 89
imp 8662 89
imp 6814 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8647 8668
imp 3141 8669
imp 8670 89
imp 8649 8671
imp 8672 89
imp 8673 89
imp 8520 8674
imp 8675 89
imp 8375 8676
imp 8369 8677
imp 8026 8678
imp 8647 8679
imp 3141 8680
all 8681
= 330 310
imp 8683 89
all 8684
imp 8685 89
imp 3229 393
= 563 401
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 562 8692
imp 8693 89
imp 8694 89
imp 5442 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 499 8700
imp 3224 8701
imp 8702 89
imp 506 8703
imp 8704 89
imp 8705 89
imp 8687 8706
imp 8707 89
imp 8686 8708
imp 451 8709
imp 3300 8710
imp 499 8711
imp 3224 8712
all 8713
all 8714
spec 592 112 1976
spec 8715 256 8716
spec 8682 5 8717
spec 8643 1 8718
mp 495 8719 1976
spec 483 168 1976
mp 8287 8720 8721
mp 447 8722 1976
= 330 1264
imp 8724 89
all 8725
imp 8726 89
= 25 420
imp 8728 89
all 8729
imp 8730 89
imp 1746 108
imp 8731 8732
spec 125 1 1976
spec 124 168 8734
spec 8733 256 8735
mp 1263 8736 1976
spec 102 168 1976
mp 8727 8737 8738
mp 8196 8723 8739
mp 8202 8740 1976
mp 8623 8624 8741
intro 8742
mp 8395 1976 8743
intro 8744
mp 8203 8609 8745
intro 8746
dne 8747
intro 8748
mp 1269 1976 1976
intro 8750
intro 8751
mp 1271 1976 8752
intro 8753
dne 8754
mp 1269 8749 8755
intro 8756
mp 1263 1976 1976
intro 8758
intro 8759
mp 1271 1976 8760
intro 8761
dne 8762
mp 1263 8757 8763
intro 8764
mp 1272 1976 1976
intro 8766
intro 8767
mp 1274 1976 8768
intro 8769
dne 8770
mp 1272 8765 8771
intro 8772
mp 447 1976 1976
intro 8774
intro 8775
mp 1274 1976 8776
intro 8777
dne 8778
mp 447 8773 8779
intro 8780
mp 1275 8781 1976
mp 8395 1976 8782
intro 8783
gen 8784
mp 1277 8359 8785
intro 8786
dne 8787
mp 8317 1976 8788
intro 8789
gen 8790
mp 1288 1976 8791
intro 8792
dne 8793
intro 8794
gen 8795
mp 8224 8281 8796
intro 8797
gen 8798
mp 1292 8185 8799
intro 8800
* 127 395
s 8802
+ 8803 1
= 8804 6130
imp 8805 89
all 8806
imp 8807 89
+ 6135 8802
= 17 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 8808 8814
imp 8815 89
imp 8816 89
imp 6642 8817
imp 8818 89
imp 8819 89
imp 232 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
* 252 309
s 8829
+ 8830 1
= 8831 2559
imp 8832 89
all 8833
imp 8834 89
+ 2564 8829
= 17 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
imp 8843 89
imp 6745 8844
imp 8845 89
imp 8846 89
imp 232 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
= 7 958
imp 8856 89
all 8857
imp 8858 89
* 1 958
+ 8860 5
= 395 8861
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 8859 8866
imp 8867 89
imp 8868 251
imp 2550 8869
all 8870
all 8871
imp 8872 89
imp 8843 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 1084 251
imp 2635 8881
all 8882
all 8883
imp 8884 89
imp 2654 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
* 17 127
= 511 1154
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 1152 8899
imp 8900 89
imp 8901 251
imp 399 8902
all 8903
all 8904
imp 8905 89
imp 435 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
all 8914
all 8915
spec 1177 5 1976
spec 8916 1 8917
spec 1175 329 8918
spec 8893 8894 8919
* 395 400
s 8921
+ 8922 1
= 8923 2641
imp 8924 89
all 8925
imp 8926 89
+ 2646 8921
= 17 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
imp 8927 8933
imp 8934 89
imp 8935 89
imp 6858 8936
imp 8937 89
imp 8938 89
imp 232 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 5144 3162
all 8948
all 8949
* 309 511
s 8951
+ 8952 1
= 8953 5150
imp 8954 89
all 8955
imp 8956 89
+ 5155 8951
= 17 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8957 8963
imp 8964 89
imp 8965 89
imp 8950 8966
imp 8967 89
imp 8968 89
imp 232 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
= 112 225
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 223 8982
imp 8983 89
= 252 244
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 242 8989
imp 8990 89
= 252 1677
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 1676 8996
imp 8997 89
imp 8991 8998
imp 2635 8999
all 9000
all 9001
= 112 8928
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 8927 9007
imp 9008 89
imp 9009 89
imp 9002 9010
imp 9011 89
imp 9012 89
imp 8984 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
spec 8975 5 1976
spec 9016 1 1976
s 2510
= 217 9021
imp 9022 89
all 9023
imp 9024 89
* 1 9021
+ 9026 51
= 127 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9025 9032
imp 9033 89
= 304 748
imp 9035 89
all 9036
imp 9037 89
= 304 2037
imp 9039 89
all 9040
imp 9041 89
* 51 127
s 9043
= 7 9044
imp 9045 89
all 9046
imp 9047 89
* 1 9044
+ 9049 5
= 252 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9048 9055
imp 9056 89
s 2508
= 7 9058
imp 9059 89
all 9060
imp 9061 89
* 1 9058
+ 9063 5
= 112 9064
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 9062 9069
imp 9070 89
imp 9057 9071
imp 9042 9072
spec 8871 0 1976
spec 9073 51 9074
spec 483 252 1976
mp 9038 9075 9076
mp 9034 9077 1976
mp 232 1976 9078
= 5 309
imp 9080 89
* 256 252
s 9082
= 514 9083
imp 9084 89
all 9085
imp 9086 89
* 1 9083
+ 9088 512
= 395 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9087 9094
imp 9095 89
+ 256 1
= 9097 2100
imp 9098 89
all 9099
imp 9100 89
= 1265 2158
imp 9102 89
all 9103
imp 9104 89
* 1264 395
s 9106
= 7 9107
imp 9108 89
all 9109
imp 9110 89
* 1 9107
+ 9112 5
= 309 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9111 9118
imp 9119 89
* 1264 127
s 9121
= 7 9122
imp 9123 89
all 9124
imp 9125 89
* 1 9122
+ 9127 5
= 252 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9126 9133
imp 9134 89
imp 9120 9135
imp 9105 9136
* 1 400
imp 1161 8868
imp 5144 9139
all 9140
spec 9141 6 1976
spec 9137 9138 9142
= 1265 6
imp 9144 89
all 9145
imp 9146 89
imp 4082 9147
spec 175 6 1976
spec 9148 309 9149
mp 1605 9150 1976
mp 9101 9143 9151
* 329 395
s 9153
= 7 9154
imp 9155 89
all 9156
imp 9157 89
* 1 9154
+ 9159 5
= 309 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9158 9165
imp 9166 89
= 1672 9107
imp 9168 89
all 9169
imp 9170 89
+ 9112 1670
= 309 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9171 9177
imp 9178 89
imp 9167 9179
imp 4780 9180
* 256 309
s 9182
= 3149 9183
imp 9184 89
all 9185
imp 9186 89
* 1 9183
+ 9188 3147
= 400 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9187 9194
imp 9195 89
imp 1161 9196
imp 2095 9197
all 9198
spec 9199 5 1976
spec 9181 1 9200
mp 1605 9201 1976
all 9141
imp 5196 1194
all 9204
all 9205
= 330 2158
imp 9207 89
all 9208
imp 9209 89
imp 683 9167
imp 9210 9211
imp 9206 9212
s 3231
= 169 9214
imp 9215 89
all 9216
imp 9217 89
* 168 511
s 9219
= 7 9220
imp 9221 89
all 9222
imp 9223 89
* 1 9220
+ 9225 5
= 1669 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9224 9231
imp 9232 89
imp 9233 1161
imp 9218 9234
all 9235
all 9236
imp 8868 1161
imp 5144 9238
imp 9237 9239
all 9240
* 168 1669
s 9242
= 7 9243
imp 9244 89
all 9245
imp 9246 89
* 1 9243
+ 9248 5
= 2150 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9247 9254
imp 9255 89
imp 9256 1193
imp 1069 9257
all 9258
all 9259
imp 1084 1193
imp 1201 9261
imp 9260 9262
all 9263
all 9264
* 168 2150
s 9266
= 7 9267
imp 9268 89
all 9269
imp 9270 89
* 1 9267
+ 9272 5
= 3231 9273
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 9271 9278
imp 9279 89
= 1669 1077
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 1075 9285
imp 9286 89
imp 9280 9287
imp 1069 9288
all 9289
all 9290
= 400 1125
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 1123 9296
imp 9297 89
imp 9298 9233
imp 1201 9299
imp 9291 9300
all 9301
all 9302
all 9303
* 168 3231
s 9305
= 7 9306
imp 9307 89
all 9308
imp 9309 89
* 1 9306
+ 9311 5
= 3318 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 9310 9317
imp 9318 89
imp 9319 1084
imp 1069 9320
all 9321
all 9322
imp 1208 9256
imp 1201 9324
imp 9323 9325
all 9326
all 9327
all 9328
all 9329
= 3401 1186
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 1184 9335
imp 9336 89
imp 9337 1084
imp 1069 9338
all 9339
all 9340
= 3231 1077
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 1075 9346
imp 9347 89
imp 1208 9348
imp 1201 9349
imp 9341 9350
all 9351
all 9352
all 9353
all 9354
all 9355
spec 1217 252 1976
spec 9356 127 9357
spec 9330 112 9358
spec 9304 17 9359
spec 9265 2037 9360
spec 9241 5 9361
spec 9213 1 9362
mp 9203 9363 1976
mp 2550 9364 1976
mp 251 9365 1976
mp 8868 9202 9366
mp 9096 9152 9367
intro 9368
= 25 400
imp 9370 89
all 9371
imp 9372 89
imp 1447 4082
imp 121 9374
spec 210 5 1976
spec 9375 309 9376
= 330 6
imp 9378 89
all 9379
imp 9380 89
imp 9381 121
spec 896 5 1976
spec 9382 309 9383
mp 2550 9384 1976
mp 9373 9377 9385
mp 9081 9386 1976
mp 1605 9369 9387
mp 526 1976 9388
intro 9389
* 17 1669
s 9391
+ 9392 1
* 8186 127
s 9394
= 9393 9395
imp 9396 89
all 9397
imp 9398 89
* 1 9395
+ 9400 9391
= 252 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9399 9406
imp 9407 89
subst 1406 5 309 1976 6276
* 5200 127
s 9410
= 1672 9411
imp 9412 89
all 9413
imp 9414 89
* 1 9411
+ 9416 1670
= 252 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9415 9422
imp 9423 89
* 2100 112
s 9425
= 7 9426
imp 9427 89
all 9428
imp 9429 89
* 1 9426
+ 9431 5
= 127 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 9430 9437
imp 9438 89
= 2099 9426
imp 9440 89
all 9441
imp 9442 89
+ 9431 309
= 127 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
* 2158 127
s 9452
= 2706 9453
imp 9454 89
all 9455
imp 9456 89
* 1 9453
+ 9458 400
= 252 9459
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 9457 9464
imp 9465 89
= 7 9453
imp 9467 89
all 9468
imp 9469 89
+ 9458 5
= 252 9471
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 9470 9476
imp 9477 89
imp 9478 7521
imp 9466 9479
* 5140 252
s 9481
= 169 9482
imp 9483 89
all 9484
imp 9485 89
* 1 9482
+ 9487 17
= 395 9488
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 9486 9493
imp 9494 89
= 7 9482
imp 9496 89
all 9497
imp 9498 89
+ 9487 5
= 395 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9499 9505
imp 9506 89
imp 9507 104
imp 9495 9508
all 9509
= 169 9154
imp 9511 89
all 9512
imp 9513 89
+ 9159 17
= 309 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9514 9520
imp 9521 89
imp 9167 104
imp 9522 9523
all 9524
all 9525
= 400 664
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 662 9531
imp 9532 89
= 400 676
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 675 9538
imp 9539 89
imp 9540 104
imp 9533 9541
all 9542
all 9543
all 9544
spec 689 112 1976
spec 9545 17 9546
spec 9526 309 9547
spec 9510 395 9548
spec 9480 1 9549
* 2100 252
s 9551
= 2099 9552
imp 9553 89
all 9554
imp 9555 89
* 1 9552
+ 9557 309
= 395 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9556 9563
imp 9564 89
= 2706 2100
imp 9566 89
all 9567
imp 9568 89
= 2759 2158
imp 9570 89
all 9571
imp 9572 89
* 2158 395
s 9574
= 7 9575
imp 9576 89
all 9577
imp 9578 89
* 1 9575
+ 9580 5
= 309 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9579 9586
imp 9587 89
imp 9588 9478
imp 9573 9589
spec 9141 309 1976
spec 9590 395 9591
spec 92 2037 1976
mp 9569 9592 9593
mp 9565 9594 1976
mp 9451 9550 9595
= 169 1002
imp 9597 89
all 9598
imp 9599 89
* 1 1002
+ 9601 17
= 252 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9600 9607
imp 9608 89
subst 9609 5 309 1976 1976
mp 9439 9596 9610
subst 9424 395 1 9611 1976
subst 9408 309 5 9409 9612
mp 526 1976 9613
intro 9614
mp 9081 9390 9615
intro 9616
dne 9617
intro 9618
intro 9619
gen 9620
gen 9621
mp 6745 1976 9622
mp 8843 9623 1976
intro 9624
mp 8846 9079 9625
intro 9626
mp 8849 9020 9627
intro 9628
mp 9018 9019 9629
intro 9630
intro 9631
mp 8872 1976 1976
intro 9633
intro 9634
mp 8874 1976 9635
intro 9636
dne 9637
mp 8872 9632 9638
intro 9639
mp 8843 1976 1976
intro 9641
intro 9642
mp 8874 1976 9643
intro 9644
dne 9645
mp 8843 9640 9646
intro 9647
mp 8875 9648 1976
mp 8977 1976 9649
intro 9650
gen 9651
mp 8877 1976 9652
intro 9653
dne 9654
mp 8947 1976 9655
intro 9656
gen 9657
mp 8880 8920 9658
intro 9659
dne 9660
intro 9661
mp 435 1976 1976
intro 9663
intro 9664
mp 821 1976 9665
intro 9666
dne 9667
mp 435 9662 9668
intro 9669
mp 820 1976 1976
intro 9671
intro 9672
mp 821 1976 9673
intro 9674
dne 9675
mp 820 9670 9676
intro 9677
mp 822 1976 1976
intro 9679
intro 9680
mp 824 1976 9681
intro 9682
dne 9683
mp 822 9678 9684
intro 9685
mp 232 1976 1976
intro 9687
intro 9688
mp 824 1976 9689
intro 9690
dne 9691
mp 232 9686 9692
intro 9693
mp 825 9694 1976
mp 8855 1976 9695
intro 9696
gen 9697
mp 827 1976 9698
intro 9699
dne 9700
mp 8828 1976 9701
intro 9702
gen 9703
mp 830 1976 9704
intro 9705
dne 9706
intro 9707
gen 9708
gen 9709
gen 9710
mp 1249 8801 9711
intro 9712
* 329 309
s 9714
= 7 9715
imp 9716 89
all 9717
imp 9718 89
* 1 9715
+ 9720 5
= 400 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9719 9726
imp 9727 89
imp 9728 89
all 9729
imp 1193 89
all 9731
imp 9732 89
= 1669 244
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 242 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
all 9743
spec 746 395 1976
spec 9744 252 9745
spec 9733 5 9746
= 169 9715
imp 9748 89
all 9749
imp 9750 89
+ 9720 17
= 400 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9751 9757
imp 9758 89
* 420 400
s 9760
= 7 9761
imp 9762 89
all 9763
imp 9764 89
* 1 9761
+ 9766 5
= 511 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9765 9772
imp 9773 89
= 169 961
imp 9775 89
all 9776
imp 9777 89
* 1 961
+ 9779 17
= 395 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9778 9785
imp 9786 89
= 7 961
imp 9788 89
all 9789
imp 9790 89
+ 9779 5
= 395 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9791 9797
imp 9798 89
* 420 395
s 9800
= 169 9801
imp 9802 89
all 9803
imp 9804 89
* 1 9801
+ 9806 17
= 309 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 9805 9812
imp 9813 89
= 7 9801
imp 9815 89
all 9816
imp 9817 89
+ 9806 5
= 309 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9818 9824
imp 9825 89
imp 9826 104
imp 9814 9827
* 531 309
s 9829
= 169 9830
imp 9831 89
all 9832
imp 9833 89
* 1 9830
+ 9835 17
= 400 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9834 9841
imp 9842 89
= 7 9830
imp 9844 89
all 9845
imp 9846 89
+ 9835 5
= 400 9848
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9847 9853
imp 9854 89
imp 9855 104
imp 9843 9856
all 9857
* 329 400
s 9859
= 169 9860
imp 9861 89
all 9862
imp 9863 89
* 1 9860
+ 9865 17
= 511 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9864 9871
imp 9872 89
= 7 9860
imp 9874 89
all 9875
imp 9876 89
+ 9865 5
= 511 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9877 9883
imp 9884 89
imp 9885 104
imp 9873 9886
all 9887
all 9888
= 1669 664
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 662 9894
imp 9895 89
= 1669 676
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 675 9901
imp 9902 89
imp 9903 104
imp 9896 9904
all 9905
all 9906
all 9907
spec 689 252 1976
spec 9908 127 9909
spec 9889 17 9910
spec 9858 1 9911
spec 9828 5 9912
imp 9774 9826
imp 7201 9914
imp 399 9234
all 9916
spec 9917 17 1976
spec 9915 1 9918
mp 7193 9919 1976
mp 9728 9920 1976
mp 9799 9913 9921
mp 9787 9922 1976
subst 9774 1 5 9923 1976
mp 9759 1976 9924
intro 9925
gen 9926
mp 9730 9747 9927
intro 9928
dne 9929
intro 9930
intro 9931
intro 9932
gen 9933
gen 9934
gen 9935
gen 9936
gen 9937
gen 9938
gen 9939
mp 1218 9713 9940
intro 9941
imp 562 908
imp 308 9943
all 9944
+ 252 17
+ 9946 1
= 9947 5
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9945 9952
imp 9953 89
imp 9954 89
imp 308 9955
imp 9956 89
imp 9957 89
all 9958
+ 395 112
+ 9960 1
= 9961 5
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 911 9966
imp 9967 89
imp 9968 89
imp 308 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
spec 921 113 1976
spec 9974 5 9975
imp 1193 251
imp 510 9977
all 9978
all 9979
imp 9980 89
imp 1522 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 1161 1132
imp 399 9990
all 9991
all 9992
imp 9993 89
all 9994
imp 1716 908
imp 308 9996
all 9997
imp 1193 1132
imp 510 9999
all 10000
all 10001
imp 10002 89
all 10003
imp 10004 89
imp 3035 10005
imp 9998 10006
imp 308 10007
= 3225 5
imp 10009 89
all 10010
imp 10011 89
imp 9233 1132
imp 1069 10013
all 10014
all 10015
imp 10016 89
all 10017
imp 10018 89
imp 10012 10019
imp 911 10020
imp 308 10021
all 10022
= 3311 5
imp 10024 89
all 10025
imp 10026 89
= 2150 1077
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 1075 10032
imp 10033 89
imp 10034 1132
imp 1069 10035
all 10036
all 10037
imp 10038 89
all 10039
imp 10040 89
imp 10027 10041
imp 911 10042
imp 308 10043
all 10044
all 10045
spec 1145 127 1976
spec 10046 112 10047
spec 10023 17 10048
spec 10008 1 10049
mp 308 10050 1976
mp 9945 10051 1976
= 1661 9946
imp 10053 89
all 10054
imp 10055 89
= 3031 9960
imp 10057 89
all 10058
imp 10059 89
imp 9965 3035
imp 10060 10061
= 3225 17
imp 10063 89
all 10064
imp 10065 89
imp 108 10012
imp 10066 10067
all 10068
spec 125 127 1976
spec 10069 4237 10070
spec 10062 1 10071
= 4237 4237
spec 10054 5 1976
refl 4237
law 10075
mp 10073 10074 10076
intro 10077
mp 10056 10072 10078
mp 9951 10079 1976
mp 3045 10052 10080
imp 9233 251
imp 1605 10082
all 10083
all 10084
imp 10085 89
imp 1926 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
* 531 112
s 10095
= 563 10096
imp 10097 89
all 10098
imp 10099 89
* 1 10096
+ 10101 127
= 5 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 10100 10107
imp 10108 89
= 127 8861
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 8859 10114
imp 10115 89
= 112 8861
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 8859 10121
imp 10122 89
imp 10116 10123
imp 510 10124
all 10125
all 10126
imp 10127 89
imp 10109 10128
imp 10129 89
imp 10130 89
all 10131
imp 1716 993
imp 308 10133
all 10134
imp 2230 1055
imp 308 10136
all 10137
* 748 127
s 10139
= 169 10140
imp 10141 89
all 10142
imp 10143 89
* 1 10140
+ 10145 17
= 5 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10144 10151
imp 10152 89
= 252 1077
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 1075 10158
imp 10159 89
imp 10160 1091
imp 1605 10161
all 10162
all 10163
imp 10164 89
imp 10153 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 451 10170
imp 10138 10171
imp 499 10172
imp 451 949
imp 308 10174
all 10175
= 5 9780
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 9778 10181
imp 10182 89
= 395 1154
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 1152 10188
imp 10189 89
= 112 1154
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 1152 10195
imp 10196 89
imp 10190 10197
imp 1069 10198
all 10199
all 10200
imp 10201 89
imp 10183 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 562 10207
imp 10176 10208
imp 945 10209
all 10210
spec 1107 1 1976
spec 1106 5 10212
spec 10211 112 10213
spec 10173 17 10214
mp 387 10215 1976
mp 10135 10216 1976
= 9961 17
imp 10218 89
all 10219
imp 10220 89
= 113 9960
imp 10222 89
all 10223
imp 10224 89
+ 309 127
= 128 10226
imp 10227 89
all 10228
imp 10229 89
+ 10226 1
= 10231 5
imp 10232 89
all 10233
imp 10234 89
imp 10235 1117
imp 10230 10236
spec 3048 9946 3049
spec 10237 5 10238
+ 17 252
= 10240 9946
spec 10223 252 1976
spec 4276 252 4277
mp 10241 10242 10243
intro 10244
mp 10225 10239 10245
mp 10221 10246 1976
mp 117 10217 10247
imp 9256 251
imp 2032 10249
all 10250
all 10251
imp 10252 89
imp 2052 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
spec 10259 1 1976
imp 1193 10123
imp 510 10263
all 10264
all 10265
imp 10266 89
imp 10109 10267
imp 10268 89
spec 10089 17 1976
mp 10109 1976 1976
= 252 9160
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 9158 10276
imp 10277 89
= 127 9160
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 9158 10283
imp 10284 89
imp 10278 10285
imp 4753 10286
= 252 1154
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 1152 10292
imp 10293 89
imp 10190 10294
imp 2032 10295
all 10296
spec 10297 5 1976
spec 10287 1 10298
mp 510 10299 1976
* 329 511
s 10301
= 7 10302
imp 10303 89
all 10304
imp 10305 89
* 1 10302
+ 10307 5
= 1669 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10306 10313
imp 10314 89
imp 10315 10278
imp 4753 10316
imp 9256 10190
imp 2032 10318
all 10319
spec 10320 5 1976
spec 10317 1 10321
mp 510 10322 1976
mp 1193 10323 1976
mp 10116 10300 10324
intro 10325
intro 10326
gen 10327
gen 10328
mp 10266 10271 10329
intro 10330
mp 10269 10270 10331
intro 10332
mp 10091 10262 10333
intro 10334
intro 10335
mp 10127 1976 1976
intro 10337
intro 10338
mp 10129 1976 10339
intro 10340
dne 10341
mp 10127 10336 10342
intro 10343
intro 10271
intro 10345
mp 10129 1976 10346
intro 10347
dne 10348
mp 10109 10344 10349
intro 10350
mp 10130 10351 1976
mp 10261 1976 10352
intro 10353
gen 10354
mp 10132 10248 10355
intro 10356
dne 10357
mp 10094 1976 10358
intro 10359
gen 10360
mp 9995 10081 10361
intro 10362
dne 10363
intro 10364
mp 9951 1976 1976
intro 10366
intro 10367
mp 9953 1976 10368
intro 10369
dne 10370
mp 9951 10365 10371
intro 10372
mp 9945 1976 1976
intro 10374
intro 10375
mp 9953 1976 10376
intro 10377
dne 10378
mp 9945 10373 10379
intro 10380
mp 9954 1976 1976
intro 10382
intro 10383
mp 9956 1976 10384
intro 10385
dne 10386
mp 9954 10381 10387
intro 10388
mp 308 1976 1976
intro 10390
intro 10391
mp 9956 1976 10392
intro 10393
dne 10394
mp 308 10389 10395
intro 10396
mp 9957 10397 1976
mp 9989 1976 10398
intro 10399
gen 10400
mp 9959 9976 10401
intro 10402
dne 10403
gen 10404
gen 10405
gen 10406
gen 10407
mp 1178 9942 10408
intro 10409
imp 1161 10123
imp 4236 10411
all 10412
all 10413
imp 10414 89
all 10415
imp 10416 89
imp 451 10417
all 10418
= 25 17
imp 10420 89
all 10421
imp 10422 89
spec 10418 5 1976
spec 92 5 1976
mp 10423 10424 10425
intro 10426
= 169 420
imp 10428 89
all 10429
imp 10430 89
imp 10431 10411
all 10432
all 10433
imp 10434 89
all 10435
imp 10436 89
imp 1000 10437
imp 10418 10438
all 10439
= 2 17
imp 10441 89
all 10442
imp 10443 89
imp 236 1133
all 10445
all 10446
imp 10447 89
all 10448
imp 10449 89
imp 10444 10450
ind 10418
= 0 244
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 242 10457
imp 10458 89
imp 8868 10459
imp 236 10460
all 10461
all 10462
spec 10448 0 1976
= 169 17
imp 10465 89
all 10466
imp 10467 89
spec 181 5 1976
= 330 0
imp 10470 89
all 10471
imp 10472 89
imp 97 4082
imp 10473 10474
= 563 17
imp 10476 89
all 10477
imp 10478 89
imp 108 1746
imp 10479 10480
all 10481
spec 125 6 1976
spec 10482 0 10483
spec 10475 5 10484
mp 236 10485 1976
spec 97 5 1976
mp 10444 10486 10487
mp 10468 10469 10488
intro 10489
dne 10490
intro 10491
intro 10492
gen 10493
gen 10494
mp 10463 10464 10495
intro 10496
intro 10497
mp 10451 10452 10498
mp 451 1976 1976
= 169 531
imp 10501 89
all 10502
imp 10503 89
imp 1193 1091
imp 10504 10505
all 10506
all 10507
imp 10508 89
all 10509
imp 10510 89
imp 9167 89
all 10512
imp 1161 89
all 10514
imp 10515 89
= 511 244
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 242 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
all 10526
spec 746 252 1976
spec 10527 127 10528
spec 10516 5 10529
imp 9233 10197
imp 752 10531
all 10532
all 10533
imp 10534 89
all 10535
imp 10536 89
* 420 252
s 10538
= 169 10539
imp 10540 89
all 10541
imp 10542 89
* 1 10539
+ 10544 17
= 5 10545
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 10543 10550
imp 10551 89
imp 10294 10197
imp 399 10553
all 10554
all 10555
imp 10556 89
imp 10552 10557
imp 10558 89
imp 10559 89
all 10560
= 59 395
imp 10562 89
all 10563
imp 10564 89
imp 1716 10565
imp 308 10566
all 10567
* 531 395
s 10569
= 169 10570
imp 10571 89
all 10572
imp 10573 89
* 1 10570
+ 10575 17
= 5 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 10574 10581
imp 10582 89
= 395 1186
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 1184 10588
imp 10589 89
= 112 1186
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 1184 10595
imp 10596 89
imp 10590 10597
imp 510 10598
all 10599
all 10600
imp 10601 89
imp 10583 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 1716 10607
imp 10568 10608
imp 1647 10609
= 59 309
imp 10611 89
all 10612
imp 10613 89
imp 451 10614
imp 308 10615
all 10616
= 5 9752
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 9751 10622
imp 10623 89
= 309 9226
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 9224 10629
imp 10630 89
= 112 9226
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 9224 10636
imp 10637 89
imp 10631 10638
imp 1069 10639
all 10640
all 10641
imp 10642 89
imp 10624 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 2230 10648
imp 10617 10649
imp 2259 10650
all 10651
= 400 1077
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 1075 10657
imp 10658 89
imp 10659 1091
imp 1069 10660
all 10661
all 10662
imp 10663 89
imp 1065 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 451 10669
imp 1058 10670
imp 499 10671
all 10672
all 10673
spec 1107 5 1976
spec 10674 112 10675
spec 10652 17 10676
spec 10610 1 10677
mp 945 10678 1976
imp 2263 10565
imp 308 10680
spec 10681 1 1976
mp 308 10682 1976
imp 3045 108
imp 3286 10684
spec 124 112 8734
spec 10685 252 10686
mp 562 10687 1976
mp 3030 10688 1976
mp 2230 10683 10689
intro 10690
intro 10691
gen 10692
mp 952 10679 10693
= 3225 127
imp 10695 89
all 10696
imp 10697 89
imp 10027 108
imp 9373 10699
spec 124 395 8734
spec 10700 112 10701
* 420 309
s 10703
= 7 10704
imp 10705 89
all 10706
imp 10707 89
* 1 10704
+ 10709 5
= 400 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 10708 10715
imp 10716 89
imp 10717 2705
imp 1193 2758
all 10719
= 8 1669
imp 10721 89
all 10722
imp 10723 89
imp 9740 10724
all 10725
all 10726
spec 1112 395 1976
spec 10727 252 10728
spec 10720 17 10729
spec 10718 1 10730
mp 9167 10731 1976
mp 2263 10702 10732
mp 10698 10733 1976
mp 562 10694 10734
imp 9256 10597
imp 6124 10736
all 10737
all 10738
imp 10739 89
all 10740
imp 10741 89
spec 10740 1 1976
= 5 252
imp 10744 89
= 330 309
imp 10746 89
all 10747
imp 10748 89
= 395 9878
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 9877 10754
imp 10755 89
= 127 9878
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 9877 10761
imp 10762 89
imp 10756 10763
imp 10749 10764
= 252 9226
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 9224 10770
imp 10771 89
imp 10631 10772
imp 1605 10773
all 10774
spec 10775 5 1976
spec 10765 1 10776
mp 399 10777 1976
* 329 1669
s 10779
= 7 10780
imp 10781 89
all 10782
imp 10783 89
* 1 10780
+ 10785 5
= 2150 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10784 10791
imp 10792 89
imp 10793 10756
imp 10749 10794
imp 9280 10631
imp 1605 10796
all 10797
spec 10798 5 1976
spec 10795 1 10799
mp 399 10800 1976
mp 9233 10801 1976
mp 10294 10778 10802
intro 10803
spec 9375 252 9376
spec 9382 252 9383
mp 752 10806 1976
mp 3063 10805 10807
mp 10745 10808 1976
mp 399 10804 10809
mp 10197 1976 10810
intro 10811
* 6 400
s 10813
= 169 10814
imp 10815 89
all 10816
imp 10817 89
* 1 10814
+ 10819 17
= 127 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10818 10825
imp 10826 89
subst 1406 5 252 1976 6276
* 748 511
s 10829
= 7 10830
imp 10831 89
all 10832
imp 10833 89
* 1 10830
+ 10835 5
= 1669 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10834 10841
imp 10842 89
* 2037 400
s 10844
= 7 10845
imp 10846 89
all 10847
imp 10848 89
* 1 10845
+ 10850 5
= 127 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10849 10856
imp 10857 89
= 563 10830
imp 10859 89
all 10860
imp 10861 89
+ 10835 127
= 1669 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10862 10868
imp 10869 89
* 2037 1669
s 10871
= 1717 10872
imp 10873 89
all 10874
imp 10875 89
* 1 10872
+ 10877 252
= 2150 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 10876 10883
imp 10884 89
= 7 10872
imp 10886 89
all 10887
imp 10888 89
+ 10877 5
= 2150 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10889 10895
imp 10896 89
imp 10897 4155
imp 10885 10898
* 2100 2150
s 10900
= 169 10901
imp 10902 89
all 10903
imp 10904 89
* 1 10901
+ 10906 17
= 3231 10907
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10905 10912
imp 10913 89
= 7 10901
imp 10915 89
all 10916
imp 10917 89
+ 10906 5
= 3231 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10918 10924
imp 10925 89
imp 10926 104
imp 10914 10927
all 10928
* 329 3231
s 10930
= 169 10931
imp 10932 89
all 10933
imp 10934 89
* 1 10931
+ 10936 17
= 3318 10937
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 10935 10942
imp 10943 89
= 7 10931
imp 10945 89
all 10946
imp 10947 89
+ 10936 5
= 3318 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10948 10954
imp 10955 89
imp 10956 104
imp 10944 10957
all 10958
all 10959
= 3401 664
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 662 10965
imp 10966 89
= 3401 676
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 675 10972
imp 10973 89
imp 10974 104
imp 10967 10975
all 10976
all 10977
all 10978
spec 689 511 1976
spec 10979 400 10980
spec 10960 252 10981
spec 10929 112 10982
spec 10899 1 10983
mp 10870 10984 1976
mp 10843 10985 1976
subst 10858 112 1 10986 1976
intro 10987
* 6 1669
s 10989
= 169 10990
imp 10991 89
all 10992
imp 10993 89
* 1 10990
+ 10995 17
= 2150 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10994 11001
imp 11002 89
refl 252
law 11004
subst 4562 252 5 10828 11005
subst 11003 5 252 11006 1976
mp 10843 10988 11007
subst 10827 252 5 10828 11008
mp 10197 1976 11009
intro 11010
mp 10745 10812 11011
intro 11012
dne 11013
intro 11014
intro 11015
gen 11016
gen 11017
mp 10534 10743 11018
intro 11019
intro 11020
mp 10556 1976 1976
intro 11022
intro 11023
mp 10558 1976 11024
intro 11025
dne 11026
mp 10556 11021 11027
intro 11028
mp 10552 1976 1976
intro 11030
intro 11031
mp 10558 1976 11032
intro 11033
dne 11034
mp 10552 11029 11035
intro 11036
mp 10559 11037 1976
mp 10742 1976 11038
intro 11039
gen 11040
mp 10561 10735 11041
intro 11042
dne 11043
mp 10537 1976 11044
intro 11045
gen 11046
mp 10513 10530 11047
intro 11048
dne 11049
mp 10511 1976 11050
intro 11051
gen 11052
mp 10416 10500 11053
intro 11054
dne 11055
intro 11056
= 25 168
imp 11058 89
all 11059
imp 11060 89
imp 186 108
imp 11061 11062
spec 124 193 8734
spec 11063 17 11064
spec 102 1 1976
mp 102 11065 11066
mp 1000 11067 1976
mp 451 11057 11068
intro 11069
intro 11070
gen 11071
mp 10440 10499 11072
mp 10419 10427 11073
intro 11074
intro 11075
intro 11076
gen 11077
gen 11078
gen 11079
gen 11080
mp 1146 10410 11081
intro 11082
mp 248 1976 1976
intro 11084
intro 11085
mp 250 1976 11086
intro 11087
dne 11088
+ 5 243
= 11090 127
spec 3284 243 1976
* 5 658
+ 17 11093
= 11094 1
subst 4533 127 244 1976 3117
spec 4298 243 4299
subst 11095 244 127 11096 11097
mp 11091 11092 11098
intro 11099
mp 3286 1976 11100
intro 11101
gen 11102
mp 247 11089 11103
intro 11104
dne 11105
intro 11106
gen 11107
gen 11108
gen 11109
gen 11110
mp 1113 11083 11111
intro 11112
s 7470
* 11114 1
* 10539 17
s 11116
= 11115 11117
imp 11118 89
all 11119
imp 11120 89
imp 1360 11121
all 11122
imp 11123 89
all 11124
imp 204 949
imp 308 11126
all 11127
* 6 395
s 11129
* 11130 1
* 9154 17
s 11132
= 11131 11133
imp 11134 89
all 11135
imp 11136 89
imp 1000 11137
all 11138
imp 11139 89
all 11140
imp 11141 89
imp 11128 11142
imp 945 11143
spec 1017 17 1976
spec 11144 5 11145
mp 499 11146 1976
mp 1058 11147 1976
= 330 10539
imp 11149 89
all 11150
imp 11151 89
+ 10544 112
= 5 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 11152 11158
imp 11159 89
imp 1161 10197
imp 399 11161
all 11162
all 11163
imp 11164 89
imp 11160 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
* 658 5
s 11171
* 657 252
+ 11173 17
* 11172 11174
+ 252 11175
= 11176 664
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 662 11181
imp 11182 89
* 10570 112
s 11184
* 10569 309
+ 11186 127
* 11185 11187
+ 309 11188
= 11189 1077
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 1075 11194
imp 11195 89
imp 1084 11196
imp 1069 11197
all 11198
all 11199
imp 11200 89
imp 11183 11201
imp 11202 89
s 643
* 237 127
+ 11205 5
* 11204 11206
+ 127 11207
spec 11168 11208 1976
= 25 657
imp 11210 89
all 11211
imp 11212 89
imp 121 9381
spec 175 5 1976
spec 11214 237 11215
= 128 657
imp 11217 89
all 11218
imp 11219 89
= 25 127
imp 11221 89
all 11222
imp 11223 89
imp 3045 121
imp 2983 11225
spec 3669 112 3670
spec 11226 237 11227
mp 11224 11228 1976
+ 9043 1
= 11230 657
imp 11231 89
all 11232
imp 11233 89
= 128 9043
imp 11235 89
all 11236
imp 11237 89
* 51 252
= 1661 11239
imp 11240 89
all 11241
imp 11242 89
+ 11239 1
= 11244 5
imp 11245 89
all 11246
imp 11247 89
imp 11248 3045
imp 11243 11249
= 3031 17
imp 11251 89
all 11252
imp 11253 89
imp 108 3035
imp 11254 11255
all 11256
spec 125 112 1976
spec 11257 2510 11258
spec 11250 237 11259
= 112 2510
imp 4155 3045
spec 110 112 1976
spec 11262 2510 11263
= 1 9043
spec 56 112 1976
refl 2510
law 11267
subst 11265 2510 112 11266 11268
mp 11261 11264 11269
mp 11238 11260 11270
= 11244 421
imp 11272 89
all 11273
imp 11274 89
imp 3045 11275
imp 7356 11276
= 304 531
imp 11278 89
all 11279
imp 11280 89
+ 2508 1
= 11282 532
imp 11283 89
all 11284
imp 11285 89
imp 108 11286
imp 11281 11287
all 11288
= 11282 148
imp 11290 89
all 11291
imp 11292 89
imp 108 11293
imp 499 11294
all 11295
all 11296
spec 157 51 1976
spec 11297 168 11298
spec 11289 112 11299
spec 11277 112 11300
spec 483 17 1976
mp 7352 11301 11302
mp 3055 11303 3107
mp 11234 11271 11304
mp 11220 11229 11305
mp 11213 11216 11306
mp 662 1976 11307
* 1 11206
+ 11309 127
* 11310 238
+ 11311 5
= 11208 11312
spec 11178 11310 1976
s 1032
* 11315 11174
+ 252 11316
* 1 11174
+ 11318 252
* 11319 658
+ 11320 17
= 11317 11321
* 10539 1
s 11323
* 10538 395
+ 11325 5
* 11324 11326
+ 395 11327
* 1 11326
+ 11329 395
* 11330 10539
+ 11331 5
= 11328 11332
all 11333
* 10570 1
s 11335
* 10569 17
+ 11337 5
* 11336 11338
+ 17 11339
* 1 11338
+ 11341 17
* 11342 10570
+ 11343 5
= 11340 11344
all 11345
all 11346
spec 1030 237 1976
spec 11347 127 11348
spec 11334 5 11349
spec 11322 1 11350
mp 11313 11314 11351
intro 11352
mp 11180 11308 11353
intro 11354
mp 11183 1976 11355
* 1071 1
= 11357 11188
imp 11358 89
all 11359
imp 11360 89
* 9715 1
= 11362 5
imp 11363 89
all 11364
imp 11365 89
+ 400 5
= 11367 9752
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 9751 11372
imp 11373 89
imp 11366 11374
imp 9759 11375
+ 11325 112
* 11117 11377
= 169 9761
imp 11379 89
all 11380
imp 11381 89
+ 9766 17
= 511 11383
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 11382 11388
imp 11389 89
* 9761 1
= 11391 5
imp 11392 89
all 11393
imp 11394 89
+ 511 5
= 11396 11383
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 11382 11401
imp 11402 89
imp 11395 11403
imp 11390 11404
all 11405
= 169 10302
imp 11407 89
all 11408
imp 11409 89
+ 10307 17
= 1669 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11410 11416
imp 11417 89
* 10302 1
= 11419 5
imp 11420 89
all 11421
imp 11422 89
+ 1669 5
= 11424 11411
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11410 11429
imp 11430 89
imp 11423 11431
imp 11418 11432
all 11433
all 11434
= 2150 664
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 662 11440
imp 11441 89
+ 2150 5
= 11443 664
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 662 11448
imp 11449 89
imp 1036 11450
imp 11442 11451
all 11452
all 11453
all 11454
spec 1050 395 1976
spec 11455 252 11456
spec 11435 5 11457
spec 11406 1 11458
spec 11376 11378 11459
mp 1084 11460 1976
= 11357 11185
imp 11462 89
all 11463
imp 11464 89
* 748 309
s 11466
* 11467 127
s 11468
= 11362 11469
imp 11470 89
all 11471
imp 11472 89
* 11469 5
= 11362 11474
imp 11475 89
all 11476
imp 11477 89
imp 11473 11478
= 11391 17
imp 11480 89
all 11481
imp 11482 89
= 11391 69
imp 11484 89
all 11485
imp 11486 89
imp 11483 11487
all 11488
spec 893 11114 1976
spec 11489 11117 11490
spec 11479 11377 11491
* 6 309
s 11493
* 11494 1
= 11495 11469
imp 11496 89
all 11497
imp 11498 89
imp 2133 11499
spec 11500 5 1976
mp 1069 11501 1976
mp 11465 11492 11502
mp 11361 11461 11503
intro 11504
intro 11505
gen 11506
gen 11507
mp 11200 11356 11508
intro 11509
mp 11203 11209 11510
intro 11511
mp 11170 1976 11512
intro 11513
gen 11514
mp 11125 11148 11515
intro 11516
dne 11517
intro 11518
intro 11519
intro 11520
gen 11521
gen 11522
gen 11523
gen 11524
mp 1108 11113 11525
intro 11526
mp 662 1976 1976
intro 11528
intro 11529
mp 670 1976 11530
intro 11531
dne 11532
mp 662 1976 11533
mp 668 1976 1976
intro 11535
intro 11536
mp 670 1976 11537
intro 11538
dne 11539
+ 395 17
= 11541 11153
imp 11542 89
all 11543
imp 11544 89
= 11323 17
imp 11546 89
all 11547
+ 309 112
+ 10575 127
= 11549 11550
imp 11551 89
all 11552
imp 11553 89
* 8 10539
+ 11555 112
= 11541 11556
spec 11552 8 1976
* 18 10570
+ 11559 127
= 4275 11560
* 5 10539
+ 11562 112
= 1 309
refl 395
law 11565
subst 11564 395 11563 1976 11566
* 17 10570
+ 11568 127
+ 11569 1
= 11570 11560
* 10570 5
= 1 11572
refl 11323
law 11574
subst 11573 11323 17 1976 11575
subst 1387 17 11323 11576 6900
+ 11569 11572
= 11578 1
* 127 252
* 1 11580
* 5 11580
+ 253 112
+ 11582 11583
+ 5 11584
+ 5061 11585
+ 11581 11586
+ 1 11587
= 1 11560
= 11560 1
+ 11582 253
+ 5 11591
+ 5061 11592
+ 11581 11593
+ 1 11594
+ 11595 112
* 252 395
* 5 11597
* 17 11597
+ 11599 6891
+ 17 11600
+ 691 11601
+ 11598 11602
+ 5 11603
+ 11604 127
= 11605 1
+ 11594 112
+ 1 11607
+ 11603 127
+ 5 11609
= 11610 8
= 11609 1
+ 11593 112
+ 11581 11613
+ 11602 127
+ 11598 11615
+ 11598 1
= 11616 11617
= 11615 1
+ 11592 112
+ 5061 11620
+ 11601 127
+ 691 11622
= 11623 5044
= 11622 1
+ 11591 112
+ 5 11626
+ 11600 127
+ 17 11628
= 11629 25
+ 11600 1
+ 6891 1
+ 11599 11632
= 11631 11633
* 395 309
* 112 11635
+ 11636 5
+ 11637 1
+ 11636 8
= 11638 11639
all 11640
spec 23 11582 1976
spec 11641 253 11642
spec 11634 112 11643
refl 11627
law 11645
subst 11630 11626 11584 11644 11646
+ 11601 1
+ 17 11631
= 11648 11649
+ 112 8
= 159 11651
all 11652
spec 23 5 1976
spec 11653 11591 11654
spec 11650 112 11655
subst 11625 11627 11585 11647 11656
refl 11621
law 11658
subst 11624 11620 11585 11657 11659
+ 11602 1
+ 691 11648
= 11661 11662
+ 5049 5
+ 11664 1
+ 5049 8
= 11665 11666
all 11667
spec 23 5061 1976
spec 11668 11592 11669
spec 11663 112 11670
subst 11619 11621 11586 11660 11671
refl 11614
law 11673
subst 11618 11613 11586 11672 11674
+ 11603 1
+ 11598 11661
= 11676 11677
* 17 11635
+ 11679 5
+ 11680 1
+ 11679 8
= 11681 11682
all 11683
spec 23 11581 1976
spec 11684 11593 11685
spec 11678 112 11686
subst 11612 11614 11587 11675 11687
refl 11608
law 11689
subst 11611 11607 11587 11688 11690
+ 11604 1
+ 5 11676
= 11692 11693
spec 23 1 1976
spec 22 11594 11695
spec 11694 112 11696
subst 11606 11608 11588 11691 11697
= 11560 7511
= 11559 1
+ 11580 252
+ 51 11701
* 13 11702
+ 5 17
+ 11597 395
+ 51 11705
* 11704 11706
= 11707 1
+ 11581 5061
+ 1 11709
+ 11710 11592
+ 11598 691
+ 5 11712
+ 11713 11601
= 11714 1
+ 11709 11592
+ 1 11716
+ 11712 11601
+ 5 11718
= 11719 8
+ 11712 1
+ 11598 5044
= 11721 11722
spec 11684 5061 11685
spec 11723 11592 11724
refl 11717
law 11726
subst 11720 11716 11594 11725 11727
+ 11713 1
+ 5 11721
= 11729 11730
spec 22 11709 11695
spec 11731 11592 11732
subst 11715 11717 11595 11728 11733
* 1 11702
* 5 11702
+ 11735 11736
* 5 11706
* 17 11706
+ 11738 11739
= 11740 1
+ 11710 11736
+ 11713 11739
= 11743 11729
= 11739 1
* 5 51
* 5 11701
+ 11746 11747
* 17 11705
+ 2453 11749
= 11750 1
+ 5 11747
+ 17 11749
= 11753 25
+ 11597 1
* 17 11755
+ 11599 70
= 11756 11757
* 112 8
+ 148 882
= 11759 11760
all 11761
spec 74 5 1976
spec 11762 11580 11763
spec 11758 252 11764
refl 11752
law 11766
subst 11754 11747 11591 11765 11767
+ 1 11749
= 11750 11769
refl 11748
law 11771
subst 11770 11746 5 6071 11772
subst 11751 11752 11592 11768 11773
* 17 304
+ 2453 70
= 11775 11776
spec 11762 51 11763
spec 11777 11701 11778
subst 11745 11748 11592 11774 11779
refl 11742
law 11781
subst 11744 11736 11592 11780 11782
+ 1 11739
= 11740 11784
= 11738 1
* 1 11701
+ 52 11787
* 5 11705
+ 11746 11789
= 11790 1
+ 1 11787
+ 5 11789
= 11793 8
* 5 11755
+ 11598 59
= 11795 11796
spec 74 1 1976
spec 73 11580 11798
spec 11797 252 11799
refl 11792
law 11801
subst 11794 11787 11709 11800 11802
+ 1 11789
= 11790 11804
spec 53 1 1976
refl 11788
law 11807
subst 11805 52 1 11806 11808
subst 11791 11792 11710 11803 11809
* 5 304
+ 11746 59
= 11811 11812
spec 73 51 11798
spec 11813 11701 11814
subst 11786 11788 11710 11810 11815
refl 11737
law 11817
subst 11785 11735 11710 11816 11818
subst 11741 11742 11711 11783 11819
* 11704 1
+ 59 70
= 11821 11822
spec 80 1 1976
spec 79 5 11824
spec 11823 11702 11825
subst 11708 11737 11711 11820 11826
subst 11708 11711 11595 11734 11827
* 13 10539
* 11704 10570
= 11830 11821
= 10570 1
+ 11701 51
+ 11705 51
= 11834 1
+ 51 252
+ 11580 11836
+ 11597 304
+ 51 11755
= 11838 11839
+ 11635 8
+ 11635 1
+ 5 11842
= 11841 11843
all 11844
spec 34 11580 1976
spec 11845 51 11846
spec 11840 252 11847
+ 11580 6420
+ 395 51
+ 11597 11850
= 11851 11755
+ 1 395
= 3031 11853
spec 15 252 1976
spec 11854 51 11855
refl 11849
law 11857
subst 11852 6420 11836 11856 11858
+ 11705 1
+ 11597 3031
= 11860 11861
+ 11635 5
+ 11863 1
= 11864 11841
all 11865
spec 23 11580 1976
spec 11866 252 11867
spec 11862 51 11868
subst 11835 11849 11837 11859 11869
subst 11835 11837 11702 11848 11870
s 11701
= 1 11834
+ 11701 0
s 11874
+ 11705 0
s 11876
= 11877 193
add0 11701
law 11879
refl 11875
law 11881
subst 11878 11874 11701 11880 11882
addS 11701 0
law 11884
subst 11835 11875 11872 11883 11885
refl 11833
law 11887
subst 11873 11833 11872 11886 11888
= 10570 193
= 10569 1
* 6406 252
* 11836 395
= 11893 1
+ 252 11580
spec 11854 11580 11855
+ 11239 11580
* 51 395
+ 11898 11597
+ 1 11597
= 11899 11900
spec 56 252 1976
refl 11897
law 11903
subst 11901 11239 252 11902 11904
* 11836 1
+ 55 4535
= 11906 11907
spec 2533 127 2534
spec 11908 252 11909
subst 11894 11897 11895 11905 11910
subst 11894 11895 11701 11896 11911
= 10569 6156
= 531 1
= 1 6420
= 6420 1
+ 127 0
s 11917
= 5996 193
add0 127
law 11920
refl 11918
law 11922
subst 11919 11917 127 11921 11923
addS 127 0
law 11925
subst 11916 11918 420 11924 11926
refl 6418
law 11928
subst 11915 6418 420 11927 11929
subst 11914 6418 6406 6423 11930
refl 10538
law 11932
subst 11913 420 6406 11931 11933
subst 11891 11892 11701 11912 11934
refl 10539
law 11936
subst 11890 10538 11701 11935 11937
subst 11832 11872 11833 11889 11938
subst 11832 11833 11702 11871 11939
refl 11829
law 11941
subst 11831 10539 11702 11940 11942
= 11559 10575
spec 4298 1 4299
refl 11555
law 11946
subst 11944 8 13 11945 11947
subst 11700 11829 11703 11943 11948
subst 11700 11703 11595 11828 11949
refl 11556
law 11951
subst 11699 11555 11595 11950 11952
subst 11590 11596 11588 11698 11953
subst 11589 11556 11588 11954 11952
+ 11585 11710
+ 6891 127
+ 11599 11957
+ 17 11958
+ 11959 11713
= 11960 1
+ 5061 11584
+ 11581 11962
+ 1 11963
+ 5 11964
+ 691 11958
+ 11598 11966
+ 5 11967
+ 17 11968
= 11969 1
+ 5 11963
+ 1 11971
+ 17 11967
+ 5 11973
= 11974 8
= 11973 1
+ 5 11962
+ 11581 11977
+ 17 11966
+ 11598 11979
= 11980 11617
+ 17 5044
+ 691 25
= 11982 11983
+ 5 113
= 11651 11985
all 11986
spec 34 5 1976
spec 11987 5061 11988
spec 11984 11584 11989
refl 11978
law 11991
subst 11981 11977 11586 11990 11992
+ 17 11617
+ 11598 25
= 11994 11995
spec 11987 11581 11988
spec 11996 11962 11997
subst 11976 11978 11587 11993 11998
refl 11972
law 12000
subst 11975 11971 11587 11999 12001
spec 11987 1 11988
spec 32 11963 12003
subst 11970 11972 11588 12002 12004
+ 11584 11710
+ 5 12006
+ 11958 11713
+ 17 12008
= 12009 25
= 12008 1
+ 5061 11583
+ 11581 12012
+ 1 12013
+ 11582 12014
+ 691 11957
+ 11598 12016
+ 5 12017
+ 11599 12018
= 12019 1
+ 11582 12013
+ 1 12021
+ 11599 12017
+ 5 12023
= 12024 8
= 12023 1
+ 11582 12012
+ 11581 12027
+ 11599 12016
+ 11598 12029
= 12030 11617
+ 11599 5044
+ 11599 1
+ 691 12033
= 12032 12034
+ 11636 1
+ 5 12036
= 11639 12037
all 12038
spec 34 11582 1976
spec 12039 5061 12040
spec 12035 11583 12041
refl 12028
law 12043
subst 12031 12027 11962 12042 12044
+ 11599 11617
+ 11598 12033
= 12046 12047
spec 12039 11581 12040
spec 12048 12012 12049
subst 12026 12028 11963 12045 12050
refl 12022
law 12052
subst 12025 12021 11963 12051 12053
+ 11599 8
+ 5 12033
= 12055 12056
spec 12039 1 12040
spec 12057 12013 12058
subst 12020 12022 11964 12054 12059
+ 11583 11710
+ 11582 12061
+ 11957 11713
+ 11599 12063
= 12064 12033
= 12063 1
+ 5061 112
+ 11581 12067
+ 1 12068
+ 253 12069
+ 691 127
+ 11598 12071
+ 5 12072
+ 6891 12073
= 12074 1
+ 253 12068
+ 1 12076
+ 6891 12072
+ 5 12078
= 12079 8
= 12078 1
+ 253 12067
+ 11581 12082
+ 6891 12071
+ 11598 12084
= 12085 11617
+ 6891 5044
+ 691 11632
= 12087 12088
+ 7945 8
+ 7945 1
+ 5 12091
= 12090 12092
all 12093
spec 34 253 1976
spec 12094 5061 12095
spec 12089 112 12096
refl 12083
law 12098
subst 12086 12082 12012 12097 12099
+ 6891 11617
+ 11598 11632
= 12101 12102
spec 12094 11581 12095
spec 12103 12067 12104
subst 12081 12083 12013 12100 12105
refl 12077
law 12107
subst 12080 12076 12013 12106 12108
+ 6891 8
+ 5 11632
= 12110 12111
spec 12094 1 12095
spec 12112 12068 12113
subst 12075 12077 12014 12109 12114
+ 112 11710
+ 253 12116
+ 127 11713
+ 6891 12118
= 12119 11632
= 12118 1
+ 112 11709
+ 1 12122
+ 127 11712
+ 5 12124
= 12125 8
= 12124 1
+ 112 5061
+ 11581 12128
+ 127 691
+ 11598 12130
= 12131 11617
= 128 7511
spec 15 112 1976
spec 12133 5061 12134
refl 12129
law 12136
subst 12132 12128 12067 12135 12137
+ 127 11617
+ 11598 128
= 12139 12140
+ 252 8
+ 5 1661
= 12142 12143
all 12144
spec 34 112 1976
spec 12145 11581 12146
spec 12141 5061 12147
subst 12127 12129 12068 12138 12148
refl 12123
law 12150
subst 12126 12122 12068 12149 12151
spec 12145 1 12146
spec 6413 11709 12153
subst 12121 12123 12069 12152 12154
refl 12117
law 12156
subst 12120 12116 12069 12155 12157
+ 11957 1
+ 6891 128
= 12159 12160
+ 7945 5
+ 12162 1
= 12163 12090
all 12164
spec 23 253 1976
spec 12165 112 12166
spec 12161 11710 12167
subst 12066 12117 12070 12158 12168
subst 12066 12070 12014 12115 12169
refl 12062
law 12171
subst 12065 12061 12014 12170 12172
+ 11958 1
+ 11599 12159
= 12174 12175
spec 11641 11583 11642
spec 12176 11710 12177
subst 12011 12062 12015 12173 12178
subst 12011 12015 11964 12060 12179
refl 12007
law 12181
subst 12010 12006 11964 12180 12182
+ 11959 1
+ 17 12174
= 12184 12185
spec 11653 11584 11654
spec 12186 11710 12187
subst 11961 12007 11965 12183 12188
subst 11961 11965 11588 12005 12189
+ 11585 11323
+ 11959 11572
= 12192 12184
= 11572 1
* 11702 1
* 11706 5
= 12196 1
* 11701 1
+ 55 12198
* 11705 5
+ 218 12200
= 12201 1
+ 1 12198
+ 5 12200
= 12204 8
= 12200 1
* 11580 1
+ 12207 4535
* 11597 5
+ 12209 4737
= 12210 1
+ 11581 4535
+ 11598 4737
= 12213 11617
* 395 1
= 12215 6156
spec 66 252 1976
spec 12216 1 12217
refl 12212
law 12219
subst 12214 4535 5061 12218 12220
+ 1 4737
= 12210 12222
= 12209 1
* 127 5061
* 252 691
= 12226 1
* 6292 252
* 253 1
* 5 4535
= 12229 12230
spec 85 127 6288
spec 12231 252 12232
* 2475 252
* 2908 395
= 12235 6156
= 4535 5061
spec 66 127 1976
spec 12237 1 12238
refl 12234
law 12240
subst 12236 2475 6292 12239 12241
= 1 12235
* 4737 1
* 395 59
= 12244 12245
all 12246
spec 86 127 1976
spec 12247 1 12248
spec 6305 252 12249
subst 12243 12234 12225 12250 12241
subst 12227 12234 12228 12242 12251
subst 12227 12228 11581 12233 12252
* 127 4535
* 252 4737
= 12255 4535
refl 12254
law 12257
subst 12256 4535 5061 12218 12258
* 11597 1
* 252 12215
= 12260 12261
spec 12247 252 12248
spec 12262 1 12263
subst 12224 12254 12225 12259 12264
subst 12224 12225 11581 12253 12265
refl 12208
law 12267
subst 12223 12207 11581 12266 12268
subst 12211 12212 11709 12221 12269
* 11705 1
+ 12260 12215
= 12271 12272
* 11863 1
* 11635 1
+ 12275 59
= 12274 12276
all 12277
spec 80 11580 1976
spec 12278 252 12279
spec 12273 1 12280
subst 12206 12208 11709 12270 12281
refl 12203
law 12283
subst 12205 12198 11709 12282 12284
+ 1 12200
= 12201 12286
spec 56 1 1976
refl 12199
law 12289
subst 12287 55 1 12288 12290
subst 12202 12203 11710 12285 12291
* 11706 1
+ 55 12271
= 12293 12294
spec 2533 11701 2534
spec 12295 1 12296
subst 12197 12199 11710 12292 12297
= 11572 64
subst 12299 10539 11702 11940 11575
subst 12194 12195 11710 12298 12300
refl 12191
law 12302
subst 12193 11323 11710 12301 12303
+ 1 11572
= 11578 12305
= 11569 1
= 11569 7511
= 11568 1
= 11568 70
refl 11562
law 12311
subst 12310 10539 11702 11940 12312
subst 12309 11736 11592 11780 12313
refl 11563
law 12315
subst 12308 11562 11592 12314 12316
subst 12307 11620 11585 11657 12317
+ 11563 11323
refl 12319
law 12320
subst 12306 11563 11585 12318 12321
subst 11579 12191 11956 12304 12322
subst 11579 11956 11588 12190 12323
subst 11579 11588 11556 11955 12324
subst 11571 11323 17 11577 12325
subst 11561 11563 395 11567 12326
mp 11557 11558 12327
intro 12328
mp 11554 1976 12329
intro 12330
gen 12331
mp 11548 1976 12332
intro 12333
dne 12334
mp 11545 1976 12335
intro 12336
gen 12337
mp 667 11540 12338
intro 12339
dne 12340
mp 1041 11534 12341
intro 12342
intro 12343
intro 12344
gen 12345
gen 12346
gen 12347
gen 12348
gen 12349
mp 1051 11527 12350
intro 12351
* 422 1430
+ 112 12353
= 12354 1
* 1 355
* 1 4168
* 112 112
* 17 12358
* 1 12359
+ 17 4168
+ 5 12361
+ 12360 12362
+ 12357 12363
+ 12356 12364
+ 64 12365
* 5 1430
+ 12367 112
* 12368 420
+ 12369 17
= 1 12370
= 12370 1
+ 12360 12361
+ 12357 12373
+ 12356 12374
+ 64 12375
+ 12376 5
* 5 8894
* 112 127
* 5 12379
* 127 127
* 112 12381
* 5 12382
+ 112 12379
+ 12383 12384
+ 12380 12385
+ 12378 12386
+ 1307 12387
+ 12388 17
= 12389 1
+ 12375 5
+ 64 12391
+ 12387 17
+ 1307 12393
= 12394 4167
= 12393 1
+ 12374 5
+ 12356 12397
+ 12386 17
+ 12378 12399
+ 12378 1
= 12400 12401
= 12399 1
+ 12373 5
+ 12357 12404
+ 12385 17
+ 12380 12406
+ 12380 1
= 12407 12408
= 12406 1
+ 12361 5
+ 12360 12411
+ 12384 17
+ 12383 12413
+ 12383 1
= 12414 12415
= 12413 1
+ 5 4168
+ 17 12418
+ 112 25
+ 17 113
= 12420 12421
spec 6414 5 6415
spec 12422 4168 12423
+ 4168 5
+ 17 12425
+ 12379 17
+ 112 12427
= 12428 113
+ 12379 1
+ 1 12379
= 12430 12431
spec 15 4168 1976
spec 12432 5 12433
refl 12426
law 12435
subst 12429 12425 12418 12434 12436
+ 12384 1
+ 112 12430
= 12438 12439
spec 6432 4168 6433
spec 12440 5 12441
subst 12417 12426 12419 12437 12442
subst 12417 12419 12362 12424 12443
refl 12412
law 12445
subst 12416 12411 12362 12444 12446
+ 12385 1
+ 12383 12438
= 12448 12449
* 252 252
* 127 12451
* 17 12452
+ 12453 5
+ 12454 1
+ 12453 8
= 12455 12456
all 12457
spec 23 12360 1976
spec 12458 12361 12459
spec 12450 5 12460
subst 12410 12412 12363 12447 12461
refl 12405
law 12463
subst 12409 12404 12363 12462 12464
+ 12386 1
+ 12380 12448
= 12466 12467
* 17 11580
+ 12469 5
+ 12470 1
+ 12469 8
= 12471 12472
all 12473
spec 23 12357 1976
spec 12474 12373 12475
spec 12468 5 12476
subst 12403 12405 12364 12465 12477
refl 12398
law 12479
subst 12402 12397 12364 12478 12480
+ 12387 1
+ 12378 12466
= 12482 12483
* 17 1219
+ 12485 5
+ 12486 1
+ 12485 8
= 12487 12488
all 12489
spec 23 12356 1976
spec 12490 12374 12491
spec 12484 5 12492
subst 12396 12398 12365 12481 12493
refl 12392
law 12495
subst 12395 12391 12365 12494 12496
+ 12388 1
+ 1307 12482
= 12498 12499
+ 12425 1
+ 4168 8
= 12501 12502
all 12503
spec 23 64 1976
spec 12504 12375 12505
spec 12500 5 12506
subst 12390 12392 12366 12497 12507
= 12370 42
= 12369 1
+ 12357 17
+ 64 12511
* 12512 6355
+ 12380 112
+ 1307 12514
* 12515 6406
= 12516 1
+ 64 12356
+ 12518 12374
+ 1307 12378
+ 12520 1
+ 1307 12401
= 12521 12522
spec 12504 12356 12505
spec 12523 12374 12524
* 64 6355
* 12511 6355
+ 12526 12527
* 1307 6406
* 12514 6406
+ 12529 12530
= 12531 1
+ 12518 12527
+ 12520 12530
= 12534 12521
= 12530 1
+ 12357 12360
+ 12537 12361
+ 12380 12383
+ 12539 1
+ 12380 12415
= 12540 12541
spec 12474 12360 12475
spec 12542 12361 12543
* 12357 6355
* 17 6355
+ 12545 12546
* 12380 6406
* 112 6406
+ 12548 12549
= 12550 1
+ 12537 12546
+ 12539 12549
= 12553 12540
= 12549 1
+ 2453 4168
+ 2455 12379
= 12557 12431
refl 12556
law 12559
subst 12558 2453 17 2461 12560
spec 2473 112 2480
subst 12555 12556 12361 12561 12562
refl 12552
law 12564
subst 12554 12546 12361 12563 12565
+ 1 12549
= 12550 12567
= 12548 1
* 12357 51
* 12357 112
+ 12570 12571
* 12380 51
* 12380 127
+ 12573 12574
= 12575 1
+ 12357 12571
+ 12380 12574
= 12578 12408
= 12574 1
* 4168 112
* 1 12581
* 12379 127
* 5 12583
= 12584 59
* 12379 1
* 112 2475
= 12586 12587
all 6302
spec 86 17 1976
spec 12589 112 12590
spec 12588 112 12591
refl 12582
law 12593
subst 12585 12581 12359 12592 12594
* 12380 1
* 5 12586
= 12596 12597
spec 85 4168 6288
spec 12598 112 12599
subst 12580 12582 12360 12595 12600
refl 12577
law 12602
subst 12579 12571 12360 12601 12603
+ 1 12574
= 12575 12605
spec 53 12357 1976
refl 12572
law 12608
subst 12606 12570 12357 12607 12609
subst 12576 12577 12537 12604 12610
* 12380 304
+ 12573 12596
= 12612 12613
* 12469 8
* 12469 5
* 12469 1
+ 12616 12617
= 12615 12618
all 12619
spec 74 12357 1976
spec 12620 51 12621
spec 12614 112 12622
subst 12569 12572 12537 12611 12623
refl 12547
law 12625
subst 12568 12545 12537 12624 12626
subst 12551 12552 12538 12566 12627
* 12514 1
+ 12596 882
= 12629 12630
* 12470 1
+ 12617 59
= 12632 12633
all 12634
spec 80 12357 1976
spec 12635 17 12636
spec 12631 6355 12637
subst 12536 12547 12538 12628 12638
subst 12536 12538 12374 12544 12639
refl 12533
law 12641
subst 12535 12527 12374 12640 12642
+ 1 12530
= 12531 12644
= 12529 1
* 64 51
* 64 112
+ 12647 12648
* 1307 51
* 1307 127
+ 12650 12651
= 12652 1
+ 64 12648
+ 1307 12651
= 12655 4167
* 1307 1
* 5 70
= 12657 12658
spec 85 5 6288
spec 12659 112 12660
refl 12654
law 12662
subst 12656 12648 12356 12661 12663
+ 1 12651
= 12652 12665
spec 53 64 1976
refl 12649
law 12668
subst 12666 12647 64 12667 12669
subst 12653 12654 12518 12664 12670
* 1307 304
+ 12650 12657
= 12672 12673
* 4168 8
* 4168 5
* 4168 1
+ 12676 12677
= 12675 12678
all 12679
spec 74 64 1976
spec 12680 51 12681
spec 12674 112 12682
subst 12646 12649 12518 12671 12683
refl 12528
law 12685
subst 12645 12526 12518 12684 12686
subst 12532 12533 12519 12643 12687
* 12515 1
+ 12657 12629
= 12689 12690
* 12425 1
+ 12677 59
= 12692 12693
all 12694
spec 80 64 1976
spec 12695 12511 12696
spec 12691 6355 12697
subst 12517 12528 12519 12688 12698
subst 12517 12519 12376 12525 12699
* 12512 329
* 12515 420
= 12702 12689
spec 12133 51 12134
= 1 6418
= 6418 1
= 11918 193
add0 112
law 12708
refl 6385
law 12710
subst 12707 6103 112 12709 12711
addS 112 0
law 12713
subst 12706 6385 329 12712 12714
refl 6382
law 12716
subst 12705 6382 329 12715 12717
subst 4150 6382 6355 12704 12718
refl 12701
law 12720
subst 12703 329 6355 12719 12721
* 1 420
= 12369 12723
= 12368 1
+ 64 12357
+ 12726 17
+ 1307 12380
+ 12728 1
+ 1307 12408
= 12729 12730
spec 12504 12357 12505
spec 12731 17 12732
= 12368 4275
= 12367 1
* 1 12418
* 5 25
+ 1307 59
= 12737 12738
spec 73 5 11798
spec 12739 4168 12740
= 12367 59
= 1430 1
= 1430 42
spec 6293 17 6294
refl 1020
law 12746
subst 12744 934 4168 12745 12747
subst 12743 12425 12418 12434 12748
refl 1023
law 12750
subst 12742 1020 12418 12749 12751
subst 12735 12736 12726 12741 12752
refl 1024
law 12754
subst 12734 1023 12726 12753 12755
subst 12725 12727 12512 12733 12756
refl 1025
law 12758
subst 12724 1024 12512 12757 12759
subst 12510 12701 12513 12722 12760
subst 12510 12513 12376 12700 12761
refl 1026
law 12763
subst 12509 1025 12376 12762 12764
subst 12372 12377 12366 12508 12765
subst 12371 1026 12366 12766 12764
+ 12360 12418
+ 12357 12768
+ 12356 12769
+ 64 12770
+ 17 12771
+ 17 12379
+ 12383 12773
+ 12380 12774
+ 12378 12775
+ 1307 12776
+ 112 12777
= 12778 1
+ 17 12770
+ 64 12780
+ 112 12776
+ 1307 12782
= 12783 4167
= 12782 1
+ 17 12769
+ 12356 12786
+ 112 12775
+ 12378 12788
= 12789 12401
= 12788 1
+ 17 12768
+ 12357 12792
+ 112 12774
+ 12380 12794
= 12795 12408
= 12794 1
+ 12360 12419
+ 112 12773
+ 12383 12799
= 12800 12415
refl 12798
law 12802
subst 12801 12419 12362 12424 12803
+ 112 12415
+ 12383 113
= 12805 12806
spec 6414 12360 6415
spec 12807 12418 12808
subst 12797 12798 12363 12804 12809
refl 12793
law 12811
subst 12796 12792 12363 12810 12812
+ 112 12408
+ 12380 113
= 12814 12815
spec 6414 12357 6415
spec 12816 12768 12817
subst 12791 12793 12364 12813 12818
refl 12787
law 12820
subst 12790 12786 12364 12819 12821
+ 112 12401
+ 12378 113
= 12823 12824
spec 6414 12356 6415
spec 12825 12769 12826
subst 12785 12787 12365 12822 12827
refl 12781
law 12829
subst 12784 12780 12365 12828 12830
+ 112 4167
+ 1307 113
= 12832 12833
spec 6414 64 6415
spec 12834 12770 12835
subst 12779 12781 12366 12831 12836
= 12354 113
= 12353 1
+ 1 798
+ 51 12840
* 12841 12418
+ 5 452
+ 51 12843
* 12844 12773
= 12845 1
+ 12356 12537
+ 64 12847
+ 12418 12848
+ 12378 12539
+ 1307 12850
+ 12773 12851
= 12852 1
+ 12360 4168
+ 12357 12854
+ 12356 12855
+ 64 12856
+ 5 12857
+ 12383 12379
+ 12380 12859
+ 12378 12860
+ 1307 12861
+ 17 12862
= 12863 1
+ 5 12856
+ 64 12865
+ 17 12861
+ 1307 12867
= 12868 4167
= 12867 1
+ 5 12855
+ 12356 12871
+ 17 12860
+ 12378 12873
= 12874 12401
= 12873 1
+ 5 12854
+ 12357 12877
+ 17 12859
+ 12380 12879
= 12880 12408
+ 17 12415
+ 12383 25
= 12882 12883
spec 11987 12360 11988
spec 12884 4168 12885
refl 12878
law 12887
subst 12881 12877 12768 12886 12888
+ 17 12408
+ 12380 25
= 12890 12891
spec 11987 12357 11988
spec 12892 12854 12893
subst 12876 12878 12769 12889 12894
refl 12872
law 12896
subst 12875 12871 12769 12895 12897
+ 17 12401
+ 12378 25
= 12899 12900
spec 11987 12356 11988
spec 12901 12855 12902
subst 12870 12872 12770 12898 12903
refl 12866
law 12905
subst 12869 12865 12770 12904 12906
+ 17 4167
+ 1307 25
= 12908 12909
spec 11987 64 11988
spec 12910 12856 12911
subst 12864 12866 12771 12907 12912
+ 4168 12848
+ 5 12914
+ 12379 12851
+ 17 12916
= 12917 25
= 12916 1
+ 4168 12847
+ 64 12920
+ 12379 12850
+ 1307 12922
= 12923 4167
= 12922 1
+ 4168 12537
+ 12356 12926
+ 12379 12539
+ 12378 12928
= 12929 12401
= 12928 1
+ 4168 12360
+ 12357 12932
+ 12379 12383
+ 12380 12934
= 12935 12408
spec 12432 12360 12433
refl 12933
law 12938
subst 12936 12932 12854 12937 12939
+ 12379 12408
+ 12380 12430
= 12941 12942
+ 11580 8
+ 11580 1
+ 5 12945
= 12944 12946
all 12947
spec 34 4168 1976
spec 12948 12357 12949
spec 12943 12360 12950
subst 12931 12933 12855 12940 12951
refl 12927
law 12953
subst 12930 12926 12855 12952 12954
+ 12379 12401
+ 12378 12430
= 12956 12957
spec 12948 12356 12949
spec 12958 12537 12959
subst 12925 12927 12856 12955 12960
refl 12921
law 12962
subst 12924 12920 12856 12961 12963
+ 12379 4167
+ 1307 12430
= 12965 12966
spec 12948 64 12949
spec 12967 12847 12968
subst 12919 12921 12857 12964 12969
refl 12915
law 12971
subst 12918 12914 12857 12970 12972
+ 12773 1
+ 17 12430
= 12974 12975
spec 11653 4168 11654
spec 12976 12848 12977
subst 12853 12915 12858 12973 12978
subst 12853 12858 12771 12913 12979
* 51 12418
* 12840 12418
+ 12981 12982
* 51 12773
* 12843 12773
+ 12984 12985
= 12986 1
+ 12418 12982
+ 12773 12985
= 12989 12974
= 12985 1
+ 12356 12360
+ 12726 12992
+ 12378 12383
+ 12728 12994
= 12995 1
+ 12357 12992
+ 64 12997
+ 12380 12994
+ 1307 12999
= 13000 4167
+ 12380 12401
+ 12378 12408
= 13002 13003
+ 12469 1
+ 5 13005
= 12472 13006
all 13007
spec 34 12357 1976
spec 13008 12356 13009
spec 13004 12360 13010
refl 12998
law 13012
subst 13001 12997 12847 13011 13013
spec 12731 12992 12732
subst 12996 12998 12848 13014 13015
* 798 12418
+ 12736 13017
* 5 12773
* 452 12773
+ 13019 13020
= 13021 1
+ 12726 13017
+ 12728 13020
= 13024 12729
= 13020 1
* 798 5
* 798 4168
+ 13027 13028
* 452 17
* 452 12379
+ 13030 13031
= 13032 1
+ 12356 13028
+ 12378 13031
= 13035 12401
= 13031 1
* 112 4168
* 1 13038
* 127 12379
* 5 13040
= 13041 59
= 13040 1
* 934 112
* 1429 127
= 13045 6292
refl 13044
law 13047
subst 13046 934 4168 12745 13048
= 1 13045
* 1429 1
* 127 882
= 13051 13052
spec 6306 17 6307
spec 13053 112 13054
subst 13050 13044 13038 13055 13048
subst 13043 13044 12581 13049 13056
subst 13043 12581 12359 12592 13057
refl 13039
law 13059
subst 13042 13038 12359 13058 13060
spec 6287 4168 6289
subst 13037 13039 12360 13061 13062
refl 13034
law 13064
subst 13036 13028 12360 13063 13065
+ 1 13031
= 13032 13067
= 13030 1
* 1 148
* 5 146
= 13071 59
spec 6293 5 6294
refl 13070
law 13074
subst 13072 148 355 13073 13075
spec 6287 5 6289
subst 13069 13070 12356 13076 13077
refl 13029
law 13079
subst 13068 13027 12356 13078 13080
subst 13033 13034 12992 13066 13081
* 452 25
+ 13030 6285
= 13083 13084
* 8465 8
* 8465 5
* 8465 1
+ 13087 13088
= 13086 13089
all 13090
spec 74 798 1976
spec 13091 5 13092
spec 13085 4168 13093
subst 13026 13029 12992 13082 13094
refl 13023
law 13096
subst 13025 13017 12992 13095 13097
+ 1 13020
= 13021 13099
refl 13018
law 13101
subst 13100 12736 12726 12741 13102
subst 13022 13023 12993 13098 13103
* 12843 1
+ 59 6285
= 13105 13106
spec 79 798 11824
spec 13107 12418 13108
subst 12991 13018 12993 13104 13109
subst 12991 12993 12848 13016 13110
refl 12988
law 13112
subst 12990 12982 12848 13111 13113
+ 1 12985
= 12986 13115
= 12984 1
* 51 4168
+ 218 13118
* 51 12379
+ 2508 13120
= 13121 1
+ 5 13118
+ 17 13120
= 13124 25
spec 56 4168 1976
refl 13123
law 13127
subst 13125 13118 4168 13126 13128
+ 1 13120
= 13121 13130
spec 56 5 1976
refl 13119
law 13133
subst 13131 218 5 13132 13134
subst 13122 13123 12418 13129 13135
* 51 25
+ 2508 55
= 13137 13138
* 51 8
+ 218 55
= 13140 13141
all 13142
spec 74 51 1976
spec 13143 5 13144
spec 13139 4168 13145
subst 13117 13119 12418 13136 13146
refl 12983
law 13148
subst 13116 12981 12418 13147 13149
subst 12987 12988 12849 13114 13150
* 12844 1
+ 55 13105
= 13152 13153
spec 2533 12840 2534
spec 13154 12418 13155
subst 12846 12983 12849 13151 13156
subst 12846 12849 12771 12980 13157
* 12841 1020
* 12844 1430
= 13160 13152
refl 13159
law 13162
subst 13161 1020 12418 12749 13163
* 1 1430
= 12353 13165
= 422 1
+ 12840 51
+ 12843 51
= 13169 1
+ 51 798
+ 1 13171
+ 5 304
+ 51 8
= 13173 13174
spec 34 1 1976
spec 33 51 13176
spec 13175 798 13177
+ 798 51
+ 1 13179
+ 452 51
+ 5 13181
= 13182 8
+ 1 452
= 8460 13184
spec 15 798 1976
spec 13185 51 13186
refl 13180
law 13188
subst 13183 13179 13171 13187 13189
+ 12843 1
+ 5 8460
= 13191 13192
spec 22 798 11695
spec 13193 51 13194
subst 13170 13180 13172 13190 13195
subst 13170 13172 12841 13178 13196
s 12840
= 1 13169
+ 12840 0
s 13200
+ 12843 0
s 13202
= 13203 193
add0 12840
law 13205
refl 13201
law 13207
subst 13204 13200 12840 13206 13208
addS 12840 0
law 13210
subst 13170 13201 13198 13209 13211
refl 13168
law 13213
subst 13199 13168 13198 13212 13214
= 422 193
= 421 1
* 6355 1
* 6406 5
= 13219 1
+ 55 882
+ 218 1439
= 13222 1
+ 1 882
+ 5 1439
= 13225 8
refl 13224
law 13227
subst 13226 882 798 6295 13228
+ 1 1439
= 13222 13230
refl 13221
law 13232
subst 13231 55 1 12288 13233
subst 13223 13224 12840 13229 13234
* 6406 1
+ 55 2475
= 13236 13237
spec 2533 112 2534
spec 13238 1 13239
subst 13220 13221 12840 13235 13240
= 421 64
refl 616
law 13243
subst 13242 329 6355 12719 13244
subst 13217 13218 12840 13241 13245
refl 1019
law 13247
subst 13216 616 12840 13246 13248
subst 13167 13198 13168 13215 13249
subst 13167 13168 12841 13197 13250
refl 1021
law 13252
subst 13166 1019 12841 13251 13253
subst 12839 13159 12842 13164 13254
subst 12839 12842 12771 13158 13255
refl 1022
law 13257
subst 12838 1021 12771 13256 13258
subst 12355 12772 12366 12837 13259
subst 12355 12366 1026 12767 13260
gen 13261
gen 13262
gen 13263
gen 13264
mp 1031 12352 13265
intro 13266
imp 1000 11121
all 13268
imp 13269 89
all 13270
imp 13271 89
imp 204 13272
all 13273
spec 13273 1 1976
spec 92 1 1976
mp 92 13275 13276
intro 13277
imp 628 11121
all 13279
imp 13280 89
all 13281
imp 13282 89
imp 292 13283
imp 13273 13284
all 13285
= 7 0
imp 13287 89
all 13288
imp 13289 89
imp 13290 1009
all 13291
imp 13292 89
all 13293
imp 13294 89
imp 97 13295
ind 13273
s 7405
* 13298 1
* 238 0
s 13300
= 13299 13301
imp 13302 89
all 13303
imp 13304 89
imp 13290 13305
all 13306
spec 13293 0 1976
spec 181 1 1976
imp 97 186
imp 236 13310
imp 108 4082
imp 1742 13312
all 13313
spec 125 193 1976
spec 13314 0 13315
spec 13311 1 13316
mp 13290 13317 1976
mp 97 13318 3644
mp 180 13309 13319
intro 13320
dne 13321
intro 13322
gen 13323
mp 13307 13308 13324
intro 13325
intro 13326
mp 13296 13297 13327
spec 11063 5 11064
mp 102 13329 11066
mp 292 13330 1976
mp 204 1976 13331
* 10570 17
s 13333
= 11131 13334
imp 13335 89
all 13336
imp 13337 89
imp 7819 13338
all 13339
imp 13340 89
all 13341
imp 13342 89
* 961 5
= 13344 11324
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
all 13349
* 1071 5
= 13351 11336
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 1360 13358
imp 3055 13359
imp 10568 13360
imp 1647 13361
imp 2230 10614
imp 308 13363
all 13364
* 1148 5
s 11362
= 13366 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 292 13374
imp 3286 13375
imp 13365 13376
imp 2259 13377
all 13378
= 59 400
imp 13380 89
all 13381
imp 13382 89
imp 562 13383
imp 308 13384
all 13385
* 1180 5
* 9860 1
s 13388
= 13387 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 292 13396
imp 956 13397
imp 13386 13398
imp 2677 13399
all 13400
all 13401
spec 977 112 1976
spec 13402 17 13403
spec 13379 17 13404
spec 13362 5 13405
mp 945 13406 1976
mp 952 13407 1976
mp 3945 13408 3973
mp 1201 13409 1976
* 11467 17
s 13411
= 11495 13412
imp 13413 89
all 13414
imp 13415 89
imp 7834 13416
all 13417
imp 13418 89
all 13419
imp 13420 89
= 7 748
imp 13422 89
all 13423
imp 13424 89
* 10814 1
* 10845 17
s 13427
= 13426 13428
imp 13429 89
all 13430
imp 13431 89
imp 13425 13432
all 13433
imp 13434 89
all 13435
imp 13436 89
* 127 13412
+ 13438 17
* 11467 13439
s 13440
= 11495 13441
imp 13442 89
all 13443
imp 13444 89
imp 7834 13445
all 13446
* 17 11324
+ 13448 1
spec 13435 13449 1976
* 1180 1
= 13451 5
imp 13452 89
all 13453
imp 13454 89
s 11572
* 11185 13456
* 112 13456
+ 13458 5
* 10570 13459
s 13460
= 1 13441
* 11467 1
s 13463
* 127 13464
+ 13465 1
* 11467 13466
s 13467
* 11469 13464
= 13468 13469
* 10845 1
s 13471
* 5 13472
+ 13473 1
* 10845 13474
s 13475
* 10845 5
s 13477
* 13478 13472
= 13476 13479
all 13480
spec 988 10570 1976
spec 13481 112 13482
spec 13470 5 13483
refl 13461
law 13485
subst 13462 13461 13457 13484 13486
imp 4477 89
* 11469 13412
= 11495 13489
imp 13490 89
all 13491
imp 13492 89
* 10845 252
s 13494
= 13451 13495
imp 13496 89
all 13497
imp 13498 89
* 13495 5
= 13451 13500
imp 13501 89
all 13502
imp 13503 89
imp 13499 13504
= 11419 17
imp 13506 89
all 13507
imp 13508 89
= 11419 69
imp 13510 89
all 13511
imp 13512 89
imp 13509 13513
all 13514
* 193 395
s 13516
spec 893 13517 1976
spec 13515 11185 13518
spec 13505 13456 13519
= 13426 13495
imp 13521 89
all 13522
imp 13523 89
imp 2133 13524
spec 13525 1 1976
spec 210 1 1976
spec 209 127 13527
spec 896 1 1976
spec 895 127 13529
mp 7834 13530 1976
mp 1716 13528 13531
mp 13488 13532 1976
mp 1438 13526 13533
mp 11499 13520 13534
mp 13493 1976 13535
intro 13536
* 10845 112
s 13538
* 13495 13539
= 13426 13540
imp 13541 89
all 13542
imp 13543 89
subst 1950 1 127 1976 2337
* 748 400
s 13546
* 13547 1
= 13548 5
imp 13549 89
all 13550
imp 13551 89
* 13456 11185
= 1 13489
* 11469 1
* 1 11469
= 13555 13556
spec 66 11185 1976
spec 13557 13456 13558
refl 13457
law 13560
subst 13554 13457 13553 13559 13561
* 9830 1
= 13563 13412
imp 13564 89
all 13565
imp 13566 89
= 13548 13539
imp 13568 89
all 13569
imp 13570 89
* 13539 5
= 13548 13572
imp 13573 89
all 13574
imp 13575 89
imp 13571 13576
* 2037 511
s 13578
* 13579 1
= 13580 17
imp 13581 89
all 13582
imp 13583 89
= 13580 69
imp 13585 89
all 13586
imp 13587 89
imp 13584 13588
all 13589
spec 893 9801 1976
spec 13590 13456 13591
spec 13577 11185 13592
* 9801 17
= 13594 13456
spec 13565 17 1976
mp 13595 13596 1976
intro 13597
mp 13567 13593 13598
subst 13552 13553 13457 13562 13599
subst 13544 127 1 13545 13600
mp 13493 1976 13601
intro 13602
mp 13488 13537 13603
intro 13604
dne 13605
subst 13455 13457 13461 13487 13606
intro 13607
gen 13608
mp 13447 13450 13609
intro 13610
mp 13437 1976 13611
intro 13612
gen 13613
mp 13347 1976 13614
intro 13615
dne 13616
mp 13421 1976 13617
intro 13618
gen 13619
mp 13350 13410 13620
intro 13621
dne 13622
mp 13343 1976 13623
intro 13624
gen 13625
mp 13271 13332 13626
intro 13627
dne 13628
intro 13629
intro 13630
gen 13631
mp 13286 13328 13632
mp 13274 13278 13633
intro 13634
intro 13635
gen 13636
gen 13637
mp 1018 13267 13638
intro 13639
s 148
* 17 13641
+ 13642 5
* 112 13643
s 13644
= 13645 1
* 17 17
* 5 13647
* 1 13648
+ 4648 1307
+ 13649 13650
+ 51 13651
s 934
* 13653 13641
= 1 13654
= 13654 1
+ 51 1307
+ 51 4648
* 13657 13658
+ 51 4168
+ 51 355
* 13660 13661
= 13662 1
+ 13649 1307
+ 13658 13664
* 5 12359
+ 13666 4168
+ 13661 13667
= 13668 1
+ 4648 13664
+ 51 13670
+ 355 13667
+ 51 13672
= 13673 304
+ 13666 1
+ 355 13675
+ 355 1
+ 13666 13677
= 13676 13678
+ 8894 8
+ 8894 1
+ 5 13681
= 13680 13682
all 13683
spec 34 4648 1976
spec 13684 13649 13685
spec 13679 1307 13686
refl 13671
law 13688
subst 13674 13670 13651 13687 13689
+ 13661 1
+ 51 13677
= 13691 13692
+ 2529 1
= 13694 13174
all 13695
spec 23 51 1976
spec 13696 4648 13697
spec 13693 13664 13698
subst 13669 13671 13652 13690 13699
* 51 13658
* 1307 13658
+ 13701 13702
* 51 13661
* 4168 13661
+ 13704 13705
= 13706 1
+ 13658 13702
+ 13661 13705
= 13709 13691
= 13705 1
+ 1307 13649
spec 4171 13649 4172
* 1307 4648
+ 12650 13714
* 4168 51
* 4168 355
+ 13716 13717
= 13718 1
+ 1307 13714
+ 4168 13717
= 13721 4169
= 13717 1
* 1 13647
* 5 13724
* 5 12358
* 17 13726
= 13727 1
* 64 13647
spec 12659 13647 12660
* 59 13647
* 69 12358
* 1 12358
= 13732 13733
= 70 4648
spec 66 5 1976
spec 13735 1 13736
refl 13731
law 13738
subst 13734 59 64 13737 13739
= 1 13732
* 148 1
* 112 59
= 13742 13743
all 13744
spec 86 5 1976
spec 13745 1 13746
spec 84 13647 13747
subst 13741 13731 13725 13748 13739
subst 13728 13731 13729 13740 13749
subst 13728 13729 13649 13730 13750
* 17 4648
* 5 13752
* 112 355
* 17 13754
= 13755 70
= 13754 1
* 4648 17
* 355 1
* 5 882
= 13759 13760
spec 85 17 6288
spec 13761 17 13762
* 70 17
* 148 112
= 13765 798
spec 4160 1 4161
refl 13764
law 13768
subst 13766 70 4648 13767 13769
= 1 13765
spec 12589 1 12590
spec 13744 17 13772
subst 13771 13764 13752 13773 13769
subst 13757 13764 13758 13770 13774
subst 13757 13758 13724 13763 13775
refl 13753
law 13777
subst 13756 13752 13724 13776 13778
* 17 882
= 12677 13780
spec 13745 17 13746
spec 13781 4648 13782
subst 13723 13753 13725 13779 13783
subst 13723 13725 13649 13751 13784
refl 13720
law 13786
subst 13722 13714 13649 13785 13787
+ 1 13717
= 13718 13789
spec 53 1307 1976
refl 13715
law 13792
subst 13790 12650 1307 13791 13793
subst 13719 13720 13712 13788 13794
* 4168 304
+ 13716 12677
= 13796 13797
* 12379 8
* 12379 5
+ 13800 12586
= 13799 13801
all 13802
spec 74 1307 1976
spec 13803 51 13804
spec 13798 4648 13805
subst 13711 13715 13712 13795 13806
subst 13711 13712 13664 13713 13807
refl 13708
law 13809
subst 13710 13702 13664 13808 13810
+ 1 13705
= 13706 13812
= 13704 1
* 51 51
* 51 4648
+ 13815 13816
* 51 355
+ 13815 13818
= 13819 1
+ 51 13816
+ 51 13818
= 13822 304
spec 56 4648 1976
refl 13821
law 13825
subst 13823 13816 4648 13824 13826
+ 1 13818
= 13819 13828
spec 56 51 1976
refl 13817
law 13831
subst 13829 13815 51 13830 13832
subst 13820 13821 13658 13827 13833
* 51 304
+ 13815 55
= 13835 13836
spec 13143 51 13144
spec 13837 4648 13838
subst 13814 13817 13658 13834 13839
refl 13703
law 13841
subst 13813 13701 13658 13840 13842
subst 13707 13708 13665 13811 13843
* 13660 1
+ 55 12677
= 13845 13846
spec 2533 1307 2534
spec 13847 13658 13848
subst 13663 13703 13665 13844 13849
subst 13663 13665 13652 13700 13850
* 13657 979
* 13660 13641
= 13853 13845
= 13641 1
+ 4648 51
+ 1 355
= 13677 13857
spec 15 4648 1976
spec 13858 51 13859
s 4648
+ 355 51
= 1 13862
= 13862 1
+ 4648 0
s 13865
+ 355 0
s 13867
= 13868 193
add0 4648
law 13870
refl 13866
law 13872
subst 13869 13865 4648 13871 13873
addS 4648 0
law 13875
subst 13864 13866 13861 13874 13876
refl 13856
law 13878
subst 13863 13856 13861 13877 13879
= 13641 193
refl 979
law 13882
subst 13881 70 4648 13767 13883
subst 13855 13861 13856 13880 13884
subst 13855 13856 13658 13860 13885
refl 13852
law 13887
subst 13854 979 13658 13886 13888
* 1 13641
= 13654 13890
= 13653 1
+ 1307 51
spec 4171 51 4172
s 1307
+ 4168 51
= 1 13896
= 13896 1
+ 1307 0
s 13899
+ 4168 0
s 13901
= 13902 193
add0 1307
law 13904
refl 13900
law 13906
subst 13903 13899 1307 13905 13907
addS 1307 0
law 13909
subst 13898 13900 13895 13908 13910
refl 13893
law 13912
subst 13897 13893 13895 13911 13913
= 13653 193
refl 984
law 13916
subst 13915 69 1307 4162 13917
subst 13892 13895 13893 13914 13918
subst 13892 13893 13657 13894 13919
refl 985
law 13921
subst 13891 984 13657 13920 13922
subst 13656 13852 13659 13889 13923
subst 13656 13659 13652 13851 13924
subst 13655 985 13652 13925 13922
+ 13651 51
+ 355 4168
+ 13666 13928
+ 13929 51
= 13930 1
+ 51 13650
+ 13649 13932
+ 13666 304
+ 51 13675
= 13934 13935
* 17 12382
+ 13937 8
+ 13937 1
+ 5 13939
= 13938 13940
all 13941
spec 34 13649 1976
spec 13942 51 13943
spec 13936 13650 13944
+ 13650 51
+ 13649 13946
+ 13928 51
+ 13666 13948
= 13949 13675
= 13948 1
+ 4648 13657
+ 355 304
= 13953 13692
spec 13684 51 13685
spec 13954 1307 13955
+ 4648 13893
+ 355 13896
= 13958 13677
refl 13957
law 13960
subst 13959 13893 13657 13894 13961
+ 13928 1
+ 355 4169
= 13963 13964
+ 8894 5
+ 13966 1
= 13967 13680
all 13968
spec 23 4648 1976
spec 13969 1307 13970
spec 13965 51 13971
subst 13951 13957 13952 13962 13972
subst 13951 13952 13932 13956 13973
refl 13947
law 13975
subst 13950 13946 13932 13974 13976
+ 13929 1
+ 13666 13963
= 13978 13979
+ 13937 5
+ 13981 1
= 13982 13938
all 13983
spec 23 13649 1976
spec 13984 13650 13985
spec 13980 51 13986
subst 13931 13947 13933 13977 13987
subst 13931 13933 13652 13945 13988
s 13651
= 1 13930
+ 13651 0
s 13992
+ 13929 0
s 13994
= 13995 193
add0 13651
law 13997
refl 13993
law 13999
subst 13996 13992 13651 13998 14000
addS 13651 0
law 14002
subst 13931 13993 13990 14001 14003
refl 13927
law 14005
subst 13991 13927 13990 14004 14006
= 13645 193
= 13644 1
* 1 1307
+ 14010 5
+ 1 14011
* 17 14012
* 5 4168
+ 14014 17
+ 5 14015
* 112 14016
= 14017 1
* 17 14011
+ 70 14019
* 112 14015
+ 148 14021
= 14022 1
+ 4648 14019
+ 355 14021
= 14025 13677
= 14021 1
* 17 14010
+ 14028 69
* 112 14014
+ 14030 934
= 14031 1
+ 13649 69
+ 13666 934
= 14034 13675
refl 14033
law 14036
subst 14035 69 1307 4162 14037
= 14031 4286
= 14030 1
* 17 1307
* 1 14041
* 5 13038
= 14043 59
= 13038 1
* 1307 17
spec 13781 17 13782
* 69 17
= 13044 798
refl 14048
law 14050
subst 14049 69 1307 4162 14051
= 1 13044
* 934 1
* 112 70
= 14054 14055
spec 12589 5 12590
spec 14056 17 14057
subst 14053 14048 14041 14058 14051
subst 14045 14048 14046 14052 14059
subst 14045 14046 13648 14047 14060
refl 14042
law 14062
subst 14044 14041 13648 14061 14063
* 4648 1307
spec 13761 1307 13762
* 70 1307
* 148 4168
= 14068 12357
refl 14067
law 14070
subst 14069 70 4648 13767 14071
= 1 14068
spec 13744 1307 13772
subst 14073 14067 14028 14074 14071
subst 14040 14067 14065 14072 14075
subst 14040 14065 14042 14066 14076
subst 14040 14042 13649 14064 14077
refl 14029
law 14079
subst 14039 14028 13649 14078 14080
subst 14032 14033 13664 14038 14081
+ 14014 1
* 112 14083
+ 14030 882
= 14084 14085
spec 2478 14010 2479
spec 14086 5 14087
subst 14027 14029 13664 14082 14088
refl 14024
law 14090
subst 14026 14019 13664 14089 14091
+ 1 14021
= 14022 14093
refl 14020
law 14095
subst 14094 70 4648 13767 14096
subst 14023 14024 13670 14092 14097
spec 2478 1 2479
spec 11761 14011 14099
subst 14018 14020 13670 14098 14100
subst 14018 13670 13651 13687 14101
= 13644 882
= 13643 1
+ 14011 1
+ 14015 5
= 14106 1
+ 14010 13
+ 14014 8
+ 5 14083
= 14109 14110
* 17 12379
+ 14112 8
+ 14112 1
+ 5 14114
= 14113 14115
all 14116
spec 34 14010 1976
spec 14117 1 14118
spec 14111 5 14119
+ 14010 8
+ 14014 18
= 14122 14083
refl 14121
law 14124
subst 14123 8 13 11945 14125
+ 14015 1
+ 14014 25
= 14127 14128
+ 14112 5
+ 14130 1
= 14131 14113
all 14132
spec 23 14010 1976
spec 14133 5 14134
spec 14129 1 14135
subst 14107 14121 14108 14126 14136
subst 14107 14108 14012 14120 14137
= 13643 13
= 13642 1
* 5 13658
* 17 13661
= 14142 1
+ 5 14010
spec 4298 14010 4299
* 5 4648
+ 11746 14146
* 17 355
+ 2453 14148
= 14149 1
+ 5 14146
+ 17 14148
= 14152 25
= 14148 1
* 64 17
spec 12659 17 12660
* 59 17
* 69 112
= 14158 798
refl 14157
law 14160
subst 14159 59 64 13737 14161
= 1 14158
spec 84 17 13747
subst 14163 14157 14146 14164 14161
subst 14154 14157 14155 14162 14165
subst 14154 14155 14010 14156 14166
refl 14151
law 14168
subst 14153 14146 14010 14167 14169
+ 1 14148
= 14149 14171
refl 14147
law 14173
subst 14172 11746 5 6071 14174
subst 14150 14151 14144 14170 14175
spec 11777 4648 11778
subst 14143 14147 14144 14176 14177
subst 14143 14144 14011 14145 14178
= 13642 70
refl 980
law 14181
subst 14180 979 13658 13886 14182
subst 14140 14141 14011 14179 14183
refl 981
law 14185
subst 14139 980 14011 14184 14186
subst 14104 14105 14012 14138 14187
refl 982
law 14189
subst 14103 981 14012 14188 14190
subst 14009 14013 13651 14102 14191
refl 983
law 14193
subst 14008 982 13651 14192 14194
subst 13646 13990 13927 14007 14195
subst 13646 13927 13652 13989 14196
subst 13646 13652 985 13926 14197
gen 14198
gen 14199
gen 14200
mp 989 13640 14201
intro 14202
* 9154 5
* 9801 1
s 14205
= 14204 14206
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
= 58 252
imp 14214 89
all 14215
spec 10567 193 1976
spec 483 1 1976
mp 483 14217 14218
imp 1117 186
imp 4236 14220
spec 13314 17 13315
spec 14221 112 14222
+ 193 5
= 14224 17
spec 998 5 1976
+ 6 17
= 14227 1
+ 51 13
+ 168 5
= 1 14230
= 14230 1
+ 4271 5
= 14233 1
+ 51 18
= 14235 304
refl 13174
law 14237
subst 14236 8 13 11945 14238
+ 4271 1
+ 51 25
= 14240 14241
spec 13696 5 13697
spec 14242 1 14243
subst 14234 13174 14229 14239 14244
= 14230 13
refl 7
law 14247
subst 14246 6 2529 4320 14248
subst 14232 13694 14229 14245 14249
subst 14231 7 14229 14250 14248
+ 304 5
spec 13696 1 13697
spec 13695 5 14253
= 14227 42
= 6 1
spec 15 1 1976
spec 14 51 14257
= 1 4297
= 4297 1
+ 1 0
s 14261
= 4305 193
add0 1
law 14264
refl 14262
law 14266
subst 14263 14261 1 14265 14267
addS 1 0
law 14269
subst 14260 14262 193 14268 14270
refl 7166
law 14272
subst 14259 7166 193 14271 14273
subst 14256 7166 304 14258 14274
refl 14224
law 14276
subst 14255 193 304 14275 14277
subst 14228 14252 14229 14254 14278
subst 14228 14229 7 14251 14279
subst 14228 7 17 1976 14280
mp 14225 14226 14281
intro 14282
mp 1000 14223 14283
mp 3201 14284 1976
mp 1360 14219 14285
* 10704 5
s 13563
= 14287 14288
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
* 9154 1
* 9153 9153
* 9153 14297
s 14298
= 14296 14299
imp 14300 89
all 14301
= 304 9153
imp 14303 89
all 14304
imp 14305 89
spec 932 957 1976
= 304 421
imp 14308 89
all 14309
imp 14310 89
imp 308 14311
imp 7356 14312
spec 816 168 1976
spec 14313 252 14314
mp 7352 14315 11302
mp 2259 14316 1976
mp 14306 14307 14317
* 531 400
s 14319
* 14320 5
s 13548
= 14321 14322
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
* 420 17
* 420 10703
* 14330 14331
+ 14332 5
* 10704 14333
= 14334 14288
imp 14335 89
all 14336
imp 14337 89
* 329 9153
* 3526 14339
+ 14340 1
spec 14327 14341 1976
* 9154 14341
* 9801 14340
s 14344
= 14343 14345
spec 14336 14340 1976
= 14334 1
* 9154 14340
+ 14349 14296
* 10704 14332
+ 14351 14287
= 14352 1
+ 14349 14299
* 10703 10703
* 10703 14355
s 14356
+ 14351 14357
= 14358 1
* 1070 14340
s 14360
+ 14349 14361
* 9714 14332
s 14363
+ 14351 14364
= 14365 1
+ 9154 1070
* 14367 14340
s 14368
+ 10704 9714
* 14370 14332
s 14371
* 1 14332
s 14373
= 14372 14374
= 1 9830
= 9830 1
+ 329 168
* 14378 395
s 14379
+ 420 329
* 14381 309
s 14382
= 14383 1
+ 9153 1070
s 14385
= 1 14370
+ 10704 1
+ 10703 1
s 14389
= 14388 14390
spec 11 9153 1976
spec 14391 1070 14392
refl 14367
law 14394
subst 14387 14367 14386 14393 14395
= 14383 193
* 14381 1
+ 600 616
= 14398 14399
+ 531 5
* 14401 1
* 531 1
+ 14403 59
= 14402 14404
all 14405
spec 80 329 1976
spec 14406 168 14407
spec 14400 395 14408
refl 14380
law 14410
subst 14397 14379 14385 14409 14411
subst 14384 14386 14367 14396 14412
s 6179
= 9830 14414
+ 329 17
s 14416
= 1 14381
addS 329 17
law 14419
refl 14378
law 14421
subst 14418 14378 14417 14420 14422
= 531 193
+ 420 112
= 1 14425
refl 14416
law 14427
subst 14426 14416 127 1976 14428
refl 420
law 14430
subst 14424 127 14416 14429 14431
subst 11914 14417 14378 14423 14432
refl 9801
law 14434
subst 14415 420 14378 14433 14435
subst 14377 14380 14367 14413 14436
subst 14376 9801 14367 14437 14435
refl 14369
law 14439
subst 14375 14367 9801 14438 14440
+ 14349 14360
s 14442
+ 14351 14363
s 14444
= 14445 193
= 1 14371
* 14370 1
* 10704 1
* 9714 1
+ 14449 14450
= 14448 14451
+ 14320 5
* 14453 1
* 14320 1
+ 14455 59
= 14454 14456
all 14457
spec 80 9154 1976
spec 14458 1070 14459
spec 14452 14340 14460
refl 14368
law 14462
subst 14447 14368 14442 14461 14463
refl 14443
law 14465
subst 14446 14442 14368 14464 14466
addS 14349 14360
law 14468
subst 14366 14443 14369 14467 14469
subst 14366 14369 14345 14441 14470
+ 14351 193
= 14358 14472
= 1 14363
= 14363 1
* 168 3526
* 395 14339
* 14476 14477
* 309 14331
* 1 14479
= 14480 14356
* 329 14330
= 1 14482
= 14482 1
* 329 7417
* 329 17
* 420 14486
= 14487 600
refl 14485
law 14489
subst 14488 7417 395 1976 14490
+ 14014 355
+ 1307 14492
+ 5 14493
= 1 14487
= 14487 1
+ 5 1307
* 6355 14497
* 6406 12361
= 14499 1
+ 14497 14492
+ 12361 1
+ 17 4169
= 14502 14503
spec 11653 1307 11654
spec 14504 14492 14505
* 51 14497
* 112 14497
+ 14507 14508
* 51 12361
* 127 12361
+ 14510 14511
= 14512 1
+ 14497 14508
+ 12361 14511
= 14515 14502
= 14511 1
+ 355 14014
+ 1 8894
= 13681 14519
spec 15 355 1976
spec 14520 14014 14521
* 112 1307
+ 148 14523
* 127 4168
+ 146 14525
= 14526 1
+ 355 14523
+ 8894 14525
= 14529 13681
= 14525 1
* 5 934
* 17 1429
= 14533 70
refl 14532
law 14535
subst 14534 934 4168 12745 14536
* 355 17
* 8894 1
* 17 2475
= 14539 14540
spec 13745 112 13746
spec 14541 17 14542
* 148 17
* 146 112
= 14545 798
refl 14544
law 14547
subst 14546 148 355 13073 14548
= 1 14545
* 146 1
* 127 70
= 14551 14552
spec 6306 5 6307
spec 14553 17 14554
subst 14550 14544 14523 14555 14548
subst 14531 14544 14538 14549 14556
subst 14531 14538 14532 14543 14557
subst 14531 14532 14014 14537 14558
refl 14528
law 14560
subst 14530 14523 14014 14559 14561
+ 1 14525
= 14526 14563
refl 14524
law 14565
subst 14564 148 355 13073 14566
subst 14527 14528 14518 14562 14567
* 127 25
+ 146 2475
= 14569 14570
* 252 8
+ 2908 4535
= 14572 14573
all 14574
spec 74 112 1976
spec 14575 5 14576
spec 14571 1307 14577
subst 14517 14524 14518 14568 14578
subst 14517 14518 14492 14522 14579
refl 14514
law 14581
subst 14516 14508 14492 14580 14582
+ 1 14511
= 14512 14584
= 14510 1
* 51 1307
+ 218 14587
+ 2508 13118
= 14589 1
+ 5 14587
+ 17 13118
= 14592 25
spec 56 1307 1976
refl 14591
law 14595
subst 14593 14587 1307 14594 14596
+ 1 13118
= 14589 14598
refl 14588
law 14600
subst 14599 218 5 13132 14601
subst 14590 14591 14497 14597 14602
spec 13139 1307 13145
subst 14586 14588 14497 14603 14604
refl 14509
law 14606
subst 14585 14507 14497 14605 14607
subst 14513 14514 14501 14583 14608
spec 13238 14497 13239
subst 14500 14509 14501 14609 14610
subst 14500 14501 14494 14506 14611
* 6355 7417
* 6406 14486
= 14614 13236
= 14486 1
* 4271 5
* 6355 17
= 14618 1
+ 218 69
+ 2508 934
= 14621 1
+ 5 69
+ 17 934
= 14624 25
refl 14623
law 14626
subst 14625 69 1307 4162 14627
= 14621 4286
refl 14620
law 14630
subst 14629 218 5 13132 14631
subst 14622 14623 14497 14628 14632
= 13218 13221
spec 2533 17 2534
spec 14634 5 14635
subst 14619 14620 14497 14633 14636
= 14486 4648
refl 7417
law 14639
subst 14638 168 4271 6396 14640
subst 14616 14617 14497 14637 14641
refl 14613
law 14643
subst 14615 7417 14497 14642 14644
* 1 14486
= 14487 14646
subst 14647 329 6355 12719 14490
subst 14496 14613 14498 14645 14648
subst 14496 14498 14494 14612 14649
subst 14495 14485 14494 14650 14490
+ 5 355
* 4271 14652
+ 17 8894
* 6355 14654
= 14655 1
+ 1307 14014
+ 14652 14657
+ 4168 14112
+ 14654 14659
= 14660 1
+ 355 14657
+ 5 14662
+ 8894 14659
+ 17 14664
= 14665 25
= 14664 1
+ 1307 14518
+ 8894 14112
+ 4168 14669
= 14670 4169
refl 14668
law 14672
subst 14671 14518 14492 14522 14673
+ 8894 4169
+ 4168 13681
= 14675 14676
+ 1219 8
+ 1219 1
+ 5 14679
= 14678 14680
all 14681
spec 34 355 1976
spec 14682 1307 14683
spec 14677 14014 14684
subst 14667 14668 14493 14674 14685
refl 14663
law 14687
subst 14666 14662 14493 14686 14688
+ 14654 1
+ 17 13681
= 14690 14691
spec 11653 355 11654
spec 14692 14657 14693
subst 14661 14663 14494 14689 14694
* 51 14652
* 17 14652
+ 14696 14697
* 51 14654
* 112 14654
+ 14699 14700
= 14701 1
+ 14652 14697
+ 14654 14700
= 14704 14690
= 14700 1
+ 69 14148
* 112 8894
+ 934 14708
= 14709 1
+ 1307 14148
+ 4168 14708
= 14712 4169
= 14708 1
* 1307 112
spec 13781 112 13782
* 934 127
= 14717 6292
refl 14158
law 14719
subst 14718 69 1307 4162 14720
= 1 14717
spec 14056 112 14057
subst 14722 14158 14148 14723 14720
subst 14714 14158 14715 14721 14724
subst 14714 14715 14014 14716 14725
refl 14711
law 14727
subst 14713 14148 14014 14726 14728
+ 1 14708
= 14709 14730
refl 14707
law 14732
subst 14731 69 1307 4162 14733
subst 14710 14711 14657 14729 14734
* 112 25
+ 934 882
= 14736 14737
spec 2478 5 2479
spec 14738 355 14739
subst 14706 14707 14657 14735 14740
refl 14703
law 14742
subst 14705 14697 14657 14741 14743
+ 1 14700
= 14701 14745
= 14699 1
+ 218 13818
* 51 8894
+ 2508 14749
= 14750 1
+ 5 13818
+ 17 14749
= 14753 25
spec 56 355 1976
refl 14752
law 14756
subst 14754 13818 355 14755 14757
+ 1 14749
= 14750 14759
refl 14748
law 14761
subst 14760 218 5 13132 14762
subst 14751 14752 14652 14758 14763
spec 13139 355 13145
subst 14747 14748 14652 14764 14765
refl 14698
law 14767
subst 14746 14696 14652 14766 14768
subst 14702 14703 14658 14744 14769
spec 14634 14652 14635
subst 14656 14698 14658 14770 14771
subst 14656 14658 14494 14695 14772
* 4271 3526
* 6355 14330
= 14775 13218
= 14330 1
* 6355 5
* 6406 17
= 14779 1
+ 218 148
+ 2508 146
= 14782 1
+ 5 148
+ 17 146
= 14785 25
refl 14784
law 14787
subst 14786 148 355 13073 14788
+ 1 146
= 14782 14790
refl 14781
law 14792
subst 14791 218 5 13132 14793
subst 14783 14784 14652 14789 14794
spec 13238 5 13239
subst 14780 14781 14652 14795 14796
= 14330 4648
refl 3526
law 14799
subst 14798 329 6355 12719 14800
subst 14777 14778 14652 14797 14801
refl 14774
law 14803
subst 14776 3526 14652 14802 14804
* 1 14330
= 14482 14806
refl 14476
law 14808
subst 14807 168 4271 6396 14809
subst 14484 14774 14653 14805 14810
subst 14484 14653 14494 14773 14811
subst 14484 14494 14485 14651 14812
subst 14484 14485 9153 14491 14813
subst 14483 14476 9153 14814 14809
* 10703 1
= 14816 14356
= 1 14479
= 14479 1
* 395 329
* 14820 9153
* 309 420
* 14822 10703
* 1 10703
= 14823 14824
* 309 1
= 14826 6179
spec 66 395 1976
spec 14827 329 14828
refl 14821
law 14830
subst 14825 14820 9153 14829 14831
= 1 14823
* 14822 1
* 309 600
= 14834 14835
* 4791 1
* 400 59
= 14837 14838
all 14839
spec 86 395 1976
spec 14840 329 14841
spec 14836 9153 14842
subst 14833 14821 14477 14843 14831
subst 14819 14821 14297 14832 14844
refl 14477
law 14846
subst 14818 14477 14297 14845 14847
refl 14298
law 14849
subst 14817 14297 14477 14848 14850
subst 14481 9153 14476 14815 14851
* 14330 1
* 9714 14853
* 14482 14826
= 14854 14855
* 9760 59
* 400 1
* 421 14858
= 14857 14859
all 14860
* 531 17
* 14862 59
* 532 70
= 14863 14864
all 14865
all 14866
spec 940 168 1976
spec 14867 395 14868
spec 14861 3526 14869
spec 14856 14339 14870
subst 14475 14478 14298 14852 14871
refl 14360
law 14873
subst 14474 14360 14298 14872 14874
refl 14354
law 14876
subst 14473 14298 14360 14875 14877
subst 14359 14362 14345 14471 14878
+ 14351 1
= 14352 14880
refl 14350
law 14882
subst 14881 14296 14299 1976 14883
subst 14353 14354 14345 14879 14884
+ 14332 1
* 10704 14886
+ 14351 14449
= 14887 14888
* 14320 8
+ 14321 14455
= 14890 14891
all 14892
spec 74 9154 1976
spec 14893 14340 14894
spec 14889 1 14895
subst 14348 14350 14345 14885 14896
mp 14346 14347 14897
intro 14898
mp 14338 14342 14899
intro 14900
mp 14329 1976 14901
intro 14902
gen 14903
mp 14302 14318 14904
intro 14905
dne 14906
mp 14295 1976 14907
intro 14908
gen 14909
mp 14216 14286 14910
intro 14911
dne 14912
mp 14213 1976 14913
intro 14914
gen 14915
mp 291 1976 14916
intro 14917
dne 14918
intro 14919
intro 14920
intro 14921
intro 14922
gen 14923
gen 14924
gen 14925
gen 14926
mp 978 14203 14927
intro 14928
* 1429 69
= 14930 1
* 112 83
* 112 69
* 127 14933
= 14934 1
* 112 12658
* 146 148
= 1 14937
spec 14553 70 14554
refl 936
law 14940
subst 14938 936 14936 14939 14941
= 14934 2475
= 14933 1
* 17 148
= 1 14945
= 14945 1
= 14945 70
refl 12658
law 14949
subst 14948 70 4648 13767 14950
subst 14947 14146 14010 14167 14951
subst 14946 12658 14010 14952 14950
* 17 64
= 14523 1
* 1 69
= 14532 59
refl 14956
law 14958
subst 14957 69 1307 4162 14959
* 4648 5
spec 13761 5 13762
* 70 5
= 14544 4648
refl 14963
law 14965
subst 14964 70 4648 13767 14966
= 1 14544
spec 13744 5 13772
subst 14968 14963 14954 14969 14966
subst 14955 14963 14961 14967 14970
subst 14955 14961 14956 14962 14971
subst 14955 14956 14010 14960 14972
= 14933 882
refl 83
law 14975
subst 14974 59 64 13737 14976
subst 14944 14954 14010 14973 14977
subst 14944 14010 12658 14953 14978
refl 14932
law 14980
subst 14943 83 12658 14979 14981
subst 14935 14936 936 14942 14982
spec 13053 59 13054
subst 14931 14932 936 14983 14984
gen 14985
gen 14986
gen 14987
gen 14988
mp 941 14929 14989
intro 14990
* 17 13647
s 14992
= 7420 14993
imp 14994 89
all 14995
imp 14996 89
s 59
* 6 14998
= 14999 927
spec 14995 14998 1976
s 64
* 193 15002
* 1 1
* 1 15004
s 15005
= 15003 15006
* 6 5
s 15008
* 8186 15009
= 15010 1
+ 15004 15005
+ 15004 15012
+ 15004 15013
+ 1 15014
+ 1 15015
+ 1 15016
+ 51 15017
+ 51 15018
* 193 193
* 193 15020
s 15021
* 6 6
* 6 15023
s 15024
= 1 15025
= 15025 1
+ 15018 51
+ 925 926
+ 925 15029
+ 925 15030
+ 5 15031
+ 5 15032
+ 5 15033
+ 51 15034
+ 15035 51
= 15036 1
+ 15017 51
+ 51 15038
+ 15034 51
+ 51 15040
= 15041 304
= 15040 1
+ 51 15016
+ 1 15044
spec 13175 15016 13177
+ 15016 51
+ 1 15047
+ 15033 51
+ 5 15049
= 15050 8
= 15049 1
+ 51 15015
+ 1 15053
spec 13175 15015 13177
+ 15015 51
+ 1 15056
+ 15032 51
+ 5 15058
= 15059 8
= 15058 1
+ 51 15014
+ 1 15062
spec 13175 15014 13177
+ 15014 51
+ 1 15065
+ 15031 51
+ 5 15067
= 15068 8
= 15067 1
+ 51 15013
+ 15004 15071
+ 925 304
+ 925 1
+ 51 15074
= 15073 15075
+ 13647 8
+ 13647 1
+ 5 15078
= 15077 15079
all 15080
spec 34 15004 1976
spec 15081 51 15082
spec 15076 15013 15083
+ 15013 51
+ 15004 15085
+ 15030 51
+ 925 15087
= 15088 15074
= 15087 1
+ 51 15012
+ 15004 15091
spec 15076 15012 15083
+ 15012 51
+ 15004 15094
+ 15029 51
+ 925 15096
= 15097 15074
= 15096 1
+ 51 15005
+ 15004 15100
spec 15076 15005 15083
+ 15005 51
+ 15004 15103
+ 926 51
+ 925 15105
= 15106 15074
+ 926 1
+ 1 926
= 15108 15109
spec 15 15005 1976
spec 15110 51 15111
refl 15104
law 15113
subst 15107 15103 15100 15112 15114
+ 15029 1
+ 925 15108
= 15116 15117
+ 13647 5
+ 15119 1
= 15120 15077
all 15121
spec 23 15004 1976
spec 15122 15005 15123
spec 15118 51 15124
subst 15099 15104 15101 15115 15125
subst 15099 15101 15091 15102 15126
refl 15095
law 15128
subst 15098 15094 15091 15127 15129
+ 15030 1
+ 925 15116
= 15131 15132
spec 15122 15012 15123
spec 15133 51 15134
subst 15090 15095 15092 15130 15135
subst 15090 15092 15071 15093 15136
refl 15086
law 15138
subst 15089 15085 15071 15137 15139
+ 15031 1
+ 925 15131
= 15141 15142
spec 15122 15013 15123
spec 15143 51 15144
subst 15070 15086 15072 15140 15145
subst 15070 15072 15062 15084 15146
refl 15066
law 15148
subst 15069 15065 15062 15147 15149
+ 15032 1
+ 5 15141
= 15151 15152
spec 22 15014 11695
spec 15153 51 15154
subst 15061 15066 15063 15150 15155
subst 15061 15063 15053 15064 15156
refl 15057
law 15158
subst 15060 15056 15053 15157 15159
+ 15033 1
+ 5 15151
= 15161 15162
spec 22 15015 11695
spec 15163 51 15164
subst 15052 15057 15054 15160 15165
subst 15052 15054 15044 15055 15166
refl 15048
law 15168
subst 15051 15047 15044 15167 15169
+ 15034 1
+ 5 15161
= 15171 15172
spec 22 15016 11695
spec 15173 51 15174
subst 15043 15048 15045 15170 15175
subst 15043 15045 15018 15046 15176
refl 15039
law 15178
subst 15042 15038 15018 15177 15179
+ 15035 1
+ 51 15171
= 15181 15182
spec 13696 15017 13697
spec 15183 51 15184
subst 15037 15039 15019 15180 15185
s 15018
= 1 15036
+ 15018 0
s 15189
+ 15035 0
s 15191
= 15192 193
add0 15018
law 15194
refl 15190
law 15196
subst 15193 15189 15018 15195 15197
addS 15018 0
law 15199
subst 15037 15190 15187 15198 15200
refl 15028
law 15202
subst 15188 15028 15187 15201 15203
= 15025 193
= 15024 1
+ 1 15004
+ 1 15207
+ 51 15208
* 304 15209
+ 5 925
+ 5 15211
+ 51 15212
* 2529 15213
= 15214 1
+ 1 15013
+ 15209 15216
+ 5 15030
+ 15213 15218
= 15219 1
+ 15208 15216
+ 51 15221
+ 15212 15218
+ 51 15223
= 15224 304
= 15223 1
+ 15207 15216
+ 1 15227
+ 15211 15218
+ 5 15229
= 15230 8
= 15229 1
+ 15004 15216
+ 1 15233
+ 925 15218
+ 5 15235
= 15236 8
+ 925 8
+ 5 15074
= 15238 15239
spec 15081 1 15082
spec 15240 15013 15241
refl 15234
law 15243
subst 15237 15233 15015 15242 15244
+ 15211 1
= 15246 15239
spec 22 15004 11695
spec 15247 15216 15248
subst 15232 15234 15016 15245 15249
refl 15228
law 15251
subst 15231 15227 15016 15250 15252
+ 15212 1
+ 5 15246
= 15254 15255
spec 22 15207 11695
spec 15256 15216 15257
subst 15226 15228 15017 15253 15258
refl 15222
law 15260
subst 15225 15221 15017 15259 15261
+ 15213 1
+ 51 15254
= 15263 15264
spec 13696 15208 13697
spec 15265 15216 15266
subst 15220 15222 15018 15262 15267
* 51 15209
* 1 15209
+ 15269 15270
* 51 15213
* 5 15213
+ 15272 15273
= 15274 1
+ 15209 15270
+ 15213 15273
= 15277 15263
= 15273 1
* 1 15208
+ 52 15280
* 5 15212
+ 11746 15282
= 15283 1
+ 1 15280
+ 5 15282
= 15286 8
= 15282 1
* 1 15207
+ 15004 15289
* 5 15211
+ 925 15291
= 15292 15074
* 5 8
+ 925 59
= 15294 15295
spec 73 1 11798
spec 15296 15004 15297
refl 15290
law 15299
subst 15293 15289 15012 15298 15300
spec 15296 15207 15297
subst 15288 15290 15013 15301 15302
refl 15285
law 15304
subst 15287 15280 15013 15303 15305
+ 1 15282
= 15283 15307
refl 15281
law 15309
subst 15308 52 1 11806 15310
subst 15284 15285 15216 15306 15311
spec 11813 15208 11814
subst 15279 15281 15216 15312 15313
refl 15276
law 15315
subst 15278 15270 15216 15314 15316
+ 1 15273
= 15274 15318
= 15272 1
* 51 15208
+ 13815 15321
* 51 15212
+ 13815 15323
= 15324 1
+ 51 15321
+ 51 15323
= 15327 304
= 15323 1
* 51 15207
+ 55 15330
* 51 15211
+ 218 15332
= 15333 1
+ 1 15330
+ 5 15332
= 15336 8
= 15332 1
* 51 15004
+ 55 15339
* 51 925
+ 218 15341
= 15342 1
+ 1 15339
+ 5 15341
= 15345 8
spec 56 15004 1976
refl 15344
law 15348
subst 15346 15339 15004 15347 15349
+ 1 15341
= 15342 15351
refl 15340
law 15353
subst 15352 55 1 12288 15354
subst 15343 15344 15207 15350 15355
spec 13143 1 13144
spec 13142 15004 15357
subst 15338 15340 15207 15356 15358
refl 15335
law 15360
subst 15337 15330 15207 15359 15361
+ 1 15332
= 15333 15363
refl 15331
law 15365
subst 15364 55 1 12288 15366
subst 15334 15335 15208 15362 15367
spec 13142 15207 15357
subst 15329 15331 15208 15368 15369
refl 15326
law 15371
subst 15328 15321 15208 15370 15372
+ 1 15323
= 15324 15374
refl 15322
law 15376
subst 15375 13815 51 13830 15377
subst 15325 15326 15209 15373 15378
spec 13837 15208 13838
subst 15320 15322 15209 15379 15380
refl 15271
law 15382
subst 15319 15269 15209 15381 15383
subst 15275 15276 15217 15317 15384
spec 2533 1 2534
spec 2532 15209 15386
subst 15215 15271 15217 15385 15387
subst 15215 15217 15018 15268 15388
* 304 15020
* 2529 15023
= 15391 2530
= 15023 1
* 304 304
* 2529 2529
= 15395 1
+ 304 15207
spec 13695 15207 14253
* 1 304
+ 13835 15399
* 51 2529
* 5 2529
+ 15401 15402
= 15403 1
+ 304 15399
+ 2529 15402
= 15406 13694
= 15402 1
+ 52 15004
+ 11746 925
+ 1 925
= 15410 15411
refl 15409
law 15413
subst 15412 52 1 11806 15414
spec 11813 1 11814
subst 15408 15409 15207 15415 15416
refl 15405
law 15418
subst 15407 15399 15207 15417 15419
+ 1 15402
= 15403 15421
= 15401 1
+ 13815 218
= 15424 1
+ 51 55
+ 51 218
= 15427 304
refl 15426
law 15429
subst 15428 55 1 12288 15430
+ 1 218
= 15424 15432
refl 13836
law 15434
subst 15433 13815 51 13830 15435
subst 15425 15426 304 15431 15436
spec 13837 1 13838
subst 15423 13836 304 15437 15438
refl 15400
law 15440
subst 15422 13835 304 15439 15441
subst 15404 15405 15397 15420 15442
spec 2532 304 15386
subst 15396 15400 15397 15443 15444
subst 15396 15397 15209 15398 15445
* 304 193
* 2529 6
= 15448 2530
refl 15447
law 15450
subst 15449 193 304 14275 15451
* 1 6
= 15023 15453
refl 15020
law 15455
subst 15454 193 304 14275 15456
subst 15393 15447 15394 15452 15457
subst 15393 15394 15209 15446 15458
refl 15390
law 15460
subst 15392 15020 15209 15459 15461
* 1 15023
= 15024 15463
refl 15021
law 15465
subst 15464 193 304 14275 15466
subst 15206 15390 15210 15462 15467
subst 15206 15210 15018 15389 15468
refl 15022
law 15470
subst 15205 15021 15018 15469 15471
subst 15027 15187 15028 15204 15472
subst 15027 15028 15019 15186 15473
subst 15026 15022 15019 15474 15471
+ 51 304
+ 51 15207
* 15476 15477
+ 51 2529
+ 51 15211
* 15479 15480
= 15481 1
+ 1 15216
+ 51 15483
+ 15477 15484
+ 5 15218
+ 51 15486
+ 15480 15487
= 15488 1
+ 15207 15484
+ 51 15490
+ 15211 15487
+ 51 15492
= 15493 304
= 15492 1
+ 15004 15484
+ 1 15496
+ 925 15487
+ 5 15498
= 15499 8
= 15498 1
+ 15004 15483
+ 51 15502
+ 925 15486
+ 51 15504
= 15505 304
= 15504 1
spec 15240 15216 15241
subst 15507 15234 15016 15245 15508
refl 15503
law 15510
subst 15506 15502 15016 15509 15511
spec 15076 15483 15083
subst 15501 15503 15044 15512 15513
refl 15497
law 15515
subst 15500 15496 15044 15514 15516
spec 15247 15484 15248
subst 15495 15497 15045 15517 15518
subst 15495 15045 15018 15046 15519
refl 15491
law 15521
subst 15494 15490 15018 15520 15522
+ 15480 1
+ 51 15246
= 15524 15525
spec 13696 15207 13697
spec 15526 15484 15527
subst 15489 15491 15019 15523 15528
* 51 15477
* 304 15477
+ 15530 15531
* 51 15480
* 2529 15480
+ 15533 15534
= 15535 1
+ 15477 15531
+ 15480 15534
= 15538 15524
= 15534 1
+ 1 15012
+ 15477 15541
+ 5 15029
+ 15480 15543
= 15544 1
+ 15207 15541
+ 51 15546
+ 15211 15543
+ 51 15548
= 15549 304
= 15548 1
+ 15004 15541
+ 1 15552
+ 925 15543
+ 5 15554
= 15555 8
spec 15240 15012 15241
refl 15553
law 15558
subst 15556 15552 15216 15557 15559
spec 15247 15541 15248
subst 15551 15553 15483 15560 15561
refl 15547
law 15563
subst 15550 15546 15483 15562 15564
spec 15526 15541 15527
subst 15545 15547 15484 15565 15566
* 1 15477
+ 15530 15568
* 5 15480
+ 15533 15570
= 15571 1
+ 15477 15568
+ 15480 15570
= 15574 15524
= 15570 1
+ 52 15289
+ 11746 15291
= 15578 1
+ 1 15289
+ 5 15291
= 15581 8
refl 15580
law 15583
subst 15582 15289 15012 15298 15584
+ 1 15291
= 15578 15586
refl 15577
law 15588
subst 15587 52 1 11806 15589
subst 15579 15580 15541 15585 15590
spec 11813 15207 11814
subst 15576 15577 15541 15591 15592
refl 15573
law 15594
subst 15575 15568 15541 15593 15595
+ 1 15570
= 15571 15597
= 15533 1
+ 13815 15330
+ 13815 15332
= 15601 1
+ 51 15330
+ 51 15332
= 15604 304
refl 15603
law 15606
subst 15605 15330 15207 15359 15607
= 15601 15363
refl 15600
law 15610
subst 15609 13815 51 13830 15611
subst 15602 15603 15477 15608 15612
spec 13837 15207 13838
subst 15599 15600 15477 15613 15614
refl 15569
law 15616
subst 15598 15530 15477 15615 15617
subst 15572 15573 15542 15596 15618
spec 2532 15477 15386
subst 15540 15569 15542 15619 15620
subst 15540 15542 15484 15567 15621
refl 15537
law 15623
subst 15539 15531 15484 15622 15624
+ 1 15534
= 15535 15626
refl 15532
law 15628
subst 15627 15530 15477 15615 15629
subst 15536 15537 15485 15625 15630
* 15479 1
+ 55 2530
= 15632 15633
spec 2533 304 2534
spec 15634 15477 15635
subst 15482 15532 15485 15631 15636
subst 15482 15485 15019 15529 15637
* 193 1
s 15639
* 15476 15640
* 15479 15009
= 15642 15632
= 15009 1
+ 15207 51
+ 15211 51
= 15646 1
+ 51 15004
+ 1 15648
spec 13175 15004 13177
+ 15004 51
+ 1 15651
+ 925 51
+ 5 15653
= 15654 8
= 15074 15411
spec 15 15004 1976
spec 15656 51 15657
refl 15652
law 15659
subst 15655 15651 15648 15658 15660
spec 15247 51 15248
subst 15647 15652 15649 15661 15662
subst 15647 15649 15477 15650 15663
s 15207
= 1 15646
+ 15207 0
s 15667
+ 15211 0
s 15669
= 15670 193
add0 15207
law 15672
refl 15668
law 15674
subst 15671 15667 15207 15673 15675
addS 15207 0
law 15677
subst 15647 15668 15665 15676 15678
refl 15645
law 15680
subst 15666 15645 15665 15679 15681
= 15009 193
= 15008 1
* 304 1
* 2529 5
= 15686 1
+ 55 15004
+ 218 925
= 15689 15411
refl 15688
law 15691
subst 15690 55 1 12288 15692
spec 2532 1 15386
subst 15687 15688 15207 15693 15694
= 15008 64
refl 15639
law 15697
subst 15696 193 304 14275 15698
subst 15684 15685 15207 15695 15699
refl 15640
law 15701
subst 15683 15639 15207 15700 15702
subst 15644 15665 15645 15682 15703
subst 15644 15645 15477 15664 15704
refl 15641
law 15706
subst 15643 15640 15477 15705 15707
* 1 15009
= 15010 15709
s 193
= 8186 1
+ 304 51
+ 2529 51
= 15714 1
+ 51 7166
+ 51 4297
= 15717 304
refl 15716
law 15719
subst 15718 7166 304 14258 15720
spec 13695 51 14253
subst 15715 15716 15476 15721 15722
s 304
= 1 15714
+ 304 0
s 15726
+ 2529 0
s 15728
= 15729 193
add0 304
law 15731
refl 15727
law 15733
subst 15730 15726 304 15732 15734
addS 304 0
law 15736
subst 15715 15727 15724 15735 15737
refl 15713
law 15739
subst 15725 15713 15724 15738 15740
= 8186 193
refl 15711
law 15743
subst 15742 193 304 14275 15744
subst 15712 15724 15713 15741 15745
subst 15712 15713 15476 15723 15746
* 15711 15640
refl 15748
law 15749
subst 15710 15711 15476 15747 15750
subst 15011 15641 15478 15708 15751
subst 15011 15478 15019 15638 15752
subst 15011 15019 15022 15475 15753
subst 15007 193 5 7799 15754
mp 15000 15001 15755
intro 15756
mp 14997 1976 15757
intro 15758
gen 15759
mp 196 7792 15760
intro 15761
dne 15762
intro 15763
gen 15764
mp 933 14991 15765
intro 15766
mp 192 7993 7656
intro 15768
gen 15769
mp 924 15767 15770
intro 15771
imp 1263 908
imp 308 15773
all 15774
imp 15775 912
imp 15776 89
imp 15777 89
imp 308 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
imp 920 15783
all 15784
imp 1306 908
imp 308 15786
all 15787
imp 15788 200
imp 15789 89
imp 15790 89
imp 308 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
ind 920
= 59 168
imp 15798 89
all 15799
imp 15800 89
imp 1306 15801
imp 308 15802
all 15803
imp 102 89
imp 15804 15805
imp 15806 89
imp 15807 89
imp 483 15808
imp 15809 89
spec 15794 193 1976
mp 483 1976 14218
spec 3841 0 5009
mp 308 15813 1976
mp 1306 15814 1976
mp 1302 8162 15815
intro 15816
dne 15817
intro 15818
intro 15819
gen 15820
mp 15804 1976 15821
mp 102 15822 11066
intro 15823
mp 15807 15812 15824
intro 15825
mp 15810 15811 15826
intro 15827
mp 15796 15797 15828
imp 8323 908
imp 308 15830
all 15831
imp 15832 8077
imp 15833 89
imp 15834 89
imp 308 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
* 5 168
= 304 15841
imp 15842 89
all 15843
imp 15844 89
* 17 329
= 59 15846
imp 15847 89
all 15848
imp 15849 89
imp 1263 15850
imp 308 15851
all 15852
= 113 15841
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
imp 15853 15858
imp 15859 89
imp 15860 89
imp 15845 15861
imp 15862 89
spec 15838 15453 1976
spec 816 1 1976
spec 815 6 15865
mp 308 15866 1976
mp 1259 15867 8357
mp 15845 1976 15868
= 1 168
imp 15870 89
= 70 112
imp 15872 89
all 15873
imp 15874 89
= 70 148
imp 15876 89
all 15877
imp 15878 89
imp 15875 15879
spec 893 1 1976
spec 892 5 15881
spec 15880 168 15882
imp 562 993
imp 308 15884
spec 15885 1 1976
mp 308 15886 1976
spec 895 17 13529
spec 209 168 13527
mp 1263 15889 1976
mp 15871 15890 1976
mp 628 15888 15891
mp 451 15887 15892
mp 908 15883 15893
mp 15850 1976 15894
intro 15895
= 64 15841
spec 15848 5 1976
= 4648 15846
subst 1950 1 168 1976 2337
* 1 329
= 616 15901
spec 66 168 1976
spec 15902 5 15903
subst 15899 168 1 15900 15904
mp 15897 15898 15905
intro 15906
mp 15850 1976 15907
intro 15908
mp 15871 15896 15909
intro 15910
dne 15911
intro 15912
intro 15913
gen 15914
mp 15853 1976 15915
= 8 15841
imp 15917 89
all 15918
imp 15919 89
spec 3048 1 3049
spec 3668 15453 15921
mp 121 15922 1976
spec 903 1 1976
spec 902 6 15924
mp 1259 15925 8357
mp 15920 15923 15926
mp 15857 15916 15927
intro 15928
mp 15860 15869 15929
intro 15930
mp 15863 15864 15931
intro 15932
intro 15933
mp 121 1976 1976
intro 15935
intro 15936
mp 913 1976 15937
intro 15938
dne 15939
mp 121 15934 15940
intro 15941
mp 911 1976 1976
intro 15943
intro 15944
mp 913 1976 15945
intro 15946
dne 15947
mp 911 15942 15948
intro 15949
mp 914 1976 1976
intro 15951
intro 15952
mp 916 1976 15953
intro 15954
dne 15955
mp 914 15950 15956
intro 15957
mp 916 1976 10392
intro 15959
dne 15960
mp 308 15958 15961
intro 15962
mp 917 15963 1976
mp 15840 1976 15964
intro 15965
gen 15966
mp 919 1976 15967
intro 15968
dne 15969
intro 15970
gen 15971
mp 15785 15829 15972
gen 15973
mp 922 15772 15974
intro 15975
+ 2453 1
= 15977 69
imp 15978 89
all 15979
imp 15980 89
= 25 2453
imp 15982 89
all 15983
imp 15984 89
= 113 2455
imp 15986 89
all 15987
imp 15988 89
= 2962 5
imp 15990 89
all 15991
imp 15992 89
imp 15993 121
imp 15989 15994
spec 3669 11746 3670
spec 15995 59 15996
= 5 11746
imp 1446 121
spec 110 5 1976
spec 15999 11746 16000
= 1 2453
refl 11746
law 16003
subst 16002 11746 5 6071 16004
mp 15998 16001 16005
mp 15985 15997 16006
= 2962 148
imp 16008 89
all 16009
imp 16010 89
imp 308 16011
imp 3945 16012
all 3951
= 2135 148
imp 16015 89
all 16016
imp 16017 89
imp 108 16018
imp 7396 16019
all 16020
all 16021
spec 157 5 1976
spec 16022 5 16023
spec 16014 51 16024
spec 16013 1 16025
mp 10423 16026 10425
mp 308 16027 1976
mp 15981 16007 16028
intro 16029
gen 16030
gen 16031
mp 904 15976 16032
intro 16033
+ 4301 1
= 16035 4297
imp 16036 89
all 16037
imp 16038 89
= 6430 18
imp 16040 89
all 16041
imp 16042 89
imp 16043 3666
all 16044
spec 166 5 1976
spec 16045 1 16046
spec 164 51 16047
= 169 4297
imp 16049 89
all 16050
imp 16051 89
= 16035 168
imp 16053 89
all 16054
imp 16055 89
+ 6382 1
= 16057 329
imp 16058 89
all 16059
imp 16060 89
= 16057 5
imp 16062 89
all 16063
imp 16064 89
imp 4082 16065
imp 16061 16066
+ 6418 1
= 16068 17
imp 16069 89
all 16070
imp 16071 89
= 16068 5
imp 16073 89
all 16074
imp 16075 89
imp 108 16076
imp 16072 16077
all 16078
spec 125 4297 1976
spec 16079 6 16080
spec 16067 7166 16081
= 4297 6
imp 4303 16065
spec 110 4297 1976
spec 16084 6 16085
refl 6
law 16087
subst 15870 6 2529 4320 16088
subst 4303 2529 6 16089 4300
mp 16083 16086 16090
mp 16056 16082 16091
= 7 4297
imp 16093 89
all 16094
imp 16095 89
imp 186 4082
imp 7404 16097
spec 10482 193 10483
spec 16098 7166 16099
mp 173 16100 1976
= 193 7166
imp 14256 186
spec 110 193 1976
spec 16103 7166 16104
subst 14259 7166 304 14258 14273
subst 14256 304 7166 16106 14275
mp 16102 16105 16107
mp 16096 16101 16108
mp 16052 16092 16109
mp 16039 16048 16110
intro 16111
gen 16112
gen 16113
mp 897 16034 16114
intro 16115
= 2475 934
imp 16117 89
all 16118
imp 16119 89
* 112 64
= 16121 69
spec 16118 64 1976
* 127 1307
= 16124 1
* 882 5
* 1439 17
= 16127 4648
refl 16126
law 16129
subst 16128 882 17 1976 16130
= 1 16127
spec 6302 5 6308
subst 16132 16126 16121 16133 16130
subst 16125 16126 69 16131 16134
mp 16122 16123 16135
intro 16136
mp 16120 1976 16137
intro 16138
gen 16139
mp 885 1976 16140
intro 16141
dne 16142
intro 16143
gen 16144
gen 16145
gen 16146
mp 894 16116 16147
intro 16148
= 7 355
imp 16150 89
all 16151
imp 16152 89
imp 503 505
imp 393 505
= 330 253
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 451 16160
imp 16161 89
imp 16162 89
imp 6736 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 387 16168
imp 495 16169
imp 16170 89
imp 16155 16171
imp 16172 89
imp 16173 89
imp 16154 16174
imp 16175 89
imp 859 16176
imp 204 16177
imp 797 16178
imp 387 16179
imp 495 16180
imp 1665 393
= 563 691
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 562 16187
imp 16188 89
imp 16189 89
imp 3215 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 499 16195
imp 1660 16196
imp 16197 89
imp 506 16198
imp 16199 89
imp 16200 89
imp 16182 16201
imp 16202 89
imp 16159 16203
imp 451 16204
imp 1554 16205
imp 499 16206
imp 1660 16207
all 16208
= 563 310
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 562 16214
imp 16215 89
imp 16216 89
imp 6814 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 499 16222
imp 3141 16223
imp 16224 89
imp 506 16225
imp 16226 89
imp 16227 89
imp 8520 16228
imp 16229 89
imp 8030 16230
imp 451 16231
imp 8026 16232
imp 499 16233
imp 3141 16234
all 16235
all 16236
spec 592 17 1976
spec 16237 1 16238
spec 16209 5 16239
spec 16181 1 16240
mp 383 16241 1976
imp 797 308
imp 1554 308
all 16244
spec 835 17 1976
spec 3839 17 3844
mp 1483 16247 3846
mp 383 16248 1976
mp 499 16246 16249
spec 16245 5 16250
spec 16243 1 16251
mp 831 16252 1976
mp 308 16242 16253
mp 831 16254 1976
mp 92 16255 13276
+ 219 1
= 16257 355
imp 16258 89
all 16259
imp 16260 89
= 7 219
imp 16262 89
all 16263
imp 16264 89
= 169 9058
imp 16266 89
all 16267
imp 16268 89
+ 9058 1
= 16270 5
imp 16271 89
all 16272
imp 16273 89
imp 16274 186
imp 16269 16275
s 55
spec 13314 16277 13315
spec 16276 4648 16278
= 193 16277
spec 16103 16277 16104
= 1 219
= 219 1
= 219 193
refl 16277
law 16285
subst 16284 55 1 12288 16286
subst 16283 193 7166 14274 16287
subst 16283 7166 304 14258 16288
subst 16282 16277 304 16289 16286
subst 14256 304 16277 16290 14275
mp 16280 16281 16291
mp 16265 16279 16292
= 1813 355
imp 16294 89
all 16295
imp 16296 89
= 16257 148
imp 16298 89
all 16299
imp 16300 89
= 16270 146
imp 16302 89
all 16303
imp 16304 89
imp 3924 16274
imp 16305 16306
+ 9021 1
= 16308 17
imp 16309 89
all 16310
imp 16311 89
= 16308 5
imp 16313 89
all 16314
imp 16315 89
imp 108 16316
imp 16312 16317
all 16318
spec 125 16277 1976
spec 16319 70 16320
spec 16307 4648 16321
= 16270 1439
imp 16323 89
all 16324
imp 16325 89
imp 108 16326
imp 387 16327
imp 495 16328
= 16270 2908
imp 16330 89
all 16331
imp 16332 89
imp 108 16333
imp 387 16334
imp 1660 16335
all 16336
= 16270 148
imp 16338 89
all 16339
imp 16340 89
imp 108 16341
imp 387 16342
imp 383 16343
all 16344
all 16345
spec 852 51 1976
spec 16346 17 16347
spec 16337 1 16348
spec 16329 1 16349
mp 383 16350 1976
mp 308 16351 16253
mp 92 16352 13276
mp 16301 16322 16353
spec 7027 4648 7028
mp 13735 16355 13767
mp 16297 16354 16356
mp 16261 16293 16357
mp 16153 16256 16358
intro 16359
intro 16360
gen 16361
gen 16362
gen 16363
mp 881 16149 16364
intro 16365
+ 14330 1
= 16367 148
imp 16368 89
all 16369
imp 16370 89
= 842 14330
imp 16372 89
all 16373
imp 16374 89
= 1565 10095
imp 16376 89
all 16377
imp 16378 89
+ 10095 1
= 16380 5
imp 16381 89
all 16382
imp 16383 89
= 1565 5
imp 16385 89
all 16386
imp 16387 89
imp 16384 16388
imp 16379 16389
= 6203 17
imp 16391 89
all 16392
imp 16393 89
= 6203 5
imp 16395 89
all 16396
imp 16397 89
imp 108 16398
imp 16394 16399
all 16400
spec 125 13641 1976
spec 16401 3526 16402
spec 16390 70 16403
+ 146 51
+ 16405 1
= 16406 14330
imp 16407 89
all 16408
imp 16409 89
= 842 16405
imp 16411 89
all 16412
imp 16413 89
+ 1563 51
= 1565 16415
imp 16416 89
all 16417
imp 16418 89
+ 16415 1
= 16420 5
imp 16421 89
all 16422
imp 16423 89
imp 16424 16388
imp 16419 16425
+ 148 51
spec 16401 16427 16402
spec 16426 3526 16428
= 13641 16427
= 841 1
imp 16431 16388
spec 110 13641 1976
spec 16432 16427 16433
= 1 16405
= 16405 1
spec 14520 51 14521
= 16405 7166
refl 16427
law 16439
subst 16438 148 355 13073 16440
subst 16436 13862 13661 16437 16441
subst 16435 16427 13661 16442 16440
s 355
+ 8894 51
= 1 16445
= 16445 1
+ 8894 0
s 16448
= 16449 193
add0 355
law 16451
refl 13868
law 16453
subst 16450 13867 355 16452 16454
addS 355 0
law 16456
subst 16447 13868 16444 16455 16457
refl 13862
law 16459
subst 16446 13862 16444 16458 16460
= 841 193
refl 13641
law 16463
subst 16462 148 355 13073 16464
subst 16431 16444 13862 16461 16465
subst 16431 13862 13661 16437 16466
subst 16431 13661 16427 16443 16467
mp 16430 16434 16468
mp 16414 16429 16469
+ 146 17
+ 16471 1
= 16472 14330
imp 16473 89
all 16474
imp 16475 89
= 16406 16471
imp 16477 89
all 16478
imp 16479 89
+ 1563 112
= 16420 16481
imp 16482 89
all 16483
imp 16484 89
+ 16481 1
= 16486 5
imp 16487 89
all 16488
imp 16489 89
imp 16490 16424
imp 16485 16491
+ 6201 51
+ 16493 1
= 16494 17
imp 16495 89
all 16496
imp 16497 89
= 16494 5
imp 16499 89
all 16500
imp 16501 89
imp 108 16502
imp 16498 16503
all 16504
+ 148 5
spec 125 16427 1976
spec 16505 16506 16507
spec 16492 3526 16508
= 147 146
imp 16510 89
all 16511
imp 16512 89
= 3927 1563
imp 16514 89
all 16515
imp 16516 89
+ 1563 5
= 16420 16518
imp 16519 89
all 16520
imp 16521 89
imp 308 16522
imp 16517 16523
+ 6201 1
= 16525 6201
imp 16526 89
all 16527
imp 16528 89
+ 6201 17
+ 16530 1
+ 6201 5
= 16531 16532
imp 16533 89
all 16534
imp 16535 89
imp 108 16536
imp 16529 16537
all 16538
* 309 252
+ 16540 1
= 16541 112
imp 16542 89
all 16543
imp 16544 89
+ 16540 17
+ 16546 1
= 16547 135
imp 16548 89
all 16549
imp 16550 89
imp 108 16551
imp 16545 16552
all 16553
all 16554
spec 144 148 1976
spec 16555 148 16556
spec 16539 51 16557
spec 16524 5 16558
spec 92 148 1976
mp 16513 16559 16560
mp 387 16561 1976
mp 16480 16509 16562
= 16506 3526
= 16471 1
imp 16565 16490
spec 110 16506 1976
spec 16566 3526 16567
= 1 14330
subst 16569 3526 14652 14802 14800
+ 355 5
spec 14520 5 14521
= 16471 42
refl 16506
law 16574
subst 16573 148 355 13073 16575
subst 16565 16571 14652 16572 16576
subst 16565 14652 3526 16570 16577
mp 16564 16568 16578
mp 16476 16563 16579
mp 16410 16470 16580
mp 16375 16404 16581
= 16380 1439
imp 16583 89
all 16584
imp 16585 89
imp 121 16586
imp 4426 16587
* 748 17
+ 16589 1
= 16590 2908
imp 16591 89
all 16592
imp 16593 89
imp 108 16594
imp 4436 16595
all 16596
* 2037 17
+ 16598 1
= 16599 148
imp 16600 89
all 16601
imp 16602 89
imp 108 16603
imp 4449 16604
all 16605
all 16606
spec 157 329 1976
spec 16607 17 16608
spec 16597 5 16609
spec 16588 1 16610
mp 840 16611 1976
mp 108 16612 1976
mp 16371 16582 16613
intro 16614
intro 16615
intro 16616
gen 16617
gen 16618
gen 16619
gen 16620
mp 853 16366 16621
intro 16622
imp 783 308
all 16624
imp 833 16625
all 16626
imp 720 308
all 16628
ind 833
imp 354 721
spec 723 5 1976
spec 16631 1 16632
mp 720 16633 1976
subst 1950 1 51 16634 2337
subst 308 51 1 16635 7160
intro 16636
gen 16637
mp 16629 16630 16638
= 5 6292
imp 16640 89
imp 6736 16641
imp 16642 89
imp 16643 89
all 16644
imp 16645 89
imp 6677 16646
imp 6120 89
imp 5929 16648
all 16649
spec 808 17 1976
spec 16650 5 16651
spec 16647 1 16652
mp 783 16653 1976
mp 799 1976 1976
intro 16655
intro 16656
mp 801 1976 16657
intro 16658
dne 16659
subst 1406 5 798 16660 6276
spec 815 112 15865
imp 6736 308
spec 16663 1 1976
mp 797 1976 1976
intro 16665
intro 16666
mp 801 1976 16667
intro 16668
dne 16669
mp 797 16664 16670
mp 308 16662 16671
mp 945 16672 1976
subst 308 798 5 16661 16673
mp 387 1976 16674
intro 16675
gen 16676
mp 804 16654 16677
intro 16678
dne 16679
intro 16680
gen 16681
intro 16682
gen 16683
mp 16627 16639 16684
intro 16685
gen 16686
mp 836 16623 16687
intro 16688
+ 13815 1
= 16690 69
imp 16691 89
all 16692
imp 16693 89
= 304 13815
imp 16695 89
all 16696
imp 16697 89
= 16690 5
imp 16699 89
all 16700
imp 16701 89
imp 16702 308
imp 16698 16703
spec 3842 13815 3843
spec 16704 59 16705
= 51 13815
= 51 1
imp 16708 308
spec 110 51 1976
spec 16709 13815 16710
= 1 13815
refl 13815
law 16713
subst 16712 13815 51 13830 16714
mp 16707 16711 16715
mp 16698 16706 16716
= 16690 148
imp 16718 89
all 16719
imp 16720 89
imp 308 16721
imp 499 16722
= 11282 1439
imp 16724 89
all 16725
imp 16726 89
imp 108 16727
imp 945 16728
all 16729
spec 11297 5 11298
spec 16730 51 16731
spec 16723 1 16732
mp 387 16733 1976
mp 308 16734 1976
mp 16694 16717 16735
intro 16736
intro 16737
gen 16738
gen 16739
mp 817 16689 16740
intro 16741
imp 6742 89
= 112 5061
imp 16744 89
imp 6780 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
s 14862
= 7 16751
imp 16752 89
all 16753
imp 16754 89
* 1 16751
+ 16756 5
= 112 16757
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 16755 16762
imp 16763 89
imp 16764 89
all 16765
imp 8991 89
all 16767
imp 16768 89
all 16769
spec 746 5 1976
spec 16770 1 16771
spec 744 112 16772
= 127 6156
imp 16774 89
imp 6880 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
spec 16778 1 1976
= 127 225
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 223 16786
imp 16787 89
= 395 244
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 242 16793
imp 16794 89
= 395 519
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
imp 518 16800
imp 16801 89
imp 16795 16802
imp 1605 16803
all 16804
all 16805
= 169 1610
imp 16807 89
all 16808
imp 16809 89
+ 1615 17
= 127 16811
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
imp 16810 16816
imp 16817 89
imp 16818 89
imp 16806 16819
imp 16820 89
imp 16821 89
imp 16788 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
spec 6778 17 1976
= 217 9058
imp 16829 89
all 16830
imp 16831 89
+ 9063 51
= 112 16833
imp 16834 89
all 16835
imp 16836 89
imp 16837 89
imp 16832 16838
imp 16839 89
* 256 127
s 16841
= 403 16842
imp 16843 89
all 16844
imp 16845 89
* 1 16842
+ 16847 401
= 252 16848
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 16846 16853
imp 16854 89
imp 1208 16855
imp 510 16856
all 16857
all 16858
imp 16859 16765
imp 16860 89
imp 16861 89
imp 16840 16862
imp 16863 89
spec 16825 5 1976
mp 16840 1976 1976
= 330 2100
imp 16867 89
all 16868
imp 16869 89
* 1264 252
s 16871
= 514 16872
imp 16873 89
all 16874
imp 16875 89
* 1 16872
+ 16877 512
= 395 16878
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 16876 16883
imp 16884 89
imp 9799 16885
imp 16870 16886
* 256 395
s 16888
= 1672 16889
imp 16890 89
all 16891
imp 16892 89
* 1 16889
+ 16894 1670
= 309 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
imp 1084 16902
imp 2635 16903
all 16904
spec 16905 5 1976
spec 16887 1 16906
= 3225 2037
imp 16908 89
all 16909
imp 16910 89
imp 10027 4082
imp 4753 16912
spec 10482 395 10483
spec 16913 748 16914
mp 510 16915 1976
spec 102 395 1976
mp 16911 16916 16917
mp 6124 16907 16918
mp 1208 16919 1976
intro 16920
intro 16921
gen 16922
gen 16923
mp 16859 1976 16924
mp 16764 16925 1976
intro 16926
mp 16861 16866 16927
intro 16928
mp 16864 16865 16929
intro 16930
mp 16827 16828 16931
intro 16932
mp 6780 1976 16933
* 6128 17
s 16935
= 693 16936
imp 16937 89
all 16938
imp 16939 89
* 1 16936
+ 16941 691
= 112 16942
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
imp 16940 16947
imp 16948 89
= 563 16936
imp 16950 89
all 16951
imp 16952 89
+ 16941 127
= 112 16954
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
imp 16953 16959
imp 16960 89
* 2557 112
s 16962
= 1717 16963
imp 16964 89
all 16965
imp 16966 89
* 1 16963
+ 16968 252
= 127 16969
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
imp 16967 16974
imp 16975 89
= 7 16963
imp 16977 89
all 16978
imp 16979 89
+ 16968 5
= 127 16981
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 16980 16986
imp 16987 89
imp 16988 4155
imp 16976 16989
* 2639 127
s 16991
= 169 16992
imp 16993 89
all 16994
imp 16995 89
* 1 16992
+ 16997 17
= 252 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16996 17003
imp 17004 89
= 7 16992
imp 17006 89
all 17007
imp 17008 89
+ 16997 5
= 252 17010
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
imp 17009 17015
imp 17016 89
imp 17017 104
imp 17005 17018
all 17019
imp 9799 104
imp 9787 17021
all 17022
all 17023
= 309 664
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 662 17029
imp 17030 89
= 309 676
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 675 17036
imp 17037 89
imp 17038 104
imp 17031 17039
all 17040
all 17041
all 17042
spec 689 17 1976
spec 17043 5 17044
spec 17024 420 17045
spec 17020 112 17046
spec 16990 5061 17047
mp 16961 17048 1976
= 2036 748
imp 17050 89
all 17051
imp 17052 89
* 748 112
s 17054
= 7 17055
imp 17056 89
all 17057
imp 17058 89
* 1 17055
+ 17060 5
= 127 17061
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
imp 17059 17066
imp 17067 89
= 312 16963
imp 17069 89
all 17070
imp 17071 89
+ 16968 310
= 127 17073
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
imp 17072 17078
imp 17079 89
imp 17068 17080
imp 17053 17081
imp 6124 16856
all 17083
spec 17084 127 1976
spec 17082 1 17085
spec 92 420 1976
mp 2631 17086 17087
mp 16764 17088 1976
mp 16949 17049 17089
mp 16744 16934 17090
intro 17091
mp 16747 16781 17092
intro 17093
mp 16780 1976 17094
intro 17095
gen 17096
mp 16766 16773 17097
intro 17098
dne 17099
intro 17100
mp 771 1976 1976
intro 17102
intro 17103
mp 773 1976 17104
intro 17105
dne 17106
mp 771 17101 17107
intro 17108
mp 755 1976 1976
intro 17110
intro 17111
mp 773 1976 17112
intro 17113
dne 17114
mp 755 17109 17115
intro 17116
mp 774 1976 1976
intro 17118
intro 17119
mp 776 1976 17120
intro 17121
dne 17122
mp 774 17117 17123
intro 17124
mp 776 1976 9689
intro 17126
dne 17127
mp 232 17125 17128
intro 17129
mp 777 17130 1976
mp 16750 1976 17131
intro 17132
gen 17133
mp 779 1976 17134
intro 17135
dne 17136
mp 16743 1976 17137
intro 17138
gen 17139
mp 782 1976 17140
intro 17141
dne 17142
intro 17143
gen 17144
gen 17145
gen 17146
mp 809 16742 17147
intro 17148
imp 651 89
all 17150
+ 1032 5
= 17152 17
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 675 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
* 193 5
spec 735 17163 1976
spec 17162 17 17164
imp 683 89
all 17166
imp 17167 89
spec 17166 1 1976
= 17152 252
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 675 17174
imp 17175 89
imp 17176 683
* 958 1
+ 17178 5
= 17179 395
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 8859 17184
imp 17185 89
imp 17186 8868
all 17187
= 644 309
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
imp 242 17193
imp 17194 89
= 309 244
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 242 17200
imp 17201 89
imp 17195 17202
all 17203
all 17204
spec 740 112 1976
spec 17205 17 17206
spec 17188 5 17207
spec 17177 1 17208
mp 651 17209 1976
mp 251 17169 17210
intro 17211
mp 17168 1976 17212
intro 17213
gen 17214
mp 17151 17165 17215
intro 17216
dne 17217
gen 17218
gen 17219
gen 17220
mp 747 17149 17221
intro 17222
mp 242 1976 1976
intro 17224
intro 17225
mp 650 1976 17226
intro 17227
dne 17228
mp 242 1976 17229
mp 648 1976 1976
intro 17231
intro 17232
mp 650 1976 17233
intro 17234
dne 17235
spec 666 1 1976
+ 11171 17
= 17238 42
= 1032 663
spec 66 238 1976
spec 17240 1 17241
refl 644
law 17243
subst 17239 643 243 17242 17244
= 1 17238
subst 17246 644 127 1976 17244
subst 3112 644 244 17245 17247
mp 245 17237 17248
intro 17249
mp 668 1976 17250
intro 17251
gen 17252
mp 647 17236 17253
intro 17254
dne 17255
mp 248 17230 17256
intro 17257
intro 17258
gen 17259
gen 17260
gen 17261
gen 17262
mp 741 17223 17263
intro 17264
= 629 168
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
imp 628 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 734 17275
all 17276
= 7804 0
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 7803 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
ind 734
+ 58 0
= 17289 0
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
imp 483 17294
imp 17295 89
spec 17285 0 1976
* 193 0
+ 17298 0
= 17299 0
spec 17291 0 1976
* 6 0
+ 17302 0
= 17303 1
mul0 193
law 17305
add0 17298
law 17307
subst 17304 17298 0 17306 17308
mp 17300 17301 17309
intro 17310
mp 17293 15812 17311
intro 17312
mp 17296 17297 17313
intro 17314
mp 17287 17288 17315
+ 600 5
= 17317 329
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 7819 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
mp 728 1976 1976
intro 17328
intro 17329
mp 730 1976 17330
intro 17331
dne 17332
+ 14403 5
= 17334 420
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
imp 7834 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
= 6 329
imp 17345 89
= 9097 420
imp 17347 89
all 17348
imp 17349 89
+ 600 168
= 17351 329
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 17350 17356
imp 17357 89
spec 17342 6 1976
imp 4296 89
= 1265 5
imp 17361 89
all 17362
imp 17363 89
imp 17360 17364
imp 4082 17365
spec 210 6 1976
spec 17366 329 17367
mp 10431 17368 1976
mp 17346 17369 1976
mp 17350 1976 17370
+ 616 6
= 17372 168
spec 17353 1 1976
+ 421 168
= 17375 1
s 629
+ 421 17
s 17378
= 17379 193
refl 17377
law 17381
subst 17380 629 17 1976 17382
addS 616 5
law 17384
subst 17376 17377 168 17383 17385
mp 17373 17374 17386
intro 17387
mp 17355 17371 17388
intro 17389
mp 17358 17359 17390
intro 17391
mp 17344 1976 17392
intro 17393
+ 600 0
= 17395 329
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
imp 7356 17400
imp 17401 89
spec 17342 0 1976
spec 483 112 1976
mp 7356 1976 17404
* 329 193
+ 17406 0
= 17407 168
spec 17397 193 1976
* 420 6
+ 17410 0
= 17411 1
+ 616 329
+ 421 420
= 17414 1
+ 64 1
+ 64 168
= 17416 17417
= 1 420
subst 15870 6 329 1976 16088
subst 17419 329 6 17420 4184
+ 58 6
refl 17422
law 17423
subst 17418 6 329 17421 17424
subst 17415 17372 168 17386 17425
mulS 329 1
law 17427
add0 17406
law 17429
subst 17412 17406 17413 17428 17430
subst 17412 17413 168 17426 17431
mp 17408 17409 17432
intro 17433
mp 17399 17405 17434
intro 17435
mp 17402 17403 17436
intro 17437
mp 17344 1976 17438
intro 17439
mp 17346 17394 17440
intro 17441
dne 17442
mp 17344 1976 17443
intro 17444
gen 17445
mp 727 17333 17446
intro 17447
dne 17448
intro 17449
mp 628 1976 1976
intro 17451
intro 17452
mp 730 1976 17453
intro 17454
dne 17455
mp 628 17450 17456
mp 17327 1976 17457
intro 17458
gen 17459
mp 733 1976 17460
intro 17461
dne 17462
intro 17463
gen 17464
mp 17277 17316 17465
gen 17466
mp 736 17265 17467
intro 17468
= 17 51
= 563 9058
imp 17471 89
all 17472
imp 17473 89
+ 9063 127
= 112 17475
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 17474 17480
imp 17481 89
imp 9071 4696
imp 17482 17483
= 169 9021
imp 17485 89
all 17486
imp 17487 89
+ 9026 17
= 127 17489
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
imp 17488 17494
imp 17495 89
= 7 9021
imp 17497 89
all 17498
imp 17499 89
+ 9026 5
= 127 17501
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
imp 17500 17506
imp 17507 89
imp 17508 104
imp 17496 17509
all 17510
= 395 664
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
imp 662 17516
imp 17517 89
= 395 676
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
imp 675 17523
imp 17524 89
imp 17525 104
imp 17518 17526
all 17527
all 17528
all 17529
spec 689 5 1976
spec 17530 1 17531
spec 687 0 17532
spec 17511 17 17533
spec 17484 51 17534
mp 342 17535 1976
mp 232 17536 1976
intro 17537
mp 342 1976 1976
intro 17539
intro 17540
mp 710 1976 17541
intro 17542
dne 17543
mp 342 17538 17544
intro 17545
mp 709 1976 1976
intro 17547
intro 17548
mp 710 1976 17549
intro 17550
dne 17551
mp 709 17546 17552
intro 17553
mp 711 1976 1976
intro 17555
intro 17556
mp 713 1976 17557
intro 17558
dne 17559
mp 711 17554 17560
intro 17561
mp 713 1976 9689
intro 17563
dne 17564
mp 232 17562 17565
intro 17566
mp 714 17567 1976
mp 17470 1976 17568
intro 17569
gen 17570
mp 716 1976 17571
intro 17572
dne 17573
mp 7073 1976 17574
intro 17575
gen 17576
mp 719 1976 17577
intro 17578
dne 17579
intro 17580
gen 17581
gen 17582
mp 724 17469 17583
intro 17584
+ 1032 17
= 17586 252
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
imp 662 17591
imp 17592 89
+ 11323 112
= 17594 395
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
imp 11152 17599
imp 17600 89
= 7 10539
imp 17602 89
all 17603
imp 17604 89
+ 11323 5
= 17606 395
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
imp 17605 17611
imp 17612 89
imp 17613 1446
imp 17601 17614
+ 11335 17
= 17616 309
imp 17617 89
all 17618
imp 17619 89
imp 17620 89
imp 10574 17621
imp 17622 89
= 7 10570
imp 17624 89
all 17625
imp 17626 89
+ 11335 5
= 17628 309
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
imp 17627 17633
imp 17634 89
imp 17635 104
imp 17623 17636
all 17637
= 617 400
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
imp 615 17643
imp 17644 89
= 629 400
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
imp 628 17650
imp 17651 89
imp 17652 104
imp 17645 17653
all 17654
all 17655
spec 641 127 1976
spec 17656 237 17657
spec 17638 5 17658
spec 17615 1 17659
+ 10544 5
= 395 17661
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
imp 17605 17666
imp 17667 89
imp 17668 17613
+ 11357 5
= 17670 309
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 1075 17675
imp 17676 89
imp 1084 17677
all 17678
= 400 244
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 242 17684
imp 17685 89
= 644 400
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 242 17691
imp 17692 89
imp 17686 17693
all 17694
all 17695
spec 655 127 1976
spec 17696 112 17697
spec 17679 17 17698
spec 17669 5 17699
mp 671 17700 1976
mp 17593 17660 17701
spec 17669 1 17699
mp 683 17703 1976
mp 17176 17702 17704
intro 17705
intro 17706
gen 17707
gen 17708
gen 17709
gen 17710
gen 17711
mp 690 17585 17712
intro 17713
mp 250 1976 17226
intro 17715
dne 17716
mp 242 1976 17717
spec 17588 1 1976
= 17238 1
subst 17720 244 127 11096 17245
mp 645 17719 17721
intro 17722
mp 17590 1976 17723
intro 17724
gen 17725
mp 247 11089 17726
intro 17727
dne 17728
mp 648 17718 17729
intro 17730
intro 17731
gen 17732
gen 17733
gen 17734
gen 17735
mp 656 17714 17736
intro 17737
imp 602 89
all 17739
= 598 17378
= 7511 4275
= 127 112
imp 17742 17743
spec 7516 17 7517
spec 17744 421 17745
+ 14862 127
= 17747 1
= 395 1
+ 14403 112
+ 14862 112
= 17750 17751
spec 2389 1 2390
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
+ 14403 127
= 17764 395
imp 17765 204
imp 17763 17766
imp 17761 17767
= 1717 2037
imp 17769 89
all 17770
imp 17771 89
+ 1609 127
= 17773 309
* 748 1
+ 17775 252
= 17776 309
imp 17777 204
imp 17774 17778
imp 17772 17779
all 17780
= 2036 2100
imp 17782 89
all 17783
imp 17784 89
+ 2038 252
= 17786 400
* 2037 1
+ 17788 17
= 17789 400
imp 17790 204
imp 17787 17791
imp 17785 17792
all 17793
all 17794
= 563 2158
imp 17796 89
all 17797
imp 17798 89
+ 2101 112
= 17800 511
* 2100 1
+ 17802 17
= 17803 511
imp 17804 204
imp 17801 17805
imp 17799 17806
all 17807
all 17808
all 17809
all 7446
spec 610 252 1976
spec 17811 127 17812
spec 17810 17 17813
spec 17795 112 17814
spec 17781 1 17815
spec 17768 5 17816
mp 17757 17817 1976
mp 602 17818 1976
mp 599 17819 1976
mp 108 17753 17820
= 1717 748
imp 17822 89
all 17823
imp 17824 89
= 17747 395
= 17750 395
imp 17827 451
imp 17826 17828
imp 17825 17829
= 2036 2037
imp 17831 89
all 17832
imp 17833 89
+ 1609 252
= 17835 309
+ 17775 127
= 17837 309
imp 17838 204
imp 17836 17839
imp 17834 17840
all 17841
= 2099 2100
imp 17843 89
all 17844
imp 17845 89
+ 2038 395
= 17847 400
imp 17848 17791
imp 17846 17849
all 17850
all 17851
spec 17810 112 17813
spec 17852 17 17853
spec 17842 5 17854
spec 17830 1 17855
mp 597 17856 1976
mp 599 17857 1976
mp 602 17858 1976
mp 204 17821 17859
subst 1406 5 1 17860 6276
subst 1950 1 5 17861 2337
refl 17378
law 17863
subst 17752 5 1 17862 17864
= 1 17762
refl 601
law 17867
subst 17866 601 252 1976 17868
subst 17749 601 17378 17865 17869
subst 17748 252 17378 17870 1976
mp 17741 17746 17871
mp 6890 1976 17872
intro 17873
gen 17874
mp 17740 1976 17875
intro 17876
dne 17877
mp 37 1976 17878
intro 17879
gen 17880
mp 620 1976 17881
intro 17882
dne 17883
intro 17884
mp 633 1976 1976
intro 17886
intro 17887
mp 635 1976 17888
intro 17889
dne 17890
mp 633 17885 17891
intro 17892
mp 635 1976 17453
intro 17894
dne 17895
mp 628 17893 17896
intro 17897
mp 636 17898 1976
intro 17899
mp 621 1976 1976
intro 17901
intro 17902
mp 623 1976 17903
intro 17904
dne 17905
mp 621 17900 17906
intro 17907
intro 7850
intro 17909
mp 623 1976 17910
intro 17911
dne 17912
mp 615 17908 17913
intro 17914
mp 624 17915 1976
intro 17916
intro 17917
gen 17918
gen 17919
gen 17920
gen 17921
mp 642 17738 17922
intro 17923
s 17747
+ 17925 1
= 17926 17747
imp 17927 89
all 17928
imp 17929 89
spec 181 598 1976
+ 17762 1
= 17932 17747
imp 17933 89
all 17934
imp 17935 89
= 17926 17762
imp 17937 89
all 17938
imp 17939 89
+ 17054 252
s 17941
+ 17942 1
+ 16589 127
= 17943 17944
imp 17945 89
all 17946
imp 17947 89
+ 17944 1
= 17949 5
imp 17950 89
all 17951
imp 17952 89
= 17943 5
imp 17954 89
all 17955
imp 17956 89
imp 17953 17957
imp 17948 17958
* 2037 127
+ 17960 395
s 17961
+ 17962 1
= 17963 17
imp 17964 89
all 17965
imp 17966 89
= 17963 5
imp 17968 89
all 17969
imp 17970 89
imp 108 17971
imp 17967 17972
all 17973
s 598
spec 125 17975 1976
spec 17974 601 17976
spec 17959 598 17977
+ 14862 531
+ 17979 1
= 17980 17762
imp 17981 89
all 17982
imp 17983 89
= 17926 17979
imp 17985 89
all 17986
imp 17987 89
+ 17054 748
= 17943 17989
imp 17990 89
all 17991
imp 17992 89
+ 17989 1
= 17994 5
imp 17995 89
all 17996
imp 17997 89
imp 17998 17957
imp 17993 17999
spec 17974 17414 17976
spec 18000 601 18001
+ 14862 420
+ 18003 1
= 18004 17979
imp 18005 89
all 18006
imp 18007 89
= 17926 18003
imp 18009 89
all 18010
imp 18011 89
+ 17054 531
= 17943 18013
imp 18014 89
all 18015
imp 18016 89
+ 18013 1
= 18018 5
imp 18019 89
all 18020
imp 18021 89
imp 18022 17957
imp 18017 18023
+ 421 329
spec 17974 18025 17976
spec 18024 17414 18026
= 17975 18025
= 17925 1
imp 18029 17957
spec 110 17975 1976
spec 18030 18025 18031
= 1 18003
addS 421 112
law 18034
refl 18025
law 18036
subst 18033 18025 17975 18035 18037
mp 18028 18032 18038
mp 18012 18027 18039
+ 14862 1
= 18041 14862
imp 18042 89
all 18043
imp 18044 89
+ 17054 1
= 18046 17054
imp 18047 89
all 18048
imp 18049 89
+ 17054 5
= 18018 18051
imp 18052 89
all 18053
imp 18054 89
imp 4026 18055
imp 18050 18056
+ 17960 1
= 18058 17960
imp 18059 89
all 18060
imp 18061 89
+ 17960 17
+ 18063 1
+ 17960 5
= 18064 18065
imp 18066 89
all 18067
imp 18068 89
imp 108 18069
imp 18062 18070
all 18071
+ 9551 1
= 18073 112
imp 18074 89
all 18075
imp 18076 89
+ 9551 17
+ 18078 1
= 18079 135
imp 18080 89
all 18081
imp 18082 89
imp 108 18083
imp 18077 18084
all 18085
all 18086
spec 144 421 1976
spec 18087 421 18088
spec 18072 329 18089
spec 18057 420 18090
spec 92 421 1976
mp 18045 18091 18092
mp 597 18093 1976
mp 18008 18040 18094
mp 17988 18002 18095
+ 532 1
= 18097 17762
imp 18098 89
all 18099
imp 18100 89
= 17980 532
imp 18102 89
all 18103
imp 18104 89
= 17994 16589
imp 18106 89
all 18107
imp 18108 89
= 16590 5
imp 18110 89
all 18111
imp 18112 89
imp 18113 17998
imp 18109 18114
+ 17960 2037
+ 18116 1
= 18117 17
imp 18118 89
all 18119
imp 18120 89
= 18117 5
imp 18122 89
all 18123
imp 18124 89
imp 108 18125
imp 18121 18126
all 18127
spec 125 17414 1976
spec 18128 600 18129
spec 18115 601 18130
* 531 168
+ 18132 1
= 18133 532
imp 18134 89
all 18135
imp 18136 89
= 17980 18132
imp 18138 89
all 18139
imp 18140 89
* 748 329
= 17994 18142
imp 18143 89
all 18144
imp 18145 89
+ 18142 1
= 18147 5
imp 18148 89
all 18149
imp 18150 89
imp 18151 17998
imp 18146 18152
spec 18128 17410 18129
spec 18153 600 18154
= 17414 17410
= 17979 1
imp 18157 17998
spec 110 17414 1976
spec 18158 17410 18159
= 1 18132
mulS 420 5
law 18162
refl 17410
law 18164
subst 18161 17410 17414 18163 18165
mp 18156 18160 18166
mp 18141 18155 18167
= 18147 1609
imp 18169 89
all 18170
imp 18171 89
imp 4082 18172
imp 17053 18173
= 2099 2037
imp 18175 89
all 18176
imp 18177 89
= 16599 2038
imp 18179 89
all 18180
imp 18181 89
imp 108 18182
imp 18178 18183
all 18184
= 2706 112
imp 18186 89
all 18187
imp 18188 89
* 2100 17
+ 18190 1
= 18191 148
imp 18192 89
all 18193
imp 18194 89
imp 108 18195
imp 18189 18196
all 18197
all 18198
spec 157 420 1976
spec 18199 420 18200
spec 18185 6 18201
spec 18174 1 18202
mp 2631 18203 17087
mp 186 18204 1976
mp 18137 18168 18205
mp 18105 18131 18206
= 601 601
spec 18099 17 1976
mp 18208 18209 17868
intro 18210
mp 18101 18207 18211
mp 17984 18096 18212
mp 17940 17978 18213
= 601 598
= 17762 1
imp 18216 17953
spec 110 601 1976
spec 18217 598 18218
= 1 17747
refl 598
law 18221
subst 18220 598 252 1976 18222
subst 18216 252 598 18223 1976
mp 18215 18219 18224
mp 17936 18214 18225
mp 17930 17931 18226
intro 18227
mp 186 18228 4095
intro 18229
dne 18230
intro 18231
intro 18232
intro 18233
gen 18234
gen 18235
gen 18236
gen 18237
gen 18238
gen 18239
mp 611 17924 18240
intro 18241
imp 3045 1253
imp 1660 18243
spec 8140 112 8141
spec 18244 51 18245
mp 495 18246 1976
mp 503 18247 1976
mp 1855 8135 18248
intro 18249
dne 18250
intro 18251
mp 504 1976 18252
= 113 0
imp 18254 89
all 18255
imp 18256 89
imp 1117 308
imp 945 18258
spec 3842 17 3843
spec 18259 0 18260
mp 499 18261 1976
imp 4696 1117
spec 110 17 1976
spec 18263 0 18264
mp 505 18265 1976
mp 18257 18262 18266
mp 1302 8162 18267
intro 18268
dne 18269
intro 18270
mp 506 1976 18271
spec 574 1 1976
mp 456 10500 1976
intro 18274
mp 459 8774 18275
intro 18276
mp 462 18273 18277
intro 18278
intro 18279
intro 18280
mp 578 18272 18281
intro 18282
mp 581 18253 18283
intro 18284
intro 18285
intro 18286
intro 18287
intro 18288
intro 18289
gen 18290
gen 18291
gen 18292
gen 18293
mp 593 18242 18294
intro 18295
mp 186 1976 4095
intro 18297
dne 18298
intro 18299
gen 18300
gen 18301
mp 491 18296 18302
intro 18303
imp 1950 89
spec 209 5 13527
imp 912 451
spec 206 5 1976
spec 18307 1 18308
mp 200 18309 1976
mp 204 18306 18310
spec 15999 1 16000
subst 1950 1 5 1976 2337
mp 104 18312 18313
mp 108 1976 18314
intro 18315
mp 18305 18311 18316
intro 18317
gen 18318
gen 18319
mp 487 18304 18320
intro 18321
gen 7678
mp 484 18322 18323
intro 18324
mp 470 1976 1976
intro 18326
intro 18327
mp 472 1976 18328
intro 18329
dne 18330
mp 467 1976 1976
intro 18332
intro 18333
mp 469 18331 18334
intro 18335
dne 18336
mp 383 18337 1976
mp 387 18338 1976
intro 18339
intro 18340
intro 18341
gen 18342
gen 18343
gen 18344
mp 479 18325 18345
intro 18346
imp 709 276
imp 18348 89
imp 18349 89
imp 232 18350
imp 18351 89
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
= 7 2508
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
imp 308 18363
imp 18364 89
imp 18365 89
imp 18358 18366
imp 18367 89
spec 366 51 1976
spec 287 5 1976
mp 18358 1976 18370
= 1 2508
refl 218
law 18373
subst 18372 218 5 13132 18374
subst 186 5 218 18375 1976
mp 18362 10390 18376
intro 18377
mp 18365 18371 18378
intro 18379
mp 18368 18369 18380
intro 18381
intro 18382
intro 18383
mp 370 7763 18384
intro 18385
mp 373 8134 18386
intro 18387
intro 18388
gen 18389
gen 18390
mp 379 18347 18391
intro 18392
= 51 225
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 223 18398
imp 18399 89
= 51 244
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 242 18405
imp 18406 89
s 452
+ 18408 1
= 18409 258
imp 18410 89
all 18411
imp 18412 89
+ 263 452
= 51 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 18413 18419
imp 18420 89
imp 18407 18421
imp 236 18422
all 18423
all 18424
imp 18400 89
imp 18425 18426
imp 18427 89
imp 18428 89
imp 18400 18429
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
spec 285 51 1976
s 13815
= 217 18436
imp 18437 89
all 18438
imp 18439 89
* 1 18436
+ 18441 51
= 51 18442
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
imp 18440 18447
imp 18448 89
* 168 51
s 18450
= 7 18451
imp 18452 89
all 18453
imp 18454 89
* 1 18451
+ 18456 5
= 51 18457
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
imp 18455 18462
imp 18463 89
+ 16444 1
* 256 51
s 18466
= 18465 18467
imp 18468 89
all 18469
imp 18470 89
* 1 18467
+ 18472 355
= 51 18473
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 18471 18478
imp 18479 89
imp 18464 18480
imp 236 18481
all 18482
all 18483
imp 18449 89
imp 18484 18485
imp 18486 89
imp 18487 89
imp 18449 18488
imp 18489 89
spec 18432 51 1976
+ 216 0
= 18492 18436
spec 18438 0 1976
= 18492 1
= 1 18436
= 18436 1
= 18436 193
refl 18436
law 18499
subst 18498 13815 51 13830 18500
subst 18497 216 2449 2499 18501
subst 18496 18436 2449 18502 18500
+ 2449 0
add0 2449
law 18505
= 18492 14261
refl 18492
law 18508
subst 18507 216 2449 2499 18509
subst 18495 18504 2449 18506 18510
subst 18495 2449 18436 18503 18511
mp 18493 18494 18512
intro 18513
mp 18440 1976 18514
* 0 18436
+ 18516 51
= 51 18517
spec 18444 0 1976
= 1 18517
= 18517 1
= 18517 7166
= 18516 1
* 0 2449
spec 49 2449 1976
= 18516 48
refl 18516
law 18527
subst 18526 18436 2449 18502 18528
subst 18523 18524 0 18525 18529
refl 18517
law 18531
subst 18522 18516 0 18530 18532
subst 18521 7164 51 7165 18533
subst 18520 18517 51 18534 18532
mp 18518 18519 18535
intro 18536
mp 18446 18515 18537
intro 18538
mp 18449 1976 18539
mp 18484 1976 10495
mp 18449 18541 18539
intro 18542
mp 18487 18540 18543
intro 18544
mp 18490 18491 18545
intro 18546
mp 18434 18435 18547
intro 18548
gen 18549
mp 288 18393 18550
intro 18551
spec 10482 1 10483
spec 13313 5 18553
spec 9375 1 9376
mp 108 18555 1976
mp 187 18556 1976
mp 186 18554 18557
mp 204 18558 1976
mp 10468 10469 18559
intro 18560
dne 18561
intro 18562
intro 18563
gen 18564
gen 18565
mp 215 18552 18566
intro 18567
spec 838 1 1976
+ 420 5
= 18570 1
= 1 133
refl 135
law 18573
subst 18572 135 17 1976 18574
subst 1387 17 135 18575 6900
= 18570 128
+ 51 4275
+ 112 193
+ 127 6
= 1 18580
= 18580 1
+ 127 2529
= 18583 1
+ 51 4237
= 18585 304
spec 12133 1 12134
refl 6409
law 18588
subst 18586 113 4275 18587 18589
+ 127 304
+ 51 128
= 18591 18592
spec 12145 51 12146
spec 18593 1 18594
subst 18584 6409 18578 18590 18595
= 18580 128
refl 18579
law 18598
subst 18597 193 304 14275 18599
subst 18582 6408 18578 18596 18600
subst 18581 18579 18578 18601 18599
+ 6355 1
+ 6406 5
= 18604 1
+ 6406 1
= 18606 18592
spec 13696 112 13697
spec 18607 1 18608
subst 18605 6409 18578 18590 18609
= 18570 13
refl 330
law 18612
subst 18611 329 6355 12719 18613
subst 18571 18603 18578 18610 18614
subst 18571 18578 18579 18602 18615
subst 18577 193 5 7799 18616
subst 18571 135 17 18576 18617
mp 1739 18569 18618
intro 18619
mp 840 1976 18620
intro 18621
gen 18622
mp 196 7994 18623
intro 18624
dne 18625
mp 1742 1976 18626
intro 18627
= 112 113
subst 18629 0 1 5481 6109
subst 4696 25 5 1976 18630
mp 37 1976 18631
intro 18632
dne 18633
mp 1742 1976 18634
intro 18635
mp 192 18628 18636
intro 18637
dne 18638
mp 1742 1976 18639
intro 18640
gen 18641
mp 107 1976 18642
intro 18643
dne 18644
intro 18645
intro 18646
gen 18647
gen 18648
mp 211 18568 18649
intro 18650
= 8 168
imp 18652 89
all 18653
imp 18654 89
imp 488 18655
all 18656
imp 206 18657
all 18658
imp 97 89
imp 18660 1306
all 18661
ind 206
mp 97 1976 3644
intro 18664
dne 18665
intro 18666
gen 18667
mp 18662 18663 18668
= 25 329
imp 18670 89
all 18671
imp 18672 89
spec 175 1 1976
spec 174 17 18674
imp 8077 562
spec 18676 1 1976
imp 1117 7380
spec 175 17 1976
spec 18678 1 18679
mp 121 18680 1976
subst 1746 193 5 7799 18681
mp 1742 1976 18682
intro 18683
mp 912 18677 18684
mp 451 18675 18685
subst 8323 193 5 7799 18686
mp 18673 1976 18687
intro 18688
gen 18689
mp 196 7994 18690
intro 18691
dne 18692
mp 18655 1976 18693
intro 18694
spec 97 6 1976
subst 1263 0 1 5481 18696
mp 18655 1976 18697
intro 18698
mp 192 18695 18699
intro 18700
dne 18701
intro 18702
gen 18703
intro 18704
gen 18705
mp 18659 18669 18706
mp 207 18651 18707
intro 18708
= 193 0
imp 18710 89
= 6 193
imp 18712 89
all 18713
imp 18714 89
imp 18711 18715
imp 198 18716
all 18717
imp 297 89
= 0 193
imp 18720 89
all 18721
imp 18722 89
imp 18719 18723
ind 198
mp 297 1976 3100
intro 18726
dne 18727
intro 18728
mp 18724 18725 18729
= 193 193
spec 18713 1 1976
refl 193
law 18733
mp 18731 18732 18734
intro 18735
intro 18736
intro 18737
gen 18738
mp 18718 18730 18739
mp 199 18709 18740
intro 18741
mp 186 18554 1976
spec 110 1 1976
spec 109 5 18744
subst 1406 5 1 1976 6276
mp 1950 18745 18746
mp 204 18743 18747
mp 10468 10469 18748
intro 18749
intro 18750
gen 18751
gen 18752
mp 190 18742 18753
intro 18754
nz 1
law 18756
+ 5 193
= 18758 4304
+ 1 6
= 18760 14261
imp 18761 1254
+ 1 168
= 18763 13
= 168 5
imp 18764 18765
all 18766
spec 46 193 1976
spec 18767 0 18768
spec 18762 5 18769
+ 17 6
= 18771 1
= 1 4306
refl 4304
law 18774
subst 18773 4304 5 4310 18775
subst 14232 5 4304 18776 1976
+ 17 2529
= 18778 1
+ 17 304
= 18780 14241
spec 11987 51 11988
spec 18781 1 18782
subst 18779 13174 14229 14239 18783
= 18771 25
refl 18758
law 18786
subst 18785 193 304 14275 18787
subst 18772 13173 14229 18784 18788
subst 18772 14229 7 14251 18789
subst 18772 7 4304 18777 18790
mp 18759 18770 18791
mp 18710 18757 18792
mp 89 1976 18793
intro 18794
gen 18795
mp 179 1976 18796
intro 18797
dne 18798
intro 18799
gen 18800
mp 182 18755 18801
intro 18802
spec 7402 1 1976
= 4403 193
= 1 135
refl 25
law 18807
subst 18806 25 5 1976 18808
subst 1406 5 25 18809 6276
= 4403 1
+ 51 42
s 25
= 1 4404
= 4404 1
+ 42 51
+ 5 112
+ 18817 51
= 18818 1
+ 1 4271
spec 13175 17 13177
+ 1 4301
+ 5 6382
= 18823 8
refl 18822
law 18825
subst 18824 4301 4271 6381 18826
+ 18817 1
= 18828 11985
spec 22 17 11695
spec 18829 51 18830
subst 18819 18822 18820 18827 18831
subst 18819 18820 18812 18821 18832
s 42
= 1 18818
+ 42 0
s 18836
+ 18817 0
s 18838
= 18839 193
add0 42
law 18841
refl 18837
law 18843
subst 18840 18836 42 18842 18844
addS 42 0
law 18846
subst 18819 18837 18834 18845 18847
refl 18816
law 18849
subst 18835 18816 18834 18848 18850
= 4404 193
spec 4276 1 4277
refl 18813
law 18854
subst 18852 25 42 18853 18855
subst 18815 18834 18816 18851 18856
subst 18815 18816 18812 18833 18857
subst 18814 18813 18812 18858 18855
+ 6355 5
= 18860 1
+ 51 135
= 18862 304
refl 14241
law 18864
subst 18863 25 42 18853 18865
= 18603 6409
spec 13696 17 13697
spec 18867 1 18868
subst 18861 14241 18812 18866 18869
= 4403 13
refl 169
law 18872
subst 18871 168 4271 6396 18873
subst 18811 14240 18812 18870 18874
subst 18811 18812 18813 18859 18875
subst 18805 25 5 18810 18876
mp 170 18804 18877
intro 18878
mp 7404 1976 18879
intro 18880
gen 18881
mp 107 1976 18882
intro 18883
dne 18884
intro 18885
gen 18886
gen 18887
mp 176 18803 18888
intro 18889
spec 130 1 1976
+ 113 5
= 18892 18
= 6430 113
= 4237 112
imp 18894 18895
= 9947 8
= 9946 5
imp 18897 18898
all 18899
spec 40 113 1976
spec 18900 17 18901
spec 18896 5 18902
+ 4237 17
= 18904 1
+ 1 18817
+ 133 5
= 1 18907
= 18907 1
+ 6349 5
= 18910 1
+ 5 4275
spec 32 112 12003
+ 17 4237
= 18914 25
refl 11985
law 18916
subst 18915 113 4275 18587 18917
+ 6349 1
+ 17 128
= 18919 18920
spec 11653 112 11654
spec 18921 1 18922
subst 18911 11985 18912 18918 18923
subst 18911 18912 18906 18913 18924
= 18907 13
spec 12133 5 12134
refl 159
law 18928
subst 18926 135 18817 18927 18929
subst 18909 18828 18906 18925 18930
subst 18908 159 18906 18931 18929
+ 4275 5
+ 5 127
+ 18934 17
= 18935 1
+ 1 135
+ 5 133
= 18938 8
refl 18937
law 18940
subst 18939 135 18817 18927 18941
+ 18934 1
= 18943 6412
spec 22 112 11695
spec 18944 5 18945
subst 18936 18937 18906 18942 18946
= 18904 42
refl 18892
law 18949
subst 18948 113 4275 18587 18950
subst 18905 18933 18906 18947 18951
subst 18905 18906 159 18932 18952
subst 18905 159 18 1976 18953
mp 18893 18903 18954
mp 114 18891 18955
intro 18956
mp 132 1976 18957
intro 18958
gen 18959
mp 162 1976 18960
intro 18961
dne 18962
intro 18963
gen 18964
gen 18965
gen 18966
mp 167 18890 18967
intro 18968
= 3927 146
imp 18970 89
all 18971
imp 18972 89
= 16525 1563
imp 18974 89
all 18975
imp 18976 89
+ 355 2475
+ 1563 18978
= 18979 146
spec 18975 18978 1976
+ 8894 64
+ 6201 18982
= 18983 798
= 1 11541
refl 1037
law 18986
subst 18985 1037 127 1976 18987
subst 4533 127 1037 18988 3117
* 11541 5
+ 8894 18990
+ 6201 18991
* 11541 1
= 18992 18993
= 1 4237
refl 113
law 18996
subst 18995 113 17 1976 18997
subst 1387 17 113 18998 6900
= 18992 1
+ 355 1219
+ 5061 19001
+ 64 19002
* 1037 113
* 11541 4237
= 1 19005
= 19005 1
+ 5 252
* 19008 4275
+ 17 395
* 19010 18934
= 19011 1
+ 64 355
+ 5061 1219
+ 19013 19014
+ 1307 8894
+ 691 8802
+ 19016 19017
= 19018 1
+ 355 19014
+ 64 19020
+ 8894 19017
+ 1307 19022
= 19023 4167
+ 8894 5044
+ 691 13681
= 19025 19026
spec 14682 5061 14683
spec 19027 1219 19028
refl 19021
law 19030
subst 19024 19020 19002 19029 19031
+ 19016 1
+ 1307 13681
= 19033 19034
spec 12504 355 12505
spec 19035 19014 19036
subst 19019 19021 19003 19032 19037
* 5 4275
* 252 4275
+ 19039 19040
* 17 18934
* 395 18934
+ 19042 19043
= 19044 1
+ 19013 19040
+ 19016 19043
= 19047 19033
= 19043 1
+ 4535 1563
+ 4737 6201
= 19051 1
+ 5061 1563
+ 691 6201
= 19054 5044
spec 12216 112 12217
refl 19053
law 19057
subst 19055 1563 1219 19056 19058
+ 1 6201
= 19051 19060
refl 19050
law 19062
subst 19061 4535 5061 12218 19063
subst 19052 19053 19014 19059 19064
* 395 8
+ 4737 12215
= 19066 19067
* 309 8
+ 4764 14826
= 19069 19070
all 19071
spec 74 252 1976
spec 19072 1 19073
spec 19068 112 19074
subst 19049 19050 19014 19065 19075
refl 19046
law 19077
subst 19048 19040 19014 19076 19078
+ 1 19043
= 19044 19080
= 19042 1
+ 59 355
+ 69 8894
= 19084 14519
refl 19083
law 19086
subst 19085 59 64 13737 19087
spec 11762 1 11763
spec 72 112 19089
subst 19082 19083 19013 19088 19090
refl 19041
law 19092
subst 19081 19039 19013 19091 19093
subst 19045 19046 19015 19079 19094
* 19010 1
+ 70 12215
= 19096 19097
* 135 1
+ 882 59
= 19099 19100
all 19101
spec 80 5 1976
spec 19102 252 19103
spec 19098 4275 19104
subst 19012 19041 19015 19095 19105
subst 19012 19015 19003 19038 19106
* 19008 113
* 19010 4237
= 19109 19096
refl 19108
law 19111
subst 19110 113 4275 18587 19112
* 1 4237
= 19005 19114
spec 11854 5 11855
refl 19004
law 19117
subst 19115 1037 19008 19116 19118
subst 19007 19108 19009 19113 19119
subst 19007 19009 19003 19107 19120
subst 19006 19004 19003 19121 19118
+ 5061 355
+ 64 19123
+ 1219 19124
+ 691 8894
+ 1307 19126
+ 8802 19127
= 19128 1
+ 1219 19123
+ 64 19130
+ 8802 19126
+ 1307 19132
= 19133 4167
= 19132 1
+ 1219 355
+ 5061 19136
+ 8802 8894
+ 691 19138
= 19139 5044
+ 8802 1
+ 1 8802
= 19141 19142
spec 15 1219 1976
spec 19143 355 19144
refl 19137
law 19146
subst 19140 19136 19001 19145 19147
+ 8802 5044
+ 691 19141
= 19149 19150
+ 8829 8
+ 8829 1
+ 5 19153
= 19152 19154
all 19155
spec 34 1219 1976
spec 19156 5061 19157
spec 19151 355 19158
subst 19135 19137 19002 19148 19159
refl 19131
law 19161
subst 19134 19130 19002 19160 19162
+ 8802 4167
+ 1307 19141
= 19164 19165
spec 19156 64 19157
spec 19166 19123 19167
subst 19129 19131 19003 19163 19168
* 1037 1
+ 355 19170
+ 1219 19171
+ 8802 18991
= 19173 19141
= 18991 1
+ 64 5061
+ 355 19176
+ 1307 691
+ 8894 19178
= 19179 1
+ 355 5061
+ 64 19181
+ 8894 691
+ 1307 19183
= 19184 4167
spec 14520 5061 14521
refl 19182
law 19187
subst 19185 19181 19123 19186 19188
+ 8894 4167
= 19190 19034
spec 14682 64 14683
spec 19191 5061 19192
subst 19180 19182 19124 19189 19193
= 18991 13681
= 18990 1
* 19008 1
* 19010 5
= 19198 1
+ 59 4535
+ 69 4737
= 19201 1
+ 64 4535
+ 1307 4737
= 19204 4167
refl 19203
law 19206
subst 19205 4535 5061 12218 19207
= 19201 12222
refl 19200
law 19210
subst 19209 59 64 13737 19211
subst 19202 19203 19176 19208 19212
spec 19098 1 19104
subst 19199 19200 19176 19213 19214
= 18990 64
refl 19170
law 19217
subst 19216 1037 19008 19116 19218
subst 19196 19197 19176 19215 19219
refl 19171
law 19221
subst 19195 19170 19176 19220 19222
subst 19175 19177 19124 19194 19223
refl 19172
law 19225
subst 19174 19171 19124 19224 19226
+ 1 18991
= 18992 19228
+ 1563 19171
refl 19230
law 19231
subst 19229 1563 1219 19056 19232
subst 19000 19172 19125 19227 19233
subst 19000 19125 19003 19169 19234
subst 19000 19003 19004 19122 19235
subst 18994 113 17 18999 19236
subst 18984 1037 127 18989 19237
mp 18980 18981 19238
intro 19239
mp 18977 1976 19240
intro 19241
gen 19242
mp 116 1976 19243
intro 19244
dne 19245
mp 18973 1976 19246
intro 19247
gen 19248
mp 131 1976 19249
intro 19250
dne 19251
intro 19252
intro 19253
gen 19254
gen 19255
gen 19256
gen 19257
mp 158 18969 19258
intro 19259
+ 4372 1
= 19261 133
imp 19262 89
all 19263
imp 19264 89
+ 1566 1
= 19266 4372
imp 19267 89
all 19268
imp 19269 89
+ 4372 8
= 19271 133
spec 19268 8 1976
+ 1566 18
= 19274 4275
+ 11541 1
= 19274 19276
= 19274 1
+ 5 6403
+ 1 19279
+ 1037 113
+ 11541 4237
= 1 19282
= 19282 1
+ 19008 4275
+ 19010 18934
= 19286 1
+ 1 6403
+ 5 19288
spec 32 6403 12003
+ 252 4275
+ 5 19291
+ 395 18934
+ 17 19293
= 19294 25
= 19293 1
+ 1 4372
+ 5 1566
= 19298 8
spec 11854 112 11855
refl 19297
law 19301
subst 19299 4372 6403 19300 19302
+ 309 8
+ 5 3225
= 19304 19305
all 19306
spec 34 252 1976
spec 19307 1 19308
spec 6373 112 19309
subst 19296 19297 19288 19303 19310
refl 19292
law 19312
subst 19295 19291 19288 19311 19313
+ 19010 1
+ 17 3031
= 19315 19316
spec 11653 252 11654
spec 19317 4275 19318
subst 19287 19292 19289 19314 19319
subst 19287 19289 19280 19290 19320
+ 19008 113
+ 19010 4237
= 19323 19315
refl 19322
law 19325
subst 19324 113 4275 18587 19326
+ 1 4237
= 19282 19328
refl 19281
law 19330
subst 19329 1037 19008 19116 19331
subst 19284 19322 19285 19327 19332
subst 19284 19285 19280 19321 19333
subst 19283 19281 19280 19334 19331
+ 6403 13
+ 127 395
+ 19337 11704
= 19338 1
+ 1 19008
+ 112 19340
+ 5 19010
+ 127 19342
= 19343 1
+ 112 19008
+ 1 19345
+ 127 19010
+ 5 19347
= 19348 8
+ 127 25
= 19350 18920
spec 12145 5 12146
spec 19351 252 19352
refl 19346
law 19354
subst 19349 19345 19279 19353 19355
spec 6413 19008 12153
subst 19344 19346 19280 19356 19357
+ 252 13
+ 112 19359
+ 395 11704
+ 127 19361
= 19362 128
= 19361 1
+ 1 1037
+ 5 11541
= 19366 8
refl 19365
law 19368
subst 19367 1037 19008 19116 19369
spec 6373 5 19309
subst 19364 19365 19340 19370 19371
refl 19360
law 19373
subst 19363 19359 19340 19372 19374
+ 19337 1
+ 127 3031
= 19376 19377
+ 1037 1
= 19379 12142
all 19380
spec 23 112 1976
spec 19381 252 19382
spec 19378 13 19383
subst 19339 19360 19341 19375 19384
subst 19339 19341 19280 19358 19385
+ 6403 8
+ 19337 18
= 19388 19376
refl 19387
law 19390
subst 19389 8 13 11945 19391
+ 1 18
= 19274 19393
refl 19271
law 19395
subst 19394 4372 6403 19300 19396
subst 19278 19387 19336 19392 19397
subst 19278 19336 19280 19386 19398
subst 19278 19280 19281 19335 19399
subst 19277 113 17 18999 19400
subst 19275 1037 127 18989 19401
mp 19272 19273 19402
intro 19403
mp 19270 1976 19404
intro 19405
gen 19406
mp 116 1976 19407
intro 19408
dne 19409
mp 19265 1976 19410
intro 19411
gen 19412
mp 131 1976 19413
intro 19414
dne 19415
intro 19416
intro 19417
gen 19418
gen 19419
gen 19420
gen 19421
mp 145 19260 19422
intro 19423
= 6411 17
spec 7394 8 1976
+ 252 18
= 19427 1
= 19427 13
= 1 9946
subst 19430 4237 112 1976 10076
refl 112
law 19432
subst 4477 112 4237 19431 19433
+ 1 18934
+ 9946 5
= 1 19436
= 19436 1
+ 10240 5
= 19439 1
+ 5 7511
spec 32 127 12003
+ 17 1037
= 19443 25
spec 6362 1 6363
refl 6412
law 19446
subst 19444 128 7511 19445 19447
+ 10240 1
+ 17 1661
= 19449 19450
spec 11653 127 11654
spec 19451 1 19452
subst 19440 6412 19441 19448 19453
subst 19440 19441 19435 19442 19454
= 19436 13
spec 6362 5 6363
refl 6430
law 19458
subst 19456 4237 18934 19457 19459
subst 19438 18943 19435 19455 19460
subst 19437 6430 19435 19461 19459
+ 127 13
+ 252 11704
= 19464 1
+ 5 9946
= 19466 8
refl 19328
law 19468
subst 19467 4237 18934 19457 19469
spec 6374 1 6375
spec 12144 5 19471
subst 19465 19328 19435 19470 19472
= 19427 1661
refl 6411
law 19475
subst 19474 8 13 11945 19476
subst 19428 19463 19435 19473 19477
subst 19428 19435 6430 19462 19478
subst 19429 4237 112 19434 19479
subst 19428 113 17 18999 19480
mp 19425 19426 19481
intro 19482
mp 7396 1976 19483
intro 19484
gen 19485
mp 116 1976 19486
intro 19487
dne 19488
mp 3666 1976 19489
intro 19490
gen 19491
mp 116 1976 19492
intro 19493
dne 19494
intro 19495
intro 19496
gen 19497
gen 19498
gen 19499
mp 126 19424 19500
intro 19501
= 4304 1
spec 106 0 1976
= 4306 1
subst 19505 5 1 1976 4310
mp 19503 19504 19506
intro 19507
intro 19508
gen 19509
gen 19510
mp 111 19502 19511
intro 19512
= 7166 193
spec 100 51 1976
= 1 6
subst 19516 193 304 14275 18734
subst 14260 304 193 19517 14258
mp 19514 19515 19518
intro 19519
gen 19520
mp 103 19513 19521
intro 19522
spec 95 1 1976
mp 3 19524 4644
intro 19525
gen 19526
mp 98 19523 19527
intro 19528
= 14261 1
spec 90 0 1976
mp 19530 19531 14265
intro 19532
gen 19533
mp 93 19529 19534
intro 19535
* 69 193
* 5 193
* 17 19538
= 19537 19539
imp 84 19540
all 19541
* 59 0
* 5 7172
= 19543 19544
ind 84
* 69 0
= 19547 1
= 7033 70
= 1 7748
mul0 1
law 19551
refl 7172
law 19553
subst 19550 7172 0 19552 19554
refl 7748
law 19556
subst 19549 0 7172 19555 19557
= 1 7033
mul0 5
law 19560
subst 19559 7748 0 19561 19557
subst 2022 7748 19544 19558 19562
mul0 59
law 19564
subst 19548 0 19544 19563 19565
mp 19545 19546 19566
* 934 6
= 19568 1
+ 82 69
* 934 5
+ 19571 934
= 19572 1
+ 83 69
+ 14933 934
= 19575 1
+ 59 5
* 17 19577
+ 69 17
* 112 19579
= 19580 882
= 1 1803
mulS 5 1
law 19583
refl 19538
law 19585
subst 19582 19538 19577 19584 19586
refl 19578
law 19588
subst 19581 19577 19538 19587 19589
= 1 19580
* 112 1343
+ 14933 882
= 19592 19593
spec 2478 59 2479
spec 19594 5 19595
subst 19591 19578 19574 19596 19589
subst 19576 19578 19539 19590 19597
= 19572 4286
refl 19570
law 19600
subst 19599 82 83 1976 19601
subst 19573 19574 19539 19598 19602
mulS 69 1
law 19604
subst 19569 19570 19539 19603 19605
intro 19606
gen 19607
mp 19542 19567 19608
gen 19609
gen 19610
mp 87 19536 19611
intro 19612
* 4244 5
= 19614 1
* 1 18
* 5 4244
= 19617 1
+ 4648 64
+ 355 1307
= 19620 1
+ 70 64
+ 148 1307
= 19623 1813
spec 66 1 1976
spec 65 5 19625
refl 19622
law 19627
subst 19624 64 59 19626 19628
= 19620 4157
spec 65 17 19625
refl 19619
law 19632
subst 19630 4648 70 19631 19633
subst 19621 19622 77 19629 19634
* 5 113
+ 355 59
= 19636 19637
spec 73 17 11798
spec 19638 5 19639
subst 19618 19619 77 19635 19640
* 4244 1
* 1 4244
= 19642 19643
spec 66 18 1976
spec 19644 1 19645
subst 19615 19616 77 19641 19646
gen 19647
gen 19648
gen 19649
mp 81 19613 19650
intro 19651
* 17 18758
* 17 193
+ 69 19654
= 19653 19655
imp 72 19656
all 19657
* 5 14261
+ 59 7748
= 19659 19660
ind 72
* 17 4304
= 19663 1
= 69 1
+ 59 0
+ 69 0
= 19667 1343
refl 19666
law 19669
subst 19668 0 7748 19562 19670
= 1 19667
add0 59
law 19673
subst 19672 19666 59 19674 19670
subst 19665 19666 19660 19671 19675
= 19663 70
refl 19659
law 19678
subst 19677 14261 1 14265 19679
subst 19664 59 19660 19676 19680
mp 19661 19662 19681
* 112 18771
= 19683 1
* 17 9
s 18
* 112 19686
= 19687 1
+ 68 17
* 112 18
+ 19690 112
= 19691 1
+ 71 17
+ 934 148
+ 19694 112
= 19695 1
+ 70 17
+ 69 19697
+ 148 112
+ 934 19699
= 19700 1361
* 112 6
= 1 19702
mulS 17 1
law 19704
refl 19654
law 19706
subst 19703 19654 19697 19705 19707
refl 19698
law 19709
subst 19701 19697 19654 19708 19710
+ 19694 1
+ 934 1813
= 19712 19713
+ 4700 1
+ 1429 8
= 19715 19716
all 19717
spec 23 69 1976
spec 19718 70 19719
spec 19714 17 19720
subst 19696 19698 19655 19711 19721
= 19691 4275
refl 19689
law 19724
subst 19723 68 71 1976 19725
subst 19692 19693 19655 19722 19726
mulS 17 8
law 19728
subst 19688 19689 19655 19727 19729
= 19683 882
addS 5 1
law 19732
refl 19653
law 19734
subst 19731 18758 9 19733 19735
subst 19684 19685 19655 19730 19736
intro 19737
gen 19738
mp 19658 19682 19739
gen 19740
gen 19741
mp 75 19652 19742
intro 19743
= 19538 17163
imp 65 19745
all 19746
= 7172 48
ind 65
= 7748 1
= 1 4646
spec 49 1 1976
refl 48
law 19753
subst 19751 48 0 19752 19754
subst 19750 0 48 19755 19552
mp 19748 19749 19756
= 1803 1
= 19579 1
+ 64 5
* 6 17
= 1 19761
spec 62 1 1976
spec 61 5 19763
refl 17163
law 19765
subst 19762 17163 19760 19764 19766
= 19579 42
refl 19577
law 19769
subst 19768 59 64 1976 19770
subst 19759 19760 17163 19767 19771
subst 19758 19577 17163 19772 19584
intro 19773
gen 19774
mp 19747 19757 19775
gen 19776
mp 67 19744 19777
intro 19778
* 6 193
+ 19538 193
= 19780 19781
imp 61 19782
all 19783
+ 7172 0
= 17298 19785
ind 61
= 17302 1
+ 7748 0
= 1 19789
add0 7172
law 19791
refl 19785
law 19793
subst 19790 19785 7172 19792 19794
subst 2022 7172 19785 19795 19555
subst 19788 0 19785 19796 17306
mp 19786 19787 19797
* 168 6
= 19799 1
+ 7417 168
= 19801 1
+ 60 6
+ 69 5
+ 19804 168
= 19805 1
+ 60 5
s 19807
+ 19804 17
s 19809
= 19810 1
+ 19577 1
s 19812
+ 19579 5
s 19814
= 19815 1
+ 19577 193
+ 19579 6
= 19818 18760
refl 19817
law 19820
subst 19819 19577 19538 19587 19821
= 1 19818
addS 19577 1
law 19824
subst 19823 19817 19813 19825 19821
subst 19816 19817 19781 19822 19826
= 19810 193
+ 19804 1
+ 1343 5
= 19829 19830
+ 1020 1
+ 1361 5
= 19832 19833
all 19834
spec 29 59 1976
spec 19835 1 19836
spec 19831 5 19837
refl 19808
law 19839
subst 19828 19807 19812 19838 19840
subst 19811 19813 19781 19827 19841
addS 60 5
law 19843
subst 19806 19808 19781 19842 19844
= 19801 18763
subst 19846 58 60 1976 17424
subst 19802 19803 19781 19845 19847
mulS 6 1
law 19849
subst 19800 17422 19781 19848 19850
intro 19851
gen 19852
mp 19784 19798 19853
gen 19854
mp 63 19779 19855
intro 19856
* 51 193
= 19858 193
imp 56 19859
all 19860
* 51 0
= 19862 0
ind 56
mul0 51
law 19865
mp 19863 19864 19866
* 51 6
= 19868 1
+ 55 51
+ 218 51
= 19871 1
+ 55 0
s 19873
+ 218 0
s 19875
= 19876 1
subst 16284 55 1 1976 16286
= 19876 193
add0 55
law 19880
refl 19874
law 19882
subst 19879 19873 55 19881 19883
subst 19877 16277 193 19878 19884
addS 55 0
law 19886
subst 19872 19874 193 19885 19887
mulS 51 1
law 19889
subst 19869 19870 193 19888 19890
intro 19891
gen 19892
mp 19861 19867 19893
mp 57 19857 19894
intro 19895
= 11746 1
+ 7172 1
+ 7748 5
= 19899 1
= 19899 13
refl 19898
law 19902
subst 19901 7172 0 19552 19903
subst 19900 2 1 4644 19904
mulS 1 0
law 19906
subst 19897 19898 1 19905 19907
gen 19908
mp 54 19896 19909
intro 19910
* 0 193
= 19912 0
imp 49 19913
all 19914
* 0 0
= 19916 0
ind 49
mul0 0
law 19919
mp 19917 19918 19920
* 0 6
= 19922 1
+ 48 0
+ 4646 0
= 19925 1
add0 48
law 19927
subst 19926 48 0 1976 19928
mulS 0 1
law 19930
subst 19923 19924 0 19929 19931
intro 19932
gen 19933
mp 19915 19921 19934
mp 50 19911 19935
intro 19936
= 113 25
imp 19938 6890
= 128 8
imp 19940 4718
all 19941
spec 40 17 1976
spec 19942 5 19943
spec 19939 1 19944
= 135 1
= 18817 1
spec 14 5 14257
subst 19947 13 8 19948 1976
subst 19946 42 8 19949 18853
mp 36 19945 19950
intro 19951
gen 19952
gen 19953
gen 19954
mp 47 19937 19955
intro 19956
+ 17 193
= 19958 18758
imp 19959 37
imp 38 19960
all 19961
= 4304 14261
imp 19963 104
ind 38
subst 19505 14261 1 14265 1976
subst 1446 4304 1 19966 18776
intro 19967
mp 19964 19965 19968
= 18813 9
inj 25 8
law 19971
+ 112 6
= 19973 1
subst 19974 18758 9 19733 1976
= 1 19973
addS 17 1
law 19977
refl 19958
law 19979
subst 19976 19958 18813 19978 19980
subst 18815 19958 9 19975 19981
mp 19970 19972 19982
mp 36 1976 19983
intro 19984
intro 19985
gen 19986
mp 19962 19969 19987
gen 19988
gen 19989
mp 41 19957 19990
intro 19991
+ 112 18
= 19993 1
+ 4244 5
= 19995 1
+ 11704 1
+ 17 112
+ 19998 1
= 19999 12421
spec 11653 17 11654
spec 20000 1 20001
= 19995 13
spec 4276 5 4277
refl 19
law 20005
subst 20003 18 11704 20004 20006
subst 19996 19997 31 20002 20007
= 1 19995
+ 4244 1
= 20010 12420
spec 6432 5 6433
spec 20011 1 20012
subst 20009 19 20 20013 20006
subst 19994 19 31 20008 20014
gen 20015
gen 20016
gen 20017
mp 35 19992 20018
intro 20019
+ 17 13
+ 135 17
= 1 20022
spec 6432 1 6433
spec 11652 5 20024
refl 26
law 20026
subst 20023 26 20021 20025 20027
= 19993 113
refl 20
law 20030
subst 20029 8 13 11945 20031
subst 19994 20021 26 20028 20032
subst 19996 20 26 20033 20013
gen 20034
gen 20035
gen 20036
mp 30 20020 20037
intro 20038
+ 18 193
+ 17 18758
= 20040 20041
imp 21 20042
all 20043
+ 8 0
+ 5 14261
= 20045 20046
ind 21
+ 18 0
= 20049 1
= 18 25
= 1 4304
refl 14261
law 20053
subst 20052 14261 1 14265 20054
refl 8
law 20056
subst 20051 1 14261 20055 20057
add0 8
law 20059
subst 20050 8 20046 20058 20060
mp 20047 20048 20061
+ 4244 6
= 20063 1
s 19
s 19995
= 20066 1
s 20
s 19993
= 20069 1
+ 17 9
+ 112 19686
= 20072 113
= 1 18771
subst 20074 18758 9 19733 18787
refl 20071
law 20076
subst 20073 9 18758 20075 20077
= 1 20072
addS 17 8
law 20080
subst 20079 20071 20068 20081 20077
subst 20070 20071 20041 20078 20082
= 20066 193
refl 20065
law 20085
subst 20084 19 20 1976 20086
subst 20067 20068 20041 20083 20087
addS 18 1
law 20089
subst 20064 20065 20041 20088 20090
intro 20091
gen 20092
mp 20044 20062 20093
gen 20094
gen 20095
mp 24 20039 20096
intro 20097
= 18758 14224
imp 14 20099
all 20100
= 14261 2
ind 14
+ 0 5
= 1 20104
refl 2
law 20106
subst 20105 2 1 4644 20107
subst 19503 1 2 20108 14265
mp 20102 20103 20109
= 19686 1
s 13
= 1 14227
spec 11 1 1976
spec 10 5 20114
subst 20113 14224 20112 20115 14277
= 19686 193
refl 9
law 20118
subst 20117 8 13 1976 20119
subst 20111 20112 14224 20116 20120
subst 18772 9 14224 20121 19733
intro 20122
gen 20123
mp 20101 20110 20124
gen 20125
mp 16 20098 20126
intro 20127
+ 6 193
s 18758
= 20129 20130
imp 10 20131
all 20132
+ 193 0
= 20134 14262
ind 10
+ 6 0
= 20137 1
subst 18712 1 14261 20055 18734
add0 193
law 20140
subst 20138 193 14262 20139 20141
mp 20135 20136 20142
+ 168 6
= 20144 1
s 7
s 14230
= 20147 1
s 9
s 19686
= 20150 193
refl 20149
law 20152
subst 20151 9 18758 20075 20153
= 20147 193
refl 20146
law 20156
subst 20155 7 9 1976 20157
subst 20148 20149 20130 20154 20158
addS 6 1
law 20160
subst 20145 20146 20130 20159 20161
intro 20162
gen 20163
mp 20133 20143 20164
gen 20165
mp 12 20128 20166
intro 20167
+ 0 193
= 20169 193
imp 3 20170
all 20171
+ 0 0
= 20173 0
ind 3
add0 0
law 20176
mp 20174 20175 20177
+ 0 6
= 20179 1
s 2
s 20104
= 20182 193
refl 20181
law 20184
subst 20183 2 1 1976 20185
addS 0 1
law 20187
subst 20180 20181 193 20186 20188
intro 20189
gen 20190
mp 20172 20178 20191
mp 4 20168 20192"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 5 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n3)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n4 = 0)))))))) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (((n2 * n3) + n5) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n3)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n3))))) → (n4 = 0)))))))) → (n0 = 0))) :=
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
