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
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 1
v n1
* 4 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
* 1 14
+ 19 4
= 0 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 18 25
imp 26 6
s 0
+ 28 1
v n13
s 30
= 29 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 1
v n3
* 28 38
s 39
= 37 40
imp 41 6
all 42
imp 43 6
v n4
* 1 40
+ 46 12
= 45 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 44 52
imp 53 6
* 12 10
s 55
+ 56 1
s 28
* 58 38
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 1 60
+ 65 55
= 45 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 54 73
imp 35 74
all 75
all 76
v n8
s 78
+ 79 1
v n11
s 81
s 82
* 83 12
s 84
= 80 85
imp 86 6
all 87
imp 88 6
* 1 85
+ 90 78
= 0 91
imp 92 6
all 93
imp 94 6
imp 95 6
imp 89 96
imp 97 6
imp 98 6
imp 77 99
imp 100 6
imp 101 6
imp 27 102
imp 103 6
imp 104 6
all 105
imp 106 6
imp 107 6
all 108
imp 109 6
v n5
= 111 3
= 45 3
imp 112 113
+ 4 1
v n6
= 115 116
imp 117 6
all 118
imp 119 6
v n7
= 37 121
imp 122 6
all 123
imp 124 6
* 116 111
+ 126 1
* 10 121
+ 128 78
= 127 129
imp 130 6
imp 125 131
imp 132 6
imp 133 6
all 134
imp 135 6
imp 120 136
imp 137 6
imp 114 138
imp 139 6
= 10 3
= 38 45
imp 141 142
= 115 10
imp 144 6
all 145
imp 146 6
s 45
+ 148 1
= 149 10
imp 150 6
all 151
imp 152 6
* 10 1
+ 154 45
= 155 111
imp 156 6
all 157
imp 158 6
imp 159 6
imp 153 160
imp 161 6
imp 147 162
imp 163 6
imp 143 164
imp 165 6
= 29 30
imp 167 6
all 168
imp 169 6
imp 170 74
all 171
all 172
s 111
+ 174 1
* 82 12
s 176
= 175 177
imp 178 6
all 179
imp 180 6
* 1 177
+ 182 111
= 0 183
imp 184 6
all 185
imp 186 6
imp 187 6
imp 181 188
imp 189 6
imp 190 6
imp 173 191
imp 192 6
imp 193 6
imp 27 194
imp 195 6
imp 196 6
all 197
imp 198 6
imp 199 6
all 200
imp 201 6
= 0 3
= 12 3
imp 203 204
= 115 38
imp 206 6
all 207
imp 208 6
= 37 45
imp 210 6
all 211
imp 212 6
* 38 0
+ 214 1
= 215 121
imp 216 6
imp 213 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 209 222
imp 223 6
imp 205 224
imp 225 6
= 1 12
imp 141 227
= 37 10
imp 229 6
all 230
imp 231 6
+ 154 12
= 233 0
imp 234 6
all 235
imp 236 6
imp 237 6
imp 232 238
imp 239 6
imp 147 240
imp 241 6
imp 228 242
imp 243 6
= 38 1
imp 244 245
imp 226 246
imp 202 247
imp 166 248
imp 140 249
imp 110 250
all 251
all 252
all 253
all 254
all 255
all 256
imp 9 257
all 258
all 259
all 260"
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
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
= 7 17
imp 223 89
all 224
imp 225 89
imp 200 226
all 227
all 228
s 127
+ 230 1
v n5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 230 5
+ 238 112
= 239 232
* 230 1
+ 241 17
= 242 232
imp 243 204
imp 240 244
imp 237 245
all 246
all 247
all 248
all 249
all 250
all 251
s 112
+ 253 1
= 254 232
imp 255 89
all 256
imp 257 89
* 127 112
+ 259 17
= 260 232
imp 261 89
imp 258 262
imp 263 89
= 7 232
imp 265 89
all 266
imp 267 89
* 127 5
+ 269 1
= 270 232
imp 271 89
imp 268 272
imp 273 89
= 112 5
= 17 1
imp 276 89
imp 275 277
imp 278 89
imp 274 279
imp 264 280
all 281
all 282
all 283
all 284
all 285
all 286
= 17 0
= 5 112
imp 288 289
= 216 112
imp 291 89
all 292
imp 293 89
= 169 112
imp 295 89
all 296
imp 297 89
* 112 1
+ 299 17
= 300 127
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 294 307
imp 308 89
imp 290 309
imp 310 89
= 1 112
imp 288 312
= 7 112
imp 314 89
all 315
imp 316 89
+ 299 5
= 318 127
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 294 325
imp 326 89
imp 313 327
imp 328 89
imp 329 104
imp 311 330
all 331
all 332
all 333
all 334
= 5 0
imp 288 336
= 7 127
imp 338 89
all 339
imp 340 89
* 112 17
+ 342 1
= 343 127
imp 344 89
imp 341 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 294 350
imp 351 89
imp 337 352
imp 353 89
imp 288 191
+ 148 1
= 356 127
imp 357 89
imp 341 358
imp 359 89
imp 360 89
all 361
imp 362 89
imp 294 363
imp 364 89
imp 355 365
imp 366 89
imp 367 104
imp 354 368
all 369
all 370
all 371
all 372
= 169 253
imp 374 89
all 375
imp 376 89
* 253 1
+ 378 17
= 379 127
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 7 253
imp 387 89
all 388
imp 389 89
+ 378 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 104
imp 386 399
all 400
all 401
all 402
all 403
* 168 112
s 405
= 7 406
imp 407 89
all 408
imp 409 89
* 1 406
+ 411 5
= 127 412
imp 413 89
all 414
imp 415 89
imp 416 89
imp 410 417
imp 418 89
* 406 1
+ 420 5
= 421 127
imp 422 89
all 423
imp 424 89
imp 425 89
imp 410 426
imp 427 89
imp 419 428
all 429
all 430
all 431
all 432
* 253 127
s 434
= 169 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 17
= 232 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
= 7 435
imp 449 89
all 450
imp 451 89
+ 440 5
= 232 453
imp 454 89
all 455
imp 456 89
imp 457 89
imp 452 458
imp 459 89
imp 460 104
imp 448 461
all 462
all 463
all 464
all 465
all 466
s 51
+ 468 1
* 51 5
s 470
= 469 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 51
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
= 169 0
imp 485 89
all 486
imp 487 89
v n6
* 5 489
s 490
+ 491 1
s 168
* 493 112
s 494
= 492 495
imp 496 89
all 497
imp 498 89
* 1 495
+ 500 490
= 127 501
imp 502 89
all 503
imp 504 89
imp 505 89
imp 499 506
imp 507 89
imp 419 508
imp 488 509
all 510
all 511
= 254 471
imp 513 89
all 514
imp 515 89
+ 476 112
= 17 517
imp 518 89
all 519
imp 520 89
imp 521 89
imp 516 522
imp 523 89
imp 524 89
imp 512 525
imp 526 89
imp 527 89
imp 484 528
imp 529 89
imp 530 89
all 531
imp 532 89
imp 533 89
all 534
imp 535 89
= 1 51
imp 536 537
all 538
all 539
= 216 6
imp 541 89
all 542
imp 543 89
all 544
= 391 17
imp 546 89
all 547
imp 548 89
imp 549 89
imp 390 550
imp 551 89
imp 552 89
all 553
imp 554 89
all 555
all 556
imp 428 419
all 558
all 559
all 560
all 561
imp 419 89
all 563
imp 564 89
all 565
all 566
all 567
s 489
= 169 569
imp 570 89
all 571
imp 572 89
v n7
* 5 574
s 575
+ 576 1
= 577 495
imp 578 89
all 579
imp 580 89
+ 500 575
= 127 582
imp 583 89
all 584
imp 585 89
imp 586 89
imp 581 587
imp 588 89
imp 419 589
imp 573 590
all 591
all 592
s 230
* 594 5
s 595
= 254 596
imp 597 89
all 598
imp 599 89
* 1 596
+ 601 112
= 17 602
imp 603 89
all 604
imp 605 89
imp 606 89
imp 600 607
imp 608 89
imp 609 89
imp 593 610
imp 611 89
imp 612 89
imp 484 613
imp 614 89
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
imp 620 89
= 169 574
imp 622 89
all 623
imp 624 89
v n8
* 5 626
s 627
+ 628 1
= 629 495
imp 630 89
all 631
imp 632 89
+ 500 627
= 127 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 633 639
imp 640 89
imp 419 641
imp 625 642
all 643
all 644
* 233 5
s 646
= 254 647
imp 648 89
all 649
imp 650 89
* 1 647
+ 652 112
= 17 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 651 658
imp 659 89
imp 660 89
imp 645 661
imp 662 89
imp 663 89
imp 484 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
* 1 112
= 5 673
imp 674 89
imp 672 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 621 680
all 681
all 682
all 683
= 231 647
imp 685 89
all 686
imp 687 89
+ 652 127
= 17 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 89
imp 645 697
imp 698 89
imp 699 89
imp 484 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 672 104
imp 708 709
all 710
all 711
all 712
all 713
= 216 17
imp 715 89
all 716
imp 717 89
= 216 69
imp 719 89
all 720
imp 721 89
imp 220 722
imp 718 723
all 724
all 725
= 299 17
imp 727 89
all 728
imp 729 89
= 299 69
imp 731 89
all 732
imp 733 89
imp 730 734
all 735
all 736
all 737
imp 173 108
all 739
all 740
= 25 69
imp 742 89
all 743
imp 744 89
imp 220 745
all 746
all 747
= 8 112
imp 749 89
all 750
imp 751 89
= 59 17
imp 753 89
all 754
imp 755 89
imp 752 756
imp 220 757
all 758
imp 121 89
imp 759 760
imp 761 89
imp 762 89
imp 220 763
imp 764 89
imp 765 89
all 766
imp 767 89
all 768
all 769
* 5 5
* 5 771
s 772
= 58 773
imp 774 89
all 775
imp 776 89
imp 220 777
all 778
* 342 59
* 148 70
= 780 781
all 782
all 783
all 784
all 785
= 216 127
imp 787 89
all 788
imp 789 89
= 8 127
imp 791 89
all 792
imp 793 89
= 59 232
imp 795 89
all 796
imp 797 89
imp 794 798
imp 220 799
all 800
= 25 112
imp 802 89
all 803
imp 804 89
* 168 232
s 806
* 807 5
* 253 232
s 809
* 810 1
s 811
= 808 812
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 226 819
imp 805 820
imp 801 821
imp 790 822
all 823
all 824
all 825
all 826
s 70
* 5 828
+ 829 1
* 17 830
s 831
s 69
* 833 828
= 832 834
all 835
all 836
all 837
= 59 112
imp 839 89
all 840
imp 841 89
imp 204 842
imp 220 843
all 844
* 6 127
s 846
* 847 1
* 435 17
s 849
= 848 850
imp 851 89
all 852
imp 853 89
imp 317 854
all 855
imp 856 89
all 857
imp 858 89
imp 845 859
imp 718 860
all 861
all 862
s 378
+ 342 5
* 864 865
+ 17 866
* 1 865
+ 868 17
* 869 253
+ 870 5
= 867 871
all 872
all 873
all 874
all 875
* 435 1
= 877 5
imp 878 89
all 879
imp 880 89
+ 232 5
= 882 441
imp 883 89
all 884
imp 885 89
imp 886 89
imp 439 887
imp 888 89
imp 881 889
imp 448 890
all 891
all 892
all 893
all 894
all 895
= 59 127
imp 897 89
all 898
imp 899 89
imp 752 900
imp 220 901
all 902
= 5 441
imp 904 89
all 905
imp 906 89
imp 907 89
imp 439 908
imp 909 89
= 169 232
imp 911 89
all 912
imp 913 89
* 168 489
s 915
= 7 916
imp 917 89
all 918
imp 919 89
* 1 916
+ 921 5
= 574 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 920 927
imp 928 89
= 112 922
imp 930 89
all 931
imp 932 89
imp 933 89
imp 920 934
imp 935 89
imp 929 936
imp 914 937
all 938
all 939
imp 940 89
imp 910 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 752 946
imp 903 947
imp 294 948
all 949
all 950
all 951
all 952
imp 419 794
all 954
all 955
all 956
all 957
= 128 5
imp 959 89
all 960
imp 961 89
* 168 127
s 963
= 7 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 5
= 112 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
imp 929 977
imp 914 978
all 979
all 980
imp 981 89
all 982
imp 983 89
imp 962 984
imp 759 985
imp 220 986
all 987
all 988
all 989
all 990
s 238
= 254 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 112
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
= 169 489
imp 1006 89
all 1007
imp 1008 89
* 168 574
s 1010
= 7 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 5
= 626 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
imp 1024 419
imp 1009 1025
all 1026
all 1027
imp 1028 89
imp 1005 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
all 1037
all 1038
all 1039
all 1040
* 168 626
s 1042
= 7 1043
imp 1044 89
all 1045
imp 1046 89
v n9
* 1 1043
+ 1049 5
= 1048 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1047 1055
imp 1056 89
imp 1057 929
imp 914 1058
all 1059
all 1060
= 232 970
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 968 1066
imp 1067 89
imp 1068 929
imp 298 1069
imp 1061 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
imp 1009 590
all 1079
all 1080
imp 1005 89
imp 1081 1082
imp 1083 89
imp 1084 89
imp 484 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
* 112 232
s 1094
+ 1095 1
= 1096 596
imp 1097 89
all 1098
imp 1099 89
+ 601 1094
= 17 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1100 1106
imp 1107 89
imp 1108 89
imp 593 1109
imp 1110 89
imp 1111 89
imp 484 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1093 1120
all 1121
all 1122
all 1123
s 574
= 169 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 642
all 1130
all 1131
s 233
* 1133 5
s 1134
= 254 1135
imp 1136 89
all 1137
imp 1138 89
* 1 1135
+ 1140 112
= 17 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1139 1146
imp 1147 89
imp 1148 89
imp 1132 1149
imp 1150 89
imp 1151 89
imp 484 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
* 5 112
= 1 1161
imp 1160 1162
imp 708 1163
all 1164
all 1165
all 1166
all 1167
+ 69 1
= 1169 112
imp 1170 89
imp 317 1171
imp 1172 89
imp 1173 354
all 1174
all 1175
all 1176
all 1177
= 113 51
imp 1179 89
all 1180
imp 1181 89
imp 336 191
= 1169 127
imp 1184 89
imp 317 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 718 1190
imp 1191 89
imp 1183 1192
imp 1193 89
* 468 5
= 1195 0
imp 1196 191
* 468 17
= 216 1198
imp 1199 89
all 1200
imp 1201 89
* 468 112
= 7 1203
imp 1204 89
all 1205
imp 1206 89
* 1198 5
+ 1208 1
* 468 127
+ 1210 112
= 1209 1211
imp 1212 89
imp 1207 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1202 1218
imp 1219 89
imp 1197 1220
imp 1221 89
imp 1194 1222
imp 718 1223
imp 1182 1224
all 1225
all 1226
all 1227
all 1228
imp 1093 220
all 1230
all 1231
imp 220 1232
all 1233
= 468 0
= 1 5
imp 1235 1236
= 216 468
imp 1238 89
all 1239
imp 1240 89
= 7 468
imp 1242 89
all 1243
imp 1244 89
* 468 1
+ 1246 5
= 1247 17
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1245 1252
imp 1253 89
imp 1241 1254
imp 1255 89
imp 1237 1256
imp 1257 89
imp 1235 275
= 231 468
imp 1260 89
all 1261
imp 1262 89
+ 1246 127
= 1264 17
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
imp 1241 1271
imp 1272 89
imp 1259 1273
imp 1274 89
= 127 17
imp 1235 1276
+ 233 1
= 1278 468
imp 1279 89
all 1280
imp 1281 89
+ 1246 232
= 1283 112
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1241 1290
imp 1291 89
imp 1277 1292
imp 1293 89
= 1 17
imp 1235 1295
= 1247 112
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1245 1301
imp 1302 89
imp 1241 1303
imp 1304 89
imp 1296 1305
imp 1306 89
= 127 1
imp 1307 1308
imp 1294 1309
imp 1235 289
= 169 468
imp 1312 89
all 1313
imp 1314 89
+ 1246 17
= 1316 127
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
imp 1241 1323
imp 1324 89
imp 1311 1325
imp 1326 89
imp 1235 312
= 1247 127
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1245 1333
imp 1334 89
imp 1241 1335
imp 1336 89
imp 1328 1337
imp 1338 89
imp 1339 104
imp 1327 1340
all 1341
= 5 127
imp 288 1343
= 300 232
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 298 1349
imp 1350 89
imp 294 1351
imp 1352 89
imp 1344 1353
imp 1354 89
= 1 127
imp 288 1356
= 318 232
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 317 1362
imp 1363 89
imp 294 1364
imp 1365 89
imp 1357 1366
imp 1367 89
imp 1368 104
imp 1355 1369
all 1370
all 1371
hyp
spec 334 5 1373
spec 1372 468 1374
spec 1342 112 1375
spec 1310 1 1376
imp 1235 1308
= 1283 5
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1282 1383
imp 1384 89
imp 1241 1385
imp 1386 89
imp 1378 1387
imp 1388 89
= 232 0
imp 1390 336
= 216 489
imp 1392 89
all 1393
imp 1394 89
= 7 574
imp 1396 89
all 1397
imp 1398 89
* 489 17
+ 1400 1
* 468 574
+ 1402 626
= 1401 1403
imp 1404 89
imp 1399 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1395 1410
imp 1411 89
imp 1391 1412
imp 1413 89
= 127 0
imp 1390 1415
* 489 232
+ 1417 1
= 1418 1403
imp 1419 89
imp 1399 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1395 1425
imp 1426 89
imp 1416 1427
imp 1428 89
= 489 0
imp 1430 1390
= 216 574
imp 1432 89
all 1433
imp 1434 89
= 7 626
imp 1436 89
all 1437
imp 1438 89
* 574 489
+ 1440 1
* 468 626
+ 1442 1048
= 1441 1443
imp 1444 89
imp 1439 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1435 1450
imp 1451 89
imp 1431 1452
imp 1453 89
imp 1430 191
* 574 5
+ 1456 1
= 1457 1443
imp 1458 89
imp 1439 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1435 1464
imp 1465 89
imp 1455 1466
imp 1467 89
= 232 1
imp 1468 1469
imp 1454 1470
= 574 0
imp 1472 336
= 216 626
imp 1474 89
all 1475
imp 1476 89
= 7 1048
imp 1478 89
all 1479
imp 1480 89
* 626 17
+ 1482 1
* 468 1048
v n10
+ 1484 1485
= 1483 1486
imp 1487 89
imp 1481 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1477 1493
imp 1494 89
imp 1473 1495
imp 1496 89
imp 1472 191
* 626 5
+ 1499 1
= 1500 1486
imp 1501 89
imp 1481 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1477 1507
imp 1508 89
imp 1498 1509
imp 1510 89
imp 1511 104
imp 1497 1512
all 1513
* 468 1485
v n11
+ 1515 1516
= 343 1517
imp 1518 89
imp 341 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 294 1524
imp 1525 89
imp 337 1526
imp 1527 89
= 356 1517
imp 1529 89
imp 341 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 294 1535
imp 1536 89
imp 355 1537
imp 1538 89
imp 1539 104
imp 1528 1540
all 1541
all 1542
* 468 489
+ 1544 574
spec 372 1545 1373
spec 1543 232 1546
spec 1514 127 1547
spec 1471 5 1548
mp 1429 1549 1373
imp 191 288
+ 1161 1
= 1552 1443
imp 1553 89
imp 226 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 220 1559
imp 1560 89
imp 1551 1561
imp 1562 89
= 1 489
= 489 1
* 17 468
* 112 468
= 1567 1
+ 17 17
= 1 1203
= 1203 1
+ 51 51
* 1572 17
* 1572 112
= 1574 1
* 51 17
+ 1576 1576
* 51 112
+ 1578 1578
= 1579 1
+ 17 1576
+ 112 1578
= 1582 113
spec 56 17 1373
refl 1581
law 1585
subst 1583 1576 17 1584 1586
+ 1 1578
= 1579 1588
refl 1577
law 1590
subst 1589 1576 17 1584 1591
subst 1580 1581 1569 1587 1592
* 1572 1
+ 55 55
= 1594 1595
+ 51 5
* 1597 1
+ 55 59
= 1598 1599
all 1600
spec 80 51 1373
spec 1601 51 1602
spec 1596 17 1603
subst 1575 1577 1569 1593 1604
= 1203 673
= 1 1572
= 1572 1
+ 51 0
s 1609
= 1610 193
add0 51
law 1612
refl 1610
law 1614
subst 1611 1609 51 1613 1615
addS 51 0
law 1617
subst 1608 1610 468 1616 1618
refl 1572
law 1620
subst 1607 1572 468 1619 1621
refl 1198
law 1623
subst 1606 468 1572 1622 1624
subst 1571 1573 1569 1605 1625
subst 1570 1198 1569 1626 1624
* 17 1572
* 112 1572
= 1629 1
* 17 51
+ 1631 1631
* 112 51
+ 1633 1633
= 1634 1
+ 17 1631
+ 112 1633
= 1637 113
spec 53 17 1373
refl 1636
law 1640
subst 1638 1631 17 1639 1641
+ 1 1633
= 1634 1643
refl 1632
law 1645
subst 1644 1631 17 1639 1646
subst 1635 1636 1569 1642 1647
* 112 216
+ 1633 299
= 1649 1650
* 127 8
* 127 1
+ 269 1653
= 1652 1654
all 1655
spec 74 17 1373
spec 1656 51 1657
spec 1651 51 1658
subst 1630 1632 1569 1648 1659
= 1567 299
refl 1566
law 1662
subst 1661 468 1572 1622 1663
subst 1568 1628 1569 1660 1664
subst 1568 1569 1198 1627 1665
v n13
s 1667
= 169 1668
imp 1669 89
all 1670
imp 1671 89
* 5 468
s 1673
+ 1674 1
= 1675 495
imp 1676 89
all 1677
imp 1678 89
+ 500 1673
= 127 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 419 1687
imp 1672 1688
all 1689
all 1690
s 626
+ 1692 1
s 1516
s 1694
* 1695 5
s 1696
= 1693 1697
imp 1698 89
all 1699
imp 1700 89
* 1 1697
+ 1702 626
= 17 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1701 1708
imp 1709 89
imp 1710 89
imp 1691 1711
imp 1712 89
imp 1713 89
imp 484 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
= 169 1667
imp 1723 89
all 1724
imp 1725 89
imp 1726 1688
all 1727
all 1728
* 1694 5
s 1730
= 1278 1731
imp 1732 89
all 1733
imp 1734 89
* 1 1731
+ 1736 232
= 17 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1735 1742
imp 1743 89
imp 1744 89
imp 1729 1745
imp 1746 89
imp 1747 89
imp 484 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
v n14
= 169 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 1688
all 1762
all 1763
+ 569 1
v n12
s 1766
* 1767 5
s 1768
= 1765 1769
imp 1770 89
all 1771
imp 1772 89
* 1 1769
+ 1774 489
= 17 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1773 1780
imp 1781 89
imp 1782 89
imp 1764 1783
imp 1784 89
imp 1785 89
imp 484 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
s 1757
= 169 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 1688
all 1800
all 1801
s 1767
* 1803 5
s 1804
= 254 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 112
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
imp 1818 89
imp 1802 1819
imp 1820 89
imp 1821 89
imp 484 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
= 1 1567
imp 1830 1831
imp 1794 1832
v n15
= 169 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 1688
all 1839
all 1840
* 1668 5
s 1842
= 231 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 127
= 17 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
imp 1856 89
imp 1841 1857
imp 1858 89
imp 1859 89
imp 484 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
s 1834
= 169 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 1688
all 1874
all 1875
s 1668
* 1877 5
s 1878
= 254 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 112
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
imp 1892 89
imp 1876 1893
imp 1894 89
imp 1895 89
imp 484 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
= 1 1673
imp 1904 1905
imp 1868 1906
all 1907
imp 625 1688
all 1909
all 1910
imp 1911 697
imp 1912 89
imp 1913 89
imp 484 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1129 1688
all 1923
all 1924
imp 1925 1149
imp 1926 89
imp 1927 89
imp 484 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 1905
imp 1922 1937
all 1938
all 1939
spec 1167 468 1373
spec 1940 626 1941
spec 1908 17 1942
spec 1833 232 1943
mp 1756 1944 1373
mp 1722 1945 1373
subst 1565 1566 1198 1666 1946
refl 232
law 1948
subst 1564 232 1198 1947 1949
= 343 574
imp 1951 89
imp 341 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 294 1957
imp 1958 89
imp 337 1959
imp 1960 89
+ 626 1
= 1962 51
imp 1963 89
all 1964
imp 1965 89
+ 1048 1
= 1967 51
imp 1968 89
all 1969
imp 1970 89
= 112 0
imp 1972 191
= 270 626
imp 1974 89
imp 268 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 790 1980
imp 1981 89
imp 1973 1982
imp 1983 89
= 1203 0
imp 1985 191
= 216 1210
imp 1987 89
all 1988
imp 1989 89
* 468 232
= 7 1991
imp 1992 89
all 1993
imp 1994 89
* 1210 5
+ 1996 1
= 1997 1443
imp 1998 89
imp 1995 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 1990 2004
imp 2005 89
imp 1986 2006
imp 2007 89
imp 1984 2008
imp 790 2009
imp 1971 2010
+ 1485 1
= 2012 51
imp 2013 89
all 2014
imp 2015 89
= 1169 1048
imp 2017 89
imp 317 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 718 2023
imp 2024 89
imp 1183 2025
imp 2026 89
= 1209 1486
imp 2028 89
imp 1207 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 1202 2034
imp 2035 89
imp 1197 2036
imp 2037 89
imp 2027 2038
imp 718 2039
imp 2016 2040
all 2041
= 1169 1485
imp 2043 89
imp 317 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 718 2049
imp 2050 89
imp 1183 2051
imp 2052 89
+ 1515 112
= 1209 2054
imp 2055 89
imp 1207 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 1202 2061
imp 2062 89
imp 1197 2063
imp 2064 89
imp 2053 2065
imp 718 2066
imp 1182 2067
all 2068
all 2069
spec 1228 489 1373
spec 2070 574 2071
spec 2042 17 2072
spec 2011 5 2073
mp 1966 2074 1373
= 254 1769
imp 2076 89
all 2077
imp 2078 89
+ 1774 112
= 17 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2079 2085
imp 2086 89
imp 2087 89
imp 1764 2088
imp 2089 89
imp 2090 89
imp 484 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 220
imp 1009 1688
all 2101
all 2102
imp 2103 1082
imp 2104 89
imp 2105 89
imp 484 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 220
all 2115
spec 1233 468 1373
spec 544 51 1373
mp 1241 2117 2118
spec 2116 626 2119
spec 2100 17 2120
mp 1756 2121 1373
mp 294 2075 2122
mp 1961 2123 1373
subst 1563 1198 232 1950 2124
mp 1414 1550 2125
subst 1389 127 5 2126 1373
mp 1275 1377 2127
mp 1258 2128 1373
intro 2129
intro 2130
intro 2131
intro 2132
intro 2133
intro 2134
gen 2135
gen 2136
gen 2137
gen 2138
gen 2139
gen 2140
intro 2141
gen 2142
gen 2143
gen 2144
intro 2145
imp 621 220
all 2147
imp 1231 2148
all 2149
imp 536 220
all 2151
ind 1231
imp 488 590
all 2154
all 2155
imp 2156 525
imp 2157 89
imp 2158 89
imp 484 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 537
spec 539 5 1373
spec 2168 1 2169
mp 536 2170 1373
refl 1
law 2172
subst 1236 1 51 2171 2173
spec 92 51 1373
subst 220 51 1 2174 2175
intro 2176
gen 2177
mp 2152 2153 2178
= 169 626
imp 2180 89
all 2181
imp 2182 89
* 5 1048
s 2184
+ 2185 1
= 2186 495
imp 2187 89
all 2188
imp 2189 89
+ 500 2184
= 127 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2190 2196
imp 2197 89
imp 419 2198
imp 2183 2199
all 2200
all 2201
* 569 5
s 2203
= 254 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 112
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2202 2218
imp 2219 89
imp 2220 89
imp 484 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
* 1 127
= 5 2230
imp 2231 89
imp 2229 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 1160 2237
imp 573 2199
all 2239
all 2240
imp 2241 610
imp 2242 89
imp 2243 89
imp 484 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
* 5 1485
s 2253
+ 2254 1
= 2255 495
imp 2256 89
all 2257
imp 2258 89
+ 500 2253
= 127 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2259 2265
imp 2266 89
imp 419 2267
imp 625 2268
all 2269
all 2270
imp 2271 661
imp 2272 89
imp 2273 89
imp 484 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
* 1 232
= 5 2283
imp 2284 89
imp 2282 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2252 2290
all 2291
spec 683 17 1373
spec 2292 5 2293
spec 2238 1 2294
mp 621 2295 1373
mp 674 1373 1373
intro 2297
intro 2298
mp 676 1373 2299
intro 2300
dne 2301
refl 5
law 2303
subst 1295 5 673 2302 2304
spec 725 1 1373
spec 724 112 2306
imp 2229 220
spec 2308 1 1373
mp 672 1373 1373
intro 2310
intro 2311
mp 676 1373 2312
intro 2313
dne 2314
mp 672 2309 2315
mp 220 2307 2316
mp 790 2317 1373
subst 220 673 5 2305 2318
mp 718 1373 2319
intro 2320
gen 2321
mp 679 2296 2322
intro 2323
dne 2324
intro 2325
gen 2326
intro 2327
gen 2328
mp 2150 2179 2329
intro 2330
gen 2331
mp 1234 2146 2332
intro 2333
mp 1191 1373 1373
intro 2335
intro 2336
mp 1193 1373 2337
intro 2338
dne 2339
mp 718 2340 1373
= 1198 0
imp 2342 336
= 216 1203
imp 2344 89
all 2345
imp 2346 89
= 7 1210
imp 2348 89
all 2349
imp 2350 89
* 1203 17
+ 2352 1
+ 1991 127
= 2353 2354
imp 2355 89
imp 2351 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2347 2361
imp 2362 89
imp 2343 2363
imp 2364 89
+ 1195 127
s 2366
+ 2367 1
= 2368 1203
imp 2369 89
all 2370
imp 2371 89
+ 1246 112
+ 1208 2373
= 2374 1211
imp 2375 89
imp 2372 2376
imp 2377 89
imp 1985 288
* 1210 112
+ 2380 1
+ 1544 232
= 2381 2382
imp 2383 89
imp 1995 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 1990 2389
imp 2390 89
imp 2379 2391
imp 2392 89
imp 2358 2393
= 1997 2382
imp 2395 89
imp 1995 2396
imp 2397 89
= 1210 0
imp 2399 336
= 216 1991
imp 2401 89
all 2402
imp 2403 89
= 7 1544
imp 2405 89
all 2406
imp 2407 89
* 1991 17
+ 2409 1
+ 1402 489
= 2410 2411
imp 2412 89
imp 2408 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2404 2418
imp 2419 89
imp 2400 2420
imp 2421 89
imp 2398 2422
all 2423
= 1169 2411
imp 2425 89
imp 317 2426
imp 2427 89
+ 1442 574
= 343 2429
imp 2430 89
imp 341 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 294 2436
imp 2437 89
imp 337 2438
imp 2439 89
imp 2428 2440
all 2441
all 2442
spec 1177 1211 1373
spec 2443 1198 2444
spec 2424 5 2445
spec 2394 2373 2446
+ 1195 230
+ 2448 1
= 2449 1203
imp 2450 89
all 2451
imp 2452 89
= 2368 2448
imp 2454 89
all 2455
imp 2456 89
+ 1198 232
s 2458
+ 2459 1
+ 1198 233
= 2460 2461
imp 2462 89
all 2463
imp 2464 89
+ 2461 1
= 2466 5
imp 2467 89
all 2468
imp 2469 89
= 2460 5
imp 2471 89
all 2472
imp 2473 89
imp 2470 2474
imp 2465 2475
+ 1203 489
s 2477
+ 2478 1
= 2479 17
imp 2480 89
all 2481
imp 2482 89
= 2479 5
imp 2484 89
all 2485
imp 2486 89
imp 108 2487
imp 2483 2488
all 2489
+ 1246 253
s 2373
spec 125 2492 1373
spec 2490 2491 2493
spec 2476 1198 2494
= 2492 2491
= 2367 1
imp 2497 2474
spec 110 2492 1373
spec 2498 2491 2499
+ 1 112
+ 1 2501
+ 51 2502
= 1 2448
= 2448 1
+ 1 1
+ 51 112
+ 2506 2507
+ 5 5
+ 51 127
+ 2509 2510
= 2511 1
+ 51 2501
+ 1 2513
+ 5 216
+ 51 8
= 2515 2516
spec 34 1 1373
spec 33 51 2518
spec 2517 2501 2519
+ 1 2507
+ 1 2521
+ 5 2510
+ 5 2523
= 2524 8
spec 2517 112 2519
refl 2522
law 2527
subst 2525 2521 2513 2526 2528
+ 2509 1
+ 5 8
= 2530 2531
spec 23 1 1373
spec 22 1 2533
spec 2532 2507 2534
subst 2512 2522 2514 2529 2535
subst 2512 2514 2503 2520 2536
+ 2506 253
+ 2509 230
= 2539 2530
= 230 1
+ 112 51
+ 1 127
= 128 2543
spec 15 112 1373
spec 2544 51 2545
+ 127 51
= 1 2547
= 2547 1
+ 112 0
s 2550
+ 127 0
s 2552
= 2553 193
add0 112
law 2555
refl 2551
law 2557
subst 2554 2550 112 2556 2558
addS 112 0
law 2560
subst 2549 2551 253 2559 2561
refl 2542
law 2563
subst 2548 2542 253 2562 2564
subst 2541 2542 2507 2546 2565
refl 2538
law 2567
subst 2540 253 2507 2566 2568
+ 1 230
= 2448 2570
= 1195 1
* 1572 5
= 2573 1
+ 470 470
= 2575 1
+ 1 55
+ 5 470
= 2578 8
spec 56 1 1373
refl 2577
law 2581
subst 2579 55 1 2580 2582
+ 1 470
= 2575 2584
refl 1595
law 2586
subst 2585 55 1 2580 2587
subst 2576 2577 2506 2583 2588
spec 1596 1 1603
subst 2574 1595 2506 2589 2590
= 1195 64
refl 1246
law 2593
subst 2592 468 1572 1622 2594
subst 2572 1594 2506 2591 2595
refl 2491
law 2597
subst 2571 1246 2506 2596 2598
subst 2505 2538 2508 2569 2599
subst 2505 2508 2503 2537 2600
subst 2504 2491 2503 2601 2598
+ 2502 51
+ 5 127
+ 5 2604
+ 2605 51
= 2606 1
+ 2501 51
+ 1 2608
+ 2604 51
+ 5 2610
= 2611 8
= 2610 1
+ 1 2542
+ 5 2547
= 2615 8
refl 2614
law 2617
subst 2616 2542 2507 2546 2618
+ 2604 1
+ 5 128
= 2620 2621
spec 22 112 2533
spec 2622 51 2623
subst 2613 2614 2521 2619 2624
subst 2613 2521 2513 2526 2625
refl 2609
law 2627
subst 2612 2608 2513 2626 2628
+ 2605 1
+ 5 2620
= 2630 2631
spec 22 2501 2533
spec 2632 51 2633
subst 2607 2609 2514 2629 2634
subst 2607 2514 2503 2520 2635
s 2502
= 1 2606
+ 2502 0
s 2639
+ 2605 0
s 2641
= 2642 193
add0 2502
law 2644
refl 2640
law 2646
subst 2643 2639 2502 2645 2647
addS 2502 0
law 2649
subst 2607 2640 2637 2648 2650
refl 2603
law 2652
subst 2638 2603 2637 2651 2653
= 2367 193
= 2366 1
+ 2506 112
spec 2532 112 2534
= 2366 2543
refl 2373
law 2660
subst 2659 1246 2506 2596 2661
subst 2656 2657 2502 2658 2662
refl 2492
law 2664
subst 2655 2373 2502 2663 2665
subst 2497 2637 2603 2654 2666
subst 2497 2603 2503 2636 2667
subst 2497 2503 2491 2602 2668
mp 2496 2500 2669
mp 2457 2495 2670
+ 1203 1
= 2672 1203
imp 2673 89
all 2674
imp 2675 89
= 2466 1210
imp 2677 89
all 2678
imp 2679 89
+ 1210 1
= 2681 5
imp 2682 89
all 2683
imp 2684 89
imp 2685 2470
imp 2680 2686
+ 1203 569
+ 2688 1
= 2689 17
imp 2690 89
all 2691
imp 2692 89
= 2689 5
imp 2694 89
all 2695
imp 2696 89
imp 108 2697
imp 2693 2698
all 2699
spec 125 2491 1373
spec 2700 1198 2701
spec 2687 1198 2702
+ 1195 468
+ 2704 1
= 2705 1203
imp 2706 89
all 2707
imp 2708 89
= 2449 2704
imp 2710 89
all 2711
imp 2712 89
+ 1198 468
= 2466 2714
imp 2715 89
all 2716
imp 2717 89
+ 2714 1
= 2719 5
imp 2720 89
all 2721
imp 2722 89
imp 2723 2470
imp 2718 2724
+ 1246 468
spec 2700 2726 2701
spec 2725 1198 2727
+ 1195 1
= 2729 1195
imp 2730 89
all 2731
imp 2732 89
+ 1198 1
= 2734 1198
imp 2735 89
all 2736
imp 2737 89
= 1278 5
imp 2739 89
all 2740
imp 2741 89
+ 1198 5
= 2466 2743
imp 2744 89
all 2745
imp 2746 89
imp 2742 2747
imp 2738 2748
+ 1203 17
+ 2750 1
+ 1203 5
= 2751 2752
imp 2753 89
all 2754
imp 2755 89
imp 108 2756
imp 2676 2757
all 2758
= 2681 112
imp 2760 89
all 2761
imp 2762 89
+ 1210 17
+ 2764 1
= 2765 135
imp 2766 89
all 2767
imp 2768 89
imp 108 2769
imp 2763 2770
all 2771
all 2772
spec 144 1246 1373
spec 2773 1246 2774
spec 2759 253 2775
spec 2749 468 2776
spec 92 1246 1373
mp 2733 2777 2778
= 128 51
imp 2780 89
all 2781
imp 2782 89
+ 232 1
= 2784 5
imp 2785 89
all 2786
imp 2787 89
= 1278 6
imp 2789 89
all 2790
imp 2791 89
imp 2788 2792
spec 175 112 1373
spec 2793 51 2794
mp 2783 2795 1373
mp 1263 2779 2796
mp 2713 2728 2797
* 468 6
+ 2799 1
= 2800 1203
imp 2801 89
all 2802
imp 2803 89
= 2705 2799
imp 2805 89
all 2806
imp 2807 89
* 468 168
= 2719 2809
imp 2810 89
all 2811
imp 2812 89
+ 2809 1
= 2814 5
imp 2815 89
all 2816
imp 2817 89
imp 2818 2723
imp 2813 2819
+ 1203 468
+ 2821 1
= 2822 17
imp 2823 89
all 2824
imp 2825 89
= 2822 5
imp 2827 89
all 2828
imp 2829 89
imp 108 2830
imp 2826 2831
all 2832
* 468 193
spec 125 2726 1373
spec 2833 2834 2835
spec 2820 1198 2836
= 2726 2834
= 2704 1
imp 2839 2723
spec 110 2726 1373
spec 2840 2834 2841
+ 51 2506
+ 51 2843
= 1 2799
= 2799 1
* 1572 216
* 1572 1597
= 2848 1
+ 216 216
+ 1597 1597
= 2851 1
+ 1 216
+ 51 2853
+ 5 1597
+ 51 2855
= 2856 216
spec 2517 1 2519
refl 2854
law 2859
subst 2857 2853 2843 2858 2860
+ 1597 1
= 2862 2516
all 2863
spec 23 51 1373
spec 2864 1 2865
spec 2863 216 2866
subst 2852 2854 2844 2861 2867
* 51 216
+ 2869 2869
* 51 1597
+ 2871 2871
= 2872 1
+ 216 2869
+ 1597 2871
= 2875 2862
= 2871 1
* 51 51
+ 2878 55
+ 2878 470
= 2880 1
+ 51 55
+ 51 470
= 2883 216
refl 2882
law 2885
subst 2884 55 1 2580 2886
= 2880 2584
spec 56 51 1373
refl 2879
law 2890
subst 2888 2878 51 2889 2891
subst 2881 2882 216 2887 2892
= 2869 2879
* 51 8
+ 470 55
= 2895 2896
all 2897
spec 74 51 1373
spec 2898 51 2899
spec 2894 1 2900
subst 2877 2879 216 2893 2901
refl 2874
law 2903
subst 2876 2869 216 2902 2904
+ 1 2871
= 2872 2906
refl 2870
law 2908
subst 2907 2869 216 2902 2909
subst 2873 2874 2850 2905 2910
spec 1596 216 1603
subst 2849 2870 2850 2911 2912
subst 2849 2850 2844 2868 2913
* 1572 193
* 1572 6
= 2916 1594
= 6 1
+ 1 51
spec 15 1 1373
spec 14 51 2920
+ 5 51
= 1 2922
= 2922 1
+ 1 0
s 2925
+ 5 0
s 2927
= 2928 193
add0 1
law 2930
refl 2926
law 2932
subst 2929 2925 1 2931 2933
addS 1 0
law 2935
subst 2924 2926 193 2934 2936
refl 2919
law 2938
subst 2923 2919 193 2937 2939
subst 2918 2919 216 2921 2940
refl 2915
law 2942
subst 2917 193 216 2941 2943
* 1 6
= 2799 2945
refl 2834
law 2947
subst 2946 468 1572 1622 2948
subst 2846 2915 2847 2944 2949
subst 2846 2847 2844 2914 2950
subst 2845 2834 2844 2951 2948
+ 2506 1572
+ 2509 1572
= 2954 1
+ 51 216
+ 1 2956
+ 51 1597
+ 5 2958
= 2959 1
spec 2517 216 2519
subst 2960 2854 2844 2861 2961
+ 1 1572
+ 1 2963
+ 5 1572
+ 5 2965
= 2966 8
= 2965 1
+ 51 2919
+ 51 2922
= 2970 216
refl 2969
law 2972
subst 2971 2919 216 2921 2973
spec 2517 51 2519
subst 2968 2969 2956 2974 2975
refl 2964
law 2977
subst 2967 2963 2956 2976 2978
spec 2532 1572 2534
subst 2955 2964 2957 2979 2980
subst 2955 2957 2844 2962 2981
+ 2506 468
+ 2509 468
= 2984 2530
refl 2983
law 2986
subst 2985 468 1572 1622 2987
+ 1 468
= 2704 2989
refl 2726
law 2991
subst 2990 1246 2506 2596 2992
subst 2839 2983 2953 2988 2993
subst 2839 2953 2844 2982 2994
subst 2839 2844 2834 2952 2995
mp 2838 2842 2996
mp 2808 2837 2997
= 2814 1210
imp 2999 89
all 3000
imp 3001 89
imp 2685 2818
imp 3002 3003
* 468 253
+ 3005 1
= 3006 17
imp 3007 89
all 3008
imp 3009 89
= 3006 5
imp 3011 89
all 3012
imp 3013 89
imp 108 3014
imp 3010 3015
all 3016
spec 125 2834 1373
spec 3017 1198 3018
spec 3004 1198 3019
= 469 468
imp 3021 89
all 3022
imp 3023 89
= 2814 1195
imp 3025 89
all 3026
imp 3027 89
imp 186 3028
imp 3024 3029
= 2734 1195
imp 3031 89
all 3032
imp 3033 89
imp 108 3034
imp 3024 3035
all 3036
= 469 112
imp 3038 89
all 3039
imp 3040 89
= 2734 148
imp 3042 89
all 3043
imp 3044 89
imp 108 3045
imp 3041 3046
all 3047
all 3048
spec 157 468 1373
spec 3049 468 3050
spec 3037 193 3051
spec 3030 17 3052
spec 92 468 1373
mp 3024 3053 3054
mp 317 3055 1373
mp 2804 3020 3056
= 1198 1198
imp 1571 2685
spec 110 1198 1373
spec 3059 1198 3060
mp 3058 3061 1624
mp 2676 3057 3062
mp 2804 2998 3063
mp 2709 2798 3064
mp 2453 2703 3065
mp 2676 3066 3062
mp 2453 2671 3067
mp 2372 1373 3068
+ 2352 2366
= 3070 1
* 468 1169
+ 3072 112
* 468 865
+ 3074 127
= 3075 1264
refl 3073
law 3077
subst 3076 1169 127 1373 3078
* 5 17
+ 3080 112
+ 3080 3081
+ 1 3082
+ 1 3083
= 1 3075
= 3075 1
+ 3080 3080
+ 1 3087
+ 1 3088
+ 3089 112
* 17 112
+ 3091 3091
+ 5 3092
+ 5 3093
+ 3094 127
= 3095 1
+ 3088 112
+ 1 3097
+ 3093 127
+ 5 3099
= 3100 8
= 3099 1
+ 3087 112
+ 1 3103
+ 3092 127
+ 5 3105
= 3106 8
+ 3092 1
+ 3091 1
+ 3091 3109
= 3108 3110
* 112 127
+ 3112 5
+ 3113 1
+ 3112 8
= 3114 3115
all 3116
spec 23 3080 1373
spec 3117 3080 3118
spec 3111 112 3119
refl 3104
law 3121
subst 3107 3103 3082 3120 3122
+ 3093 1
+ 5 3108
= 3124 3125
spec 22 3087 2533
spec 3126 112 3127
subst 3102 3104 3083 3123 3128
refl 3098
law 3130
subst 3101 3097 3083 3129 3131
+ 3094 1
+ 5 3124
= 3133 3134
spec 22 3088 2533
spec 3135 112 3136
subst 3096 3098 3084 3132 3137
= 3075 2543
= 3074 1
+ 1 3080
* 1572 3141
+ 5 3091
* 1572 3143
= 3144 1
+ 3141 3141
+ 3143 3143
= 3147 1
+ 3080 3141
+ 1 3149
+ 3091 3143
+ 5 3151
= 3152 8
+ 3091 8
+ 5 3109
= 3154 3155
+ 3112 1
+ 5 3157
= 3115 3158
all 3159
spec 34 3080 1373
spec 3160 1 3161
spec 3156 3080 3162
refl 3150
law 3164
subst 3153 3149 3088 3163 3165
+ 3143 1
= 3167 3155
spec 22 3080 2533
spec 3168 3141 3169
subst 3148 3150 3089 3166 3170
* 51 3141
+ 3172 3172
* 51 3143
+ 3174 3174
= 3175 1
+ 3141 3172
+ 3143 3174
= 3178 3167
= 3174 1
* 51 3080
+ 55 3181
* 51 3091
+ 470 3183
= 3184 1
+ 1 3181
+ 5 3183
= 3187 8
spec 56 3080 1373
refl 3186
law 3190
subst 3188 3181 3080 3189 3191
+ 1 3183
= 3184 3193
refl 3182
law 3195
subst 3194 55 1 2580 3196
subst 3185 3186 3141 3192 3197
spec 2898 1 2899
spec 2897 3080 3199
subst 3180 3182 3141 3198 3200
refl 3177
law 3202
subst 3179 3172 3141 3201 3203
+ 1 3174
= 3175 3205
refl 3173
law 3207
subst 3206 3172 3141 3201 3208
subst 3176 3177 3146 3204 3209
spec 1596 3141 1603
subst 3145 3173 3146 3210 3211
subst 3145 3146 3089 3171 3212
* 1572 1169
* 1572 865
= 3215 1594
= 865 1
+ 3080 1
+ 1 3091
= 3109 3219
spec 15 3080 1373
spec 3220 1 3221
= 865 13
= 299 673
spec 66 17 1373
spec 3224 5 3225
refl 1169
law 3227
subst 3223 69 3080 3226 3228
subst 3217 3218 3141 3222 3229
refl 3214
law 3231
subst 3216 1169 3141 3230 3232
= 3074 868
refl 3072
law 3235
subst 3234 468 1572 1622 3236
subst 3140 3214 3142 3233 3237
subst 3140 3142 3089 3213 3238
subst 3139 3072 3089 3239 3078
subst 3086 3090 3084 3138 3240
subst 3085 3073 3084 3241 3078
+ 3087 2502
+ 3092 2605
= 3244 1
+ 1 3081
+ 1 3246
+ 3080 3247
+ 3091 127
+ 5 3249
+ 5 3250
+ 3091 3251
= 3252 1
+ 3080 3246
+ 1 3254
+ 3091 3250
+ 5 3256
= 3257 8
spec 3156 3081 3162
refl 3255
law 3260
subst 3258 3254 3083 3259 3261
spec 3156 3246 3162
subst 3253 3255 3084 3262 3263
+ 3080 2502
+ 3080 3265
+ 3091 2605
+ 3091 3267
= 3268 3109
= 3267 1
+ 3080 2501
+ 1 3271
+ 3091 2604
+ 5 3273
= 3274 8
spec 3156 112 3162
refl 3272
law 3277
subst 3275 3271 3246 3276 3278
spec 3156 2501 3162
subst 3270 3272 3247 3279 3280
refl 3266
law 3282
subst 3269 3265 3247 3281 3283
spec 3111 2502 3119
subst 3245 3266 3248 3284 3285
subst 3245 3248 3084 3264 3286
+ 3087 2373
+ 3092 2366
= 3289 3108
refl 3288
law 3291
subst 3290 2373 2502 2663 3292
+ 1 2366
= 3070 3294
= 2352 1
* 1569 5
+ 112 112
* 3298 17
= 3299 1
+ 69 69
+ 342 342
= 3302 1
+ 3080 69
+ 3091 342
= 3305 3109
refl 3304
law 3307
subst 3306 69 3080 3226 3308
+ 1 342
= 3302 3310
refl 3301
law 3312
subst 3311 69 3080 3226 3313
subst 3303 3304 3087 3309 3314
* 3298 1
+ 299 299
= 3316 3317
+ 127 5
* 3319 1
+ 1653 59
= 3320 3321
all 3322
spec 80 17 1373
spec 3323 17 3324
spec 3318 5 3325
subst 3300 3301 3087 3315 3326
* 1 17
= 2352 3328
refl 1208
law 3330
subst 3329 1198 1569 1626 3331
subst 3296 3297 3087 3327 3332
refl 2374
law 3334
subst 3295 1208 3087 3333 3335
subst 3071 3288 3243 3293 3336
subst 3071 3243 3084 3287 3337
subst 3071 3084 3073 3242 3338
subst 3071 3073 1211 3079 3339
mp 2375 3069 3340
intro 3341
mp 2378 2447 3342
intro 3343
mp 1184 1373 1373
intro 3345
intro 3346
mp 1186 1373 3347
intro 3348
dne 3349
mp 1184 3344 3350
intro 3351
mp 317 1373 1373
intro 3353
intro 3354
mp 1186 1373 3355
intro 3356
dne 3357
mp 317 3352 3358
intro 3359
mp 1187 3360 1373
mp 2365 1373 3361
intro 3362
gen 3363
mp 1189 2341 3364
intro 3365
dne 3366
intro 3367
intro 3368
intro 3369
gen 3370
gen 3371
gen 3372
gen 3373
mp 1229 2334 3374
intro 3375
= 0 17
= 0 1
imp 3378 89
imp 220 3379
spec 189 0 1373
spec 3380 17 3381
= 216 168
imp 3383 89
all 3384
imp 3385 89
imp 186 220
imp 3386 3387
imp 108 220
imp 718 3389
all 3390
spec 125 51 1373
spec 3391 193 3392
spec 3388 17 3393
imp 97 544
spec 175 0 1373
spec 3395 1 3396
spec 97 1 1373
mp 97 3397 3398
mp 544 3394 3399
mp 1172 1373 3355
intro 3401
dne 3402
mp 317 3400 3403
mp 294 3382 3404
refl 17
law 3406
subst 312 17 0 1373 3407
mp 3377 3405 3408
intro 3409
dne 3410
intro 3411
mp 337 1373 3412
spec 348 1 1373
mp 1173 3414 1373
intro 3415
intro 3416
mp 351 3413 3417
intro 3418
intro 3419
gen 3420
gen 3421
gen 3422
gen 3423
mp 1178 3376 3424
intro 3425
* 127 489
s 3427
+ 3428 1
= 3429 1135
imp 3430 89
all 3431
imp 3432 89
+ 1140 3427
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3433 3439
imp 3440 89
imp 3441 89
imp 1132 3442
imp 3443 89
imp 3444 89
imp 484 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
= 169 1692
imp 3454 89
all 3455
imp 3456 89
imp 3457 2199
all 3458
all 3459
s 569
* 3461 5
s 3462
= 231 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 127
= 17 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
imp 3476 89
imp 3460 3477
imp 3478 89
imp 3479 89
imp 484 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
= 254 3463
imp 3489 89
all 3490
imp 3491 89
+ 3468 112
= 17 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3492 3498
imp 3499 89
imp 3500 89
imp 3460 3501
imp 3502 89
imp 3503 89
imp 484 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 104
imp 3488 3513
s 1048
= 169 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 2268
all 3520
all 3521
s 1125
* 3523 5
s 3524
= 231 3525
imp 3526 89
all 3527
imp 3528 89
* 1 3525
+ 3530 127
= 17 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3529 3536
imp 3537 89
imp 3538 89
imp 3522 3539
imp 3540 89
imp 3541 89
imp 484 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
= 254 3525
imp 3551 89
all 3552
imp 3553 89
+ 3530 112
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 3562 89
imp 3522 3563
imp 3564 89
imp 3565 89
imp 484 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 104
imp 3550 3575
all 3576
* 5 1516
s 3578
+ 3579 1
= 3580 495
imp 3581 89
all 3582
imp 3583 89
+ 500 3578
= 127 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 419 3592
imp 625 3593
all 3594
all 3595
imp 3596 697
imp 3597 89
imp 3598 89
imp 484 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3596 661
imp 3608 89
imp 3609 89
imp 484 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 104
imp 3607 3619
all 3620
all 3621
spec 713 112 1373
spec 3622 168 3623
spec 3577 1 3624
spec 3514 1161 3625
mp 1160 3626 1373
* 112 574
s 3628
+ 3629 1
= 3630 3463
imp 3631 89
all 3632
imp 3633 89
+ 3468 3628
= 17 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
imp 3642 89
imp 3460 3643
imp 3644 89
imp 3645 89
imp 484 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 2229 3654
imp 1009 2268
all 3656
all 3657
imp 3658 1082
imp 3659 89
imp 3660 89
imp 484 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 573 2268
all 3670
all 3671
* 112 626
s 3673
+ 3674 1
= 3675 596
imp 3676 89
all 3677
imp 3678 89
+ 601 3673
= 17 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
imp 3687 89
imp 3672 3688
imp 3689 89
imp 3690 89
imp 484 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3669 3699
all 3700
spec 1123 112 1373
spec 3701 17 3702
spec 3655 5 3703
mp 708 3704 1373
mp 3453 3627 3705
intro 3706
intro 3707
gen 3708
gen 3709
gen 3710
gen 3711
mp 1168 3426 3712
intro 3713
* 232 574
s 3715
+ 3716 1
= 3717 3463
imp 3718 89
all 3719
imp 3720 89
+ 3468 3715
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
imp 3729 89
imp 3460 3730
imp 3731 89
imp 3732 89
imp 484 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
= 7 807
imp 3742 89
all 3743
imp 3744 89
* 1 807
+ 3746 5
= 489 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
imp 3754 419
imp 3457 3755
all 3756
all 3757
imp 3758 89
imp 3729 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 929 419
imp 3519 3767
all 3768
all 3769
imp 3770 89
imp 3562 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
* 17 127
= 1048 1017
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 1015 3785
imp 3786 89
imp 3787 419
imp 1009 3788
all 3789
all 3790
imp 3791 89
imp 1005 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
all 3800
all 3801
spec 1040 5 1373
spec 3802 1 3803
spec 1038 253 3804
spec 3779 3780 3805
* 489 626
s 3807
+ 3808 1
= 3809 3525
imp 3810 89
all 3811
imp 3812 89
+ 3530 3807
= 17 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3813 3819
imp 3820 89
imp 3821 89
imp 3522 3822
imp 3823 89
imp 3824 89
imp 484 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
s 1485
= 169 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 3593
all 3839
all 3840
* 574 1048
s 3842
+ 3843 1
s 1692
* 3845 5
s 3846
= 3844 3847
imp 3848 89
all 3849
imp 3850 89
* 1 3847
+ 3852 3842
= 17 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3851 3858
imp 3859 89
imp 3860 89
imp 3841 3861
imp 3862 89
imp 3863 89
imp 484 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
= 112 477
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 475 3877
imp 3878 89
= 232 412
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 410 3884
imp 3885 89
= 232 2260
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 2259 3891
imp 3892 89
imp 3886 3893
imp 3519 3894
all 3895
all 3896
= 112 3814
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3813 3902
imp 3903 89
imp 3904 89
imp 3897 3905
imp 3906 89
imp 3907 89
imp 3879 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
spec 3870 5 1373
spec 3911 1 1373
s 1578
= 469 3916
imp 3917 89
all 3918
imp 3919 89
* 1 3916
+ 3921 51
= 127 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3920 3927
imp 3928 89
= 216 569
imp 3930 89
all 3931
imp 3932 89
= 216 1125
imp 3934 89
all 3935
imp 3936 89
* 51 127
s 3938
= 7 3939
imp 3940 89
all 3941
imp 3942 89
* 1 3939
+ 3944 5
= 232 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
s 1576
= 7 3953
imp 3954 89
all 3955
imp 3956 89
* 1 3953
+ 3958 5
= 112 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3957 3964
imp 3965 89
imp 3952 3966
imp 3937 3967
spec 3757 0 1373
spec 3968 51 3969
spec 544 232 1373
mp 3933 3970 3971
mp 3929 3972 1373
mp 484 1373 3973
= 5 574
imp 3975 89
* 493 232
s 3977
= 2186 3978
imp 3979 89
all 3980
imp 3981 89
* 1 3978
+ 3983 2184
= 489 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3982 3989
imp 3990 89
+ 493 1
= 3992 1692
imp 3993 89
all 3994
imp 3995 89
s 253
+ 3997 1
= 3998 3515
imp 3999 89
all 4000
imp 4001 89
* 3997 489
s 4003
= 7 4004
imp 4005 89
all 4006
imp 4007 89
* 1 4004
+ 4009 5
= 574 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4008 4015
imp 4016 89
* 3997 127
s 4018
= 7 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 5
= 232 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
imp 4017 4032
imp 4002 4033
* 1 626
imp 1024 3754
imp 3838 4036
all 4037
spec 4038 6 1373
spec 4034 4035 4039
= 254 5
imp 4041 89
all 4042
imp 4043 89
= 3998 6
imp 4045 89
all 4046
imp 4047 89
imp 4044 4048
spec 175 6 1373
spec 4049 574 4050
mp 2183 4051 1373
mp 3996 4040 4052
= 254 1048
imp 4054 89
all 4055
imp 4056 89
* 253 489
s 4058
= 7 4059
imp 4060 89
all 4061
imp 4062 89
* 1 4059
+ 4064 5
= 574 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4063 4070
imp 4071 89
= 2255 4004
imp 4073 89
all 4074
imp 4075 89
+ 4009 2253
= 574 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 4076 4082
imp 4083 89
imp 4072 4084
imp 4057 4085
= 169 1485
imp 4087 89
all 4088
imp 4089 89
* 493 574
s 4091
= 3580 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 3578
= 626 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
imp 1024 4105
imp 4090 4106
all 4107
spec 4108 5 1373
spec 4086 1 4109
mp 2183 4110 1373
all 4038
= 169 1694
imp 4113 89
all 4114
imp 4115 89
imp 4116 1058
all 4117
all 4118
= 254 3515
imp 4120 89
all 4121
imp 4122 89
imp 460 4072
imp 4123 4124
imp 4119 4125
= 169 1767
imp 4127 89
all 4128
imp 4129 89
* 168 1048
s 4131
= 7 4132
imp 4133 89
all 4134
imp 4135 89
* 1 4132
+ 4137 5
= 1485 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4136 4143
imp 4144 89
imp 4145 1024
imp 4130 4146
all 4147
all 4148
imp 3754 1024
imp 3838 4150
imp 4149 4151
all 4152
* 168 1485
s 4154
= 7 4155
imp 4156 89
all 4157
imp 4158 89
* 1 4155
+ 4160 5
= 1516 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4159 4166
imp 4167 89
imp 4168 1057
imp 914 4169
all 4170
all 4171
imp 929 1057
imp 298 4173
imp 4172 4174
all 4175
all 4176
* 168 1516
s 4178
= 7 4179
imp 4180 89
all 4181
imp 4182 89
* 1 4179
+ 4184 5
= 1766 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4183 4190
imp 4191 89
= 1485 922
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 920 4197
imp 4198 89
imp 4192 4199
imp 914 4200
all 4201
all 4202
= 626 970
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 968 4208
imp 4209 89
imp 4210 4145
imp 298 4211
imp 4203 4212
all 4213
all 4214
all 4215
* 168 1766
s 4217
= 7 4218
imp 4219 89
all 4220
imp 4221 89
* 1 4218
+ 4223 5
= 1667 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4222 4229
imp 4230 89
imp 4231 929
imp 914 4232
all 4233
all 4234
imp 1068 4168
imp 298 4236
imp 4235 4237
all 4238
all 4239
all 4240
all 4241
= 1757 1050
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 1047 4247
imp 4248 89
imp 4249 929
imp 914 4250
all 4251
all 4252
= 1766 922
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 920 4258
imp 4259 89
imp 1068 4260
imp 298 4261
imp 4253 4262
all 4263
all 4264
all 4265
all 4266
all 4267
spec 1077 232 1373
spec 4268 127 4269
spec 4242 112 4270
spec 4216 17 4271
spec 4177 1125 4272
spec 4153 5 4273
spec 4126 1 4274
mp 4112 4275 1373
mp 3457 4276 1373
mp 419 4277 1373
mp 3754 4111 4278
mp 3991 4053 4279
intro 4280
= 25 626
imp 4282 89
all 4283
imp 4284 89
imp 277 4044
imp 121 4286
spec 210 5 1373
spec 4287 574 4288
= 254 6
imp 4290 89
all 4291
imp 4292 89
imp 4293 121
spec 740 5 1373
spec 4294 574 4295
mp 3457 4296 1373
mp 4285 4289 4297
mp 3976 4298 1373
mp 2183 4281 4299
mp 2198 1373 4300
intro 4301
* 17 1485
s 4303
+ 4304 1
s 6
* 4306 127
s 4307
= 4305 4308
imp 4309 89
all 4310
imp 4311 89
* 1 4308
+ 4313 4303
= 232 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4312 4319
imp 4320 89
subst 1295 5 574 1373 2304
s 3515
* 4323 127
s 4324
= 2255 4325
imp 4326 89
all 4327
imp 4328 89
* 1 4325
+ 4330 2253
= 232 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4329 4336
imp 4337 89
* 1692 112
s 4339
= 7 4340
imp 4341 89
all 4342
imp 4343 89
* 1 4340
+ 4345 5
= 127 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4344 4351
imp 4352 89
+ 1125 1
= 4354 4340
imp 4355 89
all 4356
imp 4357 89
+ 4345 574
= 127 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
* 3515 127
s 4367
= 1693 4368
imp 4369 89
all 4370
imp 4371 89
* 1 4368
+ 4373 626
= 232 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4372 4379
imp 4380 89
= 7 4368
imp 4382 89
all 4383
imp 4384 89
+ 4373 5
= 232 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4385 4391
imp 4392 89
= 574 1
imp 4393 4394
imp 4381 4395
* 3834 232
s 4397
= 169 4398
imp 4399 89
all 4400
imp 4401 89
* 1 4398
+ 4403 17
= 489 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
= 7 4398
imp 4412 89
all 4413
imp 4414 89
+ 4403 5
= 489 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4415 4421
imp 4422 89
imp 4423 104
imp 4411 4424
all 4425
= 169 4059
imp 4427 89
all 4428
imp 4429 89
+ 4064 17
= 574 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
imp 4072 104
imp 4438 4439
all 4440
all 4441
= 626 441
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 439 4447
imp 4448 89
= 626 453
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 452 4454
imp 4455 89
imp 4456 104
imp 4449 4457
all 4458
all 4459
all 4460
spec 466 112 1373
spec 4461 17 4462
spec 4442 574 4463
spec 4426 489 4464
spec 4396 1 4465
* 1692 232
s 4467
= 4354 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 574
= 489 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4472 4479
imp 4480 89
= 1693 1692
imp 4482 89
all 4483
imp 4484 89
+ 3515 1
= 4486 3515
imp 4487 89
all 4488
imp 4489 89
* 3515 489
s 4491
= 7 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 5
= 574 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 4505 4393
imp 4490 4506
spec 4038 574 1373
spec 4507 489 4508
spec 92 1125 1373
mp 4485 4509 4510
mp 4481 4511 1373
mp 4366 4466 4512
= 169 847
imp 4514 89
all 4515
imp 4516 89
* 1 847
+ 4518 17
= 232 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4517 4524
imp 4525 89
subst 4526 5 574 1373 1373
mp 4353 4513 4527
subst 4338 489 1 4528 1373
subst 4321 574 5 4322 4529
mp 2198 1373 4530
intro 4531
mp 3976 4302 4532
intro 4533
dne 4534
intro 4535
intro 4536
gen 4537
gen 4538
mp 3460 1373 4539
mp 3729 4540 1373
intro 4541
mp 3732 3974 4542
intro 4543
mp 3735 3915 4544
intro 4545
mp 3913 3914 4546
intro 4547
intro 4548
mp 3758 1373 1373
intro 4550
intro 4551
mp 3760 1373 4552
intro 4553
dne 4554
mp 3758 4549 4555
intro 4556
mp 3729 1373 1373
intro 4558
intro 4559
mp 3760 1373 4560
intro 4561
dne 4562
mp 3729 4557 4563
intro 4564
mp 3761 4565 1373
mp 3872 1373 4566
intro 4567
gen 4568
mp 3763 1373 4569
intro 4570
dne 4571
mp 3833 1373 4572
intro 4573
gen 4574
mp 3766 3806 4575
intro 4576
dne 4577
intro 4578
mp 1005 1373 1373
intro 4580
intro 4581
mp 1083 1373 4582
intro 4583
dne 4584
mp 1005 4579 4585
intro 4586
mp 1081 1373 1373
intro 4588
intro 4589
mp 1083 1373 4590
intro 4591
dne 4592
mp 1081 4587 4593
intro 4594
mp 1084 1373 1373
intro 4596
intro 4597
mp 1086 1373 4598
intro 4599
dne 4600
mp 1084 4595 4601
intro 4602
mp 484 1373 1373
intro 4604
intro 4605
mp 1086 1373 4606
intro 4607
dne 4608
mp 484 4603 4609
intro 4610
mp 1087 4611 1373
mp 3741 1373 4612
intro 4613
gen 4614
mp 1089 1373 4615
intro 4616
dne 4617
mp 3453 1373 4618
intro 4619
gen 4620
mp 1092 1373 4621
intro 4622
dne 4623
intro 4624
gen 4625
gen 4626
gen 4627
mp 1124 3714 4628
intro 4629
* 253 574
s 4631
= 7 4632
imp 4633 89
all 4634
imp 4635 89
* 1 4632
+ 4637 5
= 626 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 4636 4643
imp 4644 89
imp 4645 89
all 4646
imp 1057 89
all 4648
imp 4649 89
= 1485 412
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 410 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
all 4660
spec 567 489 1373
spec 4661 232 4662
spec 4650 5 4663
= 169 4632
imp 4665 89
all 4666
imp 4667 89
+ 4637 17
= 626 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
* 230 626
s 4677
= 7 4678
imp 4679 89
all 4680
imp 4681 89
* 1 4678
+ 4683 5
= 1048 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4682 4689
imp 4690 89
= 169 810
imp 4692 89
all 4693
imp 4694 89
* 1 810
+ 4696 17
= 489 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4695 4702
imp 4703 89
= 7 810
imp 4705 89
all 4706
imp 4707 89
+ 4696 5
= 489 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
* 230 489
s 4717
= 169 4718
imp 4719 89
all 4720
imp 4721 89
* 1 4718
+ 4723 17
= 574 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4722 4729
imp 4730 89
= 7 4718
imp 4732 89
all 4733
imp 4734 89
+ 4723 5
= 574 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4735 4741
imp 4742 89
imp 4743 104
imp 4731 4744
* 233 574
s 4746
= 169 4747
imp 4748 89
all 4749
imp 4750 89
* 1 4747
+ 4752 17
= 626 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
= 7 4747
imp 4761 89
all 4762
imp 4763 89
+ 4752 5
= 626 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4764 4770
imp 4771 89
imp 4772 104
imp 4760 4773
all 4774
* 253 626
s 4776
= 169 4777
imp 4778 89
all 4779
imp 4780 89
* 1 4777
+ 4782 17
= 1048 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4781 4788
imp 4789 89
= 7 4777
imp 4791 89
all 4792
imp 4793 89
+ 4782 5
= 1048 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4794 4800
imp 4801 89
imp 4802 104
imp 4790 4803
all 4804
all 4805
= 1485 441
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 439 4811
imp 4812 89
= 1485 453
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 452 4818
imp 4819 89
imp 4820 104
imp 4813 4821
all 4822
all 4823
all 4824
spec 466 232 1373
spec 4825 127 4826
spec 4806 17 4827
spec 4775 1 4828
spec 4745 5 4829
= 254 127
imp 4831 89
all 4832
imp 4833 89
= 231 232
imp 4835 89
all 4836
imp 4837 89
imp 4691 4743
imp 4838 4839
imp 1009 4146
all 4841
spec 4842 17 1373
spec 4840 1 4843
mp 4834 4844 1373
mp 4645 4845 1373
mp 4716 4830 4846
mp 4704 4847 1373
subst 4691 1 5 4848 1373
mp 4676 1373 4849
intro 4850
gen 4851
mp 4647 4664 4852
intro 4853
dne 4854
intro 4855
intro 4856
intro 4857
gen 4858
gen 4859
gen 4860
gen 4861
gen 4862
gen 4863
gen 4864
mp 1078 4630 4865
intro 4866
imp 794 756
imp 220 4868
all 4869
+ 232 17
+ 4871 1
= 4872 5
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
imp 4879 89
imp 220 4880
imp 4881 89
imp 4882 89
all 4883
+ 489 112
+ 4885 1
= 4886 5
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 759 4891
imp 4892 89
imp 4893 89
imp 220 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
spec 769 113 1373
spec 4899 5 4900
imp 1057 419
imp 625 4902
all 4903
all 4904
imp 4905 89
imp 696 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 1024 977
imp 1009 4915
all 4916
all 4917
imp 4918 89
all 4919
= 8 232
imp 4921 89
all 4922
imp 4923 89
imp 4924 756
imp 220 4925
all 4926
+ 489 1
= 4928 5
imp 4929 89
all 4930
imp 4931 89
imp 1057 977
imp 625 4933
all 4934
all 4935
imp 4936 89
all 4937
imp 4938 89
imp 4932 4939
imp 4927 4940
imp 220 4941
+ 574 1
= 4943 5
imp 4944 89
all 4945
imp 4946 89
imp 4145 977
imp 914 4948
all 4949
all 4950
imp 4951 89
all 4952
imp 4953 89
imp 4947 4954
imp 759 4955
imp 220 4956
all 4957
= 1962 5
imp 4959 89
all 4960
imp 4961 89
= 1516 922
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 920 4967
imp 4968 89
imp 4969 977
imp 914 4970
all 4971
all 4972
imp 4973 89
all 4974
imp 4975 89
imp 4962 4976
imp 759 4977
imp 220 4978
all 4979
all 4980
spec 990 127 1373
spec 4981 112 4982
spec 4958 17 4983
spec 4942 1 4984
mp 220 4985 1373
mp 4870 4986 1373
= 2784 4871
imp 4988 89
all 4989
imp 4990 89
= 4928 4885
imp 4992 89
all 4993
imp 4994 89
imp 4890 4932
imp 4995 4996
= 4943 17
imp 4998 89
all 4999
imp 5000 89
imp 108 4947
imp 5001 5002
all 5003
spec 125 127 1373
spec 5004 3319 5005
spec 4997 1 5006
= 3319 3319
spec 4989 5 1373
refl 3319
law 5010
mp 5008 5009 5011
intro 5012
mp 4991 5007 5013
mp 4876 5014 1373
mp 2788 4987 5015
= 1278 2204
imp 5017 89
all 5018
imp 5019 89
+ 2209 232
= 17 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 4145 419
imp 2183 5029
all 5030
all 5031
imp 5032 89
imp 5028 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
* 233 112
s 5042
= 231 5043
imp 5044 89
all 5045
imp 5046 89
* 1 5043
+ 5048 127
= 5 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5047 5054
imp 5055 89
= 127 3747
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 3745 5061
imp 5062 89
= 112 3747
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 3745 5068
imp 5069 89
imp 5063 5070
imp 625 5071
all 5072
all 5073
imp 5074 89
imp 5056 5075
imp 5076 89
imp 5077 89
all 5078
imp 4924 842
imp 220 5080
all 5081
= 8 489
imp 5083 89
all 5084
imp 5085 89
imp 5086 900
imp 220 5087
all 5088
* 569 127
s 5090
= 169 5091
imp 5092 89
all 5093
imp 5094 89
* 1 5091
+ 5096 17
= 5 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5095 5102
imp 5103 89
= 232 922
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 920 5109
imp 5110 89
imp 5111 936
imp 2183 5112
all 5113
all 5114
imp 5115 89
imp 5104 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 752 5121
imp 5089 5122
imp 294 5123
imp 752 798
imp 220 5125
all 5126
= 5 4697
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 4695 5132
imp 5133 89
= 489 1017
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 1015 5139
imp 5140 89
= 112 1017
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 1015 5146
imp 5147 89
imp 5141 5148
imp 914 5149
all 5150
all 5151
imp 5152 89
imp 5134 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 794 5158
imp 5127 5159
imp 790 5160
all 5161
spec 952 1 1373
spec 951 5 5163
spec 5162 112 5164
spec 5124 17 5165
mp 718 5166 1373
mp 5082 5167 1373
= 4886 17
imp 5169 89
all 5170
imp 5171 89
= 113 4885
imp 5173 89
all 5174
imp 5175 89
+ 574 127
= 128 5177
imp 5178 89
all 5179
imp 5180 89
+ 5177 1
= 5182 5
imp 5183 89
all 5184
imp 5185 89
imp 5186 962
imp 5181 5187
= 2784 17
imp 5189 89
all 5190
imp 5191 89
imp 108 2788
imp 5192 5193
all 5194
spec 125 17 1373
spec 5195 4871 5196
spec 5188 5 5197
+ 17 232
= 5199 4871
spec 5174 232 1373
= 113 2501
spec 15 17 1373
spec 5202 232 5203
mp 5200 5201 5204
intro 5205
mp 5176 5198 5206
mp 5172 5207 1373
mp 117 5168 5208
* 1125 5
s 5210
= 1765 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 489
= 17 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
= 169 1048
imp 5225 89
all 5226
imp 5227 89
imp 4168 419
imp 5228 5229
all 5230
all 5231
imp 5232 89
imp 5224 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
spec 5239 1 1373
imp 1057 5070
imp 625 5243
all 5244
all 5245
imp 5246 89
imp 5056 5247
imp 5248 89
spec 5036 17 1373
mp 5056 1373 1373
= 254 626
imp 5252 89
all 5253
imp 5254 89
= 232 4065
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 4063 5260
imp 5261 89
= 127 4065
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 4063 5267
imp 5268 89
imp 5262 5269
imp 5255 5270
= 232 1017
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 1015 5276
imp 5277 89
imp 5141 5278
imp 5228 5279
all 5280
spec 5281 5 1373
spec 5271 1 5282
mp 625 5283 1373
* 253 1048
s 5285
= 7 5286
imp 5287 89
all 5288
imp 5289 89
* 1 5286
+ 5291 5
= 1485 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5290 5297
imp 5298 89
imp 5299 5262
imp 5255 5300
imp 4168 5141
imp 5228 5302
all 5303
spec 5304 5 1373
spec 5301 1 5305
mp 625 5306 1373
mp 1057 5307 1373
mp 5063 5284 5308
intro 5309
intro 5310
gen 5311
gen 5312
mp 5246 5251 5313
intro 5314
mp 5249 5250 5315
intro 5316
mp 5038 5242 5317
intro 5318
intro 5319
mp 5074 1373 1373
intro 5321
intro 5322
mp 5076 1373 5323
intro 5324
dne 5325
mp 5074 5320 5326
intro 5327
intro 5251
intro 5329
mp 5076 1373 5330
intro 5331
dne 5332
mp 5056 5328 5333
intro 5334
mp 5077 5335 1373
mp 5241 1373 5336
intro 5337
gen 5338
mp 5079 5209 5339
intro 5340
dne 5341
mp 5041 1373 5342
intro 5343
gen 5344
mp 4920 5016 5345
intro 5346
dne 5347
intro 5348
mp 4876 1373 1373
intro 5350
intro 5351
mp 4878 1373 5352
intro 5353
dne 5354
mp 4876 5349 5355
intro 5356
mp 4870 1373 1373
intro 5358
intro 5359
mp 4878 1373 5360
intro 5361
dne 5362
mp 4870 5357 5363
intro 5364
mp 4879 1373 1373
intro 5366
intro 5367
mp 4881 1373 5368
intro 5369
dne 5370
mp 4879 5365 5371
intro 5372
mp 220 1373 1373
intro 5374
intro 5375
mp 4881 1373 5376
intro 5377
dne 5378
mp 220 5373 5379
intro 5380
mp 4882 5381 1373
mp 4914 1373 5382
intro 5383
gen 5384
mp 4884 4901 5385
intro 5386
dne 5387
gen 5388
gen 5389
gen 5390
gen 5391
mp 1041 4867 5392
intro 5393
= 169 127
imp 5395 89
all 5396
imp 5397 89
imp 1024 5070
imp 5398 5399
all 5400
all 5401
imp 5402 89
all 5403
imp 5404 89
imp 752 5405
all 5406
= 25 17
imp 5408 89
all 5409
imp 5410 89
spec 5406 5 1373
spec 92 5 1373
mp 5411 5412 5413
intro 5414
= 169 230
imp 5416 89
all 5417
imp 5418 89
imp 5419 5399
all 5420
all 5421
imp 5422 89
all 5423
imp 5424 89
imp 317 5425
imp 5406 5426
all 5427
= 2 17
imp 5429 89
all 5430
imp 5431 89
imp 488 978
all 5433
all 5434
imp 5435 89
all 5436
imp 5437 89
imp 5432 5438
ind 5406
= 0 412
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 410 5445
imp 5446 89
imp 3754 5447
imp 488 5448
all 5449
all 5450
spec 5436 0 1373
= 169 17
imp 5453 89
all 5454
imp 5455 89
spec 181 5 1373
= 254 0
imp 5458 89
all 5459
imp 5460 89
imp 97 4044
imp 5461 5462
= 231 17
imp 5464 89
all 5465
imp 5466 89
= 231 5
imp 5468 89
all 5469
imp 5470 89
imp 108 5471
imp 5467 5472
all 5473
spec 125 6 1373
spec 5474 0 5475
spec 5463 5 5476
mp 488 5477 1373
spec 97 5 1373
mp 5432 5478 5479
mp 5456 5457 5480
intro 5481
dne 5482
intro 5483
intro 5484
gen 5485
gen 5486
mp 5451 5452 5487
intro 5488
intro 5489
mp 5439 5440 5490
mp 752 1373 1373
= 169 233
imp 5493 89
all 5494
imp 5495 89
imp 1057 936
imp 5496 5497
all 5498
all 5499
imp 5500 89
all 5501
imp 5502 89
imp 4072 89
all 5504
imp 1024 89
all 5506
imp 5507 89
= 1048 412
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 410 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
all 5518
spec 567 232 1373
spec 5519 127 5520
spec 5508 5 5521
imp 4145 5148
imp 573 5523
all 5524
all 5525
imp 5526 89
all 5527
imp 5528 89
* 230 232
s 5530
= 169 5531
imp 5532 89
all 5533
imp 5534 89
* 1 5531
+ 5536 17
= 5 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5535 5542
imp 5543 89
imp 5278 5148
imp 1009 5545
all 5546
all 5547
imp 5548 89
imp 5544 5549
imp 5550 89
imp 5551 89
all 5552
= 216 232
imp 5554 89
all 5555
imp 5556 89
= 59 489
imp 5558 89
all 5559
imp 5560 89
imp 4924 5561
imp 220 5562
all 5563
* 233 489
s 5565
= 169 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 17
= 5 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
= 489 1050
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 1047 5584
imp 5585 89
= 112 1050
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 1047 5591
imp 5592 89
imp 5586 5593
imp 625 5594
all 5595
all 5596
imp 5597 89
imp 5579 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 4924 5603
imp 5564 5604
imp 5557 5605
= 59 574
imp 5607 89
all 5608
imp 5609 89
imp 752 5610
imp 220 5611
all 5612
= 5 4669
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 4668 5618
imp 5619 89
= 574 4138
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 4136 5625
imp 5626 89
= 112 4138
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 4136 5632
imp 5633 89
imp 5627 5634
imp 914 5635
all 5636
all 5637
imp 5638 89
imp 5620 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5086 5644
imp 5613 5645
imp 1395 5646
all 5647
= 626 922
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 920 5653
imp 5654 89
imp 5655 936
imp 914 5656
all 5657
all 5658
imp 5659 89
imp 910 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 752 5665
imp 903 5666
imp 294 5667
all 5668
all 5669
spec 952 5 1373
spec 5670 112 5671
spec 5648 17 5672
spec 5606 1 5673
mp 790 5674 1373
= 8 574
imp 5676 89
all 5677
imp 5678 89
imp 5679 5561
imp 220 5680
spec 5681 1 1373
mp 220 5682 1373
= 128 489
imp 5684 89
all 5685
imp 5686 89
= 25 232
imp 5688 89
all 5689
imp 5690 89
imp 2788 108
imp 5691 5692
spec 125 1 1373
spec 124 112 5694
spec 5693 232 5695
mp 794 5696 1373
mp 5687 5697 1373
mp 5086 5683 5698
intro 5699
intro 5700
gen 5701
mp 801 5675 5702
= 4943 127
imp 5704 89
all 5705
imp 5706 89
imp 4962 108
imp 4285 5708
spec 124 489 5694
spec 5709 112 5710
* 230 574
s 5712
= 7 5713
imp 5714 89
all 5715
imp 5716 89
* 1 5713
+ 5718 5
= 626 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5717 5724
imp 5725 89
= 8 626
imp 5727 89
all 5728
imp 5729 89
imp 5726 5730
= 8 1048
imp 5732 89
all 5733
imp 5734 89
imp 1057 5735
all 5736
= 8 1485
imp 5738 89
all 5739
imp 5740 89
imp 4657 5741
all 5742
all 5743
spec 957 489 1373
spec 5744 232 5745
spec 5737 17 5746
spec 5731 1 5747
mp 4072 5748 1373
mp 5679 5711 5749
mp 5707 5750 1373
mp 794 5703 5751
imp 4168 5593
imp 1129 5753
all 5754
all 5755
imp 5756 89
all 5757
imp 5758 89
spec 5757 1 1373
= 5 232
imp 5761 89
= 254 574
imp 5763 89
all 5764
imp 5765 89
= 489 4795
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 4794 5771
imp 5772 89
= 127 4795
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 4794 5778
imp 5779 89
imp 5773 5780
imp 5766 5781
= 232 4138
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 4136 5787
imp 5788 89
imp 5627 5789
imp 2183 5790
all 5791
spec 5792 5 1373
spec 5782 1 5793
mp 1009 5794 1373
* 253 1485
s 5796
= 7 5797
imp 5798 89
all 5799
imp 5800 89
* 1 5797
+ 5802 5
= 1516 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5801 5808
imp 5809 89
imp 5810 5773
imp 5766 5811
imp 4192 5627
imp 2183 5813
all 5814
spec 5815 5 1373
spec 5812 1 5816
mp 1009 5817 1373
mp 4145 5818 1373
mp 5278 5795 5819
intro 5820
= 25 489
imp 5822 89
all 5823
imp 5824 89
spec 4287 232 4288
spec 4294 232 4295
mp 573 5827 1373
mp 5825 5826 5828
mp 5762 5829 1373
mp 1009 5821 5830
mp 5148 1373 5831
intro 5832
* 6 626
s 5834
= 169 5835
imp 5836 89
all 5837
imp 5838 89
* 1 5835
+ 5840 17
= 127 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5839 5846
imp 5847 89
subst 1295 5 232 1373 2304
* 569 1048
s 5850
= 7 5851
imp 5852 89
all 5853
imp 5854 89
* 1 5851
+ 5856 5
= 1485 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5855 5862
imp 5863 89
* 1125 626
s 5865
= 7 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 5
= 127 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
= 231 5851
imp 5880 89
all 5881
imp 5882 89
+ 5856 127
= 1485 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5883 5889
imp 5890 89
* 1125 1485
s 5892
= 1278 5893
imp 5894 89
all 5895
imp 5896 89
* 1 5893
+ 5898 232
= 1516 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5897 5904
imp 5905 89
= 7 5893
imp 5907 89
all 5908
imp 5909 89
+ 5898 5
= 1516 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5910 5916
imp 5917 89
imp 5918 1308
imp 5906 5919
* 1692 1516
s 5921
= 169 5922
imp 5923 89
all 5924
imp 5925 89
* 1 5922
+ 5927 17
= 1766 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5926 5933
imp 5934 89
= 7 5922
imp 5936 89
all 5937
imp 5938 89
+ 5927 5
= 1766 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5939 5945
imp 5946 89
imp 5947 104
imp 5935 5948
all 5949
* 253 1766
s 5951
= 169 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 17
= 1667 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
= 7 5952
imp 5966 89
all 5967
imp 5968 89
+ 5957 5
= 1667 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5969 5975
imp 5976 89
imp 5977 104
imp 5965 5978
all 5979
all 5980
= 1757 441
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 439 5986
imp 5987 89
= 1757 453
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 452 5993
imp 5994 89
imp 5995 104
imp 5988 5996
all 5997
all 5998
all 5999
spec 466 1048 1373
spec 6000 626 6001
spec 5981 232 6002
spec 5950 112 6003
spec 5920 1 6004
mp 5891 6005 1373
mp 5864 6006 1373
subst 5879 112 1 6007 1373
intro 6008
* 6 1485
s 6010
= 169 6011
imp 6012 89
all 6013
imp 6014 89
* 1 6011
+ 6016 17
= 1516 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
subst 1564 232 5 5849 1949
subst 6024 5 232 6025 1373
mp 5864 6009 6026
subst 5848 232 5 5849 6027
mp 5148 1373 6028
intro 6029
mp 5762 5833 6030
intro 6031
dne 6032
intro 6033
intro 6034
gen 6035
gen 6036
mp 5526 5760 6037
intro 6038
intro 6039
mp 5548 1373 1373
intro 6041
intro 6042
mp 5550 1373 6043
intro 6044
dne 6045
mp 5548 6040 6046
intro 6047
mp 5544 1373 1373
intro 6049
intro 6050
mp 5550 1373 6051
intro 6052
dne 6053
mp 5544 6048 6054
intro 6055
mp 5551 6056 1373
mp 5759 1373 6057
intro 6058
gen 6059
mp 5553 5752 6060
intro 6061
dne 6062
mp 5529 1373 6063
intro 6064
gen 6065
mp 5505 5522 6066
intro 6067
dne 6068
mp 5503 1373 6069
intro 6070
gen 6071
mp 5404 5492 6072
intro 6073
dne 6074
intro 6075
= 25 168
imp 6077 89
all 6078
imp 6079 89
imp 186 108
imp 6080 6081
spec 124 193 5694
spec 6082 17 6083
spec 102 1 1373
mp 102 6084 6085
mp 317 6086 1373
mp 752 6076 6087
intro 6088
intro 6089
gen 6090
mp 5428 5491 6091
mp 5407 5415 6092
intro 6093
intro 6094
intro 6095
gen 6096
gen 6097
gen 6098
gen 6099
mp 991 5394 6100
intro 6101
mp 416 1373 1373
intro 6103
intro 6104
mp 418 1373 6105
intro 6106
dne 6107
+ 5 411
= 6109 127
spec 5689 411 1373
* 5 435
+ 17 6112
= 6113 1
= 1 232
refl 127
law 6116
subst 6115 127 412 1373 6117
= 25 42
spec 15 5 1373
spec 6119 411 6120
subst 6114 412 127 6118 6121
mp 6110 6111 6122
intro 6123
mp 5691 1373 6124
intro 6125
gen 6126
mp 415 6108 6127
intro 6128
dne 6129
intro 6130
gen 6131
gen 6132
gen 6133
gen 6134
mp 958 6102 6135
intro 6136
* 6 232
s 6138
* 6139 1
* 5531 17
s 6141
= 6140 6142
imp 6143 89
all 6144
imp 6145 89
imp 341 6146
all 6147
imp 6148 89
all 6149
imp 204 798
imp 220 6151
all 6152
* 6 489
s 6154
* 6155 1
* 4059 17
s 6157
= 6156 6158
imp 6159 89
all 6160
imp 6161 89
imp 317 6162
all 6163
imp 6164 89
all 6165
imp 6166 89
imp 6153 6167
imp 790 6168
spec 862 17 1373
spec 6169 5 6170
mp 294 6171 1373
mp 903 6172 1373
= 254 5531
imp 6174 89
all 6175
imp 6176 89
+ 5536 112
= 5 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6177 6183
imp 6184 89
imp 1024 5148
imp 1009 6186
all 6187
all 6188
imp 6189 89
imp 6185 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
* 435 5
s 6196
* 434 232
+ 6198 17
* 6197 6199
+ 232 6200
= 6201 441
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 439 6206
imp 6207 89
* 5566 112
s 6209
* 5565 574
+ 6211 127
* 6210 6212
+ 574 6213
= 6214 922
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 920 6219
imp 6220 89
imp 929 6221
imp 914 6222
all 6223
all 6224
imp 6225 89
imp 6208 6226
imp 6227 89
s 420
* 405 127
+ 6230 5
* 6229 6231
+ 127 6232
spec 6193 6233 1373
= 25 434
imp 6235 89
all 6236
imp 6237 89
imp 121 4293
spec 175 5 1373
spec 6239 405 6240
= 128 434
imp 6242 89
all 6243
imp 6244 89
= 25 127
imp 6246 89
all 6247
imp 6248 89
= 113 232
imp 6250 89
all 6251
imp 6252 89
imp 2788 121
imp 6253 6254
= 128 17
imp 6256 89
all 6257
imp 6258 89
imp 108 962
imp 6259 6260
all 6261
spec 125 5 1373
spec 6262 112 6263
spec 6255 405 6264
mp 6249 6265 1373
+ 3938 1
= 6267 434
imp 6268 89
all 6269
imp 6270 89
= 128 3938
imp 6272 89
all 6273
imp 6274 89
* 51 232
= 2784 6276
imp 6277 89
all 6278
imp 6279 89
+ 6276 1
= 6281 5
imp 6282 89
all 6283
imp 6284 89
imp 6285 2788
imp 6280 6286
= 4928 17
imp 6288 89
all 6289
imp 6290 89
imp 108 4932
imp 6291 6292
all 6293
spec 125 112 1373
spec 6294 1578 6295
spec 6287 405 6296
= 112 1578
imp 1308 2788
spec 110 112 1373
spec 6299 1578 6300
= 1 3938
spec 56 112 1373
refl 1578
law 6304
subst 6302 1578 112 6303 6305
mp 6298 6301 6306
mp 6275 6297 6307
= 128 127
imp 6309 89
all 6310
imp 6311 89
= 216 253
imp 6313 89
all 6314
imp 6315 89
= 216 230
imp 6317 89
all 6318
imp 6319 89
= 6281 238
imp 6321 89
all 6322
imp 6323 89
imp 2788 6324
imp 6320 6325
= 216 233
imp 6327 89
all 6328
imp 6329 89
+ 1576 1
= 6331 646
imp 6332 89
all 6333
imp 6334 89
imp 108 6335
imp 6330 6336
all 6337
= 6331 148
imp 6339 89
all 6340
imp 6341 89
imp 108 6342
imp 294 6343
all 6344
all 6345
spec 157 51 1373
spec 6346 168 6347
spec 6338 112 6348
spec 6326 112 6349
spec 544 17 1373
mp 6316 6350 6351
spec 92 112 1373
mp 6312 6352 6353
mp 6271 6308 6354
mp 6245 6266 6355
mp 6238 6241 6356
mp 439 1373 6357
* 1 6231
+ 6359 127
* 6360 406
+ 6361 5
= 6233 6362
spec 6203 6360 1373
s 877
* 6365 6199
+ 232 6366
* 1 6199
+ 6368 232
* 6369 435
+ 6370 17
= 6367 6371
* 5531 1
s 6373
* 5530 489
+ 6375 5
* 6374 6376
+ 489 6377
* 1 6376
+ 6379 489
* 6380 5531
+ 6381 5
= 6378 6382
all 6383
* 5566 1
s 6385
* 5565 17
+ 6387 5
* 6386 6388
+ 17 6389
* 1 6388
+ 6391 17
* 6392 5566
+ 6393 5
= 6390 6394
all 6395
all 6396
spec 875 405 1373
spec 6397 127 6398
spec 6384 5 6399
spec 6372 1 6400
mp 6363 6364 6401
intro 6402
mp 6205 6358 6403
intro 6404
mp 6208 1373 6405
* 916 1
= 6407 6213
imp 6408 89
all 6409
imp 6410 89
* 4632 1
= 6412 5
imp 6413 89
all 6414
imp 6415 89
+ 626 5
= 6417 4669
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 4668 6422
imp 6423 89
imp 6416 6424
imp 4676 6425
+ 6375 112
* 6142 6427
= 169 4678
imp 6429 89
all 6430
imp 6431 89
+ 4683 17
= 1048 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
* 4678 1
= 6441 5
imp 6442 89
all 6443
imp 6444 89
+ 1048 5
= 6446 6433
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6432 6451
imp 6452 89
imp 6445 6453
imp 6440 6454
all 6455
= 169 5286
imp 6457 89
all 6458
imp 6459 89
+ 5291 17
= 1485 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6460 6466
imp 6467 89
* 5286 1
= 6469 5
imp 6470 89
all 6471
imp 6472 89
+ 1485 5
= 6474 6461
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6460 6479
imp 6480 89
imp 6473 6481
imp 6468 6482
all 6483
all 6484
= 1516 441
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 439 6490
imp 6491 89
+ 1516 5
= 6493 441
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 439 6498
imp 6499 89
imp 881 6500
imp 6492 6501
all 6502
all 6503
all 6504
spec 895 489 1373
spec 6505 232 6506
spec 6485 5 6507
spec 6456 1 6508
spec 6426 6428 6509
mp 929 6510 1373
= 6407 6210
imp 6512 89
all 6513
imp 6514 89
* 569 574
s 6516
* 6517 127
s 6518
= 6412 6519
imp 6520 89
all 6521
imp 6522 89
* 6519 5
= 6412 6524
imp 6525 89
all 6526
imp 6527 89
imp 6523 6528
= 6441 17
imp 6530 89
all 6531
imp 6532 89
= 6441 69
imp 6534 89
all 6535
imp 6536 89
imp 6533 6537
all 6538
spec 737 6139 1373
spec 6539 6142 6540
spec 6529 6427 6541
= 7 489
imp 6543 89
all 6544
imp 6545 89
* 6 574
s 6547
* 6548 1
= 6549 6519
imp 6550 89
all 6551
imp 6552 89
imp 6546 6553
spec 6554 5 1373
mp 914 6555 1373
mp 6515 6542 6556
mp 6411 6511 6557
intro 6558
intro 6559
gen 6560
gen 6561
mp 6225 6406 6562
intro 6563
mp 6228 6234 6564
intro 6565
mp 6195 1373 6566
intro 6567
gen 6568
mp 6150 6173 6569
intro 6570
dne 6571
intro 6572
intro 6573
intro 6574
gen 6575
gen 6576
gen 6577
gen 6578
mp 953 6137 6579
intro 6580
mp 439 1373 1373
intro 6582
intro 6583
mp 447 1373 6584
intro 6585
dne 6586
mp 439 1373 6587
mp 445 1373 1373
intro 6589
intro 6590
mp 447 1373 6591
intro 6592
dne 6593
+ 489 17
= 6595 6178
imp 6596 89
all 6597
imp 6598 89
= 6373 17
imp 6600 89
all 6601
+ 574 112
+ 5571 127
= 6603 6604
imp 6605 89
all 6606
imp 6607 89
* 8 5531
+ 6609 112
= 6595 6610
spec 6606 8 1373
* 18 5566
+ 6613 127
= 2501 6614
* 5 5531
+ 6616 112
= 1 574
refl 489
law 6619
subst 6618 489 6617 1373 6620
* 17 5566
+ 6622 127
+ 6623 1
= 6624 6614
* 5566 5
= 1 6626
refl 6373
law 6628
subst 6627 6373 17 1373 6629
subst 312 17 6373 6630 3407
+ 6623 6626
= 6632 1
* 127 232
* 1 6634
* 5 6634
* 5 232
+ 6637 112
+ 6636 6638
+ 5 6639
+ 2283 6640
+ 6635 6641
+ 1 6642
= 1 6614
= 6614 1
+ 6636 6637
+ 5 6646
+ 2283 6647
+ 6635 6648
+ 1 6649
+ 6650 112
* 232 489
* 5 6652
* 17 6652
* 17 489
+ 6654 6655
+ 17 6656
+ 490 6657
+ 6653 6658
+ 5 6659
+ 6660 127
= 6661 1
+ 6649 112
+ 1 6663
+ 6659 127
+ 5 6665
= 6666 8
= 6665 1
+ 6648 112
+ 6635 6669
+ 6658 127
+ 6653 6671
+ 6653 1
= 6672 6673
= 6671 1
+ 6647 112
+ 2283 6676
+ 6657 127
+ 490 6678
+ 490 1
= 6679 6680
= 6678 1
+ 6646 112
+ 5 6683
+ 6656 127
+ 17 6685
= 6686 25
+ 6656 1
+ 6655 1
+ 6654 6689
= 6688 6690
* 489 574
* 112 6692
+ 6693 5
+ 6694 1
+ 6693 8
= 6695 6696
all 6697
spec 23 6636 1373
spec 6698 6637 6699
spec 6691 112 6700
refl 6684
law 6702
subst 6687 6683 6639 6701 6703
+ 6657 1
+ 17 6688
= 6705 6706
+ 112 8
= 159 6708
all 6709
spec 23 5 1373
spec 6710 6646 6711
spec 6707 112 6712
subst 6682 6684 6640 6704 6713
refl 6677
law 6715
subst 6681 6676 6640 6714 6716
+ 6658 1
+ 490 6705
= 6718 6719
* 17 574
+ 6721 5
+ 6722 1
+ 6721 8
= 6723 6724
all 6725
spec 23 2283 1373
spec 6726 6647 6727
spec 6720 112 6728
subst 6675 6677 6641 6717 6729
refl 6670
law 6731
subst 6674 6669 6641 6730 6732
+ 6659 1
+ 6653 6718
= 6734 6735
* 17 6692
+ 6737 5
+ 6738 1
+ 6737 8
= 6739 6740
all 6741
spec 23 6635 1373
spec 6742 6648 6743
spec 6736 112 6744
subst 6668 6670 6642 6733 6745
refl 6664
law 6747
subst 6667 6663 6642 6746 6748
+ 6660 1
+ 5 6734
= 6750 6751
spec 22 6649 2533
spec 6752 112 6753
subst 6662 6664 6643 6749 6754
= 6614 2543
= 6613 1
+ 6634 232
+ 51 6758
* 13 6759
+ 5 17
+ 6652 489
+ 51 6762
* 6761 6763
= 6764 1
+ 6635 2283
+ 1 6766
+ 6767 6647
+ 6653 490
+ 5 6769
+ 6770 6657
= 6771 1
+ 6766 6647
+ 1 6773
+ 6769 6657
+ 5 6775
= 6776 8
+ 6769 1
+ 6653 6680
= 6778 6779
spec 6742 2283 6743
spec 6780 6647 6781
refl 6774
law 6783
subst 6777 6773 6649 6782 6784
+ 6770 1
+ 5 6778
= 6786 6787
spec 22 6766 2533
spec 6788 6647 6789
subst 6772 6774 6650 6785 6790
* 1 6759
* 5 6759
+ 6792 6793
* 5 6763
* 17 6763
+ 6795 6796
= 6797 1
+ 6767 6793
+ 6770 6796
= 6800 6786
= 6796 1
* 5 51
* 5 6758
+ 6803 6804
* 17 6762
+ 1631 6806
= 6807 1
+ 5 6804
+ 17 6806
= 6810 25
+ 6652 1
* 17 6812
+ 6654 70
= 6813 6814
* 112 8
+ 148 299
= 6816 6817
all 6818
spec 74 5 1373
spec 6819 6634 6820
spec 6815 232 6821
refl 6809
law 6823
subst 6811 6804 6646 6822 6824
+ 1 6806
= 6807 6826
spec 53 5 1373
refl 6805
law 6829
subst 6827 6803 5 6828 6830
subst 6808 6809 6647 6825 6831
* 17 216
+ 1631 70
= 6833 6834
spec 6819 51 6820
spec 6835 6758 6836
subst 6802 6805 6647 6832 6837
refl 6799
law 6839
subst 6801 6793 6647 6838 6840
+ 1 6796
= 6797 6842
= 6795 1
* 1 6758
+ 52 6845
* 5 6762
+ 6803 6847
= 6848 1
+ 1 6845
+ 5 6847
= 6851 8
* 5 6812
+ 6653 59
= 6853 6854
spec 74 1 1373
spec 73 6634 6856
spec 6855 232 6857
refl 6850
law 6859
subst 6852 6845 6766 6858 6860
+ 1 6847
= 6848 6862
spec 53 1 1373
refl 6846
law 6865
subst 6863 52 1 6864 6866
subst 6849 6850 6767 6861 6867
* 5 216
+ 6803 59
= 6869 6870
spec 73 51 6856
spec 6871 6758 6872
subst 6844 6846 6767 6868 6873
refl 6794
law 6875
subst 6843 6792 6767 6874 6876
subst 6798 6799 6768 6841 6877
* 6761 1
+ 59 70
= 6879 6880
spec 80 1 1373
spec 79 5 6882
spec 6881 6759 6883
subst 6765 6794 6768 6878 6884
subst 6765 6768 6650 6791 6885
* 13 5531
* 6761 5566
= 6888 6879
= 5566 1
+ 6758 51
+ 6762 51
= 6892 1
+ 51 232
+ 6634 6894
+ 6652 216
+ 51 6812
= 6896 6897
+ 6692 8
+ 6692 1
+ 5 6900
= 6899 6901
all 6902
spec 34 6634 1373
spec 6903 51 6904
spec 6898 232 6905
+ 232 51
+ 6634 6907
+ 489 51
+ 6652 6909
= 6910 6812
+ 1 489
= 4928 6912
spec 15 232 1373
spec 6913 51 6914
refl 6908
law 6916
subst 6911 6907 6894 6915 6917
+ 6762 1
+ 6652 4928
= 6919 6920
+ 6692 5
+ 6922 1
= 6923 6899
all 6924
spec 23 6634 1373
spec 6925 232 6926
spec 6921 51 6927
subst 6893 6908 6895 6918 6928
subst 6893 6895 6759 6906 6929
s 6758
= 1 6892
+ 6758 0
s 6933
+ 6762 0
s 6935
= 6936 193
add0 6758
law 6938
refl 6934
law 6940
subst 6937 6933 6758 6939 6941
addS 6758 0
law 6943
subst 6893 6934 6931 6942 6944
refl 6891
law 6946
subst 6932 6891 6931 6945 6947
= 5566 193
= 5565 1
* 2510 232
* 6894 489
= 6952 1
+ 232 6634
spec 6913 6634 6914
+ 6276 6634
* 51 489
+ 6957 6652
+ 1 6652
= 6958 6959
spec 56 232 1373
refl 6956
law 6962
subst 6960 6276 232 6961 6963
* 6894 1
* 232 1
+ 55 6966
= 6965 6967
spec 1601 127 1602
spec 6968 232 6969
subst 6953 6956 6954 6964 6970
subst 6953 6954 6758 6955 6971
* 1 489
= 5565 6973
= 233 1
+ 1 232
= 2784 6976
spec 15 127 1373
spec 6977 51 6978
= 1 6907
= 6907 1
+ 232 0
s 6982
= 6983 193
add0 127
law 6985
refl 2553
law 6987
subst 6984 2552 127 6986 6988
addS 127 0
law 6990
subst 6981 2553 230 6989 6991
refl 2547
law 6993
subst 6980 2547 230 6992 6994
subst 6975 2547 2510 6979 6995
refl 5530
law 6997
subst 6974 230 2510 6996 6998
subst 6950 6951 6758 6972 6999
refl 5531
law 7001
subst 6949 5530 6758 7000 7002
subst 6890 6931 6891 6948 7003
subst 6890 6891 6759 6930 7004
refl 6887
law 7006
subst 6889 5531 6759 7005 7007
= 6613 5571
spec 6119 1 6120
refl 6609
law 7011
subst 7009 8 13 7010 7012
subst 6757 6887 6760 7008 7013
subst 6757 6760 6650 6886 7014
refl 6610
law 7016
subst 6756 6609 6650 7015 7017
subst 6645 6651 6643 6755 7018
subst 6644 6610 6643 7019 7017
+ 6640 6767
+ 6655 127
+ 6654 7022
+ 17 7023
+ 7024 6770
= 7025 1
+ 2283 6639
+ 6635 7027
+ 1 7028
+ 5 7029
+ 490 7023
+ 6653 7031
+ 5 7032
+ 17 7033
= 7034 1
+ 5 7028
+ 1 7036
+ 17 7032
+ 5 7038
= 7039 8
= 7038 1
+ 5 7027
+ 6635 7042
+ 17 7031
+ 6653 7044
= 7045 6673
+ 17 6680
+ 490 25
= 7047 7048
+ 5 113
= 6708 7050
all 7051
spec 34 5 1373
spec 7052 2283 7053
spec 7049 6639 7054
refl 7043
law 7056
subst 7046 7042 6641 7055 7057
+ 17 6673
+ 6653 25
= 7059 7060
spec 7052 6635 7053
spec 7061 7027 7062
subst 7041 7043 6642 7058 7063
refl 7037
law 7065
subst 7040 7036 6642 7064 7066
spec 7052 1 7053
spec 32 7028 7068
subst 7035 7037 6643 7067 7069
+ 6639 6767
+ 5 7071
+ 7023 6770
+ 17 7073
= 7074 25
= 7073 1
+ 2283 6638
+ 6635 7077
+ 1 7078
+ 6636 7079
+ 490 7022
+ 6653 7081
+ 5 7082
+ 6654 7083
= 7084 1
+ 6636 7078
+ 1 7086
+ 6654 7082
+ 5 7088
= 7089 8
= 7088 1
+ 6636 7077
+ 6635 7092
+ 6654 7081
+ 6653 7094
= 7095 6673
+ 6654 6680
+ 6654 1
+ 490 7098
= 7097 7099
+ 6693 1
+ 5 7101
= 6696 7102
all 7103
spec 34 6636 1373
spec 7104 2283 7105
spec 7100 6638 7106
refl 7093
law 7108
subst 7096 7092 7027 7107 7109
+ 6654 6673
+ 6653 7098
= 7111 7112
spec 7104 6635 7105
spec 7113 7077 7114
subst 7091 7093 7028 7110 7115
refl 7087
law 7117
subst 7090 7086 7028 7116 7118
+ 6654 8
+ 5 7098
= 7120 7121
spec 7104 1 7105
spec 7122 7078 7123
subst 7085 7087 7029 7119 7124
+ 6638 6767
+ 6636 7126
+ 7022 6770
+ 6654 7128
= 7129 7098
= 7128 1
+ 2283 112
+ 6635 7132
+ 1 7133
+ 6637 7134
+ 490 127
+ 6653 7136
+ 5 7137
+ 6655 7138
= 7139 1
+ 6637 7133
+ 1 7141
+ 6655 7137
+ 5 7143
= 7144 8
= 7143 1
+ 6637 7132
+ 6635 7147
+ 6655 7136
+ 6653 7149
= 7150 6673
+ 6655 6680
+ 490 6689
= 7152 7153
+ 3628 8
+ 3628 1
+ 5 7156
= 7155 7157
all 7158
spec 34 6637 1373
spec 7159 2283 7160
spec 7154 112 7161
refl 7148
law 7163
subst 7151 7147 7077 7162 7164
+ 6655 6673
+ 6653 6689
= 7166 7167
spec 7159 6635 7160
spec 7168 7132 7169
subst 7146 7148 7078 7165 7170
refl 7142
law 7172
subst 7145 7141 7078 7171 7173
+ 6655 8
+ 5 6689
= 7175 7176
spec 7159 1 7160
spec 7177 7133 7178
subst 7140 7142 7079 7174 7179
+ 112 6767
+ 6637 7181
+ 127 6770
+ 6655 7183
= 7184 6689
= 7183 1
+ 112 6766
+ 1 7187
+ 127 6769
+ 5 7189
= 7190 8
= 7189 1
+ 112 2283
+ 6635 7193
+ 127 490
+ 6653 7195
= 7196 6673
spec 2544 2283 2545
refl 7194
law 7199
subst 7197 7193 7132 7198 7200
+ 127 6673
+ 6653 128
= 7202 7203
+ 232 8
+ 5 2784
= 7205 7206
all 7207
spec 34 112 1373
spec 7208 6635 7209
spec 7204 2283 7210
subst 7192 7194 7133 7201 7211
refl 7188
law 7213
subst 7191 7187 7133 7212 7214
+ 127 8
= 7216 2621
spec 7208 1 7209
spec 7217 6766 7218
subst 7186 7188 7134 7215 7219
refl 7182
law 7221
subst 7185 7181 7134 7220 7222
+ 7022 1
+ 6655 128
= 7224 7225
+ 3628 5
+ 7227 1
= 7228 7155
all 7229
spec 23 6637 1373
spec 7230 112 7231
spec 7226 6767 7232
subst 7131 7182 7135 7223 7233
subst 7131 7135 7079 7180 7234
refl 7127
law 7236
subst 7130 7126 7079 7235 7237
+ 7023 1
+ 6654 7224
= 7239 7240
spec 6698 6638 6699
spec 7241 6767 7242
subst 7076 7127 7080 7238 7243
subst 7076 7080 7029 7125 7244
refl 7072
law 7246
subst 7075 7071 7029 7245 7247
+ 7024 1
+ 17 7239
= 7249 7250
spec 6710 6639 6711
spec 7251 6767 7252
subst 7026 7072 7030 7248 7253
subst 7026 7030 6643 7070 7254
+ 6640 6373
+ 7024 6626
= 7257 7249
= 6626 1
* 6759 1
* 6763 5
= 7261 1
* 6758 1
+ 55 7263
* 6762 5
+ 470 7265
= 7266 1
+ 1 7263
+ 5 7265
= 7269 8
= 7265 1
* 6634 1
+ 7272 6966
* 6652 5
* 489 5
+ 7274 7275
= 7276 1
+ 6635 6966
+ 6653 7275
= 7279 6673
* 489 1
= 7281 6973
spec 66 232 1373
spec 7282 1 7283
refl 7278
law 7285
subst 7280 6966 2283 7284 7286
+ 1 7275
= 7276 7288
= 7274 1
* 127 2283
* 232 490
= 7292 1
* 2230 232
* 6637 1
* 5 6966
= 7295 7296
spec 86 1 1373
spec 85 127 7298
spec 7297 232 7299
* 1653 232
* 232 5
* 7302 489
= 7303 6973
= 6966 2283
spec 66 127 1373
spec 7305 1 7306
refl 7301
law 7308
subst 7304 1653 2230 7307 7309
= 1 7303
* 7302 1
* 232 59
= 7312 7313
* 7275 1
* 489 59
= 7315 7316
all 7317
spec 86 127 1373
spec 7318 1 7319
spec 7314 232 7320
subst 7311 7301 7291 7321 7309
subst 7293 7301 7294 7310 7322
subst 7293 7294 6635 7300 7323
* 127 6966
* 232 7275
= 7326 6966
refl 7325
law 7328
subst 7327 6966 2283 7284 7329
* 6652 1
* 232 7281
= 7331 7332
spec 7318 232 7319
spec 7333 1 7334
subst 7290 7325 7291 7330 7335
subst 7290 7291 6635 7324 7336
refl 7273
law 7338
subst 7289 7272 6635 7337 7339
subst 7277 7278 6766 7287 7340
* 6762 1
+ 7331 7281
= 7342 7343
* 6922 1
* 6692 1
+ 7346 59
= 7345 7347
all 7348
spec 80 6634 1373
spec 7349 232 7350
spec 7344 1 7351
subst 7271 7273 6766 7341 7352
refl 7268
law 7354
subst 7270 7263 6766 7353 7355
+ 1 7265
= 7266 7357
refl 7264
law 7359
subst 7358 55 1 2580 7360
subst 7267 7268 6767 7356 7361
* 6763 1
+ 55 7342
= 7363 7364
spec 1601 6758 1602
spec 7365 1 7366
subst 7262 7264 6767 7362 7367
= 6626 64
subst 7369 5531 6759 7005 6629
subst 7259 7260 6767 7368 7370
refl 7256
law 7372
subst 7258 6373 6767 7371 7373
+ 1 6626
= 6632 7375
= 6623 1
= 6623 2543
= 6622 1
= 6622 70
refl 6616
law 7381
subst 7380 5531 6759 7005 7382
subst 7379 6793 6647 6838 7383
refl 6617
law 7385
subst 7378 6616 6647 7384 7386
subst 7377 6676 6640 6714 7387
+ 6617 6373
refl 7389
law 7390
subst 7376 6617 6640 7388 7391
subst 6633 7256 7021 7374 7392
subst 6633 7021 6643 7255 7393
subst 6633 6643 6610 7020 7394
subst 6625 6373 17 6631 7395
subst 6615 6617 489 6621 7396
mp 6611 6612 7397
intro 7398
mp 6608 1373 7399
intro 7400
gen 7401
mp 6602 1373 7402
intro 7403
dne 7404
mp 6599 1373 7405
intro 7406
gen 7407
mp 444 6594 7408
intro 7409
dne 7410
mp 886 6588 7411
intro 7412
intro 7413
intro 7414
gen 7415
gen 7416
gen 7417
gen 7418
gen 7419
mp 896 6581 7420
intro 7421
* 992 260
+ 112 7423
= 7424 1
* 1 1161
* 1 3091
* 112 112
* 17 7428
* 1 7429
+ 17 3091
+ 5 7431
+ 7430 7432
+ 7427 7433
+ 7426 7434
+ 64 7435
* 5 260
+ 7437 112
* 7438 230
+ 7439 17
= 1 7440
= 7440 1
+ 7430 7431
+ 7427 7443
+ 7426 7444
+ 64 7445
+ 7446 5
* 5 3780
* 5 3112
* 127 127
* 112 7450
* 5 7451
+ 112 3112
+ 7452 7453
+ 7449 7454
+ 7448 7455
+ 3080 7456
+ 7457 17
= 7458 1
+ 7445 5
+ 64 7460
+ 7456 17
+ 3080 7462
= 7463 3218
= 7462 1
+ 7444 5
+ 7426 7466
+ 7455 17
+ 7448 7468
+ 7448 1
= 7469 7470
= 7468 1
+ 7443 5
+ 7427 7473
+ 7454 17
+ 7449 7475
+ 7449 1
= 7476 7477
= 7475 1
+ 7431 5
+ 7430 7480
+ 7453 17
+ 7452 7482
+ 7452 1
= 7483 7484
= 7482 1
+ 17 3143
+ 112 25
+ 17 113
= 7488 7489
all 7217
spec 34 17 1373
spec 7491 5 7492
spec 7490 3091 7493
+ 3091 5
+ 17 7495
+ 3112 17
+ 112 7497
= 7498 113
+ 1 3112
= 3157 7500
spec 15 3091 1373
spec 7501 5 7502
refl 7496
law 7504
subst 7499 7495 3143 7503 7505
+ 7453 1
+ 112 3157
= 7507 7508
+ 3319 1
= 7510 7216
all 7511
spec 23 17 1373
spec 7512 3091 7513
spec 7509 5 7514
subst 7486 7496 7487 7506 7515
subst 7486 7487 7432 7494 7516
refl 7481
law 7518
subst 7485 7480 7432 7517 7519
+ 7454 1
+ 7452 7507
= 7521 7522
* 232 232
* 127 7524
* 17 7525
+ 7526 5
+ 7527 1
+ 7526 8
= 7528 7529
all 7530
spec 23 7430 1373
spec 7531 7431 7532
spec 7523 5 7533
subst 7479 7481 7433 7520 7534
refl 7474
law 7536
subst 7478 7473 7433 7535 7537
+ 7455 1
+ 7449 7521
= 7539 7540
* 17 6634
+ 7542 5
+ 7543 1
+ 7542 8
= 7544 7545
all 7546
spec 23 7427 1373
spec 7547 7443 7548
spec 7541 5 7549
subst 7472 7474 7434 7538 7550
refl 7467
law 7552
subst 7471 7466 7434 7551 7553
+ 7456 1
+ 7448 7539
= 7555 7556
* 17 1094
+ 7558 5
+ 7559 1
+ 7558 8
= 7560 7561
all 7562
spec 23 7426 1373
spec 7563 7444 7564
spec 7557 5 7565
subst 7465 7467 7435 7554 7566
refl 7461
law 7568
subst 7464 7460 7435 7567 7569
+ 7457 1
+ 3080 7555
= 7571 7572
+ 7495 1
= 7574 3154
all 7575
spec 23 64 1373
spec 7576 7445 7577
spec 7573 5 7578
subst 7459 7461 7436 7570 7579
= 7440 42
= 7439 1
+ 7427 17
+ 64 7583
* 7584 2507
+ 7449 112
+ 3080 7586
* 7587 2510
= 7588 1
+ 64 7426
+ 7590 7444
+ 3080 7448
+ 7592 1
+ 3080 7470
= 7593 7594
spec 7576 7426 7577
spec 7595 7444 7596
* 64 2507
* 7583 2507
+ 7598 7599
* 3080 2510
* 7586 2510
+ 7601 7602
= 7603 1
+ 7590 7599
+ 7592 7602
= 7606 7593
= 7602 1
+ 7427 7430
+ 7609 7431
+ 7449 7452
+ 7611 1
+ 7449 7484
= 7612 7613
spec 7547 7430 7548
spec 7614 7431 7615
* 7427 2507
* 17 2507
+ 7617 7618
* 7449 2510
* 112 2510
+ 7620 7621
= 7622 1
+ 7609 7618
+ 7611 7621
= 7625 7612
= 7621 1
+ 1631 3091
+ 1633 3112
= 7629 7500
refl 7628
law 7631
subst 7630 1631 17 1639 7632
spec 1651 112 1658
subst 7627 7628 7431 7633 7634
refl 7624
law 7636
subst 7626 7618 7431 7635 7637
+ 1 7621
= 7622 7639
= 7620 1
* 7427 51
* 7427 112
+ 7642 7643
* 7449 51
* 7449 127
+ 7645 7646
= 7647 1
+ 7427 7643
+ 7449 7646
= 7650 7477
= 7646 1
* 3091 112
* 1 7653
* 3112 127
* 5 7655
= 7656 59
* 3112 1
* 112 1653
= 7658 7659
* 269 1
* 127 59
= 7661 7662
all 7663
spec 86 17 1373
spec 7664 112 7665
spec 7660 112 7666
refl 7654
law 7668
subst 7657 7653 7429 7667 7669
* 7449 1
* 5 7658
= 7671 7672
spec 85 3091 7298
spec 7673 112 7674
subst 7652 7654 7430 7670 7675
refl 7649
law 7677
subst 7651 7643 7430 7676 7678
+ 1 7646
= 7647 7680
spec 53 7427 1373
refl 7644
law 7683
subst 7681 7642 7427 7682 7684
subst 7648 7649 7609 7679 7685
* 7449 216
+ 7645 7671
= 7687 7688
* 7542 8
* 7542 5
* 7542 1
+ 7691 7692
= 7690 7693
all 7694
spec 74 7427 1373
spec 7695 51 7696
spec 7689 112 7697
subst 7641 7644 7609 7686 7698
refl 7619
law 7700
subst 7640 7617 7609 7699 7701
subst 7623 7624 7610 7638 7702
* 7586 1
+ 7671 299
= 7704 7705
* 7543 1
+ 7692 59
= 7707 7708
all 7709
spec 80 7427 1373
spec 7710 17 7711
spec 7706 2507 7712
subst 7608 7619 7610 7703 7713
subst 7608 7610 7444 7616 7714
refl 7605
law 7716
subst 7607 7599 7444 7715 7717
+ 1 7602
= 7603 7719
= 7601 1
* 64 51
* 64 112
+ 7722 7723
* 3080 51
* 3080 127
+ 7725 7726
= 7727 1
+ 64 7723
+ 3080 7726
= 7730 3218
* 3080 1
* 5 70
= 7732 7733
spec 85 5 7298
spec 7734 112 7735
refl 7729
law 7737
subst 7731 7723 7426 7736 7738
+ 1 7726
= 7727 7740
spec 53 64 1373
refl 7724
law 7743
subst 7741 7722 64 7742 7744
subst 7728 7729 7590 7739 7745
* 3080 216
+ 7725 7732
= 7747 7748
* 3091 8
* 3091 5
* 3091 1
+ 7751 7752
= 7750 7753
all 7754
spec 74 64 1373
spec 7755 51 7756
spec 7749 112 7757
subst 7721 7724 7590 7746 7758
refl 7600
law 7760
subst 7720 7598 7590 7759 7761
subst 7604 7605 7591 7718 7762
* 7587 1
+ 7732 7704
= 7764 7765
* 7495 1
+ 7752 59
= 7767 7768
all 7769
spec 80 64 1373
spec 7770 7583 7771
spec 7766 2507 7772
subst 7589 7600 7591 7763 7773
subst 7589 7591 7446 7597 7774
* 7584 253
* 7587 230
= 7777 7764
refl 7776
law 7779
subst 7778 253 2507 2566 7780
* 1 230
= 7439 7782
= 7438 1
+ 64 7427
+ 7785 17
+ 3080 7449
+ 7787 1
+ 3080 7477
= 7788 7789
spec 7576 7427 7577
spec 7790 17 7791
= 7438 2501
= 7437 1
* 1 3143
* 5 25
+ 3080 59
= 7796 7797
spec 73 5 6856
spec 7798 3091 7799
= 7437 59
= 260 1
= 260 42
= 1653 2230
spec 66 112 1373
spec 7804 17 7805
refl 865
law 7807
subst 7803 342 3091 7806 7808
subst 7802 7495 3143 7503 7809
refl 868
law 7811
subst 7801 865 3143 7810 7812
subst 7794 7795 7785 7800 7813
refl 869
law 7815
subst 7793 868 7785 7814 7816
subst 7784 7786 7584 7792 7817
refl 870
law 7819
subst 7783 869 7584 7818 7820
subst 7582 7776 7585 7781 7821
subst 7582 7585 7446 7775 7822
refl 871
law 7824
subst 7581 870 7446 7823 7825
subst 7442 7447 7436 7580 7826
subst 7441 871 7436 7827 7825
+ 7430 3143
+ 7427 7829
+ 7426 7830
+ 64 7831
+ 17 7832
+ 17 3112
+ 7452 7834
+ 7449 7835
+ 7448 7836
+ 3080 7837
+ 112 7838
= 7839 1
+ 17 7831
+ 64 7841
+ 112 7837
+ 3080 7843
= 7844 3218
= 7843 1
+ 17 7830
+ 7426 7847
+ 112 7836
+ 7448 7849
= 7850 7470
= 7849 1
+ 17 7829
+ 7427 7853
+ 112 7835
+ 7449 7855
= 7856 7477
= 7855 1
+ 7430 7487
+ 112 7834
+ 7452 7860
= 7861 7484
refl 7859
law 7863
subst 7862 7487 7432 7494 7864
+ 112 7484
+ 7452 113
= 7866 7867
spec 7491 7430 7492
spec 7868 3143 7869
subst 7858 7859 7433 7865 7870
refl 7854
law 7872
subst 7857 7853 7433 7871 7873
+ 112 7477
+ 7449 113
= 7875 7876
spec 7491 7427 7492
spec 7877 7829 7878
subst 7852 7854 7434 7874 7879
refl 7848
law 7881
subst 7851 7847 7434 7880 7882
+ 112 7470
+ 7448 113
= 7884 7885
spec 7491 7426 7492
spec 7886 7830 7887
subst 7846 7848 7435 7883 7888
refl 7842
law 7890
subst 7845 7841 7435 7889 7891
+ 112 3218
+ 3080 113
= 7893 7894
spec 7491 64 7492
spec 7895 7831 7896
subst 7840 7842 7436 7892 7897
= 7424 113
= 7423 1
+ 1 673
+ 51 7901
* 7902 3143
* 5 127
+ 5 7904
+ 51 7905
* 7906 7834
= 7907 1
+ 7426 7609
+ 64 7909
+ 3143 7910
+ 7448 7611
+ 3080 7912
+ 7834 7913
= 7914 1
+ 7430 3091
+ 7427 7916
+ 7426 7917
+ 64 7918
+ 5 7919
+ 7452 3112
+ 7449 7921
+ 7448 7922
+ 3080 7923
+ 17 7924
= 7925 1
+ 5 7918
+ 64 7927
+ 17 7923
+ 3080 7929
= 7930 3218
= 7929 1
+ 5 7917
+ 7426 7933
+ 17 7922
+ 7448 7935
= 7936 7470
= 7935 1
+ 5 7916
+ 7427 7939
+ 17 7921
+ 7449 7941
= 7942 7477
+ 17 7484
+ 7452 25
= 7944 7945
spec 7052 7430 7053
spec 7946 3091 7947
refl 7940
law 7949
subst 7943 7939 7829 7948 7950
+ 17 7477
+ 7449 25
= 7952 7953
spec 7052 7427 7053
spec 7954 7916 7955
subst 7938 7940 7830 7951 7956
refl 7934
law 7958
subst 7937 7933 7830 7957 7959
+ 17 7470
+ 7448 25
= 7961 7962
spec 7052 7426 7053
spec 7963 7917 7964
subst 7932 7934 7831 7960 7965
refl 7928
law 7967
subst 7931 7927 7831 7966 7968
+ 17 3218
+ 3080 25
= 7970 7971
spec 7052 64 7053
spec 7972 7918 7973
subst 7926 7928 7832 7969 7974
+ 3091 7910
+ 5 7976
+ 3112 7913
+ 17 7978
= 7979 25
= 7978 1
+ 3091 7909
+ 64 7982
+ 3112 7912
+ 3080 7984
= 7985 3218
= 7984 1
+ 3091 7609
+ 7426 7988
+ 3112 7611
+ 7448 7990
= 7991 7470
= 7990 1
+ 3091 7430
+ 7427 7994
+ 3112 7452
+ 7449 7996
= 7997 7477
spec 7501 7430 7502
refl 7995
law 8000
subst 7998 7994 7916 7999 8001
+ 3112 7477
+ 7449 3157
= 8003 8004
+ 6634 8
+ 6634 1
+ 5 8007
= 8006 8008
all 8009
spec 34 3091 1373
spec 8010 7427 8011
spec 8005 7430 8012
subst 7993 7995 7917 8002 8013
refl 7989
law 8015
subst 7992 7988 7917 8014 8016
+ 3112 7470
+ 7448 3157
= 8018 8019
spec 8010 7426 8011
spec 8020 7609 8021
subst 7987 7989 7918 8017 8022
refl 7983
law 8024
subst 7986 7982 7918 8023 8025
+ 3112 3218
+ 3080 3157
= 8027 8028
spec 8010 64 8011
spec 8029 7909 8030
subst 7981 7983 7919 8026 8031
refl 7977
law 8033
subst 7980 7976 7919 8032 8034
+ 7834 1
+ 17 3157
= 8036 8037
spec 6710 3091 6711
spec 8038 7910 8039
subst 7915 7977 7920 8035 8040
subst 7915 7920 7832 7975 8041
* 7901 3143
+ 3174 8043
* 51 7834
* 7905 7834
+ 8045 8046
= 8047 1
+ 3143 8043
+ 7834 8046
= 8050 8036
= 8046 1
+ 7426 7430
+ 7785 8053
+ 7448 7452
+ 7787 8055
= 8056 1
+ 7427 8053
+ 64 8058
+ 7449 8055
+ 3080 8060
= 8061 3218
+ 7449 7470
+ 7448 7477
= 8063 8064
+ 7542 1
+ 5 8066
= 7545 8067
all 8068
spec 34 7427 1373
spec 8069 7426 8070
spec 8065 7430 8071
refl 8059
law 8073
subst 8062 8058 7909 8072 8074
spec 7790 8053 7791
subst 8057 8059 7910 8075 8076
* 673 3143
+ 7795 8078
* 5 7834
* 7904 7834
+ 8080 8081
= 8082 1
+ 7785 8078
+ 7787 8081
= 8085 7788
= 8081 1
* 673 5
* 673 3091
+ 8088 8089
* 7904 17
* 7904 3112
+ 8091 8092
= 8093 1
+ 7426 8089
+ 7448 8092
= 8096 7470
= 8092 1
* 112 3091
* 1 8099
* 127 3112
* 5 8101
= 8102 59
= 8101 1
* 342 112
* 259 127
= 8106 2230
refl 8105
law 8108
subst 8107 342 3091 7806 8109
= 1 8106
* 259 1
* 127 299
= 8112 8113
all 7314
spec 86 112 1373
spec 8115 17 8116
spec 8114 112 8117
subst 8111 8105 8099 8118 8109
subst 8104 8105 7653 8110 8119
subst 8104 7653 7429 7667 8120
refl 8100
law 8122
subst 8103 8099 7429 8121 8123
* 7904 1
* 5 1653
= 8125 8126
spec 85 112 7298
spec 8127 3091 8128
subst 8098 8100 7430 8124 8129
refl 8095
law 8131
subst 8097 8089 7430 8130 8132
+ 1 8092
= 8093 8134
= 8091 1
* 1 148
* 5 146
= 8138 59
spec 7804 5 7805
refl 8137
law 8141
subst 8139 148 1161 8140 8142
spec 8127 5 8128
subst 8136 8137 7426 8143 8144
refl 8090
law 8146
subst 8135 8088 7426 8145 8147
subst 8094 8095 8053 8133 8148
* 7904 25
+ 8091 8125
= 8150 8151
* 17 232
* 8153 8
* 8153 5
* 8153 1
+ 8155 8156
= 8154 8157
all 8158
spec 74 673 1373
spec 8159 5 8160
spec 8152 3091 8161
subst 8087 8090 8053 8149 8162
refl 8084
law 8164
subst 8086 8078 8053 8163 8165
+ 1 8081
= 8082 8167
refl 8079
law 8169
subst 8168 7795 7785 7800 8170
subst 8083 8084 8054 8166 8171
* 7905 1
+ 59 8125
= 8173 8174
spec 79 673 6882
spec 8175 3143 8176
subst 8052 8079 8054 8172 8177
subst 8052 8054 7910 8077 8178
refl 8049
law 8180
subst 8051 8043 7910 8179 8181
+ 1 8046
= 8047 8183
= 8045 1
* 51 3112
+ 1576 8186
= 8187 1
+ 17 8186
= 8189 25
spec 56 3091 1373
refl 3187
law 8192
subst 8190 3183 3091 8191 8193
+ 1 8186
= 8187 8195
spec 56 5 1373
refl 3184
law 8198
subst 8196 470 5 8197 8199
subst 8188 3187 3143 8194 8200
* 51 25
+ 1576 55
= 8202 8203
spec 2898 5 2899
spec 8204 3091 8205
subst 8185 3184 3143 8201 8206
refl 8044
law 8208
subst 8184 3174 3143 8207 8209
subst 8048 8049 7911 8182 8210
* 7906 1
+ 55 8173
= 8212 8213
spec 1601 7901 1602
spec 8214 3143 8215
subst 7908 8044 7911 8211 8216
subst 7908 7911 7832 8042 8217
* 7902 865
* 7906 260
= 8220 8212
refl 8219
law 8222
subst 8221 865 3143 7810 8223
* 1 260
= 7423 8225
= 992 1
+ 7901 51
+ 7905 51
= 8229 1
+ 51 673
+ 1 8231
spec 2517 673 2519
+ 673 51
+ 1 8234
+ 7904 51
+ 5 8236
= 8237 8
+ 7904 1
+ 1 7904
= 8239 8240
spec 15 673 1373
spec 8241 51 8242
refl 8235
law 8244
subst 8238 8234 8231 8243 8245
+ 7905 1
+ 5 8239
= 8247 8248
spec 22 673 2533
spec 8249 51 8250
subst 8230 8235 8232 8246 8251
subst 8230 8232 7902 8233 8252
s 7901
= 1 8229
+ 7901 0
s 8256
+ 7905 0
s 8258
= 8259 193
add0 7901
law 8261
refl 8257
law 8263
subst 8260 8256 7901 8262 8264
addS 7901 0
law 8266
subst 8230 8257 8254 8265 8267
refl 8228
law 8269
subst 8255 8228 8254 8268 8270
= 992 193
= 238 1
* 2507 1
* 2510 5
= 8275 1
+ 55 299
+ 470 269
= 8278 1
+ 1 299
+ 5 269
= 8281 8
spec 7804 1 7805
refl 8280
law 8284
subst 8282 299 673 8283 8285
+ 1 269
= 8278 8287
refl 8277
law 8289
subst 8288 55 1 2580 8290
subst 8279 8280 7901 8286 8291
* 2510 1
+ 55 1653
= 8293 8294
spec 1601 112 1602
spec 8295 1 8296
subst 8276 8277 7901 8292 8297
= 238 64
refl 378
law 8300
subst 8299 253 2507 2566 8301
subst 8273 8274 7901 8298 8302
refl 864
law 8304
subst 8272 378 7901 8303 8305
subst 8227 8254 8228 8271 8306
subst 8227 8228 7902 8253 8307
refl 866
law 8309
subst 8226 864 7902 8308 8310
subst 7900 8219 7903 8224 8311
subst 7900 7903 7832 8218 8312
refl 867
law 8314
subst 7899 866 7832 8313 8315
subst 7425 7833 7436 7898 8316
subst 7425 7436 871 7828 8317
gen 8318
gen 8319
gen 8320
gen 8321
mp 876 7422 8322
intro 8323
imp 317 6146
all 8325
imp 8326 89
all 8327
imp 8328 89
imp 204 8329
all 8330
spec 8330 1 1373
spec 92 1 1373
mp 92 8332 8333
intro 8334
imp 390 6146
all 8336
imp 8337 89
all 8338
imp 8339 89
imp 226 8340
imp 8330 8341
all 8342
= 7 0
imp 8344 89
all 8345
imp 8346 89
imp 8347 854
all 8348
imp 8349 89
all 8350
imp 8351 89
imp 97 8352
ind 8330
* 6 112
s 8355
* 8356 1
* 406 0
s 8358
= 8357 8359
imp 8360 89
all 8361
imp 8362 89
imp 8347 8363
all 8364
spec 8350 0 1373
spec 181 1 1373
imp 97 186
imp 488 8368
= 254 17
imp 8370 89
all 8371
imp 8372 89
imp 108 4044
imp 8373 8374
all 8375
spec 125 193 1373
spec 8376 0 8377
spec 8369 1 8378
mp 8347 8379 1373
mp 97 8380 3398
mp 180 8367 8381
intro 8382
dne 8383
intro 8384
gen 8385
mp 8365 8366 8386
intro 8387
intro 8388
mp 8353 8354 8389
spec 6082 5 6083
mp 102 8391 6085
mp 226 8392 1373
mp 204 1373 8393
= 7 230
imp 8395 89
all 8396
imp 8397 89
* 5566 17
s 8399
= 6156 8400
imp 8401 89
all 8402
imp 8403 89
imp 8398 8404
all 8405
imp 8406 89
all 8407
imp 8408 89
* 810 5
= 8410 6374
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
= 113 112
imp 8417 89
all 8418
imp 8419 89
* 916 5
= 8421 6386
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 341 8428
imp 6312 8429
imp 5564 8430
imp 5557 8431
imp 5086 5610
imp 220 8433
all 8434
* 1011 5
s 6412
= 8436 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 226 8444
imp 5691 8445
imp 8435 8446
imp 1395 8447
all 8448
= 59 626
imp 8450 89
all 8451
imp 8452 89
imp 794 8453
imp 220 8454
all 8455
* 1043 5
* 4777 1
s 8458
= 8457 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 226 8466
imp 805 8467
imp 8456 8468
imp 1435 8469
all 8470
all 8471
spec 826 112 1373
spec 8472 17 8473
spec 8449 17 8474
spec 8432 5 8475
mp 790 8476 1373
mp 801 8477 1373
spec 92 17 1373
mp 8420 8478 8479
mp 298 8480 1373
= 7 233
imp 8482 89
all 8483
imp 8484 89
* 6517 17
s 8486
= 6549 8487
imp 8488 89
all 8489
imp 8490 89
imp 8485 8491
all 8492
imp 8493 89
all 8494
imp 8495 89
= 7 569
imp 8497 89
all 8498
imp 8499 89
* 5835 1
* 5866 17
s 8502
= 8501 8503
imp 8504 89
all 8505
imp 8506 89
imp 8500 8507
all 8508
imp 8509 89
all 8510
imp 8511 89
* 127 8487
+ 8513 17
* 6517 8514
s 8515
= 6549 8516
imp 8517 89
all 8518
imp 8519 89
imp 8485 8520
all 8521
* 17 6374
+ 8523 1
spec 8510 8524 1373
* 1043 1
= 8526 5
imp 8527 89
all 8528
imp 8529 89
s 6626
* 6210 8531
* 112 8531
+ 8533 5
* 5566 8534
s 8535
= 1 8516
* 6517 1
s 8538
* 127 8539
+ 8540 1
* 6517 8541
s 8542
* 6519 8539
= 8543 8544
* 5866 1
s 8546
* 5 8547
+ 8548 1
* 5866 8549
s 8550
* 5866 5
s 8552
* 8553 8547
= 8551 8554
all 8555
spec 837 5566 1373
spec 8556 112 8557
spec 8545 5 8558
refl 8536
law 8560
subst 8537 8536 8532 8559 8561
imp 1356 89
* 6519 8487
= 6549 8564
imp 8565 89
all 8566
imp 8567 89
* 5866 232
s 8569
= 8526 8570
imp 8571 89
all 8572
imp 8573 89
* 8570 5
= 8526 8575
imp 8576 89
all 8577
imp 8578 89
imp 8574 8579
= 6469 17
imp 8581 89
all 8582
imp 8583 89
= 6469 69
imp 8585 89
all 8586
imp 8587 89
imp 8584 8588
all 8589
* 193 489
s 8591
spec 737 8592 1373
spec 8590 6210 8593
spec 8580 8531 8594
= 8501 8570
imp 8596 89
all 8597
imp 8598 89
imp 6546 8599
spec 8600 1 1373
spec 210 1 1373
spec 209 127 8602
spec 740 1 1373
spec 739 127 8604
mp 8485 8605 1373
mp 4924 8603 8606
mp 8563 8607 1373
mp 268 8601 8608
mp 6553 8595 8609
mp 8568 1373 8610
intro 8611
* 5866 112
s 8613
* 8570 8614
= 8501 8615
imp 8616 89
all 8617
imp 8618 89
subst 1236 1 127 1373 2173
* 569 626
s 8621
* 8622 1
= 8623 5
imp 8624 89
all 8625
imp 8626 89
* 8531 6210
= 1 8564
* 6519 1
* 1 6519
= 8630 8631
spec 66 6210 1373
spec 8632 8531 8633
refl 8532
law 8635
subst 8629 8532 8628 8634 8636
* 4747 1
= 8638 8487
imp 8639 89
all 8640
imp 8641 89
= 8623 8614
imp 8643 89
all 8644
imp 8645 89
* 8614 5
= 8623 8647
imp 8648 89
all 8649
imp 8650 89
imp 8646 8651
* 1125 1048
s 8653
* 8654 1
= 8655 17
imp 8656 89
all 8657
imp 8658 89
= 8655 69
imp 8660 89
all 8661
imp 8662 89
imp 8659 8663
all 8664
spec 737 4718 1373
spec 8665 8531 8666
spec 8652 6210 8667
* 4718 17
= 8669 8531
spec 8640 17 1373
mp 8670 8671 1373
intro 8672
mp 8642 8668 8673
subst 8627 8628 8532 8637 8674
subst 8619 127 1 8620 8675
mp 8568 1373 8676
intro 8677
mp 8563 8612 8678
intro 8679
dne 8680
subst 8530 8532 8536 8562 8681
intro 8682
gen 8683
mp 8522 8525 8684
intro 8685
mp 8512 1373 8686
intro 8687
gen 8688
mp 8413 1373 8689
intro 8690
dne 8691
mp 8496 1373 8692
intro 8693
gen 8694
mp 8416 8481 8695
intro 8696
dne 8697
mp 8409 1373 8698
intro 8699
gen 8700
mp 8328 8394 8701
intro 8702
dne 8703
intro 8704
intro 8705
gen 8706
mp 8343 8390 8707
mp 8331 8335 8708
intro 8709
intro 8710
gen 8711
gen 8712
mp 863 8324 8713
intro 8714
s 148
* 17 8716
+ 8717 5
* 112 8718
s 8719
= 8720 1
* 17 17
* 5 8722
* 1 8723
+ 3328 3080
+ 8724 8725
+ 51 8726
s 342
* 8728 8716
= 1 8729
= 8729 1
+ 51 3080
+ 51 3328
* 8732 8733
+ 51 3091
+ 51 1161
* 8735 8736
= 8737 1
+ 8724 3080
+ 8733 8739
* 5 7429
+ 8741 3091
+ 8736 8742
= 8743 1
+ 3328 8739
+ 51 8745
+ 1161 8742
+ 51 8747
= 8748 216
+ 8741 1
+ 1161 8750
+ 8741 1552
= 8751 8752
+ 3780 8
+ 3780 1
+ 5 8755
= 8754 8756
all 8757
spec 34 3328 1373
spec 8758 8724 8759
spec 8753 3080 8760
refl 8746
law 8762
subst 8749 8745 8726 8761 8763
+ 8736 1
+ 51 1552
= 8765 8766
spec 2864 3328 2865
spec 8767 8739 8768
subst 8744 8746 8727 8764 8769
* 51 8733
* 3080 8733
+ 8771 8772
* 51 8736
* 3091 8736
+ 8774 8775
= 8776 1
+ 8733 8772
+ 8736 8775
= 8779 8765
= 8775 1
+ 3080 8724
spec 3220 8724 3221
* 3080 3328
+ 7725 8784
* 3091 51
* 3091 1161
+ 8786 8787
= 8788 1
+ 3080 8784
+ 3091 8787
= 8791 3109
= 8787 1
* 1 8722
* 5 8794
* 5 7428
* 17 8796
= 8797 1
* 64 8722
spec 7734 8722 7735
* 59 8722
* 69 7428
* 1 7428
= 8802 8803
= 70 3328
spec 66 5 1373
spec 8805 1 8806
refl 8801
law 8808
subst 8804 59 64 8807 8809
= 1 8802
* 148 1
* 112 59
= 8812 8813
all 8814
spec 86 5 1373
spec 8815 1 8816
spec 84 8722 8817
subst 8811 8801 8795 8818 8809
subst 8798 8801 8799 8810 8819
subst 8798 8799 8724 8800 8820
* 17 3328
* 5 8822
* 112 1161
* 17 8824
= 8825 70
= 8824 1
* 3328 17
* 1161 1
* 5 299
= 8829 8830
spec 85 17 7298
spec 8831 17 8832
* 70 17
* 148 112
= 8835 673
spec 3224 1 3225
refl 8834
law 8838
subst 8836 70 3328 8837 8839
= 1 8835
spec 7664 1 7665
spec 8814 17 8842
subst 8841 8834 8822 8843 8839
subst 8827 8834 8828 8840 8844
subst 8827 8828 8794 8833 8845
refl 8823
law 8847
subst 8826 8822 8794 8846 8848
* 17 299
= 7752 8850
spec 8815 17 8816
spec 8851 3328 8852
subst 8793 8823 8795 8849 8853
subst 8793 8795 8724 8821 8854
refl 8790
law 8856
subst 8792 8784 8724 8855 8857
+ 1 8787
= 8788 8859
spec 53 3080 1373
refl 8785
law 8862
subst 8860 7725 3080 8861 8863
subst 8789 8790 8782 8858 8864
* 3091 216
+ 8786 7752
= 8866 8867
* 3112 8
* 3112 5
+ 8870 7658
= 8869 8871
all 8872
spec 74 3080 1373
spec 8873 51 8874
spec 8868 3328 8875
subst 8781 8785 8782 8865 8876
subst 8781 8782 8739 8783 8877
refl 8778
law 8879
subst 8780 8772 8739 8878 8880
+ 1 8775
= 8776 8882
= 8774 1
* 51 3328
+ 2878 8885
* 51 1161
+ 2878 8887
= 8888 1
+ 51 8885
+ 51 8887
= 8891 216
spec 56 3328 1373
refl 8890
law 8894
subst 8892 8885 3328 8893 8895
+ 1 8887
= 8888 8897
refl 8886
law 8899
subst 8898 2878 51 2889 8900
subst 8889 8890 8733 8896 8901
spec 2894 3328 2900
subst 8884 8886 8733 8902 8903
refl 8773
law 8905
subst 8883 8771 8733 8904 8906
subst 8777 8778 8740 8881 8907
* 8735 1
+ 55 7752
= 8909 8910
spec 1601 3080 1602
spec 8911 8733 8912
subst 8738 8773 8740 8908 8913
subst 8738 8740 8727 8770 8914
* 8732 828
* 8735 8716
= 8917 8909
= 8716 1
+ 3328 51
+ 1 1161
= 1552 8921
spec 15 3328 1373
spec 8922 51 8923
s 3328
+ 1161 51
= 1 8926
= 8926 1
+ 3328 0
s 8929
+ 1161 0
s 8931
= 8932 193
add0 3328
law 8934
refl 8930
law 8936
subst 8933 8929 3328 8935 8937
addS 3328 0
law 8939
subst 8928 8930 8925 8938 8940
refl 8920
law 8942
subst 8927 8920 8925 8941 8943
= 8716 193
refl 828
law 8946
subst 8945 70 3328 8837 8947
subst 8919 8925 8920 8944 8948
subst 8919 8920 8733 8924 8949
refl 8916
law 8951
subst 8918 828 8733 8950 8952
* 1 8716
= 8729 8954
= 8728 1
+ 3080 51
spec 3220 51 3221
s 3080
+ 3091 51
= 1 8960
= 8960 1
+ 3080 0
s 8963
+ 3091 0
s 8965
= 8966 193
add0 3080
law 8968
refl 8964
law 8970
subst 8967 8963 3080 8969 8971
addS 3080 0
law 8973
subst 8962 8964 8959 8972 8974
refl 8957
law 8976
subst 8961 8957 8959 8975 8977
= 8728 193
refl 833
law 8980
subst 8979 69 3080 3226 8981
subst 8956 8959 8957 8978 8982
subst 8956 8957 8732 8958 8983
refl 834
law 8985
subst 8955 833 8732 8984 8986
subst 8731 8916 8734 8953 8987
subst 8731 8734 8727 8915 8988
subst 8730 834 8727 8989 8986
+ 8726 51
+ 1161 3091
+ 8741 8992
+ 8993 51
= 8994 1
+ 51 8725
+ 8724 8996
+ 8741 216
+ 51 8750
= 8998 8999
* 17 7451
+ 9001 8
+ 9001 1
+ 5 9003
= 9002 9004
all 9005
spec 34 8724 1373
spec 9006 51 9007
spec 9000 8725 9008
+ 8725 51
+ 8724 9010
+ 8992 51
+ 8741 9012
= 9013 8750
= 9012 1
+ 3328 8732
+ 1161 216
= 9017 8766
spec 8758 51 8759
spec 9018 3080 9019
+ 3328 8957
+ 1161 8960
= 9022 1552
refl 9021
law 9024
subst 9023 8957 8732 8958 9025
+ 8992 1
+ 1161 3109
= 9027 9028
+ 3780 5
+ 9030 1
= 9031 8754
all 9032
spec 23 3328 1373
spec 9033 3080 9034
spec 9029 51 9035
subst 9015 9021 9016 9026 9036
subst 9015 9016 8996 9020 9037
refl 9011
law 9039
subst 9014 9010 8996 9038 9040
+ 8993 1
+ 8741 9027
= 9042 9043
+ 9001 5
+ 9045 1
= 9046 9002
all 9047
spec 23 8724 1373
spec 9048 8725 9049
spec 9044 51 9050
subst 8995 9011 8997 9041 9051
subst 8995 8997 8727 9009 9052
s 8726
= 1 8994
+ 8726 0
s 9056
+ 8993 0
s 9058
= 9059 193
add0 8726
law 9061
refl 9057
law 9063
subst 9060 9056 8726 9062 9064
addS 8726 0
law 9066
subst 8995 9057 9054 9065 9067
refl 8991
law 9069
subst 9055 8991 9054 9068 9070
= 8720 193
= 8719 1
* 1 3080
+ 9074 5
+ 1 9075
* 17 9076
* 5 3091
+ 9078 17
+ 5 9079
* 112 9080
= 9081 1
* 17 9075
+ 70 9083
* 112 9079
+ 148 9085
= 9086 1
+ 3328 9083
+ 1161 9085
= 9089 1552
= 9085 1
* 17 9074
+ 9092 69
* 112 9078
+ 9094 342
= 9095 1
+ 8724 69
+ 8741 342
= 9098 8750
refl 9097
law 9100
subst 9099 69 3080 3226 9101
= 9095 3310
= 9094 1
* 17 3080
* 1 9105
* 5 8099
= 9107 59
= 8099 1
* 3080 17
spec 8851 17 8852
* 69 17
= 8105 673
refl 9112
law 9114
subst 9113 69 3080 3226 9115
= 1 8105
* 342 1
* 112 70
= 9118 9119
spec 7664 5 7665
spec 9120 17 9121
subst 9117 9112 9105 9122 9115
subst 9109 9112 9110 9116 9123
subst 9109 9110 8723 9111 9124
refl 9106
law 9126
subst 9108 9105 8723 9125 9127
* 3328 3080
spec 8831 3080 8832
* 70 3080
* 148 3091
= 9132 7427
refl 9131
law 9134
subst 9133 70 3328 8837 9135
= 1 9132
spec 8814 3080 8842
subst 9137 9131 9092 9138 9135
subst 9104 9131 9129 9136 9139
subst 9104 9129 9106 9130 9140
subst 9104 9106 8724 9128 9141
refl 9093
law 9143
subst 9103 9092 8724 9142 9144
subst 9096 9097 8739 9102 9145
+ 9078 1
* 112 9147
+ 9094 299
= 9148 9149
spec 1656 9074 1657
spec 9150 5 9151
subst 9091 9093 8739 9146 9152
refl 9088
law 9154
subst 9090 9083 8739 9153 9155
+ 1 9085
= 9086 9157
refl 9084
law 9159
subst 9158 70 3328 8837 9160
subst 9087 9088 8745 9156 9161
spec 1656 1 1657
spec 6818 9075 9163
subst 9082 9084 8745 9162 9164
subst 9082 8745 8726 8761 9165
= 8719 299
= 8718 1
+ 9075 1
+ 9079 5
= 9170 1
+ 9074 13
+ 9078 8
+ 5 9147
= 9173 9174
* 17 3112
+ 9176 8
+ 9176 1
+ 5 9178
= 9177 9179
all 9180
spec 34 9074 1373
spec 9181 1 9182
spec 9175 5 9183
+ 9074 8
+ 9078 18
= 9186 9147
refl 9185
law 9188
subst 9187 8 13 7010 9189
+ 9079 1
+ 9078 25
= 9191 9192
+ 9176 5
+ 9194 1
= 9195 9177
all 9196
spec 23 9074 1373
spec 9197 5 9198
spec 9193 1 9199
subst 9171 9185 9172 9190 9200
subst 9171 9172 9076 9184 9201
= 8718 13
= 8717 1
* 5 8733
* 17 8736
= 9206 1
+ 5 9074
spec 6119 9074 6120
* 5 3328
+ 6803 9210
* 17 1161
+ 1631 9212
= 9213 1
+ 5 9210
+ 17 9212
= 9216 25
= 9212 1
* 64 17
spec 7734 17 7735
* 59 17
* 69 112
= 9222 673
refl 9221
law 9224
subst 9223 59 64 8807 9225
= 1 9222
spec 84 17 8817
subst 9227 9221 9210 9228 9225
subst 9218 9221 9219 9226 9229
subst 9218 9219 9074 9220 9230
refl 9215
law 9232
subst 9217 9210 9074 9231 9233
+ 1 9212
= 9213 9235
refl 9211
law 9237
subst 9236 6803 5 6828 9238
subst 9214 9215 9208 9234 9239
spec 6835 3328 6836
subst 9207 9211 9208 9240 9241
subst 9207 9208 9075 9209 9242
= 8717 70
refl 829
law 9245
subst 9244 828 8733 8950 9246
subst 9204 9205 9075 9243 9247
refl 830
law 9249
subst 9203 829 9075 9248 9250
subst 9168 9169 9076 9202 9251
refl 831
law 9253
subst 9167 830 9076 9252 9254
subst 9073 9077 8726 9166 9255
refl 832
law 9257
subst 9072 831 8726 9256 9258
subst 8721 9054 8991 9071 9259
subst 8721 8991 8727 9053 9260
subst 8721 8727 834 8990 9261
gen 9262
gen 9263
gen 9264
mp 838 8715 9265
intro 9266
* 4059 5
* 4718 1
s 9269
= 9268 9270
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
= 58 232
imp 9278 89
all 9279
spec 5563 193 1373
spec 544 1 1373
mp 544 9281 9282
= 113 127
imp 9284 89
all 9285
imp 9286 89
imp 962 186
imp 5398 9288
spec 8376 17 8377
spec 9289 112 9290
+ 193 5
= 9292 17
spec 315 5 1373
+ 6 17
= 9295 1
+ 51 13
+ 168 5
= 1 9298
= 9298 1
+ 51 17
+ 9301 5
= 9302 1
+ 51 18
= 9304 216
refl 2516
law 9306
subst 9305 8 13 7010 9307
+ 9301 1
+ 51 25
= 9309 9310
spec 2864 5 2865
spec 9311 1 9312
subst 9303 2516 9297 9308 9313
= 9298 13
= 168 1
spec 6119 51 6120
+ 17 51
= 1 9318
= 9318 1
+ 17 0
s 9321
= 9322 193
add0 5
law 9324
refl 2928
law 9326
subst 9323 2927 5 9325 9327
addS 5 0
law 9329
subst 9320 2928 6 9328 9330
refl 2922
law 9332
subst 9319 2922 6 9331 9333
subst 9316 2922 1597 9317 9334
refl 7
law 9336
subst 9315 6 1597 9335 9337
subst 9300 2862 9297 9314 9338
subst 9299 7 9297 9339 9337
+ 216 5
spec 2863 5 2866
= 9295 42
refl 9292
law 9344
subst 9343 193 216 2941 9345
subst 9296 9341 9297 9342 9346
subst 9296 9297 7 9340 9347
subst 9296 7 17 1373 9348
mp 9293 9294 9349
intro 9350
mp 317 9291 9351
mp 9287 9352 1373
mp 341 9283 9353
* 5713 5
s 8638
= 9355 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
* 4059 1
* 4058 4058
* 4058 9365
s 9366
= 9364 9367
imp 9368 89
all 9369
= 216 4058
imp 9371 89
all 9372
imp 9373 89
spec 778 806 1373
= 216 238
imp 9376 89
all 9377
imp 9378 89
imp 220 9379
imp 6320 9380
spec 725 168 1373
spec 9381 232 9382
mp 6316 9383 6351
mp 1395 9384 1373
mp 9374 9375 9385
* 233 626
s 9387
* 9388 5
s 8623
= 9389 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
* 230 17
* 230 5712
* 9398 9399
+ 9400 5
* 5713 9401
= 9402 9356
imp 9403 89
all 9404
imp 9405 89
* 253 5
* 253 4058
* 9407 9408
+ 9409 1
spec 9395 9410 1373
* 4059 9410
* 4718 9409
s 9413
= 9412 9414
spec 9404 9409 1373
= 9402 1
* 4059 9409
+ 9418 9364
* 5713 9400
+ 9420 9355
= 9421 1
+ 9418 9367
* 5712 5712
* 5712 9424
s 9425
+ 9420 9426
= 9427 1
* 915 9409
s 9429
+ 9418 9430
* 4631 9400
s 9432
+ 9420 9433
= 9434 1
+ 4059 915
* 9436 9409
s 9437
+ 5713 4631
* 9439 9400
s 9440
* 1 9400
s 9442
= 9441 9443
= 1 4747
= 4747 1
+ 253 168
* 9447 489
s 9448
+ 230 253
* 9450 574
s 9451
= 9452 1
+ 4058 915
s 9454
= 1 9439
+ 5713 1
+ 5712 1
s 9458
= 9457 9459
spec 11 4058 1373
spec 9460 915 9461
refl 9436
law 9463
subst 9456 9436 9455 9462 9464
= 9452 193
* 9450 1
+ 241 378
= 9467 9468
+ 233 5
* 9470 1
* 233 1
+ 9472 59
= 9471 9473
all 9474
spec 80 253 1373
spec 9475 168 9476
spec 9469 489 9477
refl 9449
law 9479
subst 9466 9448 9454 9478 9480
subst 9453 9455 9436 9465 9481
* 1 574
s 9483
= 4747 9484
+ 253 17
s 9486
= 1 9450
addS 253 17
law 9489
refl 9447
law 9491
subst 9488 9447 9487 9490 9492
= 233 193
+ 230 112
= 1 9495
refl 9486
law 9497
subst 9496 9486 127 1373 9498
refl 230
law 9500
subst 9494 127 9486 9499 9501
subst 6975 9487 9447 9493 9502
refl 4718
law 9504
subst 9485 230 9447 9503 9505
subst 9446 9449 9436 9482 9506
subst 9445 4718 9436 9507 9505
refl 9438
law 9509
subst 9444 9436 4718 9508 9510
+ 9418 9429
s 9512
+ 9420 9432
s 9514
= 9515 193
= 1 9440
* 9439 1
* 5713 1
* 4631 1
+ 9519 9520
= 9518 9521
+ 9388 5
* 9523 1
* 9388 1
+ 9525 59
= 9524 9526
all 9527
spec 80 4059 1373
spec 9528 915 9529
spec 9522 9409 9530
refl 9437
law 9532
subst 9517 9437 9512 9531 9533
refl 9513
law 9535
subst 9516 9512 9437 9534 9536
addS 9418 9429
law 9538
subst 9435 9513 9438 9537 9539
subst 9435 9438 9414 9511 9540
+ 9420 193
= 9427 9542
= 1 9432
= 9432 1
* 168 9407
* 489 9408
* 9546 9547
* 574 9399
* 1 9549
= 9550 9425
* 253 9398
= 1 9552
= 9552 1
* 168 5
* 253 9555
* 253 17
* 230 9557
= 9558 241
refl 9556
law 9560
subst 9559 9555 489 1373 9561
+ 9078 1161
+ 3080 9563
+ 5 9564
= 1 9558
= 9558 1
+ 5 3080
* 2507 9568
* 2510 7431
= 9570 1
+ 9568 9563
+ 7431 1
+ 17 3109
= 9573 9574
spec 6710 3080 6711
spec 9575 9563 9576
* 51 9568
* 112 9568
+ 9578 9579
* 51 7431
* 127 7431
+ 9581 9582
= 9583 1
+ 9568 9579
+ 7431 9582
= 9586 9573
= 9582 1
+ 1161 9078
+ 1 3780
= 8755 9590
spec 15 1161 1373
spec 9591 9078 9592
* 112 3080
+ 148 9594
* 127 3091
+ 146 9596
= 9597 1
+ 1161 9594
+ 3780 9596
= 9600 8755
= 9596 1
* 5 342
* 17 259
= 9604 70
refl 9603
law 9606
subst 9605 342 3091 7806 9607
* 1161 17
* 3780 1
* 17 1653
= 9610 9611
spec 8815 112 8816
spec 9612 17 9613
* 148 17
* 146 112
= 9616 673
refl 9615
law 9618
subst 9617 148 1161 8140 9619
= 1 9616
* 146 1
* 127 70
= 9622 9623
spec 8115 5 8116
spec 9624 17 9625
subst 9621 9615 9594 9626 9619
subst 9602 9615 9609 9620 9627
subst 9602 9609 9603 9614 9628
subst 9602 9603 9078 9608 9629
refl 9599
law 9631
subst 9601 9594 9078 9630 9632
+ 1 9596
= 9597 9634
refl 9595
law 9636
subst 9635 148 1161 8140 9637
subst 9598 9599 9589 9633 9638
* 127 25
+ 146 1653
= 9640 9641
* 232 8
+ 7302 6966
= 9643 9644
all 9645
spec 74 112 1373
spec 9646 5 9647
spec 9642 3080 9648
subst 9588 9595 9589 9639 9649
subst 9588 9589 9563 9593 9650
refl 9585
law 9652
subst 9587 9579 9563 9651 9653
+ 1 9582
= 9583 9655
= 9581 1
+ 470 3181
+ 1576 3183
= 9659 1
+ 5 3181
+ 17 3183
= 9662 25
refl 9661
law 9664
subst 9663 3181 3080 3189 9665
= 9659 3193
refl 9658
law 9668
subst 9667 470 5 8197 9669
subst 9660 9661 9568 9666 9670
spec 8204 3080 8205
subst 9657 9658 9568 9671 9672
refl 9580
law 9674
subst 9656 9578 9568 9673 9675
subst 9584 9585 9572 9654 9676
spec 8295 9568 8296
subst 9571 9580 9572 9677 9678
subst 9571 9572 9565 9577 9679
* 2507 9555
* 2510 9557
= 9682 8293
= 9557 1
* 9301 5
* 2507 17
= 9686 1
+ 470 69
+ 1576 342
= 9689 1
+ 5 69
+ 17 342
= 9692 25
refl 9691
law 9694
subst 9693 69 3080 3226 9695
= 9689 3310
refl 9688
law 9698
subst 9697 470 5 8197 9699
subst 9690 9691 9568 9696 9700
= 8274 8277
spec 1601 17 1602
spec 9702 5 9703
subst 9687 9688 9568 9701 9704
= 9557 3328
= 253 1
spec 5202 51 5203
= 1 2542
= 2542 1
= 2551 193
add0 17
law 9712
refl 9322
law 9714
subst 9711 9321 17 9713 9715
addS 17 0
law 9717
subst 9710 9322 168 9716 9718
refl 9318
law 9720
subst 9709 9318 168 9719 9721
subst 9707 9318 9301 9708 9722
refl 9555
law 9724
subst 9706 168 9301 9723 9725
subst 9684 9685 9568 9705 9726
refl 9681
law 9728
subst 9683 9555 9568 9727 9729
* 1 9557
= 9558 9731
subst 9732 253 2507 2566 9561
subst 9567 9681 9569 9730 9733
subst 9567 9569 9565 9680 9734
subst 9566 9556 9565 9735 9561
+ 5 1161
* 9301 9737
+ 17 3780
* 2507 9739
= 9740 1
+ 3080 9078
+ 9737 9742
+ 3091 9176
+ 9739 9744
= 9745 1
+ 1161 9742
+ 5 9747
+ 3780 9744
+ 17 9749
= 9750 25
= 9749 1
+ 3080 9589
+ 3780 9176
+ 3091 9754
= 9755 3109
refl 9753
law 9757
subst 9756 9589 9563 9593 9758
+ 3780 3109
+ 3091 8755
= 9760 9761
+ 1094 8
+ 1094 1
+ 5 9764
= 9763 9765
all 9766
spec 34 1161 1373
spec 9767 3080 9768
spec 9762 9078 9769
subst 9752 9753 9564 9759 9770
refl 9748
law 9772
subst 9751 9747 9564 9771 9773
+ 9739 1
+ 17 8755
= 9775 9776
spec 6710 1161 6711
spec 9777 9742 9778
subst 9746 9748 9565 9774 9779
* 51 9737
* 17 9737
+ 9781 9782
* 51 9739
* 112 9739
+ 9784 9785
= 9786 1
+ 9737 9782
+ 9739 9785
= 9789 9775
= 9785 1
+ 69 9212
* 112 3780
+ 342 9793
= 9794 1
+ 3080 9212
+ 3091 9793
= 9797 3109
= 9793 1
* 3080 112
spec 8851 112 8852
* 342 127
= 9802 2230
refl 9222
law 9804
subst 9803 69 3080 3226 9805
= 1 9802
spec 9120 112 9121
subst 9807 9222 9212 9808 9805
subst 9799 9222 9800 9806 9809
subst 9799 9800 9078 9801 9810
refl 9796
law 9812
subst 9798 9212 9078 9811 9813
+ 1 9793
= 9794 9815
refl 9792
law 9817
subst 9816 69 3080 3226 9818
subst 9795 9796 9742 9814 9819
* 112 25
+ 342 299
= 9821 9822
spec 1656 5 1657
spec 9823 1161 9824
subst 9791 9792 9742 9820 9825
refl 9788
law 9827
subst 9790 9782 9742 9826 9828
+ 1 9785
= 9786 9830
= 9784 1
+ 470 8887
* 51 3780
+ 1576 9834
= 9835 1
+ 5 8887
+ 17 9834
= 9838 25
spec 56 1161 1373
refl 9837
law 9841
subst 9839 8887 1161 9840 9842
+ 1 9834
= 9835 9844
refl 9833
law 9846
subst 9845 470 5 8197 9847
subst 9836 9837 9737 9843 9848
spec 8204 1161 8205
subst 9832 9833 9737 9849 9850
refl 9783
law 9852
subst 9831 9781 9737 9851 9853
subst 9787 9788 9743 9829 9854
spec 9702 9737 9703
subst 9741 9783 9743 9855 9856
subst 9741 9743 9565 9780 9857
* 9301 9407
* 2507 9398
= 9860 8274
= 9398 1
* 2507 5
* 2510 17
= 9864 1
+ 470 148
+ 1576 146
= 9867 1
+ 5 148
+ 17 146
= 9870 25
refl 9869
law 9872
subst 9871 148 1161 8140 9873
+ 1 146
= 9867 9875
refl 9866
law 9877
subst 9876 470 5 8197 9878
subst 9868 9869 9737 9874 9879
spec 8295 5 8296
subst 9865 9866 9737 9880 9881
= 9398 3328
refl 9407
law 9884
subst 9883 253 2507 2566 9885
subst 9862 9863 9737 9882 9886
refl 9859
law 9888
subst 9861 9407 9737 9887 9889
* 1 9398
= 9552 9891
refl 9546
law 9893
subst 9892 168 9301 9723 9894
subst 9554 9859 9738 9890 9895
subst 9554 9738 9565 9858 9896
subst 9554 9565 9556 9736 9897
subst 9554 9556 4058 9562 9898
subst 9553 9546 4058 9899 9894
* 5712 1
= 9901 9425
= 1 9549
= 9549 1
* 489 253
* 9905 4058
* 574 230
* 9907 5712
* 1 5712
= 9908 9909
* 574 1
= 9911 9483
spec 66 489 1373
spec 9912 253 9913
refl 9906
law 9915
subst 9910 9905 4058 9914 9916
= 1 9908
* 9907 1
* 574 241
= 9919 9920
* 1499 1
* 626 59
= 9922 9923
all 9924
spec 86 489 1373
spec 9925 253 9926
spec 9921 4058 9927
subst 9918 9906 9547 9928 9916
subst 9904 9906 9365 9917 9929
refl 9547
law 9931
subst 9903 9547 9365 9930 9932
refl 9366
law 9934
subst 9902 9365 9547 9933 9935
subst 9551 4058 9546 9900 9936
* 9398 1
* 4631 9938
* 9552 9911
= 9939 9940
* 4677 59
* 626 1
* 238 9943
= 9942 9944
all 9945
* 233 17
* 9947 59
* 646 70
= 9948 9949
all 9950
all 9951
spec 785 168 1373
spec 9952 489 9953
spec 9946 9407 9954
spec 9941 9408 9955
subst 9545 9548 9366 9937 9956
refl 9429
law 9958
subst 9544 9429 9366 9957 9959
refl 9423
law 9961
subst 9543 9366 9429 9960 9962
subst 9428 9431 9414 9541 9963
+ 9420 1
= 9421 9965
refl 9419
law 9967
subst 9966 9364 9367 1373 9968
subst 9422 9423 9414 9964 9969
+ 9400 1
* 5713 9971
+ 9420 9519
= 9972 9973
* 9388 8
+ 9389 9525
= 9975 9976
all 9977
spec 74 4059 1373
spec 9978 9409 9979
spec 9974 1 9980
subst 9417 9419 9414 9970 9981
mp 9415 9416 9982
intro 9983
mp 9406 9411 9984
intro 9985
mp 9397 1373 9986
intro 9987
gen 9988
mp 9370 9386 9989
intro 9990
dne 9991
mp 9363 1373 9992
intro 9993
gen 9994
mp 9280 9354 9995
intro 9996
dne 9997
mp 9277 1373 9998
intro 9999
gen 10000
mp 225 1373 10001
intro 10002
dne 10003
intro 10004
intro 10005
intro 10006
intro 10007
gen 10008
gen 10009
gen 10010
gen 10011
mp 827 9267 10012
intro 10013
* 259 69
= 10015 1
* 112 83
* 112 69
* 127 10018
= 10019 1
* 112 7733
* 146 148
= 1 10022
spec 9624 70 9625
refl 781
law 10025
subst 10023 781 10021 10024 10026
= 10019 1653
= 10018 1
* 17 148
= 1 10030
= 10030 1
= 10030 70
refl 7733
law 10034
subst 10033 70 3328 8837 10035
subst 10032 9210 9074 9231 10036
subst 10031 7733 9074 10037 10035
* 17 64
= 9594 1
* 1 69
= 9603 59
refl 10041
law 10043
subst 10042 69 3080 3226 10044
* 3328 5
spec 8831 5 8832
* 70 5
= 9615 3328
refl 10048
law 10050
subst 10049 70 3328 8837 10051
= 1 9615
spec 8814 5 8842
subst 10053 10048 10039 10054 10051
subst 10040 10048 10046 10052 10055
subst 10040 10046 10041 10047 10056
subst 10040 10041 9074 10045 10057
= 10018 299
refl 83
law 10060
subst 10059 59 64 8807 10061
subst 10029 10039 9074 10058 10062
subst 10029 9074 7733 10038 10063
refl 10017
law 10065
subst 10028 83 7733 10064 10066
subst 10020 10021 781 10027 10067
spec 8114 59 8117
subst 10016 10017 781 10068 10069
gen 10070
gen 10071
gen 10072
gen 10073
mp 786 10014 10074
intro 10075
spec 221 1 1373
mp 220 10077 1373
* 168 1
* 17 8722
s 10080
= 10079 10081
imp 10082 89
all 10083
imp 10084 89
s 59
* 6 10086
= 10087 773
spec 10083 10086 1373
s 64
* 193 10090
* 1 1
* 1 10092
s 10093
= 10091 10094
subst 1295 5 193 1373 2304
* 6 5
s 10097
* 4306 10098
= 10099 1
+ 10092 10093
+ 10092 10101
+ 10092 10102
+ 1 10103
+ 1 10104
+ 1 10105
+ 51 10106
+ 51 10107
* 193 193
* 193 10109
s 10110
* 6 6
* 6 10112
s 10113
= 1 10114
= 10114 1
+ 10107 51
+ 771 772
+ 771 10118
+ 771 10119
+ 5 10120
+ 5 10121
+ 5 10122
+ 51 10123
+ 10124 51
= 10125 1
+ 10106 51
+ 51 10127
+ 10123 51
+ 51 10129
= 10130 216
= 10129 1
+ 51 10105
+ 1 10133
spec 2517 10105 2519
+ 10105 51
+ 1 10136
+ 10122 51
+ 5 10138
= 10139 8
= 10138 1
+ 51 10104
+ 1 10142
spec 2517 10104 2519
+ 10104 51
+ 1 10145
+ 10121 51
+ 5 10147
= 10148 8
= 10147 1
+ 51 10103
+ 1 10151
spec 2517 10103 2519
+ 10103 51
+ 1 10154
+ 10120 51
+ 5 10156
= 10157 8
= 10156 1
+ 51 10102
+ 10092 10160
+ 771 216
+ 771 1
+ 51 10163
= 10162 10164
+ 8722 8
+ 8722 1
+ 5 10167
= 10166 10168
all 10169
spec 34 10092 1373
spec 10170 51 10171
spec 10165 10102 10172
+ 10102 51
+ 10092 10174
+ 10119 51
+ 771 10176
= 10177 10163
= 10176 1
+ 51 10101
+ 10092 10180
spec 10165 10101 10172
+ 10101 51
+ 10092 10183
+ 10118 51
+ 771 10185
= 10186 10163
= 10185 1
+ 51 10093
+ 10092 10189
spec 10165 10093 10172
+ 10093 51
+ 10092 10192
+ 772 51
+ 771 10194
= 10195 10163
+ 772 1
+ 1 772
= 10197 10198
spec 15 10093 1373
spec 10199 51 10200
refl 10193
law 10202
subst 10196 10192 10189 10201 10203
+ 10118 1
+ 771 10197
= 10205 10206
+ 8722 5
+ 10208 1
= 10209 10166
all 10210
spec 23 10092 1373
spec 10211 10093 10212
spec 10207 51 10213
subst 10188 10193 10190 10204 10214
subst 10188 10190 10180 10191 10215
refl 10184
law 10217
subst 10187 10183 10180 10216 10218
+ 10119 1
+ 771 10205
= 10220 10221
spec 10211 10101 10212
spec 10222 51 10223
subst 10179 10184 10181 10219 10224
subst 10179 10181 10160 10182 10225
refl 10175
law 10227
subst 10178 10174 10160 10226 10228
+ 10120 1
+ 771 10220
= 10230 10231
spec 10211 10102 10212
spec 10232 51 10233
subst 10159 10175 10161 10229 10234
subst 10159 10161 10151 10173 10235
refl 10155
law 10237
subst 10158 10154 10151 10236 10238
+ 10121 1
+ 5 10230
= 10240 10241
spec 22 10103 2533
spec 10242 51 10243
subst 10150 10155 10152 10239 10244
subst 10150 10152 10142 10153 10245
refl 10146
law 10247
subst 10149 10145 10142 10246 10248
+ 10122 1
+ 5 10240
= 10250 10251
spec 22 10104 2533
spec 10252 51 10253
subst 10141 10146 10143 10249 10254
subst 10141 10143 10133 10144 10255
refl 10137
law 10257
subst 10140 10136 10133 10256 10258
+ 10123 1
+ 5 10250
= 10260 10261
spec 22 10105 2533
spec 10262 51 10263
subst 10132 10137 10134 10259 10264
subst 10132 10134 10107 10135 10265
refl 10128
law 10267
subst 10131 10127 10107 10266 10268
+ 10124 1
+ 51 10260
= 10270 10271
spec 2864 10106 2865
spec 10272 51 10273
subst 10126 10128 10108 10269 10274
s 10107
= 1 10125
+ 10107 0
s 10278
+ 10124 0
s 10280
= 10281 193
add0 10107
law 10283
refl 10279
law 10285
subst 10282 10278 10107 10284 10286
addS 10107 0
law 10288
subst 10126 10279 10276 10287 10289
refl 10117
law 10291
subst 10277 10117 10276 10290 10292
= 10114 193
= 10113 1
+ 1 10092
+ 1 10296
+ 51 10297
* 216 10298
+ 5 771
+ 5 10300
+ 51 10301
* 1597 10302
= 10303 1
+ 1 10102
+ 10298 10305
+ 5 10119
+ 10302 10307
= 10308 1
+ 10297 10305
+ 51 10310
+ 10301 10307
+ 51 10312
= 10313 216
= 10312 1
+ 10296 10305
+ 1 10316
+ 10300 10307
+ 5 10318
= 10319 8
= 10318 1
+ 10092 10305
+ 1 10322
+ 771 10307
+ 5 10324
= 10325 8
+ 771 8
+ 5 10163
= 10327 10328
spec 10170 1 10171
spec 10329 10102 10330
refl 10323
law 10332
subst 10326 10322 10104 10331 10333
+ 10300 1
= 10335 10328
spec 22 10092 2533
spec 10336 10305 10337
subst 10321 10323 10105 10334 10338
refl 10317
law 10340
subst 10320 10316 10105 10339 10341
+ 10301 1
+ 5 10335
= 10343 10344
spec 22 10296 2533
spec 10345 10305 10346
subst 10315 10317 10106 10342 10347
refl 10311
law 10349
subst 10314 10310 10106 10348 10350
+ 10302 1
+ 51 10343
= 10352 10353
spec 2864 10297 2865
spec 10354 10305 10355
subst 10309 10311 10107 10351 10356
* 51 10298
* 1 10298
+ 10358 10359
* 51 10302
* 5 10302
+ 10361 10362
= 10363 1
+ 10298 10359
+ 10302 10362
= 10366 10352
= 10362 1
* 1 10297
+ 52 10369
* 5 10301
+ 6803 10371
= 10372 1
+ 1 10369
+ 5 10371
= 10375 8
= 10371 1
* 1 10296
+ 10092 10378
* 5 10300
+ 771 10380
= 10381 10163
* 5 8
+ 771 59
= 10383 10384
spec 73 1 6856
spec 10385 10092 10386
refl 10379
law 10388
subst 10382 10378 10101 10387 10389
spec 10385 10296 10386
subst 10377 10379 10102 10390 10391
refl 10374
law 10393
subst 10376 10369 10102 10392 10394
+ 1 10371
= 10372 10396
refl 10370
law 10398
subst 10397 52 1 6864 10399
subst 10373 10374 10305 10395 10400
spec 6871 10297 6872
subst 10368 10370 10305 10401 10402
refl 10365
law 10404
subst 10367 10359 10305 10403 10405
+ 1 10362
= 10363 10407
= 10361 1
* 51 10297
+ 2878 10410
* 51 10301
+ 2878 10412
= 10413 1
+ 51 10410
+ 51 10412
= 10416 216
= 10412 1
* 51 10296
+ 55 10419
* 51 10300
+ 470 10421
= 10422 1
+ 1 10419
+ 5 10421
= 10425 8
= 10421 1
* 51 10092
+ 55 10428
* 51 771
+ 470 10430
= 10431 1
+ 1 10428
+ 5 10430
= 10434 8
spec 56 10092 1373
refl 10433
law 10437
subst 10435 10428 10092 10436 10438
+ 1 10430
= 10431 10440
refl 10429
law 10442
subst 10441 55 1 2580 10443
subst 10432 10433 10296 10439 10444
spec 2897 10092 3199
subst 10427 10429 10296 10445 10446
refl 10424
law 10448
subst 10426 10419 10296 10447 10449
+ 1 10421
= 10422 10451
refl 10420
law 10453
subst 10452 55 1 2580 10454
subst 10423 10424 10297 10450 10455
spec 2897 10296 3199
subst 10418 10420 10297 10456 10457
refl 10415
law 10459
subst 10417 10410 10297 10458 10460
+ 1 10412
= 10413 10462
refl 10411
law 10464
subst 10463 2878 51 2889 10465
subst 10414 10415 10298 10461 10466
spec 2894 10297 2900
subst 10409 10411 10298 10467 10468
refl 10360
law 10470
subst 10408 10358 10298 10469 10471
subst 10364 10365 10306 10406 10472
spec 1601 1 1602
spec 1600 10298 10474
subst 10304 10360 10306 10473 10475
subst 10304 10306 10107 10357 10476
* 216 10109
* 1597 10112
= 10479 1598
= 10112 1
* 216 216
* 1597 1597
= 10483 1
+ 216 10296
spec 2863 10296 2866
* 1 216
+ 2869 10487
* 5 1597
+ 2871 10489
= 10490 1
+ 216 10487
+ 1597 10489
= 10493 2862
= 10489 1
+ 52 10092
+ 6803 771
+ 1 771
= 10497 10498
refl 10496
law 10500
subst 10499 52 1 6864 10501
spec 6871 1 6872
subst 10495 10496 10296 10502 10503
refl 10492
law 10505
subst 10494 10487 10296 10504 10506
+ 1 10489
= 10490 10508
refl 10488
law 10510
subst 10509 2869 216 2902 10511
subst 10491 10492 10485 10507 10512
spec 1600 216 10474
subst 10484 10488 10485 10513 10514
subst 10484 10485 10298 10486 10515
* 216 193
* 1597 6
= 10518 1598
refl 10517
law 10520
subst 10519 193 216 2941 10521
= 10112 2945
refl 10109
law 10524
subst 10523 193 216 2941 10525
subst 10481 10517 10482 10522 10526
subst 10481 10482 10298 10516 10527
refl 10478
law 10529
subst 10480 10109 10298 10528 10530
* 1 10112
= 10113 10532
refl 10110
law 10534
subst 10533 193 216 2941 10535
subst 10295 10478 10299 10531 10536
subst 10295 10299 10107 10477 10537
refl 10111
law 10539
subst 10294 10110 10107 10538 10540
subst 10116 10276 10117 10293 10541
subst 10116 10117 10108 10275 10542
subst 10115 10111 10108 10543 10540
+ 51 10296
* 2956 10545
+ 51 10300
* 2958 10547
= 10548 1
+ 1 10305
+ 51 10550
+ 10545 10551
+ 5 10307
+ 51 10553
+ 10547 10554
= 10555 1
+ 10296 10551
+ 51 10557
+ 10300 10554
+ 51 10559
= 10560 216
= 10559 1
+ 10092 10551
+ 1 10563
+ 771 10554
+ 5 10565
= 10566 8
= 10565 1
+ 10092 10550
+ 51 10569
+ 771 10553
+ 51 10571
= 10572 216
= 10571 1
spec 10329 10305 10330
subst 10574 10323 10105 10334 10575
refl 10570
law 10577
subst 10573 10569 10105 10576 10578
spec 10165 10550 10172
subst 10568 10570 10133 10579 10580
refl 10564
law 10582
subst 10567 10563 10133 10581 10583
spec 10336 10551 10337
subst 10562 10564 10134 10584 10585
subst 10562 10134 10107 10135 10586
refl 10558
law 10588
subst 10561 10557 10107 10587 10589
+ 10547 1
+ 51 10335
= 10591 10592
spec 2864 10296 2865
spec 10593 10551 10594
subst 10556 10558 10108 10590 10595
* 51 10545
* 216 10545
+ 10597 10598
* 51 10547
* 1597 10547
+ 10600 10601
= 10602 1
+ 10545 10598
+ 10547 10601
= 10605 10591
= 10601 1
+ 1 10101
+ 10545 10608
+ 5 10118
+ 10547 10610
= 10611 1
+ 10296 10608
+ 51 10613
+ 10300 10610
+ 51 10615
= 10616 216
= 10615 1
+ 10092 10608
+ 1 10619
+ 771 10610
+ 5 10621
= 10622 8
spec 10329 10101 10330
refl 10620
law 10625
subst 10623 10619 10305 10624 10626
spec 10336 10608 10337
subst 10618 10620 10550 10627 10628
refl 10614
law 10630
subst 10617 10613 10550 10629 10631
spec 10593 10608 10594
subst 10612 10614 10551 10632 10633
* 1 10545
+ 10597 10635
* 5 10547
+ 10600 10637
= 10638 1
+ 10545 10635
+ 10547 10637
= 10641 10591
= 10637 1
+ 52 10378
+ 6803 10380
= 10645 1
+ 1 10378
+ 5 10380
= 10648 8
refl 10647
law 10650
subst 10649 10378 10101 10387 10651
+ 1 10380
= 10645 10653
refl 10644
law 10655
subst 10654 52 1 6864 10656
subst 10646 10647 10608 10652 10657
spec 6871 10296 6872
subst 10643 10644 10608 10658 10659
refl 10640
law 10661
subst 10642 10635 10608 10660 10662
+ 1 10637
= 10638 10664
= 10600 1
+ 2878 10419
+ 2878 10421
= 10668 1
+ 51 10419
+ 51 10421
= 10671 216
refl 10670
law 10673
subst 10672 10419 10296 10447 10674
= 10668 10451
refl 10667
law 10677
subst 10676 2878 51 2889 10678
subst 10669 10670 10545 10675 10679
spec 2894 10296 2900
subst 10666 10667 10545 10680 10681
refl 10636
law 10683
subst 10665 10597 10545 10682 10684
subst 10639 10640 10609 10663 10685
spec 1600 10545 10474
subst 10607 10636 10609 10686 10687
subst 10607 10609 10551 10634 10688
refl 10604
law 10690
subst 10606 10598 10551 10689 10691
+ 1 10601
= 10602 10693
refl 10599
law 10695
subst 10694 10597 10545 10682 10696
subst 10603 10604 10552 10692 10697
* 2958 1
+ 55 1598
= 10699 10700
spec 1601 216 1602
spec 10701 10545 10702
subst 10549 10599 10552 10698 10703
subst 10549 10552 10108 10596 10704
* 193 1
s 10706
* 2956 10707
* 2958 10098
= 10709 10699
= 10098 1
+ 10296 51
+ 10300 51
= 10713 1
+ 51 10092
+ 1 10715
spec 2517 10092 2519
+ 10092 51
+ 1 10718
+ 771 51
+ 5 10720
= 10721 8
= 10163 10498
spec 15 10092 1373
spec 10723 51 10724
refl 10719
law 10726
subst 10722 10718 10715 10725 10727
spec 10336 51 10337
subst 10714 10719 10716 10728 10729
subst 10714 10716 10545 10717 10730
s 10296
= 1 10713
+ 10296 0
s 10734
+ 10300 0
s 10736
= 10737 193
add0 10296
law 10739
refl 10735
law 10741
subst 10738 10734 10296 10740 10742
addS 10296 0
law 10744
subst 10714 10735 10732 10743 10745
refl 10712
law 10747
subst 10733 10712 10732 10746 10748
= 10098 193
= 10097 1
* 216 1
* 1597 5
= 10753 1
+ 55 10092
+ 470 771
= 10756 10498
refl 10755
law 10758
subst 10757 55 1 2580 10759
spec 1600 1 10474
subst 10754 10755 10296 10760 10761
= 10097 64
refl 10706
law 10764
subst 10763 193 216 2941 10765
subst 10751 10752 10296 10762 10766
refl 10707
law 10768
subst 10750 10706 10296 10767 10769
subst 10711 10732 10712 10749 10770
subst 10711 10712 10545 10731 10771
refl 10708
law 10773
subst 10710 10707 10545 10772 10774
* 1 10098
= 10099 10776
s 193
= 4306 1
+ 216 51
+ 1597 51
= 10781 1
spec 2863 51 2866
subst 10782 2969 2956 2974 10783
s 216
= 1 10781
+ 216 0
s 10787
+ 1597 0
s 10789
= 10790 193
add0 216
law 10792
refl 10788
law 10794
subst 10791 10787 216 10793 10795
addS 216 0
law 10797
subst 10782 10788 10785 10796 10798
refl 10780
law 10800
subst 10786 10780 10785 10799 10801
= 4306 193
refl 10778
law 10804
subst 10803 193 216 2941 10805
subst 10779 10785 10780 10802 10806
subst 10779 10780 2956 10784 10807
* 10778 10707
refl 10809
law 10810
subst 10777 10778 2956 10808 10811
subst 10100 10708 10546 10775 10812
subst 10100 10546 10108 10705 10813
subst 10100 10108 10111 10544 10814
subst 10095 193 5 10096 10815
mp 10088 10089 10816
intro 10817
mp 10085 1373 10818
intro 10819
gen 10820
mp 196 10078 10821
intro 10822
dne 10823
intro 10824
gen 10825
mp 779 10076 10826
intro 10827
= 8 253
imp 10829 89
all 10830
imp 10831 89
imp 10832 756
imp 220 10833
all 10834
imp 10835 760
imp 10836 89
imp 10837 89
imp 220 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 768 10843
all 10844
= 8 0
imp 10846 89
all 10847
imp 10848 89
imp 10849 756
imp 220 10850
all 10851
imp 10852 200
imp 10853 89
imp 10854 89
imp 220 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
ind 768
= 59 168
imp 10862 89
all 10863
imp 10864 89
imp 10849 10865
imp 220 10866
all 10867
imp 102 89
imp 10868 10869
imp 10870 89
imp 10871 89
imp 544 10872
imp 10873 89
spec 10858 193 1373
mp 544 1373 9282
= 216 0
imp 10877 89
all 10878
imp 10879 89
spec 181 0 1373
spec 3391 1 3392
spec 3390 0 10882
mp 220 10883 1373
mp 10849 10884 1373
mp 10880 10881 10885
intro 10886
dne 10887
intro 10888
intro 10889
gen 10890
mp 10868 1373 10891
mp 102 10892 6085
intro 10893
mp 10871 10876 10894
intro 10895
mp 10874 10875 10896
intro 10897
mp 10860 10861 10898
= 8 230
imp 10900 89
all 10901
imp 10902 89
imp 10903 756
imp 220 10904
all 10905
imp 962 89
imp 10906 10907
imp 10908 89
imp 10909 89
imp 220 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
* 5 168
= 216 10916
imp 10917 89
all 10918
imp 10919 89
* 17 253
= 59 10921
imp 10922 89
all 10923
imp 10924 89
imp 10832 10925
imp 220 10926
all 10927
= 113 10916
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10928 10933
imp 10934 89
imp 10935 89
imp 10920 10936
imp 10937 89
spec 10913 2945 1373
spec 724 6 2306
mp 220 10940 1373
spec 544 5 1373
mp 3386 10941 10942
mp 10920 1373 10943
= 1 168
imp 10945 89
= 70 112
imp 10947 89
all 10948
imp 10949 89
= 70 148
imp 10951 89
all 10952
imp 10953 89
imp 10950 10954
spec 737 1 1373
spec 736 5 10956
spec 10955 168 10957
imp 794 842
imp 220 10959
spec 10960 1 1373
mp 220 10961 1373
spec 739 17 8604
spec 209 168 8602
mp 10832 10964 1373
mp 10946 10965 1373
mp 390 10963 10966
mp 752 10962 10967
mp 756 10958 10968
mp 10925 1373 10969
intro 10970
= 64 10916
spec 10923 5 1373
= 3328 10921
subst 1236 1 168 1373 2173
* 1 253
= 378 10976
spec 66 168 1373
spec 10977 5 10978
subst 10974 168 1 10975 10979
mp 10972 10973 10980
intro 10981
mp 10925 1373 10982
intro 10983
mp 10946 10971 10984
intro 10985
dne 10986
intro 10987
intro 10988
gen 10989
mp 10928 1373 10990
= 8 10916
imp 10992 89
all 10993
imp 10994 89
spec 5195 1 5196
spec 6261 2945 10996
mp 121 10997 1373
spec 747 1 1373
spec 746 6 10999
mp 3386 11000 10942
mp 10995 10998 11001
mp 10932 10991 11002
intro 11003
mp 10935 10944 11004
intro 11005
mp 10938 10939 11006
intro 11007
intro 11008
mp 121 1373 1373
intro 11010
intro 11011
mp 761 1373 11012
intro 11013
dne 11014
mp 121 11009 11015
intro 11016
mp 759 1373 1373
intro 11018
intro 11019
mp 761 1373 11020
intro 11021
dne 11022
mp 759 11017 11023
intro 11024
mp 762 1373 1373
intro 11026
intro 11027
mp 764 1373 11028
intro 11029
dne 11030
mp 762 11025 11031
intro 11032
mp 764 1373 5376
intro 11034
dne 11035
mp 220 11033 11036
intro 11037
mp 765 11038 1373
mp 10915 1373 11039
intro 11040
gen 11041
mp 767 1373 11042
intro 11043
dne 11044
intro 11045
gen 11046
mp 10845 10899 11047
gen 11048
mp 770 10828 11049
intro 11050
+ 1631 1
= 11052 69
imp 11053 89
all 11054
imp 11055 89
= 25 1631
imp 11057 89
all 11058
imp 11059 89
= 113 1633
imp 11061 89
all 11062
imp 11063 89
+ 1633 1
= 11065 5
imp 11066 89
all 11067
imp 11068 89
imp 11069 121
imp 11064 11070
spec 6262 6803 6263
spec 11071 59 11072
= 5 6803
imp 276 121
spec 110 5 1373
spec 11075 6803 11076
= 1 1631
refl 6803
law 11079
subst 11078 6803 5 6828 11080
mp 11074 11077 11081
mp 11060 11073 11082
= 11065 148
imp 11084 89
all 11085
imp 11086 89
imp 220 11087
imp 8420 11088
= 147 269
imp 11090 89
all 11091
imp 11092 89
imp 108 11093
imp 6312 11094
all 11095
= 2784 112
imp 11097 89
all 11098
imp 11099 89
* 232 17
+ 11101 1
= 11102 148
imp 11103 89
all 11104
imp 11105 89
imp 108 11106
imp 11100 11107
all 11108
all 11109
spec 157 5 1373
spec 11110 5 11111
spec 11096 51 11112
spec 11089 1 11113
mp 5411 11114 5413
mp 220 11115 1373
mp 11056 11083 11116
intro 11117
gen 11118
gen 11119
mp 748 11051 11120
intro 11121
+ 9318 1
= 11123 2922
imp 11124 89
all 11125
imp 11126 89
= 7510 18
imp 11128 89
all 11129
imp 11130 89
imp 11131 6259
all 11132
spec 166 5 1373
spec 11133 1 11134
spec 164 51 11135
= 169 2922
imp 11137 89
all 11138
imp 11139 89
= 11123 168
imp 11141 89
all 11142
imp 11143 89
+ 2542 1
= 11145 253
imp 11146 89
all 11147
imp 11148 89
= 11145 5
imp 11150 89
all 11151
imp 11152 89
imp 4044 11153
imp 11149 11154
+ 2547 1
= 11156 17
imp 11157 89
all 11158
imp 11159 89
= 11156 5
imp 11161 89
all 11162
imp 11163 89
imp 108 11164
imp 11160 11165
all 11166
spec 125 2922 1373
spec 11167 6 11168
spec 11155 2919 11169
= 2922 6
imp 9320 11153
spec 110 2922 1373
spec 11172 6 11173
refl 6
law 11175
subst 10945 6 1597 9335 11176
subst 9320 1597 6 11177 9317
mp 11171 11174 11178
mp 11144 11170 11179
= 7 2922
imp 11181 89
all 11182
imp 11183 89
= 254 168
imp 11185 89
all 11186
imp 11187 89
imp 186 4044
imp 11188 11189
spec 5474 193 5475
spec 11190 2919 11191
mp 173 11192 1373
= 193 2919
imp 2918 186
spec 110 193 1373
spec 11195 2919 11196
subst 2923 2919 216 2921 2939
subst 2918 216 2919 11198 2941
mp 11194 11197 11199
mp 11184 11193 11200
mp 11140 11180 11201
mp 11127 11136 11202
intro 11203
gen 11204
gen 11205
mp 741 11122 11206
intro 11207
= 1653 342
imp 11209 89
all 11210
imp 11211 89
* 112 64
= 11213 69
spec 11210 64 1373
* 127 3080
= 11216 1
* 299 5
* 269 17
= 11219 3328
refl 11218
law 11221
subst 11220 299 17 1373 11222
= 1 11219
spec 8115 1 8116
spec 7663 5 11225
subst 11224 11218 11213 11226 11222
subst 11217 11218 69 11223 11227
mp 11214 11215 11228
intro 11229
mp 11212 1373 11230
intro 11231
gen 11232
mp 729 1373 11233
intro 11234
dne 11235
intro 11236
gen 11237
gen 11238
gen 11239
mp 738 11208 11240
intro 11241
+ 2878 1
= 11243 69
imp 11244 89
all 11245
imp 11246 89
= 216 2878
imp 11248 89
all 11249
imp 11250 89
= 11243 5
imp 11252 89
all 11253
imp 11254 89
imp 11255 220
imp 11251 11256
spec 3391 2878 3392
spec 11257 59 11258
= 51 2878
= 51 1
imp 11261 220
spec 110 51 1373
spec 11262 2878 11263
= 1 2878
refl 2878
law 11266
subst 11265 2878 51 2889 11267
mp 11260 11264 11268
mp 11251 11259 11269
= 11243 148
imp 11271 89
all 11272
imp 11273 89
imp 220 11274
imp 294 11275
= 6331 269
imp 11277 89
all 11278
imp 11279 89
imp 108 11280
imp 790 11281
all 11282
spec 6346 5 6347
spec 11283 51 11284
spec 11276 1 11285
mp 718 11286 1373
mp 220 11287 1373
mp 11247 11270 11288
intro 11289
intro 11290
gen 11291
gen 11292
mp 726 11242 11293
intro 11294
= 231 1135
imp 11296 89
all 11297
imp 11298 89
+ 1140 127
= 17 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11299 11305
imp 11306 89
imp 11307 89
imp 1132 11308
imp 11309 89
imp 11310 89
imp 484 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 1160 104
imp 11319 11320
all 11321
all 11322
imp 712 11323
all 11324
= 231 471
imp 11326 89
all 11327
imp 11328 89
+ 476 127
= 17 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11329 11335
imp 11336 89
imp 11337 89
imp 2156 11338
imp 11339 89
imp 11340 89
imp 484 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 2167 104
imp 11349 11350
all 11351
all 11352
ind 712
imp 488 642
all 11355
all 11356
imp 11357 525
imp 11358 89
imp 11359 89
imp 484 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 537
spec 539 17 1373
spec 11369 1 11370
mp 2167 11371 1373
subst 1236 1 51 11372 2173
spec 11369 5 11370
mp 11349 11374 1373
subst 276 51 1 11373 11375
intro 11376
intro 11377
gen 11378
gen 11379
mp 11353 11354 11380
= 17 2230
imp 11382 89
imp 2229 11383
imp 11384 89
imp 11385 89
all 11386
imp 5228 2268
all 11388
all 11389
= 254 5211
imp 11391 89
all 11392
imp 11393 89
+ 5216 112
= 17 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 11394 11400
imp 11401 89
imp 11402 89
imp 11390 11403
imp 11404 89
imp 11405 89
imp 484 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 2285
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 3512 11419
imp 3672 610
imp 11421 89
imp 11422 89
imp 484 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
= 5 6973
imp 11432 89
imp 3618 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11431 11438
all 11439
spec 683 112 1373
spec 11440 17 11441
spec 11420 5 11442
mp 11319 11443 1373
= 17 2283
imp 11445 89
imp 11414 11446
imp 11447 89
imp 11448 89
all 11449
imp 4090 3593
all 11451
all 11452
* 1692 5
s 11454
= 254 11455
imp 11456 89
all 11457
imp 11458 89
* 1 11455
+ 11460 112
= 17 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11459 11466
imp 11467 89
imp 11468 89
imp 11453 11469
imp 11470 89
imp 11471 89
imp 484 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 11433
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 3574 11485
imp 573 3593
all 11487
all 11488
imp 11489 610
imp 11490 89
imp 11491 89
imp 484 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
* 5 1766
s 11501
+ 11502 1
= 11503 495
imp 11504 89
all 11505
imp 11506 89
+ 500 11501
= 127 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11507 11513
imp 11514 89
imp 419 11515
imp 625 11516
all 11517
all 11518
imp 11519 661
imp 11520 89
imp 11521 89
imp 484 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
= 5 9483
imp 11531 89
imp 11530 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11500 11537
all 11538
spec 683 127 1373
spec 11539 112 11540
spec 11486 5 11541
mp 3488 11542 1373
= 112 17
= 6655 1
mp 11445 1373 1373
intro 11546
intro 11547
mp 11447 1373 11548
intro 11549
dne 11550
subst 312 17 2283 11551 3407
= 6655 6973
= 231 5211
imp 11554 89
all 11555
imp 11556 89
+ 5216 127
= 17 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 11557 11563
imp 11564 89
imp 11565 89
imp 11390 11566
imp 11567 89
imp 11568 89
imp 484 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
= 1278 11455
imp 11578 89
all 11579
imp 11580 89
+ 11460 232
= 17 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 11589 89
imp 11453 11590
imp 11591 89
imp 11592 89
imp 484 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11480 276
imp 11601 11602
= 169 1516
imp 11604 89
all 11605
imp 11606 89
imp 11607 11516
all 11608
all 11609
* 3515 5
s 11611
= 231 11612
imp 11613 89
all 11614
imp 11615 89
* 1 11612
+ 11617 127
= 17 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11616 11623
imp 11624 89
imp 11625 89
imp 11610 11626
imp 11627 89
imp 11628 89
imp 484 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
= 254 11612
imp 11638 89
all 11639
imp 11640 89
+ 11617 112
= 17 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11641 11647
imp 11648 89
imp 11649 89
imp 11610 11650
imp 11651 89
imp 11652 89
imp 484 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 104
imp 11637 11662
all 11663
spec 11664 5 1373
spec 11603 1 11665
= 112 6637
imp 11667 89
imp 11577 11668
mp 11577 1373 1373
intro 11670
intro 11671
mp 11669 1373 11672
intro 11673
dne 11674
mp 11577 11666 11675
mp 11414 1373 1373
intro 11677
intro 11678
mp 11447 1373 11679
intro 11680
dne 11681
mp 11414 11676 11682
refl 6637
law 11684
subst 11553 5 1 11683 11685
subst 11545 2283 17 11552 11686
mp 11667 1373 1373
intro 11688
intro 11689
mp 11669 1373 11690
intro 11691
dne 11692
subst 1308 6637 17 11687 11693
mp 11544 1373 11694
intro 11695
gen 11696
mp 11450 11543 11697
intro 11698
dne 11699
mp 37 1373 11700
intro 11701
gen 11702
mp 11387 11444 11703
intro 11704
dne 11705
intro 11706
intro 11707
gen 11708
gen 11709
intro 11710
gen 11711
mp 11325 11381 11712
gen 11713
mp 714 11295 11714
intro 11715
imp 11387 89
= 112 2283
imp 11718 89
imp 11414 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
s 9947
= 7 11725
imp 11726 89
all 11727
imp 11728 89
* 1 11725
+ 11730 5
= 112 11731
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 11729 11736
imp 11737 89
imp 11738 89
all 11739
imp 3886 89
all 11741
imp 11742 89
all 11743
spec 567 5 1373
spec 11744 1 11745
spec 565 112 11746
= 127 6973
imp 11748 89
imp 11480 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
spec 11752 1 1373
= 127 477
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 475 11760
imp 11761 89
= 489 412
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 410 11767
imp 11768 89
= 489 2191
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
imp 2190 11774
imp 11775 89
imp 11769 11776
imp 2183 11777
all 11778
all 11779
= 169 2204
imp 11781 89
all 11782
imp 11783 89
+ 2209 17
= 127 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11784 11790
imp 11791 89
imp 11792 89
imp 11780 11793
imp 11794 89
imp 11795 89
imp 11762 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
spec 11412 17 1373
= 469 3953
imp 11803 89
all 11804
imp 11805 89
+ 3958 51
= 112 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11806 11812
imp 11813 89
* 493 127
s 11815
= 629 11816
imp 11817 89
all 11818
imp 11819 89
* 1 11816
+ 11821 627
= 232 11822
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 11820 11827
imp 11828 89
imp 1068 11829
imp 625 11830
all 11831
all 11832
imp 11833 11739
imp 11834 89
imp 11835 89
imp 11814 11836
imp 11837 89
spec 11799 5 1373
mp 11814 1373 1373
= 254 1692
imp 11841 89
all 11842
imp 11843 89
* 3997 232
s 11845
= 2186 11846
imp 11847 89
all 11848
imp 11849 89
* 1 11846
+ 11851 2184
= 489 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11850 11857
imp 11858 89
imp 4716 11859
imp 11844 11860
* 493 489
s 11862
= 2255 11863
imp 11864 89
all 11865
imp 11866 89
* 1 11863
+ 11868 2253
= 574 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11867 11874
imp 11875 89
imp 929 11876
imp 3519 11877
all 11878
spec 11879 5 1373
spec 11861 1 11880
= 4943 1125
imp 11882 89
all 11883
imp 11884 89
imp 4962 4044
imp 5255 11886
spec 5474 489 5475
spec 11887 569 11888
mp 625 11889 1373
spec 102 489 1373
mp 11885 11890 11891
mp 1129 11881 11892
mp 1068 11893 1373
intro 11894
intro 11895
gen 11896
gen 11897
mp 11833 1373 11898
mp 11738 11899 1373
intro 11900
mp 11835 11840 11901
intro 11902
mp 11838 11839 11903
intro 11904
mp 11801 11802 11905
intro 11906
mp 11414 1373 11907
* 1133 17
s 11909
= 492 11910
imp 11911 89
all 11912
imp 11913 89
* 1 11910
+ 11915 490
= 112 11916
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 11914 11921
imp 11922 89
= 231 11910
imp 11924 89
all 11925
imp 11926 89
+ 11915 127
= 112 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 11927 11933
imp 11934 89
* 3461 112
s 11936
= 1278 11937
imp 11938 89
all 11939
imp 11940 89
* 1 11937
+ 11942 232
= 127 11943
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11941 11948
imp 11949 89
= 7 11937
imp 11951 89
all 11952
imp 11953 89
+ 11942 5
= 127 11955
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
imp 11954 11960
imp 11961 89
imp 11962 1308
imp 11950 11963
* 3523 127
s 11965
= 169 11966
imp 11967 89
all 11968
imp 11969 89
* 1 11966
+ 11971 17
= 232 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11970 11977
imp 11978 89
= 7 11966
imp 11980 89
all 11981
imp 11982 89
+ 11971 5
= 232 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11983 11989
imp 11990 89
imp 11991 104
imp 11979 11992
all 11993
imp 4716 104
imp 4704 11995
all 11996
all 11997
= 574 441
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 439 12003
imp 12004 89
= 574 453
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
imp 452 12010
imp 12011 89
imp 12012 104
imp 12005 12013
all 12014
all 12015
all 12016
spec 466 17 1373
spec 12017 5 12018
spec 11998 230 12019
spec 11994 112 12020
spec 11964 2283 12021
mp 11935 12022 1373
= 1278 233
imp 12024 89
all 12025
imp 12026 89
= 1765 569
imp 12028 89
all 12029
imp 12030 89
* 569 112
s 12032
= 7 12033
imp 12034 89
all 12035
imp 12036 89
* 1 12033
+ 12038 5
= 127 12039
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 12037 12044
imp 12045 89
= 577 11937
imp 12047 89
all 12048
imp 12049 89
+ 11942 575
= 127 12051
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
imp 12050 12056
imp 12057 89
imp 12046 12058
imp 12031 12059
imp 1129 11830
all 12061
spec 12062 127 1373
spec 12060 1 12063
spec 92 230 1373
mp 12027 12064 12065
mp 11738 12066 1373
mp 11923 12023 12067
mp 11718 11908 12068
intro 12069
mp 11721 11755 12070
intro 12071
mp 11754 1373 12072
intro 12073
gen 12074
mp 11740 11747 12075
intro 12076
dne 12077
intro 12078
mp 609 1373 1373
intro 12080
intro 12081
mp 611 1373 12082
intro 12083
dne 12084
mp 609 12079 12085
intro 12086
mp 593 1373 1373
intro 12088
intro 12089
mp 611 1373 12090
intro 12091
dne 12092
mp 593 12087 12093
intro 12094
mp 612 1373 1373
intro 12096
intro 12097
mp 614 1373 12098
intro 12099
dne 12100
mp 612 12095 12101
intro 12102
mp 614 1373 4606
intro 12104
dne 12105
mp 484 12103 12106
intro 12107
mp 615 12108 1373
mp 11724 1373 12109
intro 12110
gen 12111
mp 617 1373 12112
intro 12113
dne 12114
mp 11717 1373 12115
intro 12116
gen 12117
mp 620 1373 12118
intro 12119
dne 12120
intro 12121
gen 12122
gen 12123
gen 12124
mp 684 11716 12125
intro 12126
imp 428 89
all 12128
+ 877 5
= 12130 17
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 452 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
* 193 5
spec 556 12141 1373
spec 12140 17 12142
imp 460 89
all 12144
imp 12145 89
spec 12144 1 1373
= 12130 232
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 452 12152
imp 12153 89
imp 12154 460
* 807 1
+ 12156 5
= 12157 489
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 3745 12162
imp 12163 89
imp 12164 3754
all 12165
= 421 574
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 410 12171
imp 12172 89
= 574 412
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 410 12178
imp 12179 89
imp 12173 12180
all 12181
all 12182
spec 561 112 1373
spec 12183 17 12184
spec 12166 5 12185
spec 12155 1 12186
mp 428 12187 1373
mp 419 12147 12188
intro 12189
mp 12146 1373 12190
intro 12191
gen 12192
mp 12129 12143 12193
intro 12194
dne 12195
gen 12196
gen 12197
gen 12198
mp 568 12127 12199
intro 12200
mp 410 1373 1373
intro 12202
intro 12203
mp 427 1373 12204
intro 12205
dne 12206
mp 410 1373 12207
mp 425 1373 1373
intro 12209
intro 12210
mp 427 1373 12211
intro 12212
dne 12213
spec 443 1 1373
+ 6196 17
= 12216 42
= 877 440
spec 66 406 1373
spec 12218 1 12219
refl 421
law 12221
subst 12217 420 411 12220 12222
= 1 12216
subst 12224 421 127 1373 12222
subst 1469 421 412 12223 12225
mp 413 12215 12226
intro 12227
mp 445 1373 12228
intro 12229
gen 12230
mp 424 12214 12231
intro 12232
dne 12233
mp 416 12208 12234
intro 12235
intro 12236
gen 12237
gen 12238
gen 12239
gen 12240
mp 562 12201 12241
intro 12242
= 391 168
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 390 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 555 12253
all 12254
= 7 168
imp 12256 89
all 12257
imp 12258 89
+ 10079 5
= 12260 0
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 12259 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
ind 555
+ 58 0
= 12272 0
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 544 12277
imp 12278 89
spec 12268 0 1373
* 193 0
+ 12281 0
= 12282 0
spec 12274 0 1373
* 6 0
+ 12285 0
= 12286 1
mul0 193
law 12288
add0 12281
law 12290
subst 12287 12281 0 12289 12291
mp 12283 12284 12292
intro 12293
mp 12276 10876 12294
intro 12295
mp 12279 12280 12296
intro 12297
mp 12270 12271 12298
+ 241 5
= 12300 253
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 8398 12305
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
mp 549 1373 1373
intro 12311
intro 12312
mp 551 1373 12313
intro 12314
dne 12315
+ 9472 5
= 12317 230
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 8485 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
= 6 253
imp 12328 89
= 3992 230
imp 12330 89
all 12331
imp 12332 89
+ 241 168
= 12334 253
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 12333 12339
imp 12340 89
spec 12325 6 1373
imp 9316 89
= 3998 5
imp 12344 89
all 12345
imp 12346 89
imp 12343 12347
imp 4044 12348
spec 210 6 1373
spec 12349 253 12350
mp 5419 12351 1373
mp 12329 12352 1373
mp 12333 1373 12353
+ 378 6
= 12355 168
spec 12336 1 1373
+ 238 168
= 12358 1
s 391
+ 238 17
s 12361
= 12362 193
refl 12360
law 12364
subst 12363 391 17 1373 12365
addS 378 5
law 12367
subst 12359 12360 168 12366 12368
mp 12356 12357 12369
intro 12370
mp 12338 12354 12371
intro 12372
mp 12341 12342 12373
intro 12374
mp 12327 1373 12375
intro 12376
+ 241 0
= 12378 253
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 6320 12383
imp 12384 89
spec 12325 0 1373
spec 544 112 1373
mp 6320 1373 12387
* 253 193
+ 12389 0
= 12390 168
spec 12380 193 1373
* 230 6
+ 12393 0
= 12394 1
+ 378 253
+ 238 230
= 12397 1
+ 64 1
+ 64 168
= 12399 12400
= 1 230
subst 10945 6 253 1373 11176
refl 253
law 12404
subst 12402 253 6 12403 12405
+ 58 6
refl 12407
law 12408
subst 12401 6 253 12406 12409
subst 12398 12355 168 12369 12410
mulS 253 1
law 12412
add0 12389
law 12414
subst 12395 12389 12396 12413 12415
subst 12395 12396 168 12411 12416
mp 12391 12392 12417
intro 12418
mp 12382 12388 12419
intro 12420
mp 12385 12386 12421
intro 12422
mp 12327 1373 12423
intro 12424
mp 12329 12377 12425
intro 12426
dne 12427
mp 12327 1373 12428
intro 12429
gen 12430
mp 548 12316 12431
intro 12432
dne 12433
intro 12434
mp 390 1373 1373
intro 12436
intro 12437
mp 551 1373 12438
intro 12439
dne 12440
mp 390 12435 12441
mp 12310 1373 12442
intro 12443
gen 12444
mp 554 1373 12445
intro 12446
dne 12447
intro 12448
gen 12449
mp 12255 12299 12450
gen 12451
mp 557 12243 12452
intro 12453
gen 3399
mp 545 12454 12455
intro 12456
= 5 51
= 17 51
= 231 3953
imp 12460 89
all 12461
imp 12462 89
+ 3958 127
= 112 12464
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 12463 12469
imp 12470 89
= 112 1
imp 3966 12472
imp 12471 12473
= 169 3916
imp 12475 89
all 12476
imp 12477 89
+ 3921 17
= 127 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12478 12484
imp 12485 89
= 7 3916
imp 12487 89
all 12488
imp 12489 89
+ 3921 5
= 127 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12490 12496
imp 12497 89
imp 12498 104
imp 12486 12499
all 12500
= 489 441
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 439 12506
imp 12507 89
= 489 453
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
imp 452 12513
imp 12514 89
imp 12515 104
imp 12508 12516
all 12517
all 12518
all 12519
spec 466 5 1373
spec 12520 1 12521
spec 464 0 12522
spec 12501 17 12523
spec 12474 51 12524
mp 524 12525 1373
mp 484 12526 1373
intro 12527
mp 524 1373 1373
intro 12529
intro 12530
mp 526 1373 12531
intro 12532
dne 12533
mp 524 12528 12534
intro 12535
mp 512 1373 1373
intro 12537
intro 12538
mp 526 1373 12539
intro 12540
dne 12541
mp 512 12536 12542
intro 12543
mp 527 1373 1373
intro 12545
intro 12546
mp 529 1373 12547
intro 12548
dne 12549
mp 527 12544 12550
intro 12551
mp 529 1373 4606
intro 12553
dne 12554
mp 484 12552 12555
intro 12556
mp 530 12557 1373
mp 12459 1373 12558
intro 12559
gen 12560
mp 532 1373 12561
intro 12562
dne 12563
mp 12458 1373 12564
intro 12565
gen 12566
mp 535 1373 12567
intro 12568
dne 12569
intro 12570
gen 12571
gen 12572
mp 540 12457 12573
intro 12574
+ 877 17
= 12576 232
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
imp 439 12581
imp 12582 89
+ 6373 112
= 12584 489
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 6177 12589
imp 12590 89
= 7 5531
imp 12592 89
all 12593
imp 12594 89
+ 6373 5
= 12596 489
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 12595 12601
imp 12602 89
imp 12603 276
imp 12591 12604
+ 6385 17
= 12606 574
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 5570 12611
imp 12612 89
= 7 5566
imp 12614 89
all 12615
imp 12616 89
+ 6385 5
= 12618 574
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 12617 12623
imp 12624 89
imp 12625 104
imp 12613 12626
all 12627
= 379 626
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
imp 377 12633
imp 12634 89
= 391 626
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 390 12640
imp 12641 89
imp 12642 104
imp 12635 12643
all 12644
all 12645
spec 403 127 1373
spec 12646 405 12647
spec 12628 5 12648
spec 12605 1 12649
+ 5536 5
= 489 12651
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
imp 12595 12656
imp 12657 89
imp 12658 12603
+ 6407 5
= 12660 574
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 920 12665
imp 12666 89
imp 929 12667
all 12668
= 626 412
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 410 12674
imp 12675 89
= 421 626
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 410 12681
imp 12682 89
imp 12676 12683
all 12684
all 12685
spec 432 127 1373
spec 12686 112 12687
spec 12669 17 12688
spec 12659 5 12689
mp 448 12690 1373
mp 12583 12650 12691
spec 12659 1 12689
mp 460 12693 1373
mp 12154 12692 12694
intro 12695
intro 12696
gen 12697
gen 12698
gen 12699
gen 12700
gen 12701
mp 467 12575 12702
intro 12703
mp 418 1373 12204
intro 12705
dne 12706
mp 410 1373 12707
spec 12578 1 1373
= 12216 1
subst 12710 412 127 6118 12223
mp 422 12709 12711
intro 12712
mp 12580 1373 12713
intro 12714
gen 12715
mp 415 6108 12716
intro 12717
dne 12718
mp 425 12708 12719
intro 12720
intro 12721
gen 12722
gen 12723
gen 12724
gen 12725
mp 433 12704 12726
intro 12727
imp 243 89
all 12729
= 239 12361
= 2543 2501
= 127 112
imp 12732 12733
= 6976 13
= 232 5
imp 12735 12736
all 12737
spec 46 112 1373
spec 12738 17 12739
spec 12734 238 12740
+ 9947 127
= 12742 1
+ 9472 112
+ 9947 112
= 12744 12745
imp 752 276
imp 121 12747
spec 214 5 1373
spec 12748 1 12749
= 254 233
imp 12751 89
all 12752
imp 12753 89
= 231 569
imp 12755 89
all 12756
imp 12757 89
+ 646 112
= 12759 489
+ 9472 127
= 12761 489
imp 12762 204
imp 12760 12763
imp 12758 12764
= 1278 1125
imp 12766 89
all 12767
imp 12768 89
+ 2203 127
= 12770 574
* 569 1
+ 12772 232
= 12773 574
imp 12774 204
imp 12771 12775
imp 12769 12776
all 12777
= 1765 1692
imp 12779 89
all 12780
imp 12781 89
+ 5210 232
= 12783 626
* 1125 1
+ 12785 17
= 12786 626
imp 12787 204
imp 12784 12788
imp 12782 12789
all 12790
all 12791
= 231 3515
imp 12793 89
all 12794
imp 12795 89
+ 11454 112
= 12797 1048
* 1692 1
+ 12799 17
= 12800 1048
imp 12801 204
imp 12798 12802
imp 12796 12803
all 12804
all 12805
all 12806
= 239 1485
= 242 1485
imp 12809 204
imp 12808 12810
imp 237 12811
all 12812
all 12813
all 12814
all 12815
spec 251 232 1373
spec 12816 127 12817
spec 12807 17 12818
spec 12792 112 12819
spec 12778 1 12820
spec 12765 5 12821
mp 12754 12822 1373
mp 243 12823 1373
mp 240 12824 1373
mp 108 12750 12825
= 1278 569
imp 12827 89
all 12828
imp 12829 89
= 12742 489
= 12744 489
imp 12832 752
imp 12831 12833
imp 12830 12834
= 1765 1125
imp 12836 89
all 12837
imp 12838 89
+ 2203 232
= 12840 574
+ 12772 127
= 12842 574
imp 12843 204
imp 12841 12844
imp 12839 12845
all 12846
= 4354 1692
imp 12848 89
all 12849
imp 12850 89
+ 5210 489
= 12852 626
imp 12853 12788
imp 12851 12854
all 12855
all 12856
spec 12807 112 12818
spec 12857 17 12858
spec 12847 5 12859
spec 12835 1 12860
mp 237 12861 1373
mp 240 12862 1373
mp 243 12863 1373
mp 204 12826 12864
subst 1295 5 1 12865 2304
subst 1236 1 5 12866 2173
refl 12361
law 12868
subst 12746 5 1 12867 12869
= 1 12759
refl 242
law 12872
subst 12871 242 232 1373 12873
subst 1565 242 12361 12870 12874
subst 12743 232 12361 12875 1373
mp 12731 12741 12876
mp 11544 1373 12877
intro 12878
gen 12879
mp 12730 1373 12880
intro 12881
dne 12882
mp 37 1373 12883
intro 12884
gen 12885
mp 382 1373 12886
intro 12887
dne 12888
intro 12889
mp 395 1373 1373
intro 12891
intro 12892
mp 397 1373 12893
intro 12894
dne 12895
mp 395 12890 12896
intro 12897
mp 397 1373 12438
intro 12899
dne 12900
mp 390 12898 12901
intro 12902
mp 398 12903 1373
intro 12904
mp 383 1373 1373
intro 12906
intro 12907
mp 385 1373 12908
intro 12909
dne 12910
mp 383 12905 12911
intro 12912
mp 377 1373 1373
intro 12914
intro 12915
mp 385 1373 12916
intro 12917
dne 12918
mp 377 12913 12919
intro 12920
mp 386 12921 1373
intro 12922
intro 12923
gen 12924
gen 12925
gen 12926
gen 12927
mp 404 12728 12928
intro 12929
imp 288 89
mp 351 1373 1373
intro 12932
intro 12933
mp 353 1373 12934
intro 12935
dne 12936
imp 3377 89
= 2 112
imp 12939 89
all 12940
imp 12941 89
imp 3379 220
imp 97 12943
spec 210 0 1373
spec 12944 17 12945
spec 97 17 1373
mp 12942 12946 12947
refl 0
law 12949
subst 191 0 17 1373 12950
mp 288 1373 12951
intro 12952
mp 12938 12948 12953
mp 294 12937 12954
= 147 232
imp 12956 89
imp 268 12957
imp 12958 89
imp 12959 89
all 12960
imp 1972 336
imp 12961 89
imp 790 12963
imp 12964 89
imp 12962 12965
mp 12964 1373 1373
intro 12967
intro 12968
mp 12966 1373 12969
intro 12970
dne 12971
= 0 112
imp 12973 89
= 2 127
imp 12975 89
all 12976
imp 12977 89
spec 12944 112 12945
spec 97 112 1373
mp 12978 12979 12980
subst 191 0 112 1373 12950
mp 1972 1373 12982
intro 12983
mp 12974 12981 12984
mp 790 12972 12985
imp 11544 187
+ 259 5
= 12988 232
imp 12989 89
imp 914 12990
imp 12991 89
= 254 489
imp 12993 89
all 12994
imp 12995 89
* 232 127
+ 12997 17
= 12998 489
imp 12999 89
imp 12996 13000
imp 13001 89
* 232 112
+ 13003 1
= 13004 489
imp 13005 89
imp 6546 13006
imp 13007 89
imp 12733 277
imp 13009 89
imp 13008 13010
imp 13002 13011
= 231 574
imp 13013 89
all 13014
imp 13015 89
+ 1417 112
= 13017 574
imp 13018 89
imp 13016 13019
imp 13020 89
+ 7275 1
= 13022 574
imp 13023 89
imp 1399 13024
imp 13025 89
imp 12472 89
imp 12736 13027
imp 13028 89
imp 13026 13029
imp 13021 13030
all 13031
+ 1440 17
= 13033 626
imp 13034 89
imp 5255 13035
imp 13036 89
= 1457 626
imp 13038 89
imp 1439 13039
imp 13040 89
= 489 5
imp 13042 277
imp 13043 89
imp 13041 13044
imp 13037 13045
all 13046
all 13047
* 626 112
+ 13049 17
= 13050 1048
imp 13051 89
imp 4057 13052
imp 13053 89
= 1500 1048
imp 13055 89
imp 1481 13056
imp 13057 89
imp 13058 279
imp 13054 13059
all 13060
all 13061
all 13062
= 260 1485
imp 13064 89
imp 258 13065
imp 13066 89
= 270 1485
imp 13068 89
imp 268 13069
imp 13070 89
imp 13071 279
imp 13067 13072
all 13073
all 13074
all 13075
all 13076
spec 286 232 1373
spec 13077 127 13078
spec 13063 112 13079
spec 13048 5 13080
spec 13032 17 13081
spec 13012 1 13082
mp 12992 13083 1373
mp 12959 13084 1373
mp 11544 1373 1373
intro 13086
intro 13087
mp 12987 13085 13088
intro 13089
dne 13090
intro 13091
mp 12956 1373 1373
intro 13093
intro 13094
mp 12958 1373 13095
intro 13096
dne 13097
mp 12956 13092 13098
intro 13099
mp 268 1373 1373
intro 13101
intro 13102
mp 12958 1373 13103
intro 13104
dne 13105
mp 268 13100 13106
intro 13107
mp 12959 13108 1373
mp 11544 1373 13109
intro 13110
gen 13111
mp 12961 12986 13112
intro 13113
dne 13114
intro 13115
mp 344 1373 1373
intro 13117
intro 13118
mp 346 1373 13119
intro 13120
dne 13121
mp 344 13116 13122
intro 13123
mp 341 1373 1373
intro 13125
intro 13126
mp 346 1373 13127
intro 13128
dne 13129
mp 341 13124 13130
intro 13131
mp 347 13132 1373
mp 37 1373 13133
intro 13134
gen 13135
mp 349 12955 13136
intro 13137
dne 13138
mp 104 1373 13139
intro 13140
mp 355 1373 1373
intro 13142
intro 13143
mp 366 1373 13144
intro 13145
dne 13146
mp 288 13147 1373
subst 1236 1 0 13148 2173
mp 337 1373 1373
intro 13150
intro 13151
mp 353 1373 13152
intro 13153
dne 13154
mp 288 13155 1373
subst 276 0 1 13149 13156
mp 104 1373 13157
intro 13158
mp 12931 13141 13159
intro 13160
dne 13161
intro 13162
intro 13163
gen 13164
gen 13165
gen 13166
gen 13167
mp 373 12930 13168
intro 13169
imp 4834 302
imp 13171 89
+ 1653 17
= 13173 232
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
imp 5398 13178
imp 13179 89
imp 258 13175
imp 13181 89
imp 11544 89
imp 104 13183
+ 269 112
= 13185 232
imp 13186 89
imp 4838 13187
imp 13188 89
= 1278 489
imp 13190 89
all 13191
imp 13192 89
+ 11101 127
= 13194 489
imp 13195 89
imp 13193 13196
imp 13197 89
+ 7302 1
= 13199 489
imp 13200 89
imp 6546 13201
imp 13202 89
imp 1308 89
imp 37 13204
imp 13205 89
imp 13203 13206
imp 13198 13207
= 1765 574
imp 13209 89
all 13210
imp 13211 89
* 489 112
+ 13213 232
= 13214 574
imp 13215 89
imp 13212 13216
imp 13217 89
imp 1469 89
imp 275 13219
imp 13220 89
imp 13026 13221
imp 13218 13222
all 13223
* 574 127
+ 13225 17
= 13226 626
imp 13227 89
imp 5255 13228
imp 13229 89
= 127 5
imp 13231 277
imp 13232 89
imp 13041 13233
imp 13230 13234
all 13235
all 13236
spec 13063 5 13079
spec 13237 112 13238
spec 13224 1 13239
spec 13208 17 13240
mp 13189 13241 1373
mp 13182 13242 1373
mp 13184 13243 13088
intro 13244
dne 13245
intro 13246
mp 258 1373 1373
mp 13174 13248 1373
intro 13249
mp 13182 13247 13250
mp 11544 1373 13251
intro 13252
gen 13253
mp 13176 1373 13254
intro 13255
dne 13256
intro 13257
mp 13177 1373 1373
intro 13259
intro 13260
mp 13179 1373 13261
intro 13262
dne 13263
mp 13177 13258 13264
intro 13265
mp 5398 1373 1373
intro 13267
intro 13268
mp 13179 1373 13269
intro 13270
dne 13271
mp 5398 13266 13272
intro 13273
imp 1972 1343
imp 790 13180
imp 13276 89
imp 13275 13277
mp 13276 1373 1373
intro 13279
intro 13280
mp 13278 1373 13281
intro 13282
dne 13283
mp 790 13284 12985
mp 13180 13274 13285
intro 13286
mp 4834 1373 1373
mp 301 13288 1373
intro 13289
mp 13172 13287 13290
mp 37 1373 13291
intro 13292
gen 13293
mp 303 1373 13294
intro 13295
dne 13296
intro 13297
mp 304 1373 1373
intro 13299
intro 13300
mp 306 1373 13301
intro 13302
dne 13303
mp 304 13298 13304
intro 13305
mp 298 1373 1373
intro 13307
intro 13308
mp 306 1373 13309
intro 13310
dne 13311
mp 298 13306 13312
intro 13313
mp 308 1373 1373
intro 13315
intro 13316
mp 310 1373 13317
intro 13318
dne 13319
mp 294 13320 12954
mp 307 13314 13321
mp 104 1373 13322
intro 13323
mp 313 1373 1373
intro 13325
intro 13326
mp 328 1373 13327
intro 13328
dne 13329
mp 288 13330 1373
subst 1236 1 112 13331 2173
mp 290 1373 1373
intro 13333
intro 13334
mp 310 1373 13335
intro 13336
dne 13337
mp 288 13338 1373
subst 276 112 1 13332 13339
mp 104 1373 13340
intro 13341
mp 12931 13324 13342
intro 13343
dne 13344
intro 13345
intro 13346
gen 13347
gen 13348
gen 13349
gen 13350
mp 335 13170 13351
intro 13352
= 232 193
imp 13354 89
all 13355
spec 221 127 1373
imp 5471 220
imp 6320 13358
spec 3391 168 3392
spec 13359 127 13360
spec 3395 17 3396
mp 12942 13362 12947
mp 6316 13361 13363
intro 13248
intro 13365
mp 263 1373 13366
intro 13367
dne 13368
mp 258 13364 13369
mp 5557 13357 13370
imp 275 89
imp 1276 13372
imp 13373 89
= 231 6
imp 13375 89
all 13376
imp 13377 89
* 193 127
+ 13379 112
= 13380 489
imp 13381 89
imp 13378 13382
imp 13383 89
* 193 17
+ 13385 5
= 13386 489
imp 13387 89
imp 173 13388
imp 13389 89
imp 5086 1469
imp 4932 13391
spec 214 127 1373
spec 13392 17 13393
+ 8355 17
= 13395 574
+ 58 127
= 13397 574
imp 13398 794
imp 13396 13399
imp 11188 13400
= 231 253
imp 13402 89
all 13403
imp 13404 89
+ 9555 112
= 13406 626
+ 10079 232
= 13408 626
imp 13409 204
imp 13407 13410
imp 13405 13411
all 13412
= 1278 230
imp 13414 89
all 13415
imp 13416 89
+ 9407 127
= 13418 1048
= 379 1048
imp 13420 204
imp 13419 13421
imp 13417 13422
all 13423
all 13424
= 239 1516
= 242 1516
imp 13427 204
imp 13426 13428
imp 237 13429
all 13430
all 13431
all 13432
all 13433
spec 251 489 1373
spec 13434 1 13435
spec 12815 5 13436
spec 13425 112 13437
spec 13413 17 13438
spec 13401 127 13439
mp 173 13440 1373
mp 13387 13441 1373
mp 13381 13442 1373
mp 11100 13394 13443
= 1278 168
imp 13445 89
all 13446
imp 13447 89
+ 6138 127
= 13449 574
+ 58 17
= 13451 574
imp 13452 5086
imp 13450 13453
imp 13448 13454
= 1765 253
imp 13456 89
all 13457
imp 13458 89
+ 9555 232
= 13460 626
+ 10079 112
= 13462 626
imp 13463 204
imp 13461 13464
imp 13459 13465
all 13466
= 4354 230
imp 13468 89
all 13469
imp 13470 89
+ 9407 489
= 13472 1048
imp 13473 13421
imp 13471 13474
all 13475
all 13476
spec 12815 112 13436
spec 13477 5 13478
spec 13467 127 13479
spec 13455 17 13480
mp 13378 13481 1373
mp 13381 13482 1373
mp 13387 13483 1373
mp 6253 13444 13484
mp 1276 1373 13485
+ 13379 5
= 13380 13487
= 2543 42
imp 13489 1276
spec 12738 5 12739
spec 13490 13379 13491
= 13449 1
= 13395 13451
subst 6115 127 17 13485 6117
refl 13386
law 13496
subst 13494 17 127 13495 13497
= 1 13395
subst 13499 13386 489 1373 13497
subst 4394 13386 13487 13498 13500
subst 13493 489 13487 13501 1373
mp 13488 13492 13502
mp 275 13486 13503
intro 13504
intro 13505
mp 13387 1373 1373
intro 13507
intro 13508
mp 13389 1373 13509
intro 13510
dne 13511
mp 13387 13506 13512
intro 13513
mp 173 1373 1373
intro 13515
intro 13516
mp 13389 1373 13517
intro 13518
dne 13519
mp 173 13514 13520
intro 13521
+ 673 17
= 13523 574
imp 13524 89
imp 4044 13525
imp 13526 89
subst 13527 232 193 1373 1373
mp 13390 13522 13528
intro 13529
mp 13381 1373 1373
intro 13531
intro 13532
mp 13383 1373 13533
intro 13534
dne 13535
mp 13381 13530 13536
intro 13537
mp 13378 1373 1373
intro 13539
intro 13540
mp 13383 1373 13541
intro 13542
dne 13543
mp 13378 13538 13544
intro 13545
+ 2283 127
= 13547 574
imp 13548 89
imp 2742 13549
imp 13550 89
subst 13551 232 193 1373 1373
mp 13384 13546 13552
mp 13374 1373 13553
intro 13554
gen 13555
mp 13356 13371 13556
intro 13557
dne 13558
intro 13559
intro 13560
gen 13561
gen 13562
gen 13563
gen 13564
gen 13565
gen 13566
mp 287 13353 13567
intro 13568
s 12742
+ 13570 1
= 13571 12742
imp 13572 89
all 13573
imp 13574 89
spec 181 239 1373
+ 12759 1
= 13577 12742
imp 13578 89
all 13579
imp 13580 89
= 13571 12759
imp 13582 89
all 13583
imp 13584 89
+ 12032 232
s 13586
+ 13587 1
* 569 17
+ 13589 127
= 13588 13590
imp 13591 89
all 13592
imp 13593 89
+ 13590 1
= 13595 5
imp 13596 89
all 13597
imp 13598 89
= 13588 5
imp 13600 89
all 13601
imp 13602 89
imp 13599 13603
imp 13594 13604
* 1125 127
+ 13606 489
s 13607
+ 13608 1
= 13609 17
imp 13610 89
all 13611
imp 13612 89
= 13609 5
imp 13614 89
all 13615
imp 13616 89
imp 108 13617
imp 13613 13618
all 13619
s 239
spec 125 13621 1373
spec 13620 242 13622
spec 13605 239 13623
+ 9947 233
+ 13625 1
= 13626 12759
imp 13627 89
all 13628
imp 13629 89
= 13571 13625
imp 13631 89
all 13632
imp 13633 89
+ 12032 569
= 13588 13635
imp 13636 89
all 13637
imp 13638 89
+ 13635 1
= 13640 5
imp 13641 89
all 13642
imp 13643 89
imp 13644 13603
imp 13639 13645
spec 13620 12397 13622
spec 13646 242 13647
+ 9947 230
+ 13649 1
= 13650 13625
imp 13651 89
all 13652
imp 13653 89
= 13571 13649
imp 13655 89
all 13656
imp 13657 89
+ 12032 233
= 13588 13659
imp 13660 89
all 13661
imp 13662 89
+ 13659 1
= 13664 5
imp 13665 89
all 13666
imp 13667 89
imp 13668 13603
imp 13663 13669
+ 238 253
spec 13620 13671 13622
spec 13670 12397 13672
= 13621 13671
= 13570 1
imp 13675 13603
spec 110 13621 1373
spec 13676 13671 13677
= 1 13649
addS 238 112
law 13680
refl 13671
law 13682
subst 13679 13671 13621 13681 13683
mp 13674 13678 13684
mp 13658 13673 13685
+ 9947 1
= 13687 9947
imp 13688 89
all 13689
imp 13690 89
+ 12032 1
= 13692 12032
imp 13693 89
all 13694
imp 13695 89
+ 12032 5
= 13664 13697
imp 13698 89
all 13699
imp 13700 89
imp 2742 13701
imp 13696 13702
+ 13606 1
= 13704 13606
imp 13705 89
all 13706
imp 13707 89
+ 13606 17
+ 13709 1
+ 13606 5
= 13710 13711
imp 13712 89
all 13713
imp 13714 89
imp 108 13715
imp 13708 13716
all 13717
+ 4467 1
= 13719 112
imp 13720 89
all 13721
imp 13722 89
+ 4467 17
+ 13724 1
= 13725 135
imp 13726 89
all 13727
imp 13728 89
imp 108 13729
imp 13723 13730
all 13731
all 13732
spec 144 238 1373
spec 13733 238 13734
spec 13718 253 13735
spec 13703 230 13736
spec 92 238 1373
mp 13691 13737 13738
mp 237 13739 1373
mp 13654 13686 13740
mp 13634 13648 13741
+ 646 1
= 13743 12759
imp 13744 89
all 13745
imp 13746 89
= 13626 646
imp 13748 89
all 13749
imp 13750 89
= 13640 13589
imp 13752 89
all 13753
imp 13754 89
+ 13589 1
= 13756 5
imp 13757 89
all 13758
imp 13759 89
imp 13760 13644
imp 13755 13761
+ 13606 1125
+ 13763 1
= 13764 17
imp 13765 89
all 13766
imp 13767 89
= 13764 5
imp 13769 89
all 13770
imp 13771 89
imp 108 13772
imp 13768 13773
all 13774
spec 125 12397 1373
spec 13775 241 13776
spec 13762 242 13777
* 233 168
+ 13779 1
= 13780 646
imp 13781 89
all 13782
imp 13783 89
= 13626 13779
imp 13785 89
all 13786
imp 13787 89
* 569 253
= 13640 13789
imp 13790 89
all 13791
imp 13792 89
+ 13789 1
= 13794 5
imp 13795 89
all 13796
imp 13797 89
imp 13798 13644
imp 13793 13799
spec 13775 12393 13776
spec 13800 241 13801
= 12397 12393
= 13625 1
imp 13804 13644
spec 110 12397 1373
spec 13805 12393 13806
= 1 13779
mulS 230 5
law 13809
refl 12393
law 13811
subst 13808 12393 12397 13810 13812
mp 13803 13807 13813
mp 13788 13802 13814
= 13794 2203
imp 13816 89
all 13817
imp 13818 89
imp 4044 13819
imp 12031 13820
= 4354 1125
imp 13822 89
all 13823
imp 13824 89
* 1125 17
+ 13826 1
= 13827 5210
imp 13828 89
all 13829
imp 13830 89
imp 108 13831
imp 13825 13832
all 13833
= 1693 112
imp 13835 89
all 13836
imp 13837 89
* 1692 17
+ 13839 1
= 13840 148
imp 13841 89
all 13842
imp 13843 89
imp 108 13844
imp 13838 13845
all 13846
all 13847
spec 157 230 1373
spec 13848 230 13849
spec 13834 6 13850
spec 13821 1 13851
mp 12027 13852 12065
mp 186 13853 1373
mp 13784 13815 13854
mp 13751 13778 13855
= 242 242
spec 13745 17 1373
mp 13857 13858 12873
intro 13859
mp 13747 13856 13860
mp 13630 13742 13861
mp 13585 13624 13862
= 242 239
= 12759 1
imp 13865 13599
spec 110 242 1373
spec 13866 239 13867
= 1 12742
refl 239
law 13870
subst 13869 239 232 1373 13871
subst 13865 232 239 13872 1373
mp 13864 13868 13873
mp 13581 13863 13874
mp 13575 13576 13875
intro 13876
imp 204 89
spec 228 1 1373
spec 227 5 13879
mp 13878 13880 1373
mp 186 13877 13881
intro 13882
dne 13883
intro 13884
intro 13885
intro 13886
gen 13887
gen 13888
gen 13889
gen 13890
gen 13891
gen 13892
mp 252 13569 13893
intro 13894
imp 1236 89
spec 209 5 8602
imp 760 752
spec 206 5 1373
spec 13898 1 13899
mp 200 13900 1373
mp 204 13897 13901
spec 11075 1 11076
subst 1236 1 5 1373 2173
mp 104 13903 13904
mp 108 1373 13905
intro 13906
mp 13896 13902 13907
intro 13908
gen 13909
gen 13910
mp 229 13895 13911
intro 13912
spec 198 1 1373
spec 3380 1 3381
mp 220 13915 1373
subst 1236 1 0 1373 2173
mp 3378 13916 13917
intro 13918
mp 192 13914 13919
intro 13920
gen 13921
mp 222 13913 13922
intro 13923
spec 5474 1 5475
spec 8375 5 13925
spec 4287 1 4288
mp 108 13927 1373
mp 187 13928 1373
mp 186 13926 13929
mp 204 13930 1373
mp 5456 5457 13931
intro 13932
dne 13933
intro 13934
intro 13935
gen 13936
gen 13937
mp 215 13924 13938
intro 13939
mp 192 13914 1373
= 231 112
imp 13942 89
all 13943
imp 13944 89
spec 13943 1 1373
+ 230 5
= 13947 1
= 1 133
refl 135
law 13950
subst 13949 135 17 1373 13951
subst 312 17 135 13952 3407
= 13947 128
+ 112 193
+ 127 6
= 1 13956
= 13956 1
+ 112 216
+ 127 1597
= 13960 1
+ 51 113
+ 51 3319
= 13963 216
spec 2544 1 2545
refl 13962
law 13966
subst 13964 113 2501 13965 13967
+ 127 216
+ 51 128
= 13969 13970
spec 7208 51 7209
spec 13971 1 13972
subst 13961 13962 2513 13968 13973
= 13956 128
refl 13955
law 13976
subst 13975 193 216 2941 13977
subst 13958 13959 2513 13974 13978
subst 13957 13955 2513 13979 13977
+ 2507 1
+ 2510 5
= 13982 1
+ 2510 1
= 13984 13970
spec 2864 112 2865
spec 13985 1 13986
subst 13983 13962 2513 13968 13987
= 13947 13
refl 254
law 13990
subst 13989 253 2507 2566 13991
subst 13948 13981 2513 13988 13992
subst 13948 2513 13955 13980 13993
subst 13954 193 5 10096 13994
subst 13948 135 17 13953 13995
mp 8370 13946 13996
intro 13997
mp 13945 1373 13998
intro 13999
gen 14000
mp 196 13941 14001
intro 14002
dne 14003
mp 8373 1373 14004
intro 14005
= 112 113
= 1 2550
refl 9321
law 14009
subst 14008 9321 17 9713 14010
subst 14007 0 1 13917 14011
subst 12472 25 5 1373 14012
mp 37 1373 14013
intro 14014
dne 14015
mp 8373 1373 14016
intro 14017
mp 192 14006 14018
intro 14019
dne 14020
mp 8373 1373 14021
intro 14022
gen 14023
mp 107 1373 14024
intro 14025
dne 14026
intro 14027
intro 14028
gen 14029
gen 14030
mp 211 13940 14031
intro 14032
imp 186 89
= 8 168
imp 14035 89
all 14036
imp 14037 89
imp 14034 14038
all 14039
imp 206 14040
all 14041
imp 97 89
imp 14043 10849
all 14044
ind 206
mp 97 1373 3398
intro 14047
dne 14048
intro 14049
gen 14050
mp 14045 14046 14051
= 25 253
imp 14053 89
all 14054
imp 14055 89
spec 175 1 1373
spec 174 17 14057
imp 10907 794
spec 14059 1 1373
imp 962 13378
spec 175 17 1373
spec 14061 1 14062
mp 121 14063 1373
subst 5471 193 5 10096 14064
mp 8373 1373 14065
intro 14066
mp 760 14060 14067
mp 752 14058 14068
subst 10903 193 5 10096 14069
mp 14056 1373 14070
intro 14071
gen 14072
mp 196 13941 14073
intro 14074
dne 14075
mp 14038 1373 14076
intro 14077
spec 97 6 1373
subst 10832 0 1 13917 14079
mp 14038 1373 14080
intro 14081
mp 192 14078 14082
intro 14083
dne 14084
intro 14085
gen 14086
intro 14087
gen 14088
mp 14042 14052 14089
mp 207 14033 14090
intro 14091
= 193 0
imp 14093 89
= 6 193
imp 14095 89
all 14096
imp 14097 89
imp 14094 14098
imp 198 14099
all 14100
= 0 0
imp 14102 89
= 0 193
imp 14104 89
all 14105
imp 14106 89
imp 14103 14107
ind 198
mp 14102 1373 12950
intro 14110
dne 14111
intro 14112
mp 14108 14109 14113
= 193 193
spec 14096 1 1373
refl 193
law 14117
mp 14115 14116 14118
intro 14119
intro 14120
intro 14121
gen 14122
mp 14101 14114 14123
mp 199 14092 14124
intro 14125
mp 186 13926 1373
spec 110 1 1373
spec 109 5 14128
subst 1295 5 1 1373 2304
mp 1236 14129 14130
mp 204 14127 14131
mp 5456 5457 14132
intro 14133
intro 14134
gen 14135
gen 14136
mp 190 14126 14137
intro 14138
nz 1
law 14140
+ 5 193
= 14142 2927
+ 1 6
= 14144 2925
= 6 0
imp 14145 14146
+ 1 168
= 14148 13
= 168 5
imp 14149 14150
all 14151
spec 46 193 1373
spec 14152 0 14153
spec 14147 5 14154
+ 17 6
= 14156 1
= 1 9321
refl 2927
law 14159
subst 14158 2927 5 9325 14160
subst 9300 5 2927 14161 1373
+ 17 1597
= 14163 1
+ 17 216
= 14165 9310
spec 7052 51 7053
spec 14166 1 14167
subst 14164 2516 9297 9308 14168
= 14156 25
refl 14142
law 14171
subst 14170 193 216 2941 14172
subst 14157 2515 9297 14169 14173
subst 14157 9297 7 9340 14174
subst 14157 7 2927 14162 14175
mp 14143 14155 14176
mp 14093 14141 14177
mp 89 1373 14178
intro 14179
gen 14180
mp 179 1373 14181
intro 14182
dne 14183
intro 14184
gen 14185
mp 182 14139 14186
intro 14187
spec 11186 1 1373
+ 253 5
= 14190 193
= 1 135
refl 25
law 14193
subst 14192 25 5 1373 14194
subst 1295 5 25 14195 2304
= 14190 1
+ 51 42
s 25
s 135
= 1 14200
= 14200 1
+ 42 51
+ 5 112
+ 14204 51
= 14205 1
+ 1 9301
spec 2517 17 2519
+ 1 9318
+ 5 2542
= 14210 8
refl 14209
law 14212
subst 14211 9318 9301 9708 14213
+ 14204 1
= 14215 7050
spec 22 17 2533
spec 14216 51 14217
subst 14206 14209 14207 14214 14218
subst 14206 14207 14198 14208 14219
s 42
= 1 14205
+ 42 0
s 14223
+ 14204 0
s 14225
= 14226 193
add0 42
law 14228
refl 14224
law 14230
subst 14227 14223 42 14229 14231
addS 42 0
law 14233
subst 14206 14224 14221 14232 14234
refl 14203
law 14236
subst 14222 14203 14221 14235 14237
= 14200 193
spec 5202 1 5203
refl 14199
law 14241
subst 14239 25 42 14240 14242
subst 14202 14221 14203 14238 14243
subst 14202 14203 14198 14220 14244
subst 14201 14199 14198 14245 14242
+ 2507 5
= 14247 1
+ 51 135
= 14249 216
refl 9310
law 14251
subst 14250 25 42 14240 14252
= 13981 13962
spec 2864 17 2865
spec 14254 1 14255
subst 14248 9310 14198 14253 14256
= 14190 13
refl 169
law 14259
subst 14258 168 9301 9723 14260
subst 14197 9309 14198 14257 14261
subst 14197 14198 14199 14246 14262
subst 14191 25 5 14196 14263
mp 170 14189 14264
intro 14265
mp 11188 1373 14266
intro 14267
gen 14268
mp 107 1373 14269
intro 14270
dne 14271
intro 14272
gen 14273
gen 14274
mp 176 14188 14275
intro 14276
spec 130 1 1373
+ 113 5
= 14279 18
= 7510 113
= 3319 112
imp 14281 14282
= 4872 8
= 4871 5
imp 14284 14285
all 14286
spec 40 113 1373
spec 14287 17 14288
spec 14283 5 14289
+ 3319 17
= 14291 1
+ 1 14204
+ 133 5
= 1 14294
= 14294 1
+ 17 127
+ 14297 5
= 14298 1
+ 5 2501
spec 32 112 7068
+ 17 3319
= 14302 25
refl 7050
law 14304
subst 14303 113 2501 13965 14305
+ 14297 1
+ 17 128
= 14307 14308
spec 6710 112 6711
spec 14309 1 14310
subst 14299 7050 14300 14306 14311
subst 14299 14300 14293 14301 14312
= 14294 13
spec 2544 5 2545
refl 159
law 14316
subst 14314 135 14204 14315 14317
subst 14296 14215 14293 14313 14318
subst 14295 159 14293 14319 14317
+ 2501 5
+ 2604 17
= 14322 1
+ 1 135
+ 5 133
= 14325 8
refl 14324
law 14327
subst 14326 135 14204 14315 14328
spec 2622 5 2623
subst 14323 14324 14293 14329 14330
= 14291 42
refl 14279
law 14333
subst 14332 113 2501 13965 14334
subst 14292 14321 14293 14331 14335
subst 14292 14293 159 14320 14336
subst 14292 159 18 1373 14337
mp 14280 14290 14338
mp 114 14278 14339
intro 14340
mp 132 1373 14341
intro 14342
gen 14343
mp 162 1373 14344
intro 14345
dne 14346
intro 14347
gen 14348
gen 14349
gen 14350
mp 167 14277 14351
intro 14352
= 13004 146
imp 14354 89
all 14355
imp 14356 89
* 489 127
+ 14358 1
= 14359 13003
imp 14360 89
all 14361
imp 14362 89
+ 1161 1653
+ 13003 14364
= 14365 146
spec 14361 14364 1373
+ 3780 64
+ 14358 14368
= 14369 673
= 1 6595
refl 882
law 14372
subst 14371 882 127 1373 14373
subst 6115 127 882 14374 6117
* 6595 5
+ 3780 14376
+ 14358 14377
* 6595 1
= 14378 14379
= 1 3319
refl 113
law 14382
subst 14381 113 17 1373 14383
subst 312 17 113 14384 3407
= 14378 1
+ 1161 1094
+ 2283 14387
+ 64 14388
* 882 113
* 6595 3319
= 1 14391
= 14391 1
+ 5 232
* 14394 2501
+ 17 489
* 14396 2604
= 14397 1
+ 64 1161
+ 2283 1094
+ 14399 14400
+ 3080 3780
+ 490 3427
+ 14402 14403
= 14404 1
+ 1161 14400
+ 64 14406
+ 3780 14403
+ 3080 14408
= 14409 3218
+ 3780 6680
+ 490 8755
= 14411 14412
spec 9767 2283 9768
spec 14413 1094 14414
refl 14407
law 14416
subst 14410 14406 14388 14415 14417
+ 14402 1
+ 3080 8755
= 14419 14420
spec 7576 1161 7577
spec 14421 14400 14422
subst 14405 14407 14389 14418 14423
* 5 2501
* 232 2501
+ 14425 14426
* 17 2604
* 489 2604
+ 14428 14429
= 14430 1
+ 14399 14426
+ 14402 14429
= 14433 14419
= 14429 1
+ 6966 13003
+ 7275 14358
= 14437 1
+ 2283 13003
+ 490 14358
= 14440 6680
spec 7282 112 7283
refl 14439
law 14443
subst 14441 13003 1094 14442 14444
+ 1 14358
= 14437 14446
refl 14436
law 14448
subst 14447 6966 2283 7284 14449
subst 14438 14439 14400 14445 14450
* 489 8
+ 7275 7281
= 14452 14453
* 574 8
+ 1456 9911
= 14455 14456
all 14457
spec 74 232 1373
spec 14458 1 14459
spec 14454 112 14460
subst 14435 14436 14400 14451 14461
refl 14432
law 14463
subst 14434 14426 14400 14462 14464
+ 1 14429
= 14430 14466
= 14428 1
+ 59 1161
+ 69 3780
= 14470 9590
refl 14469
law 14472
subst 14471 59 64 8807 14473
spec 6819 1 6820
spec 72 112 14475
subst 14468 14469 14399 14474 14476
refl 14427
law 14478
subst 14467 14425 14399 14477 14479
subst 14431 14432 14401 14465 14480
* 14396 1
+ 70 7281
= 14482 14483
* 135 1
+ 299 59
= 14485 14486
all 14487
spec 80 5 1373
spec 14488 232 14489
spec 14484 2501 14490
subst 14398 14427 14401 14481 14491
subst 14398 14401 14389 14424 14492
* 14394 113
* 14396 3319
= 14495 14482
refl 14494
law 14497
subst 14496 113 2501 13965 14498
* 1 3319
= 14391 14500
spec 6913 5 6914
refl 14390
law 14503
subst 14501 882 14394 14502 14504
subst 14393 14494 14395 14499 14505
subst 14393 14395 14389 14493 14506
subst 14392 14390 14389 14507 14504
+ 2283 1161
+ 64 14509
+ 1094 14510
+ 490 3780
+ 3080 14512
+ 3427 14513
= 14514 1
+ 1094 14509
+ 64 14516
+ 3427 14512
+ 3080 14518
= 14519 3218
= 14518 1
+ 1094 1161
+ 2283 14522
+ 3427 3780
+ 490 14524
= 14525 6680
+ 3427 1
+ 1 3427
= 14527 14528
spec 15 1094 1373
spec 14529 1161 14530
refl 14523
law 14532
subst 14526 14522 14387 14531 14533
+ 3427 6680
+ 490 14527
= 14535 14536
+ 3715 8
+ 3715 1
+ 5 14539
= 14538 14540
all 14541
spec 34 1094 1373
spec 14542 2283 14543
spec 14537 1161 14544
subst 14521 14523 14388 14534 14545
refl 14517
law 14547
subst 14520 14516 14388 14546 14548
+ 3427 3218
+ 3080 14527
= 14550 14551
spec 14542 64 14543
spec 14552 14509 14553
subst 14515 14517 14389 14549 14554
* 882 1
+ 1161 14556
+ 1094 14557
+ 3427 14377
= 14559 14527
= 14377 1
+ 64 2283
+ 1161 14562
+ 3080 490
+ 3780 14564
= 14565 1
+ 1161 2283
+ 64 14567
+ 3780 490
+ 3080 14569
= 14570 3218
spec 9591 2283 9592
refl 14568
law 14573
subst 14571 14567 14509 14572 14574
+ 3780 3218
= 14576 14420
spec 9767 64 9768
spec 14577 2283 14578
subst 14566 14568 14510 14575 14579
= 14377 8755
= 14376 1
* 14394 1
* 14396 5
= 14584 1
+ 59 6966
+ 69 7275
= 14587 1
+ 64 6966
+ 3080 7275
= 14590 3218
refl 14589
law 14592
subst 14591 6966 2283 7284 14593
= 14587 7288
refl 14586
law 14596
subst 14595 59 64 8807 14597
subst 14588 14589 14562 14594 14598
spec 14484 1 14490
subst 14585 14586 14562 14599 14600
= 14376 64
refl 14556
law 14603
subst 14602 882 14394 14502 14604
subst 14582 14583 14562 14601 14605
refl 14557
law 14607
subst 14581 14556 14562 14606 14608
subst 14561 14563 14510 14580 14609
refl 14558
law 14611
subst 14560 14557 14510 14610 14612
+ 1 14377
= 14378 14614
+ 13003 14557
refl 14616
law 14617
subst 14615 13003 1094 14442 14618
subst 14386 14558 14511 14613 14619
subst 14386 14511 14389 14555 14620
subst 14386 14389 14390 14508 14621
subst 14380 113 17 14385 14622
subst 14370 882 127 14375 14623
mp 14366 14367 14624
intro 14625
mp 14363 1373 14626
intro 14627
gen 14628
mp 116 1373 14629
intro 14630
dne 14631
mp 14357 1373 14632
intro 14633
gen 14634
mp 131 1373 14635
intro 14636
dne 14637
intro 14638
intro 14639
gen 14640
gen 14641
gen 14642
gen 14643
mp 158 14353 14644
intro 14645
+ 232 112
+ 14647 1
= 14648 133
imp 14649 89
all 14650
imp 14651 89
+ 489 127
+ 14653 1
= 14654 14647
imp 14655 89
all 14656
imp 14657 89
+ 14647 8
= 14659 133
spec 14656 8 1373
+ 14653 18
= 14662 2501
+ 6595 1
= 14662 14664
= 14662 1
+ 112 232
+ 5 14667
+ 1 14668
+ 882 113
+ 6595 3319
= 1 14671
= 14671 1
+ 14394 2501
+ 14396 2604
= 14675 1
+ 1 14667
+ 5 14677
spec 32 14667 7068
+ 232 2501
+ 5 14680
+ 489 2604
+ 17 14682
= 14683 25
= 14682 1
+ 1 14647
+ 5 14653
= 14687 8
spec 6913 112 6914
refl 14686
law 14690
subst 14688 14647 14667 14689 14691
+ 489 8
+ 5 4928
= 14693 14694
+ 574 8
+ 5 4943
= 14696 14697
all 14698
spec 34 232 1373
spec 14699 1 14700
spec 14695 112 14701
subst 14685 14686 14677 14692 14702
refl 14681
law 14704
subst 14684 14680 14677 14703 14705
+ 14396 1
+ 17 4928
= 14707 14708
spec 6710 232 6711
spec 14709 2501 14710
subst 14676 14681 14678 14706 14711
subst 14676 14678 14669 14679 14712
+ 14394 113
+ 14396 3319
= 14715 14707
refl 14714
law 14717
subst 14716 113 2501 13965 14718
+ 1 3319
= 14671 14720
refl 14670
law 14722
subst 14721 882 14394 14502 14723
subst 14673 14714 14674 14719 14724
subst 14673 14674 14669 14713 14725
subst 14672 14670 14669 14726 14723
+ 14667 13
+ 127 489
+ 14729 6761
= 14730 1
+ 1 14394
+ 112 14732
+ 5 14396
+ 127 14734
= 14735 1
+ 112 14394
+ 1 14737
+ 127 14396
+ 5 14739
= 14740 8
+ 127 25
= 14742 14308
spec 7208 5 7209
spec 14743 232 14744
refl 14738
law 14746
subst 14741 14737 14668 14745 14747
spec 7217 14394 7218
subst 14736 14738 14669 14748 14749
+ 232 13
+ 112 14751
+ 489 6761
+ 127 14753
= 14754 128
= 14753 1
+ 1 882
+ 5 6595
= 14758 8
refl 14757
law 14760
subst 14759 882 14394 14502 14761
spec 14695 5 14701
subst 14756 14757 14732 14762 14763
refl 14752
law 14765
subst 14755 14751 14732 14764 14766
+ 14729 1
+ 127 4928
= 14768 14769
+ 882 1
= 14771 7205
all 14772
spec 23 112 1373
spec 14773 232 14774
spec 14770 13 14775
subst 14731 14752 14733 14767 14776
subst 14731 14733 14669 14750 14777
+ 14667 8
+ 14729 18
= 14780 14768
refl 14779
law 14782
subst 14781 8 13 7010 14783
+ 1 18
= 14662 14785
refl 14659
law 14787
subst 14786 14647 14667 14689 14788
subst 14666 14779 14728 14784 14789
subst 14666 14728 14669 14778 14790
subst 14666 14669 14670 14727 14791
subst 14665 113 17 14385 14792
subst 14663 882 127 14375 14793
mp 14660 14661 14794
intro 14795
mp 14658 1373 14796
intro 14797
gen 14798
mp 116 1373 14799
intro 14800
dne 14801
mp 14652 1373 14802
intro 14803
gen 14804
mp 131 1373 14805
intro 14806
dne 14807
intro 14808
intro 14809
gen 14810
gen 14811
gen 14812
gen 14813
mp 145 14646 14814
intro 14815
= 7216 17
spec 11098 8 1373
+ 232 18
= 14819 1
= 14819 13
= 1 4871
subst 14822 3319 112 1373 5011
refl 112
law 14824
subst 1356 112 3319 14823 14825
+ 1 2604
+ 4871 5
= 1 14828
= 14828 1
+ 5199 5
= 14831 1
+ 5 2543
spec 32 127 7068
+ 17 882
= 14835 25
spec 6977 1 6978
refl 2621
law 14838
subst 14836 128 2543 14837 14839
+ 5199 1
+ 17 2784
= 14841 14842
spec 6710 127 6711
spec 14843 1 14844
subst 14832 2621 14833 14840 14845
subst 14832 14833 14827 14834 14846
= 14828 13
spec 6977 5 6978
refl 7510
law 14850
subst 14848 3319 2604 14849 14851
subst 14830 2620 14827 14847 14852
subst 14829 7510 14827 14853 14851
+ 127 13
+ 232 6761
= 14856 1
+ 5 4871
= 14858 8
refl 14720
law 14860
subst 14859 3319 2604 14849 14861
all 14695
spec 34 127 1373
spec 14863 1 14864
spec 7207 5 14865
subst 14857 14720 14827 14862 14866
= 14819 2784
refl 7216
law 14869
subst 14868 8 13 7010 14870
subst 14820 14855 14827 14867 14871
subst 14820 14827 7510 14854 14872
subst 14821 3319 112 14826 14873
subst 14820 113 17 14385 14874
mp 14817 14818 14875
intro 14876
mp 11100 1373 14877
intro 14878
gen 14879
mp 116 1373 14880
intro 14881
dne 14882
mp 6259 1373 14883
intro 14884
gen 14885
mp 116 1373 14886
intro 14887
dne 14888
intro 14889
intro 14890
gen 14891
gen 14892
gen 14893
mp 126 14816 14894
intro 14895
= 2927 1
spec 106 0 1373
= 9321 1
subst 14899 5 1 1373 9325
mp 14897 14898 14900
intro 14901
intro 14902
gen 14903
gen 14904
mp 111 14896 14905
intro 14906
= 2919 193
spec 100 51 1373
= 1 6
subst 14910 193 216 2941 14118
subst 2924 216 193 14911 2921
mp 14908 14909 14912
intro 14913
gen 14914
mp 103 14907 14915
intro 14916
spec 95 1 1373
spec 3 1 1373
mp 3 14918 14919
intro 14920
gen 14921
mp 98 14917 14922
intro 14923
= 2925 1
spec 90 0 1373
mp 14925 14926 2931
intro 14927
gen 14928
mp 93 14924 14929
intro 14930
* 69 193
* 5 193
* 17 14933
= 14932 14934
imp 84 14935
all 14936
* 59 0
* 1 0
* 5 14939
= 14938 14940
ind 84
* 69 0
= 14943 1
* 5 0
* 17 0
= 14946 70
= 1 14945
mul0 1
law 14949
refl 14939
law 14951
subst 14948 14939 0 14950 14952
refl 14945
law 14954
subst 14947 0 14939 14953 14955
= 1 14946
mul0 5
law 14958
subst 14957 14945 0 14959 14955
subst 3378 14945 14940 14956 14960
mul0 59
law 14962
subst 14944 0 14940 14961 14963
mp 14941 14942 14964
* 342 6
= 14966 1
+ 82 69
* 342 5
+ 14969 342
= 14970 1
+ 83 69
+ 10018 342
= 14973 1
+ 59 5
* 17 14975
+ 69 17
* 112 14977
= 14978 299
* 17 6
= 1 14980
mulS 5 1
law 14982
refl 14933
law 14984
subst 14981 14933 14975 14983 14985
refl 14976
law 14987
subst 14979 14975 14933 14986 14988
= 1 14978
* 112 1169
+ 10018 299
= 14991 14992
spec 1656 59 1657
spec 14993 5 14994
subst 14990 14976 14972 14995 14988
subst 14974 14976 14934 14989 14996
= 14970 3310
refl 14968
law 14999
subst 14998 82 83 1373 15000
subst 14971 14972 14934 14997 15001
mulS 69 1
law 15003
subst 14967 14968 14934 15002 15004
intro 15005
gen 15006
mp 14937 14965 15007
gen 15008
gen 15009
mp 87 14931 15010
intro 15011
+ 112 17
* 15013 5
= 15014 1
* 1 18
* 5 15013
= 15017 1
+ 3328 64
+ 1161 3080
= 15020 1
+ 70 64
+ 148 3080
= 15023 356
spec 66 1 1373
spec 65 5 15025
refl 15022
law 15027
subst 15024 64 59 15026 15028
= 15020 3141
spec 65 17 15025
refl 15019
law 15032
subst 15030 3328 70 15031 15033
subst 15021 15022 77 15029 15034
* 5 113
+ 1161 59
= 15036 15037
spec 73 17 6856
spec 15038 5 15039
subst 15018 15019 77 15035 15040
* 15013 1
* 1 15013
= 15042 15043
spec 66 18 1373
spec 15044 1 15045
subst 15015 15016 77 15041 15046
gen 15047
gen 15048
gen 15049
mp 81 15012 15050
intro 15051
* 17 14142
* 17 193
+ 69 15054
= 15053 15055
imp 72 15056
all 15057
* 5 2925
+ 59 14945
= 15059 15060
ind 72
* 17 2927
= 15063 1
= 69 1
+ 59 0
+ 69 0
= 15067 1169
refl 15066
law 15069
subst 15068 0 14945 14960 15070
= 1 15067
add0 59
law 15073
subst 15072 15066 59 15074 15070
subst 15065 15066 15060 15071 15075
= 15063 70
refl 15059
law 15078
subst 15077 2925 1 2931 15079
subst 15064 59 15060 15076 15080
mp 15061 15062 15081
* 112 14156
= 15083 1
* 17 9
s 18
* 112 15086
= 15087 1
+ 68 17
* 112 18
+ 15090 112
= 15091 1
+ 71 17
+ 342 148
+ 15094 112
= 15095 1
+ 70 17
+ 69 15097
+ 148 112
+ 342 15099
= 15100 343
* 112 6
= 1 15102
mulS 17 1
law 15104
refl 15054
law 15106
subst 15103 15054 15097 15105 15107
refl 15098
law 15109
subst 15101 15097 15054 15108 15110
+ 15094 1
+ 342 356
= 15112 15113
+ 12988 1
+ 259 8
= 15115 15116
all 15117
spec 23 69 1373
spec 15118 70 15119
spec 15114 17 15120
subst 15096 15098 15055 15111 15121
= 15091 2501
refl 15089
law 15124
subst 15123 68 71 1373 15125
subst 15092 15093 15055 15122 15126
mulS 17 8
law 15128
subst 15088 15089 15055 15127 15129
= 15083 299
addS 5 1
law 15132
refl 15053
law 15134
subst 15131 14142 9 15133 15135
subst 15084 15085 15055 15130 15136
intro 15137
gen 15138
mp 15058 15082 15139
gen 15140
gen 15141
mp 75 15052 15142
intro 15143
= 14933 12141
imp 65 15145
all 15146
= 14939 48
ind 65
= 14945 1
* 0 5
= 1 15151
spec 49 1 1373
refl 48
law 15154
subst 15152 48 0 15153 15155
subst 15150 0 48 15156 14950
mp 15148 15149 15157
= 14980 1
= 14977 1
+ 64 5
* 6 17
= 1 15162
spec 62 1 1373
spec 61 5 15164
refl 12141
law 15166
subst 15163 12141 15161 15165 15167
= 14977 42
refl 14975
law 15170
subst 15169 59 64 1373 15171
subst 15160 15161 12141 15168 15172
subst 15159 14975 12141 15173 14983
intro 15174
gen 15175
mp 15147 15158 15176
gen 15177
mp 67 15144 15178
intro 15179
* 6 193
+ 14933 193
= 15181 15182
imp 61 15183
all 15184
+ 14939 0
= 12281 15186
ind 61
= 12285 1
+ 14945 0
= 1 15190
add0 14939
law 15192
refl 15186
law 15194
subst 15191 15186 14939 15193 15195
subst 3378 14939 15186 15196 14953
subst 15189 0 15186 15197 12289
mp 15187 15188 15198
* 168 6
= 15200 1
+ 9555 168
= 15202 1
+ 60 6
+ 69 5
+ 15205 168
= 15206 1
+ 60 5
s 15208
+ 15205 17
s 15210
= 15211 1
+ 14975 1
s 15213
+ 14977 5
s 15215
= 15216 1
+ 14975 193
+ 14977 6
= 15219 14144
refl 15218
law 15221
subst 15220 14975 14933 14986 15222
= 1 15219
addS 14975 1
law 15225
subst 15224 15218 15214 15226 15222
subst 15217 15218 15182 15223 15227
= 15211 193
+ 15205 1
+ 1169 5
= 15230 15231
+ 865 1
+ 343 5
= 15233 15234
all 15235
spec 29 59 1373
spec 15236 1 15237
spec 15232 5 15238
refl 15209
law 15240
subst 15229 15208 15213 15239 15241
subst 15212 15214 15182 15228 15242
addS 60 5
law 15244
subst 15207 15209 15182 15243 15245
= 15202 14148
subst 15247 58 60 1373 12409
subst 15203 15204 15182 15246 15248
mulS 6 1
law 15250
subst 15201 12407 15182 15249 15251
intro 15252
gen 15253
mp 15185 15199 15254
gen 15255
mp 63 15180 15256
intro 15257
* 51 193
= 15259 193
imp 56 15260
all 15261
* 51 0
= 15263 0
ind 56
mul0 51
law 15266
mp 15264 15265 15267
* 51 6
= 15269 1
+ 55 51
+ 470 51
= 15272 1
+ 55 0
s 15274
+ 470 0
s 15276
= 15277 1
s 55
= 471 193
refl 15279
law 15281
subst 15280 55 1 1373 15282
= 15277 193
add0 55
law 15285
refl 15275
law 15287
subst 15284 15274 55 15286 15288
subst 15278 15279 193 15283 15289
addS 55 0
law 15291
subst 15273 15275 193 15290 15292
mulS 51 1
law 15294
subst 15270 15271 193 15293 15295
intro 15296
gen 15297
mp 15262 15268 15298
mp 57 15258 15299
intro 15300
= 6803 1
+ 14939 1
+ 14945 5
= 15304 1
= 15304 13
refl 15303
law 15307
subst 15306 14939 0 14950 15308
subst 15305 2 1 14919 15309
mulS 1 0
law 15311
subst 15302 15303 1 15310 15312
gen 15313
mp 54 15301 15314
intro 15315
* 0 193
= 15317 0
imp 49 15318
all 15319
* 0 0
= 15321 0
ind 49
mul0 0
law 15324
mp 15322 15323 15325
* 0 6
= 15327 1
+ 48 0
+ 15151 0
= 15330 1
add0 48
law 15332
subst 15331 48 0 1373 15333
mulS 0 1
law 15335
subst 15328 15329 0 15334 15336
intro 15337
gen 15338
mp 15320 15326 15339
mp 50 15316 15340
intro 15341
= 113 25
imp 15343 11544
= 128 8
imp 15345 13231
all 15346
spec 40 17 1373
spec 15347 5 15348
spec 15344 1 15349
= 135 1
= 14204 1
spec 14 5 2920
subst 15352 13 8 15353 1373
subst 15351 42 8 15354 14240
mp 36 15350 15355
intro 15356
gen 15357
gen 15358
gen 15359
mp 47 15342 15360
intro 15361
+ 17 193
= 15363 14142
imp 15364 37
imp 38 15365
all 15366
= 2927 2925
imp 15368 104
ind 38
subst 14899 2925 1 2931 1373
subst 276 2927 1 15371 14161
intro 15372
mp 15369 15370 15373
= 14199 9
inj 25 8
law 15376
+ 112 6
= 15378 1
subst 15379 14142 9 15133 1373
= 1 15378
addS 17 1
law 15382
refl 15363
law 15384
subst 15381 15363 14199 15383 15385
subst 14202 15363 9 15380 15386
mp 15375 15377 15387
mp 36 1373 15388
intro 15389
intro 15390
gen 15391
mp 15367 15374 15392
gen 15393
gen 15394
mp 41 15362 15395
intro 15396
+ 112 18
= 15398 1
+ 15013 5
= 15400 1
+ 6761 1
+ 17 112
+ 15403 1
= 15404 7489
spec 6710 17 6711
spec 15405 1 15406
= 15400 13
spec 5202 5 5203
refl 19
law 15410
subst 15408 18 6761 15409 15411
subst 15401 15402 31 15407 15412
= 1 15400
+ 15013 1
= 15415 7488
spec 7512 5 7513
spec 15416 1 15417
subst 15414 19 20 15418 15411
subst 15399 19 31 15413 15419
gen 15420
gen 15421
gen 15422
mp 35 15397 15423
intro 15424
+ 17 13
+ 135 17
= 1 15427
spec 7512 1 7513
spec 6709 5 15429
refl 26
law 15431
subst 15428 26 15426 15430 15432
= 15398 113
refl 20
law 15435
subst 15434 8 13 7010 15436
subst 15399 15426 26 15433 15437
subst 15401 20 26 15438 15418
gen 15439
gen 15440
gen 15441
mp 30 15425 15442
intro 15443
+ 18 193
+ 17 14142
= 15445 15446
imp 21 15447
all 15448
+ 8 0
+ 5 2925
= 15450 15451
ind 21
+ 18 0
= 15454 1
= 18 25
= 1 2927
refl 2925
law 15458
subst 15457 2925 1 2931 15459
refl 8
law 15461
subst 15456 1 2925 15460 15462
add0 8
law 15464
subst 15455 8 15451 15463 15465
mp 15452 15453 15466
+ 15013 6
= 15468 1
s 19
s 15400
= 15471 1
s 20
s 15398
= 15474 1
+ 17 9
+ 112 15086
= 15477 113
= 1 14156
subst 15479 14142 9 15133 14172
refl 15476
law 15481
subst 15478 9 14142 15480 15482
= 1 15477
addS 17 8
law 15485
subst 15484 15476 15473 15486 15482
subst 15475 15476 15446 15483 15487
= 15471 193
refl 15470
law 15490
subst 15489 19 20 1373 15491
subst 15472 15473 15446 15488 15492
addS 18 1
law 15494
subst 15469 15470 15446 15493 15495
intro 15496
gen 15497
mp 15449 15467 15498
gen 15499
gen 15500
mp 24 15444 15501
intro 15502
= 14142 9292
imp 14 15504
all 15505
= 2925 2
ind 14
+ 0 5
= 1 15509
refl 2
law 15511
subst 15510 2 1 14919 15512
subst 14897 1 2 15513 2931
mp 15507 15508 15514
= 15086 1
s 13
= 1 9295
spec 11 1 1373
spec 10 5 15519
subst 15518 9292 15517 15520 9345
= 15086 193
refl 9
law 15523
subst 15522 8 13 1373 15524
subst 15516 15517 9292 15521 15525
subst 14157 9 9292 15526 15133
intro 15527
gen 15528
mp 15506 15515 15529
gen 15530
mp 16 15503 15531
intro 15532
+ 6 193
s 14142
= 15534 15535
imp 10 15536
all 15537
+ 193 0
= 15539 2926
ind 10
+ 6 0
= 15542 1
subst 14095 1 2925 15460 14118
add0 193
law 15545
subst 15543 193 2926 15544 15546
mp 15540 15541 15547
+ 168 6
= 15549 1
s 7
s 9298
= 15552 1
s 9
s 15086
= 15555 193
refl 15554
law 15557
subst 15556 9 14142 15480 15558
= 15552 193
refl 15551
law 15561
subst 15560 7 9 1373 15562
subst 15553 15554 15535 15559 15563
addS 6 1
law 15565
subst 15550 15551 15535 15564 15566
intro 15567
gen 15568
mp 15538 15548 15569
gen 15570
mp 12 15533 15571
intro 15572
+ 0 193
= 15574 193
imp 3 15575
all 15576
+ 0 0
= 15578 0
ind 3
add0 0
law 15581
mp 15579 15580 15582
+ 0 6
= 15584 1
s 2
s 15509
= 15587 193
refl 15586
law 15589
subst 15588 2 1 1373 15590
addS 0 1
law 15592
subst 15585 15586 193 15591 15593
intro 15594
gen 15595
mp 15577 15583 15596
mp 4 15573 15597"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((((n3 * n4) + n9) = (((Nat.succ (Nat.succ 0)) * n2) + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + n5) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n6) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n6) → False)) → False) → ((((n6 * n7) + n9) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n7)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + n8) = n7) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n8))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n3)) → (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) ∧ (((n3 * n4) + n9) = (((Nat.succ (Nat.succ 0)) * n2) + n1)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((Nat.succ (Nat.succ 0)) * n9) + n5) = n4))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n6)) → (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n6)) ∧ (((n6 * n7) + n9) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n7)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((Nat.succ (Nat.succ 0)) * n9) + n8) = n7))))) → (n5 = n8))))))))))))))))) :=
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
